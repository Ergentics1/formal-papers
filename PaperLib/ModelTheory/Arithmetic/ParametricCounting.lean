module

public import PaperLib.Combinatorics.Enumerative.QuasiPolynomial
public import PaperLib.ModelTheory.Arithmetic.CooperQE
public import Mathlib.Data.Set.Card
public import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Defs

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.ModelTheory.Arithmetic.Presburger.Definability

/-!
# Parametric Presburger Counting and Woods' Theorem

Formalizes parametric cell decomposition for integer linear arithmetic formulas over `ℕ` and
Woods' theorem: counting solutions in `ℕ^k` to quantifier-free integer linear formulas,
first-order `Language.presburger` formulas, and semilinear sets parameterized by polynomials
yields eventually quasi-polynomial sequences over `ℚ`, together with a boundedness-or-linear-growth
dichotomy along exponential sequences `p ^ n`.

## Main declarations

- `FirstOrder.Presburger.mvPoly_eval_polyParam_isQuasiPolynomial`,
  `FirstOrder.Presburger.IntQFFormula.eventuallyIsQuasiPolynomial_indicator`
- `FirstOrder.Presburger.IntQFFormula.eventuallyIsQuasiPolynomial_sum_fiber`,
  `FirstOrder.Presburger.IntQFFormula.eventuallyIsQuasiPolynomial_ncard_fiber`
- `FirstOrder.Language.presburger.eventuallyIsQuasiPolynomial_ncard_fiber`,
  `FirstOrder.Language.presburger.eventuallyIsQuasiPolynomial_ncard_fiber_id`,
  `IsSemilinearSet.eventuallyIsQuasiPolynomial_ncard_fiber`
- `EventuallyIsQuasiPolynomial.exists_linear_bound_on_powers`
- `FirstOrder.Presburger.pairsSumEqFormula`,
  `FirstOrder.Presburger.pairsSumEqFormula_eventuallyIsQuasiPolynomial`
-/

@[expose] public section

open Finset Polynomial

namespace FirstOrder.Presburger

/-- Evaluating a multivariate rational polynomial `Q : MvPolynomial (Fin r) ℚ` at integer
polynomials `c : Fin r → ℤ[X]` produces a quasi-polynomial of period `1`. -/
theorem mvPoly_eval_polyParam_isQuasiPolynomial {r : ℕ} (c : Fin r → ℤ[X])
    (Q : MvPolynomial (Fin r) ℚ) :
    IsQuasiPolynomialOfPeriod ℚ 1
      (fun n : ℕ ↦ Q.eval (fun i ↦ ((Polynomial.eval (n : ℤ) (c i) : ℤ) : ℚ))) := by
  let σ : Fin r → ℚ[X] := fun i ↦ (c i).map (Int.castRingHom ℚ)
  let p : ℚ[X] := MvPolynomial.eval₂ Polynomial.C σ Q
  refine isQuasiPolynomialOfPeriod_one_iff.mpr ⟨p, fun n ↦ ?_⟩
  change Q.eval (fun i ↦ ((Polynomial.eval (n : ℤ) (c i) : ℤ) : ℚ)) =
    (Polynomial.evalRingHom (n : ℚ)) p
  dsimp only [p]
  rw [MvPolynomial.eval₂_comp_left, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom,
    show (Polynomial.evalRingHom (n : ℚ)).comp Polynomial.C = RingHom.id ℚ by ext q; simp]
  congr 1; funext i
  change (Int.castRingHom ℚ) (Polynomial.eval (n : ℤ) (c i)) =
    Polynomial.eval (n : ℚ) ((c i).map (Int.castRingHom ℚ))
  rw [Polynomial.eval_map, ← Polynomial.eval₂_hom]; rfl

private lemma intPoly_nonneg_eventually_const (q : ℤ[X]) :
    ∃ N : ℕ, (∀ n : ℕ, N ≤ n → 0 ≤ q.eval (n : ℤ)) ∨
      (∀ n : ℕ, N ≤ n → q.eval (n : ℤ) < 0) := by
  by_cases hq : q = 0
  · subst hq; exact ⟨0, Or.inl fun _ _ ↦ by simp⟩
  · set d := q.natDegree
    by_cases hd0 : d = 0
    · obtain ⟨a, rfl⟩ := Polynomial.natDegree_eq_zero.mp hd0
      exact if ha : 0 ≤ a then ⟨0, Or.inl fun _ _ ↦ by simpa using ha⟩
        else ⟨0, Or.inr fun _ _ ↦ by simpa using Int.lt_of_not_ge ha⟩
    · set B : ℤ := ∑ j ∈ range d, |q.coeff j|
      refine ⟨B.toNat + 1, ?_⟩
      have hbd : ∀ n : ℕ, B.toNat + 1 ≤ n →
          |∑ j ∈ range d, q.coeff j * (n : ℤ) ^ j| < (n : ℤ) ^ d := fun n hn ↦ by
        have hBlt : B < n := by have : B ≤ (B.toNat : ℤ) := Int.self_le_toNat B; omega
        have hsum : |∑ j ∈ range d, q.coeff j * (n : ℤ) ^ j| ≤ B * (n : ℤ) ^ (d - 1) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.sum_mul]
          refine sum_le_sum fun j hj ↦ ?_
          rw [abs_mul, abs_pow, abs_of_nonneg (Int.natCast_nonneg n)]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (by omega) (Nat.le_pred_of_lt (mem_range.mp hj))) (abs_nonneg _)
        have hpow : (n : ℤ) ^ d = (n : ℤ) * (n : ℤ) ^ (d - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero hd0), pow_succ']
        exact hsum.trans_lt
          (by rw [hpow]; exact mul_lt_mul_of_pos_right hBlt (pow_pos (by omega) _))
      have hsplit : ∀ n : ℕ, q.eval (n : ℤ) =
          (∑ j ∈ range d, q.coeff j * (n : ℤ) ^ j) + q.leadingCoeff * (n : ℤ) ^ d := fun n ↦ by
        rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ]; rfl
      rcases lt_or_gt_of_ne (Polynomial.leadingCoeff_ne_zero.mpr hq) with hltn | hgtp
      · right; intro n hn; have hb := (abs_lt.mp (hbd n hn)).2
        have hmul : q.leadingCoeff * (n : ℤ) ^ d ≤ -((n : ℤ) ^ d) := by
          nlinarith [pow_pos (by omega : (0 : ℤ) < n) d]
        rw [hsplit n]; linarith
      · left; intro n hn; have hb := (abs_lt.mp (hbd n hn)).1
        have hmul : (n : ℤ) ^ d ≤ q.leadingCoeff * (n : ℤ) ^ d := by
          nlinarith [pow_pos (by omega : (0 : ℤ) < n) d]
        rw [hsplit n]; linarith

private lemma intPoly_sub_dvd_eval_sub (a b : ℤ) (q : ℤ[X]) : a - b ∣ q.eval a - q.eval b := by
  induction q using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [Polynomial.eval_add]
    rw [show p.eval a + q.eval a - (p.eval b + q.eval b) =
      (p.eval a - p.eval b) + (q.eval a - q.eval b) by ring]
    exact dvd_add ihp ihq
  | monomial k c =>
    simp only [Polynomial.eval_monomial, ← mul_sub]
    refine dvd_mul_of_dvd_right ?_ c
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_succ', show a * a ^ k - b * b ^ k =
        (a - b) * a ^ k + b * (a ^ k - b ^ k) by ring]
      exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right ih b)

private lemma intPoly_dvd_periodic (m : ℤ) (hm : 0 < m) (q : ℤ[X]) (n : ℕ) :
    m ∣ q.eval (n : ℤ) ↔ m ∣ q.eval ((n % m.toNat : ℕ) : ℤ) := by
  have hm_eq : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm.le
  have hsub : m ∣ (n : ℤ) - ((n % m.toNat : ℕ) : ℤ) := ⟨((n / m.toNat : ℕ) : ℤ), by
    have := Nat.div_add_mod n m.toNat
    calc (n : ℤ) - ((n % m.toNat : ℕ) : ℤ) = ((m.toNat * (n / m.toNat) : ℕ) : ℤ) := by omega
      _ = m * ((n / m.toNat : ℕ) : ℤ) := by push_cast; rw [hm_eq]⟩
  exact Int.dvd_iff_dvd_of_dvd_sub (hsub.trans (intPoly_sub_dvd_eval_sub _ _ q))

/-- Evaluating the indicator `{0, 1}` of a quantifier-free formula `φ : IntQFFormula r` along
integer polynomials `c : Fin r → ℤ[X]` produces an eventually quasi-polynomial sequence. -/
theorem IntQFFormula.eventuallyIsQuasiPolynomial_indicator {r : ℕ} (c : Fin r → ℤ[X])
    (φ : IntQFFormula r) :
    EventuallyIsQuasiPolynomial ℚ
      (fun n : ℕ ↦ if φ.eval (fun i ↦ (c i).eval (n : ℤ)) then (1 : ℚ) else 0) := by
  induction φ with
  | top =>
    exact (isQuasiPolynomialOfPeriod_const (R := ℚ) 1).eventually.eventuallyIsQuasiPolynomial
      |>.congr_eventually (M := 0) fun _ _ ↦ by simp
  | bot =>
    exact (isQuasiPolynomialOfPeriod_const (R := ℚ) 0).eventually.eventuallyIsQuasiPolynomial
      |>.congr_eventually (M := 0) fun _ _ ↦ by simp
  | atom a =>
    have hq_eval : ∀ (e : IntAffExpr r) (n : ℕ),
        (Polynomial.C e.const + ∑ i : Fin r, Polynomial.C (e.coeff i) * c i).eval (n : ℤ) =
          e.eval (fun i ↦ (c i).eval (n : ℤ)) := fun e n ↦ by
      simp only [IntAffExpr.eval_def, Polynomial.eval_add, Polynomial.eval_C]
      congr 1; rw [← Polynomial.coe_evalRingHom, map_sum]; simp
    cases a with
    | nonneg e =>
      obtain ⟨N, hN | hN⟩ := intPoly_nonneg_eventually_const
        (Polynomial.C e.const + ∑ i : Fin r, Polynomial.C (e.coeff i) * c i)
      · exact (isQuasiPolynomialOfPeriod_const (R := ℚ) 1).eventually.eventuallyIsQuasiPolynomial
          |>.congr_eventually (M := N) fun n hn ↦ by
            simp only [eval_atom, IntAffAtom.eval_nonneg, ← hq_eval e n, hN n hn, ↓reduceIte]
      · exact (isQuasiPolynomialOfPeriod_const (R := ℚ) 0).eventually.eventuallyIsQuasiPolynomial
          |>.congr_eventually (M := N) fun n hn ↦ by
            simp only [eval_atom, IntAffAtom.eval_nonneg, ← hq_eval e n, not_le.mpr (hN n hn),
              ↓reduceIte]
    | dvd m hm e =>
      let q₀ : ℤ[X] := Polynomial.C e.const + ∑ i : Fin r, Polynomial.C (e.coeff i) * c i
      refine ⟨m.toNat, Int.lt_toNat.mpr hm, 0, fun j ↦
          Polynomial.C (if m ∣ q₀.eval (j.val : ℤ) then (1 : ℚ) else 0), fun n _ ↦ ?_⟩
      simp only [Polynomial.eval_C, eval_atom, IntAffAtom.eval_dvd, ← hq_eval e n]
      change (if m ∣ q₀.eval (n : ℤ) then (1 : ℚ) else 0) =
        if m ∣ q₀.eval ((n % m.toNat : ℕ) : ℤ) then (1 : ℚ) else 0
      simp only [intPoly_dvd_periodic m hm q₀ n]
  | and _ _ ih₁ ih₂ =>
    refine (ih₁.mul ih₂).congr_eventually (M := 0) fun n _ ↦ ?_
    simp only [eval_and]; split_ifs <;> simp_all
  | or _ _ ih₁ ih₂ =>
    refine ((ih₁.add ih₂).sub (ih₁.mul ih₂)).congr_eventually (M := 0) fun n _ ↦ ?_
    simp only [eval_or]; split_ifs <;> simp_all

/-! ## Parametric Cell Decomposition and Woods' Theorem -/

private lemma eventuallyIsQuasiPolynomial_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℚ)
    (hf : ∀ i ∈ s, EventuallyIsQuasiPolynomial ℚ (f i)) :
    EventuallyIsQuasiPolynomial ℚ (fun n : ℕ ↦ ∑ i ∈ s, f i n) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (isQuasiPolynomialOfPeriod_const (R := ℚ) 0).eventually.eventuallyIsQuasiPolynomial
  | @insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using
      (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private def adjPairs {α : Type*} : List α → List (α × α)
  | a :: b :: t => (a, b) :: adjPairs (b :: t)
  | _ => []

private lemma head_le_getLast_of_pairwise :
    ∀ (l : List ℤ) (hne : l ≠ []), l.Pairwise (· < ·) → l.head hne ≤ l.getLast hne
  | [], hne, _ => absurd rfl hne
  | [_], _, _ => le_rfl
  | _ :: b :: t, _, hpw => ((List.pairwise_cons.mp hpw).1 b (by simp)).le.trans
      (head_le_getLast_of_pairwise (b :: t) (List.cons_ne_nil _ _) (List.pairwise_cons.mp hpw).2)

private lemma sum_Icc_eq_map_adjPairs :
    ∀ (l : List ℤ) (hne : l ≠ []), l.Pairwise (· < ·) → ∀ g : ℤ → ℚ,
      ∑ u ∈ Icc (l.head hne) (l.getLast hne), g u =
        (l.map g).sum + ((adjPairs l).map fun p ↦ ∑ u ∈ Ioo p.1 p.2, g u).sum
  | [], hne, _, _ => absurd rfl hne
  | [a], _, _, g => by simp [adjPairs]
  | a :: b :: t, hne, hpw, g => by
    have hpw_tail : (b :: t).Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
    have hab : a < b := (List.pairwise_cons.mp hpw).1 b (by simp)
    have hbl : b ≤ (b :: t).getLast (List.cons_ne_nil _ _) :=
      head_le_getLast_of_pairwise (b :: t) (List.cons_ne_nil _ _) hpw_tail
    have hset : Icc a ((b :: t).getLast (List.cons_ne_nil b t)) =
        insert a (Ioo a b ∪ Icc b ((b :: t).getLast (List.cons_ne_nil b t))) := by
      ext u; simp only [mem_insert, mem_union, mem_Icc, mem_Ioo]; omega
    have hnot : a ∉ Ioo a b ∪ Icc b ((b :: t).getLast (List.cons_ne_nil b t)) := by
      simp only [mem_union, mem_Ioo, mem_Icc]; omega
    have hdisj : Disjoint (Ioo a b) (Icc b ((b :: t).getLast (List.cons_ne_nil b t))) :=
      Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by simp only [mem_Ioo, mem_Icc] at h₁ h₂; omega
    have ih := sum_Icc_eq_map_adjPairs (b :: t) (List.cons_ne_nil b t) hpw_tail g
    dsimp only [List.head_cons] at ih
    change ∑ u ∈ Icc a ((b :: t).getLast (List.cons_ne_nil b t)), g u = _
    rw [hset, Finset.sum_insert hnot, Finset.sum_union hdisj, ih]
    simp only [adjPairs, List.map_cons, List.sum_cons]; ring

private lemma int_mul_ediv_add_emod_sub (A M : ℤ) :
    M * ((A - A % M) / M) + A % M = A := by
  have hdvd : M ∣ A - A % M := ⟨A / M, by rw [Int.emod_def]; ring⟩
  rw [Int.mul_ediv_cancel' hdvd, sub_add_cancel]

private lemma mod_interval_lo_le_hi {M : ℕ} (hM : 0 < M) {A B : ℤ} (hAB : A < B) (ρ : Fin M) :
    (A - A % (M : ℤ)) / (M : ℤ) + (if (ρ.val : ℤ) ≤ A % (M : ℤ) then 1 else 0) ≤
      (B - B % (M : ℤ)) / (M : ℤ) + (if (ρ.val : ℤ) < B % (M : ℤ) then 1 else 0) := by
  have hMpos : (0 : ℤ) < M := Int.natCast_pos.mpr hM
  have hAeq := int_mul_ediv_add_emod_sub A (M : ℤ)
  have hBeq := int_mul_ediv_add_emod_sub B (M : ℤ)
  have hrA0 := Int.emod_nonneg A hMpos.ne'; have hrAM := Int.emod_lt_of_pos A hMpos
  have hrB0 := Int.emod_nonneg B hMpos.ne'; have hrBM := Int.emod_lt_of_pos B hMpos
  set qA := (A - A % (M : ℤ)) / (M : ℤ); set qB := (B - B % (M : ℤ)) / (M : ℤ)
  rcases lt_or_eq_of_le (show qA ≤ qB by nlinarith) with hlt | heq
  · split_ifs <;> omega
  · have hrlt : A % (M : ℤ) < B % (M : ℤ) := by nlinarith
    split_ifs <;> omega

private lemma sum_Ioo_mod_split {M : ℕ} (hM : 0 < M) {A B : ℤ} (g : ℤ → ℚ) :
    ∑ u ∈ Ioo A B, g u = ∑ ρ : Fin M,
      ∑ t ∈ Ico ((A - A % (M : ℤ)) / (M : ℤ) + if (ρ.val : ℤ) ≤ A % (M : ℤ) then 1 else 0)
        ((B - B % (M : ℤ)) / (M : ℤ) + if (ρ.val : ℤ) < B % (M : ℤ) then 1 else 0),
        g ((M : ℤ) * t + (ρ.val : ℤ)) := by
  have hMpos : (0 : ℤ) < M := Int.natCast_pos.mpr hM
  have hAeq := int_mul_ediv_add_emod_sub A (M : ℤ)
  have hBeq := int_mul_ediv_add_emod_sub B (M : ℤ)
  have hrA0 := Int.emod_nonneg A hMpos.ne'; have hrAM := Int.emod_lt_of_pos A hMpos
  have hrB0 := Int.emod_nonneg B hMpos.ne'; have hrBM := Int.emod_lt_of_pos B hMpos
  change _ = ∑ ρ ∈ (Finset.univ : Finset (Fin M)), _
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij' (fun u ↦ ⟨⟨(u % (M : ℤ)).toNat,
      (Int.toNat_lt (Int.emod_nonneg u hMpos.ne')).mpr (Int.emod_lt_of_pos u hMpos)⟩,
      u / (M : ℤ)⟩)
    (fun (p : Σ _ : Fin M, ℤ) ↦ (M : ℤ) * p.2 + (p.1.val : ℤ)) ?_ ?_ ?_ ?_ fun u _ ↦
      congrArg g (by dsimp only; rw [Int.toNat_of_nonneg (Int.emod_nonneg u hMpos.ne'),
        Int.mul_ediv_add_emod])
  · intro u hu; simp only [mem_Ioo, mem_sigma, mem_univ, mem_Ico, true_and] at hu ⊢
    have hmod_eq : ((u % (M : ℤ)).toNat : ℤ) = u % (M : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg u hMpos.ne')
    have hu_eq : (M : ℤ) * (u / (M : ℤ)) + u % (M : ℤ) = u := Int.mul_ediv_add_emod u M
    have hu0 := Int.emod_nonneg u hMpos.ne'; have huM := Int.emod_lt_of_pos u hMpos
    rw [hmod_eq]; constructor <;> split_ifs <;> nlinarith
  · rintro ⟨ρ, t⟩ hp; simp only [mem_sigma, mem_univ, mem_Ico, true_and, mem_Ioo] at hp ⊢
    have hρ0 : (0 : ℤ) ≤ ρ.val := Int.natCast_nonneg _
    have hρM : (ρ.val : ℤ) < (M : ℤ) := Int.ofNat_lt.mpr ρ.isLt
    constructor <;> split_ifs at hp <;> nlinarith
  · intro u _; dsimp only
    rw [Int.toNat_of_nonneg (Int.emod_nonneg u hMpos.ne'), Int.mul_ediv_add_emod]
  · rintro ⟨ρ, t⟩ _; have hρ0 : (0 : ℤ) ≤ ρ.val := Int.natCast_nonneg _
    have hρM : (ρ.val : ℤ) < (M : ℤ) := Int.ofNat_lt.mpr ρ.isLt
    have hmod_eq : (((M : ℤ) * t + (ρ.val : ℤ)) % (M : ℤ)).toNat = ρ.val := by
      rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt hρ0 hρM, Int.toNat_natCast]
    have h1 : (⟨(((M : ℤ) * t + (ρ.val : ℤ)) % (M : ℤ)).toNat,
        hmod_eq.symm ▸ ρ.isLt⟩ : Fin M) = ρ := Fin.ext hmod_eq
    have h2 : ((M : ℤ) * t + (ρ.val : ℤ)) / (M : ℤ) = t := by
      rw [Int.mul_add_ediv_left t (ρ.val : ℤ) hMpos.ne', Int.ediv_eq_zero_of_lt hρ0 hρM, add_zero]
    exact Sigma.ext h1 (heq_of_eq h2)

private def IntQFFormula.boundaryExprsAux {m : ℕ} : IntQFFormula (m + 1) → List (IntAffExpr m)
  | .atom (.nonneg e) => if e.lastCoeff = 1 then [-e.dropLast]
      else if e.lastCoeff = -1 then [e.dropLast] else []
  | .and φ ψ | .or φ ψ => φ.boundaryExprsAux ++ ψ.boundaryExprsAux
  | _ => []

private def IntQFFormula.dvdShifts {m : ℕ} : IntQFFormula (m + 1) → List (IntAffExpr m)
  | .atom (.dvd _ _ e) => if e.lastCoeff = 0 then [] else [e.lastCoeff • e.dropLast]
  | .and φ ψ | .or φ ψ => φ.dvdShifts ++ ψ.dvdShifts
  | _ => []

private def IntQFFormula.uFreeAtoms {m : ℕ} : IntQFFormula (m + 1) → List (IntAffAtom m)
  | .atom (.nonneg e) => if e.lastCoeff = 0 then [.nonneg e.dropLast] else []
  | .atom (.dvd d hd e) => if e.lastCoeff = 0 then [.dvd d hd e.dropLast] else []
  | .and φ ψ | .or φ ψ => φ.uFreeAtoms ++ ψ.uFreeAtoms
  | _ => []

private structure CellRegion (K M N_S N_U : ℕ) where
  rk : Fin K → Fin K
  remE : Fin K → Fin M
  remS : Fin N_S → Fin M
  uFree : Fin N_U → Bool
  deriving DecidableEq

@[instance_reducible]
private def cellRegionFintype (K M N_S N_U : ℕ) : Fintype (CellRegion K M N_S N_U) :=
  Fintype.ofEquiv ((Fin K → Fin K) × (Fin K → Fin M) × (Fin N_S → Fin M) × (Fin N_U → Bool))
    { toFun := fun ⟨rk, rE, rS, uF⟩ ↦ ⟨rk, rE, rS, uF⟩
      invFun := fun C ↦ ⟨C.rk, C.remE, C.remS, C.uFree⟩
      left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }

private def cellFormula {m M : ℕ} (hM : 0 < M) (E S : List (IntAffExpr m))
    (U : List (IntAffAtom m)) (C : CellRegion E.length M S.length U.length) : IntQFFormula m :=
  let hMint : (0 : ℤ) < (M : ℤ) := Int.natCast_pos.mpr hM
  let rkValid : IntQFFormula m :=
    if ∀ i : Fin E.length, (Finset.univ.filter fun j ↦ C.rk j < C.rk i).card = (C.rk i).val
    then .top else .bot
  let ordConjs : List (IntQFFormula m) :=
    (List.finRange E.length).flatMap fun i ↦
      (List.finRange E.length).map fun j ↦
        if C.rk i = C.rk j then
          .and (.atom (.nonneg (E[i] - E[j]))) (.atom (.nonneg (E[j] - E[i])))
        else if C.rk i < C.rk j then .atom (.nonneg (E[j] - E[i] - .constExpr 1))
        else .atom (.nonneg (E[i] - E[j] - .constExpr 1))
  let remEConjs : List (IntQFFormula m) := (List.finRange E.length).map fun i ↦
    .atom (.dvd (M : ℤ) hMint (E[i] - .constExpr (C.remE i : ℤ)))
  let remSConjs : List (IntQFFormula m) := (List.finRange S.length).map fun j ↦
    .atom (.dvd (M : ℤ) hMint (S[j] - .constExpr (C.remS j : ℤ)))
  let uFreeConjs : List (IntQFFormula m) := (List.finRange U.length).map fun l ↦
    if C.uFree l then .atom U[l] else U[l].not
  .and rkValid (.and (.conj ordConjs) (.and (.conj remEConjs)
    (.and (.conj remSConjs) (.conj uFreeConjs))))

private def cellOf {m M : ℕ} (hM : 0 < M) (E S : List (IntAffExpr m))
    (U : List (IntAffAtom m)) (v : Fin m → ℤ) : CellRegion E.length M S.length U.length where
  rk i := ⟨(Finset.univ.filter fun (j : Fin E.length) ↦ E[j].eval v < E[i].eval v).card,
    (card_lt_card (Finset.ssubset_univ_iff.mpr fun h ↦
      lt_irrefl (E[i].eval v) (by
        have hi : i ∈ Finset.univ.filter fun (j : Fin E.length) ↦ E[j].eval v < E[i].eval v :=
          h.symm ▸ mem_univ i
        simp at hi))).trans_eq (Finset.card_fin _)⟩
  remE i := ⟨(E[i].eval v % (M : ℤ)).toNat,
    (Int.toNat_lt (Int.emod_nonneg _ (Int.natCast_pos.mpr hM).ne')).mpr
      (Int.emod_lt_of_pos _ (Int.natCast_pos.mpr hM))⟩
  remS j := ⟨(S[j].eval v % (M : ℤ)).toNat,
    (Int.toNat_lt (Int.emod_nonneg _ (Int.natCast_pos.mpr hM).ne')).mpr
      (Int.emod_lt_of_pos _ (Int.natCast_pos.mpr hM))⟩
  uFree l := by classical exact decide (U[l].eval v)

private lemma mod_eq_fin_val_of_dvd_sub {M : ℕ} (_hM : 0 < M) {x : ℤ} {r : Fin M}
    (hdvd : (M : ℤ) ∣ x - (r.val : ℤ)) : (r.val : ℤ) = x % (M : ℤ) := by
  obtain ⟨q, hq⟩ := hdvd
  have hr0 : (0 : ℤ) ≤ r.val := Int.natCast_nonneg _
  have hrM : (r.val : ℤ) < (M : ℤ) := Int.ofNat_lt.mpr r.isLt
  have hx : x = (M : ℤ) * q + (r.val : ℤ) := by linarith
  rw [hx, Int.mul_add_emod_self_left, Int.emod_eq_of_lt hr0 hrM]

private lemma cellOf_rk_lt {m M : ℕ} (hM : 0 < M) (E S : List (IntAffExpr m))
    (U : List (IntAffAtom m)) (v : Fin m → ℤ) (i j : Fin E.length) :
    (cellOf hM E S U v).rk j < (cellOf hM E S U v).rk i ↔ E[j].eval v < E[i].eval v := by
  constructor
  · intro hlt; by_contra hle; rw [not_lt] at hle
    have hsub : (Finset.univ.filter fun (k : Fin E.length) ↦ E[k].eval v < E[i].eval v) ⊆
        (Finset.univ.filter fun (k : Fin E.length) ↦ E[k].eval v < E[j].eval v) :=
      fun k hk ↦ by simp only [mem_filter, mem_univ, true_and] at hk ⊢; exact lt_of_lt_of_le hk hle
    exact Nat.not_le.mpr hlt (card_le_card hsub)
  · intro hlt
    have hsub : (Finset.univ.filter fun (k : Fin E.length) ↦ E[k].eval v < E[j].eval v) ⊆
        (Finset.univ.filter fun (k : Fin E.length) ↦ E[k].eval v < E[i].eval v) :=
      fun k hk ↦ by simp only [mem_filter, mem_univ, true_and] at hk ⊢; exact lt_trans hk hlt
    have hssub : (Finset.univ.filter fun (k : Fin E.length) ↦ E[k].eval v < E[j].eval v) ⊂
        (Finset.univ.filter fun (k : Fin E.length) ↦ E[k].eval v < E[i].eval v) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ by
        have hjmem : j ∈ Finset.univ.filter fun (k : Fin E.length) ↦ E[k].eval v < E[i].eval v := by
          simp only [mem_filter, mem_univ, true_and]; exact hlt
        rw [← heq] at hjmem; simp at hjmem⟩
    exact Finset.card_lt_card hssub

private lemma cellOf_eval {m M : ℕ} (hM : 0 < M) (E S : List (IntAffExpr m))
    (U : List (IntAffAtom m)) (v : Fin m → ℤ) :
    (cellFormula hM E S U (cellOf hM E S U v)).eval v := by
  classical
  set C := cellOf hM E S U v
  have hrk_lt := cellOf_rk_lt hM E S U v
  dsimp only [cellFormula]; simp only [IntQFFormula.eval_and, IntQFFormula.eval_conj]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hcond : ∀ i : Fin E.length,
        (Finset.univ.filter fun j ↦ C.rk j < C.rk i).card = (C.rk i).val := fun i ↦ by
      change (Finset.univ.filter fun (j : Fin E.length) ↦
          (cellOf hM E S U v).rk j < (cellOf hM E S U v).rk i).card =
        (Finset.univ.filter fun (j : Fin E.length) ↦ E[j].eval v < E[i].eval v).card
      congr 1; ext j; simp only [mem_filter, mem_univ, true_and]; exact hrk_lt i j
    simp [hcond]
  · intro φ hφ
    rcases List.mem_flatMap.mp hφ with ⟨i, _, hφ'⟩
    rcases List.mem_map.mp hφ' with ⟨j, _, rfl⟩
    split_ifs with heq hlt
    · have hni : ¬ C.rk i < C.rk j := by rw [heq]; exact lt_irrefl _
      have hnj : ¬ C.rk j < C.rk i := by rw [heq]; exact lt_irrefl _
      have h1 : ¬ E[i].eval v < E[j].eval v := fun h ↦ hni ((hrk_lt j i).mpr h)
      have h2 : ¬ E[j].eval v < E[i].eval v := fun h ↦ hnj ((hrk_lt i j).mpr h)
      simp only [IntQFFormula.eval_and, IntQFFormula.eval_atom, IntAffAtom.eval_nonneg,
        IntAffExpr.eval_sub]; omega
    · have hlt' := (hrk_lt j i).mp hlt
      simp only [IntQFFormula.eval_atom, IntAffAtom.eval_nonneg, IntAffExpr.eval_sub,
        IntAffExpr.eval_constExpr]; omega
    · have hji : C.rk j < C.rk i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      have hlt' := (hrk_lt i j).mp hji
      simp only [IntQFFormula.eval_atom, IntAffAtom.eval_nonneg, IntAffExpr.eval_sub,
        IntAffExpr.eval_constExpr]; omega
  · intro φ hφ; rcases List.mem_map.mp hφ with ⟨i, _, rfl⟩
    simp only [IntQFFormula.eval_atom, IntAffAtom.eval_dvd, IntAffExpr.eval_sub,
      IntAffExpr.eval_constExpr, C, cellOf]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_pos.mpr hM).ne')]
    exact ⟨E[i].eval v / (M : ℤ), by rw [Int.emod_def]; ring⟩
  · intro φ hφ; rcases List.mem_map.mp hφ with ⟨j, _, rfl⟩
    simp only [IntQFFormula.eval_atom, IntAffAtom.eval_dvd, IntAffExpr.eval_sub,
      IntAffExpr.eval_constExpr, C, cellOf]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_pos.mpr hM).ne')]
    exact ⟨S[j].eval v / (M : ℤ), by rw [Int.emod_def]; ring⟩
  · intro φ hφ; rcases List.mem_map.mp hφ with ⟨l, _, rfl⟩
    dsimp only [C, cellOf]
    by_cases hU : U[l].eval v
    · simp only [decide_eq_true hU, ↓reduceIte, IntQFFormula.eval_atom]; exact hU
    · simp only [decide_eq_false hU, Bool.false_eq_true, ↓reduceIte, IntAffAtom.eval_not]; exact hU

private lemma cellFormula_eval_iff {m M : ℕ} (hM : 0 < M) (E S : List (IntAffExpr m))
    (U : List (IntAffAtom m)) (C : CellRegion E.length M S.length U.length) (v : Fin m → ℤ) :
    (cellFormula hM E S U C).eval v ↔ C = cellOf hM E S U v := by
  classical
  refine ⟨fun hC ↦ ?_, fun hEq ↦ hEq ▸ cellOf_eval hM E S U v⟩
  dsimp only [cellFormula] at hC
  simp only [IntQFFormula.eval_and, IntQFFormula.eval_conj] at hC
  rcases hC with ⟨hrkV, hord, hremE, hremS, huF⟩
  have hrkValid : ∀ i : Fin E.length,
      (Finset.univ.filter fun j ↦ C.rk j < C.rk i).card = (C.rk i).val := by
    by_contra hnot; simp [hnot] at hrkV
  have hrk_lt : ∀ i j : Fin E.length, C.rk i < C.rk j ↔ E[i].eval v < E[j].eval v := by
    intro i j
    have hij := hord _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
      List.mem_map_of_mem (List.mem_finRange j)⟩)
    constructor
    · intro hlt
      have hne : C.rk i ≠ C.rk j := hlt.ne
      simp only [hne, ↓reduceIte, hlt, IntQFFormula.eval_atom, IntAffAtom.eval_nonneg,
        IntAffExpr.eval_sub, IntAffExpr.eval_constExpr] at hij
      omega
    · intro hlt; by_contra hge; rw [not_lt] at hge
      rcases eq_or_lt_of_le hge with heq | hji
      · simp only [heq.symm, ↓reduceIte, IntQFFormula.eval_and, IntQFFormula.eval_atom,
          IntAffAtom.eval_nonneg, IntAffExpr.eval_sub] at hij; omega
      · have hne : C.rk i ≠ C.rk j := hji.ne'
        have hnot : ¬ C.rk i < C.rk j := not_lt.mpr hji.le
        simp only [hne, ↓reduceIte, hnot, IntQFFormula.eval_atom, IntAffAtom.eval_nonneg,
          IntAffExpr.eval_sub, IntAffExpr.eval_constExpr] at hij; omega
  have hrk_eq : C.rk = (cellOf hM E S U v).rk := funext fun i ↦ Fin.ext <| by
    rw [← hrkValid i]; dsimp only [cellOf]; congr 2; ext j; simp [hrk_lt j i]
  have hremE_eq : C.remE = (cellOf hM E S U v).remE := funext fun i ↦ Fin.ext <| by
    have hi := hremE _ (List.mem_map_of_mem (List.mem_finRange i))
    simp only [IntQFFormula.eval_atom, IntAffAtom.eval_dvd, IntAffExpr.eval_sub,
      IntAffExpr.eval_constExpr] at hi
    dsimp only [cellOf]; rw [← mod_eq_fin_val_of_dvd_sub hM hi, Int.toNat_natCast]
  have hremS_eq : C.remS = (cellOf hM E S U v).remS := funext fun j ↦ Fin.ext <| by
    have hj := hremS _ (List.mem_map_of_mem (List.mem_finRange j))
    simp only [IntQFFormula.eval_atom, IntAffAtom.eval_dvd, IntAffExpr.eval_sub,
      IntAffExpr.eval_constExpr] at hj
    dsimp only [cellOf]; rw [← mod_eq_fin_val_of_dvd_sub hM hj, Int.toNat_natCast]
  have huF_eq : C.uFree = (cellOf hM E S U v).uFree := funext fun l ↦ by
    have hl := huF _ (List.mem_map_of_mem (List.mem_finRange l))
    dsimp only [cellOf]; split_ifs at hl with hc
    · simp only [IntQFFormula.eval_atom] at hl
      rw [hc, (decide_eq_true hl).symm]
    · simp only [IntAffAtom.eval_not] at hl
      rw [Bool.eq_false_iff.mpr hc, (decide_eq_false hl).symm]
  cases C; dsimp only at hrk_eq hremE_eq hremS_eq huF_eq
  subst hrk_eq hremE_eq hremS_eq huF_eq; rfl

private lemma cellFormula_ord_rel {m M : ℕ} {hM : 0 < M} {E S : List (IntAffExpr m)}
    {U : List (IntAffAtom m)} {C : CellRegion E.length M S.length U.length} {v : Fin m → ℤ}
    (hC : (cellFormula hM E S U C).eval v) (i j : Fin E.length) :
    (C.rk i = C.rk j ↔ E[i].eval v = E[j].eval v) ∧
      (C.rk i < C.rk j ↔ E[i].eval v < E[j].eval v) := by
  have hco := (cellFormula_eval_iff hM E S U C v).mp hC
  subst hco
  have hlt := cellOf_rk_lt hM E S U v
  refine ⟨⟨fun heq ↦ le_antisymm
    (not_lt.mp fun h ↦ by have := (hlt i j).mpr h; rw [heq] at this; exact lt_irrefl _ this)
    (not_lt.mp fun h ↦ by have := (hlt j i).mpr h; rw [heq] at this; exact lt_irrefl _ this),
    fun heq ↦ le_antisymm
      (not_lt.mp fun h ↦ by have := (hlt i j).mp h; rw [heq] at this; exact lt_irrefl _ this)
      (not_lt.mp fun h ↦ by have := (hlt j i).mp h; rw [heq] at this; exact lt_irrefl _ this)⟩,
    hlt j i⟩

private def evalAbstract {m M : ℕ} (E S : List (IntAffExpr m)) (U : List (IntAffAtom m))
    (C : CellRegion E.length M S.length U.length) (sgnE : Fin E.length → Ordering)
    (remU : ℤ) : IntQFFormula (m + 1) → Bool
  | .top => true
  | .bot => false
  | .and φ₁ φ₂ => evalAbstract E S U C sgnE remU φ₁ && evalAbstract E S U C sgnE remU φ₂
  | .or φ₁ φ₂ => evalAbstract E S U C sgnE remU φ₁ || evalAbstract E S U C sgnE remU φ₂
  | .atom (.nonneg e) =>
    if e.lastCoeff = 0 then
      match (List.finRange U.length).find? fun l ↦ U[l] == .nonneg e.dropLast with
      | some l => C.uFree l | none => false
    else if e.lastCoeff = 1 then
      match (List.finRange E.length).find? fun i ↦ E[i] == -e.dropLast with
      | some i => sgnE i != .lt | none => false
    else
      match (List.finRange E.length).find? fun i ↦ E[i] == e.dropLast with
      | some i => sgnE i != .gt | none => false
  | .atom (.dvd d hd e) =>
    if e.lastCoeff = 0 then
      match (List.finRange U.length).find? fun l ↦ U[l] == .dvd d hd e.dropLast with
      | some l => C.uFree l | none => false
    else
      match (List.finRange S.length).find? fun j ↦ S[j] == e.lastCoeff • e.dropLast with
      | some j => decide (d ∣ ((C.remS j : ℤ) + remU)) | none => false

private lemma find_finRange_eq_some {α : Type*} [DecidableEq α] (L : List α) {x : α} (hx : x ∈ L) :
    ∃ i : Fin L.length, ((List.finRange L.length).find? fun k ↦ L[k] == x) = some i ∧ L[i] = x := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
  have hsome : ((List.finRange L.length).find? fun t ↦ L[t] == L[k]).isSome :=
    List.find?_isSome.mpr ⟨⟨k, hk⟩, List.mem_finRange _, beq_self_eq_true _⟩
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hsome
  exact ⟨i, hi, beq_iff_eq.mp (List.find?_some (p := fun t ↦ L[t] == L[k]) hi)⟩

private lemma eval_iff_evalAbstract {m M : ℕ} {hM : 0 < M} {E S : List (IntAffExpr m)}
    {U : List (IntAffAtom m)} {C : CellRegion E.length M S.length U.length} {v : Fin m → ℤ}
    (hC : (cellFormula hM E S U C).eval v) {sgnE : Fin E.length → Ordering} {remU u : ℤ}
    (hsgn : ∀ i : Fin E.length, sgnE i = compare u (E[i].eval v))
    (hremU : (M : ℤ) ∣ u - remU) :
    ∀ {χ : IntQFFormula (m + 1)}, χ.isUnitLastCoeff →
      χ.boundaryExprsAux ⊆ E → χ.dvdShifts ⊆ S → χ.uFreeAtoms ⊆ U →
      (∀ d ∈ χ.dvdModuli, (d : ℤ) ∣ (M : ℤ)) →
      (χ.eval (Fin.snoc v u) ↔ evalAbstract E S U C sgnE remU χ = true) := by
  intro χ hunit hE hS hU hdvd
  induction χ with
  | top | bot => simp [evalAbstract]
  | and φ₁ φ₂ ih₁ ih₂ =>
    simp only [IntQFFormula.eval_and, evalAbstract, Bool.and_eq_true]
    exact and_congr
      (ih₁ hunit.1 (fun _ h ↦ hE (List.mem_append_left _ h))
        (fun _ h ↦ hS (List.mem_append_left _ h)) (fun _ h ↦ hU (List.mem_append_left _ h))
        fun d hd ↦ hdvd d (List.mem_append_left _ hd))
      (ih₂ hunit.2 (fun _ h ↦ hE (List.mem_append_right _ h))
        (fun _ h ↦ hS (List.mem_append_right _ h)) (fun _ h ↦ hU (List.mem_append_right _ h))
        fun d hd ↦ hdvd d (List.mem_append_right _ hd))
  | or φ₁ φ₂ ih₁ ih₂ =>
    simp only [IntQFFormula.eval_or, evalAbstract, Bool.or_eq_true]
    exact or_congr
      (ih₁ hunit.1 (fun _ h ↦ hE (List.mem_append_left _ h))
        (fun _ h ↦ hS (List.mem_append_left _ h)) (fun _ h ↦ hU (List.mem_append_left _ h))
        fun d hd ↦ hdvd d (List.mem_append_left _ hd))
      (ih₂ hunit.2 (fun _ h ↦ hE (List.mem_append_right _ h))
        (fun _ h ↦ hS (List.mem_append_right _ h)) (fun _ h ↦ hU (List.mem_append_right _ h))
        fun d hd ↦ hdvd d (List.mem_append_right _ hd))
  | atom a =>
    dsimp only [cellFormula] at hC
    rcases hC with ⟨_, _, _, hremS, huF⟩
    cases a with
    | nonneg e =>
      rw [IntQFFormula.isUnitLastCoeff_nonneg] at hunit
      simp only [IntQFFormula.eval_atom, IntAffAtom.eval_nonneg, evalAbstract, IntAffExpr.eval_snoc]
      by_cases h0 : e.lastCoeff = 0
      · obtain ⟨l, hl, hUl⟩ := find_finRange_eq_some U (x := .nonneg e.dropLast)
          (hU (by simp [IntQFFormula.uFreeAtoms, h0]))
        simp only [h0, ↓reduceIte, zero_mul, add_zero]
        rw [hl]
        have hfl := (IntQFFormula.eval_conj _ _).mp huF _
          (List.mem_map_of_mem (List.mem_finRange l))
        rw [hUl] at hfl
        cases hcu : C.uFree l <;> simp_all
      · rcases hunit with h0' | h1 | hm1
        · exact absurd h0' h0
        · obtain ⟨i, hi, hEi⟩ := find_finRange_eq_some E (x := -e.dropLast)
            (hE (by simp [IntQFFormula.boundaryExprsAux, h1]))
          simp only [h1, one_ne_zero, ↓reduceIte, one_mul]
          rw [hi]; dsimp only
          rw [hsgn i, bne_iff_ne, ne_eq, compare_lt_iff_lt, not_lt, hEi, IntAffExpr.eval_neg]
          omega
        · obtain ⟨i, hi, hEi⟩ := find_finRange_eq_some E (x := e.dropLast)
            (hE (by simp [IntQFFormula.boundaryExprsAux, hm1]))
          simp only [hm1, show (-1 : ℤ) ≠ 0 by omega, ↓reduceIte, show (-1 : ℤ) ≠ 1 by omega,
            neg_mul, one_mul]
          rw [hi]; dsimp only
          rw [hsgn i, bne_iff_ne, ne_eq, compare_gt_iff_gt, not_lt, hEi]
          omega
    | dvd d hd e =>
      rw [IntQFFormula.isUnitLastCoeff_dvd] at hunit
      simp only [IntQFFormula.eval_atom, IntAffAtom.eval_dvd, evalAbstract, IntAffExpr.eval_snoc]
      by_cases h0 : e.lastCoeff = 0
      · obtain ⟨l, hl, hUl⟩ := find_finRange_eq_some U (x := .dvd d hd e.dropLast)
          (hU (by simp [IntQFFormula.uFreeAtoms, h0]))
        simp only [h0, ↓reduceIte, zero_mul, add_zero]
        rw [hl]
        have hfl := (IntQFFormula.eval_conj _ _).mp huF _
          (List.mem_map_of_mem (List.mem_finRange l))
        rw [hUl] at hfl
        cases hcu : C.uFree l <;> simp_all
      · obtain ⟨j, hj, hSj⟩ := find_finRange_eq_some S (x := e.lastCoeff • e.dropLast)
          (hS (by simp [IntQFFormula.dvdShifts, h0]))
        simp only [h0, ↓reduceIte]
        rw [hj, decide_eq_true_eq]
        have hdM : d ∣ (M : ℤ) := by
          have := hdvd d.toNat (by simp [IntQFFormula.dvdModuli_atom_dvd, h0])
          rwa [Int.toNat_of_nonneg hd.le] at this
        have hjC : (M : ℤ) ∣ S[j].eval v - (C.remS j : ℤ) := by
          have := (IntQFFormula.eval_conj _ _).mp hremS _
            (List.mem_map_of_mem (List.mem_finRange j))
          simpa only [IntQFFormula.eval_atom, IntAffAtom.eval_dvd, IntAffExpr.eval_sub,
            IntAffExpr.eval_constExpr] using this
        have hd_sub : d ∣ (S[j].eval v + u) - ((C.remS j : ℤ) + remU) := by
          rw [show (S[j].eval v + u) - ((C.remS j : ℤ) + remU) =
            (S[j].eval v - (C.remS j : ℤ)) + (u - remU) by ring]
          exact dvd_add (hdM.trans hjC) (hdM.trans hremU)
        have hd_mul : d ∣ e.dropLast.eval v + e.lastCoeff * u ↔ d ∣ S[j].eval v + u := by
          rw [hSj, IntAffExpr.eval_smul]
          rcases hunit with h0' | h1 | hm1
          · exact absurd h0' h0
          · simp [h1]
          · simp only [hm1, neg_mul, one_mul]
            rw [show e.dropLast.eval v + -u = -(-e.dropLast.eval v + u) by ring, dvd_neg]
        exact hd_mul.trans (Int.dvd_iff_dvd_of_dvd_sub hd_sub)

private def cellReps {K M N_S N_U : ℕ} (C : CellRegion K M N_S N_U) : List (Fin K) :=
  (List.finRange K).filterMap fun r ↦ (List.finRange K).find? fun i ↦ C.rk i == r

private lemma list_pairwise_filterMap {α β : Type*} {R : α → α → Prop} {S : β → β → Prop}
    (f : α → Option β) (hf : ∀ a₁ a₂ b₁ b₂, R a₁ a₂ → f a₁ = some b₁ → f a₂ = some b₂ → S b₁ b₂) :
    ∀ {l : List α}, l.Pairwise R → (l.filterMap f).Pairwise S
  | [], _ => .nil
  | a :: l, hpw => by
    obtain ⟨ha, hl⟩ := List.pairwise_cons.mp hpw
    cases hfa : f a with
    | none => simpa [List.filterMap_cons, hfa] using list_pairwise_filterMap f hf hl
    | some b =>
      simp only [List.filterMap_cons, hfa, List.pairwise_cons]
      refine ⟨fun b' hb' ↦ ?_, list_pairwise_filterMap f hf hl⟩
      rcases List.mem_filterMap.mp hb' with ⟨a', ha', hfa'⟩
      exact hf a a' b b' (ha a' ha') hfa hfa'

private lemma pairwise_finRange (K : ℕ) : (List.finRange K).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij; simpa using hij

private lemma cellReps_nonempty {K M N_S N_U : ℕ} (hK : 0 < K) (C : CellRegion K M N_S N_U) :
    cellReps C ≠ [] := by
  have hmem : C.rk ⟨0, hK⟩ ∈ List.finRange K := List.mem_finRange _
  have hsome : ((List.finRange K).find? fun i ↦ C.rk i == C.rk ⟨0, hK⟩).isSome :=
    List.find?_isSome.mpr ⟨⟨0, hK⟩, List.mem_finRange _, beq_self_eq_true _⟩
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hsome
  exact List.ne_nil_of_mem (List.mem_filterMap.mpr ⟨C.rk ⟨0, hK⟩, hmem, ha⟩)

private lemma cellReps_pairwise_rk {K M N_S N_U : ℕ} (C : CellRegion K M N_S N_U) :
    (cellReps C).Pairwise (fun a b ↦ C.rk a < C.rk b) := by
  refine list_pairwise_filterMap _ (fun r₁ r₂ a₁ a₂ hr h₁ h₂ ↦ ?_) (pairwise_finRange K)
  have e₁ : C.rk a₁ = r₁ := beq_iff_eq.mp (List.find?_some (p := fun i ↦ C.rk i == r₁) h₁)
  have e₂ : C.rk a₂ = r₂ := beq_iff_eq.mp (List.find?_some (p := fun i ↦ C.rk i == r₂) h₂)
  rwa [e₁, e₂]

private lemma cellReps_exists_rk {K M N_S N_U : ℕ} (C : CellRegion K M N_S N_U) (i : Fin K) :
    ∃ a ∈ cellReps C, C.rk a = C.rk i := by
  have hsome : ((List.finRange K).find? fun j ↦ C.rk j == C.rk i).isSome :=
    List.find?_isSome.mpr ⟨i, List.mem_finRange i, beq_self_eq_true _⟩
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hsome
  exact ⟨a, List.mem_filterMap.mpr ⟨C.rk i, List.mem_finRange _, ha⟩,
    beq_iff_eq.mp (List.find?_some (p := fun j ↦ C.rk j == C.rk i) ha)⟩

private lemma adjPairs_mem {α : Type*} :
    ∀ {l : List α} {a b : α}, (a, b) ∈ adjPairs l → a ∈ l ∧ b ∈ l
  | [], _, _, h | [_], _, _, h => by simp [adjPairs] at h
  | x :: y :: t, a, b, h => by
    simp only [adjPairs, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h'
    · exact ⟨by simp, by simp⟩
    · obtain ⟨ha, hb⟩ := adjPairs_mem h'
      exact ⟨List.mem_cons_of_mem x ha, List.mem_cons_of_mem x hb⟩

private lemma adjPairs_map {α β : Type*} (f : α → β) :
    ∀ l : List α, adjPairs (l.map f) = (adjPairs l).map fun p ↦ (f p.1, f p.2)
  | [] | [_] => rfl
  | a :: b :: t => by
    change (f a, f b) :: adjPairs ((b :: t).map f) =
      (f a, f b) :: (adjPairs (b :: t)).map fun p ↦ (f p.1, f p.2)
    rw [adjPairs_map f (b :: t)]

private lemma adjPairs_no_between {γ : Type*} {K : ℕ} (g : γ → Fin K) :
    ∀ (m : List γ) (a b : γ), m.Pairwise (fun x y ↦ g x < g y) →
      (a, b) ∈ adjPairs m → ∀ c ∈ m, ¬ (g a < g c ∧ g c < g b)
  | [], _, _, _, h, _, _ | [_], _, _, _, h, _, _ => by simp [adjPairs] at h
  | _ :: y :: t, a, b, hpw, hadj, c, hc => by
    obtain ⟨hx, hyt⟩ := List.pairwise_cons.mp hpw
    obtain ⟨hy, _⟩ := List.pairwise_cons.mp hyt
    simp only [adjPairs, List.mem_cons, Prod.mk.injEq] at hadj
    rcases hadj with ⟨rfl, rfl⟩ | hadj'
    · rcases List.mem_cons.mp hc with rfl | hc'
      · omega
      · rcases List.mem_cons.mp hc' with rfl | hct
        · omega
        · have := hy c hct; omega
    · rcases List.mem_cons.mp hc with rfl | hc'
      · have := hx _ (adjPairs_mem hadj').1; omega
      · exact adjPairs_no_between g (y :: t) a b hyt hadj' c hc'

private lemma cellReps_no_between {K M N_S N_U : ℕ} (C : CellRegion K M N_S N_U)
    {a b : Fin K} (hadj : (a, b) ∈ adjPairs (cellReps C)) (i : Fin K) :
    ¬ (C.rk a < C.rk i ∧ C.rk i < C.rk b) := by
  obtain ⟨c, hc, hrc⟩ := cellReps_exists_rk C i; rw [← hrc]
  exact adjPairs_no_between C.rk (cellReps C) a b (cellReps_pairwise_rk C) hadj c hc

private lemma list_head_le_of_mem_pairwise :
    ∀ {l : List ℤ} (hne : l ≠ []), l.Pairwise (· ≤ ·) → ∀ x ∈ l, l.head hne ≤ x
  | [], hne, _, _, _ => absurd rfl hne
  | _ :: _, _, hpw, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact le_rfl
    · exact (List.pairwise_cons.mp hpw).1 x hxt

private lemma list_le_getLast_of_mem_pairwise :
    ∀ {l : List ℤ} (hne : l ≠ []), l.Pairwise (· ≤ ·) → ∀ x ∈ l, x ≤ l.getLast hne
  | [], hne, _, _, _ => absurd rfl hne
  | [_], _, _, x, hx => by simp only [List.mem_singleton] at hx; subst hx; exact le_rfl
  | _ :: b :: t, hne, hpw, x, hx => by
    have hpw_tail : (b :: t).Pairwise (· ≤ ·) := (List.pairwise_cons.mp hpw).2
    have hlast := list_le_getLast_of_mem_pairwise (List.cons_ne_nil b t) hpw_tail
    change x ≤ (b :: t).getLast (List.cons_ne_nil b t)
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact ((List.pairwise_cons.mp hpw).1 b (by simp)).trans (hlast b (by simp))
    · exact hlast x hxt

private lemma fin_snoc_append_comp {α : Type*} {r k : ℕ} (v₀ : Fin r → α) (xs : Fin k → α) (y : α) :
    (@Fin.snoc _ (fun _ ↦ α) (Fin.append v₀ xs) y) ∘ Fin.cast (add_assoc r k 1).symm =
      Fin.append v₀ (@Fin.snoc _ (fun _ ↦ α) xs y) := by
  ext i; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
  · have : Fin.cast (add_assoc r k 1).symm (Fin.castAdd (k + 1) a) =
        (Fin.castAdd k a).castSucc := by ext; simp
    rw [Function.comp_apply, this, Fin.snoc_castSucc, Fin.append_left, Fin.append_left]
  · cases b using Fin.lastCases with
    | last =>
      have : Fin.cast (add_assoc r k 1).symm (Fin.natAdd r (Fin.last k)) = Fin.last (r + k) := by
        ext; simp
      rw [Function.comp_apply, this, Fin.snoc_last, Fin.append_right, Fin.snoc_last]
    | cast b' =>
      have : Fin.cast (add_assoc r k 1).symm (Fin.natAdd r b'.castSucc) =
          (Fin.natAdd r b').castSucc := by ext; simp
      rw [Function.comp_apply, this, Fin.snoc_castSucc, Fin.append_right, Fin.append_right,
        Fin.snoc_castSucc]

private lemma eval_castFin_snoc_iff {r k : ℕ} {φ : IntQFFormula (r + (k + 1))}
    {v₀ : Fin r → ℤ} {xs : Fin k → ℕ} {y : ℕ} :
    (φ.castFin (add_assoc r k 1)).eval (Fin.snoc (Fin.append v₀ (Nat.cast ∘ xs)) (y : ℤ)) ↔
      φ.eval (Fin.append v₀ (Nat.cast ∘ @Fin.snoc _ (fun _ ↦ ℕ) xs y)) := by
  rw [IntQFFormula.eval_castFin]
  have hcomp2 : (Nat.cast ∘ @Fin.snoc _ (fun _ ↦ ℕ) xs y : Fin (k + 1) → ℤ) =
      @Fin.snoc _ (fun _ ↦ ℤ) (fun j ↦ (xs j : ℤ)) (y : ℤ) := by
    ext j; cases j using Fin.lastCases <;> simp
  exact iff_of_eq (congrArg φ.eval
    (hcomp2 ▸ fin_snoc_append_comp v₀ (fun j ↦ (xs j : ℤ)) (y : ℤ)))

private lemma eval_rename_snoc_eq {r k : ℕ} {P : MvPolynomial (Fin (r + (k + 1))) ℚ}
    {v₀ : Fin r → ℚ} {xs : Fin k → ℕ} {y : ℕ} :
    (MvPolynomial.rename (Fin.cast (add_assoc r k 1)) P).eval
        (Fin.snoc (Fin.append v₀ (fun j ↦ (xs j : ℚ))) (y : ℚ)) =
      P.eval (Fin.append v₀ (fun j ↦ ((@Fin.snoc _ (fun _ ↦ ℕ) xs y) j : ℚ))) := by
  rw [MvPolynomial.eval_rename]
  have hcomp2 : (fun j : Fin (k + 1) ↦ ((@Fin.snoc _ (fun _ ↦ ℕ) xs y) j : ℚ)) =
      @Fin.snoc _ (fun _ ↦ ℚ) (fun j ↦ (xs j : ℚ)) (y : ℚ) := by
    ext j; cases j using Fin.lastCases <;> simp
  exact congrArg (MvPolynomial.eval · P)
    (hcomp2 ▸ fin_snoc_append_comp v₀ (fun j ↦ (xs j : ℚ)) (y : ℚ))

private lemma cellFormula_dvd_remE {m M : ℕ} {hM : 0 < M} {E S : List (IntAffExpr m)}
    {U : List (IntAffAtom m)} {C : CellRegion E.length M S.length U.length} {v : Fin m → ℤ}
    (hC : (cellFormula hM E S U C).eval v) (a : Fin E.length) :
    (M : ℤ) ∣ E[a].eval v - (C.remE a : ℤ) := by
  dsimp only [cellFormula] at hC
  have := (IntQFFormula.eval_conj _ _).mp hC.2.2.1 _ (List.mem_map_of_mem (List.mem_finRange a))
  simpa only [IntQFFormula.eval_atom, IntAffAtom.eval_dvd, IntAffExpr.eval_sub,
    IntAffExpr.eval_constExpr] using this

private noncomputable def polyOfCell {m M : ℕ} (P' : MvPolynomial (Fin (m + 1)) ℚ) (L : ℤ)
    (E S : List (IntAffExpr m)) (U : List (IntAffAtom m)) (ψ : IntQFFormula (m + 1))
    (C : CellRegion E.length M S.length U.length) : MvPolynomial (Fin m) ℚ :=
  let sTerm := ((cellReps C).map fun a ↦
    if evalAbstract E S U C (fun i ↦ compare (C.rk a) (C.rk i)) (C.remE a : ℤ) ψ
    then (mvPolyToPolyLast m P').eval (MvPolynomial.C ((L : ℚ)⁻¹) * E[a].toMvPolyRat) else 0).sum
  let iTerm := ((adjPairs (cellReps C)).map fun p ↦ ∑ ρ : Fin M,
    if evalAbstract E S U C (fun i ↦ if C.rk i ≤ C.rk p.1 then .gt else .lt) (ρ.val : ℤ) ψ then
      let A_mv := MvPolynomial.C ((M : ℚ)⁻¹) *
        (E[p.1].toMvPolyRat - MvPolynomial.C (C.remE p.1 : ℚ)) +
        MvPolynomial.C (if (ρ.val : ℤ) ≤ (C.remE p.1 : ℤ) then (1 : ℚ) else 0)
      let B_mv := MvPolynomial.C ((M : ℚ)⁻¹) *
        (E[p.2].toMvPolyRat - MvPolynomial.C (C.remE p.2 : ℚ)) +
        MvPolynomial.C (if (ρ.val : ℤ) < (C.remE p.2 : ℤ) then (1 : ℚ) else 0)
      sumPolyLast P' ((M : ℚ) / (L : ℚ)) ((ρ.val : ℚ) / (L : ℚ)) A_mv B_mv
    else 0).sum
  sTerm + iTerm

private lemma polyOfCell_sTerm_eval {m M : ℕ} (hM : 0 < M) (P' : MvPolynomial (Fin (m + 1)) ℚ)
    (L : ℤ) {E S : List (IntAffExpr m)} {U : List (IntAffAtom m)} {ψ : IntQFFormula (m + 1)}
    (hψ_unit : ψ.isUnitLastCoeff) (hE_sub : ψ.boundaryExprsAux ⊆ E) (hS_sub : ψ.dvdShifts ⊆ S)
    (hU_sub : ψ.uFreeAtoms ⊆ U) (hM_dvd : ∀ d ∈ ψ.dvdModuli, (d : ℤ) ∣ (M : ℤ))
    {v : Fin m → ℤ} {v_rat : Fin m → ℚ} (hv_rat : ∀ i : Fin m, v_rat i = (v i : ℚ))
    (hfin_u : {u : ℤ | ψ.eval (Fin.snoc v u)}.Finite) :
    let C := cellOf hM E S U v
    let g : ℤ → ℚ := fun u ↦ if u ∈ hfin_u.toFinset then
      P'.eval (Fin.snoc v_rat ((u : ℚ) / (L : ℚ))) else 0
    (((cellReps C).map fun a ↦ g (E[a].eval v)).sum) =
      (((cellReps C).map fun a ↦
        if evalAbstract E S U C (fun i ↦ compare (C.rk a) (C.rk i)) (C.remE a : ℤ) ψ
        then (mvPolyToPolyLast m P').eval (MvPolynomial.C ((L : ℚ)⁻¹) * E[a].toMvPolyRat)
        else 0).sum).eval v_rat := by
  intro C g
  have hC : (cellFormula hM E S U C).eval v := cellOf_eval hM E S U v
  have hord := cellFormula_ord_rel hC
  rw [map_list_sum, List.map_map]
  congr 1; apply List.map_congr_left; intro a _
  have hsgn : ∀ i : Fin E.length,
      compare (C.rk a) (C.rk i) = compare (E[a].eval v) (E[i].eval v) := by
    intro i
    rcases lt_trichotomy (C.rk a) (C.rk i) with hlt | heq | hgt
    · rw [compare_lt_iff_lt.mpr hlt, compare_lt_iff_lt.mpr ((hord a i).2.mp hlt)]
    · rw [compare_eq_iff_eq.mpr heq, compare_eq_iff_eq.mpr ((hord a i).1.mp heq)]
    · rw [compare_gt_iff_gt.mpr hgt, compare_gt_iff_gt.mpr ((hord i a).2.mp hgt)]
  have hev_eq := eval_iff_evalAbstract hC hsgn (cellFormula_dvd_remE hC a)
    hψ_unit hE_sub hS_sub hU_sub hM_dvd
  dsimp only [Function.comp_def, g]
  rw [apply_ite (MvPolynomial.eval v_rat), map_zero (MvPolynomial.eval v_rat)]
  by_cases hbool : evalAbstract E S U C (fun i ↦ compare (C.rk a) (C.rk i)) (C.remE a : ℤ) ψ = true
  · have hmem : E[a].eval v ∈ hfin_u.toFinset := (Set.Finite.mem_toFinset _).mpr (hev_eq.mpr hbool)
    simp only [hmem, hbool, ↓reduceIte]
    rw [← Polynomial.eval₂_hom, ← eval_mvPolyToPolyLast, Polynomial.eval_map]
    congr 1; simp only [map_mul, MvPolynomial.eval_C, div_eq_inv_mul]
    congr 1; rw [show v_rat = fun i ↦ (v i : ℚ) from funext hv_rat, IntAffExpr.eval_toMvPolyRat]
  · have hmem : E[a].eval v ∉ hfin_u.toFinset := fun hm ↦
      hbool (hev_eq.mp ((Set.Finite.mem_toFinset _).mp hm))
    simp only [hmem, hbool, ↓reduceIte, Bool.false_eq_true]

private lemma eval_endpoint_mvPoly {m M : ℕ} (hM : 0 < M) (e : IntAffExpr m) (r : Fin M)
    {v : Fin m → ℤ} {v_rat : Fin m → ℚ} (hv_rat : ∀ i : Fin m, v_rat i = (v i : ℚ))
    (hr : (r.val : ℤ) = e.eval v % (M : ℤ)) (p : Prop) [Decidable p] :
    (MvPolynomial.C ((M : ℚ)⁻¹) * (e.toMvPolyRat - MvPolynomial.C (r.val : ℚ)) +
      MvPolynomial.C (if p then (1 : ℚ) else 0)).eval v_rat =
      (((e.eval v - e.eval v % (M : ℤ)) / (M : ℤ) + if p then (1 : ℤ) else 0 : ℤ) : ℚ) := by
  have hev : e.toMvPolyRat.eval v_rat = (e.eval v : ℚ) := by
    rw [show v_rat = fun i ↦ (v i : ℚ) from funext hv_rat, IntAffExpr.eval_toMvPolyRat]
  have hrQ : (r.val : ℚ) = ((e.eval v % (M : ℤ) : ℤ) : ℚ) := by exact_mod_cast hr
  have hsub : (e.eval v : ℚ) - ((e.eval v % (M : ℤ) : ℤ) : ℚ) =
      (M : ℚ) * (((e.eval v - e.eval v % (M : ℤ)) / (M : ℤ) : ℤ) : ℚ) := by
    have hZ : e.eval v - e.eval v % (M : ℤ) =
        (M : ℤ) * ((e.eval v - e.eval v % (M : ℤ)) / (M : ℤ)) := by
      linarith [int_mul_ediv_add_emod_sub (e.eval v) (M : ℤ)]
    exact_mod_cast hZ
  rw [map_add, map_mul, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_C, MvPolynomial.eval_C,
    hev, hrQ, hsub, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hM.ne'), one_mul]
  split_ifs <;> push_cast <;> ring

private lemma polyOfCell_iTerm_eval {m M : ℕ} (hM : 0 < M) (P' : MvPolynomial (Fin (m + 1)) ℚ)
    (L : ℤ) {E S : List (IntAffExpr m)} {U : List (IntAffAtom m)} {ψ : IntQFFormula (m + 1)}
    (hψ_unit : ψ.isUnitLastCoeff) (hE_sub : ψ.boundaryExprsAux ⊆ E) (hS_sub : ψ.dvdShifts ⊆ S)
    (hU_sub : ψ.uFreeAtoms ⊆ U) (hM_dvd : ∀ d ∈ ψ.dvdModuli, (d : ℤ) ∣ (M : ℤ))
    {v : Fin m → ℤ} {v_rat : Fin m → ℚ} (hv_rat : ∀ i : Fin m, v_rat i = (v i : ℚ))
    (hfin_u : {u : ℤ | ψ.eval (Fin.snoc v u)}.Finite) :
    let C := cellOf hM E S U v
    let g := fun u : ℤ ↦ if u ∈ hfin_u.toFinset then
      P'.eval (Fin.snoc v_rat ((u : ℚ) / (L : ℚ))) else 0
    (((adjPairs (cellReps C)).map fun p ↦ ∑ u ∈ Ioo (E[p.1].eval v) (E[p.2].eval v), g u).sum) =
      (((adjPairs (cellReps C)).map fun p ↦ ∑ ρ : Fin M,
        if evalAbstract E S U C (fun i ↦ if C.rk i ≤ C.rk p.1 then .gt else .lt) (ρ.val : ℤ) ψ
        then sumPolyLast P' ((M : ℚ) / (L : ℚ)) ((ρ.val : ℚ) / (L : ℚ))
          (MvPolynomial.C ((M : ℚ)⁻¹) * (E[p.1].toMvPolyRat - MvPolynomial.C (C.remE p.1 : ℚ)) +
            MvPolynomial.C (if (ρ.val : ℤ) ≤ (C.remE p.1 : ℤ) then (1 : ℚ) else 0))
          (MvPolynomial.C ((M : ℚ)⁻¹) * (E[p.2].toMvPolyRat - MvPolynomial.C (C.remE p.2 : ℚ)) +
            MvPolynomial.C (if (ρ.val : ℤ) < (C.remE p.2 : ℤ) then (1 : ℚ) else 0))
        else 0).sum).eval v_rat := by
  intro C g
  have hC : (cellFormula hM E S U C).eval v := cellOf_eval hM E S U v
  have hord := cellFormula_ord_rel hC
  have hreps_rk_pw : (cellReps C).Pairwise (fun a b ↦ C.rk a < C.rk b) := cellReps_pairwise_rk C
  rw [map_list_sum, List.map_map]
  congr 1; apply List.map_congr_left; rintro ⟨a, b⟩ hadj
  have hab : E[a].eval v < E[b].eval v := by
    have ha_lt_b : C.rk a < C.rk b := by
      have : ∀ (l : List (Fin E.length)), l.Pairwise (fun x y ↦ C.rk x < C.rk y) →
          ∀ p ∈ adjPairs l, C.rk p.1 < C.rk p.2 := by
        intro l hl; induction l with
        | nil => simp [adjPairs]
        | cons x t iht => cases t with
          | nil => simp [adjPairs]
          | cons y t' =>
            rintro p hp; rcases List.mem_cons.mp hp with rfl | hp'
            · exact (List.pairwise_cons.mp hl).1 y (by simp)
            · exact iht (List.pairwise_cons.mp hl).2 p hp'
      exact this (cellReps C) hreps_rk_pw (a, b) hadj
    exact (hord a b).2.mp ha_lt_b
  dsimp only [Function.comp_def]
  rw [sum_Ioo_mod_split hM g, map_sum]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  have hrA : (C.remE a : ℤ) = E[a].eval v % (M : ℤ) :=
    mod_eq_fin_val_of_dvd_sub hM (cellFormula_dvd_remE hC a)
  have hrB : (C.remE b : ℤ) = E[b].eval v % (M : ℤ) :=
    mod_eq_fin_val_of_dvd_sub hM (cellFormula_dvd_remE hC b)
  set loZ : ℤ := (E[a].eval v - E[a].eval v % (M : ℤ)) / (M : ℤ) +
    if (ρ.val : ℤ) ≤ E[a].eval v % (M : ℤ) then 1 else 0
  set hiZ : ℤ := (E[b].eval v - E[b].eval v % (M : ℤ)) / (M : ℤ) +
    if (ρ.val : ℤ) < E[b].eval v % (M : ℤ) then 1 else 0
  have hlo_hi : loZ ≤ hiZ := mod_interval_lo_le_hi hM hab ρ
  have hA_mv := (eval_endpoint_mvPoly hM E[a] (C.remE a) hv_rat hrA
    ((ρ.val : ℤ) ≤ (C.remE a : ℤ))).trans (by simp only [hrA]; rfl)
  have hB_mv := (eval_endpoint_mvPoly hM E[b] (C.remE b) hv_rat hrB
    ((ρ.val : ℤ) < (C.remE b : ℤ))).trans (by simp only [hrB]; rfl)
  have hmem_iff : ∀ t ∈ Ico loZ hiZ,
      ((M : ℤ) * t + (ρ.val : ℤ) ∈ hfin_u.toFinset) ↔
        evalAbstract E S U C (fun i ↦ if C.rk i ≤ C.rk a then .gt else .lt)
          (ρ.val : ℤ) ψ = true := by
    intro t ht
    set u := (M : ℤ) * t + (ρ.val : ℤ)
    have hu_oo : u ∈ Ioo (E[a].eval v) (E[b].eval v) := by
      simp only [mem_Ico] at ht
      have hMpos : (0 : ℤ) < M := Int.natCast_pos.mpr hM
      have hρM : (ρ.val : ℤ) < (M : ℤ) := Int.ofNat_lt.mpr ρ.isLt
      have hAeq := int_mul_ediv_add_emod_sub (E[a].eval v) (M : ℤ)
      have hBeq := int_mul_ediv_add_emod_sub (E[b].eval v) (M : ℤ)
      set qA := (E[a].eval v - E[a].eval v % (M : ℤ)) / (M : ℤ)
      set qB := (E[b].eval v - E[b].eval v % (M : ℤ)) / (M : ℤ)
      simp only [mem_Ioo, u]; dsimp only [loZ, hiZ] at ht
      rcases ht with ⟨ht₁, ht₂⟩
      constructor
      · split_ifs at ht₁ with hρa
        · have hmul : (M : ℤ) * qA + (M : ℤ) ≤ (M : ℤ) * t := by nlinarith
          omega
        · have hmul : (M : ℤ) * qA ≤ (M : ℤ) * t := by nlinarith
          have hgt : E[a].eval v % (M : ℤ) < (ρ.val : ℤ) := lt_of_not_ge hρa
          omega
      · split_ifs at ht₂ with hρb
        · have hmul : (M : ℤ) * t ≤ (M : ℤ) * qB := by nlinarith
          omega
        · have hmul : (M : ℤ) * t + (M : ℤ) ≤ (M : ℤ) * qB := by nlinarith
          have hle : E[b].eval v % (M : ℤ) ≤ (ρ.val : ℤ) := not_lt.mp hρb
          omega
    simp only [mem_Ioo] at hu_oo
    have hsgn : ∀ i : Fin E.length,
        (if C.rk i ≤ C.rk a then Ordering.gt else .lt) = compare u (E[i].eval v) := by
      intro i; split_ifs with hia
      · refine (compare_gt_iff_gt.mpr ?_).symm
        rcases eq_or_lt_of_le hia with heq | hlt
        · rw [(hord i a).1.mp heq]; exact hu_oo.1
        · exact ((hord i a).2.mp hlt).trans hu_oo.1
      · refine (compare_lt_iff_lt.mpr ?_).symm
        have hai : C.rk a < C.rk i := lt_of_not_ge hia
        have hbi : C.rk b ≤ C.rk i := by
          by_contra hlt; rw [not_le] at hlt
          exact cellReps_no_between C hadj i ⟨hai, hlt⟩
        rcases eq_or_lt_of_le hbi with heq | hlt
        · rw [← (hord b i).1.mp heq]; exact hu_oo.2
        · exact hu_oo.2.trans ((hord b i).2.mp hlt)
    have hremU : (M : ℤ) ∣ u - (ρ.val : ℤ) := ⟨t, by simp only [u]; ring⟩
    rw [Set.Finite.mem_toFinset]
    exact eval_iff_evalAbstract hC hsgn hremU hψ_unit hE_sub hS_sub hU_sub hM_dvd
  rw [apply_ite (MvPolynomial.eval v_rat), map_zero (MvPolynomial.eval v_rat)]
  by_cases hbool : evalAbstract E S U C (fun i ↦ if C.rk i ≤ C.rk a then .gt else .lt)
      (ρ.val : ℤ) ψ = true
  · simp only [hbool, ↓reduceIte]
    rw [eval_sumPolyLast _ _ _ _ _ v_rat hA_mv hB_mv hlo_hi]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    simp only [g, (hmem_iff t ht).mpr hbool, ↓reduceIte]
    congr 3; push_cast; ring
  · simp only [hbool, ↓reduceIte, Bool.false_eq_true]
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    have hnot : (M : ℤ) * t + (ρ.val : ℤ) ∉ hfin_u.toFinset := fun hm ↦
      hbool ((hmem_iff t ht).mp hm)
    simp only [g, hnot, ↓reduceIte]

private lemma sum_fiber_eq_eval_polyOfCell {m M : ℕ} (hM : 0 < M) (L : ℤ)
    (P' : MvPolynomial (Fin (m + 1)) ℚ) (ψ : IntQFFormula (m + 1))
    (hψ_unit : ψ.isUnitLastCoeff) (hψ_nn : ∀ (v : Fin m → ℤ) (u : ℤ), ψ.eval (Fin.snoc v u) → 0 ≤ u)
    (E S : List (IntAffExpr m)) (hE_len : 0 < E.length) (hE0 : (E[0]'hE_len) = 0)
    (U : List (IntAffAtom m))
    (hE_sub : ψ.boundaryExprsAux ⊆ E) (hS_sub : ψ.dvdShifts ⊆ S) (hU_sub : ψ.uFreeAtoms ⊆ U)
    (hM_dvd : ∀ d ∈ ψ.dvdModuli, (d : ℤ) ∣ (M : ℤ))
    (v : Fin m → ℤ) (v_rat : Fin m → ℚ) (hv_rat : ∀ i : Fin m, v_rat i = (v i : ℚ))
    (hfin_u : {u : ℤ | ψ.eval (Fin.snoc v u)}.Finite) :
    ∑ u ∈ hfin_u.toFinset, P'.eval (Fin.snoc v_rat ((u : ℚ) / (L : ℚ))) =
      (polyOfCell P' L E S U ψ (cellOf hM E S U v)).eval v_rat := by
  have hMpos : (0 : ℤ) < (M : ℤ) := Int.natCast_pos.mpr hM
  set C := cellOf hM E S U v
  have hC : (cellFormula hM E S U C).eval v := cellOf_eval hM E S U v
  have hord := cellFormula_ord_rel hC
  let reps := cellReps C
  have hreps_ne : reps ≠ [] := cellReps_nonempty hE_len C
  have hreps_rk_pw : reps.Pairwise (fun a b ↦ C.rk a < C.rk b) := cellReps_pairwise_rk C
  have hreps_val_pw : (reps.map fun a ↦ E[a].eval v).Pairwise (· < ·) :=
    List.pairwise_map.mpr (hreps_rk_pw.imp fun h ↦ (hord _ _).2.mp h)
  have hreps_val_le : (reps.map fun a ↦ E[a].eval v).Pairwise (· ≤ ·) :=
    hreps_val_pw.imp fun h ↦ le_of_lt h
  have hreps_val_ne : reps.map (fun a ↦ E[a].eval v) ≠ [] := by simp [hreps_ne]
  let headV := (reps.map fun a ↦ E[a].eval v).head hreps_val_ne
  let lastV := (reps.map fun a ↦ E[a].eval v).getLast hreps_val_ne
  have hhead_le_all : ∀ i : Fin E.length, headV ≤ E[i].eval v := fun i ↦ by
    obtain ⟨a, ha, hria⟩ := cellReps_exists_rk C i
    rw [← (hord a i).1.mp hria]
    exact list_head_le_of_mem_pairwise hreps_val_ne hreps_val_le _ (List.mem_map_of_mem ha)
  have hall_le_last : ∀ i : Fin E.length, E[i].eval v ≤ lastV := fun i ↦ by
    obtain ⟨a, ha, hria⟩ := cellReps_exists_rk C i
    rw [← (hord a i).1.mp hria]
    exact list_le_getLast_of_mem_pairwise hreps_val_ne hreps_val_le _ (List.mem_map_of_mem ha)
  have htop : ∀ ρ : Fin M, evalAbstract E S U C (fun _ ↦ .gt) (ρ.val : ℤ) ψ = false := by
    intro ρ; by_contra htrue; simp only [Bool.not_eq_false] at htrue
    set B : ℕ := (max lastV 0).natAbs + 1
    let fseq : ℕ → ℤ := fun t ↦ (M : ℤ) * ((B + t : ℕ) : ℤ) + (ρ.val : ℤ)
    have hmem_seq : ∀ t : ℕ, fseq t ∈ hfin_u.toFinset := fun t ↦ by
      rw [Set.Finite.mem_toFinset]
      have hgt : lastV < fseq t := by
        have h1 : lastV < (B : ℤ) := by omega
        have h2 : (B : ℤ) ≤ ((B + t : ℕ) : ℤ) := by exact_mod_cast Nat.le_add_right B t
        have h3 : ((B + t : ℕ) : ℤ) ≤ (M : ℤ) * ((B + t : ℕ) : ℤ) :=
          le_mul_of_one_le_left (Nat.cast_nonneg _) (by omega)
        have h4 : (0 : ℤ) ≤ ρ.val := Int.natCast_nonneg _
        dsimp only [fseq]; linarith
      have hsgn : ∀ i : Fin E.length, (Ordering.gt : Ordering) = compare (fseq t) (E[i].eval v) :=
        fun i ↦ (compare_gt_iff_gt.mpr (lt_of_le_of_lt (hall_le_last i) hgt)).symm
      exact (eval_iff_evalAbstract hC hsgn ⟨((B + t : ℕ) : ℤ), by dsimp only [fseq]; ring⟩
        hψ_unit hE_sub hS_sub hU_sub hM_dvd).mpr htrue
    have hinj : Function.Injective fseq := fun t₁ t₂ heq ↦ by
      dsimp only [fseq] at heq
      have := mul_left_cancel₀ hMpos.ne' (show (M : ℤ) * ((B + t₁ : ℕ) : ℤ) =
        (M : ℤ) * ((B + t₂ : ℕ) : ℤ) by linarith)
      omega
    exact (Set.infinite_range_of_injective hinj).not_finite
      (hfin_u.subset fun _ ⟨t, ht⟩ ↦ ht ▸ (Set.Finite.mem_toFinset _).mp (hmem_seq t))
  have hFu_sub : hfin_u.toFinset ⊆ Icc headV lastV := by
    intro u hu; rw [Set.Finite.mem_toFinset] at hu
    have hE0_eval : (E[0]'hE_len).eval v = 0 := by rw [hE0]; exact IntAffExpr.eval_zero v
    have hlow : headV ≤ u := (hhead_le_all ⟨0, hE_len⟩).trans
      (by have := hψ_nn v u hu; change (E[0]'hE_len).eval v ≤ u; omega)
    have hhi : u ≤ lastV := by
      by_contra hgt; rw [not_le] at hgt
      let ρ : Fin M := ⟨(u % (M : ℤ)).toNat,
        (Int.toNat_lt (Int.emod_nonneg u hMpos.ne')).mpr (Int.emod_lt_of_pos u hMpos)⟩
      have hsgn : ∀ i : Fin E.length, (Ordering.gt : Ordering) = compare u (E[i].eval v) :=
        fun i ↦ (compare_gt_iff_gt.mpr (lt_of_le_of_lt (hall_le_last i) hgt)).symm
      have hrem : (M : ℤ) ∣ u - (ρ.val : ℤ) := ⟨u / (M : ℤ), by
        dsimp only [ρ]; rw [Int.toNat_of_nonneg (Int.emod_nonneg u hMpos.ne'), Int.emod_def]; ring⟩
      have hev := (eval_iff_evalAbstract hC hsgn hrem hψ_unit hE_sub hS_sub hU_sub hM_dvd).mp hu
      simp [htop ρ] at hev
    exact mem_Icc.mpr ⟨hlow, hhi⟩
  let g : ℤ → ℚ := fun u ↦ if u ∈ hfin_u.toFinset then
    P'.eval (Fin.snoc v_rat ((u : ℚ) / (L : ℚ))) else 0
  have hs := polyOfCell_sTerm_eval hM P' L hψ_unit hE_sub hS_sub hU_sub hM_dvd hv_rat hfin_u
  have hi := polyOfCell_iTerm_eval hM P' L hψ_unit hE_sub hS_sub hU_sub hM_dvd hv_rat hfin_u
  have h1 : ∑ u ∈ hfin_u.toFinset, P'.eval (Fin.snoc v_rat ((u : ℚ) / (L : ℚ))) =
      ∑ u ∈ Icc headV lastV, g u :=
    (Finset.sum_congr rfl fun u hu ↦ by dsimp only [g]; rw [ite_eq_left hu]).trans
      (Finset.sum_subset hFu_sub fun u _ hu ↦ by dsimp only [g]; rw [ite_eq_right hu])
  have h2 := sum_Icc_eq_map_adjPairs (reps.map fun a ↦ E[a].eval v) hreps_val_ne hreps_val_pw g
  rw [h1, h2]
  dsimp only [polyOfCell, reps] at hs hi ⊢
  rw [map_add, adjPairs_map, List.map_map, List.map_map]
  exact congrArg₂ (· + ·) hs hi

/-- **Woods' parametric weighted-sum theorem** for quantifier-free integer linear arithmetic
formulas over `ℕ`: if for all `n ≥ N₀` the `n`-fiber of `φ(c(n), x)` in `ℕ^k` is finite, then
summing any rational polynomial `P(c(n), x)` over the fiber yields an eventually quasi-polynomial
sequence over `ℚ`. -/
theorem IntQFFormula.eventuallyIsQuasiPolynomial_sum_fiber {r k : ℕ} (c : Fin r → ℤ[X])
    (φ : IntQFFormula (r + k)) (P : MvPolynomial (Fin (r + k)) ℚ) (N₀ : ℕ)
    (hfin : ∀ n : ℕ, N₀ ≤ n →
      {x : Fin k → ℕ |
        φ.eval (Fin.append (fun i ↦ Polynomial.eval (n : ℤ) (c i)) (Nat.cast ∘ x))}.Finite) :
    EventuallyIsQuasiPolynomial ℚ fun n : ℕ ↦
      if h : N₀ ≤ n then
        ∑ x ∈ (hfin n h).toFinset,
          P.eval (Fin.append (fun i ↦ ((Polynomial.eval (n : ℤ) (c i) : ℤ) : ℚ))
            (fun j ↦ (x j : ℚ)))
      else 0 := by
  induction k generalizing r N₀ with
  | zero =>
    have hP := (mvPoly_eval_polyParam_isQuasiPolynomial c
      (MvPolynomial.rename (Fin.cast (Nat.add_zero r)) P)).eventually.eventuallyIsQuasiPolynomial
    have hI := IntQFFormula.eventuallyIsQuasiPolynomial_indicator c (φ.castFin (Nat.add_zero r))
    refine (hI.mul hP).congr_eventually (M := N₀) fun n hn ↦ ?_
    simp only [hn, ↓reduceDIte]
    have hφeq : (φ.castFin (Nat.add_zero r)).eval (fun i ↦ Polynomial.eval (n : ℤ) (c i)) ↔
        φ.eval (Fin.append (fun i ↦ Polynomial.eval (n : ℤ) (c i)) (Nat.cast ∘ Fin.elim0)) := by
      rw [IntQFFormula.eval_castFin]; refine iff_of_eq (congrArg φ.eval (funext fun i ↦ ?_))
      have hi : i = Fin.castAdd 0 (i.cast (Nat.add_zero r)) := Fin.ext rfl
      conv_rhs => rw [hi, Fin.append_left]
    have hPeq : (MvPolynomial.rename (Fin.cast (Nat.add_zero r)) P).eval
        (fun i ↦ ((Polynomial.eval (n : ℤ) (c i) : ℤ) : ℚ)) =
        P.eval (Fin.append (fun i ↦ ((Polynomial.eval (n : ℤ) (c i) : ℤ) : ℚ))
          (fun j ↦ ((Fin.elim0 j : ℕ) : ℚ))) := by
      rw [MvPolynomial.eval_rename]; refine congrArg (MvPolynomial.eval · P) (funext fun i ↦ ?_)
      have hi : i = Fin.castAdd 0 (i.cast (Nat.add_zero r)) := Fin.ext rfl
      rw [Function.comp_apply]; conv_rhs => rw [hi, Fin.append_left]
    rw [show (if (φ.castFin (Nat.add_zero r)).eval (fun i ↦ Polynomial.eval (n : ℤ) (c i))
        then (1 : ℚ) else 0) * (MvPolynomial.rename (Fin.cast (Nat.add_zero r)) P).eval
          (fun i ↦ ((Polynomial.eval (n : ℤ) (c i) : ℤ) : ℚ)) =
        if φ.eval (Fin.append (fun i ↦ Polynomial.eval (n : ℤ) (c i)) (Nat.cast ∘ Fin.elim0))
        then P.eval (Fin.append (fun i ↦ ((Polynomial.eval (n : ℤ) (c i) : ℤ) : ℚ))
          (fun j ↦ ((Fin.elim0 j : ℕ) : ℚ))) else 0 by simp only [hφeq, hPeq]; split_ifs <;> ring]
    by_cases hsat :
        φ.eval (Fin.append (fun i ↦ Polynomial.eval (n : ℤ) (c i)) (Nat.cast ∘ Fin.elim0))
    · have hset : (hfin n hn).toFinset = {Fin.elim0} := by
        ext x; rw [Set.Finite.mem_toFinset, mem_singleton, Subsingleton.elim x Fin.elim0]
        exact ⟨fun _ ↦ rfl, fun _ ↦ hsat⟩
      rw [hset, sum_singleton]; simp only [hsat, ↓reduceIte]
    · have hset : (hfin n hn).toFinset = ∅ := by
        ext x; rw [Set.Finite.mem_toFinset, Subsingleton.elim x Fin.elim0]
        exact ⟨fun h ↦ absurd h hsat, fun h ↦ absurd h (Finset.notMem_empty _)⟩
      rw [hset, sum_empty]; simp only [hsat, ↓reduceIte]
  | succ k ih =>
    set m : ℕ := r + k
    let φ' : IntQFFormula (m + 1) := φ.castFin (add_assoc r k 1)
    let P' : MvPolynomial (Fin (m + 1)) ℚ := MvPolynomial.rename (Fin.cast (add_assoc r k 1)) P
    let φ₀ : IntQFFormula (m + 1) := .and (.atom (.nonneg (.var (Fin.last m)))) φ'
    set L : ℤ := (lcmPos φ₀.lastCoeffs : ℤ)
    have hL : 0 < L := Int.natCast_pos.mpr (lcmPos_pos φ₀.lastCoeffs)
    let ψ : IntQFFormula (m + 1) := scaleVar L hL φ₀
    have hψ_unit : isUnitLastCoeff ψ := isUnitLastCoeff_scaleVar L hL φ₀
    have hφ₀_last : ∀ d ∈ φ₀.lastCoeffs, d ≠ 0 → (d : ℤ) ∣ L := fun d hd hd0 ↦
      Int.natCast_dvd_natCast.mpr (dvd_lcmPos hd hd0)
    let E : List (IntAffExpr m) := 0 :: ψ.boundaryExprsAux
    let S : List (IntAffExpr m) := ψ.dvdShifts
    let U : List (IntAffAtom m) := ψ.uFreeAtoms
    set M : ℕ := lcmPos ψ.dvdModuli
    have hM : 0 < M := lcmPos_pos ψ.dvdModuli
    have hM_dvd : ∀ d ∈ ψ.dvdModuli, (d : ℤ) ∣ (M : ℤ) := fun d hd ↦
      Int.natCast_dvd_natCast.mpr (dvd_lcmPos hd (dvdModuli_pos hd).ne')
    let φ_proj : IntQFFormula m := φ₀.elimLast
    let _ : Fintype (CellRegion E.length M S.length U.length) :=
      cellRegionFintype E.length M S.length U.length
    have hφ₀_ev : ∀ (v : Fin m → ℤ) (y : ℤ),
        φ₀.eval (Fin.snoc v y) ↔ 0 ≤ y ∧ φ'.eval (Fin.snoc v y) := fun v y ↦ by
      dsimp only [φ₀]
      rw [eval_and, eval_atom, IntAffAtom.eval_nonneg, IntAffExpr.eval_var, Fin.snoc_last]
    have hψ_iff : ∀ (v : Fin m → ℤ) (u : ℤ),
        ψ.eval (Fin.snoc v u) ↔ ∃ y : ℤ, u = L * y ∧ 0 ≤ y ∧ φ'.eval (Fin.snoc v y) := by
      intro v u; dsimp only [ψ]; rw [eval_scaleVar]
      exact ⟨fun ⟨⟨y, hy⟩, hsc⟩ ↦ ⟨y, hy, (hφ₀_ev v y).mp ((scaleFormula_eval hL hφ₀_last v y).mp
        (hy ▸ hsc))⟩, fun ⟨y, hy, hy0, hφ'⟩ ↦ ⟨⟨y, hy⟩, hy ▸
        (scaleFormula_eval hL hφ₀_last v y).mpr ((hφ₀_ev v y).mpr ⟨hy0, hφ'⟩)⟩⟩
    have hψ_nn : ∀ (v : Fin m → ℤ) (u : ℤ), ψ.eval (Fin.snoc v u) → 0 ≤ u := fun v u hu ↦ by
      obtain ⟨y, rfl, hy0, _⟩ := (hψ_iff v u).mp hu; exact mul_nonneg hL.le hy0
    have hproj_iff : ∀ (n : ℕ) (xs : Fin k → ℕ),
        φ_proj.eval (Fin.append (fun i ↦ Polynomial.eval (n : ℤ) (c i)) (Nat.cast ∘ xs)) ↔
          ∃ y : ℕ, φ.eval (Fin.append (fun i ↦ Polynomial.eval (n : ℤ) (c i))
            (Nat.cast ∘ @Fin.snoc _ (fun _ ↦ ℕ) xs y)) := by
      intro n xs; dsimp only [φ_proj]; rw [eval_elimLast]
      exact ⟨fun ⟨y, hy⟩ ↦ let ⟨hy1, hy2⟩ := (hφ₀_ev _ y).mp hy
        ⟨y.toNat, eval_castFin_snoc_iff.mp (by rwa [Int.toNat_of_nonneg hy1])⟩,
        fun ⟨y, hy⟩ ↦ ⟨(y : ℤ), (hφ₀_ev _ (y : ℤ)).mpr
          ⟨Int.natCast_nonneg y, eval_castFin_snoc_iff.mpr hy⟩⟩⟩
    have hG_all_fin : ∀ n : ℕ, N₀ ≤ n →
        {xs : Fin k → ℕ | φ_proj.eval
          (Fin.append (fun i ↦ Polynomial.eval (n : ℤ) (c i)) (Nat.cast ∘ xs))}.Finite := by
      intro n hn
      refine ((hfin n hn).image Fin.init).subset fun xs hxs ↦ ?_
      obtain ⟨y, hy⟩ := (hproj_iff n xs).mp hxs
      exact ⟨Fin.snoc xs y, hy, by ext i; simp [Fin.init]⟩
    have hG_fin : ∀ (C : CellRegion E.length M S.length U.length) (n : ℕ), N₀ ≤ n →
        {xs : Fin k → ℕ | (IntQFFormula.and φ_proj (cellFormula hM E S U C)).eval
          (Fin.append (fun i ↦ Polynomial.eval (n : ℤ) (c i)) (Nat.cast ∘ xs))}.Finite :=
      fun C n hn ↦ (hG_all_fin n hn).subset fun _ h ↦ h.1
    have hC_qp : ∀ C ∈ (Finset.univ : Finset (CellRegion E.length M S.length U.length)),
        EventuallyIsQuasiPolynomial ℚ fun n : ℕ ↦
          if h : N₀ ≤ n then
            ∑ xs ∈ (hG_fin C n h).toFinset,
              (polyOfCell P' L E S U ψ C).eval
                (Fin.append (fun i ↦ ((Polynomial.eval (n : ℤ) (c i) : ℤ) : ℚ))
                  (fun j ↦ (xs j : ℚ)))
          else 0 := fun C _ ↦ ih c (IntQFFormula.and φ_proj (cellFormula hM E S U C))
            (polyOfCell P' L E S U ψ C) N₀ (hG_fin C)
    refine (eventuallyIsQuasiPolynomial_sum Finset.univ _ hC_qp).congr_eventually (M := N₀)
      fun n hn ↦ ?_
    simp only [hn, ↓reduceDIte]
    let v₀ : Fin r → ℤ := fun i ↦ Polynomial.eval (n : ℤ) (c i)
    let v₀_rat : Fin r → ℚ := fun i ↦ (v₀ i : ℚ)
    have hFu_fin : ∀ xs : Fin k → ℕ,
        {u : ℤ | ψ.eval (Fin.snoc (Fin.append v₀ (Nat.cast ∘ xs)) u)}.Finite := fun xs ↦ by
      refine ((hfin n hn).image (fun xy ↦ L * (xy (Fin.last k) : ℤ))).subset fun u hu ↦ ?_
      obtain ⟨y, rfl, hy0, hφ'⟩ := (hψ_iff _ u).mp hu
      refine ⟨Fin.snoc xs y.toNat, eval_castFin_snoc_iff.mp
        (by rwa [Int.toNat_of_nonneg hy0]), by simp [Int.toNat_of_nonneg hy0]⟩
    have hcell_sum : ∀ xs ∈ (hG_all_fin n hn).toFinset,
        ∑ u ∈ (hFu_fin xs).toFinset,
            P'.eval (Fin.snoc (Fin.append v₀_rat (fun j ↦ (xs j : ℚ))) ((u : ℚ) / (L : ℚ))) =
          (polyOfCell P' L E S U ψ (cellOf hM E S U (Fin.append v₀ (Nat.cast ∘ xs)))).eval
            (Fin.append v₀_rat (fun j ↦ (xs j : ℚ))) := fun xs _ ↦
      sum_fiber_eq_eval_polyOfCell hM L P' ψ hψ_unit hψ_nn E S (by simp [E]) rfl U
        (List.subset_cons_self _ _) (List.Subset.refl _) (List.Subset.refl _) hM_dvd _ _
        (fun i ↦ Fin.addCases (fun _ ↦ by simp [v₀_rat]) (fun _ ↦ by simp) i) (hFu_fin xs)
    have hbij : ∑ xy ∈ (hfin n hn).toFinset,
          P.eval (Fin.append v₀_rat (fun j ↦ (xy j : ℚ))) =
        ∑ xs ∈ (hG_all_fin n hn).toFinset, ∑ u ∈ (hFu_fin xs).toFinset,
          P'.eval (Fin.snoc (Fin.append v₀_rat (fun j ↦ (xs j : ℚ))) ((u : ℚ) / (L : ℚ))) := by
      rw [Finset.sum_sigma']
      refine Finset.sum_nbij' (fun xy ↦ ⟨Fin.init xy, L * (xy (Fin.last k) : ℤ)⟩)
        (fun p ↦ Fin.snoc p.1 (p.2 / L).toNat) ?_ ?_ ?_ ?_ ?_
      · intro xy hxy; rw [Set.Finite.mem_toFinset] at hxy
        simp only [mem_sigma, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        have hxy_snoc : φ.eval (Fin.append (fun i ↦ Polynomial.eval (n : ℤ) (c i))
            (Nat.cast ∘ @Fin.snoc _ (fun _ ↦ ℕ) (Fin.init xy) (xy (Fin.last k)))) := by
          rwa [Fin.snoc_init_self xy]
        refine ⟨(hproj_iff n (Fin.init xy)).mpr ⟨xy (Fin.last k), hxy_snoc⟩, ?_⟩
        rw [hψ_iff]; refine ⟨(xy (Fin.last k) : ℤ), rfl, Int.natCast_nonneg _,
          eval_castFin_snoc_iff.mpr hxy_snoc⟩
      · rintro ⟨xs, u⟩ hp; simp only [mem_sigma, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hp
        obtain ⟨y, rfl, hy0, hφ'⟩ := (hψ_iff _ u).mp hp.2
        rw [Set.Finite.mem_toFinset]; dsimp only [Set.mem_ofPred_eq]
        rw [Int.mul_ediv_cancel_left _ hL.ne']
        exact eval_castFin_snoc_iff.mp (by rwa [Int.toNat_of_nonneg hy0])
      · intro xy _; dsimp only; rw [Int.mul_ediv_cancel_left _ hL.ne', Int.toNat_natCast,
          Fin.snoc_init_self]
      · rintro ⟨xs, u⟩ hp; simp only [mem_sigma, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hp
        obtain ⟨y, rfl, hy0, _⟩ := (hψ_iff _ u).mp hp.2
        exact Sigma.ext (by ext i; simp [Fin.init])
          (heq_of_eq (by simp [Int.mul_ediv_cancel_left _ hL.ne', Int.toNat_of_nonneg hy0]))
      · intro xy _; dsimp only
        have hlast : ((L * (xy (Fin.last k) : ℤ) : ℤ) : ℚ) / (L : ℚ) = (xy (Fin.last k) : ℚ) := by
          push_cast; exact mul_div_cancel_left₀ _ (Int.cast_ne_zero.mpr hL.ne')
        rw [hlast, eval_rename_snoc_eq, Fin.snoc_init_self]
    rw [hbij]; symm
    calc ∑ xs ∈ (hG_all_fin n hn).toFinset, ∑ u ∈ (hFu_fin xs).toFinset,
            P'.eval (Fin.snoc (Fin.append v₀_rat (fun j ↦ (xs j : ℚ))) ((u : ℚ) / (L : ℚ)))
        = ∑ xs ∈ (hG_all_fin n hn).toFinset,
            (polyOfCell P' L E S U ψ (cellOf hM E S U (Fin.append v₀ (Nat.cast ∘ xs)))).eval
              (Fin.append v₀_rat (fun j ↦ (xs j : ℚ))) := Finset.sum_congr rfl hcell_sum
      _ = ∑ xs ∈ (hG_all_fin n hn).toFinset, ∑ C : CellRegion E.length M S.length U.length,
            if (cellFormula hM E S U C).eval (Fin.append v₀ (Nat.cast ∘ xs)) then
              (polyOfCell P' L E S U ψ C).eval (Fin.append v₀_rat (fun j ↦ (xs j : ℚ))) else 0 :=
          Finset.sum_congr rfl fun xs _ ↦ by
            simp only [cellFormula_eval_iff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      _ = ∑ C : CellRegion E.length M S.length U.length, ∑ xs ∈ (hG_fin C n hn).toFinset,
            (polyOfCell P' L E S U ψ C).eval (Fin.append v₀_rat (fun j ↦ (xs j : ℚ))) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun C _ ↦ ?_
          rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext xs; simp [v₀]) fun _ _ ↦ rfl

/-- **Woods' parametric counting theorem** for quantifier-free integer linear arithmetic formulas
over `ℕ`: if for all `n ≥ N₀` the `n`-fiber `{x : Fin k → ℕ | φ(c(n), x)}` is finite, then
`n ↦ ({x : Fin k → ℕ | φ(c(n), x)}.ncard : ℚ)` is eventually quasi-polynomial over `ℚ`. -/
theorem IntQFFormula.eventuallyIsQuasiPolynomial_ncard_fiber {r k : ℕ} (c : Fin r → ℤ[X])
    (φ : IntQFFormula (r + k)) (N₀ : ℕ)
    (hfin : ∀ n : ℕ, N₀ ≤ n →
      {x : Fin k → ℕ |
        φ.eval (Fin.append (fun i ↦ Polynomial.eval (n : ℤ) (c i)) (Nat.cast ∘ x))}.Finite) :
    EventuallyIsQuasiPolynomial ℚ fun n : ℕ ↦
      ({x : Fin k → ℕ |
        φ.eval (Fin.append (fun i ↦ Polynomial.eval (n : ℤ) (c i)) (Nat.cast ∘ x))}.ncard : ℚ) :=
  (IntQFFormula.eventuallyIsQuasiPolynomial_sum_fiber c φ 1 N₀ hfin).congr_eventually
    (M := N₀) fun n hn ↦ by
      simp only [hn, ↓reduceDIte, map_one, Finset.sum_const, nsmul_eq_mul, mul_one,
        Set.ncard_eq_toFinset_card _ (hfin n hn)]

/-! ### 6. Presburger Formulas, Semilinear Sets, Powers Dichotomy, and Witnesses -/

/-- **Woods' parametric counting theorem** for first-order formulas in `Language.presburger`:
if `{x : Fin k → ℕ | φ.Realize (Fin.append (fun i ↦ (c i).eval n) x)}` is finite for all
`n ≥ N₀`, then its cardinality is an eventually quasi-polynomial sequence over `ℚ`. -/
theorem _root_.FirstOrder.Language.presburger.eventuallyIsQuasiPolynomial_ncard_fiber
    {r k : ℕ} (c : Fin r → ℕ[X]) (φ : Language.presburger.Formula (Fin (r + k))) (N₀ : ℕ)
    (hfin : ∀ n : ℕ, N₀ ≤ n →
      {x : Fin k → ℕ | φ.Realize (Fin.append (fun i ↦ Polynomial.eval n (c i)) x)}.Finite) :
    EventuallyIsQuasiPolynomial ℚ fun n : ℕ ↦
      ({x : Fin k → ℕ |
        φ.Realize (Fin.append (fun i ↦ Polynomial.eval n (c i)) x)}.ncard : ℚ) := by
  let cℤ : Fin r → ℤ[X] := fun i ↦ (c i).map (Nat.castRingHom ℤ)
  let ψ : IntQFFormula (r + k) := (IntPresFormula.ofPresburgerFormula φ).elimQuantifiers
  have hset : ∀ n : ℕ,
      {x : Fin k → ℕ |
        ψ.eval (Fin.append (fun i ↦ Polynomial.eval (n : ℤ) (cℤ i)) (Nat.cast ∘ x))} =
      {x : Fin k → ℕ | φ.Realize (Fin.append (fun i ↦ Polynomial.eval n (c i)) x)} := by
    intro n; ext x; dsimp only [Set.mem_ofPred_eq, ψ]
    have happ : Fin.append (fun i ↦ Polynomial.eval (n : ℤ) (cℤ i)) (Nat.cast ∘ x) =
        Nat.cast ∘ Fin.append (fun i ↦ Polynomial.eval n (c i)) x := by
      ext i; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
      · rw [Fin.append_left, Function.comp_apply, Fin.append_left]
        dsimp only [cℤ]; rw [Polynomial.eval_map]; simp
      · rw [Fin.append_right, Function.comp_apply, Function.comp_apply, Fin.append_right]
    rw [happ, eval_elimQuantifiers_ofPresburgerFormula]
  have hfin' : ∀ n : ℕ, N₀ ≤ n →
      {x : Fin k → ℕ |
        ψ.eval (Fin.append (fun i ↦ Polynomial.eval (n : ℤ) (cℤ i)) (Nat.cast ∘ x))}.Finite :=
    fun n hn ↦ (hset n).symm ▸ hfin n hn
  refine (IntQFFormula.eventuallyIsQuasiPolynomial_ncard_fiber cℤ ψ N₀ hfin').congr_eventually
    (M := N₀) fun n _ ↦ by rw [hset n]

/-- Single-parameter specialization of Woods' theorem for
`Language.presburger.Formula (Fin (k + 1))` parameterized by `n ↦ Fin.cons n x`. -/
theorem _root_.FirstOrder.Language.presburger.eventuallyIsQuasiPolynomial_ncard_fiber_id
    {k : ℕ} (φ : Language.presburger.Formula (Fin (k + 1))) (N₀ : ℕ)
    (hfin : ∀ n : ℕ, N₀ ≤ n → {x : Fin k → ℕ | φ.Realize (Fin.cons n x)}.Finite) :
    EventuallyIsQuasiPolynomial ℚ fun n : ℕ ↦
      ({x : Fin k → ℕ | φ.Realize (Fin.cons n x)}.ncard : ℚ) := by
  let φ' : Language.presburger.Formula (Fin (1 + k)) :=
    φ.relabel (Fin.cast (Nat.add_comm k 1))
  have hcons : ∀ (n : ℕ) (x : Fin k → ℕ),
      φ'.Realize (Fin.append (fun _ : Fin 1 ↦ Polynomial.eval n Polynomial.X) x) ↔
        φ.Realize (Fin.cons n x) := fun n x ↦ by
    rw [FirstOrder.Language.Formula.realize_relabel]
    refine iff_of_eq (congrArg φ.Realize (funext fun i ↦ ?_))
    cases i using Fin.cases with
    | zero =>
      rw [Function.comp_apply, show Fin.cast (Nat.add_comm k 1) 0 = Fin.castAdd k 0 from rfl,
        Fin.append_left]; simp
    | succ j =>
      rw [Function.comp_apply, show Fin.cast (Nat.add_comm k 1) j.succ = Fin.natAdd 1 j from
        Fin.ext (by dsimp; omega), Fin.append_right]; simp
  have heq : ∀ n : ℕ,
      {x : Fin k → ℕ | φ'.Realize (Fin.append (fun _ : Fin 1 ↦ Polynomial.eval n Polynomial.X) x)} =
      {x : Fin k → ℕ | φ.Realize (Fin.cons n x)} := fun n ↦ by ext x; exact hcons n x
  simpa only [heq] using FirstOrder.Language.presburger.eventuallyIsQuasiPolynomial_ncard_fiber
    (fun _ : Fin 1 ↦ Polynomial.X) φ' N₀ fun n hn ↦ (heq n).symm ▸ hfin n hn

/-- **Woods' theorem for semilinear sets**: if `S ⊆ ℕ ^ (r + k)` is semilinear and every
polynomial-parameter fiber `{x : Fin k → ℕ | Fin.append (fun i ↦ (c i).eval n) x ∈ S}` for
`n ≥ N₀` is finite, then its cardinality is an eventually quasi-polynomial sequence over `ℚ`. -/
theorem _root_.IsSemilinearSet.eventuallyIsQuasiPolynomial_ncard_fiber {r k : ℕ}
    {S : Set (Fin (r + k) → ℕ)} (hS : IsSemilinearSet S) (c : Fin r → ℕ[X]) (N₀ : ℕ)
    (hfin : ∀ n : ℕ, N₀ ≤ n →
      {x : Fin k → ℕ | Fin.append (fun i ↦ Polynomial.eval n (c i)) x ∈ S}.Finite) :
    EventuallyIsQuasiPolynomial ℚ fun n : ℕ ↦
      ({x : Fin k → ℕ | Fin.append (fun i ↦ Polynomial.eval n (c i)) x ∈ S}.ncard : ℚ) := by
  obtain ⟨φ, hφ⟩ := Set.empty_definable_iff.mp (hS.definable (A := ∅))
  have hreal : ∀ v : Fin (r + k) → ℕ, φ.Realize v ↔ v ∈ S := fun v ↦ by
    rw [hφ, Set.mem_ofPred_eq]
  simpa only [hreal] using
    FirstOrder.Language.presburger.eventuallyIsQuasiPolynomial_ncard_fiber c φ N₀
      (fun n hn ↦ by simpa only [hreal] using hfin n hn)

/-- Dichotomy for an eventually quasi-polynomial sequence `f : ℕ → ℚ` along exponential powers
`p ^ n` (`1 < p`): either `(f (p ^ n))` is globally bounded, or `|f (p ^ n)|` grows at least
linearly in `p ^ n` along an infinite arithmetic progression `N + q * d`. -/
theorem _root_.EventuallyIsQuasiPolynomial.exists_linear_bound_on_powers {f : ℕ → ℚ}
    (hf : EventuallyIsQuasiPolynomial ℚ f) {p : ℕ} (hp : 1 < p) :
    (∃ B : ℚ, ∀ n : ℕ, |f (p ^ n)| ≤ B) ∨
      ∃ (c : ℚ) (N d : ℕ), 0 < c ∧ 0 < d ∧
        ∀ q : ℕ, c * ((p : ℚ) ^ (N + q * d)) ≤ |f (p ^ (N + q * d))| := by
  obtain ⟨T, hT, N₀, P, hP⟩ := hf
  obtain ⟨a₀, _, b₀, _, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := range (T + 1)) (t := range T) (f := fun k ↦ p ^ k % T)
    (by simp) (fun _ _ ↦ mem_range.mpr (Nat.mod_lt _ hT))
  obtain ⟨a, b, hab, heq'⟩ : ∃ a b : ℕ, a < b ∧ p ^ a % T = p ^ b % T := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨a₀, b₀, h, heq⟩
    · exact ⟨b₀, a₀, h, heq.symm⟩
  set d : ℕ := b - a
  have hd : 0 < d := Nat.sub_pos_of_lt hab
  have hmod_step : ∀ n : ℕ, a ≤ n → p ^ (n + d) % T = p ^ n % T := fun n hn ↦ by
    have h1 : n + d = (n - a) + b := by omega
    have h2 : n = (n - a) + a := by omega
    conv_lhs => rw [h1, pow_add]
    conv_rhs => rw [h2, pow_add]
    exact (Nat.ModEq.mul_left (p ^ (n - a)) heq').symm
  have hmod_prog : ∀ n q : ℕ, a ≤ n → p ^ (n + q * d) % T = p ^ n % T := by
    intro n q hn; induction q with
    | zero => simp
    | succ q ih => rw [add_mul, one_mul, ← add_assoc, hmod_step _ (by omega), ih]
  set M : ℕ := max a N₀
  have hpow_ge : ∀ n : ℕ, n ≤ p ^ n := fun n ↦ (Nat.lt_pow_self hp).le
  by_cases hdeg : ∀ j : Fin d, (P ⟨p ^ (M + j.val) % T, Nat.mod_lt _ hT⟩).natDegree = 0
  · left
    refine ⟨(∑ i ∈ range M, |f (p ^ i)|) +
        ∑ j : Fin d, |(P ⟨p ^ (M + j.val) % T, Nat.mod_lt _ hT⟩).coeff 0|, fun n ↦ ?_⟩
    by_cases hn : n < M
    · exact le_add_of_le_of_nonneg (Finset.single_le_sum (f := fun i ↦ |f (p ^ i)|)
        (fun _ _ ↦ abs_nonneg _) (mem_range.mpr hn)) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    · rw [not_lt] at hn
      rw [hP (p ^ n) ((le_trans (le_max_right a N₀) hn).trans (hpow_ge n))]
      set q : ℕ := (n - M) / d
      let j : Fin d := ⟨(n - M) % d, Nat.mod_lt _ hd⟩
      have hn_eq : n = (M + j.val) + q * d := by
        calc n = M + (n - M) := by omega
          _ = M + (d * q + j.val) := by rw [Nat.div_add_mod]
          _ = (M + j.val) + q * d := by ring
      have hrem : (⟨p ^ n % T, Nat.mod_lt _ hT⟩ : Fin T) =
          ⟨p ^ (M + j.val) % T, Nat.mod_lt _ hT⟩ := Fin.ext <| by
        change p ^ n % T = p ^ (M + j.val) % T; rw [hn_eq, hmod_prog (M + j.val) q (by omega)]
      rw [hrem]
      obtain ⟨c₀, hc₀⟩ := Polynomial.natDegree_eq_zero.mp (hdeg j)
      have hc₀_val : c₀ = (P ⟨p ^ (M + j.val) % T, Nat.mod_lt _ hT⟩).coeff 0 := by rw [← hc₀]; simp
      rw [← hc₀, Polynomial.eval_C, hc₀_val]
      exact le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (Finset.single_le_sum
          (f := fun k : Fin d ↦ |(P ⟨p ^ (M + k.val) % T, Nat.mod_lt _ hT⟩).coeff 0|)
          (fun _ _ ↦ abs_nonneg _) (mem_univ j))
  · right; push Not at hdeg; obtain ⟨j, hj⟩ := hdeg
    set Q : ℚ[X] := P ⟨p ^ (M + j.val) % T, Nat.mod_lt _ hT⟩
    set deg : ℕ := Q.natDegree
    have hdeg_pos : 0 < deg := Nat.pos_of_ne_zero hj
    have hQ0 : Q ≠ 0 := fun h ↦ by simp [deg, h] at hdeg_pos
    have hlc0 : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ0
    have hlc_abs : 0 < |Q.leadingCoeff| := abs_pos.mpr hlc0
    set B₀ : ℚ := ∑ i ∈ range deg, |Q.coeff i|
    set B₁ : ℚ := 2 * B₀ / |Q.leadingCoeff| + 1
    set q₀ : ℕ := B₁.num.natAbs + 1
    refine ⟨|Q.leadingCoeff| / 2, M + j.val + q₀ * d, d, half_pos hlc_abs, hd, fun q ↦ ?_⟩
    set e : ℕ := M + j.val + (q₀ + q) * d
    rw [show M + j.val + q₀ * d + q * d = e by simp only [e]; ring]
    rw [hP (p ^ e) ((le_trans (le_max_right a N₀) (by omega)).trans (hpow_ge e))]
    have hrem : (⟨p ^ e % T, Nat.mod_lt _ hT⟩ : Fin T) =
        ⟨p ^ (M + j.val) % T, Nat.mod_lt _ hT⟩ := Fin.ext <| by
      change p ^ e % T = p ^ (M + j.val) % T
      exact (hmod_prog (M + j.val) (q₀ + q) (by omega))
    rw [hrem]; change (|Q.leadingCoeff| / 2) * (p : ℚ) ^ e ≤ |Q.eval ((p ^ e : ℕ) : ℚ)|
    push_cast
    set x : ℚ := (p : ℚ) ^ e
    have hq0_le : q₀ ≤ (q₀ + q) * d :=
      (Nat.le_mul_of_pos_right q₀ hd).trans (Nat.mul_le_mul_right d (Nat.le_add_right q₀ q))
    have h1e : 1 ≤ e := by omega
    have hx_ge1 : (1 : ℚ) ≤ x := by
      have : (e : ℚ) ≤ x := by dsimp only [x]; exact_mod_cast hpow_ge e
      linarith [show (1 : ℚ) ≤ (e : ℚ) by exact_mod_cast h1e]
    have hx0 : 0 ≤ x := zero_le_one.trans hx_ge1
    have hx_ge_bound : B₁ ≤ x := by
      have hden : (1 : ℚ) ≤ (B₁.den : ℚ) := by exact_mod_cast B₁.pos
      have hnum : B₁ ≤ |(B₁.num : ℚ)| := by
        calc B₁ = (B₁.num : ℚ) / (B₁.den : ℚ) := (Rat.num_div_den B₁).symm
          _ ≤ |(B₁.num : ℚ)| / (B₁.den : ℚ) :=
            div_le_div_of_nonneg_right (le_abs_self _) (by linarith)
          _ ≤ |(B₁.num : ℚ)| := div_le_self (abs_nonneg _) hden
      have hnat : |(B₁.num : ℚ)| = (B₁.num.natAbs : ℚ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      have hB1_le : B₁ ≤ (q₀ : ℚ) :=
        (hnat ▸ hnum).trans (by exact_mod_cast Nat.le_succ B₁.num.natAbs)
      have : (e : ℚ) ≤ x := by dsimp only [x]; exact_mod_cast hpow_ge e
      linarith [show (q₀ : ℚ) ≤ (e : ℚ) by exact_mod_cast (show q₀ ≤ e by omega)]
    have hsum_bd : |∑ i ∈ range deg, Q.coeff i * x ^ i| ≤ B₀ * x ^ (deg - 1) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.sum_mul]
      refine sum_le_sum fun i hi ↦ ?_
      rw [abs_mul, abs_pow, abs_of_nonneg hx0]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hx_ge1 (Nat.le_pred_of_lt (mem_range.mp hi))) (abs_nonneg _)
    have hB_half : B₀ * x ^ (deg - 1) ≤ (|Q.leadingCoeff| / 2) * x ^ deg := by
      have hmul := mul_le_mul_of_nonneg_left hx_ge_bound hlc_abs.le
      dsimp only [B₁] at hmul; rw [mul_add, mul_div_cancel₀ _ hlc_abs.ne'] at hmul
      rw [show x ^ deg = x * x ^ (deg - 1) by
        conv_lhs => rw [← Nat.sub_add_cancel hdeg_pos, pow_succ'], ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hx0 _)
    have htri : |Q.leadingCoeff * x ^ deg| - |∑ i ∈ range deg, Q.coeff i * x ^ i| ≤ |Q.eval x| := by
      rw [show Q.eval x = Q.leadingCoeff * x ^ deg + ∑ i ∈ range deg, Q.coeff i * x ^ i by
        rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm]; rfl]
      exact abs_sub_abs_le_abs_add _ _
    have hpow1 : x ≤ x ^ deg := by simpa only [pow_one] using pow_le_pow_right₀ hx_ge1 hdeg_pos
    rw [abs_mul, abs_pow, abs_of_nonneg hx0] at htri
    calc (|Q.leadingCoeff| / 2) * x
        ≤ (|Q.leadingCoeff| / 2) * x ^ deg := mul_le_mul_of_nonneg_left hpow1 (half_pos hlc_abs).le
      _ = |Q.leadingCoeff| * x ^ deg - (|Q.leadingCoeff| / 2) * x ^ deg := by ring
      _ ≤ |Q.leadingCoeff| * x ^ deg - B₀ * x ^ (deg - 1) := sub_le_sub_left hB_half _
      _ ≤ |Q.leadingCoeff| * x ^ deg - |∑ i ∈ range deg, Q.coeff i * x ^ i| :=
        sub_le_sub_left hsum_bd _
      _ ≤ |Q.eval x| := htri

/-- Concrete Presburger witness: pairs `(x₀, x₁) ∈ ℕ²` summing to `n`, whose fiber count
equals `n + 1`. -/
def pairsSumEqFormula : Language.presburger.Formula (Fin (2 + 1)) :=
  FirstOrder.Language.Term.equal
    ((FirstOrder.Language.Term.var 1 : FirstOrder.Language.presburger.Term (Fin (2 + 1))) +
      FirstOrder.Language.Term.var 2)
    (FirstOrder.Language.Term.var 0)

/-- The parametric fiber count of `pairsSumEqFormula` is `n + 1`, hence eventually quasi-polynomial
over `ℚ`. -/
theorem pairsSumEqFormula_eventuallyIsQuasiPolynomial :
    EventuallyIsQuasiPolynomial ℚ fun n : ℕ ↦
      ({x : Fin 2 → ℕ | pairsSumEqFormula.Realize (Fin.cons n x)}.ncard : ℚ) := by
  refine FirstOrder.Language.presburger.eventuallyIsQuasiPolynomial_ncard_fiber_id
    pairsSumEqFormula 0 fun n _ ↦ ?_
  have hsub : {x : Fin 2 → ℕ | pairsSumEqFormula.Realize (Fin.cons n x)} ⊆
      Set.univ.pi (fun _ : Fin 2 ↦ {k : ℕ | k ≤ n}) := fun x hx ↦ by
    dsimp only [Set.mem_ofPred_eq, pairsSumEqFormula] at hx
    simp only [FirstOrder.Language.Formula.realize_equal,
      FirstOrder.Language.presburger.realize_add, FirstOrder.Language.Term.realize_var] at hx
    change x 0 + x 1 = n at hx
    intro i _; fin_cases i <;> simp <;> omega
  exact (Set.Finite.pi fun _ ↦ Set.finite_le_nat n).subset hsub

end FirstOrder.Presburger
