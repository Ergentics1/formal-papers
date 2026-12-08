module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Basic
public import PaperLib.GroupTheory.Growth.MalcevBasis
public import PaperLib.GroupTheory.Growth.MalcevPowerPoly
public import PaperLib.GroupTheory.Growth.WeightedPoly

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations

/-!
# Hall Polynomiality on Malcev Coordinates

This module proves Hall's polynomiality theorem (`exists_hallPoly`) for every `TailMalcev`
coordinate system by induction on the dimension `m`, constructing a `HallPolyLaw T` of weighted
polynomials describing group multiplication in Malcev coordinates.

## References

* P. Hall, *The Edmonton Notes on Nilpotent Groups*, Queen Mary College Mathematics Notes, 1957.
* A. I. Mal'cev, "On a class of homogeneous spaces", *Izv. Akad. Nauk SSSR Ser. Mat.* **13**
  (1949), 9–32.
-/

public section

open scoped commutatorElement

namespace PaperLib.GroupTheory.Growth

section HallModelConstruction

private lemma conj_pow_pos_eq {G : Type*} [Group G] (a x : G) :
    ∀ n : ℕ, (a * x * a⁻¹) ^ n = a * x ^ n * a⁻¹
  | 0 => by simp
  | n + 1 => by rw [pow_succ, conj_pow_pos_eq a x n, pow_succ]; group

private lemma conj_zpow_pos_eq {G : Type*} [Group G] (a x : G) (z : ℤ) :
    (a * x * a⁻¹) ^ z = a * x ^ z * a⁻¹ := by
  cases z with
  | ofNat n => simp
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc, conj_pow_pos_eq]; group

private lemma eval_bind₁_eq {σ τ : Type*} (f : σ → MvPolynomial τ ℚ) (x : τ → ℚ)
    (p : MvPolynomial σ ℚ) :
    MvPolynomial.eval x (MvPolynomial.bind₁ f p) =
      MvPolynomial.eval (fun i ↦ MvPolynomial.eval x (f i)) p :=
  MvPolynomial.eval₂Hom_bind₁ (RingHom.id ℚ) x f p

private lemma discreteAntideriv_zero_eq {σ : Type*} [Finite σ] :
    discreteAntideriv (0 : MvPolynomial (Option σ) ℚ) = 0 := by
  refine mvPoly_eq_of_nat_eval fun v ↦ ?_
  rw [map_zero]
  have harg : (fun u : Option σ ↦ (v u : ℚ)) =
      Option.elim' (v none : ℚ) (fun i ↦ (v (some i) : ℚ)) := by
    funext u; cases u <;> rfl
  rw [harg]
  induction (v none) with
  | zero => exact eval_discreteAntideriv_zero 0 _
  | succ n ih =>
    have h1 := eval_discreteAntideriv_succ (0 : MvPolynomial (Option σ) ℚ) (n : ℚ)
      (fun i ↦ (v (some i) : ℚ))
    rw [map_zero] at h1
    push_cast at ih h1 ⊢
    linarith

private lemma hasWeightedDeg_shift_diff {σ : Type*} {wt : σ → ℕ} {D : ℕ}
    {p : MvPolynomial σ ℚ} (hp : HasWeightedDeg wt D p) :
    HasWeightedDeg (Sum.elim wt wt) D
      (MvPolynomial.bind₁ (fun u ↦ MvPolynomial.X (Sum.inl u) + MvPolynomial.X (Sum.inr u)) p -
        MvPolynomial.rename Sum.inl p) :=
  hasWeightedDeg_sub
    (hasWeightedDeg_bind₁ (fun u ↦ hasWeightedDeg_add
      (hasWeightedDeg_X (Sum.elim wt wt) (Sum.inl u))
      (hasWeightedDeg_X (Sum.elim wt wt) (Sum.inr u))) hp)
    (hasWeightedDeg_rename Sum.inl (fun _ ↦ le_rfl) hp)

/-- Helper: `a₀ * g * a₀⁻¹` lies in the tail subgroup `T.tail` for any `y : Fin m → ℤ`. -/
private lemma tail_conj_pos_closed {G : Type*} [Group G] {m : ℕ} (T : TailMalcev G (m + 1))
    (y : Fin m → ℤ) :
    ∃ e : Fin m → ℤ,
      evalOrdered T.tail.gen e = T.gen 0 * evalOrdered T.tail.gen y * (T.gen 0)⁻¹ := by
  set a₀ : G := T.gen 0
  have hgen_in (i : Fin m) : ∃ u : Fin m → ℤ,
      evalOrdered T.tail.gen u = a₀ * T.tail.gen i * a₀⁻¹ := by
    obtain ⟨c_f, hcf, hcs⟩ := T.comm_support 0 i.succ
    have hcf0 : c_f 0 = 0 := by
      by_contra hne; have := hcs 0 hne; have := T.wt_pos i.succ; omega
    rw [evalOrdered_succ, hcf0, zpow_zero, one_mul] at hcf
    obtain ⟨u, hu⟩ := T.tail.mul_closed (Fin.tail c_f) (Function.update (0 : Fin m → ℤ) i 1)
    refine ⟨u, ?_⟩
    rw [hu, evalOrdered_single T.tail.gen, zpow_one]
    change evalOrdered (Fin.tail T.gen) (Fin.tail c_f) * T.tail.gen i = _
    rw [hcf, commutatorElement_def]
    change a₀ * T.tail.gen i * a₀⁻¹ * (T.tail.gen i)⁻¹ * T.tail.gen i = _
    group
  have hzpow_in (i : Fin m) (z : ℤ) : ∃ u : Fin m → ℤ,
      evalOrdered T.tail.gen u = a₀ * (T.tail.gen i ^ z) * a₀⁻¹ := by
    obtain ⟨u₁, hu₁⟩ := hgen_in i
    have hnat_in (n : ℕ) : ∃ u : Fin m → ℤ,
        evalOrdered T.tail.gen u = (evalOrdered T.tail.gen u₁) ^ n := by
      induction n with
      | zero => exact ⟨0, by simp [evalOrdered_zero]⟩
      | succ n ih =>
        obtain ⟨u, hu⟩ := ih; obtain ⟨u', hu'⟩ := T.tail.mul_closed u u₁
        exact ⟨u', by rw [hu', hu, pow_succ]⟩
    cases z with
    | ofNat n =>
      obtain ⟨u, hu⟩ := hnat_in n
      exact ⟨u, by rw [hu, hu₁, conj_pow_pos_eq]; simp⟩
    | negSucc n =>
      obtain ⟨u, hu⟩ := hnat_in (n + 1)
      obtain ⟨u', hu'⟩ := T.tail.inv_closed u
      refine ⟨u', ?_⟩
      rw [hu', hu, hu₁, zpow_negSucc, conj_pow_pos_eq]; group
  have hlist_in (L : List (Fin m)) : ∃ u : Fin m → ℤ,
      evalOrdered T.tail.gen u = a₀ * (L.map fun i ↦ T.tail.gen i ^ y i).prod * a₀⁻¹ := by
    induction L with
    | nil => exact ⟨0, by simp [evalOrdered_zero]⟩
    | cons i rest ih =>
      obtain ⟨u₁, hu₁⟩ := hzpow_in i (y i)
      obtain ⟨u₂, hu₂⟩ := ih
      obtain ⟨u, hu⟩ := T.tail.mul_closed u₁ u₂
      refine ⟨u, ?_⟩
      rw [hu, hu₁, hu₂, List.map_cons, List.prod_cons]
      group
  exact hlist_in (List.finRange m)

/-- Iterated positive conjugation `a₀ ^ n * g * a₀ ^ (-n)` stays in `T.tail` for all `n : ℕ`. -/
private lemma tail_conj_nat_closed {G : Type*} [Group G] {m : ℕ} (T : TailMalcev G (m + 1))
    (n : ℕ) (y : Fin m → ℤ) :
    ∃ e : Fin m → ℤ,
      evalOrdered T.tail.gen e =
        (T.gen 0) ^ (n : ℤ) * evalOrdered T.tail.gen y * (T.gen 0) ^ (-(n : ℤ)) := by
  induction n generalizing y with
  | zero => exact ⟨y, by simp⟩
  | succ n ih =>
    obtain ⟨e₁, he₁⟩ := tail_conj_pos_closed T y
    obtain ⟨e₂, he₂⟩ := ih e₁
    refine ⟨e₂, ?_⟩
    rw [he₂, he₁]
    push_cast
    rw [zpow_add, neg_add, zpow_add, zpow_one, zpow_neg_one]
    group

/-- Step A of Hall's polynomiality induction: conjugating a single tail generator power
`T.tail.gen j ^ z` by `a₀ = T.gen 0` is polynomial in `z`. -/
private lemma exists_conj_gen_poly {G : Type*} [Group G] {m : ℕ} (T : TailMalcev G (m + 1))
    (Ht : HallPolyLaw T.tail) (j : Fin m) :
    ∃ q : Fin m → Polynomial ℚ,
      (∀ i < j, q i = 0) ∧
      q j = Polynomial.X ∧
      (∀ l, j < l → (T.tail.wt l < T.tail.wt j + T.wt 0 → q l = 0) ∧
        (T.tail.wt j + T.wt 0 ≤ T.tail.wt l →
          (q l).natDegree * T.tail.wt j ≤ T.tail.wt l - T.wt 0)) ∧
      (∀ (z : ℤ) (e : Fin m → ℤ),
        evalOrdered T.tail.gen e = T.gen 0 * (T.tail.gen j ^ z) * (T.gen 0)⁻¹ →
        ∀ l : Fin m, (q l).eval (z : ℚ) = (e l : ℚ)) := by
  classical
  set a₀ : G := T.gen 0
  set w₀ : ℕ := T.wt 0
  have hw₀ : 1 ≤ w₀ := T.wt_pos 0
  obtain ⟨c_full, hc_eval, hc_supp⟩ := T.comm_support 0 j.succ
  have hc0 : c_full 0 = 0 := by
    by_contra hne
    have := hc_supp 0 hne
    have := T.wt_pos j.succ
    omega
  let c : Fin m → ℤ := Fin.tail c_full
  have hc_tail : evalOrdered T.tail.gen c = ⁅a₀, T.tail.gen j⁆ := by
    rw [evalOrdered_succ, hc0, zpow_zero, one_mul] at hc_eval
    exact hc_eval
  have hcomm_eq : a₀ * T.tail.gen j * a₀⁻¹ = ⁅a₀, T.tail.gen j⁆ * T.tail.gen j := by
    rw [commutatorElement_def]; group
  have hc_supp' : ∀ l : Fin m, c l ≠ 0 → T.tail.wt j + w₀ ≤ T.tail.wt l := by
    intro l hl
    have h1 := hc_supp l.succ hl
    dsimp only [TailMalcev.tail_gen, TailMalcev.tail_wt, Fin.tail, w₀] at h1 ⊢
    omega
  obtain ⟨v, hv⟩ := T.tail.mul_closed c (Function.update (0 : Fin m → ℤ) j 1)
  have hv_lt : ∀ i < j, v i = 0 := fun i hi ↦
    T.tail.tail_mul_closed j.val c (Function.update (0 : Fin m → ℤ) j 1) v
      (fun u hu ↦ by
        by_contra hne
        have h1 := hc_supp' u hne
        have h2 := T.tail.wt_mono (show u ≤ j from le_of_lt hu)
        omega)
      (fun u hu ↦ by simp [show u ≠ j from Fin.ne_of_lt hu]) hv i hi
  have hv_j : v j = 1 := by
    have hPl := Ht.eval_mul c (Function.update (0 : Fin m → ℤ) j 1) v hv j
    have hQ0 : MvPolynomial.eval
        (Sum.elim (fun i ↦ (c i : ℚ))
          (fun i ↦ (Function.update (0 : Fin m → ℤ) j 1 i : ℚ)))
        (Ht.P j - MvPolynomial.X (Sum.inl j) - MvPolynomial.X (Sum.inr j)) = 0 := by
      set Q := Ht.P j - MvPolynomial.X (Sum.inl j) - MvPolynomial.X (Sum.inr j)
      rw [MvPolynomial.as_sum Q, map_sum]
      refine Finset.sum_eq_zero fun mon hmon ↦ ?_
      obtain ⟨_, hright, _, ⟨i, hi⟩⟩ := Ht.lower_tri j mon hmon
      have hij : i < j := hright i hi
      rw [MvPolynomial.eval_monomial, Finsupp.prod]
      have h0 : ∏ s ∈ mon.support,
          Sum.elim (fun u ↦ (c u : ℚ))
            (fun u ↦ (Function.update (0 : Fin m → ℤ) j 1 u : ℚ)) s ^ mon s = 0 :=
        Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp hi))
          (by simp [hij.ne, zero_pow (Nat.pos_iff_ne_zero.mp hi)])
      rw [h0, mul_zero]
    have hcj0 : c j = 0 := by
      by_contra hne
      have := hc_supp' j hne; omega
    simp only [map_sub, MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr,
      Function.update_self, Int.cast_one, hcj0, Int.cast_zero, sub_zero, hPl] at hQ0
    have h1 : (v j : ℚ) = ((1 : ℤ) : ℚ) := by push_cast; linarith
    exact Int.cast_injective h1
  have hv_gt : ∀ l, j < l → v l ≠ 0 → T.tail.wt j + w₀ ≤ T.tail.wt l := by
    intro l hlj hne
    by_contra hlt
    push Not at hlt
    have hPl := Ht.eval_mul c (Function.update (0 : Fin m → ℤ) j 1) v hv l
    have hcl0 : c l = 0 := by
      by_contra hcl; exact Nat.not_le.mpr hlt (hc_supp' l hcl)
    have hQ0 : MvPolynomial.eval
        (Sum.elim (fun i ↦ (c i : ℚ))
          (fun i ↦ (Function.update (0 : Fin m → ℤ) j 1 i : ℚ)))
        (Ht.P l - MvPolynomial.X (Sum.inl l) - MvPolynomial.X (Sum.inr l)) = 0 := by
      set Q := Ht.P l - MvPolynomial.X (Sum.inl l) - MvPolynomial.X (Sum.inr l)
      rw [MvPolynomial.as_sum Q, map_sum]
      refine Finset.sum_eq_zero fun mon hmon ↦ ?_
      obtain ⟨hleft, _, ⟨i, hi⟩, _⟩ := Ht.lower_tri l mon hmon
      have hil : i < l := hleft i hi
      have hci0 : c i = 0 := by
        by_contra hci
        have h1 := hc_supp' i hci
        have h2 := T.tail.wt_mono hil.le
        omega
      rw [MvPolynomial.eval_monomial, Finsupp.prod]
      have h0 : ∏ s ∈ mon.support,
          Sum.elim (fun u ↦ (c u : ℚ))
            (fun u ↦ (Function.update (0 : Fin m → ℤ) j 1 u : ℚ)) s ^ mon s = 0 :=
        Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp hi))
          (by simp [hci0, zero_pow (Nat.pos_iff_ne_zero.mp hi)])
      rw [h0, mul_zero]
    simp only [map_sub, MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr,
      Function.update_of_ne hlj.ne', Pi.zero_apply, Int.cast_zero, hcl0, sub_zero, hPl] at hQ0
    exact hne (Int.cast_injective hQ0)
  obtain ⟨q, hlt, heq, hgt, hpow⟩ := exists_pow_poly_shifted Ht hw₀ j
    (T.wt_mono (Fin.zero_le j.succ)) v hv_lt hv_j hv_gt
  refine ⟨q, hlt, heq, hgt, fun z e he l ↦ hpow z e ?_ l⟩
  have hv_eq : evalOrdered T.tail.gen v = a₀ * T.tail.gen j * a₀⁻¹ := by
    rw [hv, evalOrdered_single T.tail.gen, zpow_one, hc_tail, hcomm_eq]
  rw [he, hv_eq, conj_zpow_pos_eq]

/-- Step B of Hall's polynomiality induction: single-step conjugation `a₀ * x * a₀⁻¹`
on the tail subgroup `T.tail`. -/
private lemma exists_conj_one_poly {G : Type*} [Group G] {m : ℕ} (T : TailMalcev G (m + 1))
    (Ht : HallPolyLaw T.tail) :
    ∃ conjPoly : Fin m → MvPolynomial (Fin m) ℚ,
      (∀ l : Fin m,
        let R := conjPoly l - MvPolynomial.X l
        (T.tail.wt l < T.wt 0 → R = 0) ∧
        (T.wt 0 ≤ T.tail.wt l → HasWeightedDeg T.tail.wt (T.tail.wt l - T.wt 0) R) ∧
        (∀ mon ∈ R.support, ∀ i : Fin m, 0 < mon i → i < l) ∧
        MvPolynomial.eval 0 R = 0) ∧
      (∀ x e : Fin m → ℤ,
        evalOrdered T.tail.gen e = T.gen 0 * evalOrdered T.tail.gen x * (T.gen 0)⁻¹ →
        ∀ l : Fin m, MvPolynomial.eval (fun i ↦ (x i : ℚ)) (conjPoly l) = (e l : ℚ)) := by
  classical
  set a₀ : G := T.gen 0
  set w₀ : ℕ := T.wt 0
  have hw₀ : 1 ≤ w₀ := T.wt_pos 0
  choose qGen hqGen_lt hqGen_eq hqGen_gt hqGen_eval using fun j ↦ exists_conj_gen_poly T Ht j
  -- Build single-step conjugation polynomial `conjPoly : Fin m → MvPolynomial (Fin m) ℚ`.
  have hconj_build : ∀ s ≤ m, ∃ F : Fin m → MvPolynomial (Fin m) ℚ,
      (∀ l : Fin m, l.val < m - s → F l = 0) ∧
      (∀ l : Fin m, ∀ mon ∈ (F l).support, ∀ a : Fin m, 0 < mon a → m - s ≤ a.val) ∧
      (∀ l : Fin m, m - s ≤ l.val →
        let R := F l - MvPolynomial.X l
        (T.tail.wt l < w₀ → R = 0) ∧
        (w₀ ≤ T.tail.wt l → HasWeightedDeg T.tail.wt (T.tail.wt l - w₀) R) ∧
        (∀ mon ∈ R.support, ∀ i : Fin m, 0 < mon i → i < l) ∧
        MvPolynomial.eval 0 R = 0) ∧
      (∀ x e : Fin m → ℤ,
        (∀ i : Fin m, i.val < m - s → x i = 0) →
        evalOrdered T.tail.gen e = a₀ * evalOrdered T.tail.gen x * a₀⁻¹ →
        ∀ l : Fin m, MvPolynomial.eval (fun i ↦ (x i : ℚ)) (F l) = (e l : ℚ)) := by
    intro s
    induction s with
    | zero =>
      intro _
      refine ⟨fun _ ↦ 0, fun _ _ ↦ rfl, fun _ _ hmon ↦ by simp at hmon,
        fun l hl ↦ by have := l.isLt; omega, fun x e hx he l ↦ ?_⟩
      have hx0 : x = 0 := funext fun i ↦ hx i (by omega)
      rw [hx0, evalOrdered_zero, mul_one, mul_inv_cancel] at he
      have he0 : e = 0 := T.tail.eval_inj (he.trans (evalOrdered_zero T.tail.gen).symm)
      simp [he0]
    | succ s ih =>
      intro hsm
      obtain ⟨F_next, hF0, hFsupp, hFR, hFeval⟩ := ih (Nat.le_of_succ_le hsm)
      let j : Fin m := ⟨m - (s + 1), by omega⟩
      let U (l : Fin m) : MvPolynomial (Fin m) ℚ :=
        (qGen j l).eval₂ MvPolynomial.C (MvPolynomial.X j)
      have hU_lt (l : Fin m) (hl : l < j) : U l = 0 := by
        dsimp only [U]; rw [hqGen_lt j l hl, Polynomial.eval₂_zero]
      have hU_eq : U j = MvPolynomial.X j := by
        dsimp only [U]; rw [hqGen_eq j, Polynomial.eval₂_X]
      have hU_gt (l : Fin m) (hl : j < l) :
          (T.tail.wt l < T.tail.wt j + w₀ → U l = 0) ∧
          (T.tail.wt j + w₀ ≤ T.tail.wt l →
            HasWeightedDeg T.tail.wt (T.tail.wt l - w₀) (U l)) := by
        constructor
        · intro hlt; dsimp only [U]; rw [(hqGen_gt j l hl).1 hlt, Polynomial.eval₂_zero]
        · intro hge
          dsimp only [U]; rw [Polynomial.eval₂_eq_sum_range]
          refine hasWeightedDeg_sum _ _ fun d hd ↦ ?_
          have hd_le : d ≤ (qGen j l).natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
          have h1 := hasWeightedDeg_mul (hasWeightedDeg_C T.tail.wt 0 ((qGen j l).coeff d))
            (hasWeightedDeg_pow (hasWeightedDeg_X T.tail.wt j) d)
          rw [zero_add] at h1
          exact h1.mono ((Nat.mul_le_mul_right _ hd_le).trans ((hqGen_gt j l hl).2 hge))
      have hU_eval (z : ℤ) (x : Fin m → ℚ) (hxj : x j = (z : ℚ)) (l : Fin m) :
          MvPolynomial.eval x (U l) = (qGen j l).eval (z : ℚ) := by
        dsimp only [U]
        rw [Polynomial.eval₂_eq_sum_range, map_sum, Polynomial.eval_eq_sum_range]
        exact Finset.sum_congr rfl fun d _ ↦ by simp [hxj]
      have hU_zero (l : Fin m) : MvPolynomial.eval 0 (U l) = 0 := by
        rw [hU_eval 0 0 rfl l]
        exact hqGen_eval j 0 0 (by simp [evalOrdered_zero]) l
      let F (l : Fin m) : MvPolynomial (Fin m) ℚ :=
        MvPolynomial.bind₁ (Sum.elim U F_next) (Ht.P l)
      have hU_wdeg (i : Fin m) : HasWeightedDeg T.tail.wt (T.tail.wt i) (U i) := by
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · rw [hU_lt i hlt]; exact hasWeightedDeg_zero _ _
        · rw [hU_eq]; exact hasWeightedDeg_X _ _
        · by_cases hw : T.tail.wt i < T.tail.wt j + w₀
          · rw [(hU_gt i hgt).1 hw]; exact hasWeightedDeg_zero _ _
          · exact ((hU_gt i hgt).2 (not_lt.mp hw)).mono (Nat.sub_le _ _)
      have hFnext_wdeg (i : Fin m) : HasWeightedDeg T.tail.wt (T.tail.wt i) (F_next i) := by
        by_cases hi : i.val < m - s
        · rw [hF0 i hi]; exact hasWeightedDeg_zero _ _
        · have hge : m - s ≤ i.val := not_lt.mp hi
          have h1 := hFR i hge
          have hsplit : F_next i = MvPolynomial.X i + (F_next i - MvPolynomial.X i) := by ring
          rw [hsplit]
          refine hasWeightedDeg_add (hasWeightedDeg_X _ _) ?_
          by_cases hw : T.tail.wt i < w₀
          · rw [h1.1 hw]; exact hasWeightedDeg_zero _ _
          · exact (h1.2.1 (not_lt.mp hw)).mono (Nat.sub_le _ _)
      refine ⟨F, ?_, ?_, ?_, ?_⟩
      · intro l hlt
        dsimp only [F]
        have hPl : Ht.P l = MvPolynomial.X (Sum.inl l) + MvPolynomial.X (Sum.inr l) +
            (Ht.P l - MvPolynomial.X (Sum.inl l) - MvPolynomial.X (Sum.inr l)) := by ring
        rw [hPl, map_add, map_add, MvPolynomial.bind₁_X_right, MvPolynomial.bind₁_X_right,
          Sum.elim_inl, Sum.elim_inr, hU_lt l (by exact hlt), hF0 l (by omega), zero_add,
          zero_add]
        set Q := Ht.P l - MvPolynomial.X (Sum.inl l) - MvPolynomial.X (Sum.inr l)
        rw [MvPolynomial.as_sum Q, map_sum]
        refine Finset.sum_eq_zero fun mon hmon ↦ ?_
        obtain ⟨hleft, _, ⟨i, hi⟩, _⟩ := Ht.lower_tri l mon hmon
        have hij : i < j := (hleft i hi).trans (show l < j from hlt)
        rw [MvPolynomial.bind₁_monomial]
        have hprod0 : (∏ u ∈ mon.support, Sum.elim U F_next u ^ mon u) = 0 :=
          Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp hi))
            (by simp [hU_lt i hij, zero_pow (Nat.pos_iff_ne_zero.mp hi)])
        rw [hprod0, mul_zero]
      · -- Support lower bound: `F l` only uses variables `a` with `m - (s + 1) ≤ a.val`.
        intro l
        refine support_subset_of_eval_indep {a : Fin m | m - (s + 1) ≤ a.val} (F l) fun v ↦ ?_
        dsimp only [F]
        rw [eval_bind₁_eq, eval_bind₁_eq]
        congr 2; funext u
        cases u with
        | inl i =>
          simp only [Sum.elim_inl]
          have hj_ge : m - (s + 1) ≤ j.val := le_rfl
          rw [hU_eval (v j) _ rfl i,
            hU_eval (v j) _ (by simp only [Set.mem_ofPred_eq, hj_ge, ↓reduceIte,
              Int.cast_natCast]) i]
        | inr i =>
          simp only [Sum.elim_inr]
          rw [MvPolynomial.as_sum (F_next i), map_sum, map_sum]
          refine Finset.sum_congr rfl fun mon hmon ↦ ?_
          rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
          congr 1; rw [Finsupp.prod, Finsupp.prod]
          refine Finset.prod_congr rfl fun a ha ↦ ?_
          have ha_ge : m - s ≤ a.val :=
            hFsupp i mon hmon a (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha))
          have ha_ge' : m - (s + 1) ≤ a.val := by omega
          simp only [Set.mem_ofPred_eq, ha_ge', ↓reduceIte]
      · intro l hge
        dsimp only
        have hPl : Ht.P l = MvPolynomial.X (Sum.inl l) + MvPolynomial.X (Sum.inr l) +
            (Ht.P l - MvPolynomial.X (Sum.inl l) - MvPolynomial.X (Sum.inr l)) := by ring
        set Q := Ht.P l - MvPolynomial.X (Sum.inl l) - MvPolynomial.X (Sum.inr l)
        have hFl_eq : F l = U l + F_next l + MvPolynomial.bind₁ (Sum.elim U F_next) Q := by
          dsimp only [F]
          rw [hPl, map_add, map_add, MvPolynomial.bind₁_X_right, MvPolynomial.bind₁_X_right]
          rfl
        let U₀ : Fin m → MvPolynomial (Fin m) ℚ := fun i ↦ if i = j then MvPolynomial.X j else 0
        let U_rem : Fin m → MvPolynomial (Fin m) ℚ := fun i ↦ U i - U₀ i
        let F₀ : Fin m → MvPolynomial (Fin m) ℚ := fun i ↦ if j < i then MvPolynomial.X i else 0
        let R_next : Fin m → MvPolynomial (Fin m) ℚ := fun i ↦ F_next i - F₀ i
        have hP_base : MvPolynomial.bind₁ (Sum.elim U₀ F₀) (Ht.P l) = MvPolynomial.X l := by
          refine mvPoly_eq_of_nat_eval fun v ↦ ?_
          rw [eval_bind₁_eq, MvPolynomial.eval_X]
          let x₁ : Fin m → ℤ := fun i ↦ if i = j then (v j : ℤ) else 0
          let x₂ : Fin m → ℤ := fun i ↦ if j < i then (v i : ℤ) else 0
          let x₁₂ : Fin m → ℤ := fun i ↦ if j ≤ i then (v i : ℤ) else 0
          have hmul : evalOrdered T.tail.gen x₁₂ =
              evalOrdered T.tail.gen x₁ * evalOrdered T.tail.gen x₂ := by
            have hsplit : List.finRange m =
                (List.finRange m).take j.val ++ j :: (List.finRange m).drop (j.val + 1) := by
              have h1 := (List.take_append_drop j.val (List.finRange m)).symm
              rw [List.drop_eq_getElem_cons (by simp only [List.length_finRange]; exact j.isLt),
                List.getElem_finRange] at h1
              simpa using h1
            have hpref1 (e : Fin m → ℤ) (he : ∀ i < j, e i = 0) :
                (((List.finRange m).take j.val).map fun i ↦ T.tail.gen i ^ e i).prod = 1 := by
              refine List.prod_eq_one fun y hy ↦ ?_
              obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
              obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hi
              simp only [List.length_take, List.length_finRange, lt_min_iff] at ha
              simp only [List.getElem_take, List.getElem_finRange, Fin.cast_mk]
              rw [he ⟨a, ha.2⟩ (Fin.mk_lt_mk.mpr ha.1), zpow_zero]
            have hsuff1 : (((List.finRange m).drop (j.val + 1)).map fun i ↦
                T.tail.gen i ^ x₁ i).prod = 1 := by
              refine List.prod_eq_one fun y hy ↦ ?_
              obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
              obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hi
              simp only [List.length_drop, List.length_finRange] at ha
              simp only [List.getElem_drop, List.getElem_finRange, Fin.cast_mk]
              have hne : (⟨j.val + 1 + a, by omega⟩ : Fin m) ≠ j := fun h ↦ by
                have := congrArg Fin.val h; dsimp only at this; omega
              simp [x₁, hne]
            have hsuff_eq : (((List.finRange m).drop (j.val + 1)).map fun i ↦
                T.tail.gen i ^ x₁₂ i) =
                (((List.finRange m).drop (j.val + 1)).map fun i ↦ T.tail.gen i ^ x₂ i) := by
              refine List.map_congr_left fun i hi ↦ ?_
              obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hi
              simp only [List.length_drop, List.length_finRange] at ha
              simp only [List.getElem_drop, List.getElem_finRange, Fin.cast_mk]
              have hgt : j < (⟨j.val + 1 + a, by omega⟩ : Fin m) :=
                Fin.lt_def.mpr (by dsimp only; omega)
              simp [x₁₂, x₂, hgt, hgt.le]
            dsimp only [evalOrdered_def]
            conv_lhs => rw [hsplit]
            conv_rhs => rw [hsplit]
            rw [List.map_append, List.map_append, List.map_append,
              List.prod_append, List.prod_append, List.prod_append,
              hpref1 x₁₂ (fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hi h).elim),
              hpref1 x₁ (fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ (hi.ne h).elim),
              hpref1 x₂ (fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hi.le h).elim),
              one_mul, one_mul, one_mul, List.map_cons, List.map_cons, List.map_cons,
              List.prod_cons, List.prod_cons, List.prod_cons, hsuff1, mul_one,
              show x₂ j = 0 from ite_eq_right_iff.mpr fun h ↦ (lt_irrefl j h).elim,
              zpow_zero, one_mul,
              show x₁₂ j = (v j : ℤ) from ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim,
              show x₁ j = (v j : ℤ) from ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, hsuff_eq]
          have harg : (fun u ↦ MvPolynomial.eval (fun i ↦ (v i : ℚ)) (Sum.elim U₀ F₀ u)) =
              Sum.elim (fun i ↦ (x₁ i : ℚ)) (fun i ↦ (x₂ i : ℚ)) := by
            funext u
            cases u with
            | inl i =>
              simp only [Sum.elim_inl]
              by_cases h : i = j <;> simp [U₀, x₁, h]
            | inr i =>
              simp only [Sum.elim_inr]
              by_cases h : j < i <;> simp [F₀, x₂, h]
          rw [harg, Ht.eval_mul x₁ x₂ x₁₂ hmul l]
          have hjl : j ≤ l := hge
          simp [x₁₂, hjl]
        let ΔP : MvPolynomial ((Fin m ⊕ Fin m) ⊕ (Fin m ⊕ Fin m)) ℚ :=
          MvPolynomial.bind₁ (fun u ↦ MvPolynomial.X (Sum.inl u) + MvPolynomial.X (Sum.inr u))
            (Ht.P l) - MvPolynomial.rename Sum.inl (Ht.P l)
        let wt4 : (Fin m ⊕ Fin m) ⊕ (Fin m ⊕ Fin m) → ℕ :=
          Sum.elim (Sum.elim T.tail.wt T.tail.wt) (Sum.elim T.tail.wt T.tail.wt)
        have hΔP_wdeg : HasWeightedDeg wt4 (T.tail.wt l) ΔP :=
          hasWeightedDeg_shift_diff (Ht.wdeg l)
        have hΔP_uses_inr : ∀ mon ∈ ΔP.support,
            ∃ u ∈ {u : (Fin m ⊕ Fin m) ⊕ (Fin m ⊕ Fin m) | Sum.isRight u}, 0 < mon u := by
          refine exists_var_in_support_of_eval_zero _ ΔP fun w hw ↦ ?_
          dsimp only [ΔP]
          rw [map_sub, eval_bind₁_eq, MvPolynomial.eval_rename]
          have h1 : (fun u : Fin m ⊕ Fin m ↦ MvPolynomial.eval (fun z ↦ (w z : ℚ))
              (MvPolynomial.X (Sum.inl u) + MvPolynomial.X (Sum.inr u))) =
              (fun u ↦ (w (Sum.inl u) : ℚ)) := by
            funext u
            have h0 : w (Sum.inr u) = 0 := hw (Sum.inr u) rfl
            simp [h0]
          rw [h1]
          exact sub_self _
        let sub4 : (Fin m ⊕ Fin m) ⊕ (Fin m ⊕ Fin m) → MvPolynomial (Fin m) ℚ :=
          Sum.elim (Sum.elim U₀ F₀) (Sum.elim U_rem R_next)
        have hF_sub_eq : F l - MvPolynomial.X l = MvPolynomial.bind₁ sub4 ΔP := by
          rw [← hP_base]
          dsimp only [F, ΔP]
          rw [map_sub, MvPolynomial.bind₁_bind₁, MvPolynomial.bind₁_rename]
          congr 1
          congr 2; funext u; cases u with
          | inl i => simp [sub4, U_rem]
          | inr i => simp [sub4, R_next]
        have hU_rem_drop (i : Fin m) :
            (T.tail.wt i < w₀ → U_rem i = 0) ∧
            (w₀ ≤ T.tail.wt i → HasWeightedDeg T.tail.wt (T.tail.wt i - w₀) (U_rem i)) := by
          rcases lt_trichotomy i j with hlt | rfl | hgt
          · have h0 : U_rem i = 0 := by simp [U_rem, U₀, hlt.ne, hU_lt i hlt]
            exact ⟨fun _ ↦ h0, fun _ ↦ by rw [h0]; exact hasWeightedDeg_zero _ _⟩
          · have h0 : U_rem j = 0 := by simp [U_rem, U₀, hU_eq]
            exact ⟨fun _ ↦ h0, fun _ ↦ by rw [h0]; exact hasWeightedDeg_zero _ _⟩
          · have heq : U_rem i = U i := by simp [U_rem, U₀, hgt.ne']
            rw [heq]
            constructor
            · intro hlt; exact (hU_gt i hgt).1 (by omega)
            · intro _
              by_cases hw : T.tail.wt i < T.tail.wt j + w₀
              · rw [(hU_gt i hgt).1 hw]; exact hasWeightedDeg_zero _ _
              · exact (hU_gt i hgt).2 (not_lt.mp hw)
        have hR_next_drop (i : Fin m) :
            (T.tail.wt i < w₀ → R_next i = 0) ∧
            (w₀ ≤ T.tail.wt i → HasWeightedDeg T.tail.wt (T.tail.wt i - w₀) (R_next i)) := by
          by_cases hi : j < i
          · have heq : R_next i = F_next i - MvPolynomial.X i := by simp [R_next, F₀, hi]
            rw [heq]
            have hjv : j.val = m - (s + 1) := rfl
            have hltv : j.val < i.val := Fin.lt_def.mp hi
            have hge' : m - s ≤ i.val := by omega
            exact ⟨(hFR i hge').1, (hFR i hge').2.1⟩
          · have hjv : j.val = m - (s + 1) := rfl
            have hlev : i.val ≤ j.val := Nat.not_lt.mp (fun h ↦ hi (Fin.lt_def.mpr h))
            have hle' : i.val < m - s := by omega
            have h0 : R_next i = 0 := by simp [R_next, F₀, hi, hF0 i hle']
            exact ⟨fun _ ↦ h0, fun _ ↦ by rw [h0]; exact hasWeightedDeg_zero _ _⟩
        have hsub4_wdeg (u : (Fin m ⊕ Fin m) ⊕ (Fin m ⊕ Fin m)) :
            HasWeightedDeg T.tail.wt (wt4 u) (sub4 u) := by
          rcases u with (i | i) | (i | i)
          · by_cases h : i = j
            · subst h; simp only [sub4, U₀, wt4, Sum.elim_inl, ↓reduceIte]
              exact hasWeightedDeg_X _ _
            · simp only [sub4, U₀, wt4, Sum.elim_inl, h, ↓reduceIte]
              exact hasWeightedDeg_zero _ _
          · by_cases h : j < i
            · simp only [sub4, F₀, wt4, Sum.elim_inl, Sum.elim_inr, h, ↓reduceIte]
              exact hasWeightedDeg_X _ _
            · simp only [sub4, F₀, wt4, Sum.elim_inl, Sum.elim_inr, h, ↓reduceIte]
              exact hasWeightedDeg_zero _ _
          · exact hasWeightedDeg_sub (hU_wdeg i) (by
              by_cases h : i = j
              · subst h; simp only [U₀, ↓reduceIte]; exact hasWeightedDeg_X _ _
              · simp only [U₀, h, ↓reduceIte]; exact hasWeightedDeg_zero _ _)
          · exact hasWeightedDeg_sub (hFnext_wdeg i) (by
              by_cases h : j < i
              · simp only [F₀, h, ↓reduceIte]; exact hasWeightedDeg_X _ _
              · simp only [F₀, h, ↓reduceIte]; exact hasWeightedDeg_zero _ _)
        have hsub4_drop : ∀ u ∈ {u : (Fin m ⊕ Fin m) ⊕ (Fin m ⊕ Fin m) | Sum.isRight u},
            (wt4 u < w₀ → sub4 u = 0) ∧
            (w₀ ≤ wt4 u → HasWeightedDeg T.tail.wt (wt4 u - w₀) (sub4 u)) := by
          intro u hu
          rcases u with (i | i) | (i | i)
          · simp at hu
          · simp at hu
          · exact hU_rem_drop i
          · exact hR_next_drop i
        have hdrop := hasWeightedDeg_bind₁_drop hsub4_wdeg hsub4_drop hΔP_wdeg hΔP_uses_inr
        rw [← hF_sub_eq] at hdrop
        refine ⟨hdrop.1, hdrop.2, ?_, ?_⟩
        · refine support_subset_of_eval_indep {i : Fin m | i < l}
            (F l - MvPolynomial.X l) fun v ↦ ?_
          rw [hFl_eq]
          have h1 : ∀ u : Fin m, u < l →
              MvPolynomial.eval (fun i ↦ (v i : ℚ)) (U u) =
                MvPolynomial.eval (fun i ↦ if i < l then (v i : ℚ) else 0) (U u) := fun u hu ↦ by
            rcases lt_trichotomy u j with hlt | rfl | hgt
            · simp [hU_lt u hlt]
            · simp [hU_eq, hu]
            · have hjl : j < l := hgt.trans hu
              rw [hU_eval (v j) _ rfl u, hU_eval (v j) _ (by simp [hjl]) u]
          have h2 : ∀ u : Fin m, u < l →
              MvPolynomial.eval (fun i ↦ (v i : ℚ)) (F_next u) =
                MvPolynomial.eval (fun i ↦ if i < l then (v i : ℚ) else 0) (F_next u) :=
              fun u hu ↦ by
            by_cases hu0 : u.val < m - s
            · simp [hF0 u hu0]
            · have hsplit : F_next u = MvPolynomial.X u + (F_next u - MvPolynomial.X u) := by ring
              rw [hsplit, map_add, map_add, MvPolynomial.eval_X, MvPolynomial.eval_X,
                ite_eq_left_iff.mpr fun h ↦ (h hu).elim]
              congr 1
              set Rn := F_next u - MvPolynomial.X u
              rw [MvPolynomial.as_sum Rn, map_sum, map_sum]
              refine Finset.sum_congr rfl fun mon hmon ↦ ?_
              rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
              congr 1; rw [Finsupp.prod, Finsupp.prod]
              refine Finset.prod_congr rfl fun i hi ↦ ?_
              have hi_lt : i < u :=
                (hFR u (not_lt.mp hu0)).2.2.1 mon hmon i
                  (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
              simp [hi_lt.trans hu]
          have hQ_eq : MvPolynomial.eval (fun i ↦ (v i : ℚ))
              (MvPolynomial.bind₁ (Sum.elim U F_next) Q) =
              MvPolynomial.eval (fun i ↦ if i < l then (v i : ℚ) else 0)
                (MvPolynomial.bind₁ (Sum.elim U F_next) Q) := by
            rw [eval_bind₁_eq, eval_bind₁_eq]
            rw [MvPolynomial.as_sum Q, map_sum, map_sum]
            refine Finset.sum_congr rfl fun mon hmon ↦ ?_
            obtain ⟨hleft, hright, _, _⟩ := Ht.lower_tri l mon hmon
            rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
            congr 1; rw [Finsupp.prod, Finsupp.prod]
            refine Finset.prod_congr rfl fun u hu ↦ ?_
            have hupos : 0 < mon u := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hu)
            cases u with
            | inl i => simp only [Sum.elim_inl]; rw [h1 i (hleft i hupos)]
            | inr i => simp only [Sum.elim_inr]; rw [h2 i (hright i hupos)]
          have hUl_Fnl :
              MvPolynomial.eval (fun i ↦ (v i : ℚ)) (U l + F_next l - MvPolynomial.X l) =
              MvPolynomial.eval (fun i ↦ if i < l then (v i : ℚ) else 0)
                (U l + F_next l - MvPolynomial.X l) := by
            by_cases hlj : l = j
            · subst hlj
              have hjv : j.val = m - (s + 1) := rfl
              rw [hU_eq, hF0 j (by omega)]
              simp
            · have hjl : j < l := lt_of_le_of_ne hge (Ne.symm hlj)
              have hU_l : MvPolynomial.eval (fun i ↦ (v i : ℚ)) (U l) =
                  MvPolynomial.eval (fun i ↦ if i < l then (v i : ℚ) else 0) (U l) := by
                rw [hU_eval (v j) _ rfl l, hU_eval (v j) _ (by simp [hjl]) l]
              have hFn_l : MvPolynomial.eval (fun i ↦ (v i : ℚ)) (F_next l - MvPolynomial.X l) =
                  MvPolynomial.eval (fun i ↦ if i < l then (v i : ℚ) else 0)
                    (F_next l - MvPolynomial.X l) := by
                have hjv : j.val = m - (s + 1) := rfl
                have hltv : j.val < l.val := Fin.lt_def.mp hjl
                have hge' : m - s ≤ l.val := by omega
                set Rn := F_next l - MvPolynomial.X l
                rw [MvPolynomial.as_sum Rn, map_sum, map_sum]
                refine Finset.sum_congr rfl fun mon hmon ↦ ?_
                rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
                congr 1; rw [Finsupp.prod, Finsupp.prod]
                refine Finset.prod_congr rfl fun i hi ↦ ?_
                have hi_lt : i < l :=
                  (hFR l hge').2.2.1 mon hmon i
                    (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
                simp [hi_lt]
              have hrew : U l + F_next l - MvPolynomial.X l =
                  U l + (F_next l - MvPolynomial.X l) := by ring
              rw [hrew, map_add, map_add, hU_l, hFn_l]
          have hrew :
              U l + F_next l + MvPolynomial.bind₁ (Sum.elim U F_next) Q - MvPolynomial.X l =
              (U l + F_next l - MvPolynomial.X l) + MvPolynomial.bind₁ (Sum.elim U F_next) Q := by
            ring
          simp only [Set.mem_ofPred_eq]
          rw [hrew, map_add, map_add, hUl_Fnl, hQ_eq]
        · rw [hFl_eq, map_sub, map_add, map_add, MvPolynomial.eval_X, Pi.zero_apply, sub_zero,
            hU_zero l]
          have hFn0 : ∀ i, MvPolynomial.eval 0 (F_next i) = 0 := fun i ↦ by
            by_cases hi : i.val < m - s
            · simp [hF0 i hi]
            · have := (hFR i (not_lt.mp hi)).2.2.2
              simp only [map_sub, MvPolynomial.eval_X, Pi.zero_apply, sub_zero] at this
              exact this
          rw [hFn0 l, zero_add, zero_add, eval_bind₁_eq]
          have harg0 : (fun u ↦ MvPolynomial.eval 0 (Sum.elim U F_next u)) =
              Sum.elim (0 : Fin m → ℚ) (0 : Fin m → ℚ) := by
            funext u; cases u with
            | inl i => exact hU_zero i
            | inr i => exact hFn0 i
          rw [harg0]
          exact Ht.Q_eval_zero_right l 0
      · intro x e hx he l
        let x_tail : Fin m → ℤ := Function.update x j 0
        have hx_tail0 : ∀ i : Fin m, i.val < m - s → x_tail i = 0 := fun i hi ↦ by
          by_cases hij : i = j
          · subst hij; simp [x_tail]
          · simp only [x_tail, Function.update_of_ne hij]
            have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
            have hjv : j.val = m - (s + 1) := rfl
            exact hx i (by omega)
        have hx_split : evalOrdered T.tail.gen x =
            T.tail.gen j ^ x j * evalOrdered T.tail.gen x_tail := by
          have hsplit : List.finRange m =
              (List.finRange m).take j.val ++ j :: (List.finRange m).drop (j.val + 1) := by
            have h1 := (List.take_append_drop j.val (List.finRange m)).symm
            rw [List.drop_eq_getElem_cons (by simp only [List.length_finRange]; exact j.isLt),
              List.getElem_finRange] at h1
            simpa using h1
          have hpref1 (y : Fin m → ℤ) (hy : ∀ i < j, y i = 0) :
              (((List.finRange m).take j.val).map fun i ↦ T.tail.gen i ^ y i).prod = 1 := by
            refine List.prod_eq_one fun z hz ↦ ?_
            obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
            obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hi
            simp only [List.length_take, List.length_finRange, lt_min_iff] at ha
            simp only [List.getElem_take, List.getElem_finRange, Fin.cast_mk]
            rw [hy ⟨a, ha.2⟩ (Fin.mk_lt_mk.mpr ha.1), zpow_zero]
          have hsuff_eq : (((List.finRange m).drop (j.val + 1)).map fun i ↦
              T.tail.gen i ^ x i) =
              (((List.finRange m).drop (j.val + 1)).map fun i ↦ T.tail.gen i ^ x_tail i) := by
            refine List.map_congr_left fun i hi ↦ ?_
            obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hi
            simp only [List.length_drop, List.length_finRange] at ha
            simp only [List.getElem_drop, List.getElem_finRange, Fin.cast_mk]
            have hne : (⟨j.val + 1 + a, by omega⟩ : Fin m) ≠ j := fun h ↦ by
              have := congrArg Fin.val h; dsimp only at this; omega
            simp [x_tail, hne]
          dsimp only [evalOrdered_def]
          conv_lhs => rw [hsplit]
          conv_rhs => rw [hsplit]
          rw [List.map_append, List.map_append, List.prod_append, List.prod_append,
            hpref1 x (fun i hi ↦ hx i hi),
            hpref1 x_tail (fun i hi ↦ hx_tail0 i (by
              have hjv : j.val = m - (s + 1) := rfl
              have hltv : i.val < j.val := Fin.lt_def.mp hi
              omega)),
            one_mul, one_mul, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
            show x_tail j = 0 from Function.update_self j 0 x, zpow_zero, one_mul, hsuff_eq]
        obtain ⟨e₁, he₁⟩ := tail_conj_pos_closed T (Function.update (0 : Fin m → ℤ) j (x j))
        obtain ⟨e₂, he₂⟩ := tail_conj_pos_closed T x_tail
        rw [evalOrdered_single T.tail.gen] at he₁
        have hmul_e : evalOrdered T.tail.gen e =
            evalOrdered T.tail.gen e₁ * evalOrdered T.tail.gen e₂ := by
          rw [he, hx_split, he₁, he₂]
          dsimp only [a₀]
          group
        dsimp only [F]
        rw [eval_bind₁_eq]
        have harg : (fun u ↦ MvPolynomial.eval (fun i ↦ (x i : ℚ)) (Sum.elim U F_next u)) =
            Sum.elim (fun i ↦ (e₁ i : ℚ)) (fun i ↦ (e₂ i : ℚ)) := by
          funext u
          cases u with
          | inl i =>
            simp only [Sum.elim_inl]
            rw [hU_eval (x j) _ rfl i]
            exact hqGen_eval j (x j) e₁ he₁ i
          | inr i =>
            simp only [Sum.elim_inr]
            have hEq2 := hFeval x_tail e₂ hx_tail0 he₂ i
            have hF_indep : MvPolynomial.eval (fun a ↦ (x a : ℚ)) (F_next i) =
                MvPolynomial.eval (fun a ↦ (x_tail a : ℚ)) (F_next i) := by
              rw [MvPolynomial.as_sum (F_next i), map_sum, map_sum]
              refine Finset.sum_congr rfl fun mon hmon ↦ ?_
              rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
              congr 1; rw [Finsupp.prod, Finsupp.prod]
              refine Finset.prod_congr rfl fun a ha ↦ ?_
              have ha_ge : m - s ≤ a.val :=
                hFsupp i mon hmon a (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha))
              have haj : a ≠ j := fun h ↦ by subst h; dsimp only [j] at ha_ge; omega
              simp [x_tail, haj]
            rw [hF_indep, hEq2]
        rw [harg]
        exact Ht.eval_mul e₁ e₂ e hmul_e l
  obtain ⟨conjPoly, _, _, hconjR, hconj_eval⟩ := hconj_build m le_rfl
  exact ⟨conjPoly, fun l ↦ hconjR l (by simp),
    fun x e he l ↦ hconj_eval x e (fun _ h ↦ by omega) he l⟩

/-- Step C of Hall's polynomiality induction: iterated conjugation
`(T.gen 0) ^ (-t) * x * (T.gen 0) ^ t` on `T.tail` is polynomial in `(t, x)` with bounded
weighted degree and exists in `T.tail` for all `t : ℤ`. -/
private lemma exists_conj_t_poly {G : Type*} [Group G] {m : ℕ} (T : TailMalcev G (m + 1))
    (Ht : HallPolyLaw T.tail) :
    ∃ Φ : Fin m → MvPolynomial (Option (Fin m)) ℚ,
      (∀ l : Fin m, HasWeightedDeg (Option.elim' (T.wt 0) T.tail.wt) (T.tail.wt l) (Φ l)) ∧
      (∀ l : Fin m, ∀ mon ∈ (Φ l - MvPolynomial.X (some l)).support,
        ∀ u : Option (Fin m), 0 < mon u → u = none ∨ ∃ i < l, u = some i) ∧
      (∀ (t : ℤ) (x : Fin m → ℤ),
        ∃ e : Fin m → ℤ,
          evalOrdered T.tail.gen e =
            (T.gen 0) ^ (-t) * evalOrdered T.tail.gen x * (T.gen 0) ^ t ∧
          ∀ l : Fin m,
            MvPolynomial.eval (Option.elim' (t : ℚ) (fun i ↦ (x i : ℚ))) (Φ l) = (e l : ℚ)) := by
  classical
  set a₀ : G := T.gen 0
  set w₀ : ℕ := T.wt 0
  obtain ⟨conjPoly, hconjR', hconj_eval'⟩ := exists_conj_one_poly T Ht
  let wtOpt : Option (Fin m) → ℕ := Option.elim' w₀ T.tail.wt
  choose iterPos hiterPos using fun (n : ℕ) (x : Fin m → ℤ) ↦ tail_conj_nat_closed T n x
  have hiter_build : ∀ k ≤ m, ∃ Φ : Fin m → MvPolynomial (Option (Fin m)) ℚ,
      (∀ l : Fin m, l.val < k → HasWeightedDeg wtOpt (T.tail.wt l) (Φ l)) ∧
      (∀ l : Fin m, l.val < k → ∀ mon ∈ (Φ l - MvPolynomial.X (some l)).support,
        ∀ u : Option (Fin m), 0 < mon u → u = none ∨ ∃ i < l, u = some i) ∧
      (∀ l : Fin m, l.val < k → ∀ (n : ℕ) (x : Fin m → ℤ),
        MvPolynomial.eval (Option.elim' (n : ℚ) (fun i ↦ (x i : ℚ))) (Φ l) =
          (iterPos n x l : ℚ)) := by
    intro k
    induction k with
    | zero =>
      intro _; exact ⟨fun _ ↦ 0, fun _ h ↦ by omega, fun _ h ↦ by omega, fun _ h ↦ by omega⟩
    | succ k ih =>
      intro hkm
      obtain ⟨Φ', hΦ'deg, hΦ'supp, hΦ'nat⟩ := ih (Nat.le_of_succ_le hkm)
      let l₀ : Fin m := ⟨k, hkm⟩
      set R₀ := conjPoly l₀ - MvPolynomial.X l₀
      let diffPoly : MvPolynomial (Option (Fin m)) ℚ := MvPolynomial.bind₁ Φ' R₀
      let Φ_l₀ : MvPolynomial (Option (Fin m)) ℚ :=
        MvPolynomial.X (some l₀) + discreteAntideriv diffPoly
      have hdiff_eval (n : ℕ) (x : Fin m → ℤ) :
          MvPolynomial.eval (Option.elim' (n : ℚ) (fun i ↦ (x i : ℚ))) diffPoly =
            (iterPos (n + 1) x l₀ : ℚ) - (iterPos n x l₀ : ℚ) := by
        have hstep : evalOrdered T.tail.gen (iterPos (n + 1) x) =
            a₀ * evalOrdered T.tail.gen (iterPos n x) * a₀⁻¹ := by
          rw [hiterPos, hiterPos]
          dsimp only [a₀]
          push_cast
          rw [zpow_add, neg_add, zpow_add, zpow_one, zpow_neg_one]
          group
        have hc := hconj_eval' (iterPos n x) (iterPos (n + 1) x) hstep l₀
        dsimp only [diffPoly]
        rw [eval_bind₁_eq]
        have hR_eq : MvPolynomial.eval
            (fun i ↦ MvPolynomial.eval (Option.elim' (n : ℚ) (fun j ↦ (x j : ℚ))) (Φ' i)) R₀ =
            MvPolynomial.eval (fun i ↦ (iterPos n x i : ℚ)) R₀ := by
          rw [MvPolynomial.as_sum R₀, map_sum, map_sum]
          refine Finset.sum_congr rfl fun mon hmon ↦ ?_
          rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
          congr 1; rw [Finsupp.prod, Finsupp.prod]
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          have hil : i < l₀ :=
            (hconjR' l₀).2.2.1 mon hmon i (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
          rw [hΦ'nat i hil n x]
        rw [hR_eq]
        simp only [R₀, map_sub, MvPolynomial.eval_X, hc]
      have hΦl₀_nat (n : ℕ) (x : Fin m → ℤ) :
          MvPolynomial.eval (Option.elim' (n : ℚ) (fun i ↦ (x i : ℚ))) Φ_l₀ =
            (iterPos n x l₀ : ℚ) := by
        induction n with
        | zero =>
          have h0 : iterPos 0 x = x :=
            T.tail.eval_inj (by rw [hiterPos]; simp)
          dsimp only [Φ_l₀]
          rw [map_add, MvPolynomial.eval_X, Option.elim'_some, Nat.cast_zero,
            eval_discreteAntideriv_zero, add_zero, h0]
        | succ n ihn =>
          have h1 := eval_discreteAntideriv_succ diffPoly (n : ℚ) (fun i ↦ (x i : ℚ))
          have hd := hdiff_eval n x
          dsimp only [Φ_l₀] at ihn ⊢
          push_cast at ihn h1 hd ⊢
          rw [map_add, MvPolynomial.eval_X, Option.elim'_some] at ihn ⊢
          linarith
      have hΦl₀_deg : HasWeightedDeg wtOpt (T.tail.wt l₀) Φ_l₀ := by
        dsimp only [Φ_l₀]
        refine hasWeightedDeg_add (hasWeightedDeg_X wtOpt (some l₀)) ?_
        by_cases hw : T.tail.wt l₀ < w₀
        · have hR0 : R₀ = 0 := (hconjR' l₀).1 hw
          have h0 : diffPoly = 0 := by simp [diffPoly, hR0]
          rw [h0, discreteAntideriv_zero_eq]; exact hasWeightedDeg_zero _ _
        · have hge : w₀ ≤ T.tail.wt l₀ := not_lt.mp hw
          have hRdeg : HasWeightedDeg T.tail.wt (T.tail.wt l₀ - w₀) R₀ := (hconjR' l₀).2.1 hge
          have hdiff_deg : HasWeightedDeg wtOpt (T.tail.wt l₀ - w₀) diffPoly := by
            dsimp only [diffPoly]
            rw [MvPolynomial.as_sum R₀, map_sum]
            refine hasWeightedDeg_sum _ _ fun mon hmon ↦ ?_
            rw [MvPolynomial.bind₁_monomial]
            have hprod_deg : HasWeightedDeg wtOpt (monoWeight T.tail.wt mon)
                (∏ i ∈ mon.support, Φ' i ^ mon i) := by
              rw [monoWeight_def, Finsupp.sum]
              refine hasWeightedDeg_prod _ _ _ fun i hi ↦ ?_
              have hil : i < l₀ :=
                (hconjR' l₀).2.2.1 mon hmon i (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
              exact hasWeightedDeg_pow (hΦ'deg i hil) (mon i)
            have hmul := hasWeightedDeg_mul (hasWeightedDeg_C wtOpt 0 (R₀.coeff mon)) hprod_deg
            rw [zero_add] at hmul
            exact hmul.mono (hRdeg mon hmon)
          have hant : HasWeightedDeg wtOpt (T.tail.wt l₀ - w₀ + w₀) (discreteAntideriv diffPoly) :=
            hasWeightedDeg_discreteAntideriv hdiff_deg
          have heq_w : T.tail.wt l₀ - w₀ + w₀ = T.tail.wt l₀ := by omega
          rwa [heq_w] at hant
      have hΦl₀_supp : ∀ mon ∈ (Φ_l₀ - MvPolynomial.X (some l₀)).support,
          ∀ u : Option (Fin m), 0 < mon u → u = none ∨ ∃ i < l₀, u = some i := by
        refine support_subset_of_eval_indep
          {u : Option (Fin m) | u = none ∨ ∃ i < l₀, u = some i}
          (Φ_l₀ - MvPolynomial.X (some l₀)) fun v ↦ ?_
        have hsub : Φ_l₀ - MvPolynomial.X (some l₀) = discreteAntideriv diffPoly := by
          dsimp only [Φ_l₀]; ring
        rw [hsub]
        set Sset : Set (Option (Fin m)) := {u | u = none ∨ ∃ i < l₀, u = some i}
        have hdiff_indep (t : ℚ) (w : Fin m → ℚ) :
            MvPolynomial.eval (Option.elim' t w) diffPoly =
              MvPolynomial.eval
                (Option.elim' t (fun i ↦ if i < l₀ then w i else 0)) diffPoly := by
          dsimp only [diffPoly]
          rw [eval_bind₁_eq, eval_bind₁_eq]
          rw [MvPolynomial.as_sum R₀, map_sum, map_sum]
          refine Finset.sum_congr rfl fun mon hmon ↦ ?_
          rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
          congr 1; rw [Finsupp.prod, Finsupp.prod]
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          have hil : i < l₀ :=
            (hconjR' l₀).2.2.1 mon hmon i (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
          have hΦi_eq : MvPolynomial.eval (Option.elim' t w) (Φ' i) =
              MvPolynomial.eval (Option.elim' t (fun j ↦ if j < l₀ then w j else 0)) (Φ' i) := by
            have hsp :
                Φ' i = MvPolynomial.X (some i) + (Φ' i - MvPolynomial.X (some i)) := by ring
            rw [hsp, map_add, map_add, MvPolynomial.eval_X, MvPolynomial.eval_X,
              Option.elim'_some, Option.elim'_some, ite_eq_left_iff.mpr fun h ↦ (h hil).elim]
            congr 1
            set Ri := Φ' i - MvPolynomial.X (some i)
            rw [MvPolynomial.as_sum Ri, map_sum, map_sum]
            refine Finset.sum_congr rfl fun m' hm' ↦ ?_
            rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
            congr 1; rw [Finsupp.prod, Finsupp.prod]
            refine Finset.prod_congr rfl fun u hu ↦ ?_
            rcases hΦ'supp i hil m' hm' u
                (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hu)) with
              rfl | ⟨a, hai, rfl⟩
            · simp
            · simp [hai.trans hil]
          rw [hΦi_eq]
        have harg1 : (fun u : Option (Fin m) ↦ (v u : ℚ)) =
            Option.elim' (v none : ℚ) (fun i ↦ (v (some i) : ℚ)) := by
          funext u; cases u <;> rfl
        have harg2 : (fun u : Option (Fin m) ↦ if u ∈ Sset then (v u : ℚ) else 0) =
            Option.elim' (v none : ℚ) (fun i ↦ if i < l₀ then (v (some i) : ℚ) else 0) := by
          funext u; cases u with
          | none => simp [Sset]
          | some i => simp [Sset]
        rw [harg1, harg2]
        induction (v none) with
        | zero => simp [eval_discreteAntideriv_zero]
        | succ n ihn =>
          have hL := eval_discreteAntideriv_succ diffPoly (n : ℚ) (fun i ↦ (v (some i) : ℚ))
          have hR := eval_discreteAntideriv_succ diffPoly (n : ℚ)
            (fun i ↦ if i < l₀ then (v (some i) : ℚ) else 0)
          have hd := hdiff_indep (n : ℚ) (fun i ↦ (v (some i) : ℚ))
          push_cast at hL hR ihn ⊢
          linarith
      refine ⟨Function.update Φ' l₀ Φ_l₀, ?_, ?_, ?_⟩
      · intro l hlk
        by_cases hll : l = l₀
        · subst hll; simpa [Function.update_self] using hΦl₀_deg
        · have hlk' : l.val < k := by
            have : l.val ≠ k := fun h ↦ hll (Fin.ext h); omega
          simpa [Function.update_of_ne hll] using hΦ'deg l hlk'
      · intro l hlk
        by_cases hll : l = l₀
        · subst hll; simpa [Function.update_self] using hΦl₀_supp
        · have hlk' : l.val < k := by
            have : l.val ≠ k := fun h ↦ hll (Fin.ext h); omega
          simpa [Function.update_of_ne hll] using hΦ'supp l hlk'
      · intro l hlk n x
        by_cases hll : l = l₀
        · subst hll; simpa [Function.update_self] using hΦl₀_nat n x
        · have hlk' : l.val < k := by
            have : l.val ≠ k := fun h ↦ hll (Fin.ext h); omega
          simpa [Function.update_of_ne hll] using hΦ'nat l hlk' n x
  obtain ⟨Φ_pos, hΦ_deg, hΦ_supp, hΦ_nat⟩ := hiter_build m le_rfl
  -- Extend `Φ_pos` from `n : ℕ` to all `t : ℤ` (simultaneously proving closure for `t < 0`).
  have hΦ_pos_int (t : ℤ) (x : Fin m → ℤ) :
      ∃ e : Fin m → ℤ,
        evalOrdered T.tail.gen e = a₀ ^ t * evalOrdered T.tail.gen x * a₀ ^ (-t) ∧
        ∀ l : Fin m,
          MvPolynomial.eval (Option.elim' (t : ℚ) (fun i ↦ (x i : ℚ))) (Φ_pos l) = (e l : ℚ) := by
    let uni (l' : Fin m) : Polynomial ℚ :=
      MvPolynomial.eval₂Hom Polynomial.C
        (Option.elim' Polynomial.X (fun i ↦ Polynomial.C (x i : ℚ))) (Φ_pos l')
    have huni_eval (l' : Fin m) (q : ℚ) :
        (uni l').eval q = MvPolynomial.eval (Option.elim' q (fun i ↦ (x i : ℚ))) (Φ_pos l') := by
      dsimp only [uni]
      rw [MvPolynomial.as_sum (Φ_pos l'), map_sum, ← Polynomial.coe_evalRingHom, map_sum, map_sum]
      refine Finset.sum_congr rfl fun mon _ ↦ ?_
      rw [Polynomial.coe_evalRingHom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial,
        MvPolynomial.eval_monomial, Polynomial.eval_mul, Polynomial.eval_C]
      congr 1
      rw [Finsupp.prod, Finsupp.prod, ← Polynomial.coe_evalRingHom,
        map_prod (Polynomial.evalRingHom q)]
      refine Finset.prod_congr rfl fun u _ ↦ ?_
      cases u <;> simp
    have hΦ_int (l' : Fin m) (z : ℤ) : ∃ a : ℤ, (uni l').eval (z : ℚ) = (a : ℚ) :=
      poly_int_of_nat_eval (uni l') (fun n ↦ ⟨iterPos n x l', by
        rw [huni_eval]; exact hΦ_nat l' l'.isLt n x⟩) z
    choose ΦInt hΦInt using hΦ_int
    have hΦ_comp (t₁ t₂ : ℤ) (y : Fin m → ℤ) (l' : Fin m) :
        MvPolynomial.eval (Option.elim' ((t₁ + t₂ : ℤ) : ℚ) (fun i ↦ (y i : ℚ))) (Φ_pos l') =
          MvPolynomial.eval
            (Option.elim' (t₁ : ℚ) (fun i ↦
              MvPolynomial.eval (Option.elim' (t₂ : ℚ) (fun j ↦ (y j : ℚ))) (Φ_pos i)))
            (Φ_pos l') := by
      let pL : MvPolynomial (Fin 2 ⊕ Fin m) ℚ :=
        MvPolynomial.bind₁
          (Option.elim' (MvPolynomial.X (Sum.inl 0) + MvPolynomial.X (Sum.inl 1))
            (fun i ↦ MvPolynomial.X (Sum.inr i))) (Φ_pos l')
      let pR : MvPolynomial (Fin 2 ⊕ Fin m) ℚ :=
        MvPolynomial.bind₁
          (Option.elim' (MvPolynomial.X (Sum.inl 0))
            (fun i ↦ MvPolynomial.rename (Option.elim' (Sum.inl 1) Sum.inr) (Φ_pos i)))
          (Φ_pos l')
      have hp_eq : pL = pR := by
        refine mvPoly_eq_of_nat_eval fun w ↦ ?_
        let n₁ : ℕ := w (Sum.inl 0)
        let n₂ : ℕ := w (Sum.inl 1)
        let y₀ : Fin m → ℤ := fun i ↦ (w (Sum.inr i) : ℤ)
        have hevL : MvPolynomial.eval (fun u ↦ (w u : ℚ)) pL =
            (iterPos (n₁ + n₂) y₀ l' : ℚ) := by
          dsimp only [pL]
          rw [eval_bind₁_eq]
          have harg : (fun u : Option (Fin m) ↦ MvPolynomial.eval (fun z ↦ (w z : ℚ))
              (Option.elim' (MvPolynomial.X (Sum.inl 0) + MvPolynomial.X (Sum.inl 1))
                (fun i ↦ MvPolynomial.X (Sum.inr i)) u)) =
              Option.elim' ((n₁ + n₂ : ℕ) : ℚ) (fun i ↦ (y₀ i : ℚ)) := by
            funext u; cases u <;> simp [n₁, n₂, y₀]
          rw [harg]
          exact hΦ_nat l' l'.isLt (n₁ + n₂) y₀
        have hevR : MvPolynomial.eval (fun u ↦ (w u : ℚ)) pR =
            (iterPos n₁ (iterPos n₂ y₀) l' : ℚ) := by
          dsimp only [pR]
          rw [eval_bind₁_eq]
          have harg : (fun u : Option (Fin m) ↦ MvPolynomial.eval (fun z ↦ (w z : ℚ))
              (Option.elim' (MvPolynomial.X (Sum.inl 0))
                (fun i ↦ MvPolynomial.rename (Option.elim' (Sum.inl 1) Sum.inr) (Φ_pos i)) u)) =
              Option.elim' (n₁ : ℚ) (fun i ↦ (iterPos n₂ y₀ i : ℚ)) := by
            funext u
            cases u with
            | none => simp [n₁]
            | some i =>
              simp only [Option.elim'_some, MvPolynomial.eval_rename]
              have harg2 : (fun z ↦ (w z : ℚ)) ∘ Option.elim' (Sum.inl 1) Sum.inr =
                  Option.elim' (n₂ : ℚ) (fun j ↦ (y₀ j : ℚ)) := by
                funext z; cases z <;> simp [n₂, y₀]
              rw [harg2]
              exact hΦ_nat i i.isLt n₂ y₀
          rw [harg]
          exact hΦ_nat l' l'.isLt n₁ (iterPos n₂ y₀)
        rw [hevL, hevR]
        have heq_coord : iterPos (n₁ + n₂) y₀ = iterPos n₁ (iterPos n₂ y₀) := by
          apply T.tail.eval_inj
          rw [hiterPos, hiterPos, hiterPos]
          push_cast; rw [zpow_add, neg_add, zpow_add]; group
        rw [heq_coord]
      let ev : Fin 2 ⊕ Fin m → ℚ := Sum.elim ![(t₁ : ℚ), (t₂ : ℚ)] (fun i ↦ (y i : ℚ))
      have hval := congrArg (MvPolynomial.eval ev) hp_eq
      have hevL : MvPolynomial.eval ev pL =
          MvPolynomial.eval (Option.elim' ((t₁ + t₂ : ℤ) : ℚ) (fun i ↦ (y i : ℚ))) (Φ_pos l') := by
        dsimp only [pL]
        rw [eval_bind₁_eq]
        congr 2; funext u; cases u <;> simp [ev]
      have hevR : MvPolynomial.eval ev pR =
          MvPolynomial.eval
            (Option.elim' (t₁ : ℚ) (fun i ↦
              MvPolynomial.eval (Option.elim' (t₂ : ℚ) (fun j ↦ (y j : ℚ))) (Φ_pos i)))
            (Φ_pos l') := by
        dsimp only [pR]
        rw [eval_bind₁_eq]
        congr 2; funext u
        cases u with
        | none => simp [ev]
        | some i =>
          simp only [Option.elim'_some, MvPolynomial.eval_rename]
          congr 2; funext z; cases z <;> simp [ev]
      rw [hevL, hevR] at hval
      exact hval
    cases t with
    | ofNat n =>
      exact ⟨iterPos n x, hiterPos n x, fun l ↦ hΦ_nat l l.isLt n x⟩
    | negSucc n =>
      set k : ℕ := n + 1
      let y_neg : Fin m → ℤ := fun i ↦ ΦInt i (-(k : ℤ))
      have hy_neg : ∀ i, MvPolynomial.eval (Option.elim' ((-(k : ℤ) : ℤ) : ℚ) (fun j ↦ (x j : ℚ)))
          (Φ_pos i) = (y_neg i : ℚ) := fun i ↦ by
        rw [← huni_eval, hΦInt]
      have hback : iterPos k y_neg = x := by
        funext i
        have h1 := hΦ_comp (k : ℤ) (-(k : ℤ)) x i
        simp only [add_neg_cancel, Int.cast_zero] at h1
        have h0 : MvPolynomial.eval (Option.elim' (0 : ℚ) (fun j ↦ (x j : ℚ))) (Φ_pos i) =
            (x i : ℚ) := by
          have hx0 : iterPos 0 x = x := T.tail.eval_inj (by rw [hiterPos]; simp)
          simpa [hx0] using hΦ_nat i i.isLt 0 x
        have harg : Option.elim' ((k : ℤ) : ℚ)
            (fun j ↦ MvPolynomial.eval (Option.elim' ((-(k : ℤ) : ℤ) : ℚ) (fun u ↦ (x u : ℚ)))
              (Φ_pos j)) =
            Option.elim' (k : ℚ) (fun j ↦ (y_neg j : ℚ)) := by
          funext o; cases o with
          | none => simp
          | some j => exact hy_neg j
        rw [h0, harg, hΦ_nat i i.isLt k y_neg] at h1
        exact Int.cast_injective h1.symm
      have heval_y : evalOrdered T.tail.gen y_neg =
          a₀ ^ (Int.negSucc n) * evalOrdered T.tail.gen x * a₀ ^ (-(Int.negSucc n)) := by
        have h1 := hiterPos k y_neg
        rw [hback] at h1
        have h2 : a₀ ^ (k : ℤ) * evalOrdered T.tail.gen y_neg * a₀ ^ (-(k : ℤ)) =
            evalOrdered T.tail.gen x := h1.symm
        have hkn : Int.negSucc n = -(k : ℤ) := by
          dsimp only [k]; rw [Int.negSucc_eq]; push_cast; ring
        rw [hkn, neg_neg]
        calc evalOrdered T.tail.gen y_neg
            = a₀ ^ (-(k : ℤ)) * (a₀ ^ (k : ℤ) * evalOrdered T.tail.gen y_neg * a₀ ^ (-(k : ℤ))) *
                a₀ ^ (k : ℤ) := by rw [zpow_neg]; group
          _ = a₀ ^ (-(k : ℤ)) * evalOrdered T.tail.gen x * a₀ ^ (k : ℤ) := by rw [h2]
      refine ⟨y_neg, heval_y, fun l ↦ ?_⟩
      have hkn : Int.negSucc n = -(k : ℤ) := by dsimp only [k]; rw [Int.negSucc_eq]; push_cast; ring
      rw [hkn]
      exact hy_neg l
  -- Negate the `none` variable so `Φ` computes `a₀ ^ (-t) * x * a₀ ^ t`.
  let negSub : Option (Fin m) → MvPolynomial (Option (Fin m)) ℚ :=
    Option.elim' (-MvPolynomial.X none) (fun i ↦ MvPolynomial.X (some i))
  let Φ (l : Fin m) : MvPolynomial (Option (Fin m)) ℚ := MvPolynomial.bind₁ negSub (Φ_pos l)
  refine ⟨Φ, fun l ↦ ?_, fun l ↦ ?_, fun t x ↦ ?_⟩
  · refine hasWeightedDeg_bind₁ (fun o ↦ ?_) (hΦ_deg l l.isLt)
    cases o with
    | none => exact hasWeightedDeg_neg (hasWeightedDeg_X _ none)
    | some i => exact hasWeightedDeg_X _ (some i)
  · refine support_subset_of_eval_indep
      {u : Option (Fin m) | u = none ∨ ∃ i < l, u = some i}
      (Φ l - MvPolynomial.X (some l)) fun v ↦ ?_
    have hsub : Φ l - MvPolynomial.X (some l) =
        MvPolynomial.bind₁ negSub (Φ_pos l - MvPolynomial.X (some l)) := by
      simp [Φ, negSub]
    rw [hsub, eval_bind₁_eq, eval_bind₁_eq]
    set Rl := Φ_pos l - MvPolynomial.X (some l)
    rw [MvPolynomial.as_sum Rl, map_sum, map_sum]
    refine Finset.sum_congr rfl fun mon hmon ↦ ?_
    rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
    congr 1; rw [Finsupp.prod, Finsupp.prod]
    refine Finset.prod_congr rfl fun u hu ↦ ?_
    rcases hΦ_supp l l.isLt mon hmon u
        (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hu)) with rfl | ⟨i, hil, rfl⟩
    · simp [negSub]
    · simp [negSub, hil]
  · obtain ⟨e, he_eval, he_poly⟩ := hΦ_pos_int (-t) x
    refine ⟨e, by simpa only [neg_neg] using he_eval, fun l ↦ ?_⟩
    dsimp only [Φ]
    rw [eval_bind₁_eq]
    have harg : (fun u ↦ MvPolynomial.eval (Option.elim' (t : ℚ) (fun i ↦ (x i : ℚ))) (negSub u)) =
        Option.elim' ((-t : ℤ) : ℚ) (fun i ↦ (x i : ℚ)) := by
      funext u; cases u <;> simp [negSub]
    rw [harg]
    exact he_poly l

/-- Hall's polynomiality theorem for every `TailMalcev` coordinate system, proved by induction on
the dimension `m` via `exists_conj_t_poly`. -/
theorem exists_hallPoly {G : Type*} [Group G] {m : ℕ} (T : TailMalcev G m) :
    Nonempty (HallPolyLaw T) := by
  classical
  induction m with
  | zero =>
    exact ⟨{
      P := Fin.elim0
      wdeg := fun l ↦ Fin.elim0 l
      lower_tri := fun l ↦ Fin.elim0 l
      eval_mul := fun _ _ _ _ l ↦ Fin.elim0 l
    }⟩
  | succ m ih =>
    obtain ⟨Ht⟩ := ih T.tail
    set a₀ : G := T.gen 0
    obtain ⟨Φ, hΦ_deg, hΦ_supp, hΦ_eval⟩ := exists_conj_t_poly T Ht
    let Φ_sub (i : Fin m) : MvPolynomial (Fin (m + 1) ⊕ Fin (m + 1)) ℚ :=
      MvPolynomial.rename (Option.elim' (Sum.inr 0) (fun j ↦ Sum.inl j.succ)) (Φ i)
    let P_full : Fin (m + 1) → MvPolynomial (Fin (m + 1) ⊕ Fin (m + 1)) ℚ :=
      Fin.cons (MvPolynomial.X (Sum.inl 0) + MvPolynomial.X (Sum.inr 0))
        (fun l ↦ MvPolynomial.bind₁ (Sum.elim Φ_sub (fun i ↦ MvPolynomial.X (Sum.inr i.succ)))
          (Ht.P l))
    have hP_eval : ∀ x y z : Fin (m + 1) → ℤ,
        evalOrdered T.gen z = evalOrdered T.gen x * evalOrdered T.gen y →
        ∀ l : Fin (m + 1),
          MvPolynomial.eval (Sum.elim (fun i ↦ (x i : ℚ)) (fun j ↦ (y j : ℚ))) (P_full l) =
            (z l : ℚ) := by
      intro x y z hmul
      obtain ⟨u, hu_eval, hu_poly⟩ := hΦ_eval (y 0) (Fin.tail x)
      obtain ⟨w, hw⟩ := T.tail.mul_closed u (Fin.tail y)
      have hz_eq : z = Fin.cons (x 0 + y 0) w := by
        apply T.eval_inj
        rw [hmul, evalOrdered_succ, evalOrdered_succ, evalOrdered_succ]
        simp only [Fin.cons_zero, Fin.tail_cons]
        change a₀ ^ x 0 * evalOrdered T.tail.gen (Fin.tail x) *
            (a₀ ^ y 0 * evalOrdered T.tail.gen (Fin.tail y)) =
          a₀ ^ (x 0 + y 0) * evalOrdered T.tail.gen w
        rw [hw, hu_eval]
        dsimp only [a₀]
        rw [zpow_add, zpow_neg]
        group
      refine Fin.cases ?_ (fun l ↦ ?_)
      · simp [P_full, hz_eq]
      · dsimp only [P_full]
        simp only [Fin.cons_succ]
        rw [eval_bind₁_eq]
        have harg : (fun s : Fin m ⊕ Fin m ↦ MvPolynomial.eval
            (Sum.elim (fun i ↦ (x i : ℚ)) (fun j ↦ (y j : ℚ)))
            (Sum.elim Φ_sub (fun i ↦ MvPolynomial.X (Sum.inr i.succ)) s)) =
            Sum.elim (fun i ↦ (u i : ℚ)) (fun i ↦ (Fin.tail y i : ℚ)) := by
          funext s
          cases s with
          | inl i =>
            simp only [Sum.elim_inl, Φ_sub, MvPolynomial.eval_rename]
            have harg2 : Sum.elim (fun a ↦ (x a : ℚ)) (fun b ↦ (y b : ℚ)) ∘
                Option.elim' (Sum.inr 0) (fun j ↦ Sum.inl j.succ) =
                Option.elim' (y 0 : ℚ) (fun j ↦ (Fin.tail x j : ℚ)) := by
              funext o; cases o <;> simp [Fin.tail]
            rw [harg2]
            exact hu_poly i
          | inr i => simp [Fin.tail]
        rw [harg, Ht.eval_mul u (Fin.tail y) w hw l, hz_eq]
        rfl
    refine ⟨{
      P := P_full
      wdeg := Fin.cases
        (hasWeightedDeg_add (hasWeightedDeg_X _ (Sum.inl 0)) (hasWeightedDeg_X _ (Sum.inr 0)))
        (fun l ↦ by
          dsimp only [P_full]
          simp only [Fin.cons_succ]
          refine hasWeightedDeg_bind₁ (fun s ↦ ?_) (Ht.wdeg l)
          cases s with
          | inl i =>
            simp only [Sum.elim_inl, Φ_sub]
            refine hasWeightedDeg_rename _ (fun o ↦ ?_) (hΦ_deg i)
            cases o <;> simp [TailMalcev.tail_wt, Fin.tail]
          | inr i =>
            simp only [Sum.elim_inr]
            exact hasWeightedDeg_X _ (Sum.inr i.succ))
      lower_tri := Fin.cases
        (fun mon hmon ↦ by
          have h0 : P_full 0 - MvPolynomial.X (Sum.inl 0) - MvPolynomial.X (Sum.inr 0) = 0 := by
            simp only [P_full, Fin.cons_zero]; ring
          rw [h0, MvPolynomial.support_zero] at hmon
          exact (Finset.notMem_empty _ hmon).elim)
        (fun l mon hmon ↦ by
          set Ql :=
            P_full l.succ - MvPolynomial.X (Sum.inl l.succ) - MvPolynomial.X (Sum.inr l.succ)
          have h_indep : ∀ s : Fin (m + 1) ⊕ Fin (m + 1), 0 < mon s →
              s ∈ {u : Fin (m + 1) ⊕ Fin (m + 1) |
                Sum.elim (fun i ↦ i < l.succ) (fun j ↦ j < l.succ) u} := by
            refine support_subset_of_eval_indep _ Ql (fun v ↦ ?_) mon hmon
            let x : Fin (m + 1) → ℚ := fun i ↦ (v (Sum.inl i) : ℚ)
            let y : Fin (m + 1) → ℚ := fun j ↦ (v (Sum.inr j) : ℚ)
            let x' : Fin (m + 1) → ℚ := fun i ↦ if i < l.succ then x i else 0
            let y' : Fin (m + 1) → ℚ := fun j ↦ if j < l.succ then y j else 0
            have harg1 : (fun s ↦ (v s : ℚ)) = Sum.elim x y := by
              funext s; cases s <;> rfl
            have harg2 : (fun s ↦ if s ∈ {u : Fin (m + 1) ⊕ Fin (m + 1) |
                Sum.elim (fun i ↦ i < l.succ) (fun j ↦ j < l.succ) u} then (v s : ℚ) else 0) =
                Sum.elim x' y' := by
              funext s
              cases s with
              | inl i => by_cases h : i < l.succ <;> simp [x', x, h]
              | inr j => by_cases h : j < l.succ <;> simp [y', y, h]
            rw [harg1, harg2]
            have hHt : Ht.P l = MvPolynomial.X (Sum.inl l) + MvPolynomial.X (Sum.inr l) +
                (Ht.P l - MvPolynomial.X (Sum.inl l) - MvPolynomial.X (Sum.inr l)) := by ring
            set Qt := Ht.P l - MvPolynomial.X (Sum.inl l) - MvPolynomial.X (Sum.inr l)
            have hQl_eq : Ql = (Φ_sub l - MvPolynomial.X (Sum.inl l.succ)) +
                MvPolynomial.bind₁
                  (Sum.elim Φ_sub (fun i ↦ MvPolynomial.X (Sum.inr i.succ))) Qt := by
              dsimp only [Ql, P_full]
              simp only [Fin.cons_succ]
              rw [hHt, map_add, map_add, MvPolynomial.bind₁_X_right, MvPolynomial.bind₁_X_right]
              simp only [Sum.elim_inl, Sum.elim_inr]
              ring
            have hΦsub_indep (i : Fin m) (hil : i ≤ l) :
                MvPolynomial.eval (Sum.elim x y) (Φ_sub i - MvPolynomial.X (Sum.inl i.succ)) =
                  MvPolynomial.eval (Sum.elim x' y')
                    (Φ_sub i - MvPolynomial.X (Sum.inl i.succ)) := by
              have hren : Φ_sub i - MvPolynomial.X (Sum.inl i.succ) =
                  MvPolynomial.rename (Option.elim' (Sum.inr 0) (fun j ↦ Sum.inl j.succ))
                    (Φ i - MvPolynomial.X (some i)) := by
                simp [Φ_sub]
              rw [hren, MvPolynomial.eval_rename, MvPolynomial.eval_rename]
              set Ri := Φ i - MvPolynomial.X (some i)
              rw [MvPolynomial.as_sum Ri, map_sum, map_sum]
              refine Finset.sum_congr rfl fun m' hm' ↦ ?_
              rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
              congr 1; rw [Finsupp.prod, Finsupp.prod]
              refine Finset.prod_congr rfl fun o ho ↦ ?_
              rcases hΦ_supp i m' hm' o
                  (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ho)) with
                rfl | ⟨a, hai, rfl⟩
              · simp [y', Fin.succ_pos]
              · have hal : a.succ < l.succ := Fin.succ_lt_succ_iff.mpr (lt_of_lt_of_le hai hil)
                simp [x', hal]
            have hΦsub_lt (i : Fin m) (hil : i < l) :
                MvPolynomial.eval (Sum.elim x y) (Φ_sub i) =
                  MvPolynomial.eval (Sum.elim x' y') (Φ_sub i) := by
              have hsp : Φ_sub i = MvPolynomial.X (Sum.inl i.succ) +
                  (Φ_sub i - MvPolynomial.X (Sum.inl i.succ)) := by ring
              rw [hsp, map_add, map_add, MvPolynomial.eval_X, MvPolynomial.eval_X,
                Sum.elim_inl, Sum.elim_inl, hΦsub_indep i hil.le]
              simp [x', Fin.succ_lt_succ_iff.mpr hil]
            rw [hQl_eq, map_add, map_add, hΦsub_indep l le_rfl]
            congr 1
            rw [eval_bind₁_eq, eval_bind₁_eq]
            rw [MvPolynomial.as_sum Qt, map_sum, map_sum]
            refine Finset.sum_congr rfl fun m' hm' ↦ ?_
            obtain ⟨hl', hr', _, _⟩ := Ht.lower_tri l m' hm'
            rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
            congr 1; rw [Finsupp.prod, Finsupp.prod]
            refine Finset.prod_congr rfl fun s hs ↦ ?_
            have hspos : 0 < m' s := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hs)
            cases s with
            | inl i => simp only [Sum.elim_inl]; rw [hΦsub_lt i (hl' i hspos)]
            | inr i =>
              simp only [Sum.elim_inr, MvPolynomial.eval_X, Sum.elim_inr]
              simp [y', Fin.succ_lt_succ_iff.mpr (hr' i hspos)]
          have h_uses_left : ∃ i : Fin (m + 1), 0 < mon (Sum.inl i) := by
            obtain ⟨s, hs, hspos⟩ := exists_var_in_support_of_eval_zero
              (Set.range Sum.inl) Ql (fun v hv ↦ by
                let y : Fin (m + 1) → ℤ := fun j ↦ (v (Sum.inr j) : ℤ)
                have harg : (fun s ↦ (v s : ℚ)) =
                    Sum.elim (fun i ↦ (((0 : Fin (m + 1) → ℤ) i) : ℚ)) (fun j ↦ (y j : ℚ)) := by
                  funext s; cases s with
                  | inl i => simp [hv (Sum.inl i) ⟨i, rfl⟩]
                  | inr j => simp [y]
                have hmul : evalOrdered T.gen y = evalOrdered T.gen 0 * evalOrdered T.gen y := by
                  rw [evalOrdered_zero, one_mul]
                simp only [Ql, map_sub, MvPolynomial.eval_X, harg, Sum.elim_inl, Sum.elim_inr]
                rw [hP_eval 0 y y hmul l.succ]
                simp) mon hmon
            obtain ⟨i, rfl⟩ := hs
            exact ⟨i, hspos⟩
          have h_uses_right : ∃ j : Fin (m + 1), 0 < mon (Sum.inr j) := by
            obtain ⟨s, hs, hspos⟩ := exists_var_in_support_of_eval_zero
              (Set.range Sum.inr) Ql (fun v hv ↦ by
                let x : Fin (m + 1) → ℤ := fun i ↦ (v (Sum.inl i) : ℤ)
                have harg : (fun s ↦ (v s : ℚ)) =
                    Sum.elim (fun i ↦ (x i : ℚ)) (fun j ↦ (((0 : Fin (m + 1) → ℤ) j) : ℚ)) := by
                  funext s; cases s with
                  | inl i => simp [x]
                  | inr j => simp [hv (Sum.inr j) ⟨j, rfl⟩]
                have hmul : evalOrdered T.gen x = evalOrdered T.gen x * evalOrdered T.gen 0 := by
                  rw [evalOrdered_zero, mul_one]
                simp only [Ql, map_sub, MvPolynomial.eval_X, harg, Sum.elim_inl, Sum.elim_inr]
                rw [hP_eval x 0 x hmul l.succ]
                simp) mon hmon
            obtain ⟨j, rfl⟩ := hs
            exact ⟨j, hspos⟩
          exact ⟨fun i hi ↦ h_indep (Sum.inl i) hi, fun j hj ↦ h_indep (Sum.inr j) hj,
            h_uses_left, h_uses_right⟩)
      eval_mul := hP_eval
    }⟩

end HallModelConstruction

end PaperLib.GroupTheory.Growth
