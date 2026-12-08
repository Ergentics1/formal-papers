module

public import PaperLib.LinearAlgebra.Projectivization.PlanarConic
public import PaperLib.LinearAlgebra.Projectivization.PseudoArc
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.GaloisField

import PaperLib.FieldTheory.Finite.DicksonAlgebra
import PaperLib.LinearAlgebra.Projectivization.PseudoArcCoords
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Odd-Characteristic Pseudo-Arcs with a Desarguesian Projection

This module establishes the trace-adjoint quadratic-relation linearization theorem and the
Desarguesian spread embedding theorem for odd-characteristic pseudo-arcs of parameter `k = 3` whose
projective projection from one member lies in a Desarguesian spread, together with concrete
positive and sharpness witnesses over `GF(9)` and `GF(4)`, proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Quadratic relation linearization**: over any finite field extension `E / F` (including
   `|F| = 2` and `[E : F] = 1`), any two `F`-linear endomorphisms satisfying the nondegenerate
   bilinear-linear relation `(r₂ - r₁) f₁(x) f₂(x) + r₁ x f₁(x) - r₂ x f₂(x) = 0` with
   `r₁ ≠ 0`, `r₂ ≠ 0`, and `r₁ ≠ r₂` must be `E`-scalar multiples of the identity.
2. **Desarguesian spread embedding**: in odd characteristic (`[E : F] ≥ 2`), a parameter-`3`
   pseudo-arc `π : ι → Submodule F V` (`7 ≤ |ι|`) whose projection from one member lies in a
   Desarguesian spread and whose associated trace-adjoint planar arcs lie on nondegenerate conics
   is contained in a Desarguesian spread modeled on `E^3`.
3. **Concrete positive and sharpness witnesses**: non-prime scalar examples over `GaloisField 3 2`
   and `GaloisField 2 2` (confirming the linearization theorem at `|F| = 2`), a sharpness witness
   over `GaloisField 3 2` showing necessity of `r₁ ≠ 0` even when `r₁ ≠ r₂` and `f₁ ≠ f₂`, a
   `10`-element conic pseudo-arc, and a non-Desarguesian `5`-element pseudo-arc over
   `GaloisField 3 2` whose projection from `π 0` lies in a Desarguesian spread.

## Main results

* `PaperLib.FiniteField.eq_smul_id_of_qLinearized_quad_rel_of_ne`: unconditional `E`-linearity from
  the quadratic `q`-linearized relation over any finite field extension `E / F` (including
  `|F| = 2`).
* `PaperLib.FiniteField.eq_smul_id_of_qLinearized_quad_rel`: specialization to `|F| ≥ 3` and
  `[E : F] ≥ 2` with nonzero endomorphisms.
* `PaperLib.Projectivization.exists_isDesarguesianSpread_of_odd_pseudoArc_proj`: Desarguesian
  spread embedding in odd characteristic from a Desarguesian projection and the conic property.
* `PaperLib.FiniteField.exists_quad_rel_smul_id_galoisField_three_two`,
  `PaperLib.FiniteField.exists_quad_rel_smul_id_galoisField_two_two`,
  `PaperLib.FiniteField.exists_quad_rel_not_smul_id_of_left_zero`,
  `PaperLib.Projectivization.exists_isPseudoArc_proj_conic_galoisField_three_two`,
  `PaperLib.Projectivization.exists_pseudoArc_proj_not_desarguesian_fin_five_galoisField_three_two`:
  concrete positive and sharpness witnesses.

## References

* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Encyclopedia of Mathematics and its
  Applications 20, Cambridge University Press, 1997, Ch. 2.
* O. Polverino, *Linear sets in finite projective spaces*, Discrete Math. **310** (2010),
  3096–3107.
* B. Segre, *Ovals in a finite projective plane*, Canad. J. Math. **7** (1955), 414–416.
-/

public section

open FiniteField LinearMap Projectivization Polynomial
open scoped LinearAlgebra.Projectivization

namespace PaperLib

/-! ### 1. Quadratic Relation Linearization -/

namespace FiniteField

section QLinearizedQuadRel

private lemma coeff_qPoly_eq {E : Type*} [Field E] {q h : ℕ} (hq : 1 < q)
    (c : Fin h → E) (i : Fin h) :
    (∑ j : Fin h, C (c j) * X ^ (q ^ (j : ℕ))).coeff (q ^ (i : ℕ)) = c i := by
  simp only [finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    refine ite_eq_right_iff.mpr fun heq ↦ ?_
    exact False.elim (hj (Fin.ext (Nat.pow_right_injective hq heq.symm)))
  · intro hi
    exact False.elim (hi (Finset.mem_univ _))

private lemma natDegree_qPoly_le {E : Type*} [Field E] {q h : ℕ} (hq : 0 < q) (hh : 1 ≤ h)
    (c : Fin h → E) :
    (∑ i : Fin h, C (c i) * X ^ (q ^ (i : ℕ))).natDegree ≤ q ^ (h - 1) := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  simp only [finsetSum_coeff, coeff_C_mul_X_pow]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  refine ite_eq_right_iff.mpr fun heq ↦ ?_
  have hle : q ^ (i : ℕ) ≤ q ^ (h - 1) := Nat.pow_le_pow_right hq (by omega)
  omega

private lemma eq_C_mul_X_of_natDegree_le_one_qPoly {E : Type*} [Field E] {q h : ℕ}
    (hq : 2 ≤ q) (hh : 1 ≤ h) (c : Fin h → E)
    (hdeg : (∑ i : Fin h, C (c i) * X ^ (q ^ (i : ℕ))).natDegree ≤ 1) :
    (∑ i : Fin h, C (c i) * X ^ (q ^ (i : ℕ))) = C (c ⟨0, by omega⟩) * X := by
  set P : Polynomial E := ∑ i : Fin h, C (c i) * X ^ (q ^ (i : ℕ))
  have hzero : ∀ i : Fin h, i ≠ ⟨0, by omega⟩ → c i = 0 := fun i hi ↦ by
    have hi1 : 1 ≤ (i : ℕ) := Nat.pos_of_ne_zero fun h0 ↦ hi (Fin.ext h0)
    have hq_le : 2 ≤ q ^ (i : ℕ) := hq.trans (Nat.le_self_pow (by omega) q)
    rw [← coeff_qPoly_eq (by omega : 1 < q) c i]
    exact coeff_eq_zero_of_natDegree_lt (by change P.natDegree < _; omega)
  simp only [P]
  rw [Finset.sum_eq_single ⟨0, by omega⟩]
  · simp
  · intro j _ hj; rw [hzero j hj, map_zero, zero_mul]
  · intro h0; exact False.elim (h0 (Finset.mem_univ _))

/-- Unconditional quadratic-relation linearization over any finite field extension `E / F`
(including `|F| = 2` and `[E : F] = 1`): if `F`-linear endomorphisms `f₁, f₂` satisfy the
quadratic relation `(r₂ - r₁) * f₁ x * f₂ x + r₁ * x * f₁ x - r₂ * x * f₂ x = 0` for all `x : E`
with `r₁ ≠ 0`, `r₂ ≠ 0`, and `r₁ ≠ r₂`, then both `f₁` and `f₂` are `E`-scalar multiples of the
identity. -/
theorem eq_smul_id_of_qLinearized_quad_rel_of_ne
    {F E : Type*} [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]
    {f₁ f₂ : E →ₗ[F] E}
    {r₁ r₂ : E} (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (hr : r₁ ≠ r₂)
    (hrel : ∀ x : E, (r₂ - r₁) * f₁ x * f₂ x + r₁ * x * f₁ x - r₂ * x * f₂ x = 0) :
    ∃ d₁ d₂ : E, (∀ x : E, f₁ x = d₁ * x) ∧ (∀ x : E, f₂ x = d₂ * x) := by
  classical
  have := Fintype.ofFinite F
  have := Fintype.ofFinite E
  by_cases hf₁ : f₁ = 0
  · refine ⟨0, 0, fun x ↦ by simp [hf₁], fun x ↦ ?_⟩
    by_cases hx : x = 0
    · subst hx; simp
    · have h0 : r₂ * x * f₂ x = 0 := by simpa [hf₁] using hrel x
      simpa using (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hr₂ hx)
  by_cases hf₂ : f₂ = 0
  · refine ⟨0, 0, fun x ↦ ?_, fun x ↦ by simp [hf₂]⟩
    by_cases hx : x = 0
    · subst hx; simp
    · have h0 : r₁ * x * f₁ x = 0 := by simpa [hf₂] using hrel x
      simpa using (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hr₁ hx)
  set h := Module.finrank F E
  set q := Nat.card F
  have hq : 2 ≤ q := Finite.one_lt_card
  have hh1 : 1 ≤ h := Module.finrank_pos
  let c₁ : Fin h → E := (qLinearizedFinEquiv F E rfl).symm f₁
  let c₂ : Fin h → E := (qLinearizedFinEquiv F E rfl).symm f₂
  let P₁ : Polynomial E := ∑ i : Fin h, C (c₁ i) * X ^ (q ^ (i : ℕ))
  let P₂ : Polynomial E := ∑ i : Fin h, C (c₂ i) * X ^ (q ^ (i : ℕ))
  have hP₁_eval : ∀ x : E, P₁.eval x = f₁ x := fun x ↦ by
    simp only [P₁, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, c₁]
    exact qLinearizedFinEquiv_symm_eval rfl f₁ x
  have hP₂_eval : ∀ x : E, P₂.eval x = f₂ x := fun x ↦ by
    simp only [P₂, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, c₂]
    exact qLinearizedFinEquiv_symm_eval rfl f₂ x
  have hP₁_deg : P₁.natDegree ≤ q ^ (h - 1) := natDegree_qPoly_le (by omega) hh1 c₁
  have hP₂_deg : P₂.natDegree ≤ q ^ (h - 1) := natDegree_qPoly_le (by omega) hh1 c₂
  have hdeg_le_one : P₁.natDegree ≤ 1 ∧ P₂.natDegree ≤ 1 := by
    by_cases hh2 : 2 ≤ h
    · have hP_ne_of : ∀ (f : E →ₗ[F] E), f ≠ 0 →
          (∑ i : Fin h, C ((qLinearizedFinEquiv F E rfl).symm f i) * X ^ (q ^ (i : ℕ))) ≠ 0 :=
        fun f hf h0 ↦ by
          set c := (qLinearizedFinEquiv F E rfl).symm f
          have hc_ne : c ≠ 0 :=
            fun hc0 ↦ hf ((map_eq_zero_iff _ (qLinearizedFinEquiv F E rfl).symm.injective).mp hc0)
          obtain ⟨i, hi⟩ := Function.ne_iff.mp hc_ne
          have hcoeff := coeff_qPoly_eq (by omega : 1 < q) c i
          rw [h0, coeff_zero] at hcoeff; exact hi hcoeff.symm
      have hP₁_ne : P₁ ≠ 0 := hP_ne_of f₁ hf₁
      have hP₂_ne : P₂ ≠ 0 := hP_ne_of f₂ hf₂
      let P : Polynomial E := C (r₂ - r₁) * P₁ * P₂ + C r₁ * X * P₁ - C r₂ * X * P₂
      have hP_eval : ∀ x : E, P.eval x = 0 := fun x ↦ by
        simp only [P, eval_sub, eval_add, eval_mul, eval_C, eval_X, hP₁_eval, hP₂_eval]
        exact hrel x
      have hcardE : Fintype.card E = q ^ h := by
        rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F) (V := E)]
      have hqh_gt1 : 1 < q ^ h := by
        have h4 : 4 ≤ q ^ h := calc
          4 = 2 ^ 2 := by norm_num
          _ ≤ q ^ 2 := Nat.pow_le_pow_left hq 2
          _ ≤ q ^ h := Nat.pow_le_pow_right (by omega) hh2
        omega
      have hP_deg_le : P.natDegree ≤ q ^ h := by
        have hdeg1 : (C (r₂ - r₁) * P₁ * P₂).natDegree ≤ 2 * q ^ (h - 1) := by
          have := natDegree_C_mul_le (r₂ - r₁) P₁
          have := natDegree_mul_le (p := C (r₂ - r₁) * P₁) (q := P₂); omega
        have hdeg2 : (C r₁ * X * P₁).natDegree ≤ 1 + q ^ (h - 1) := by
          have : (C r₁ * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans (by simp)
          have := natDegree_mul_le (p := C r₁ * X) (q := P₁); omega
        have hdeg3 : (C r₂ * X * P₂).natDegree ≤ 1 + q ^ (h - 1) := by
          have : (C r₂ * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans (by simp)
          have := natDegree_mul_le (p := C r₂ * X) (q := P₂); omega
        have hq_pow_ge : 2 ≤ q ^ (h - 1) := hq.trans (Nat.le_self_pow (by omega) q)
        have hP_le2 : P.natDegree ≤ 2 * q ^ (h - 1) := (natDegree_sub_le _ _).trans
          (max_le ((natDegree_add_le _ _).trans (max_le hdeg1 (by omega))) (by omega))
        have hsplit : q ^ h = q * q ^ (h - 1) := by
          conv_lhs => rw [show h = (h - 1) + 1 by omega, pow_succ, mul_comm]
        have hpow_le : 2 * q ^ (h - 1) ≤ q ^ h := hsplit ▸ Nat.mul_le_mul_right _ hq
        omega
      have hP_zero : P = 0 := by
        set a : E := P.coeff (q ^ h)
        let Q : Polynomial E := P - C a * (X ^ (q ^ h) - X)
        have hQ_eval : ∀ x : E, Q.eval x = 0 := fun x ↦ by
          have hxpow : x ^ (q ^ h) = x := by rw [← hcardE]; exact FiniteField.pow_card x
          simp only [Q, eval_sub, eval_mul, eval_C, eval_pow, eval_X, hP_eval, hxpow, sub_self,
            mul_zero]
        have hQ_zero : Q = 0 := by
          by_contra hQne
          have hcard_le : Fintype.card E ≤ Q.natDegree := calc
            Fintype.card E = (Finset.univ : Finset E).card := Finset.card_univ.symm
            _ ≤ Q.roots.toFinset.card := Finset.card_le_card fun x _ ↦
                Multiset.mem_toFinset.mpr ((mem_roots hQne).mpr (by rw [IsRoot.def, hQ_eval]))
            _ ≤ Q.roots.card := Multiset.toFinset_card_le _
            _ ≤ Q.natDegree := Polynomial.card_roots' _
          have hQ_lt : Q.natDegree < q ^ h := by
            rw [natDegree_lt_iff_degree_lt hQne, degree_lt_iff_coeff_zero]
            intro n hn
            simp only [Q, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X]
            rcases eq_or_lt_of_le hn with rfl | hlt
            · simp [a, Nat.ne_of_lt hqh_gt1]
            · have hP0 : P.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
              have h1n : (1 : ℕ) ≠ n := by omega
              have hnq : n ≠ q ^ h := Nat.ne_of_gt hlt
              simp [hP0, h1n, hnq]
          omega
        have hP_eq : P = C a * (X ^ (q ^ h) - X) := sub_eq_zero.mp hQ_zero
        have hP₁_c0 : P₁.coeff 0 = 0 := by rw [coeff_zero_eq_eval_zero, hP₁_eval 0, map_zero]
        have hP₂_c0 : P₂.coeff 0 = 0 := by rw [coeff_zero_eq_eval_zero, hP₂_eval 0, map_zero]
        have hP_c1 : P.coeff 1 = 0 := by
          have hmul1 : (P₁ * P₂).coeff 1 = 0 := by
            rw [coeff_mul]
            refine Finset.sum_eq_zero fun ab hab ↦ ?_
            have hsum := Finset.mem_antidiagonal.mp hab
            rcases Nat.eq_zero_or_pos ab.1 with h0 | hpos
            · rw [h0, hP₁_c0, zero_mul]
            · rw [show ab.2 = 0 by omega, hP₂_c0, mul_zero]
          simp only [P, coeff_sub, coeff_add, mul_assoc, coeff_C_mul, coeff_X_mul, hmul1, hP₁_c0,
            hP₂_c0, mul_zero, add_zero, sub_zero]
        have ha_zero : a = 0 := by
          have hc1 := congrArg (fun p : Polynomial E ↦ p.coeff 1) hP_eq
          have h1q : (1 : ℕ) ≠ q ^ h := Nat.ne_of_lt hqh_gt1
          simpa [hP_c1, coeff_X_pow, coeff_X, h1q] using hc1
        rw [hP_eq, ha_zero, map_zero, zero_mul]
      have hr21 : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr hr.symm
      by_cases h1 : 1 < P₁.natDegree <;> by_cases h2 : 1 < P₂.natDegree
      · exfalso
        have hmul_eq : C (r₂ - r₁) * P₁ * P₂ = C r₂ * X * P₂ - C r₁ * X * P₁ := by
          linear_combination hP_zero
        have hLHS : (C (r₂ - r₁) * P₁ * P₂).natDegree = P₁.natDegree + P₂.natDegree := by
          rw [mul_assoc, natDegree_C_mul hr21, natDegree_mul hP₁_ne hP₂_ne]
        have hRHS1 : (C r₂ * X * P₂).natDegree ≤ 1 + P₂.natDegree := (natDegree_mul_le).trans
          (Nat.add_le_add_right ((natDegree_C_mul_le _ _).trans (by simp)) _)
        have hRHS2 : (C r₁ * X * P₁).natDegree ≤ 1 + P₁.natDegree := (natDegree_mul_le).trans
          (Nat.add_le_add_right ((natDegree_C_mul_le _ _).trans (by simp)) _)
        have hRHS : (C r₂ * X * P₂ - C r₁ * X * P₁).natDegree < P₁.natDegree + P₂.natDegree :=
          (natDegree_sub_le _ _).trans_lt (max_lt (by omega) (by omega))
        rw [← hmul_eq, hLHS] at hRHS; exact Nat.lt_irrefl _ hRHS
      · exfalso
        have hP₂_eq : P₂ = C (c₂ ⟨0, by omega⟩) * X :=
          eq_C_mul_X_of_natDegree_le_one_qPoly hq hh1 c₂ (Nat.le_of_not_lt h2)
        set b := c₂ ⟨0, by omega⟩
        have hb : b ≠ 0 := fun hb0 ↦ hP₂_ne (by rw [hP₂_eq, hb0, map_zero, zero_mul])
        have hmulX : X * (C ((r₂ - r₁) * b + r₁) * P₁ - C (r₂ * b) * X) = 0 := by
          have hid : X * (C ((r₂ - r₁) * b + r₁) * P₁ - C (r₂ * b) * X) =
              C (r₂ - r₁) * P₁ * (C b * X) + C r₁ * X * P₁ - C r₂ * X * (C b * X) := by
            simp only [map_add, map_mul]; ring
          rw [hid, ← hP₂_eq]; exact hP_zero
        have hlin : C ((r₂ - r₁) * b + r₁) * P₁ = C (r₂ * b) * X :=
          sub_eq_zero.mp ((mul_eq_zero.mp hmulX).resolve_left X_ne_zero)
        have hcoeff_ne : (r₂ - r₁) * b + r₁ ≠ 0 := fun h0 ↦ by
          rw [h0, map_zero, zero_mul] at hlin
          exact mul_ne_zero (C_ne_zero.mpr (mul_ne_zero hr₂ hb)) X_ne_zero hlin.symm
        have hdeg : P₁.natDegree = 1 := by
          rw [← natDegree_C_mul hcoeff_ne, hlin, natDegree_C_mul (mul_ne_zero hr₂ hb), natDegree_X]
        omega
      · exfalso
        have hP₁_eq : P₁ = C (c₁ ⟨0, by omega⟩) * X :=
          eq_C_mul_X_of_natDegree_le_one_qPoly hq hh1 c₁ (Nat.le_of_not_lt h1)
        set a := c₁ ⟨0, by omega⟩
        have ha : a ≠ 0 := fun ha0 ↦ hP₁_ne (by rw [hP₁_eq, ha0, map_zero, zero_mul])
        have hmulX : X * (C ((r₂ - r₁) * a - r₂) * P₂ + C (r₁ * a) * X) = 0 := by
          have hid : X * (C ((r₂ - r₁) * a - r₂) * P₂ + C (r₁ * a) * X) =
              C (r₂ - r₁) * (C a * X) * P₂ + C r₁ * X * (C a * X) - C r₂ * X * P₂ := by
            simp only [map_sub, map_mul]; ring
          rw [hid, ← hP₁_eq]; exact hP_zero
        have hlin : C ((r₂ - r₁) * a - r₂) * P₂ = C (-(r₁ * a)) * X := by
          have h0 := (mul_eq_zero.mp hmulX).resolve_left X_ne_zero
          rw [map_neg]; linear_combination h0
        have hcoeff_ne : (r₂ - r₁) * a - r₂ ≠ 0 := fun h0 ↦ by
          rw [h0, map_zero, zero_mul] at hlin
          exact mul_ne_zero (C_ne_zero.mpr (neg_ne_zero.mpr (mul_ne_zero hr₁ ha))) X_ne_zero
            hlin.symm
        have hdeg : P₂.natDegree = 1 := by
          rw [← natDegree_C_mul hcoeff_ne, hlin,
            natDegree_C_mul (neg_ne_zero.mpr (mul_ne_zero hr₁ ha)), natDegree_X]
        omega
      · exact ⟨Nat.le_of_not_lt h1, Nat.le_of_not_lt h2⟩
    · have hh0 : h - 1 = 0 := by omega
      rw [hh0, pow_zero] at hP₁_deg hP₂_deg; exact ⟨hP₁_deg, hP₂_deg⟩
  have hP₁_eq : P₁ = C (c₁ ⟨0, by omega⟩) * X :=
    eq_C_mul_X_of_natDegree_le_one_qPoly hq hh1 c₁ hdeg_le_one.1
  have hP₂_eq : P₂ = C (c₂ ⟨0, by omega⟩) * X :=
    eq_C_mul_X_of_natDegree_le_one_qPoly hq hh1 c₂ hdeg_le_one.2
  refine ⟨c₁ ⟨0, by omega⟩, c₂ ⟨0, by omega⟩,
    fun x ↦ by rw [← hP₁_eval x, hP₁_eq, eval_mul, eval_C, eval_X],
    fun x ↦ by rw [← hP₂_eval x, hP₂_eq, eval_mul, eval_C, eval_X]⟩

/-- If two nonzero `F`-linear endomorphisms `f₁, f₂` of a finite extension `E / F`
(`|F| ≥ 3`, `[E : F] ≥ 2`) satisfy the quadratic relation
`(r₂ - r₁) * f₁ x * f₂ x + r₁ * x * f₁ x - r₂ * x * f₂ x = 0` for all `x : E` with
`r₁, r₂ ≠ 0` and `r₁ ≠ r₂`, then both `f₁` and `f₂` are `E`-scalar multiples of the identity.
(See `PaperLib.FiniteField.eq_smul_id_of_qLinearized_quad_rel_of_ne` for the unconditional form
without cardinality or extension-degree restrictions.) -/
theorem eq_smul_id_of_qLinearized_quad_rel
    {F E : Type*} [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]
    (hq : 3 ≤ Nat.card F) (hh2 : 2 ≤ Module.finrank F E)
    {f₁ f₂ : E →ₗ[F] E} (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0)
    {r₁ r₂ : E} (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (hr : r₁ ≠ r₂)
    (hrel : ∀ x : E, (r₂ - r₁) * f₁ x * f₂ x + r₁ * x * f₁ x - r₂ * x * f₂ x = 0) :
    ∃ d₁ d₂ : E, (∀ x : E, f₁ x = d₁ * x) ∧ (∀ x : E, f₂ x = d₂ * x) := by
  have _ := hq; have _ := hh2; have _ := hf₁; have _ := hf₂
  exact eq_smul_id_of_qLinearized_quad_rel_of_ne hr₁ hr₂ hr hrel

end QLinearizedQuadRel

end FiniteField

/-! ### 2. Desarguesian Spread Embedding in Odd Characteristic -/

namespace Projectivization

section OddPseudoSpreadHelpers

private lemma three_le_natCard_of_odd {F : Type*} [Field F] [Finite F]
    (hodd : Odd (Nat.card F)) : 3 ≤ Nat.card F := by
  have h2 : 2 ≤ Nat.card F := Finite.one_lt_card
  have hmod : Nat.card F % 2 = 1 := Nat.odd_iff.mp hodd
  omega

private lemma exists_notMem_finset {ι : Type*} [Fintype ι] (s : Finset ι)
    (hs : s.card < Fintype.card ι) : ∃ x : ι, x ∉ s := by
  by_contra! h
  have hle : Fintype.card ι ≤ s.card := by
    rw [← Finset.card_univ]
    exact Finset.card_le_card fun x _ ↦ h x
  omega

private lemma quadraticForm_fin_three_eq_of_basis_isotropic {E : Type*} [Field E]
    (Q : QuadraticForm E (Fin 3 → E))
    (h0 : Q ![1, 0, 0] = 0) (h1 : Q ![0, 1, 0] = 0) (h2 : Q ![0, 0, 1] = 0) (y : Fin 3 → E) :
    Q y = QuadraticMap.polar Q ![1, 0, 0] ![0, 1, 0] * y 0 * y 1 +
      QuadraticMap.polar Q ![1, 0, 0] ![0, 0, 1] * y 0 * y 2 +
      QuadraticMap.polar Q ![0, 1, 0] ![0, 0, 1] * y 1 * y 2 := by
  let e₀ : Fin 3 → E := ![1, 0, 0]
  let e₁ : Fin 3 → E := ![0, 1, 0]
  let e₂ : Fin 3 → E := ![0, 0, 1]
  have hy : y = y 0 • e₀ + y 1 • e₁ + y 2 • e₂ := by
    ext i; fin_cases i <;> simp [e₀, e₁, e₂]
  conv_lhs => rw [hy]
  rw [QuadraticMap.map_add Q, QuadraticMap.map_add Q, QuadraticMap.polar_add_left]
  rw [QuadraticMap.map_smul, QuadraticMap.map_smul, QuadraticMap.map_smul]
  rw [QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right,
    QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right,
    QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right]
  rw [h0, h1, h2]
  simp only [smul_eq_mul, mul_zero, zero_add, add_zero]
  ring

private lemma quad_rel_from_conic
    {F E ι : Type*} [Field F] [Field E] [Algebra F E] [Fintype ι]
    (hcard : 7 ≤ Fintype.card ι) {i₀ i₁ i₂ i₃ : ι}
    (hi₀₁ : i₀ ≠ i₁) (hi₀₂ : i₀ ≠ i₂) (hi₀₃ : i₀ ≠ i₃)
    (hi₁₂ : i₁ ≠ i₂) (hi₁₃ : i₁ ≠ i₃) (hi₂₃ : i₂ ≠ i₃)
    (c : ι → E) (g : ι → (E →ₗ[F] E))
    (hc_i₃ : c i₃ = 1) (hg_i₃ : g i₃ = 1)
    (hc_ne : ∀ i, i ≠ i₀ → i ≠ i₁ → i ≠ i₂ → c i ≠ 0)
    (hc_inj : ∀ i j, i ≠ i₀ → i ≠ i₁ → i ≠ i₂ → j ≠ i₀ → j ≠ i₁ → j ≠ i₂ → i ≠ j → c i ≠ c j)
    (hg_inj : ∀ i, i ≠ i₀ → i ≠ i₁ → i ≠ i₂ → Function.Injective (g i))
    (hg_mul_inj : ∀ i j, i ≠ i₀ → i ≠ i₁ → i ≠ i₂ → j ≠ i₀ → j ≠ i₁ → j ≠ i₂ → i ≠ j →
      Function.Injective (fun t ↦ c j * g i t - c i * g j t))
    (hg_sub_inj : ∀ i j, i ≠ i₀ → i ≠ i₁ → i ≠ i₂ → j ≠ i₀ → j ≠ i₁ → j ≠ i₂ → i ≠ j →
      Function.Injective (fun t ↦ g i t - g j t))
    (hg_three_inj : ∀ i j l, i ≠ i₀ → i ≠ i₁ → i ≠ i₂ → j ≠ i₀ → j ≠ i₁ → j ≠ i₂ →
      l ≠ i₀ → l ≠ i₁ → l ≠ i₂ → i ≠ j → i ≠ l → j ≠ l →
      Function.Injective (fun t ↦ (c j - c l) * g i t + (c l - c i) * g j t +
        (c i - c j) * g l t))
    (hconic : ∀ A : Set (ℙ E (Fin 3 → E)), IsPlanarArc A → A.ncard = Fintype.card ι →
      ∃ Q : QuadraticForm E (Fin 3 → E), Q.Nondegenerate ∧ A ⊆ projectiveQuadric Q)
    {i j : ι} (hi₀ : i ≠ i₀) (hi₁ : i ≠ i₁) (hi₂ : i ≠ i₂)
    (hj₀ : j ≠ i₀) (hj₁ : j ≠ i₁) (hj₂ : j ≠ i₂) :
    let r : ι → E := fun k ↦ 1 - (c k)⁻¹
    ∀ x : E, (r j - r i) * g i x * g j x + r i * x * g i x - r j * x * g j x = 0 := by
  classical
  intro r x
  by_cases hx : x = 0
  · subst hx; simp
  obtain ⟨hv, harc, hncard⟩ := planarArc_of_traceAdjoint (by omega) hi₀₁ hi₀₂ hi₁₂ c g hc_ne
    hc_inj hg_inj hg_mul_inj hg_sub_inj hg_three_inj hx
  obtain ⟨Q, hQ_nondeg, hAQ⟩ := hconic _ harc hncard
  have hQ_pt : ∀ k : ι,
      Q (if k = i₀ then ![0, 0, 1] else if k = i₁ then ![1, 0, 0] else if k = i₂ then ![0, 1, 0]
        else ![x, c k * x, g k x]) = 0 := fun k ↦
    (mk_mem_projectiveQuadric_iff (hv k)).mp (hAQ ⟨k, rfl⟩)
  have hQ0 : Q ![0, 0, 1] = 0 := by simpa using hQ_pt i₀
  have hQ1 : Q ![1, 0, 0] = 0 := by simpa [hi₀₁.symm] using hQ_pt i₁
  have hQ2 : Q ![0, 1, 0] = 0 := by simpa [hi₀₂.symm, hi₁₂.symm] using hQ_pt i₂
  have hQ3 : Q ![x, x, x] = 0 := by
    have h0 := hQ_pt i₃
    have hg3x : g i₃ x = x := by rw [hg_i₃, one_apply_eq_self]
    simpa [hi₀₃.symm, hi₁₃.symm, hi₂₃.symm, hc_i₃, hg3x] using h0
  set A : E := QuadraticMap.polar Q ![1, 0, 0] ![0, 1, 0]
  set B : E := QuadraticMap.polar Q ![1, 0, 0] ![0, 0, 1]
  set C : E := QuadraticMap.polar Q ![0, 1, 0] ![0, 0, 1]
  have hQ_form : ∀ y : Fin 3 → E, Q y = A * y 0 * y 1 + B * y 0 * y 2 + C * y 1 * y 2 :=
    quadraticForm_fin_three_eq_of_basis_isotropic Q hQ1 hQ2 hQ0
  have hABC : A + B + C = 0 := by
    have h3 : (A + B + C) * (x * x) = 0 := by
      have h3' := hQ_form ![x, x, x]
      rw [hQ3] at h3'
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h3'
      linear_combination -h3'
    exact (mul_eq_zero.mp h3).resolve_right (mul_ne_zero hx hx)
  have hQ_norm : ∀ y : Fin 3 → E, Q y = A * y 0 * y 1 + B * y 0 * y 2 - (A + B) * y 1 * y 2 :=
    fun y ↦ by
      have hC : C = -(A + B) := eq_neg_of_add_eq_zero_right hABC
      rw [hQ_form y, hC]
      ring
  have hfin3 : Module.finrank E (Fin 3 → E) = 3 := by simp
  have hB_ne : B ≠ 0 := by
    intro hB0
    let p₀ : ℙ E (Fin 3 → E) := mk E ![0, 0, 1] (fun h ↦ one_ne_zero (congrFun h 2))
    let p₁ : ℙ E (Fin 3 → E) := mk E ![1, 0, 0] (fun h ↦ one_ne_zero (congrFun h 0))
    have hp₀₁ : p₀ ≠ p₁ := fun h ↦ by
      obtain ⟨α, hα⟩ := (mk_eq_mk_iff' E _ _ _ _).mp h
      exact one_ne_zero (α := E) (by simpa using (congrFun hα 2).symm)
    refine not_line_subset_projectiveQuadric_of_nondegenerate_finrank_three hfin3 hQ_nondeg
      (joinLine p₀ p₁) (finrank_submodule_joinLine_eq_two_iff.mpr hp₀₁) fun q hq ↦ ?_
    induction q using ind with | h y hy =>
    have hy_mem := (Subspace.mem_submodule_iff (joinLine p₀ p₁) hy).mpr hq
    rw [submodule_joinLine, submodule_mk, submodule_mk] at hy_mem
    obtain ⟨u₁, hu₁, u₂, hu₂, hsum⟩ := Submodule.mem_sup.mp hy_mem
    obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
    obtain ⟨β, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
    have hy1 : y 1 = 0 := by simpa using (congrFun hsum 1).symm
    rw [mk_mem_projectiveQuadric_iff hy, hQ_norm y, hy1, hB0]
    ring
  have h_eq : ∀ k : ι, k ≠ i₀ → k ≠ i₁ → k ≠ i₂ →
      (A / B) * (x - g k x) = r k * g k x := fun k hk₀ hk₁ hk₂ ↦ by
    have hkQ : Q ![x, c k * x, g k x] = 0 := by
      simpa [hk₀, hk₁, hk₂] using hQ_pt k
    rw [hQ_norm] at hkQ
    have hck : c k ≠ 0 := hc_ne k hk₀ hk₁ hk₂
    simp only [r, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hkQ ⊢
    have hkQ' : A * c k * x + B * g k x - (A + B) * c k * g k x = 0 :=
      (mul_eq_zero.mp (by linear_combination hkQ)).resolve_left hx
    field_simp [hB_ne, hck]
    linear_combination hkQ'
  have hi_eq := h_eq i hi₀ hi₁ hi₂
  have hj_eq := h_eq j hj₀ hj₁ hj₂
  calc
    (r j - r i) * g i x * g j x + r i * x * g i x - r j * x * g j x
        = (r i * g i x) * (x - g j x) - (r j * g j x) * (x - g i x) := by ring
    _ = ((A / B) * (x - g i x)) * (x - g j x) - ((A / B) * (x - g j x)) * (x - g i x) := by
        rw [hi_eq, hj_eq]
    _ = 0 := by ring

end OddPseudoSpreadHelpers

/-- **Odd-characteristic pseudo-arc Desarguesian embedding**: if `π : ι → Submodule F V` is a
pseudo-arc of `(h - 1)`-spaces of parameter `3` over a finite field `F` of odd cardinality
(`h = Module.finrank F E ≥ 2`, `7 ≤ Fintype.card ι`) such that projecting from some `π i` lands in
a Desarguesian spread over `E` and every trace-adjoint planar arc of size `|ι|` in `ℙ E E³`
lies on a nondegenerate conic, then `π` is contained in a Desarguesian spread modeled on `E³`. -/
theorem exists_isDesarguesianSpread_of_odd_pseudoArc_proj
    {F E V ι : Type*} [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]
    [AddCommGroup V] [Module F V] [Fintype ι]
    (hodd : Odd (Nat.card F)) (hh2 : 2 ≤ Module.finrank F E)
    (hcard : 7 ≤ Fintype.card ι)
    {π : ι → Submodule F V}
    (hπ : IsPseudoArc (Module.finrank F E) 3 π)
    (hconic : ∀ A : Set (ℙ E (Fin 3 → E)), IsPlanarArc A → A.ncard = Fintype.card ι →
      ∃ Q : QuadraticForm E (Fin 3 → E), Q.Nondegenerate ∧ A ⊆ projectiveQuadric Q)
    (hproj : ∃ i : ι, ∃ S' : Set (Submodule F (V ⧸ π i)),
      IsDesarguesianSpread E 2 S' ∧ Set.range (projSystemProj π i) ⊆ S') :
    ∃ S : Set (Submodule F V), IsDesarguesianSpread E 3 S ∧ Set.range π ⊆ S := by
  classical
  have hq3 : 3 ≤ Nat.card F := three_le_natCard_of_odd hodd
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega : 0 < Module.finrank F E)
  have hV_dim : Module.finrank F V = 3 * Module.finrank F E := (isPseudoArc_iff.mp hπ).1
  have : FiniteDimensional F V := Module.finite_of_finrank_pos (by rw [hV_dim]; omega)
  obtain ⟨i₀, i₁, i₂, i₃, Φ, c, f, hi₀₁, hi₀₂, hi₀₃, hi₁₂, hi₁₃, hi₂₃,
    hπ₀, hπ₁, hπ₂, hc_i₃, hf_i₃, hc_ne, hc_inj, hmem⟩ :=
    exists_normalized_pseudoArc_coords (by omega) hπ hproj
  obtain ⟨hg_i₃, _, hg_inj, _, hg_sub_inj, hg_mul_inj, hg_three_inj⟩ :=
    traceAdjoint_injectivity_props hπ hi₁₂ Φ c f hπ₁ hπ₂ hf_i₃ hc_ne hc_inj hmem
  let g : ι → (E →ₗ[F] E) := fun i ↦ (f i).traceAdjoint
  let r : ι → E := fun k ↦ 1 - (c k)⁻¹
  have hf_smul : ∀ i, i ≠ i₀ → i ≠ i₁ → i ≠ i₂ →
      ∃ d : E, ∀ x : E, f i x = d * x := by
    intro i hi₀ hi₁ hi₂
    by_cases hi₃ : i = i₃
    · subst hi₃
      exact ⟨1, fun x ↦ by simp [hf_i₃]⟩
    · have hcard5 : ({i₀, i₁, i₂, i₃, i} : Finset ι).card < Fintype.card ι := by
        have h1 : ({i₀, i₁, i₂, i₃, i} : Finset ι).card ≤ 5 :=
          (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
            ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
              ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)))))
        omega
      obtain ⟨j, hj⟩ := exists_notMem_finset {i₀, i₁, i₂, i₃, i} hcard5
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
        Finset.mem_singleton, not_or, not_or, not_or, not_or] at hj
      have hj₀ : j ≠ i₀ := hj.1
      have hj₁ : j ≠ i₁ := hj.2.1
      have hj₂ : j ≠ i₂ := hj.2.2.1
      have hj₃ : j ≠ i₃ := hj.2.2.2.1
      have hij : i ≠ j := Ne.symm hj.2.2.2.2
      have hgi_ne : g i ≠ 0 := fun h0 ↦
        one_ne_zero ((hg_inj i hi₀ hi₁ hi₂) (by simp [h0] : g i 1 = g i 0))
      have hgj_ne : g j ≠ 0 := fun h0 ↦
        one_ne_zero ((hg_inj j hj₀ hj₁ hj₂) (by simp [h0] : g j 1 = g j 0))
      have hri : r i ≠ 0 := fun heq ↦ by
        simp only [r, sub_eq_zero] at heq
        have hci1 : c i = 1 := inv_injective (by simpa using heq.symm)
        exact hc_inj i i₃ hi₀ hi₁ hi₂ hi₀₃.symm hi₁₃.symm hi₂₃.symm hi₃
          (hci1.trans hc_i₃.symm)
      have hrj : r j ≠ 0 := fun heq ↦ by
        simp only [r, sub_eq_zero] at heq
        have hcj1 : c j = 1 := inv_injective (by simpa using heq.symm)
        exact hc_inj j i₃ hj₀ hj₁ hj₂ hi₀₃.symm hi₁₃.symm hi₂₃.symm hj₃
          (hcj1.trans hc_i₃.symm)
      have hrij : r i ≠ r j := fun heq ↦ by
        simp only [r] at heq
        have hcij : c i = c j := inv_injective (by linear_combination -heq)
        exact hc_inj i j hi₀ hi₁ hi₂ hj₀ hj₁ hj₂ hij hcij
      have hrel := quad_rel_from_conic hcard hi₀₁ hi₀₂ hi₀₃ hi₁₂ hi₁₃ hi₂₃ c g hc_i₃ hg_i₃
        hc_ne hc_inj hg_inj hg_mul_inj hg_sub_inj hg_three_inj hconic hi₀ hi₁ hi₂ hj₀ hj₁ hj₂
      obtain ⟨d₁, _, hd₁, _⟩ :=
        PaperLib.FiniteField.eq_smul_id_of_qLinearized_quad_rel hq3 hh2 hgi_ne hgj_ne hri hrj
          hrij hrel
      have hgi_eq : g i = Algebra.lmul F E d₁ := LinearMap.ext fun x ↦ hd₁ x
      have hfi_eq : f i = Algebra.lmul F E d₁ := by
        calc
          f i = (f i).traceAdjoint.traceAdjoint := (traceAdjoint_traceAdjoint _).symm
          _ = (g i).traceAdjoint := rfl
          _ = (Algebra.lmul F E d₁).traceAdjoint := by rw [hgi_eq]
          _ = Algebra.lmul F E d₁ := PaperLib.LinearMap.traceAdjoint_lmul d₁
      exact ⟨d₁, fun x ↦ by rw [hfi_eq, Algebra.coe_lmul_eq_mul, mul_apply']⟩
  refine ⟨(Submodule.map Φ.toLinearMap) '' stdDesarguesianSpread F E 3,
    (isDesarguesianSpread_iff E).mpr ⟨Φ, rfl⟩, ?_⟩
  rintro _ ⟨i, rfl⟩
  by_cases hi₀ : i = i₀
  · subst hi₀
    exact ⟨(Submodule.span E {![0, 0, 1]}).restrictScalars F,
      mem_stdDesarguesianSpread.mpr ⟨![0, 0, 1], fun h ↦ one_ne_zero (congrFun h 2), rfl⟩,
      hπ₀.symm⟩
  · by_cases hi₁ : i = i₁
    · subst hi₁
      exact ⟨(Submodule.span E {![1, 0, 0]}).restrictScalars F,
        mem_stdDesarguesianSpread.mpr ⟨![1, 0, 0], fun h ↦ one_ne_zero (congrFun h 0), rfl⟩,
        hπ₁.symm⟩
    · by_cases hi₂ : i = i₂
      · subst hi₂
        exact ⟨(Submodule.span E {![0, 1, 0]}).restrictScalars F,
          mem_stdDesarguesianSpread.mpr ⟨![0, 1, 0], fun h ↦ one_ne_zero (congrFun h 1), rfl⟩,
          hπ₂.symm⟩
      · obtain ⟨d, hd⟩ := hf_smul i hi₀ hi₁ hi₂
        let vi : Fin 3 → E := ![1, c i, d]
        have hvi : vi ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
        refine ⟨(Submodule.span E {vi}).restrictScalars F,
          mem_stdDesarguesianSpread.mpr ⟨vi, hvi, rfl⟩, ?_⟩
        ext w
        simp only [Submodule.mem_map, Submodule.restrictScalars_mem, Submodule.mem_span_singleton]
        constructor
        · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
          change Φ (a • vi) ∈ π i
          rw [hmem i hi₀ hi₁ hi₂, hd]
          exact ⟨by simp [vi, mul_comm], by simp [vi, mul_comm]⟩
        · intro hw
          let v := Φ.symm w
          have hΦv : Φ v = w := Φ.apply_symm_apply w
          have hv_mem := (hmem i hi₀ hi₁ hi₂ v).mp (hΦv ▸ hw)
          refine ⟨v 0 • vi, ⟨v 0, rfl⟩, ?_⟩
          have hv_eq : v 0 • vi = v := by
            ext k; fin_cases k
            · simp [vi]
            · simp [vi, hv_mem.1, mul_comm]
            · simp [vi, hv_mem.2, hd, mul_comm]
          rw [hv_eq]; exact hΦv

end Projectivization

/-! ### 3. Concrete Positive and Negative Sharpness Witnesses -/

namespace FiniteField

/-- Concrete positive witness over `GaloisField 3 2` / `ZMod 3`: non-prime scalars
`d₁ = u - 1` and `d₂ = u⁻¹ - 1` (`u ∉ 𝔽₃`) satisfy the hypotheses and conclusion of
`PaperLib.FiniteField.eq_smul_id_of_qLinearized_quad_rel`. -/
theorem exists_quad_rel_smul_id_galoisField_three_two :
    ∃ (r₁ r₂ : GaloisField 3 2) (f₁ f₂ : GaloisField 3 2 →ₗ[ZMod 3] GaloisField 3 2),
      r₁ ≠ 0 ∧ r₂ ≠ 0 ∧ r₁ ≠ r₂ ∧ f₁ ≠ 0 ∧ f₂ ≠ 0 ∧
      (∀ x : GaloisField 3 2,
        (r₂ - r₁) * f₁ x * f₂ x + r₁ * x * f₁ x - r₂ * x * f₂ x = 0) ∧
      (∃ d₁ d₂ : GaloisField 3 2, d₁ ≠ 1 ∧ d₂ ≠ 1 ∧
        (∀ x, f₁ x = d₁ * x) ∧ (∀ x, f₂ x = d₂ * x)) := by
  let F := ZMod 3
  let E := GaloisField 3 2
  have hfin2 : Module.finrank F E = 2 := GaloisField.finrank 3 (by decide)
  have hcardF : Nat.card F = 3 := Nat.card_zmod 3
  have hinjF : Function.Injective (algebraMap F E) := RingHom.injective _
  have hr1 : (1 : E) ≠ 0 := one_ne_zero
  have hr2 : (2 : E) ≠ 0 := by
    have h2 : (2 : F) ≠ 0 := by decide
    simpa only [map_ofNat, map_zero] using hinjF.ne h2
  have hr12 : (1 : E) ≠ 2 := by
    have h12 : (1 : F) ≠ 2 := by decide
    simpa only [map_one, map_ofNat] using hinjF.ne h12
  have h3E : (3 : E) = 0 := by
    have h3F : (3 : F) = 0 := by decide
    simpa only [map_ofNat, map_zero] using congrArg (algebraMap F E) h3F
  have hu_ex : ∃ u : E, u ∉ Set.range (algebraMap F E) := by
    by_contra! hsurj
    have hcardE : Nat.card E = 9 := GaloisField.card 3 2 (by decide)
    have hbij := Nat.card_congr (Equiv.ofBijective (algebraMap F E) ⟨hinjF, hsurj⟩)
    rw [hcardF, hcardE] at hbij
    omega
  obtain ⟨u, hu⟩ := hu_ex
  have hu0 : u ≠ 0 := fun h ↦ hu ⟨0, by simp [h]⟩
  have hu1 : u ≠ 1 := fun h ↦ hu ⟨1, by simp [h]⟩
  let d₁ : E := u - 1
  let d₂ : E := u⁻¹ - 1
  have hd₁0 : d₁ ≠ 0 := sub_ne_zero.mpr hu1
  have hd₂0 : d₂ ≠ 0 := sub_ne_zero.mpr (fun h ↦ hu1 (inv_injective (by simpa using h)))
  have hd₁1 : d₁ ≠ 1 := fun h ↦ hu ⟨2, by
    have h2 : u = 2 := by linear_combination h
    rw [h2, map_ofNat]⟩
  have hd₂1 : d₂ ≠ 1 := fun h ↦ hu ⟨(2 : F)⁻¹, by
    have h2 : u⁻¹ = 2 := by linear_combination h
    have hu_eq : u = (2 : E)⁻¹ := by simpa using congrArg Inv.inv h2
    rw [hu_eq, map_inv₀, map_ofNat]⟩
  let f₁ : E →ₗ[F] E := Algebra.lmul F E d₁
  let f₂ : E →ₗ[F] E := Algebra.lmul F E d₂
  have hf₁ : f₁ ≠ 0 := fun h ↦
    hd₁0 (by simpa [f₁, Algebra.coe_lmul_eq_mul, mul_apply'] using DFunLike.congr_fun h 1)
  have hf₂ : f₂ ≠ 0 := fun h ↦
    hd₂0 (by simpa [f₂, Algebra.coe_lmul_eq_mul, mul_apply'] using DFunLike.congr_fun h 1)
  have hrel : ∀ x : E, ((2 : E) - 1) * f₁ x * f₂ x + 1 * x * f₁ x - 2 * x * f₂ x = 0 :=
    fun x ↦ by
      simp only [f₁, f₂, Algebra.coe_lmul_eq_mul, mul_apply', d₁, d₂]
      have hid : ((2 : E) - 1) * ((u - 1) * x) * ((u⁻¹ - 1) * x) +
          1 * x * ((u - 1) * x) - 2 * x * ((u⁻¹ - 1) * x) =
          (u * u⁻¹ - 3 * u⁻¹ + 2) * (x * x) := by ring
      rw [hid, mul_inv_cancel₀ hu0, h3E]
      ring_nf
      linear_combination (x * x) * h3E
  obtain ⟨e₁, e₂, he₁, he₂⟩ :=
    eq_smul_id_of_qLinearized_quad_rel (by omega : 3 ≤ Nat.card F)
      (by omega : 2 ≤ Module.finrank F E) hf₁ hf₂ hr1 hr2 hr12 hrel
  refine ⟨1, 2, f₁, f₂, hr1, hr2, hr12, hf₁, hf₂, hrel, e₁, e₂, ?_, ?_, he₁, he₂⟩
  · have he : e₁ = d₁ := by
      simpa [f₁, Algebra.coe_lmul_eq_mul, mul_apply'] using (he₁ 1).symm
    exact he ▸ hd₁1
  · have he : e₂ = d₂ := by
      simpa [f₂, Algebra.coe_lmul_eq_mul, mul_apply'] using (he₂ 1).symm
    exact he ▸ hd₂1

/-- Concrete positive witness in characteristic `2` over `GaloisField 2 2` / `ZMod 2`:
with `r₁ = 1`, `r₂ = ω` (`ω ∉ 𝔽₂`), `f₁(x) = ω * x`, and `f₂(x) = ω ^ 2 * x`, all hypotheses
and non-prime-field scalar conclusions of
`PaperLib.FiniteField.eq_smul_id_of_qLinearized_quad_rel_of_ne` hold at `|F| = 2`. -/
theorem exists_quad_rel_smul_id_galoisField_two_two :
    ∃ (r₁ r₂ : GaloisField 2 2) (f₁ f₂ : GaloisField 2 2 →ₗ[ZMod 2] GaloisField 2 2),
      r₁ ≠ 0 ∧ r₂ ≠ 0 ∧ r₁ ≠ r₂ ∧ f₁ ≠ 0 ∧ f₂ ≠ 0 ∧
      (∀ x : GaloisField 2 2,
        (r₂ - r₁) * f₁ x * f₂ x + r₁ * x * f₁ x - r₂ * x * f₂ x = 0) ∧
      (∃ d₁ d₂ : GaloisField 2 2, d₁ ≠ 1 ∧ d₂ ≠ 1 ∧ d₁ ≠ d₂ ∧
        (∀ x, f₁ x = d₁ * x) ∧ (∀ x, f₂ x = d₂ * x)) := by
  classical
  let F := ZMod 2; let E := GaloisField 2 2
  have := Fintype.ofFinite E
  have hcardF : Nat.card F = 2 := Nat.card_zmod 2
  have hcardE : Nat.card E = 4 := GaloisField.card 2 2 (by decide)
  have h2E : (2 : E) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (algebraMap F E) (by decide : (2 : F) = 0)
  obtain ⟨ω, hω⟩ : ∃ ω : E, ω ∉ Set.range (algebraMap F E) := by
    by_contra! hsurj
    have hbij := Nat.card_congr (Equiv.ofBijective (algebraMap F E) ⟨RingHom.injective _, hsurj⟩)
    rw [hcardF, hcardE] at hbij; omega
  have hω0 : ω ≠ 0 := fun h ↦ hω ⟨0, by simp [h]⟩
  have hω1 : ω ≠ 1 := fun h ↦ hω ⟨1, by simp [h]⟩
  have hω3 : ω ^ 3 = 1 := by
    have hfin : Fintype.card E = 4 := by rw [← Nat.card_eq_fintype_card, hcardE]
    simpa [hfin] using pow_card_sub_one_eq_one ω hω0
  have hω2_ne1 : ω ^ 2 ≠ 1 := fun h ↦ hω1 (by calc ω = ω ^ 2 * ω := by rw [h, one_mul]
    _ = ω ^ 3 := by ring
    _ = 1 := hω3)
  have hω_ne_sq : ω ≠ ω ^ 2 := fun h ↦ hω1 (mul_left_cancel₀ hω0 (by
    rw [← pow_two, ← h, mul_one]))
  let f₁ : E →ₗ[F] E := Algebra.lmul F E ω
  let f₂ : E →ₗ[F] E := Algebra.lmul F E (ω ^ 2)
  have hf₁ : f₁ ≠ 0 := fun h ↦
    hω0 (by simpa [f₁, Algebra.coe_lmul_eq_mul, mul_apply'] using DFunLike.congr_fun h 1)
  have hf₂ : f₂ ≠ 0 := fun h ↦
    pow_ne_zero 2 hω0
      (by simpa [f₂, Algebra.coe_lmul_eq_mul, mul_apply'] using DFunLike.congr_fun h 1)
  have hrel : ∀ x : E, (ω - 1) * f₁ x * f₂ x + 1 * x * f₁ x - ω * x * f₂ x = 0 := fun x ↦ by
    simp only [f₁, f₂, Algebra.coe_lmul_eq_mul, mul_apply']
    have hid : (ω - 1) * (ω * x) * (ω ^ 2 * x) + 1 * x * (ω * x) - ω * x * (ω ^ 2 * x) =
        (ω * (ω ^ 3 - 1) + 2 * (ω - ω ^ 3)) * (x * x) := by ring
    rw [hid, hω3, h2E]; ring
  obtain ⟨e₁, e₂, he₁, he₂⟩ :=
    eq_smul_id_of_qLinearized_quad_rel_of_ne (one_ne_zero : (1 : E) ≠ 0) hω0 hω1.symm hrel
  have he₁_eq : e₁ = ω := by
    simpa [f₁, Algebra.coe_lmul_eq_mul, mul_apply'] using (he₁ 1).symm
  have he₂_eq : e₂ = ω ^ 2 := by
    simpa [f₂, Algebra.coe_lmul_eq_mul, mul_apply'] using (he₂ 1).symm
  exact ⟨1, ω, f₁, f₂, one_ne_zero, hω0, hω1.symm, hf₁, hf₂, hrel,
    e₁, e₂, he₁_eq ▸ hω1, he₂_eq ▸ hω2_ne1, he₁_eq ▸ he₂_eq ▸ hω_ne_sq, he₁, he₂⟩

/-- Concrete sharpness witness for the hypothesis `r₁ ≠ 0` in
`PaperLib.FiniteField.eq_smul_id_of_qLinearized_quad_rel_of_ne`: over `ZMod 3` / `GaloisField 3 2`,
taking `r₁ = 0`, `r₂ = 1`, `f₁ = id`, and `f₂(x) = x ^ 3` satisfies `r₂ ≠ 0`, `r₁ ≠ r₂`,
`f₁ ≠ 0`, `f₂ ≠ 0`, `f₁ ≠ f₂`, and
`(r₂ - r₁) * f₁ x * f₂ x + r₁ * x * f₁ x - r₂ * x * f₂ x = 0` for all `x` (with nonzero quadratic
coefficient `r₂ - r₁ = 1`), yet `f₂` is not an `E`-scalar multiple of the identity. -/
theorem exists_quad_rel_not_smul_id_of_left_zero :
    ∃ (r₁ r₂ : GaloisField 3 2) (f₁ f₂ : GaloisField 3 2 →ₗ[ZMod 3] GaloisField 3 2),
      r₁ = 0 ∧ r₂ ≠ 0 ∧ r₁ ≠ r₂ ∧ f₁ ≠ 0 ∧ f₂ ≠ 0 ∧ f₁ ≠ f₂ ∧
      (∀ x : GaloisField 3 2,
        (r₂ - r₁) * f₁ x * f₂ x + r₁ * x * f₁ x - r₂ * x * f₂ x = 0) ∧
      ¬ (∃ d : GaloisField 3 2, ∀ x : GaloisField 3 2, f₂ x = d * x) := by
  classical
  have := Fintype.ofFinite (GaloisField 3 2)
  let f₁ : GaloisField 3 2 →ₗ[ZMod 3] GaloisField 3 2 := LinearMap.id
  let f₂ : GaloisField 3 2 →ₗ[ZMod 3] GaloisField 3 2 :=
    (frobeniusAlgHom (ZMod 3) (GaloisField 3 2)).toLinearMap
  have hf₂_app : ∀ x : GaloisField 3 2, f₂ x = x ^ 3 := fun x ↦ by
    change frobeniusAlgHom (ZMod 3) (GaloisField 3 2) x = _; rw [coe_frobeniusAlgHom, ZMod.card 3]
  have hf₁_ne : f₁ ≠ 0 := fun h0 ↦
    one_ne_zero (by simpa [f₁] using DFunLike.congr_fun h0 1 : (1 : GaloisField 3 2) = 0)
  have hf₂_ne : f₂ ≠ 0 := fun h0 ↦
    one_ne_zero (by simpa [hf₂_app] using DFunLike.congr_fun h0 1 : (1 : GaloisField 3 2) = 0)
  have hnot : ¬ (∃ d : GaloisField 3 2, ∀ x : GaloisField 3 2, f₂ x = d * x) := by
    rintro ⟨d, hd⟩
    have hd1 : d = 1 := by simpa [hf₂_app] using (hd 1).symm
    have hcube : ∀ x : GaloisField 3 2, x ^ 3 = x := fun x ↦ by simpa [hf₂_app, hd1] using hd x
    let P : Polynomial (GaloisField 3 2) := X ^ 3 - X
    have hP_ne : P ≠ 0 := fun h0 ↦ by
      have h3 := congrArg (fun p : Polynomial (GaloisField 3 2) ↦ p.coeff 3) h0
      simp [P, coeff_X] at h3
    have hcard : Fintype.card (GaloisField 3 2) ≤ P.natDegree := calc
      Fintype.card (GaloisField 3 2) = (Finset.univ : Finset (GaloisField 3 2)).card :=
        Finset.card_univ.symm
      _ ≤ P.roots.toFinset.card := Finset.card_le_card fun x _ ↦
          Multiset.mem_toFinset.mpr ((mem_roots hP_ne).mpr (by simp [P, IsRoot.def, hcube x]))
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' _
    have hdeg : P.natDegree ≤ 3 := (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    have hcard9 : Fintype.card (GaloisField 3 2) = 9 := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card 3 2 (by decide)]; decide
    omega
  have hf₁₂ : f₁ ≠ f₂ := fun heq ↦ hnot ⟨1, fun x ↦ by rw [← heq]; simp [f₁]⟩
  exact ⟨0, 1, f₁, f₂, rfl, one_ne_zero, zero_ne_one, hf₁_ne, hf₂_ne, hf₁₂,
    fun x ↦ by simp [f₁], hnot⟩

end FiniteField

namespace Projectivization

section ConcreteProjectiveWitnesses

private lemma eq_zero_of_add_mem_three {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {h : ℕ} {π : ι → Submodule F V} (hπ : IsPseudoArc h 3 π)
    {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {va vb vc : V} (ha : va ∈ π a) (hb : vb ∈ π b) (hc : vc ∈ π c)
    (hsum : va + vb + vc = 0) : va = 0 ∧ vb = 0 ∧ vc = 0 := by
  classical
  obtain ⟨hV, hdim, _, hspan⟩ := isPseudoArc_iff.mp hπ
  let S : (π a × π b × π c) →ₗ[F] V :=
    { toFun := fun x ↦ x.1.1 + x.2.1.1 + x.2.2.1
      map_add' := fun x y ↦ by simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]; abel
      map_smul' := fun r x ↦ by
        simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, smul_add] }
  have hcard3 : ({a, b, c} : Finset ι).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  have hsurj : Function.Surjective S := fun v ↦ by
    have hv : v ∈ ⨆ j ∈ ({a, b, c} : Finset ι), π j := by
      rw [hspan {a, b, c} hcard3]; trivial
    rw [Finset.iSup_insert, Finset.iSup_insert, Finset.iSup_singleton] at hv
    obtain ⟨va', hva', vbc, hvbc, rfl⟩ := Submodule.mem_sup.mp hv
    obtain ⟨vb', hvb', vc', hvc', rfl⟩ := Submodule.mem_sup.mp hvbc
    exact ⟨⟨⟨va', hva'⟩, ⟨vb', hvb'⟩, ⟨vc', hvc'⟩⟩, by simp [S, add_assoc]⟩
  have hfin : Module.finrank F (π a × π b × π c) = Module.finrank F V := by
    rw [Module.finrank_prod, Module.finrank_prod, hdim a, hdim b, hdim c, hV]; ring
  have heq : (⟨⟨va, ha⟩, ⟨vb, hb⟩, ⟨vc, hc⟩⟩ : π a × π b × π c) = 0 :=
    ((injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hsurj) (by simp [S, hsum])
  exact ⟨congrArg (fun x : π a × π b × π c ↦ (x.1 : V)) heq,
    congrArg (fun x : π a × π b × π c ↦ (x.2.1 : V)) heq,
    congrArg (fun x : π a × π b × π c ↦ (x.2.2 : V)) heq⟩

private lemma span_singleton_smul_eq {E M : Type*} [Field E] [AddCommGroup M] [Module E M]
    {a : E} (ha : a ≠ 0) (u : M) :
    Submodule.span E {a • u} = Submodule.span E {u} := by
  refine le_antisymm
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (Submodule.smul_mem _ a (Submodule.subset_span rfl))))
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
  have hx : a⁻¹ • (a • u) ∈ Submodule.span E {a • u} :=
    Submodule.smul_mem _ a⁻¹ (Submodule.subset_span (Set.mem_singleton _))
  rwa [inv_smul_smul₀ ha] at hx

end ConcreteProjectiveWitnesses

/-- Concrete positive witness over `GaloisField 3 2` / `ZMod 3`: the `10` points of the
canonical conic `stdTernaryConicForm (GaloisField 3 2)` lift to a `10`-element pseudo-arc of
`2`-spaces in `(GaloisField 3 2)^3` whose projection lies in a Desarguesian spread and which
itself embeds into `stdDesarguesianSpread (ZMod 3) (GaloisField 3 2) 3`. -/
theorem exists_isPseudoArc_proj_conic_galoisField_three_two :
    ∃ π : Option (GaloisField 3 2) → Submodule (ZMod 3) (Fin 3 → GaloisField 3 2),
      7 ≤ Nat.card (Option (GaloisField 3 2)) ∧
      IsPseudoArc (Module.finrank (ZMod 3) (GaloisField 3 2)) 3 π ∧
      (∃ i : Option (GaloisField 3 2),
        ∃ S' : Set (Submodule (ZMod 3) ((Fin 3 → GaloisField 3 2) ⧸ π i)),
          IsDesarguesianSpread (GaloisField 3 2) 2 S' ∧ Set.range (projSystemProj π i) ⊆ S') ∧
      (∃ S : Set (Submodule (ZMod 3) (Fin 3 → GaloisField 3 2)),
        IsDesarguesianSpread (GaloisField 3 2) 3 S ∧ Set.range π ⊆ S) := by
  classical
  let F := ZMod 3
  let E := GaloisField 3 2
  have := Fintype.ofFinite E
  have hcardOpt : Nat.card (Option E) = 10 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card,
      GaloisField.card 3 2 (by decide)]
    decide
  let w : Option E → Fin 3 → E
    | none => ![0, 0, 1]
    | some t => ![1, t, -(t ^ 2)]
  have hw0 : ∀ o, w o ≠ 0 := by
    rintro (_ | t) h <;> [exact one_ne_zero (congrFun h 2); exact one_ne_zero (congrFun h 0)]
  let π : Option E → Submodule F (Fin 3 → E) := fun o ↦
    (Submodule.span E {w o}).restrictScalars F
  have hQ_nondeg : (stdTernaryConicForm E).Nondegenerate := nondegenerate_stdTernaryConicForm E
  have hQ_arc : IsPlanarArc (projectiveQuadric (stdTernaryConicForm E)) :=
    isPlanarArc_projectiveQuadric_of_nondegenerate (by simp) hQ_nondeg
  have hw_Q : ∀ o, mk E (w o) (hw0 o) ∈ projectiveQuadric (stdTernaryConicForm E) := by
    rintro (_ | t) <;> rw [mk_mem_projectiveQuadric_iff, stdTernaryConicForm_apply] <;> simp [w]
  have hwinj : Function.Injective (fun o ↦ mk E (w o) (hw0 o)) := by
    rintro (_ | t₁) (_ | t₂) h
    · rfl
    · obtain ⟨c, hc⟩ := (mk_eq_mk_iff' E _ _ _ _).mp h
      have h0 : c = 0 := by simpa [w] using congrFun hc 0
      have h2 := congrFun hc 2; simp [w, h0] at h2
    · obtain ⟨c, hc⟩ := (mk_eq_mk_iff' E _ _ _ _).mp h
      have h0 := congrFun hc 0; simp [w] at h0
    · obtain ⟨c, hc⟩ := (mk_eq_mk_iff' E _ _ _ _).mp h
      have h0 : c = 1 := by simpa [w] using congrFun hc 0
      exact congrArg some (by simpa [w, h0] using congrFun hc 1 : t₂ = t₁).symm
  have hS : IsDesarguesianSpread E 3 (stdDesarguesianSpread F E 3) :=
    (isDesarguesianSpread_iff E).mpr ⟨LinearEquiv.refl F _, by simp⟩
  have hπ_sub : Set.range π ⊆ stdDesarguesianSpread F E 3 :=
    Set.range_subset_iff.mpr fun o ↦ mem_stdDesarguesianSpread.mpr ⟨w o, hw0 o, rfl⟩
  have hπ_arc : IsPseudoArc (Module.finrank F E) 3 π := by
    rw [isPseudoArc_iff]
    refine ⟨?_, fun o ↦ hS.isSpread.1.1 (π o) (hπ_sub ⟨o, rfl⟩), ?_, ?_⟩
    · rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
    · intro o₁ o₂ heq
      apply hwinj; rw [mk_eq_mk_iff']
      exact Submodule.mem_span_singleton.mp
        (show w o₁ ∈ π o₂ from heq ▸ Submodule.subset_span rfl)
    · intro s hs
      obtain ⟨a, b, d, hab, had, hbd, hseq⟩ := Finset.card_eq_three.mp hs
      rw [hseq]
      have hli : LinearIndependent E ![w a, w b, w d] := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        by_contra hne
        have hc2 : c 2 ≠ 0 ∨ c 1 ≠ 0 ∨ c 0 ≠ 0 := by
          by_contra! hall; exact hne fun k ↦ by fin_cases k <;> tauto
        have hcol : ∀ {x₀ x₁ x₂ : Option E} {α β γ : E},
            x₀ ≠ x₁ → x₀ ≠ x₂ → x₁ ≠ x₂ →
            α • w x₀ + β • w x₁ + γ • w x₂ = 0 → γ ≠ 0 → False := by
          intro x₀ x₁ x₂ α β γ h01 h02 h12 hsum hγ
          have hmem : mk E (w x₂) (hw0 x₂) ∈
              joinLine (mk E (w x₀) (hw0 x₀)) (mk E (w x₁) (hw0 x₁)) := by
            rw [← Subspace.mem_submodule_iff _ (hw0 x₂), submodule_joinLine, submodule_mk,
              submodule_mk]
            have hw2 : w x₂ = (-(γ⁻¹ * α)) • w x₀ + (-(γ⁻¹ * β)) • w x₁ := by
              have h1 : γ • w x₂ = (-α) • w x₀ + (-β) • w x₁ := by
                simp only [neg_smul]
                have h2 := eq_neg_of_add_eq_zero_right hsum
                rw [h2, neg_add]
              rw [← inv_smul_smul₀ hγ (w x₂), h1, smul_add, smul_smul, smul_smul,
                mul_neg, mul_neg]
            rw [hw2]
            exact Submodule.add_mem_sup
              (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
              (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
          exact hQ_arc (hw_Q x₀) (hw_Q x₁) (hw_Q x₂)
            (hwinj.ne h01) (hwinj.ne h02) (hwinj.ne h12) hmem
        have hsum : c 0 • w a + c 1 • w b + c 2 • w d = 0 := by
          simpa [Fin.sum_univ_three, add_assoc] using hc
        rcases hc2 with h2 | h1 | h0
        · exact hcol hab had hbd hsum h2
        · exact hcol had hab hbd.symm (by rw [add_right_comm]; exact hsum) h1
        · exact hcol hbd hab.symm had.symm
            (by rw [add_assoc, add_comm] at hsum; exact hsum) h0
      let b₃ := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
      rw [eq_top_iff]
      intro v _
      have hv_repr := (b₃.sum_repr v).symm
      rw [Fin.sum_univ_three,
        congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli _) 0,
        congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli _) 1,
        congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli _) 2] at hv_repr
      have hmem_span : ∀ {i : Option E}, i ∈ ({a, b, d} : Finset (Option E)) → ∀ α : E,
          α • w i ∈ ⨆ j ∈ ({a, b, d} : Finset (Option E)), π j := fun hi α ↦
        Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem hi
          (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
      rw [hv_repr]
      exact Submodule.add_mem _
        (Submodule.add_mem _ (hmem_span (by simp) _) (hmem_span (by simp) _))
        (hmem_span (by simp) _)
  have hproj0 := hS.proj (hπ_sub ⟨none, rfl⟩)
  refine ⟨π, by rw [hcardOpt]; decide, hπ_arc, ⟨none, _, hproj0, ?_⟩,
    ⟨stdDesarguesianSpread F E 3, hS, hπ_sub⟩⟩
  rintro _ ⟨j, rfl⟩
  refine ⟨π j.1, ⟨hπ_sub ⟨j.1, rfl⟩, fun heq ↦ j.2 ((isPseudoArc_iff.mp hπ_arc).2.2.1 heq)⟩, rfl⟩

section GF9FinFiveWitness

private def gf9WitnessSub {F E : Type*} [Field F] [Field E] [Algebra F E]
    (b i : E) (σ : E →ₗ[F] E) : Fin 5 → Submodule F (Fin 3 → E)
  | 0 => (Submodule.span E {![0, 0, 1]}).restrictScalars F
  | 1 => (Submodule.span E {![1, 0, 0]}).restrictScalars F
  | 2 => (Submodule.span E {![0, 1, 0]}).restrictScalars F
  | 3 => (Submodule.span E {![1, 1, 1]}).restrictScalars F
  | 4 =>
    { carrier := {v | v 1 = i * v 0 ∧ v 2 = b * σ (v 0)}
      add_mem' := fun {u v} hu hv ↦ ⟨by
        change (u + v) 1 = i * (u + v) 0
        simp only [Pi.add_apply, hu.1, hv.1]; ring, by
        change (u + v) 2 = b * σ ((u + v) 0)
        simp only [Pi.add_apply, map_add, hu.2, hv.2]; ring⟩
      zero_mem' := ⟨by simp, by simp⟩
      smul_mem' := fun c {v} hv ↦ ⟨by
        change (c • v) 1 = i * (c • v) 0
        simp only [Pi.smul_apply, Algebra.smul_def, hv.1]; ring, by
        change (c • v) 2 = b * σ ((c • v) 0)
        simp only [Pi.smul_apply, map_smul, hv.2]
        simp only [Algebra.smul_def]; ring⟩ }

private lemma gf9WitnessSub_span3 {F E : Type*} [Field F] [Field E] [Algebra F E]
    {b i : E} {σ : E →ₗ[F] E} (hb0 : b ≠ 0) (hi0 : i ≠ 0) (hi1 : i ≠ 1)
    (hσ_cube : ∀ z : E, σ (z ^ 3) = z)
    (hT1_surj : Function.Surjective (fun z : E ↦ b * σ z - i * z))
    (hT2_surj : Function.Surjective (fun z : E ↦ b * σ z - z)) :
    ∀ p q r : Fin 5, p < q → q < r →
      gf9WitnessSub b i σ p ⊔ gf9WitnessSub b i σ q ⊔ gf9WitnessSub b i σ r = ⊤ := by
  intro p q r hpq hqr
  rw [eq_top_iff]
  intro w _
  have hmem_add : ∀ {p' q' r' : Fin 5} {u₀ u₁ u₂ : Fin 3 → E},
      u₀ ∈ gf9WitnessSub b i σ p' → u₁ ∈ gf9WitnessSub b i σ q' → u₂ ∈ gf9WitnessSub b i σ r' →
      u₀ + u₁ + u₂ = w → w ∈ gf9WitnessSub b i σ p' ⊔ gf9WitnessSub b i σ q' ⊔
        gf9WitnessSub b i σ r' := fun {p' q' r' u₀ u₁ u₂} h0 h1 h2 hw ↦ by
    rw [← hw]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.mem_sup_left
      (Submodule.mem_sup_left h0)) (Submodule.mem_sup_left (Submodule.mem_sup_right h1)))
      (Submodule.mem_sup_right h2)
  have hmem_span : ∀ (v : Fin 3 → E) (α : E),
      α • v ∈ ((Submodule.span E {v}).restrictScalars F) :=
    fun v α ↦ Submodule.smul_mem _ α (Submodule.subset_span rfl)
  have hπ₄_mem : ∀ x : E, ![x, i * x, b * σ x] ∈ gf9WitnessSub b i σ 4 := fun _ ↦ ⟨rfl, rfl⟩
  rcases p with ⟨p, hp⟩; rcases q with ⟨q, hq⟩; rcases r with ⟨r, hr⟩
  have hpq' : p < q := hpq
  have hqr' : q < r := hqr
  obtain rfl | rfl | rfl : p = 0 ∨ p = 1 ∨ p = 2 := by omega
  · obtain rfl | rfl | rfl : q = 1 ∨ q = 2 ∨ q = 3 := by omega
    · obtain rfl | rfl | rfl : r = 2 ∨ r = 3 ∨ r = 4 := by omega
      · exact hmem_add (hmem_span _ (w 2)) (hmem_span _ (w 0)) (hmem_span _ (w 1))
          (by ext k; fin_cases k <;> simp)
      · exact hmem_add (hmem_span _ (w 2 - w 1)) (hmem_span _ (w 0 - w 1)) (hmem_span _ (w 1))
          (by ext k; fin_cases k <;> simp)
      · let x := i⁻¹ * w 1
        exact hmem_add (hmem_span _ (w 2 - b * σ x)) (hmem_span _ (w 0 - x)) (hπ₄_mem x)
          (by ext k; fin_cases k <;> [simp; simp [x, mul_inv_cancel_left₀ hi0]; simp])
    · obtain rfl | rfl : r = 3 ∨ r = 4 := by omega
      · exact hmem_add (hmem_span _ (w 2 - w 0)) (hmem_span _ (w 1 - w 0)) (hmem_span _ (w 0))
          (by ext k; fin_cases k <;> simp)
      · exact hmem_add (hmem_span _ (w 2 - b * σ (w 0))) (hmem_span _ (w 1 - i * w 0))
          (hπ₄_mem (w 0)) (by ext k; fin_cases k <;> simp)
    · obtain rfl : r = 4 := by omega
      let x := (1 - i)⁻¹ * (w 0 - w 1)
      let t := w 0 - x
      exact hmem_add (hmem_span _ (w 2 - t - b * σ x)) (hmem_span _ t) (hπ₄_mem x)
        (by
          ext k; fin_cases k
          · simp [t]
          · simp only [Fin.isValue, Matrix.smul_cons, smul_eq_mul, mul_zero, mul_one,
              Matrix.add_cons, Matrix.head_cons, zero_add, Matrix.tail_cons, Fin.mk_one,
              Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
            dsimp [t]
            have hmul : (1 - i) * x = w 0 - w 1 :=
              mul_inv_cancel_left₀ (sub_ne_zero.mpr hi1.symm) _
            linear_combination -hmul
          · simp [t]; ring)
  · obtain rfl | rfl : q = 2 ∨ q = 3 := by omega
    · obtain rfl | rfl : r = 3 ∨ r = 4 := by omega
      · exact hmem_add (hmem_span _ (w 0 - w 2)) (hmem_span _ (w 1 - w 2)) (hmem_span _ (w 2))
          (by ext k; fin_cases k <;> simp)
      · let x := (b⁻¹ * w 2) ^ 3
        exact hmem_add (hmem_span _ (w 0 - x)) (hmem_span _ (w 1 - i * x)) (hπ₄_mem x)
          (by ext k; fin_cases k <;>
            [simp; simp; simp [x, hσ_cube (b⁻¹ * w 2), mul_inv_cancel_left₀ hb0]])
    · obtain rfl : r = 4 := by omega
      obtain ⟨x, hx⟩ := hT1_surj (w 2 - w 1)
      have hx' : b * σ x = w 2 - w 1 + i * x := sub_eq_iff_eq_add.mp hx
      let t := w 1 - i * x
      exact hmem_add (hmem_span _ (w 0 - t - x)) (hmem_span _ t) (hπ₄_mem x)
        (by ext k; fin_cases k <;> [(simp [t]; ring); simp [t]; simp [t, hx']])
  · obtain rfl : q = 3 := by omega
    obtain rfl : r = 4 := by omega
    obtain ⟨x, hx⟩ := hT2_surj (w 2 - w 0)
    have hx' : b * σ x = w 2 - w 0 + x := sub_eq_iff_eq_add.mp hx
    let t := w 0 - x
    exact hmem_add (hmem_span _ (w 1 - t - i * x)) (hmem_span _ t) (hπ₄_mem x)
      (by ext k; fin_cases k <;> [simp [t]; (simp [t]; ring); simp [t, hx']])

private lemma gf9WitnessSub_isPseudoArc {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] (hfin2 : Module.finrank F E = 2) {b i : E} {σ : E →ₗ[F] E}
    (hb0 : b ≠ 0) (hi0 : i ≠ 0) (hi1 : i ≠ 1) (hσ_cube : ∀ z : E, σ (z ^ 3) = z)
    (hT1_surj : Function.Surjective (fun z : E ↦ b * σ z - i * z))
    (hT2_surj : Function.Surjective (fun z : E ↦ b * σ z - z)) :
    IsPseudoArc (Module.finrank F E) 3 (gf9WitnessSub b i σ) := by
  classical
  let π := gf9WitnessSub b i σ
  have hS : IsDesarguesianSpread E 3 (stdDesarguesianSpread F E 3) :=
    (isDesarguesianSpread_iff E).mpr ⟨LinearEquiv.refl F _, by simp⟩
  have hdim_line : ∀ v : Fin 3 → E, v ≠ 0 →
      Module.finrank F ((Submodule.span E {v}).restrictScalars F) = 2 := fun v hv ↦ by
    simpa [hfin2] using hS.isSpread.1.1 _ (mem_stdDesarguesianSpread.mpr ⟨v, hv, rfl⟩)
  have hV_dim : Module.finrank F (Fin 3 → E) = 3 * Module.finrank F E := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  have hdim_all : ∀ k : Fin 5, Module.finrank F (π k) = Module.finrank F E := by
    rintro ⟨k, hk⟩; interval_cases k
    · exact (hdim_line ![0, 0, 1] (fun h ↦ one_ne_zero (congrFun h 2))).trans hfin2.symm
    · exact (hdim_line ![1, 0, 0] (fun h ↦ one_ne_zero (congrFun h 0))).trans hfin2.symm
    · exact (hdim_line ![0, 1, 0] (fun h ↦ one_ne_zero (congrFun h 1))).trans hfin2.symm
    · exact (hdim_line ![1, 1, 1] (fun h ↦ one_ne_zero (congrFun h 0))).trans hfin2.symm
    · let φ_lin : E →ₗ[F] gf9WitnessSub b i σ 4 :=
        { toFun := fun x ↦ ⟨![x, i * x, b * σ x], ⟨rfl, rfl⟩⟩
          map_add' := fun x y ↦ Subtype.ext (by ext m; fin_cases m <;> simp [mul_add, map_add])
          map_smul' := fun r x ↦ Subtype.ext (by
            ext m; fin_cases m
            · simp
            · dsimp; simp only [Algebra.smul_def]; ring
            · dsimp; rw [map_smul]; simp only [Algebra.smul_def]; ring) }
      let φ : E ≃ₗ[F] gf9WitnessSub b i σ 4 := LinearEquiv.ofBijective φ_lin
        ⟨fun x y h ↦ congrFun (congrArg Subtype.val h) 0,
         fun ⟨v, hv⟩ ↦ ⟨v 0, Subtype.ext (by
           ext m; fin_cases m <;> [rfl; exact hv.1.symm; exact hv.2.symm])⟩⟩
      change Module.finrank F (gf9WitnessSub b i σ 4) = _; rw [← φ.finrank_eq, hfin2]
  have hspan_perm : ∀ x y z : Fin 5, x ≠ y → x ≠ z → y ≠ z → π x ⊔ π y ⊔ π z = ⊤ := by
    intro x y z hxy hxz hyz
    rcases lt_or_gt_of_ne hxy with h1 | h1 <;>
      rcases lt_or_gt_of_ne hxz with h2 | h2 <;>
      rcases lt_or_gt_of_ne hyz with h3 | h3
    · exact gf9WitnessSub_span3 hb0 hi0 hi1 hσ_cube hT1_surj hT2_surj x y z h1 h3
    · rw [← gf9WitnessSub_span3 hb0 hi0 hi1 hσ_cube hT1_surj hT2_surj x z y h2 h3]; ac_rfl
    · omega
    · rw [← gf9WitnessSub_span3 hb0 hi0 hi1 hσ_cube hT1_surj hT2_surj z x y h2 h1]; ac_rfl
    · rw [← gf9WitnessSub_span3 hb0 hi0 hi1 hσ_cube hT1_surj hT2_surj y x z h1 h2]; ac_rfl
    · omega
    · rw [← gf9WitnessSub_span3 hb0 hi0 hi1 hσ_cube hT1_surj hT2_surj y z x h3 h2]; ac_rfl
    · rw [← gf9WitnessSub_span3 hb0 hi0 hi1 hσ_cube hT1_surj hT2_surj z y x h3 h1]; ac_rfl
  rw [isPseudoArc_iff]
  refine ⟨hV_dim, hdim_all, ?_, ?_⟩
  · intro j₁ j₂ heq; by_contra hne
    have hcard2 : ({j₁, j₂} : Finset (Fin 5)).card < Fintype.card (Fin 5) :=
      Finset.card_le_two.trans_lt (by decide)
    obtain ⟨j₃, hj₃⟩ := exists_notMem_finset {j₁, j₂} hcard2
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hj₃
    have htop : π j₁ ⊔ π j₃ = ⊤ := by
      have h := hspan_perm j₁ j₂ j₃ hne (Ne.symm hj₃.1) (Ne.symm hj₃.2)
      rwa [show π j₂ = π j₁ from heq.symm, sup_idem] at h
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (π j₁) (π j₃)
    rw [htop, finrank_top, hV_dim, hdim_all j₁, hdim_all j₃, hfin2] at hsup
    omega
  · intro s hs
    obtain ⟨a, b', d, hab, had, hbd, hseq⟩ := Finset.card_eq_three.mp hs
    rw [hseq, Finset.iSup_insert, Finset.iSup_insert, Finset.iSup_singleton, ← sup_assoc]
    exact hspan_perm a b' d hab had hbd

private lemma gf9WitnessSub_proj {F E : Type*} [Field F] [Field E] [Algebra F E]
    (b i : E) (σ : E →ₗ[F] E) :
    ∃ S' : Set (Submodule F ((Fin 3 → E) ⧸ gf9WitnessSub b i σ 0)),
      IsDesarguesianSpread E 2 S' ∧
      Set.range (projSystemProj (gf9WitnessSub b i σ) 0) ⊆ S' := by
  let π := gf9WitnessSub b i σ
  let q_lin : (Fin 3 → E) →ₗ[F] (Fin 2 → E) :=
    { toFun := fun v ↦ ![v 0, v 1]
      map_add' := fun u v ↦ by ext k; fin_cases k <;> simp
      map_smul' := fun r v ↦ by ext k; fin_cases k <;> simp }
  have hker_le : π 0 ≤ ker q_lin := fun v hv ↦ by
    obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [mem_ker]; ext k; fin_cases k <;> simp [q_lin]
  have hker_eq : ker ((π 0).liftQ q_lin hker_le) = ⊥ := by
    rw [Submodule.ker_liftQ_eq_bot]
    intro v hv
    rw [mem_ker] at hv
    have hv0 : v 0 = 0 := congrFun hv 0
    have hv1 : v 1 = 0 := congrFun hv 1
    refine Submodule.mem_span_singleton.mpr ⟨v 2, ?_⟩
    ext k; fin_cases k <;> simp [hv0, hv1]
  have hq_surj : Function.Surjective ((π 0).liftQ q_lin hker_le) := fun y ↦
    ⟨(π 0).mkQ ![y 0, y 1, 0], by
      rw [Submodule.mkQ_apply, Submodule.liftQ_apply]
      ext k; fin_cases k <;> simp [q_lin]⟩
  let ψ : ((Fin 3 → E) ⧸ π 0) ≃ₗ[F] (Fin 2 → E) :=
    LinearEquiv.ofBijective ((π 0).liftQ q_lin hker_le) ⟨ker_eq_bot.mp hker_eq, hq_surj⟩
  refine ⟨(Submodule.map ψ.symm.toLinearMap) '' stdDesarguesianSpread F E 2,
    (isDesarguesianSpread_iff E).mpr ⟨ψ.symm, rfl⟩, ?_⟩
  rintro _ ⟨⟨j, hj⟩, rfl⟩
  have hcomp : ψ.symm.toLinearMap.comp q_lin = (π 0).mkQ := LinearMap.ext fun v ↦ by
    apply ψ.injective
    change ψ (ψ.symm (q_lin v)) = ψ ((π 0).mkQ v)
    rw [ψ.apply_symm_apply, Submodule.mkQ_apply]
    change q_lin v = ((π 0).liftQ q_lin hker_le) (Submodule.Quotient.mk v)
    exact (Submodule.liftQ_apply (π 0) q_lin v).symm
  have hfrom_q : ∀ {j' : Fin 5} (hj' : j' ≠ 0) (w : Fin 2 → E), w ≠ 0 →
      (π j').map q_lin = (Submodule.span E {w}).restrictScalars F →
      projSystemProj π 0 ⟨j', hj'⟩ ∈
        (Submodule.map ψ.symm.toLinearMap) '' stdDesarguesianSpread F E 2 := by
    intro j' _ w hw hqw
    refine ⟨(Submodule.span E {w}).restrictScalars F,
      mem_stdDesarguesianSpread.mpr ⟨w, hw, rfl⟩, ?_⟩
    rw [← hqw, ← Submodule.map_comp, hcomp, projSystemProj_apply]
  have hmap_span : ∀ {u : Fin 3 → E} {w : Fin 2 → E}, q_lin u = w →
      ((Submodule.span E {u}).restrictScalars F).map q_lin =
        (Submodule.span E {w}).restrictScalars F := fun {u w} huw ↦ by
    ext v
    simp only [Submodule.mem_map, Submodule.restrictScalars_mem, Submodule.mem_span_singleton]
    exact ⟨fun ⟨_, ⟨α, rfl⟩, h⟩ ↦ ⟨α, by rw [← h, ← huw]; ext k; fin_cases k <;> simp [q_lin]⟩,
      fun ⟨α, h⟩ ↦ ⟨α • u, ⟨α, rfl⟩, by rw [← h, ← huw]; ext k; fin_cases k <;> simp [q_lin]⟩⟩
  fin_cases j
  · exact False.elim (hj rfl)
  · change projSystemProj π 0 ⟨1, hj⟩ ∈ _
    exact hfrom_q hj ![1, 0] (fun h ↦ one_ne_zero (congrFun h 0)) (hmap_span rfl)
  · change projSystemProj π 0 ⟨2, hj⟩ ∈ _
    exact hfrom_q hj ![0, 1] (fun h ↦ one_ne_zero (congrFun h 1)) (hmap_span rfl)
  · change projSystemProj π 0 ⟨3, hj⟩ ∈ _
    exact hfrom_q hj ![1, 1] (fun h ↦ one_ne_zero (congrFun h 0)) (hmap_span rfl)
  · change projSystemProj π 0 ⟨4, hj⟩ ∈ _
    refine hfrom_q hj ![1, i] (fun h ↦ one_ne_zero (congrFun h 0)) ?_
    ext v
    simp only [Submodule.mem_map, Submodule.restrictScalars_mem, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨u 0, ?_⟩
      ext k; fin_cases k
      · change u 0 * 1 = u 0; ring
      · change u 0 * i = u 1; rw [hu.1, mul_comm]
    · rintro ⟨x, rfl⟩
      exact ⟨![x, i * x, b * σ x], ⟨rfl, rfl⟩,
        by ext k; fin_cases k <;> simp [q_lin, mul_comm]⟩

private lemma gf9WitnessSub_not_desarguesian {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite E] [FiniteDimensional F E] {b i : E} {σ : E →ₗ[F] E}
    (hπ_arc : IsPseudoArc (Module.finrank F E) 3 (gf9WitnessSub b i σ))
    (hb0 : b ≠ 0) (hi0 : i ≠ 0) (h2E : (2 : E) ≠ 0) (hσ1 : σ 1 = 1) (hσi : σ i = -i) :
    ¬ (∃ S : Set (Submodule F (Fin 3 → E)),
      IsDesarguesianSpread E 3 S ∧ Set.range (gf9WitnessSub b i σ) ⊆ S) := by
  classical
  let π := gf9WitnessSub b i σ
  rintro ⟨S, hS, hsub⟩
  obtain ⟨e, rfl⟩ := (isDesarguesianSpread_iff E).mp hS
  have hex : ∀ k : Fin 5, ∃ u : Fin 3 → E, u ≠ 0 ∧
      π k = ((Submodule.span E {u}).restrictScalars F).map e.toLinearMap := fun k ↦ by
    obtain ⟨U, hU, hUe⟩ := hsub ⟨k, rfl⟩
    obtain ⟨u, hu, rfl⟩ := mem_stdDesarguesianSpread.mp hU
    exact ⟨u, hu, hUe.symm⟩
  obtain ⟨u₀, hu₀0, hu₀⟩ := hex 1
  obtain ⟨u₁, hu₁0, hu₁⟩ := hex 2
  obtain ⟨u₂, hu₂0, hu₂⟩ := hex 0
  obtain ⟨u₃, hu₃0, hu₃⟩ := hex 3
  obtain ⟨v₄, hv₄0, hv₄⟩ := hex 4
  have hli : LinearIndependent E ![u₀, u₁, u₂] := by
    rw [Fintype.linearIndependent_iff]
    intro cs hcs
    have hsum : e (cs 0 • u₀) + e (cs 1 • u₁) + e (cs 2 • u₂) = 0 := by
      rw [← map_add, ← map_add]; convert map_zero e; simpa [Fin.sum_univ_three, add_assoc] using hcs
    have hm1 : e (cs 0 • u₀) ∈ π 1 := by
      rw [hu₀]; exact ⟨cs 0 • u₀, Submodule.smul_mem _ _ (Submodule.subset_span rfl), rfl⟩
    have hm2 : e (cs 1 • u₁) ∈ π 2 := by
      rw [hu₁]; exact ⟨cs 1 • u₁, Submodule.smul_mem _ _ (Submodule.subset_span rfl), rfl⟩
    have hm0 : e (cs 2 • u₂) ∈ π 0 := by
      rw [hu₂]; exact ⟨cs 2 • u₂, Submodule.smul_mem _ _ (Submodule.subset_span rfl), rfl⟩
    obtain ⟨hz0, hz1, hz2⟩ := eq_zero_of_add_mem_three hπ_arc
      (by decide : (1 : Fin 5) ≠ 2) (by decide : (1 : Fin 5) ≠ 0) (by decide : (2 : Fin 5) ≠ 0)
      hm1 hm2 hm0 hsum
    have hc0 := (smul_eq_zero.mp (e.injective (hz0.trans (map_zero e).symm))).resolve_right hu₀0
    have hc1 := (smul_eq_zero.mp (e.injective (hz1.trans (map_zero e).symm))).resolve_right hu₁0
    have hc2 := (smul_eq_zero.mp (e.injective (hz2.trans (map_zero e).symm))).resolve_right hu₂0
    intro k; fin_cases k <;> assumption
  let b₃ := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  let a₀ : E := b₃.repr u₃ 0
  let a₁ : E := b₃.repr u₃ 1
  let a₂ : E := b₃.repr u₃ 2
  have hu₃_eq : a₀ • u₀ + a₁ • u₁ + a₂ • u₂ = u₃ := by
    have hrepr := b₃.sum_repr u₃
    rw [Fin.sum_univ_three,
      congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli _) 0,
      congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli _) 1,
      congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli _) 2] at hrepr
    simpa [a₀, a₁, a₂, add_assoc] using hrepr
  have hcoeff_ne : ∀ {p q : Fin 5} {x y : Fin 3 → E},
      p ≠ q → p ≠ 3 → q ≠ 3 → e x ∈ π p → e y ∈ π q → x + y ≠ u₃ :=
    fun {p q x y} hpq hp3 hq3 hx hy hsum ↦ by
      have h0 : e x + e y + (-e u₃) = 0 := by
        rw [← map_add, ← map_neg, ← map_add, hsum, add_neg_cancel, map_zero]
      have hm3 : -e u₃ ∈ π 3 := (π 3).neg_mem
        (by rw [hu₃]; exact ⟨u₃, Submodule.subset_span rfl, rfl⟩)
      have hzero := (eq_zero_of_add_mem_three hπ_arc hpq hp3 hq3 hx hy hm3 h0).2.2
      exact hu₃0 (e.injective (neg_eq_zero.mp hzero |>.trans (map_zero e).symm))
  have ha₀ : a₀ ≠ 0 := fun h0 ↦ hcoeff_ne (by decide : (2 : Fin 5) ≠ 0) (by decide) (by decide)
    (by rw [hu₁]; exact ⟨a₁ • u₁, Submodule.smul_mem _ _ (Submodule.subset_span rfl), rfl⟩)
    (by rw [hu₂]; exact ⟨a₂ • u₂, Submodule.smul_mem _ _ (Submodule.subset_span rfl), rfl⟩)
    (by rw [← hu₃_eq, h0, zero_smul, zero_add])
  have ha₁ : a₁ ≠ 0 := fun h1 ↦ hcoeff_ne (by decide : (1 : Fin 5) ≠ 0) (by decide) (by decide)
    (by rw [hu₀]; exact ⟨a₀ • u₀, Submodule.smul_mem _ _ (Submodule.subset_span rfl), rfl⟩)
    (by rw [hu₂]; exact ⟨a₂ • u₂, Submodule.smul_mem _ _ (Submodule.subset_span rfl), rfl⟩)
    (by rw [← hu₃_eq, h1, zero_smul, add_zero])
  have ha₂ : a₂ ≠ 0 := fun h2 ↦ hcoeff_ne (by decide : (1 : Fin 5) ≠ 2) (by decide) (by decide)
    (by rw [hu₀]; exact ⟨a₀ • u₀, Submodule.smul_mem _ _ (Submodule.subset_span rfl), rfl⟩)
    (by rw [hu₁]; exact ⟨a₁ • u₁, Submodule.smul_mem _ _ (Submodule.subset_span rfl), rfl⟩)
    (by rw [← hu₃_eq, h2, zero_smul, add_zero])
  let T_lin : (Fin 3 → E) →ₗ[E] (Fin 3 → E) :=
    { toFun := fun x ↦ x 0 • (a₀ • u₀) + x 1 • (a₁ • u₁) + x 2 • (a₂ • u₂)
      map_add' := fun x y ↦ by simp only [Pi.add_apply, add_smul]; abel
      map_smul' := fun r x ↦ by
        simp only [RingHom.id_apply, Pi.smul_apply, smul_add, smul_smul, smul_eq_mul, mul_assoc] }
  have hT_inj : Function.Injective T_lin := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hx' : (x 0 * a₀) • u₀ + (x 1 * a₁) • u₁ + (x 2 * a₂) • u₂ = 0 := by
      simpa [T_lin, smul_smul] using hx
    have hcoeff := Fintype.linearIndependent_iff.mp hli ![x 0 * a₀, x 1 * a₁, x 2 * a₂]
      (by simpa [Fin.sum_univ_three, add_assoc] using hx')
    have hx0 := (mul_eq_zero.mp (hcoeff 0)).resolve_right ha₀
    have hx1 := (mul_eq_zero.mp (hcoeff 1)).resolve_right ha₁
    have hx2 := (mul_eq_zero.mp (hcoeff 2)).resolve_right ha₂
    ext k; fin_cases k <;> assumption
  let T : (Fin 3 → E) ≃ₗ[E] (Fin 3 → E) := LinearEquiv.ofBijective T_lin
    ⟨hT_inj, (injective_iff_surjective_of_finrank_eq_finrank rfl).mp hT_inj⟩
  let e' : (Fin 3 → E) ≃ₗ[F] (Fin 3 → E) := (T.restrictScalars F).trans e
  have he'_line : ∀ v : Fin 3 → E,
      ((Submodule.span E {v}).restrictScalars F).map e'.toLinearMap =
        ((Submodule.span E {T v}).restrictScalars F).map e.toLinearMap := fun v ↦ by
    ext w
    simp only [Submodule.mem_map, Submodule.restrictScalars_mem, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
      refine ⟨c • T v, ⟨c, rfl⟩, ?_⟩
      change e (c • T v) = e (T (c • v))
      rw [T.map_smul]
    · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
      refine ⟨c • v, ⟨c, rfl⟩, ?_⟩
      change e (T (c • v)) = e (c • T v)
      rw [T.map_smul]
  have he'1 : ((Submodule.span E {![1, 0, 0]}).restrictScalars F).map e'.toLinearMap = π 1 := by
    have hT : T ![1, 0, 0] = a₀ • u₀ := by change T_lin ![1, 0, 0] = _; simp [T_lin]
    rw [he'_line, hT, span_singleton_smul_eq ha₀, hu₀]
  have he'2 : ((Submodule.span E {![0, 1, 0]}).restrictScalars F).map e'.toLinearMap = π 2 := by
    have hT : T ![0, 1, 0] = a₁ • u₁ := by change T_lin ![0, 1, 0] = _; simp [T_lin]
    rw [he'_line, hT, span_singleton_smul_eq ha₁, hu₁]
  have he'0 : ((Submodule.span E {![0, 0, 1]}).restrictScalars F).map e'.toLinearMap = π 0 := by
    have hT : T ![0, 0, 1] = a₂ • u₂ := by change T_lin ![0, 0, 1] = _; simp [T_lin]
    rw [he'_line, hT, span_singleton_smul_eq ha₂, hu₂]
  have he'3 : ((Submodule.span E {![1, 1, 1]}).restrictScalars F).map e'.toLinearMap = π 3 := by
    have hT : T ![1, 1, 1] = u₃ := by change T_lin ![1, 1, 1] = _; simpa [T_lin] using hu₃_eq
    rw [he'_line, hT, hu₃]
  let φ_lin : E →ₗ[F] E :=
    { toFun := fun x ↦ (e' ![x, 0, 0]) 0
      map_add' := fun x y ↦ by
        rw [show (![x + y, 0, 0] : Fin 3 → E) = ![x, 0, 0] + ![y, 0, 0] from by
          ext k; fin_cases k <;> simp, map_add, Pi.add_apply]
      map_smul' := fun r x ↦ by
        rw [show (![r • x, 0, 0] : Fin 3 → E) = r • ![x, 0, 0] from by
          ext k; fin_cases k <;> simp, map_smul, Pi.smul_apply, RingHom.id_apply] }
  have he'_diag : ∀ x : E,
      e' ![x, 0, 0] = ![φ_lin x, 0, 0] ∧
      (∃ y : E, e' ![0, x, 0] = ![0, y, 0] ∧ y = φ_lin x) ∧
      (∃ z : E, e' ![0, 0, x] = ![0, 0, z] ∧ z = φ_lin x) := fun x ↦ by
    have hm1 : e' ![x, 0, 0] ∈ π 1 := by
      rw [← he'1]
      exact ⟨![x, 0, 0], Submodule.mem_span_singleton.mpr ⟨x, by ext k; fin_cases k <;> simp⟩, rfl⟩
    obtain ⟨α₁, hα₁⟩ := Submodule.mem_span_singleton.mp hm1
    have hx00 : e' ![x, 0, 0] = ![φ_lin x, 0, 0] := by
      ext k; fin_cases k <;> [rfl; simpa using (congrFun hα₁ 1).symm;
        simpa using (congrFun hα₁ 2).symm]
    have hm2 : e' ![0, x, 0] ∈ π 2 := by
      rw [← he'2]
      exact ⟨![0, x, 0], Submodule.mem_span_singleton.mpr ⟨x, by ext k; fin_cases k <;> simp⟩, rfl⟩
    obtain ⟨y, hy⟩ := Submodule.mem_span_singleton.mp hm2
    have h0x0 : e' ![0, x, 0] = ![0, y, 0] := by rw [← hy]; ext k; fin_cases k <;> simp
    have hm0 : e' ![0, 0, x] ∈ π 0 := by
      rw [← he'0]
      exact ⟨![0, 0, x], Submodule.mem_span_singleton.mpr ⟨x, by ext k; fin_cases k <;> simp⟩, rfl⟩
    obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.mp hm0
    have h00x : e' ![0, 0, x] = ![0, 0, z] := by rw [← hz]; ext k; fin_cases k <;> simp
    have hm3 : e' ![x, x, x] ∈ π 3 := by
      rw [← he'3]
      exact ⟨![x, x, x], Submodule.mem_span_singleton.mpr ⟨x, by ext k; fin_cases k <;> simp⟩, rfl⟩
    obtain ⟨β, hβ⟩ := Submodule.mem_span_singleton.mp hm3
    have hsplit : (![x, x, x] : Fin 3 → E) = ![x, 0, 0] + ![0, x, 0] + ![0, 0, x] := by
      ext k; fin_cases k <;> simp
    have hsum : e' ![x, x, x] = ![φ_lin x, y, z] := by
      rw [hsplit, map_add, map_add, hx00, h0x0, h00x]; ext k; fin_cases k <;> simp
    have hβ0 : β = φ_lin x := by simpa using congrFun (hβ.trans hsum) 0
    refine ⟨hx00, ⟨y, h0x0, ?_⟩, ⟨z, h00x, ?_⟩⟩
    · simpa [hβ0] using (congrFun (hβ.trans hsum) 1).symm
    · simpa [hβ0] using (congrFun (hβ.trans hsum) 2).symm
  have he'_all : ∀ v : Fin 3 → E, e' v = ![φ_lin (v 0), φ_lin (v 1), φ_lin (v 2)] := fun v ↦ by
    have hsplit : v = ![v 0, 0, 0] + ![0, v 1, 0] + ![0, 0, v 2] := by
      ext k; fin_cases k <;> simp
    obtain ⟨_, ⟨y, hy, rfl⟩, _⟩ := he'_diag (v 1)
    obtain ⟨_, _, ⟨z, hz, rfl⟩⟩ := he'_diag (v 2)
    conv_lhs => rw [hsplit]
    rw [map_add, map_add, (he'_diag (v 0)).1, hy, hz]
    ext k; fin_cases k <;> simp
  have hφ_inj : Function.Injective φ_lin := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have he0 : e' ![x, 0, 0] = 0 := by rw [(he'_diag x).1, hx]; ext k; fin_cases k <;> simp
    exact congrFun (e'.injective (he0.trans (map_zero e').symm)) 0
  let φ : E ≃ₗ[F] E :=
    LinearEquiv.ofBijective φ_lin ⟨hφ_inj, Finite.injective_iff_surjective.mp hφ_inj⟩
  let w₄ := T.symm v₄
  have hw₄0 : w₄ ≠ 0 := fun h ↦
    hv₄0 (by rw [← T.apply_symm_apply v₄]; change T w₄ = 0; rw [h, map_zero])
  have hw₄_eq : π 4 = ((Submodule.span E {w₄}).restrictScalars F).map e'.toLinearMap := by
    rw [he'_line w₄, T.apply_symm_apply v₄, hv₄]
  have hew₄ : e' w₄ ∈ π 4 := by rw [hw₄_eq]; exact ⟨w₄, Submodule.subset_span rfl, rfl⟩
  have hw₄_0_ne : w₄ 0 ≠ 0 := by
    intro h0
    have hφ0 : φ_lin (w₄ 0) = 0 := by rw [h0, map_zero]
    have h1 : φ (w₄ 1) = 0 := by
      have hm : φ_lin (w₄ 1) = i * φ_lin (w₄ 0) := by simpa [he'_all] using hew₄.1
      change φ_lin (w₄ 1) = 0; rw [hm, hφ0, mul_zero]
    have h2 : φ (w₄ 2) = 0 := by
      have hm : φ_lin (w₄ 2) = b * σ (φ_lin (w₄ 0)) := by simpa [he'_all] using hew₄.2
      change φ_lin (w₄ 2) = 0; rw [hm, hφ0, map_zero, mul_zero]
    apply hw₄0
    ext k; fin_cases k
    · exact h0
    · exact φ.injective (h1.trans (map_zero φ).symm)
    · exact φ.injective (h2.trans (map_zero φ).symm)
  let c' : E := w₄ 1 * (w₄ 0)⁻¹
  let d' : E := w₄ 2 * (w₄ 0)⁻¹
  have hconj_rels : ∀ u : E, φ (c' * u) = i * φ u ∧ φ (d' * u) = b * σ (φ u) := fun u ↦ by
    have hmem_vec : (u * (w₄ 0)⁻¹) • w₄ ∈ Submodule.span E {w₄} :=
      Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have hvec_eq : (u * (w₄ 0)⁻¹) • w₄ = ![u, c' * u, d' * u] := by
      ext k; fin_cases k
      · simp [mul_assoc, inv_mul_cancel₀ hw₄_0_ne]
      · simp [c']; ring
      · simp [d']; ring
    have he_mem : e' ![u, c' * u, d' * u] ∈ π 4 := by
      rw [hw₄_eq]; exact ⟨![u, c' * u, d' * u], hvec_eq ▸ hmem_vec, rfl⟩
    rw [he'_all] at he_mem
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at he_mem
    exact he_mem
  have hLi : Algebra.lmul F E i = PaperLib.LinearMap.conjLmulAlgHom φ c' := by
    ext x
    simp only [Algebra.coe_lmul_eq_mul, mul_apply', PaperLib.LinearMap.conjLmulAlgHom_apply]
    rw [(hconj_rels (φ.symm x)).1, φ.apply_symm_apply]
  have hTb : (Algebra.lmul F E b).comp σ = PaperLib.LinearMap.conjLmulAlgHom φ d' := by
    ext x
    simp only [comp_apply, Algebra.coe_lmul_eq_mul, mul_apply',
      PaperLib.LinearMap.conjLmulAlgHom_apply]
    rw [(hconj_rels (φ.symm x)).2, φ.apply_symm_apply]
  have hcomm : (Algebra.lmul F E i).comp ((Algebra.lmul F E b).comp σ) =
      ((Algebra.lmul F E b).comp σ).comp (Algebra.lmul F E i) := by
    rw [hLi, hTb]
    change PaperLib.LinearMap.conjLmulAlgHom φ c' * PaperLib.LinearMap.conjLmulAlgHom φ d' =
      PaperLib.LinearMap.conjLmulAlgHom φ d' * PaperLib.LinearMap.conjLmulAlgHom φ c'
    rw [← map_mul, ← map_mul, mul_comm]
  have h1 := DFunLike.congr_fun hcomm 1
  simp only [comp_apply, Algebra.coe_lmul_eq_mul, mul_apply', mul_one, hσ1, hσi] at h1
  have h2ib : 2 * (i * b) = 0 := by linear_combination h1
  exact mul_ne_zero h2E (mul_ne_zero hi0 hb0) h2ib

end GF9FinFiveWitness

/-- Concrete sharpness witness for the size hypothesis `7 ≤ Fintype.card ι`: over `ZMod 3` and
`GaloisField 3 2`, there exists a `5`-element pseudo-arc of `2`-spaces in `(GaloisField 3 2)^3`
whose projection from `π 0` lies in a Desarguesian spread, yet `π` is not contained in any
Desarguesian spread. -/
theorem exists_pseudoArc_proj_not_desarguesian_fin_five_galoisField_three_two :
    ∃ π : Fin 5 → Submodule (ZMod 3) (Fin 3 → GaloisField 3 2),
      IsPseudoArc (Module.finrank (ZMod 3) (GaloisField 3 2)) 3 π ∧
      (∃ i : Fin 5,
        ∃ S' : Set (Submodule (ZMod 3) ((Fin 3 → GaloisField 3 2) ⧸ π i)),
          IsDesarguesianSpread (GaloisField 3 2) 2 S' ∧ Set.range (projSystemProj π i) ⊆ S') ∧
      ¬ (∃ S : Set (Submodule (ZMod 3) (Fin 3 → GaloisField 3 2)),
        IsDesarguesianSpread (GaloisField 3 2) 3 S ∧ Set.range π ⊆ S) := by
  classical
  let F := ZMod 3
  let E := GaloisField 3 2
  have := Fintype.ofFinite E
  have hfin2 : Module.finrank F E = 2 := GaloisField.finrank 3 (by decide)
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega : 0 < Module.finrank F E)
  have hcardE : Fintype.card E = 9 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 3 2 (by decide)]; decide
  have hcardEu : Nat.card Eˣ = 8 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, hcardE]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Eˣ)
  have hord : orderOf g = 8 := (orderOf_eq_card_of_forall_mem_zpowers hg).trans hcardEu
  let b : E := (g : E)
  let i : E := b ^ 2
  have hb0 : b ≠ 0 := g.ne_zero
  have hb8 : b ^ 8 = 1 := congrArg Units.val (hord ▸ pow_orderOf_eq_one g)
  have hb4 : b ^ 4 = -1 := by
    have h4_ne : b ^ 4 ≠ 1 := fun h4 ↦ by
      have hdvd := orderOf_dvd_iff_pow_eq_one.mpr (Units.ext (by simpa [b] using h4))
      rw [hord] at hdvd; omega
    have hmul : (b ^ 4 - 1) * (b ^ 4 + 1) = 0 := by linear_combination hb8
    exact eq_neg_of_add_eq_zero_left
      ((mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr h4_ne))
  have hi2 : i ^ 2 = -1 := by rw [show i ^ 2 = b ^ 4 by dsimp [i]; ring, hb4]
  have hi0 : i ≠ 0 := pow_ne_zero 2 hb0
  have h2E : (2 : E) ≠ 0 := by
    have h2F : (2 : F) ≠ 0 := by decide
    simpa only [map_ofNat, map_zero] using (RingHom.injective (algebraMap F E)).ne h2F
  have hi1 : i ≠ 1 := fun h1 ↦
    h2E (by linear_combination -((by rw [← hi2, h1, one_pow]) : (-1 : E) = 1))
  let σ : E →ₗ[F] E := (frobeniusAlgHom F E).toLinearMap
  have hσ_app : ∀ x : E, σ x = x ^ 3 := fun x ↦ by
    change frobeniusAlgHom F E x = _; rw [coe_frobeniusAlgHom, ZMod.card 3]
  have hσ1 : σ 1 = 1 := by rw [hσ_app, one_pow]
  have hσi : σ i = -i := by rw [hσ_app, show i ^ 3 = i ^ 2 * i by ring, hi2]; ring
  have hx8 : ∀ x : E, x ≠ 0 → x ^ 8 = 1 := fun x hx0 ↦ by
    simpa [hcardE] using pow_card_sub_one_eq_one x hx0
  have hσ_cube : ∀ z : E, σ (z ^ 3) = z := fun z ↦ by
    rw [hσ_app]; by_cases hz : z = 0
    · subst hz; simp
    · rw [show (z ^ 3) ^ 3 = z * z ^ 8 by ring, hx8 z hz, mul_one]
  have hT1_inj : Function.Injective (fun z : E ↦ b * σ z - i * z) := by
    let T : E →ₗ[F] E := (Algebra.lmul F E b).comp σ - Algebra.lmul F E i
    change Function.Injective T; rw [injective_iff_map_eq_zero]
    intro z hz; by_contra hz0
    have hz1 : b * z ^ 3 = i * z :=
      sub_eq_zero.mp (by simpa [T, hσ_app, Algebra.coe_lmul_eq_mul, mul_apply'] using hz)
    have hbz2 : b * z ^ 2 = b ^ 2 := mul_right_cancel₀ hz0 (by linear_combination hz1)
    have hz2_eq : z ^ 2 = b := mul_left_cancel₀ hb0 (by simpa [pow_two] using hbz2)
    have hm : (-1 : E) = 1 := by
      rw [← hb4, ← hz2_eq, show (z ^ 2) ^ 4 = z ^ 8 by ring, hx8 z hz0]
    exact h2E (by linear_combination -hm)
  have hT2_inj : Function.Injective (fun z : E ↦ b * σ z - z) := by
    let T : E →ₗ[F] E := (Algebra.lmul F E b).comp σ - 1
    change Function.Injective T; rw [injective_iff_map_eq_zero]
    intro z hz; by_contra hz0
    have hz1 : b * z ^ 3 = z :=
      sub_eq_zero.mp (by simpa [T, hσ_app, Algebra.coe_lmul_eq_mul, mul_apply'] using hz)
    have hbz2 : b * z ^ 2 = 1 := mul_right_cancel₀ hz0 (by linear_combination hz1)
    have hm : (-1 : E) = 1 := by
      have h1 : b ^ 4 * z ^ 8 = 1 := by
        rw [show b ^ 4 * z ^ 8 = (b * z ^ 2) ^ 4 by ring, hbz2, one_pow]
      rwa [hb4, hx8 z hz0, mul_one] at h1
    exact h2E (by linear_combination -hm)
  have hπ_arc := gf9WitnessSub_isPseudoArc hfin2 hb0 hi0 hi1 hσ_cube
    (Finite.injective_iff_surjective.mp hT1_inj) (Finite.injective_iff_surjective.mp hT2_inj)
  exact ⟨gf9WitnessSub b i σ, hπ_arc, ⟨0, gf9WitnessSub_proj b i σ⟩,
    gf9WitnessSub_not_desarguesian hπ_arc hb0 hi0 h2E hσ1 hσi⟩

end Projectivization

end PaperLib
