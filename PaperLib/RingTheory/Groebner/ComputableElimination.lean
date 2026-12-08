module

public import PaperLib.RingTheory.MvPolynomial.PositiveLaurent
public import TauCeti.RingTheory.MvPolynomial.Groebner.Basic

import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import TauCeti.RingTheory.MvPolynomial.Groebner.SPolynomialCompletion

/-!
# Computable Gröbner Basis Completion over `ℚ`

Decidable Buchberger certificates (`MvPolynomial.IsGroebnerCert`) and total `Computable`
Gröbner basis completion (`MvPolynomial.computeGroebnerBasis`) in `ℚ[X₀, ..., X_{N-1}]` under
`MonomialOrder.lex` via unbounded search (`Nat.rfindOpt`).

All results use standard Lean axioms only.
-/

public section

open BigOperators

namespace MvPolynomial

section GroebnerCert

open MonomialOrder

private noncomputable def ofExp (N : ℕ) (e : List ℕ) : Fin N →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j : Fin N ↦ e.getD j.val 0

private def padExp (N : ℕ) (e : List ℕ) : List ℕ := (List.range N).map fun i ↦ e.getD i 0

private lemma ofExp_padExp (N : ℕ) (e : List ℕ) : ofExp N (padExp N e) = ofExp N e := by
  ext j; simp [ofExp, padExp, List.getD_eq_getElem?_getD]

private lemma padExp_eq_iff (N : ℕ) (u v : List ℕ) :
    padExp N u = padExp N v ↔ ofExp N u = ofExp N v := by
  refine ⟨fun h ↦ by rw [← ofExp_padExp, h, ofExp_padExp], fun h ↦
    List.ext_getElem (by simp [padExp]) fun i hi _ ↦ ?_⟩
  have hlt : i < N := by simpa [padExp] using hi
  simpa [ofExp, padExp, hlt] using congrArg (· ⟨i, hlt⟩) h

private lemma ofExp_nil (N : ℕ) : ofExp N [] = 0 := by ext j; simp [ofExp]

private def expZip (op : ℕ → ℕ → ℕ) (N : ℕ) (u v : List ℕ) : List ℕ :=
  (List.range N).map fun i ↦ op (u.getD i 0) (v.getD i 0)

private lemma ofExp_expZip_add (N : ℕ) (u v : List ℕ) :
    ofExp N (expZip (· + ·) N u v) = ofExp N u + ofExp N v := by
  ext j; simp [ofExp, expZip, List.getD_eq_getElem?_getD]

private lemma ofExp_expZip_max (N : ℕ) (u v : List ℕ) :
    ofExp N (expZip max N u v) = ofExp N u ⊔ ofExp N v := by
  ext j; simp [ofExp, expZip, List.getD_eq_getElem?_getD]

private lemma ofExp_expZip_sub (N : ℕ) (u v : List ℕ) :
    ofExp N (expZip (· - ·) N u v) = ofExp N u - ofExp N v := by
  ext j; simp [ofExp, expZip, List.getD_eq_getElem?_getD]

private def expLtProp (N : ℕ) (u v : List ℕ) : Prop :=
  ∃ i ∈ List.range N, (∀ j ∈ List.range i, u.getD j 0 = v.getD j 0) ∧ u.getD i 0 < v.getD i 0

private lemma expLtProp_iff (N : ℕ) (u v : List ℕ) :
    expLtProp N u v ↔ ofExp N u ≺[MonomialOrder.lex] ofExp N v := by
  rw [MonomialOrder.lex_lt_iff, Finsupp.Lex.lt_iff]
  exact ⟨fun ⟨i, hi, heq, hlt⟩ ↦ ⟨⟨i, List.mem_range.1 hi⟩,
      fun j hj ↦ by simpa [ofExp] using heq j.val (List.mem_range.2 hj),
      by simpa [ofExp] using hlt⟩,
    fun ⟨i, heq, hlt⟩ ↦ ⟨i.val, List.mem_range.2 i.isLt,
      fun j hj ↦ by
        simpa [ofExp] using heq ⟨j, lt_trans (List.mem_range.1 hj) i.isLt⟩
          (List.mem_range.1 hj),
      by simpa [ofExp] using hlt⟩⟩

private def expLt (N : ℕ) (u v : List ℕ) : Bool :=
  (List.range N).any fun i ↦
    (List.range i).all (fun j ↦ u.getD j 0 == v.getD j 0) && decide (u.getD i 0 < v.getD i 0)

private lemma expLt_eq_true_iff (N : ℕ) (u v : List ℕ) :
    expLt N u v = true ↔ ofExp N u ≺[MonomialOrder.lex] ofExp N v := by
  rw [← expLtProp_iff]; simp [expLt, expLtProp]

private lemma expLe_iff (N : ℕ) (u v : List ℕ) :
    expLt N v u = false ↔ ofExp N u ≼[MonomialOrder.lex] ofExp N v := by
  rw [← Bool.not_eq_true, expLt_eq_true_iff, MonomialOrder.lex_lt_iff, MonomialOrder.lex_le_iff,
    not_lt]

private def polyCoeff (N : ℕ) (p : List (List ℕ × ℚ)) (e : List ℕ) : ℚ :=
  (p.map fun t ↦ if padExp N t.1 = padExp N e then t.2 else 0).sum

private lemma polyCoeff_eq_coeff (N : ℕ) (p : List (List ℕ × ℚ)) (e : List ℕ) :
    polyCoeff N p e = (ofMonomialList N p).coeff (ofExp N e) := by
  induction p with
  | nil => simp [polyCoeff]
  | cons t p ih =>
    simp only [polyCoeff, List.map_cons, List.sum_cons, ofMonomialList_cons,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at ih ⊢
    rw [ih, coeff_monomial]
    exact congrArg (· + _) (if_congr (padExp_eq_iff N t.1 e) rfl rfl)

private lemma coeff_ofMonomialList_eq_zero_of_forall_ne (N : ℕ) (p : List (List ℕ × ℚ))
    (d : Fin N →₀ ℕ) (h : ∀ t ∈ p, ofExp N t.1 ≠ d) : (ofMonomialList N p).coeff d = 0 := by
  induction p with
  | nil => simp
  | cons t p ih =>
    rw [ofMonomialList_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial]
    change (if ofExp N t.1 = d then t.2 else 0) + (ofMonomialList N p).coeff d = 0
    rw [ite_eq_right_iff.mpr fun heq ↦ (h t List.mem_cons_self heq).elim, zero_add]
    exact ih fun s hs ↦ h s (List.mem_cons_of_mem t hs)

private lemma ofMonomialList_eq_zero_iff (N : ℕ) (p : List (List ℕ × ℚ)) :
    ofMonomialList N p = 0 ↔ ∀ t ∈ p, polyCoeff N p t.1 = 0 := by
  refine ⟨fun hp t _ ↦ by rw [polyCoeff_eq_coeff, hp]; simp, fun h ↦ ?_⟩
  ext d; rw [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  by_cases hex : ∃ t ∈ p, ofExp N t.1 = d
  · rcases hex with ⟨t, ht, rfl⟩; rw [← polyCoeff_eq_coeff]; exact h t ht
  · push Not at hex; exact coeff_ofMonomialList_eq_zero_of_forall_ne N p d hex

private def polyNeg (p : List (List ℕ × ℚ)) : List (List ℕ × ℚ) := p.map fun t ↦ (t.1, -t.2)

private lemma ofMonomialList_polyNeg (N : ℕ) (p : List (List ℕ × ℚ)) :
    ofMonomialList N (polyNeg p) = -ofMonomialList N p := by
  induction p with
  | nil => simp [polyNeg]
  | cons t p ih =>
    rw [polyNeg, List.map_cons, ofMonomialList_cons, ← polyNeg, ih, ofMonomialList_cons,
      map_neg, neg_add]

private def polySub (p q : List (List ℕ × ℚ)) : List (List ℕ × ℚ) := p ++ polyNeg q

private lemma ofMonomialList_polySub (N : ℕ) (p q : List (List ℕ × ℚ)) :
    ofMonomialList N (polySub p q) = ofMonomialList N p - ofMonomialList N q := by
  rw [polySub, ofMonomialList_append, ofMonomialList_polyNeg, sub_eq_add_neg]

private def polyMul (N : ℕ) (p q : List (List ℕ × ℚ)) : List (List ℕ × ℚ) :=
  (p.map fun t₁ ↦ q.map fun t₂ ↦ (expZip (· + ·) N t₁.1 t₂.1, t₁.2 * t₂.2)).flatten

private lemma ofMonomialList_flatten (N : ℕ) (L : List (List (List ℕ × ℚ))) :
    ofMonomialList N L.flatten = (L.map (ofMonomialList N)).sum := by
  induction L with | nil => simp | cons a L ih => simp [ih]

private lemma ofMonomialList_polyMul (N : ℕ) (p q : List (List ℕ × ℚ)) :
    ofMonomialList N (polyMul N p q) = ofMonomialList N p * ofMonomialList N q := by
  induction p with
  | nil => simp [polyMul]
  | cons t₁ p ih =>
    rw [polyMul, List.map_cons, List.flatten_cons, ofMonomialList_append, ← polyMul, ih,
      ofMonomialList_cons, add_mul]
    congr 1; clear ih
    induction q with
    | nil => simp
    | cons t₂ q ihq =>
      simp only [List.map_cons, ofMonomialList_cons, ihq, mul_add]
      congr 1; rw [monomial_mul_monomial]
      exact congrArg (fun d ↦ monomial d (t₁.2 * t₂.2)) (ofExp_expZip_add N t₁.1 t₂.1)

private def polyLinCombAt (N : ℕ) (gs cs : List (List (List ℕ × ℚ))) (offset : ℕ) :
    List (List ℕ × ℚ) :=
  ((List.range gs.length).map fun i ↦ polyMul N (cs.getD (offset + i) []) (gs.getD i [])).flatten

private lemma ofMonomialList_polyLinCombAt (N : ℕ) (gs cs : List (List (List ℕ × ℚ)))
    (offset : ℕ) :
    ofMonomialList N (polyLinCombAt N gs cs offset) =
      ∑ i ∈ Finset.range gs.length,
        ofMonomialList N (cs.getD (offset + i) []) * ofMonomialList N (gs.getD i []) := by
  rw [polyLinCombAt, ofMonomialList_flatten, List.map_map,
    show (ofMonomialList N ∘ fun i ↦ polyMul N (cs.getD (offset + i) []) (gs.getD i [])) =
      fun i ↦ ofMonomialList N (cs.getD (offset + i) []) * ofMonomialList N (gs.getD i []) from
      funext fun i ↦ ofMonomialList_polyMul N _ _]
  generalize gs.length = m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

private def polyLeadExp (N : ℕ) (p : List (List ℕ × ℚ)) : List ℕ :=
  (p.map fun t ↦ (N, if polyCoeff N p t.1 = 0 then [] else padExp N t.1)).foldr
    (fun x acc ↦ cond (expLt x.1 acc x.2) x.2 acc) []

private def polyLeadExpFold (N : ℕ) (p : List (List ℕ × ℚ)) (q : List (List ℕ × ℚ)) : List ℕ :=
  q.foldr (fun t acc ↦
    let cur := if polyCoeff N p t.1 = 0 then [] else padExp N t.1
    cond (expLt N acc cur) cur acc) []

private lemma polyLeadExp_eq_polyLeadExpFold (N : ℕ) (p : List (List ℕ × ℚ)) :
    polyLeadExp N p = polyLeadExpFold N p p := by
  have hgen : ∀ q : List (List ℕ × ℚ),
      (q.map fun t ↦ (N, if polyCoeff N p t.1 = 0 then [] else padExp N t.1)).foldr
        (fun x acc ↦ cond (expLt x.1 acc x.2) x.2 acc) [] = polyLeadExpFold N p q := by
    intro q; induction q with
    | nil => rfl
    | cons t q ih =>
      simp only [List.map_cons, List.foldr_cons, polyLeadExpFold] at ih ⊢; rw [ih]
  exact hgen p

private lemma polyLeadExpFold_spec (N : ℕ) (p q : List (List ℕ × ℚ)) :
    (ofExp N (polyLeadExpFold N p q) = 0 ∨
      ofExp N (polyLeadExpFold N p q) ∈ (ofMonomialList N p).support) ∧
    ∀ t ∈ q, polyCoeff N p t.1 ≠ 0 →
      ofExp N t.1 ≼[MonomialOrder.lex] ofExp N (polyLeadExpFold N p q) := by
  induction q with
  | nil => exact ⟨Or.inl (ofExp_nil N), fun _ h ↦ (List.not_mem_nil h).elim⟩
  | cons t q ih =>
    rcases ih with ⟨hih1, hih2⟩
    set acc := polyLeadExpFold N p q
    set cur : List ℕ := if polyCoeff N p t.1 = 0 then [] else padExp N t.1
    have hcur_mem : ofExp N cur = 0 ∨ ofExp N cur ∈ (ofMonomialList N p).support := by
      by_cases hc : polyCoeff N p t.1 = 0
      · left; simp [cur, hc, ofExp_nil]
      · right; simp only [cur, hc, ↓reduceIte, ofExp_padExp]
        exact MvPolynomial.mem_support_iff.2 (by rwa [← polyCoeff_eq_coeff])
    have hfold_cons : polyLeadExpFold N p (t :: q) = cond (expLt N acc cur) cur acc := rfl
    rw [hfold_cons]
    cases hlt : expLt N acc cur with
    | true =>
      simp only [Bool.cond_true]
      refine ⟨hcur_mem, fun s hs hsc ↦ ?_⟩
      rcases List.mem_cons.1 hs with rfl | hsq
      · have hcur_eq : cur = padExp N s.1 := by simp [cur, hsc]
        rw [hcur_eq, ofExp_padExp]
      · exact (hih2 s hsq hsc).trans ((expLt_eq_true_iff N acc cur).1 hlt).le
    | false =>
      simp only [Bool.cond_false]
      refine ⟨hih1, fun s hs hsc ↦ ?_⟩
      rcases List.mem_cons.1 hs with rfl | hsq
      · have hcur_eq : cur = padExp N s.1 := by simp [cur, hsc]
        simpa [hcur_eq, ofExp_padExp] using (expLe_iff N cur acc).1 hlt
      · exact hih2 s hsq hsc

private lemma ofExp_polyLeadExp_eq_degree (N : ℕ) (p : List (List ℕ × ℚ)) :
    ofExp N (polyLeadExp N p) = MonomialOrder.lex.degree (ofMonomialList N p) := by
  rw [polyLeadExp_eq_polyLeadExpFold]
  let f := ofMonomialList N p
  rcases polyLeadExpFold_spec N p p with ⟨hmem, hmax⟩
  rcases eq_or_ne f 0 with hf0 | hf0
  · have hdeg0 : MonomialOrder.lex.degree (ofMonomialList N p) = 0 := by
      change MonomialOrder.lex.degree f = 0; rw [hf0, MonomialOrder.degree_zero]
    rw [hdeg0]
    exact hmem.elim id fun hs ↦ by change _ ∈ f.support at hs; rw [hf0] at hs; simp at hs
  · refine MonomialOrder.lex.toSyn.injective (le_antisymm
      (hmem.elim (fun h0 ↦ by rw [h0, map_zero]; exact MonomialOrder.zero_le _ _)
        MonomialOrder.le_degree) ?_)
    have hex : ∃ t ∈ p, ofExp N t.1 = MonomialOrder.lex.degree f := by
      by_contra hnot; push Not at hnot
      exact (MvPolynomial.mem_support_iff.1 (MonomialOrder.degree_mem_support hf0))
        (coeff_ofMonomialList_eq_zero_of_forall_ne N p _ hnot)
    obtain ⟨t, ht, htd⟩ := hex
    rw [← htd]
    exact hmax t ht (by
      rw [polyCoeff_eq_coeff, htd]
      exact MvPolynomial.mem_support_iff.1 (MonomialOrder.degree_mem_support hf0))

private def polySPoly (N : ℕ) (f g : List (List ℕ × ℚ)) : List (List ℕ × ℚ) :=
  let a := polyLeadExp N f
  let b := polyLeadExp N g
  let l := expZip max N a b
  polySub
    (polyMul N [(expZip (· - ·) N l a, polyCoeff N g b)] f)
    (polyMul N [(expZip (· - ·) N l b, polyCoeff N f a)] g)

private lemma ofMonomialList_polySPoly (N : ℕ) (f g : List (List ℕ × ℚ)) :
    ofMonomialList N (polySPoly N f g) =
      MonomialOrder.lex.sPolynomial (ofMonomialList N f) (ofMonomialList N g) := by
  rw [polySPoly, ofMonomialList_polySub, ofMonomialList_polyMul, ofMonomialList_polyMul,
    MonomialOrder.sPolynomial_def]
  simp only [ofMonomialList_cons, ofMonomialList_nil, add_zero]
  have ha := ofExp_polyLeadExp_eq_degree N f
  have hb := ofExp_polyLeadExp_eq_degree N g
  have hca : polyCoeff N f (polyLeadExp N f) =
      MonomialOrder.lex.leadingCoeff (ofMonomialList N f) := by
    rw [polyCoeff_eq_coeff, ha, MonomialOrder.leadingCoeff]
  have hcb : polyCoeff N g (polyLeadExp N g) =
      MonomialOrder.lex.leadingCoeff (ofMonomialList N g) := by
    rw [polyCoeff_eq_coeff, hb, MonomialOrder.leadingCoeff]
  change monomial (ofExp N (expZip (· - ·) N (expZip max N (polyLeadExp N f) (polyLeadExp N g))
      (polyLeadExp N f))) (polyCoeff N g (polyLeadExp N g)) * ofMonomialList N f -
    monomial (ofExp N (expZip (· - ·) N (expZip max N (polyLeadExp N f) (polyLeadExp N g))
      (polyLeadExp N g))) (polyCoeff N f (polyLeadExp N f)) * ofMonomialList N g = _
  rw [ofExp_expZip_sub, ofExp_expZip_sub, ofExp_expZip_max, ha, hb, hca, hcb]

/-- A flattened Buchberger certificate `(H, P, Q, R)` for a finite generating list `G` in
`ℚ[X₀, ..., X_{N-1}]` under `MonomialOrder.lex`:
1. Every `h ∈ H` represents a nonzero polynomial.
2. `P` (flattened row-major of shape `|H| × |G|`) expresses every `h ∈ H` in `Ideal.span G`.
3. `Q` (flattened row-major of shape `|G| × |H|`) expresses every `g ∈ G` in `Ideal.span H`.
4. `R` (flattened row-major of shape `|H| × |H| × |H|`) gives a standard zero-remainder
   representation of every S-polynomial `sPolynomial H[a] H[b]` with respect to `H`. -/
def IsGroebnerCert (N : ℕ) (G : List (List (List ℕ × ℚ)))
    (cert : List (List (List ℕ × ℚ)) × List (List (List ℕ × ℚ)) ×
      List (List (List ℕ × ℚ)) × List (List (List ℕ × ℚ))) : Prop :=
  let H := cert.1; let P := cert.2.1; let Q := cert.2.2.1; let R := cert.2.2.2
  (∀ h ∈ H, ofMonomialList N h ≠ 0) ∧
  (∀ j ∈ List.range H.length, ofMonomialList N (H.getD j []) =
    ∑ i ∈ Finset.range G.length,
      ofMonomialList N (P.getD (j * G.length + i) []) * ofMonomialList N (G.getD i [])) ∧
  (∀ i ∈ List.range G.length, ofMonomialList N (G.getD i []) =
    ∑ j ∈ Finset.range H.length,
      ofMonomialList N (Q.getD (i * H.length + j) []) * ofMonomialList N (H.getD j [])) ∧
  (∀ a ∈ List.range H.length, ∀ b ∈ List.range H.length,
    let s := MonomialOrder.lex.sPolynomial
      (ofMonomialList N (H.getD a [])) (ofMonomialList N (H.getD b []))
    let off := (a * H.length + b) * H.length
    s = ∑ j ∈ Finset.range H.length,
          ofMonomialList N (R.getD (off + j) []) * ofMonomialList N (H.getD j []) ∧
    ∀ j ∈ List.range H.length, ofMonomialList N (R.getD (off + j) []) ≠ 0 →
      s ≠ 0 ∧
      MonomialOrder.lex.degree (ofMonomialList N (H.getD j [])) +
        MonomialOrder.lex.degree (ofMonomialList N (R.getD (off + j) []))
        ≼[MonomialOrder.lex] MonomialOrder.lex.degree s)

theorem isGroebnerCert_def (N : ℕ) (G : List (List (List ℕ × ℚ)))
    (cert : List (List (List ℕ × ℚ)) × List (List (List ℕ × ℚ)) ×
      List (List (List ℕ × ℚ)) × List (List (List ℕ × ℚ))) :
    IsGroebnerCert N G cert ↔
      (∀ h ∈ cert.1, ofMonomialList N h ≠ 0) ∧
      (∀ j ∈ List.range cert.1.length, ofMonomialList N (cert.1.getD j []) =
        ∑ i ∈ Finset.range G.length,
          ofMonomialList N (cert.2.1.getD (j * G.length + i) []) *
            ofMonomialList N (G.getD i [])) ∧
      (∀ i ∈ List.range G.length, ofMonomialList N (G.getD i []) =
        ∑ j ∈ Finset.range cert.1.length,
          ofMonomialList N (cert.2.2.1.getD (i * cert.1.length + j) []) *
            ofMonomialList N (cert.1.getD j [])) ∧
      (∀ a ∈ List.range cert.1.length, ∀ b ∈ List.range cert.1.length,
        let s := MonomialOrder.lex.sPolynomial
          (ofMonomialList N (cert.1.getD a [])) (ofMonomialList N (cert.1.getD b []))
        let off := (a * cert.1.length + b) * cert.1.length
        s = ∑ j ∈ Finset.range cert.1.length,
              ofMonomialList N (cert.2.2.2.getD (off + j) []) *
                ofMonomialList N (cert.1.getD j []) ∧
        ∀ j ∈ List.range cert.1.length, ofMonomialList N (cert.2.2.2.getD (off + j) []) ≠ 0 →
          s ≠ 0 ∧
          MonomialOrder.lex.degree (ofMonomialList N (cert.1.getD j [])) +
            MonomialOrder.lex.degree (ofMonomialList N (cert.2.2.2.getD (off + j) []))
            ≼[MonomialOrder.lex] MonomialOrder.lex.degree s) := by rfl

/-- Any valid Buchberger certificate `IsGroebnerCert N G cert` implies that
`ofMonomialList N '' cert.1` is a `MonomialOrder.lex`-Gröbner basis of
`Ideal.span (ofMonomialList N '' G)`. -/
theorem isGroebnerBasis_of_isGroebnerCert {N : ℕ} {G : List (List (List ℕ × ℚ))}
    {cert : List (List (List ℕ × ℚ)) × List (List (List ℕ × ℚ)) ×
      List (List (List ℕ × ℚ)) × List (List (List ℕ × ℚ))}
    (hcert : IsGroebnerCert N G cert) :
    MonomialOrder.lex.IsGroebnerBasis
      (ofMonomialList N '' {h | h ∈ cert.1})
      (Ideal.span (ofMonomialList N '' {g | g ∈ G})) := by
  classical
  rcases (isGroebnerCert_def N G cert).1 hcert with ⟨hnz, hP, hQ, hR⟩
  set H := cert.1
  set Hset : Set (MvPolynomial (Fin N) ℚ) := ofMonomialList N '' {h | h ∈ H}
  set Gset : Set (MvPolynomial (Fin N) ℚ) := ofMonomialList N '' {g | g ∈ G}
  have hmemH : ∀ j : Fin H.length, ofMonomialList N (H.getD j.val []) ∈ Hset := fun j ↦
    ⟨H.getD j.val [], by simp [List.getD_eq_getElem?_getD, j.isLt], rfl⟩
  have hmemG : ∀ i : Fin G.length, ofMonomialList N (G.getD i.val []) ∈ Gset := fun i ↦
    ⟨G.getD i.val [], by simp [List.getD_eq_getElem?_getD, i.isLt], rfl⟩
  have hspan_eq : Ideal.span Hset = Ideal.span Gset := by
    apply le_antisymm <;> rw [Ideal.span_le]
    · rintro _ ⟨h, hh, rfl⟩; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hh
      rw [← show H.getD j [] = H[j] by simp [List.getD_eq_getElem?_getD, hj],
        hP j (List.mem_range.2 hj)]
      exact Ideal.sum_mem _ fun i hi ↦
        Ideal.mul_mem_left _ _ (Ideal.subset_span (hmemG ⟨i, Finset.mem_range.1 hi⟩))
    · rintro _ ⟨g, hg, rfl⟩; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hg
      rw [← show G.getD i [] = G[i] by simp [List.getD_eq_getElem?_getD, hi],
        hQ i (List.mem_range.2 hi)]
      exact Ideal.sum_mem _ fun j hj ↦
        Ideal.mul_mem_left _ _ (Ideal.subset_span (hmemH ⟨j, Finset.mem_range.1 hj⟩))
  rw [← hspan_eq]
  refine MonomialOrder.isGroebnerBasis_span_of_isRemainder_sPolynomial_zero
    (fun _ _ hg0 ↦ MonomialOrder.lex.isUnit_leadingCoeff.2 hg0) ?_
  rintro _ ⟨h₁, hh₁, rfl⟩ _ ⟨h₂, hh₂, rfl⟩
  obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.1 hh₁
  obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.1 hh₂
  rw [← show H.getD a [] = H[a] by simp [List.getD_eq_getElem?_getD, ha],
    ← show H.getD b [] = H[b] by simp [List.getD_eq_getElem?_getD, hb]]
  obtain ⟨hs_eq, hs_deg⟩ := hR a (List.mem_range.2 ha) b (List.mem_range.2 hb)
  set s := MonomialOrder.lex.sPolynomial
    (ofMonomialList N (H.getD a [])) (ofMonomialList N (H.getD b []))
  let off := (a * H.length + b) * H.length
  let rTerm : Fin H.length → MvPolynomial (Fin N) ℚ :=
    fun j ↦ ofMonomialList N (cert.2.2.2.getD (off + j.val) [])
  let c : Hset →₀ MvPolynomial (Fin N) ℚ :=
    ∑ j : Fin H.length, Finsupp.single ⟨ofMonomialList N (H.getD j.val []), hmemH j⟩ (rTerm j)
  rw [MonomialOrder.isRemainder_iff]
  refine ⟨⟨c, ?_, ?_⟩, by simp⟩
  · rw [add_zero, hs_eq, map_sum]
    simp only [Finsupp.linearCombination_single, smul_eq_mul]
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ ofMonomialList N (cert.2.2.2.getD (off + j) []) *
      ofMonomialList N (H.getD j []))]
  · intro x
    let Sx : Finset (Fin H.length) := Finset.univ.filter
      fun j : Fin H.length ↦ (⟨ofMonomialList N (H.getD j.val []), hmemH j⟩ : Hset) = x
    have hcx : c x = ∑ j ∈ Sx, rTerm j := by
      have hsum : ∀ (s : Finset (Fin H.length)),
          (∑ j ∈ s, Finsupp.single ⟨ofMonomialList N (H.getD j.val []), hmemH j⟩ (rTerm j)) x =
          ∑ j ∈ s, (Finsupp.single ⟨ofMonomialList N (H.getD j.val []), hmemH j⟩ (rTerm j)) x := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
      dsimp only [c]
      rw [hsum]
      simp only [Sx, Finsupp.single_apply, Finset.sum_filter, eq_comm]
    rw [hcx]
    by_cases hemp : Sx = ∅
    · simp [hemp]
    · obtain ⟨j₀, hj₀⟩ := Finset.nonempty_iff_ne_empty.2 hemp
      have hle_sup := MonomialOrder.lex.withBotDegree_sum_le (s := Sx) (f := rTerm)
      obtain ⟨jmax, hjmax, hmaxeq⟩ := Finset.exists_mem_eq_sup Sx ⟨j₀, hj₀⟩
        (fun j ↦ MonomialOrder.lex.toWithBotSyn (MonomialOrder.lex.withBotDegree (rTerm j)))
      have hmax_le : MonomialOrder.lex.toWithBotSyn (MonomialOrder.lex.withBotDegree x.1) +
          MonomialOrder.lex.toWithBotSyn (MonomialOrder.lex.withBotDegree (rTerm jmax)) ≤
          MonomialOrder.lex.toWithBotSyn (MonomialOrder.lex.withBotDegree s) := by
        have hxj : ofMonomialList N (H.getD jmax.val []) = x.1 :=
          congrArg Subtype.val (Finset.mem_filter.1 hjmax).2
        rcases eq_or_ne (rTerm jmax) 0 with hr0 | hr0
        · simp [hr0]
        · have hxj_nz : x.1 ≠ 0 := by
            rw [← hxj]; exact hnz _ (by simp [List.getD_eq_getElem?_getD, jmax.isLt])
          obtain ⟨hs0, hdeg⟩ := hs_deg jmax.val (List.mem_range.2 jmax.isLt) hr0
          rw [MonomialOrder.toWithBotSyn_withBotDegree_add_le_iff (m := MonomialOrder.lex)
            hxj_nz hr0 hs0, ← hxj, ← map_add]
          exact hdeg
      exact le_trans (add_le_add le_rfl hle_sup) (hmaxeq ▸ hmax_le)

private lemma exists_list_comb_of_mem_span {N : ℕ} (L : List (List (List ℕ × ℚ)))
    {f : MvPolynomial (Fin N) ℚ} (hf : f ∈ Ideal.span (ofMonomialList N '' {g | g ∈ L})) :
    ∃ cs : ℕ → List (List ℕ × ℚ),
      f = ∑ i ∈ Finset.range L.length,
        ofMonomialList N (cs i) * ofMonomialList N (L.getD i []) := by
  classical
  have hset : (ofMonomialList N '' {g | g ∈ L}) =
      Set.range (fun i : Fin L.length ↦ ofMonomialList N (L.getD i.val [])) := by
    ext p; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
    exact ⟨fun ⟨g, hg, hp⟩ ↦ let ⟨i, hi, hgi⟩ := List.mem_iff_getElem.1 hg
        ⟨⟨i, hi⟩, by simpa [List.getD_eq_getElem?_getD, hi, hgi] using hp⟩,
      fun ⟨i, hp⟩ ↦ ⟨L.getD i.val [], by simp [List.getD_eq_getElem?_getD, i.isLt], hp⟩⟩
  rw [hset, Ideal.mem_span_range_iff_exists_fun] at hf
  obtain ⟨c, hc⟩ := hf
  refine ⟨fun i ↦ if hi : i < L.length then toMonomialList N (c ⟨i, hi⟩) else [], ?_⟩
  rw [← hc, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]

private lemma mul_add_lt_mul {a b m n : ℕ} (ha : a < n) (hb : b < m) : a * m + b < n * m :=
  calc a * m + b < a * m + m := Nat.add_lt_add_left hb _
    _ = (a + 1) * m := by ring
    _ ≤ n * m := Nat.mul_le_mul_right m ha

private lemma div_mod_mul_add {a b m : ℕ} (hb : b < m) :
    (a * m + b) / m = a ∧ (a * m + b) % m = b :=
  ⟨by rw [mul_comm a m, Nat.mul_add_div (Nat.zero_lt_of_lt hb), Nat.div_eq_of_lt hb, add_zero],
   by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]⟩

/-- Every finite list `G` of polynomial encodings in `N` variables over `ℚ` admits a valid
Buchberger certificate `IsGroebnerCert N G cert`. -/
theorem exists_isGroebnerCert (N : ℕ) (G : List (List (List ℕ × ℚ))) :
    ∃ cert, IsGroebnerCert N G cert := by
  classical
  let Gfin : Finset (MvPolynomial (Fin N) ℚ) := (G.map (ofMonomialList N)).toFinset
  have hGset : (Gfin : Set (MvPolynomial (Fin N) ℚ)) = ofMonomialList N '' {g | g ∈ G} := by
    ext p; simp [Gfin]
  obtain ⟨Hfin, _, _, hGB⟩ :=
    MonomialOrder.exists_sPolynomialStep_completion MonomialOrder.lex Gfin
  let Hnz : Finset (MvPolynomial (Fin N) ℚ) := Hfin.erase 0
  have hGB_nz : MonomialOrder.lex.IsGroebnerBasis (Hnz : Set (MvPolynomial (Fin N) ℚ))
      (Ideal.span (ofMonomialList N '' {g | g ∈ G})) := by
    rw [show (Hnz : Set (MvPolynomial (Fin N) ℚ)) = (Hfin : Set _) \ {0} by ext p; simp [Hnz],
      MonomialOrder.isGroebnerBasis_sdiff_singleton_zero, ← hGset]
    exact hGB
  let Hlist : List (MvPolynomial (Fin N) ℚ) := Hnz.toList
  have hHnodup : Hlist.Nodup := Finset.nodup_toList Hnz
  let H : List (List (List ℕ × ℚ)) := Hlist.map (toMonomialList N)
  have hHget : ∀ j (hj : j < H.length),
      ofMonomialList N (H.getD j []) = Hlist[j]'(by simpa [H] using hj) := fun j hj ↦ by
    simp [H, List.getD_eq_getElem?_getD, show j < Hlist.length by simpa [H] using hj]
  have hHset : ofMonomialList N '' {h | h ∈ H} = (Hnz : Set (MvPolynomial (Fin N) ℚ)) := by
    ext p; simp only [Set.mem_image, Set.mem_ofPred_eq, H, List.mem_map, Finset.mem_coe]
    exact ⟨fun ⟨_, ⟨q, hq, rfl⟩, hp⟩ ↦ by
        rw [← hp, ofMonomialList_toMonomialList]; exact Finset.mem_toList.1 hq,
      fun hp ↦ ⟨toMonomialList N p, ⟨p, Finset.mem_toList.2 hp, rfl⟩,
        ofMonomialList_toMonomialList N p⟩⟩
  have hP_ex : ∀ j : ℕ, ∃ cs : ℕ → List (List ℕ × ℚ), j < H.length →
      ofMonomialList N (H.getD j []) = ∑ i ∈ Finset.range G.length,
        ofMonomialList N (cs i) * ofMonomialList N (G.getD i []) := fun j ↦ by
    by_cases hj : j < H.length
    · have hmem : ofMonomialList N (H.getD j []) ∈
          Ideal.span (ofMonomialList N '' {g | g ∈ G}) := by
        refine hGB_nz.subset ?_
        rw [hHget j hj]
        exact Finset.mem_toList.1 (List.getElem_mem _)
      obtain ⟨cs, hcs⟩ := exists_list_comb_of_mem_span G hmem
      exact ⟨cs, fun _ ↦ hcs⟩
    · exact ⟨fun _ ↦ [], fun h ↦ (hj h).elim⟩
  have hQ_ex : ∀ i : ℕ, ∃ cs : ℕ → List (List ℕ × ℚ), i < G.length →
      ofMonomialList N (G.getD i []) = ∑ j ∈ Finset.range H.length,
        ofMonomialList N (cs j) * ofMonomialList N (H.getD j []) := fun i ↦ by
    by_cases hi : i < G.length
    · obtain ⟨cs, hcs⟩ := exists_list_comb_of_mem_span H (by
        rw [hHset, ← hGB_nz.ideal_eq_span]
        exact Ideal.subset_span ⟨G.getD i [], by simp [List.getD_eq_getElem?_getD, hi], rfl⟩)
      exact ⟨cs, fun _ ↦ hcs⟩
    · exact ⟨fun _ ↦ [], fun h ↦ (hi h).elim⟩
  have hR_ex : ∀ a b : ℕ, ∃ rs : ℕ → List (List ℕ × ℚ), a < H.length → b < H.length →
      let s := MonomialOrder.lex.sPolynomial
        (ofMonomialList N (H.getD a [])) (ofMonomialList N (H.getD b []))
      s = ∑ j ∈ Finset.range H.length,
            ofMonomialList N (rs j) * ofMonomialList N (H.getD j []) ∧
      ∀ j < H.length, ofMonomialList N (rs j) ≠ 0 →
        s ≠ 0 ∧ MonomialOrder.lex.degree (ofMonomialList N (H.getD j [])) +
          MonomialOrder.lex.degree (ofMonomialList N (rs j))
          ≼[MonomialOrder.lex] MonomialOrder.lex.degree s := fun a b ↦ by
    by_cases hab : a < H.length ∧ b < H.length
    · obtain ⟨ha, hb⟩ := hab
      have hHa : ofMonomialList N (H.getD a []) ∈ (Hnz : Set (MvPolynomial (Fin N) ℚ)) := by
        rw [hHget a ha]; exact Finset.mem_toList.1 (List.getElem_mem _)
      have hHb : ofMonomialList N (H.getD b []) ∈ (Hnz : Set (MvPolynomial (Fin N) ℚ)) := by
        rw [hHget b hb]; exact Finset.mem_toList.1 (List.getElem_mem _)
      obtain ⟨c, hc_eq, hc_deg⟩ :=
        (hGB_nz.isRemainder_sPolynomial_zero hHa hHb).exists_linearCombination
      rw [add_zero] at hc_eq
      let eIdx : Fin H.length ≃ (Hnz : Set (MvPolynomial (Fin N) ℚ)) := Equiv.ofBijective
        (fun j : Fin H.length ↦ ⟨ofMonomialList N (H.getD j.val []), by
          rw [hHget j.val j.isLt]; exact Finset.mem_toList.1 (List.getElem_mem _)⟩)
        ⟨fun j₁ j₂ h ↦ Fin.ext ((List.Nodup.getElem_inj_iff hHnodup).1 (by
            rw [← hHget j₁.val j₁.isLt, ← hHget j₂.val j₂.isLt]; exact congrArg Subtype.val h)),
         fun x ↦ by
           obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.1 (Finset.mem_toList.2 x.2)
           have hjH : j < H.length := by rw [List.length_map]; exact hj
           refine ⟨⟨j, hjH⟩, Subtype.ext ?_⟩
           change ofMonomialList N (H.getD j []) = x.1
           rw [hHget j hjH]; exact hjeq⟩
      refine ⟨fun j ↦ if hj : j < H.length then toMonomialList N (c (eIdx ⟨j, hj⟩)) else [],
        fun _ _ ↦ ⟨?_, ?_⟩⟩
      · rw [hc_eq, Finsupp.linearCombination_apply, Finsupp.sum, ← Fin.sum_univ_eq_sum_range]
        have hsub : ∑ x ∈ c.support, c x • (x : MvPolynomial (Fin N) ℚ) =
            ∑ x : (Hnz : Set (MvPolynomial (Fin N) ℚ)), c x * (x : MvPolynomial (Fin N) ℚ) := by
          rw [← Finset.sum_subset (Finset.subset_univ c.support)]
          · exact Finset.sum_congr rfl fun _ _ ↦ smul_eq_mul ..
          · intro x _ hx; simp [Finsupp.notMem_support_iff.1 hx]
        rw [hsub, ← Equiv.sum_comp eIdx]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [eIdx, j.isLt]
      · intro j hj hr0; simp only [hj, ↓reduceDIte, ofMonomialList_toMonomialList] at hr0 ⊢
        have hx0 : (eIdx ⟨j, hj⟩ : MvPolynomial (Fin N) ℚ) ≠ 0 :=
          (Finset.mem_erase.1 (eIdx ⟨j, hj⟩).2).1
        have hdeg_wb := hc_deg (eIdx ⟨j, hj⟩)
        have hs0 : MonomialOrder.lex.sPolynomial
            (ofMonomialList N (H.getD a [])) (ofMonomialList N (H.getD b [])) ≠ 0 := by
          intro hs0
          rw [hs0, MonomialOrder.withBotDegree_zero, MonomialOrder.toWithBotSyn_apply_bot,
            le_bot_iff, WithBot.add_eq_bot, MonomialOrder.toWithBotSyn_apply_eq_bot_iff,
            MonomialOrder.toWithBotSyn_apply_eq_bot_iff, MonomialOrder.withBotDegree_eq_bot_iff,
            MonomialOrder.withBotDegree_eq_bot_iff] at hdeg_wb
          exact hdeg_wb.elim hx0 hr0
        have hle := (MonomialOrder.toWithBotSyn_withBotDegree_add_le_iff
          (m := MonomialOrder.lex) hx0 hr0 hs0).1 hdeg_wb
        refine ⟨hs0, ?_⟩
        rw [← map_add] at hle
        exact hle
    · exact ⟨fun _ ↦ [], fun ha hb ↦ (hab ⟨ha, hb⟩).elim⟩
  let P := List.ofFn fun idx : Fin (H.length * G.length) ↦
    (hP_ex (idx.val / G.length)).choose (idx.val % G.length)
  let Q := List.ofFn fun idx : Fin (G.length * H.length) ↦
    (hQ_ex (idx.val / H.length)).choose (idx.val % H.length)
  let R := List.ofFn fun idx : Fin ((H.length * H.length) * H.length) ↦
    (hR_ex ((idx.val / H.length) / H.length) ((idx.val / H.length) % H.length)).choose
      (idx.val % H.length)
  refine ⟨(H, P, Q, R), (isGroebnerCert_def N G (H, P, Q, R)).2 ⟨?_, ?_, ?_, ?_⟩⟩
  · intro h hh
    exact (Finset.mem_erase.1 (hHset ▸ ⟨h, hh, rfl⟩ : ofMonomialList N h ∈ (Hnz : Set _))).1
  · intro j hj; have hjlt := List.mem_range.1 hj
    rw [(hP_ex j).choose_spec hjlt]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hilt := Finset.mem_range.1 hi; obtain ⟨hd, hm⟩ := div_mod_mul_add (a := j) hilt
    have hPget : P.getD (j * G.length + i) [] = (hP_ex j).choose i := by
      simp only [P, List.getD_eq_getElem?_getD, List.getElem?_ofFn, mul_add_lt_mul hjlt hilt,
        ↓reduceDIte, Option.getD_some]
      rw [hd, hm]
    rw [hPget]
  · intro i hi; have hilt := Finset.mem_range.1 hi
    rw [(hQ_ex i).choose_spec hilt]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt := Finset.mem_range.1 hj; obtain ⟨hd, hm⟩ := div_mod_mul_add (a := i) hjlt
    have hQget : Q.getD (i * H.length + j) [] = (hQ_ex i).choose j := by
      simp only [Q, List.getD_eq_getElem?_getD, List.getElem?_ofFn, mul_add_lt_mul hilt hjlt,
        ↓reduceDIte, Option.getD_some]
      rw [hd, hm]
    rw [hQget]
  · intro a ha b hb
    have halt := List.mem_range.1 ha; have hblt := List.mem_range.1 hb
    have hRget : ∀ j < H.length, R.getD ((a * H.length + b) * H.length + j) [] =
        (hR_ex a b).choose j := fun j hj ↦ by
      obtain ⟨hd1, hm1⟩ := div_mod_mul_add (a := a * H.length + b) hj
      obtain ⟨hd2, hm2⟩ := div_mod_mul_add (a := a) hblt
      simp only [R, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
        mul_add_lt_mul (mul_add_lt_mul halt hblt) hj, ↓reduceDIte, Option.getD_some]
      rw [hd1, hm1, hd2, hm2]
    obtain ⟨hs_eq, hs_deg⟩ := (hR_ex a b).choose_spec halt hblt
    refine ⟨?_, ?_⟩
    · rw [hs_eq]
      exact Finset.sum_congr rfl fun j hj ↦ by rw [hRget j (Finset.mem_range.1 hj)]
    · intro j hj hr0
      have hjlt := List.mem_range.1 hj
      rw [hRget j hjlt] at hr0 ⊢
      exact hs_deg j hjlt hr0

/-! #### Computability of the Buchberger Certificate and Gröbner Completion -/

private lemma comp₂ {α β γ δ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    [Primcodable δ] {f : β → γ → δ} (hf : Computable₂ f)
    {g₁ : α → β} {g₂ : α → γ} (h₁ : Computable g₁) (h₂ : Computable g₂) :
    Computable fun a ↦ f (g₁ a) (g₂ a) :=
  Computable.of_eq (Computable₂.comp hf h₁ h₂) fun _ ↦ rfl

private lemma comp₃ {α β₁ β₂ β₃ δ : Type*} [Primcodable α] [Primcodable β₁] [Primcodable β₂]
    [Primcodable β₃] [Primcodable δ] {f : β₁ → β₂ → β₃ → δ}
    (hf : Computable fun p : (β₁ × β₂) × β₃ ↦ f p.1.1 p.1.2 p.2)
    {g₁ : α → β₁} {g₂ : α → β₂} {g₃ : α → β₃}
    (h₁ : Computable g₁) (h₂ : Computable g₂) (h₃ : Computable g₃) :
    Computable fun a ↦ f (g₁ a) (g₂ a) (g₃ a) :=
  Computable.of_eq (hf.comp ((h₁.pair h₂).pair h₃)) fun _ ↦ rfl

private lemma comp₄ {α β₁ β₂ β₃ β₄ δ : Type*} [Primcodable α] [Primcodable β₁] [Primcodable β₂]
    [Primcodable β₃] [Primcodable β₄] [Primcodable δ] {f : β₁ → β₂ → β₃ → β₄ → δ}
    (hf : Computable fun p : ((β₁ × β₂) × β₃) × β₄ ↦ f p.1.1.1 p.1.1.2 p.1.2 p.2)
    {g₁ : α → β₁} {g₂ : α → β₂} {g₃ : α → β₃} {g₄ : α → β₄}
    (h₁ : Computable g₁) (h₂ : Computable g₂) (h₃ : Computable g₃) (h₄ : Computable g₄) :
    Computable fun a ↦ f (g₁ a) (g₂ a) (g₃ a) (g₄ a) :=
  Computable.of_eq (hf.comp (((h₁.pair h₂).pair h₃).pair h₄)) fun _ ↦ rfl

private lemma comp_getD {α β : Type*} [Primcodable α] [Primcodable β] (d : β)
    {l : α → List β} {i : α → ℕ} (hl : Computable l) (hi : Computable i) :
    Computable fun a ↦ (l a).getD (i a) d :=
  comp₂ (f := fun (x : List β) (n : ℕ) ↦ x.getD n d) (Primrec.list_getD d).to_comp hl hi

private lemma comp_list_map {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {l : α → List β} {f : α → β → γ} (hl : Computable l)
    (hf : Computable fun p : α × β ↦ f p.1 p.2) :
    Computable fun a ↦ (l a).map (f a) :=
  Computable.list_map hl hf

private lemma computablePred_of_iff {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (h : ∀ a, p a ↔ q a) : ComputablePred q := by
  classical
  exact ((computablePred_iff_computable_decide.1 hp).of_eq fun a ↦ by simp [h a]).computablePred

private lemma computablePred_comp {α β : Type*} [Primcodable α] [Primcodable β]
    {p : β → Prop} {f : α → β} (hp : ComputablePred p) (hf : Computable f) :
    ComputablePred fun a ↦ p (f a) := by
  classical
  exact (((computablePred_iff_computable_decide.1 hp).comp hf).of_eq fun _ ↦ rfl).computablePred

private lemma computablePred_not {α : Type*} [Primcodable α] {p : α → Prop}
    (hp : ComputablePred p) : ComputablePred fun a ↦ ¬ p a := by
  classical
  exact ((Computable.cond (computablePred_iff_computable_decide.1 hp) (Computable.const false)
    (Computable.const true)).of_eq fun a ↦ by by_cases ha : p a <;> simp [ha]).computablePred

private lemma computablePred_and {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) : ComputablePred fun a ↦ p a ∧ q a := by
  classical
  exact ((Computable.cond (computablePred_iff_computable_decide.1 hp)
    (computablePred_iff_computable_decide.1 hq) (Computable.const false)).of_eq fun a ↦ by
      by_cases ha : p a <;> by_cases hb : q a <;> simp [ha, hb]).computablePred

private lemma computablePred_or {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) : ComputablePred fun a ↦ p a ∨ q a := by
  classical
  exact ((Computable.cond (computablePred_iff_computable_decide.1 hp) (Computable.const true)
    (computablePred_iff_computable_decide.1 hq)).of_eq fun a ↦ by
      by_cases ha : p a <;> by_cases hb : q a <;> simp [ha, hb]).computablePred

private lemma computable_padExp : Computable₂ padExp :=
  (comp_list_map (f := fun (p : ℕ × List ℕ) (i : ℕ) ↦ p.2.getD i 0)
    (Primrec.list_range.to_comp.comp Computable.fst)
    (comp_getD (0 : ℕ) (Computable.snd.comp Computable.fst) Computable.snd)).of_eq fun _ ↦ rfl

private lemma computable_expZip {op : ℕ → ℕ → ℕ} (hop : Computable₂ op) :
    Computable fun p : (ℕ × List ℕ) × List ℕ ↦ expZip op p.1.1 p.1.2 p.2 :=
  (comp_list_map (f := fun (p : (ℕ × List ℕ) × List ℕ) (i : ℕ) ↦ op (p.1.2.getD i 0) (p.2.getD i 0))
    ((Primrec.list_range.to_comp.comp (Computable.fst.comp Computable.fst)).of_eq fun _ ↦ rfl)
    (comp₂ hop
      (comp_getD (0 : ℕ) (Computable.snd.comp (Computable.fst.comp Computable.fst)) Computable.snd)
      (comp_getD (0 : ℕ) (Computable.snd.comp Computable.fst) Computable.snd))).of_eq fun _ ↦ rfl

private lemma computable_max : Computable₂ (max : ℕ → ℕ → ℕ) := by
  classical
  exact (Computable.cond (computablePred_iff_computable_decide.1 Primrec.nat_le.computablePred)
    Computable.snd Computable.fst).of_eq fun p ↦ by simp [max_def]

private lemma computable_expLt :
    Computable fun p : (ℕ × List ℕ) × List ℕ ↦ expLt p.1.1 p.1.2 p.2 := by
  classical
  have hprop : ComputablePred fun p : (ℕ × List ℕ) × List ℕ ↦ expLtProp p.1.1 p.1.2 p.2 := by
    have heq : ComputablePred fun q : ((ℕ × List ℕ) × List ℕ) × ℕ ↦
        ∀ j ∈ List.range q.2, q.1.1.2.getD j 0 = q.1.2.getD j 0 :=
      ComputablePred.forall_mem_list (Primrec.list_range.to_comp.comp Computable.snd)
        (Computable.computablePred_eq
          (comp_getD (0 : ℕ)
            (Computable.snd.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)))
            Computable.snd)
          (comp_getD (0 : ℕ) (Computable.snd.comp (Computable.fst.comp Computable.fst))
            Computable.snd))
    have hlt : ComputablePred fun q : ((ℕ × List ℕ) × List ℕ) × ℕ ↦
        q.1.1.2.getD q.2 0 < q.1.2.getD q.2 0 :=
      computablePred_comp Primrec.nat_lt.computablePred
        (Computable.pair
          (comp_getD (0 : ℕ) (Computable.snd.comp (Computable.fst.comp Computable.fst))
            Computable.snd)
          (comp_getD (0 : ℕ) (Computable.snd.comp Computable.fst) Computable.snd))
    exact PaperLib.ComputablePred.exists_mem_list
      ((Primrec.list_range.to_comp.comp (Computable.fst.comp Computable.fst)).of_eq fun _ ↦ rfl)
      (computablePred_and heq hlt)
  exact (computablePred_iff_computable_decide.1 hprop).of_eq fun p ↦
    Bool.eq_iff_iff.2 (by simp [expLt, expLtProp])

private lemma computable_polyCoeff :
    Computable fun p : (ℕ × List (List ℕ × ℚ)) × List ℕ ↦ polyCoeff p.1.1 p.1.2 p.2 := by
  classical
  refine (Computable.list_sum (Computable.list_map (Computable.snd.comp Computable.fst) ?_)).of_eq
    fun _ ↦ rfl
  have heq : ComputablePred fun q : ((ℕ × List (List ℕ × ℚ)) × List ℕ) × (List ℕ × ℚ) ↦
      padExp q.1.1.1 q.2.1 = padExp q.1.1.1 q.1.2 :=
    Computable.computablePred_eq
      (comp₂ computable_padExp (Computable.fst.comp (Computable.fst.comp Computable.fst))
        (Computable.fst.comp Computable.snd))
      (comp₂ computable_padExp (Computable.fst.comp (Computable.fst.comp Computable.fst))
        (Computable.snd.comp Computable.fst))
  exact (Computable.cond (computablePred_iff_computable_decide.1 heq)
    (Computable.snd.comp Computable.snd) (Computable.const (0 : ℚ))).of_eq fun q ↦ by
      by_cases h : padExp q.1.1.1 q.2.1 = padExp q.1.1.1 q.1.2 <;> simp [h]

private lemma computablePred_polyEqZero :
    ComputablePred fun p : ℕ × List (List ℕ × ℚ) ↦ ofMonomialList p.1 p.2 = 0 :=
  computablePred_of_iff
    (ComputablePred.forall_mem_list Computable.snd
      (Computable.computablePred_eq
        (comp₃ computable_polyCoeff (Computable.fst.comp Computable.fst)
          (Computable.snd.comp Computable.fst) (Computable.fst.comp Computable.snd))
        (Computable.const (0 : ℚ))))
    fun p ↦ (ofMonomialList_eq_zero_iff p.1 p.2).symm

private lemma computable_polySub : Computable₂ polySub := by
  have hneg : Computable polyNeg :=
    Computable.list_map Computable.id
      (Computable.pair (Computable.fst.comp Computable.snd)
        (Computability.computable_rat_neg.comp (Computable.snd.comp Computable.snd)))
  exact (comp₂ Primrec.list_append.to_comp Computable.fst (hneg.comp Computable.snd)).of_eq
    fun _ ↦ rfl

private lemma computable_polyMul :
    Computable fun p : (ℕ × List (List ℕ × ℚ)) × List (List ℕ × ℚ) ↦ polyMul p.1.1 p.1.2 p.2 := by
  have hinner : Computable₂ (fun (a : (ℕ × List (List ℕ × ℚ)) × List (List ℕ × ℚ))
      (t₁ : List ℕ × ℚ) ↦ a.2.map fun t₂ ↦ (expZip (· + ·) a.1.1 t₁.1 t₂.1, t₁.2 * t₂.2)) :=
    Computable.list_map (Computable.snd.comp Computable.fst)
      (Computable.pair
        (comp₃ (computable_expZip Primrec.nat_add.to_comp)
          (Computable.fst.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)))
          (Computable.fst.comp (Computable.snd.comp Computable.fst))
          (Computable.fst.comp Computable.snd))
        (comp₂ Computability.computable_rat_mul
          (Computable.snd.comp (Computable.snd.comp Computable.fst))
          (Computable.snd.comp Computable.snd)))
  exact (Primrec.list_flatten.to_comp.comp
    (Computable.list_map (Computable.snd.comp Computable.fst) hinner)).of_eq fun _ ↦ rfl

private lemma computable_polyLinCombAt :
    Computable fun p : ((ℕ × List (List (List ℕ × ℚ))) × List (List (List ℕ × ℚ))) × ℕ ↦
      polyLinCombAt p.1.1.1 p.1.1.2 p.1.2 p.2 := by
  let P := ((ℕ × List (List (List ℕ × ℚ))) × List (List (List ℕ × ℚ))) × ℕ
  have hN : Computable fun p : P ↦ p.1.1.1 :=
    Computable.fst.comp (Computable.fst.comp Computable.fst)
  have hgs : Computable fun p : P ↦ p.1.1.2 :=
    Computable.snd.comp (Computable.fst.comp Computable.fst)
  have hcs : Computable fun p : P ↦ p.1.2 := Computable.snd.comp Computable.fst
  have hoff : Computable fun p : P ↦ p.2 := Computable.snd
  exact (Primrec.list_flatten.to_comp.comp
    (comp_list_map
      (f := fun (p : P) (i : ℕ) ↦ polyMul p.1.1.1 (p.1.2.getD (p.2 + i) []) (p.1.1.2.getD i []))
      (Primrec.list_range.to_comp.comp (Primrec.list_length.to_comp.comp hgs))
      (comp₃ computable_polyMul (hN.comp Computable.fst)
        (comp_getD ([] : List (List ℕ × ℚ)) (hcs.comp Computable.fst)
          (comp₂ Primrec.nat_add.to_comp (hoff.comp Computable.fst) Computable.snd))
        (comp_getD ([] : List (List ℕ × ℚ)) (hgs.comp Computable.fst) Computable.snd)))).of_eq
    fun _ ↦ rfl

private lemma computable_polyLeadExp : Computable₂ polyLeadExp := by
  classical
  have hop : Computable₂ fun (x : ℕ × List ℕ) (acc : List ℕ) ↦
      cond (expLt x.1 acc x.2) x.2 acc :=
    Computable.cond
      (comp₃ computable_expLt (Computable.fst.comp Computable.fst) Computable.snd
        (Computable.snd.comp Computable.fst))
      (Computable.snd.comp Computable.fst) Computable.snd
  have hmap : Computable fun p : ℕ × List (List ℕ × ℚ) ↦
      p.2.map fun t ↦ (p.1, if polyCoeff p.1 p.2 t.1 = 0 then [] else padExp p.1 t.1) := by
    refine Computable.list_map Computable.snd
      (Computable.pair (Computable.fst.comp Computable.fst) ?_)
    have hc0 : ComputablePred fun q : (ℕ × List (List ℕ × ℚ)) × (List ℕ × ℚ) ↦
        polyCoeff q.1.1 q.1.2 q.2.1 = 0 :=
      Computable.computablePred_eq
        (comp₃ computable_polyCoeff (Computable.fst.comp Computable.fst)
          (Computable.snd.comp Computable.fst) (Computable.fst.comp Computable.snd))
        (Computable.const (0 : ℚ))
    exact (Computable.cond (computablePred_iff_computable_decide.1 hc0)
      (Computable.const ([] : List ℕ))
      (comp₂ computable_padExp (Computable.fst.comp Computable.fst)
        (Computable.fst.comp Computable.snd))).of_eq fun q ↦ by
          by_cases h : polyCoeff q.1.1 q.1.2 q.2.1 = 0 <;> simp [h]
  exact ((Computable.list_foldr hop ([] : List ℕ)).comp hmap).of_eq fun _ ↦ rfl

private lemma computable_polySPoly :
    Computable fun p : (ℕ × List (List ℕ × ℚ)) × List (List ℕ × ℚ) ↦
      polySPoly p.1.1 p.1.2 p.2 := by
  let P := (ℕ × List (List ℕ × ℚ)) × List (List ℕ × ℚ)
  have hN : Computable fun p : P ↦ p.1.1 := Computable.fst.comp Computable.fst
  have hf : Computable fun p : P ↦ p.1.2 := Computable.snd.comp Computable.fst
  have hg : Computable fun p : P ↦ p.2 := Computable.snd
  have ha := comp₂ computable_polyLeadExp hN hf
  have hb := comp₂ computable_polyLeadExp hN hg
  have hl := comp₃ (computable_expZip computable_max) hN ha hb
  have ht1 := comp₂ Primrec.list_cons.to_comp
    (Computable.pair (comp₃ (computable_expZip Primrec.nat_sub.to_comp) hN hl ha)
      (comp₃ computable_polyCoeff hN hg hb)) (Computable.const [])
  have ht2 := comp₂ Primrec.list_cons.to_comp
    (Computable.pair (comp₃ (computable_expZip Primrec.nat_sub.to_comp) hN hl hb)
      (comp₃ computable_polyCoeff hN hf ha)) (Computable.const [])
  exact (comp₂ computable_polySub
    (comp₃ computable_polyMul hN ht1 hf) (comp₃ computable_polyMul hN ht2 hg)).of_eq fun _ ↦ rfl

private lemma computablePred_linCombEq {α : Type*} [Primcodable α]
    {N : α → ℕ} {lhs : α → List (List ℕ × ℚ)}
    {gs cs : α → List (List (List ℕ × ℚ))} {off : α → ℕ}
    (hN : Computable N) (hlhs : Computable lhs) (hgs : Computable gs)
    (hcs : Computable cs) (hoff : Computable off) :
    ComputablePred fun a ↦ ofMonomialList (N a) (lhs a) =
      ∑ i ∈ Finset.range (gs a).length,
        ofMonomialList (N a) ((cs a).getD (off a + i) []) *
          ofMonomialList (N a) ((gs a).getD i []) :=
  computablePred_of_iff
    (computablePred_comp computablePred_polyEqZero
      (hN.pair (comp₂ computable_polySub hlhs (comp₄ computable_polyLinCombAt hN hgs hcs hoff))))
    fun a ↦ by rw [ofMonomialList_polySub, ofMonomialList_polyLinCombAt, sub_eq_zero]

/-- Checking whether a flattened certificate `(H, P, Q, R)` satisfies `IsGroebnerCert N G`
is a computable predicate. -/
theorem computablePred_isGroebnerCert :
    ComputablePred fun x : (ℕ × List (List (List ℕ × ℚ))) ×
      (List (List (List ℕ × ℚ)) × List (List (List ℕ × ℚ)) ×
        List (List (List ℕ × ℚ)) × List (List (List ℕ × ℚ))) ↦
      IsGroebnerCert x.1.1 x.1.2 x.2 := by
  let X := (ℕ × List (List (List ℕ × ℚ))) ×
    (List (List (List ℕ × ℚ)) × List (List (List ℕ × ℚ)) ×
      List (List (List ℕ × ℚ)) × List (List (List ℕ × ℚ)))
  have hN : Computable fun x : X ↦ x.1.1 := Computable.fst.comp Computable.fst
  have hG : Computable fun x : X ↦ x.1.2 := Computable.snd.comp Computable.fst
  have hH : Computable fun x : X ↦ x.2.1 := Computable.fst.comp Computable.snd
  have hP : Computable fun x : X ↦ x.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hQ : Computable fun x : X ↦ x.2.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hR : Computable fun x : X ↦ x.2.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have h1 : ComputablePred fun x : X ↦ ∀ h ∈ x.2.1, ofMonomialList x.1.1 h ≠ 0 :=
    ComputablePred.forall_mem_list hH
      (computablePred_not (computablePred_comp computablePred_polyEqZero
        (Computable.pair (hN.comp Computable.fst) Computable.snd)))
  have h2 := ComputablePred.forall_mem_list
    (Primrec.list_range.to_comp.comp (Primrec.list_length.to_comp.comp hH))
    (computablePred_linCombEq (hN.comp Computable.fst)
      (comp_getD ([] : List (List ℕ × ℚ)) (hH.comp Computable.fst) Computable.snd)
      (hG.comp Computable.fst) (hP.comp Computable.fst)
      (comp₂ Primrec.nat_mul.to_comp Computable.snd
        (Primrec.list_length.to_comp.comp (hG.comp Computable.fst))))
  have h3 := ComputablePred.forall_mem_list
    (Primrec.list_range.to_comp.comp (Primrec.list_length.to_comp.comp hG))
    (computablePred_linCombEq (hN.comp Computable.fst)
      (comp_getD ([] : List (List ℕ × ℚ)) (hG.comp Computable.fst) Computable.snd)
      (hH.comp Computable.fst) (hQ.comp Computable.fst)
      (comp₂ Primrec.nat_mul.to_comp Computable.snd
        (Primrec.list_length.to_comp.comp (hH.comp Computable.fst))))
  have h4 : ComputablePred fun x : X ↦
      ∀ a ∈ List.range x.2.1.length, ∀ b ∈ List.range x.2.1.length,
        let s := MonomialOrder.lex.sPolynomial
          (ofMonomialList x.1.1 (x.2.1.getD a [])) (ofMonomialList x.1.1 (x.2.1.getD b []))
        let off := (a * x.2.1.length + b) * x.2.1.length
        s = ∑ j ∈ Finset.range x.2.1.length,
              ofMonomialList x.1.1 (x.2.2.2.2.getD (off + j) []) *
                ofMonomialList x.1.1 (x.2.1.getD j []) ∧
        ∀ j ∈ List.range x.2.1.length, ofMonomialList x.1.1 (x.2.2.2.2.getD (off + j) []) ≠ 0 →
          s ≠ 0 ∧ MonomialOrder.lex.degree (ofMonomialList x.1.1 (x.2.1.getD j [])) +
            MonomialOrder.lex.degree (ofMonomialList x.1.1 (x.2.2.2.2.getD (off + j) []))
            ≼[MonomialOrder.lex] MonomialOrder.lex.degree s := by
    let Z := (X × ℕ) × ℕ
    have hzN : Computable fun z : Z ↦ z.1.1.1.1 := hN.comp (Computable.fst.comp Computable.fst)
    have hzH : Computable fun z : Z ↦ z.1.1.2.1 := hH.comp (Computable.fst.comp Computable.fst)
    have hzR : Computable fun z : Z ↦ z.1.1.2.2.2.2 := hR.comp (Computable.fst.comp Computable.fst)
    have hza : Computable fun z : Z ↦ z.1.2 := Computable.snd.comp Computable.fst
    have hzb : Computable fun z : Z ↦ z.2 := Computable.snd
    have hzLen : Computable fun z : Z ↦ z.1.1.2.1.length := Primrec.list_length.to_comp.comp hzH
    have hzOff : Computable fun z : Z ↦ (z.1.2 * z.1.1.2.1.length + z.2) * z.1.1.2.1.length :=
      comp₂ Primrec.nat_mul.to_comp
        (comp₂ Primrec.nat_add.to_comp (comp₂ Primrec.nat_mul.to_comp hza hzLen) hzb) hzLen
    have hzS : Computable fun z : Z ↦
        polySPoly z.1.1.1.1 (z.1.1.2.1.getD z.1.2 []) (z.1.1.2.1.getD z.2 []) :=
      comp₃ computable_polySPoly hzN
        (comp_getD ([] : List (List ℕ × ℚ)) hzH hza)
        (comp_getD ([] : List (List ℕ × ℚ)) hzH hzb)
    have h4a := computablePred_of_iff (computablePred_linCombEq hzN hzS hzH hzR hzOff)
      fun z ↦ by rw [ofMonomialList_polySPoly]
    have hwN : Computable fun w : Z × ℕ ↦ w.1.1.1.1.1 := hzN.comp Computable.fst
    have hwHj : Computable fun w : Z × ℕ ↦ w.1.1.1.2.1.getD w.2 [] :=
      comp_getD ([] : List (List ℕ × ℚ)) (hzH.comp Computable.fst) Computable.snd
    have hwRj : Computable fun w : Z × ℕ ↦
        w.1.1.1.2.2.2.2.getD
          ((w.1.1.2 * w.1.1.1.2.1.length + w.1.2) * w.1.1.1.2.1.length + w.2) [] :=
      comp_getD ([] : List (List ℕ × ℚ)) (hzR.comp Computable.fst)
        (comp₂ Primrec.nat_add.to_comp (hzOff.comp Computable.fst) Computable.snd)
    have hwS : Computable fun w : Z × ℕ ↦
        polySPoly w.1.1.1.1.1 (w.1.1.1.2.1.getD w.1.1.2 []) (w.1.1.1.2.1.getD w.1.2 []) :=
      hzS.comp Computable.fst
    have hprem := computablePred_comp computablePred_polyEqZero (Computable.pair hwN hwRj)
    have hsnz := computablePred_of_iff
      (computablePred_not (computablePred_comp computablePred_polyEqZero
        (Computable.pair hwN hwS)))
      fun w ↦ by rw [ofMonomialList_polySPoly]
    have hdeg := computablePred_of_iff
      (Computable.computablePred_eq
        (comp₃ computable_expLt hwN (comp₂ computable_polyLeadExp hwN hwS)
          (comp₃ (computable_expZip Primrec.nat_add.to_comp) hwN
            (comp₂ computable_polyLeadExp hwN hwHj) (comp₂ computable_polyLeadExp hwN hwRj)))
        (Computable.const false))
      fun w ↦ by
        rw [expLe_iff, ofExp_expZip_add, ofExp_polyLeadExp_eq_degree,
          ofExp_polyLeadExp_eq_degree, ofExp_polyLeadExp_eq_degree, ofMonomialList_polySPoly]
    have h4b_inner : ComputablePred fun w : Z × ℕ ↦
        ofMonomialList w.1.1.1.1.1
            (w.1.1.1.2.2.2.2.getD
              ((w.1.1.2 * w.1.1.1.2.1.length + w.1.2) * w.1.1.1.2.1.length + w.2) []) ≠ 0 →
          MonomialOrder.lex.sPolynomial
            (ofMonomialList w.1.1.1.1.1 (w.1.1.1.2.1.getD w.1.1.2 []))
            (ofMonomialList w.1.1.1.1.1 (w.1.1.1.2.1.getD w.1.2 [])) ≠ 0 ∧
          MonomialOrder.lex.degree (ofMonomialList w.1.1.1.1.1 (w.1.1.1.2.1.getD w.2 [])) +
            MonomialOrder.lex.degree
              (ofMonomialList w.1.1.1.1.1
                (w.1.1.1.2.2.2.2.getD
                  ((w.1.1.2 * w.1.1.1.2.1.length + w.1.2) * w.1.1.1.2.1.length + w.2) []))
            ≼[MonomialOrder.lex]
          MonomialOrder.lex.degree
            (MonomialOrder.lex.sPolynomial
              (ofMonomialList w.1.1.1.1.1 (w.1.1.1.2.1.getD w.1.1.2 []))
              (ofMonomialList w.1.1.1.1.1 (w.1.1.1.2.1.getD w.1.2 []))) :=
      computablePred_of_iff (computablePred_or hprem (computablePred_and hsnz hdeg))
        fun w ↦ by simp [imp_iff_not_or]
    have h4b := ComputablePred.forall_mem_list (Primrec.list_range.to_comp.comp hzLen) h4b_inner
    exact computablePred_of_iff
      (ComputablePred.forall_mem_list
        (Primrec.list_range.to_comp.comp (Primrec.list_length.to_comp.comp hH))
        (ComputablePred.forall_mem_list
          (Primrec.list_range.to_comp.comp
            (Primrec.list_length.to_comp.comp (hH.comp Computable.fst)))
          (computablePred_and h4a h4b)))
      fun _ ↦ Iff.rfl
  exact computablePred_of_iff
    (computablePred_and h1 (computablePred_and h2 (computablePred_and h3 h4)))
    fun x ↦ (isGroebnerCert_def x.1.1 x.1.2 x.2).symm

private noncomputable def groebnerSearchStep (x : ℕ × List (List (List ℕ × ℚ))) (n : ℕ) :
    Option (List (List (List ℕ × ℚ)) × List (List (List ℕ × ℚ)) ×
      List (List (List ℕ × ℚ)) × List (List (List ℕ × ℚ))) := by
  classical
  let CertT := List (List (List ℕ × ℚ)) × List (List (List ℕ × ℚ)) ×
    List (List (List ℕ × ℚ)) × List (List (List ℕ × ℚ))
  exact (@Encodable.decode CertT Primcodable.toEncodable n).bind fun cert ↦
    bif decide (IsGroebnerCert x.1 x.2 cert) then some cert else Option.none

private lemma groebnerSearch_dom (x : ℕ × List (List (List ℕ × ℚ))) :
    (Nat.rfindOpt (groebnerSearchStep x)).Dom := by
  classical
  let CertT := List (List (List ℕ × ℚ)) × List (List (List ℕ × ℚ)) ×
    List (List (List ℕ × ℚ)) × List (List (List ℕ × ℚ))
  rw [Nat.rfindOpt_dom]
  obtain ⟨cert, hcert⟩ := exists_isGroebnerCert x.1 x.2
  refine ⟨@Encodable.encode CertT Primcodable.toEncodable cert, cert, ?_⟩
  rw [Option.mem_def, groebnerSearchStep,
    @Encodable.encodek CertT Primcodable.toEncodable cert, Option.bind_some,
    decide_eq_true hcert, Bool.cond_true]

/-- Total computable function returning a `MonomialOrder.lex`-Gröbner basis (in monomial-list
representation) for the ideal generated by `G` in `ℚ[X₀, ..., X_{N-1}]`. -/
noncomputable def computeGroebnerBasis (x : ℕ × List (List (List ℕ × ℚ))) :
    List (List (List ℕ × ℚ)) :=
  ((Nat.rfindOpt (groebnerSearchStep x)).get (groebnerSearch_dom x)).1

/-- The output of `computeGroebnerBasis (N, G)` is always a `MonomialOrder.lex`-Gröbner basis of
`Ideal.span (ofMonomialList N '' G)`. -/
theorem isGroebnerBasis_computeGroebnerBasis (N : ℕ) (G : List (List (List ℕ × ℚ))) :
    MonomialOrder.lex.IsGroebnerBasis
      (ofMonomialList N '' {h | h ∈ computeGroebnerBasis (N, G)})
      (Ideal.span (ofMonomialList N '' {g | g ∈ G})) := by
  classical
  obtain ⟨n, hn⟩ := Nat.rfindOpt_spec (Part.get_mem (groebnerSearch_dom (N, G)))
  rw [Option.mem_def, groebnerSearchStep, Option.bind_eq_some_iff] at hn
  obtain ⟨cert, _, hcert⟩ := hn
  by_cases hc : IsGroebnerCert N G cert
  · simp only [decide_eq_true hc, Bool.cond_true, Option.some.injEq] at hcert
    have hfirst : ((Nat.rfindOpt (groebnerSearchStep (N, G))).get
        (groebnerSearch_dom (N, G))).1 = cert.1 := by
      rw [hcert]
    rw [computeGroebnerBasis, hfirst]
    exact isGroebnerBasis_of_isGroebnerCert hc
  · simp [hc] at hcert

/-- `MvPolynomial.computeGroebnerBasis` is computable on `ℕ × List (List (List ℕ × ℚ))`. -/
theorem computable_computeGroebnerBasis : Computable computeGroebnerBasis := by
  classical
  let CertT := List (List (List ℕ × ℚ)) × List (List (List ℕ × ℚ)) ×
    List (List (List ℕ × ℚ)) × List (List (List ℕ × ℚ))
  have hQ : ComputablePred fun p : ((ℕ × List (List (List ℕ × ℚ))) × ℕ) × CertT ↦
      IsGroebnerCert p.1.1.1 p.1.1.2 p.2 :=
    computablePred_comp computablePred_isGroebnerCert
      ((Computable.fst.comp Computable.fst).pair Computable.snd)
  have hcheck : Computable₂ fun (p : (ℕ × List (List (List ℕ × ℚ))) × ℕ) (cert : CertT) ↦
      bif decide (IsGroebnerCert p.1.1 p.1.2 cert) then some cert else Option.none :=
    Computable₂.mk <| Computable.cond hQ.decide
      (Computable.option_some.comp Computable.snd) (Computable.const Option.none)
  have hstep : Computable₂ groebnerSearchStep := Computable₂.mk <|
    (Computable.option_bind (Computable.decode (α := CertT).comp Computable.snd)
      hcheck).of_eq fun _ ↦ rfl
  have hcomp_cert : Computable fun x ↦
      (Nat.rfindOpt (groebnerSearchStep x)).get (groebnerSearch_dom x) :=
    (Partrec.rfindOpt hstep).of_eq_tot fun x ↦ Part.get_mem (groebnerSearch_dom x)
  exact Computable.fst.comp hcomp_cert

end GroebnerCert

end MvPolynomial
