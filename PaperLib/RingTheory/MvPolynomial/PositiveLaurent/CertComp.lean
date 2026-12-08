module

public import PaperLib.RingTheory.MvPolynomial.PositiveLaurent.PolyComp
public import PaperLib.RingTheory.MvPolynomial.PositiveLaurent.InitialCert

import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Computable Verification of Buchberger and Affine Motzkin Certificates

This module defines certificate data encodings (`GBWitness`, `FanCell`, `MotzkinWitness`,
`CellChoice`, `E0Step`, `TraceEntry`) and provides computable list-based predicates bridging
algebraic Buchberger and affine Motzkin certificates to `Computable` and `ComputablePred` over
plain `Primcodable` list/tuple encodings:

- `computable_signCode` and the zero-weight lex bridge for `IsZeroRemList` and `IsGBCert`,
- `isZeroRemP` and `isGBCertP` (finite Buchberger Gröbner basis certificates),
- `ofHyperplane`, `toHyperplane`, and `isAffineMotzkinP` (rational affine Motzkin infeasibility
  certificates).
-/

public section

open scoped MonomialOrder Matrix

namespace PaperLib

/-! ### 1. Certificate Data Abbreviations, `signCode`, and Zero-Weight Lex Bridge -/

section CertData

/-- Explicit finite Buchberger Gröbner basis witness `(B, qSB, qBS, qSpoly)`. -/
abbrev GBWitness :=
  List RatPoly × List (List RatPoly) × List (List RatPoly) × List (List (List RatPoly))

/-- One Gröbner-fan cell `(W, gb)` consisting of a natural weight vector and a GB witness. -/
abbrev FanCell := List ℕ × GBWitness

/-- Rational affine Motzkin witness `(u, y, y0)`. -/
abbrev MotzkinWitness := List ℚ × List ℚ × ℚ

/-- Per-sign-vector choice: either an affine Motzkin infeasibility witness, or a pair
`(ℓ, subIdx)` indexing a Gröbner-fan cell and an earlier trace entry. -/
abbrev CellChoice := Sum MotzkinWitness (ℕ × ℕ)

/-- Local witness data for an `e₀`-direction reduction step
`(A, B_inv, D, gb_sat, S_sat, fan, H, choices)`. -/
abbrev E0Step :=
  IntMat × IntMat × ℕ × GBWitness × List RatPoly × List FanCell ×
    List IntHyperplane × List CellChoice

/-- Bottom-up refutation trace entry `(((k, n), G), Sum.inl (p, q) | Sum.inr step)`. -/
abbrev TraceEntry := ((ℕ × ℕ) × List RatTuple) × Sum (ℚ × ℚ) E0Step

theorem computable_pow3 : Computable fun n : ℕ ↦ 3 ^ n := by
  have hfold : Computable fun L : List ℕ ↦ L.foldr (fun _ acc ↦ 3 * acc) 1 :=
    Computable.list_foldr (Computable.mul (Computable.const 3) Computable.snd).to₂ 1
  have hcomp : Computable fun n : ℕ ↦ (List.range n).foldr (fun _ acc ↦ 3 * acc) 1 :=
    hfold.comp (computable_list_range Computable.id)
  refine hcomp.of_eq fun n ↦ ?_
  have hlen : ∀ l : List ℕ, l.foldr (fun _ acc ↦ 3 * acc) 1 = 3 ^ l.length := by
    intro l
    induction l with
    | nil => simp
    | cons _ xs ih => simp [ih, pow_succ']
  rw [hlen, List.length_range]

theorem computable_signCode : Computable₂ signCode := by
  have hpow : Computable fun p : ℕ × ℕ ↦ 3 ^ p.2 := computable_pow3.comp Computable.snd
  have hdiv : Computable fun p : ℕ × ℕ ↦ p.1 / 3 ^ p.2 := computable_nat_div Computable.fst hpow
  exact (computable_nat_mod hdiv (Computable.const 3)).of_eq fun p ↦ (signCode_def p.1 p.2).symm

@[simp]
theorem ofWeightList_nil (m : ℕ) : ofWeightList m [] = fun _ ↦ 0 := by
  funext i; simp [ofWeightList_apply]

theorem weightRefinement_nil_le_iff {m : ℕ} (α β : Fin m →₀ ℕ) :
    α ≼[MonomialOrder.lex.weightRefinement (ofWeightList m [])] β ↔
      α ≼[MonomialOrder.lex] β := by
  have h0 : ∀ γ : Fin m →₀ ℕ, Finsupp.weight (ofWeightList m []) γ = 0 := fun γ ↦ by
    rw [ofWeightList_nil, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  constructor
  · intro hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact le_of_lt ((MonomialOrder.lex.weightRefinement_lt_iff_of_weight_eq
        (ofWeightList m []) (by rw [h0, h0])).mp hlt)
    · rw [(MonomialOrder.lex.weightRefinement (ofWeightList m [])).toSyn.injective heq]
  · intro hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact le_of_lt ((MonomialOrder.lex.weightRefinement_lt_iff_of_weight_eq
        (ofWeightList m []) (by rw [h0, h0])).mpr hlt)
    · rw [MonomialOrder.lex.toSyn.injective heq]

theorem degree_weightRefinement_nil {m : ℕ} (p : MvPolynomial (Fin m) ℚ) :
    (MonomialOrder.lex.weightRefinement (ofWeightList m [])).degree p =
      MonomialOrder.lex.degree p := by
  let m0 := MonomialOrder.lex.weightRefinement (ofWeightList m [])
  by_cases hp : p = 0
  · subst hp; simp
  · refine MonomialOrder.lex.toSyn.injective (le_antisymm ?_ ?_)
    · exact MonomialOrder.lex.le_degree (m0.degree_mem_support hp)
    · exact (weightRefinement_nil_le_iff _ _).mp
        (m0.le_degree (MonomialOrder.lex.degree_mem_support hp))

theorem sPolynomial_weightRefinement_nil {m : ℕ} (f g : MvPolynomial (Fin m) ℚ) :
    (MonomialOrder.lex.weightRefinement (ofWeightList m [])).sPolynomial f g =
      MonomialOrder.lex.sPolynomial f g := by
  simp only [MonomialOrder.sPolynomial, MonomialOrder.leadingCoeff, degree_weightRefinement_nil]

theorem isZeroRemList_weightRefinement_nil_iff {m : ℕ}
    (f : MvPolynomial (Fin m) ℚ) (B q : List (MvPolynomial (Fin m) ℚ)) :
    IsZeroRemList (MonomialOrder.lex.weightRefinement (ofWeightList m [])) f B q ↔
      IsZeroRemList MonomialOrder.lex f B q := by
  simp only [isZeroRemList_def, degree_weightRefinement_nil, weightRefinement_nil_le_iff]

theorem isGBCert_weightRefinement_nil_iff {m : ℕ}
    (S B : List (MvPolynomial (Fin m) ℚ)) :
    IsGBCert (MonomialOrder.lex.weightRefinement (ofWeightList m [])) S B ↔
      IsGBCert MonomialOrder.lex S B := by
  simp only [isGBCert_def, sPolynomial_weightRefinement_nil,
    isZeroRemList_weightRefinement_nil_iff]

end CertData

/-! ### 2. Computable Buchberger and Gröbner Basis Certificate Checker -/

section GBCertComp

/-- Computable `0`-remainder certificate check for `f` divided by `B` with quotients `q` under
weighted lex order `W`. -/
def isZeroRemP (m : ℕ) (W : List ℕ) (f : RatPoly) (B q : List RatPoly) : Prop :=
  q.length = B.length ∧
  polyEqP m f (polyLinComb m q B) ∧
  ∀ j < B.length,
    ∀ tB ∈ B.getD j [], evalCoeff m (B.getD j []) tB.1 ≠ 0 →
    ∀ tq ∈ q.getD j [], evalCoeff m (q.getD j []) tq.1 ≠ 0 →
      ¬ polyZeroP m f ∧ wtLexLeP m W (addExp m tB.1 tq.1) (polyDegList m W f)

theorem isZeroRemP_iff (m : ℕ) (W : List ℕ) (f : RatPoly) (B q : List RatPoly) :
    isZeroRemP m W f B q ↔
      IsZeroRemList (MonomialOrder.lex.weightRefinement (ofWeightList m W))
        (MvPolynomial.ofMonomialList m f)
        (B.map (MvPolynomial.ofMonomialList m))
        (q.map (MvPolynomial.ofMonomialList m)) := by
  let m_W := MonomialOrder.lex.weightRefinement (ofWeightList m W)
  rw [isZeroRemP, isZeroRemList_def, polyEqP_iff, ofMonomialList_polyLinComb]
  simp only [List.length_map]
  have hsum_eq :
      (∑ i : Fin B.length,
        MvPolynomial.ofMonomialList m (q.getD i.val []) *
          MvPolynomial.ofMonomialList m (B.get i)) =
      ∑ j : Fin (B.map (MvPolynomial.ofMonomialList m)).length,
        (q.map (MvPolynomial.ofMonomialList m)).getD j.val 0 *
          (B.map (MvPolynomial.ofMonomialList m)).get j := by
    refine Fintype.sum_equiv (finCongr (List.length_map _).symm) _ _ fun j ↦ ?_
    simp only [finCongr_apply, Fin.val_cast, List.get_eq_getElem, List.getElem_map]
    congr 1
    by_cases hjq : j.val < q.length
    · simp [List.getD_eq_getElem?_getD, hjq]
    · simp [List.getD_eq_getElem?_getD, hjq, MvPolynomial.ofMonomialList_nil]
  rw [hsum_eq]
  constructor
  · rintro ⟨hlen, hfeq, hdeg⟩
    refine ⟨hlen, hfeq, fun j α hα β hβ ↦ ?_⟩
    have hjB : j.val < B.length := by simpa using j.isLt
    have hjq : j.val < q.length := hlen ▸ hjB
    have hBj_eq : (B.map (MvPolynomial.ofMonomialList m)).get j =
        MvPolynomial.ofMonomialList m (B.getD j.val []) := by
      simp [List.get_eq_getElem, List.getD_eq_getElem?_getD, hjB]
    have hqj_eq : (q.map (MvPolynomial.ofMonomialList m)).getD j.val 0 =
        MvPolynomial.ofMonomialList m (q.getD j.val []) := by
      simp [List.getD_eq_getElem?_getD, hjq]
    rw [hBj_eq] at hα
    rw [hqj_eq] at hβ
    obtain ⟨tB, htB_mem, htB_eq⟩ := mem_support_ofMonomialList_exists_mem m _ hα
    obtain ⟨tq, htq_mem, htq_eq⟩ := mem_support_ofMonomialList_exists_mem m _ hβ
    have htB_ne : evalCoeff m (B.getD j.val []) tB.1 ≠ 0 := by
      rw [evalCoeff_eq_coeff, htB_eq]; exact MvPolynomial.mem_support_iff.mp hα
    have htq_ne : evalCoeff m (q.getD j.val []) tq.1 ≠ 0 := by
      rw [evalCoeff_eq_coeff, htq_eq]; exact MvPolynomial.mem_support_iff.mp hβ
    obtain ⟨hfne, hle⟩ := hdeg j.val hjB tB htB_mem htB_ne tq htq_mem htq_ne
    rw [polyZeroP_iff] at hfne
    rw [wtLexLeP_iff, ofExpList_addExp, ofExpList_polyDegList, htB_eq, htq_eq] at hle
    exact ⟨hfne, hle⟩
  · rintro ⟨hlen, hfeq, hdeg⟩
    refine ⟨hlen, hfeq, fun j hjB tB htB_mem htB_ne tq htq_mem htq_ne ↦ ?_⟩
    have hjq : j < q.length := hlen ▸ hjB
    let j' : Fin (B.map (MvPolynomial.ofMonomialList m)).length := ⟨j, by simpa using hjB⟩
    have hBj_eq : (B.map (MvPolynomial.ofMonomialList m)).get j' =
        MvPolynomial.ofMonomialList m (B.getD j []) := by
      simp [j', List.get_eq_getElem, List.getD_eq_getElem?_getD, hjB]
    have hqj_eq : (q.map (MvPolynomial.ofMonomialList m)).getD j'.val 0 =
        MvPolynomial.ofMonomialList m (q.getD j []) := by
      simp [j', List.getD_eq_getElem?_getD, hjq]
    have hα : ofExpList m tB.1 ∈ ((B.map (MvPolynomial.ofMonomialList m)).get j').support := by
      rw [hBj_eq, MvPolynomial.mem_support_iff, ← evalCoeff_eq_coeff]; exact htB_ne
    have hβ : ofExpList m tq.1 ∈
        ((q.map (MvPolynomial.ofMonomialList m)).getD j'.val 0).support := by
      rw [hqj_eq, MvPolynomial.mem_support_iff, ← evalCoeff_eq_coeff]; exact htq_ne
    obtain ⟨hfne, hle⟩ := hdeg j' _ hα _ hβ
    rw [polyZeroP_iff, wtLexLeP_iff, ofExpList_addExp, ofExpList_polyDegList]
    exact ⟨hfne, hle⟩

theorem computablePred_isZeroRemP :
    ComputablePred fun p : ((ℕ × List ℕ) × RatPoly) × List RatPoly × List RatPoly ↦
      isZeroRemP p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2 := by
  let α := ((ℕ × List ℕ) × RatPoly) × List RatPoly × List RatPoly
  have hlen : ComputablePred fun p : α ↦ p.2.2.length = p.2.1.length :=
    Computable.computablePred_eq
      (computable_list_length (Computable.snd.comp Computable.snd))
      (computable_list_length (Computable.fst.comp Computable.snd))
  have hlin : Computable fun p : α ↦ polyLinComb p.1.1.1 p.2.2 p.2.1 :=
    computable_comp_of_eq computable_polyLinComb
      (Computable.pair (Computable.fst.comp (Computable.fst.comp Computable.fst))
        (Computable.pair (Computable.snd.comp Computable.snd)
          (Computable.fst.comp Computable.snd)))
  have heq : ComputablePred fun p : α ↦ polyEqP p.1.1.1 p.1.2 (polyLinComb p.1.1.1 p.2.2 p.2.1) :=
    computablePred_comp_of_eq computablePred_polyEqP
      (Computable.pair (Computable.fst.comp (Computable.fst.comp Computable.fst))
        (Computable.pair (Computable.snd.comp Computable.fst) hlin))
  have hinner : ComputablePred fun q : α × ℕ ↦
      ∀ tB ∈ q.1.2.1.getD q.2 [], evalCoeff q.1.1.1.1 (q.1.2.1.getD q.2 []) tB.1 ≠ 0 →
      ∀ tq ∈ q.1.2.2.getD q.2 [], evalCoeff q.1.1.1.1 (q.1.2.2.getD q.2 []) tq.1 ≠ 0 →
        ¬ polyZeroP q.1.1.1.1 q.1.1.2 ∧
          wtLexLeP q.1.1.1.1 q.1.1.1.2 (addExp q.1.1.1.1 tB.1 tq.1)
            (polyDegList q.1.1.1.1 q.1.1.1.2 q.1.1.2) := by
    let β := α × ℕ
    have hBj : Computable fun q : β ↦ q.1.2.1.getD q.2 [] :=
      computable_list_getD (Computable.fst.comp (Computable.snd.comp Computable.fst))
        Computable.snd (Computable.const [])
    have hqj : Computable fun q : β ↦ q.1.2.2.getD q.2 [] :=
      computable_list_getD (Computable.snd.comp (Computable.snd.comp Computable.fst))
        Computable.snd (Computable.const [])
    let γ := β × (List ℕ × ℚ)
    have hBj' : Computable fun r : γ ↦ r.1.1.2.1.getD r.1.2 [] :=
      computable_comp_of_eq hBj Computable.fst
    have hqj' : Computable fun r : γ ↦ r.1.1.2.2.getD r.1.2 [] :=
      computable_comp_of_eq hqj Computable.fst
    have hevB : Computable fun r : γ ↦ evalCoeff r.1.1.1.1.1 (r.1.1.2.1.getD r.1.2 []) r.2.1 :=
      computable_comp_of_eq computable_evalCoeff
        (Computable.pair
          (Computable.fst.comp (Computable.fst.comp (Computable.fst.comp
            (Computable.fst.comp Computable.fst))))
          (Computable.pair hBj' (Computable.fst.comp Computable.snd)))
    have hBne : ComputablePred fun r : γ ↦
        evalCoeff r.1.1.1.1.1 (r.1.1.2.1.getD r.1.2 []) r.2.1 ≠ 0 :=
      (Computable.computablePred_eq hevB (Computable.const (0 : ℚ))).not
    let δ := γ × (List ℕ × ℚ)
    have hmδ : Computable fun s : δ ↦ s.1.1.1.1.1.1 :=
      Computable.fst.comp (Computable.fst.comp (Computable.fst.comp
        (Computable.fst.comp (Computable.fst.comp Computable.fst))))
    have hmWδ : Computable fun s : δ ↦ s.1.1.1.1.1 :=
      Computable.fst.comp (Computable.fst.comp (Computable.fst.comp
        (Computable.fst.comp Computable.fst)))
    have hfδ : Computable fun s : δ ↦ s.1.1.1.1.2 :=
      Computable.snd.comp (Computable.fst.comp (Computable.fst.comp
        (Computable.fst.comp Computable.fst)))
    have hevq : Computable fun s : δ ↦
        evalCoeff s.1.1.1.1.1.1 (s.1.1.1.2.2.getD s.1.1.2 []) s.2.1 :=
      computable_comp_of_eq computable_evalCoeff
        (Computable.pair hmδ
          (Computable.pair (computable_comp_of_eq hqj' Computable.fst)
            (Computable.fst.comp Computable.snd)))
    have hqne : ComputablePred fun s : δ ↦
        evalCoeff s.1.1.1.1.1.1 (s.1.1.1.2.2.getD s.1.1.2 []) s.2.1 ≠ 0 :=
      (Computable.computablePred_eq hevq (Computable.const (0 : ℚ))).not
    have hfne : ComputablePred fun s : δ ↦ ¬ polyZeroP s.1.1.1.1.1.1 s.1.1.1.1.2 :=
      (computablePred_comp_of_eq computablePred_polyZeroP (Computable.pair hmδ hfδ)).not
    have hadd : Computable fun s : δ ↦ addExp s.1.1.1.1.1.1 s.1.2.1 s.2.1 :=
      computable_comp_of_eq computable_addExp
        (Computable.pair hmδ
          (Computable.pair (Computable.fst.comp (Computable.snd.comp Computable.fst))
            (Computable.fst.comp Computable.snd)))
    have hdegf : Computable fun s : δ ↦ polyDegList s.1.1.1.1.1.1 s.1.1.1.1.1.2 s.1.1.1.1.2 :=
      computable_comp_of_eq computable_polyDegList (Computable.pair hmWδ hfδ)
    have hle : ComputablePred fun s : δ ↦
        wtLexLeP s.1.1.1.1.1.1 s.1.1.1.1.1.2 (addExp s.1.1.1.1.1.1 s.1.2.1 s.2.1)
          (polyDegList s.1.1.1.1.1.1 s.1.1.1.1.1.2 s.1.1.1.1.2) :=
      computablePred_comp_of_eq computablePred_wtLexLeP
        (Computable.pair hmWδ (Computable.pair hadd hdegf))
    have hforallq : ComputablePred fun r : γ ↦
        ∀ tq ∈ r.1.1.2.2.getD r.1.2 [],
          evalCoeff r.1.1.1.1.1 (r.1.1.2.2.getD r.1.2 []) tq.1 ≠ 0 →
            ¬ polyZeroP r.1.1.1.1.1 r.1.1.1.2 ∧
              wtLexLeP r.1.1.1.1.1 r.1.1.1.1.2 (addExp r.1.1.1.1.1 r.2.1 tq.1)
                (polyDegList r.1.1.1.1.1 r.1.1.1.1.2 r.1.1.1.2) :=
      (ComputablePred.forall_mem_list hqj'
        (computablePred_imp hqne (computablePred_and hfne hle))).of_eq fun _ ↦ Iff.rfl
    exact (ComputablePred.forall_mem_list hBj (computablePred_imp hBne hforallq)).of_eq
      fun _ ↦ Iff.rfl
  have hdegAll : ComputablePred fun p : α ↦ ∀ j < p.2.1.length,
      ∀ tB ∈ p.2.1.getD j [], evalCoeff p.1.1.1 (p.2.1.getD j []) tB.1 ≠ 0 →
      ∀ tq ∈ p.2.2.getD j [], evalCoeff p.1.1.1 (p.2.2.getD j []) tq.1 ≠ 0 →
        ¬ polyZeroP p.1.1.1 p.1.2 ∧
          wtLexLeP p.1.1.1 p.1.1.2 (addExp p.1.1.1 tB.1 tq.1)
            (polyDegList p.1.1.1 p.1.1.2 p.1.2) :=
    (computablePred_forall_lt_nat (computable_list_length (Computable.fst.comp Computable.snd))
      hinner).of_eq fun _ ↦ Iff.rfl
  exact (computablePred_and hlen (computablePred_and heq hdegAll)).of_eq fun _ ↦ Iff.rfl

/-- Computable check of an explicit finite Gröbner basis certificate `(B, qSB, qBS, qSpoly)`
for ideal generators `S` under weighted lex order `W`. -/
def isGBCertP (m : ℕ) (W : List ℕ) (S : List RatPoly) (gb : GBWitness) : Prop :=
  let B := gb.1
  let qSB := gb.2.1
  let qBS := gb.2.2.1
  let qSpoly := gb.2.2.2
  (∀ b ∈ B, ¬ polyZeroP m b) ∧
  (∀ r < S.length,
    (qSB.getD r []).length = B.length ∧
    polyEqP m (S.getD r []) (polyLinComb m (qSB.getD r []) B)) ∧
  (∀ i < B.length,
    (qBS.getD i []).length = S.length ∧
    polyEqP m (B.getD i []) (polyLinComb m (qBS.getD i []) S)) ∧
  (∀ i < B.length, ∀ j < B.length,
    isZeroRemP m W (polySPoly m W (B.getD i []) (B.getD j [])) B
      ((qSpoly.getD i []).getD j []))

theorem isGBCert_of_isGBCertP {m : ℕ} {W : List ℕ} {S : List RatPoly} {gb : GBWitness}
    (h : isGBCertP m W S gb) :
    IsGBCert (MonomialOrder.lex.weightRefinement (ofWeightList m W))
      (S.map (MvPolynomial.ofMonomialList m))
      (gb.1.map (MvPolynomial.ofMonomialList m)) := by
  obtain ⟨hB0, hSB, hBS, hSpoly⟩ := h
  rw [isGBCert_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨bL, hbL, rfl⟩ := List.mem_map.mp hb
    exact mt (polyZeroP_iff m bL).mpr (hB0 bL hbL)
  · intro s hs
    obtain ⟨sL, hsL, rfl⟩ := List.mem_map.mp hs
    obtain ⟨r, hr⟩ := List.mem_iff_get.mp hsL
    obtain ⟨hlen, heq⟩ := hSB r.val r.isLt
    refine ⟨(gb.2.1.getD r.val []).map (MvPolynomial.ofMonomialList m),
      by rw [List.length_map, List.length_map, hlen], ?_⟩
    rw [polyEqP_iff, ofMonomialList_polyLinComb] at heq
    have hs_eq : S.getD r.val [] = sL := by
      simp [← hr, List.get_eq_getElem, List.getD_eq_getElem?_getD, r.isLt]
    rw [← hs_eq, heq]
    refine Fintype.sum_equiv (finCongr (List.length_map _).symm) _ _ fun j ↦ ?_
    simp only [finCongr_apply, Fin.val_cast, List.get_eq_getElem, List.getElem_map]
    congr 1
    have hjq : j.val < (gb.2.1.getD r.val []).length := by rw [hlen]; exact j.isLt
    simp only [List.getD_eq_getElem?_getD] at hjq ⊢
    rw [List.getElem?_map, List.getElem?_eq_getElem hjq]; rfl
  · intro b hb
    obtain ⟨bL, hbL, rfl⟩ := List.mem_map.mp hb
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hbL
    obtain ⟨hlen, heq⟩ := hBS i.val i.isLt
    refine ⟨(gb.2.2.1.getD i.val []).map (MvPolynomial.ofMonomialList m),
      by rw [List.length_map, List.length_map, hlen], ?_⟩
    rw [polyEqP_iff, ofMonomialList_polyLinComb] at heq
    have hb_eq : gb.1.getD i.val [] = bL := by
      simp [← hi, List.get_eq_getElem, List.getD_eq_getElem?_getD, i.isLt]
    rw [← hb_eq, heq]
    refine Fintype.sum_equiv (finCongr (List.length_map _).symm) _ _ fun j ↦ ?_
    simp only [finCongr_apply, Fin.val_cast, List.get_eq_getElem, List.getElem_map]
    congr 1
    have hjq : j.val < (gb.2.2.1.getD i.val []).length := by rw [hlen]; exact j.isLt
    simp only [List.getD_eq_getElem?_getD] at hjq ⊢
    rw [List.getElem?_map, List.getElem?_eq_getElem hjq]; rfl
  · intro g₁ hg₁ g₂ hg₂
    obtain ⟨b₁, hb₁, rfl⟩ := List.mem_map.mp hg₁
    obtain ⟨b₂, hb₂, rfl⟩ := List.mem_map.mp hg₂
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hb₁
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hb₂
    have hrem := (isZeroRemP_iff m W _ _ _).mp (hSpoly i.val i.isLt j.val j.isLt)
    have hb₁_eq : gb.1.getD i.val [] = b₁ := by
      simp [← hi, List.get_eq_getElem, List.getD_eq_getElem?_getD, i.isLt]
    have hb₂_eq : gb.1.getD j.val [] = b₂ := by
      simp [← hj, List.get_eq_getElem, List.getD_eq_getElem?_getD, j.isLt]
    rw [hb₁_eq, hb₂_eq, ofMonomialList_polySPoly] at hrem
    exact ⟨_, hrem⟩

theorem exists_gbWitness_of_isGBCert {m : ℕ} {W : List ℕ} {S : List RatPoly}
    {B_poly : List (MvPolynomial (Fin m) ℚ)}
    (h : IsGBCert (MonomialOrder.lex.weightRefinement (ofWeightList m W))
      (S.map (MvPolynomial.ofMonomialList m)) B_poly) :
    ∃ gb : GBWitness,
      gb.1 = B_poly.map (MvPolynomial.toMonomialList m) ∧
      isGBCertP m W S gb := by
  classical
  rw [isGBCert_def] at h
  obtain ⟨hB0, hSB, hBS, hSpoly⟩ := h
  let B : List RatPoly := B_poly.map (MvPolynomial.toMonomialList m)
  have hB_map : B.map (MvPolynomial.ofMonomialList m) = B_poly := by
    simp only [B, List.map_map]
    exact List.map_id'' (fun p ↦ MvPolynomial.ofMonomialList_toMonomialList m p) B_poly
  have hSB_ex : ∀ r : Fin S.length, ∃ qL : List RatPoly,
      qL.length = B.length ∧ polyEqP m (S.get r) (polyLinComb m qL B) := by
    intro r
    have hsr : MvPolynomial.ofMonomialList m (S.get r) ∈ S.map (MvPolynomial.ofMonomialList m) :=
      List.mem_map.mpr ⟨S.get r, List.get_mem _ _, rfl⟩
    obtain ⟨qP, hqlen, hqeq⟩ := hSB _ hsr
    refine ⟨qP.map (MvPolynomial.toMonomialList m), by simp [B, hqlen], ?_⟩
    rw [polyEqP_iff, ofMonomialList_polyLinComb, hqeq]
    refine Fintype.sum_equiv (finCongr (by simp [B])) _ _ fun j ↦ ?_
    have hjq : j.val < qP.length := by simp [hqlen]
    simp [B, List.getD_eq_getElem?_getD, hjq, MvPolynomial.ofMonomialList_toMonomialList]
  have hBS_ex : ∀ i : Fin B.length, ∃ qL : List RatPoly,
      qL.length = S.length ∧ polyEqP m (B.get i) (polyLinComb m qL S) := by
    intro i
    have hbi : MvPolynomial.ofMonomialList m (B.get i) ∈ B_poly := by
      rw [← hB_map]
      exact List.mem_map.mpr ⟨B.get i, List.get_mem _ _, rfl⟩
    obtain ⟨qP, hqlen, hqeq⟩ := hBS _ hbi
    refine ⟨qP.map (MvPolynomial.toMonomialList m), by simpa using hqlen, ?_⟩
    rw [polyEqP_iff, ofMonomialList_polyLinComb, hqeq]
    refine Fintype.sum_equiv (finCongr (List.length_map _)) _ _ fun j ↦ ?_
    have hjq : j.val < qP.length := by simpa [hqlen] using j.isLt
    simp [List.getD_eq_getElem?_getD, hjq, MvPolynomial.ofMonomialList_toMonomialList]
  have hSp_ex : ∀ i : Fin B.length, ∀ j : Fin B.length, ∃ qL : List RatPoly,
      isZeroRemP m W (polySPoly m W (B.get i) (B.get j)) B qL := by
    intro i j
    have hbi : MvPolynomial.ofMonomialList m (B.get i) ∈ B_poly := by
      rw [← hB_map]; exact List.mem_map.mpr ⟨B.get i, List.get_mem _ _, rfl⟩
    have hbj : MvPolynomial.ofMonomialList m (B.get j) ∈ B_poly := by
      rw [← hB_map]; exact List.mem_map.mpr ⟨B.get j, List.get_mem _ _, rfl⟩
    obtain ⟨qP, hrem⟩ := hSpoly _ hbi _ hbj
    refine ⟨qP.map (MvPolynomial.toMonomialList m), ?_⟩
    rw [isZeroRemP_iff, ofMonomialList_polySPoly, hB_map]
    have hq_map : (qP.map (MvPolynomial.toMonomialList m)).map (MvPolynomial.ofMonomialList m) =
        qP := by
      rw [List.map_map]
      exact List.map_id'' (fun p ↦ MvPolynomial.ofMonomialList_toMonomialList m p) qP
    rwa [hq_map]
  let qSB : List (List RatPoly) := List.ofFn fun r : Fin S.length ↦ (hSB_ex r).choose
  let qBS : List (List RatPoly) := List.ofFn fun i : Fin B.length ↦ (hBS_ex i).choose
  let qSpoly : List (List (List RatPoly)) :=
    List.ofFn fun i : Fin B.length ↦ List.ofFn fun j : Fin B.length ↦ (hSp_ex i j).choose
  refine ⟨(B, qSB, qBS, qSpoly), rfl, ?_, ?_, ?_, ?_⟩
  · intro b hb
    rw [polyZeroP_iff]
    apply hB0
    rw [← hB_map]
    exact List.mem_map.mpr ⟨b, hb, rfl⟩
  · intro r hr
    have hq : qSB.getD r [] = (hSB_ex ⟨r, hr⟩).choose := by
      simp [qSB, List.getD_eq_getElem?_getD, hr]
    have hs : S.getD r [] = S.get ⟨r, hr⟩ := by
      simp [List.getD_eq_getElem?_getD, hr]
    rw [hq, hs]
    exact (hSB_ex ⟨r, hr⟩).choose_spec
  · intro i hi
    have hq : qBS.getD i [] = (hBS_ex ⟨i, hi⟩).choose := by
      simp [qBS, List.getD_eq_getElem?_getD, hi]
    have hb : B.getD i [] = B.get ⟨i, hi⟩ := by
      simp [List.getD_eq_getElem?_getD, hi]
    rw [hq, hb]
    exact (hBS_ex ⟨i, hi⟩).choose_spec
  · intro i hi j hj
    have hq : (qSpoly.getD i []).getD j [] = (hSp_ex ⟨i, hi⟩ ⟨j, hj⟩).choose := by
      simp [qSpoly, List.getD_eq_getElem?_getD, hi, hj]
    have hbi : B.getD i [] = B.get ⟨i, hi⟩ := by simp [List.getD_eq_getElem?_getD, hi]
    have hbj : B.getD j [] = B.get ⟨j, hj⟩ := by simp [List.getD_eq_getElem?_getD, hj]
    rw [hq, hbi, hbj]
    exact (hSp_ex ⟨i, hi⟩ ⟨j, hj⟩).choose_spec

theorem computablePred_isGBCertP :
    ComputablePred fun p : ((ℕ × List ℕ) × List RatPoly) × GBWitness ↦
      isGBCertP p.1.1.1 p.1.1.2 p.1.2 p.2 := by
  let α := ((ℕ × List ℕ) × List RatPoly) × GBWitness
  have hB0 : ComputablePred fun p : α ↦ ∀ b ∈ p.2.1, ¬ polyZeroP p.1.1.1 b :=
    (ComputablePred.forall_mem_list (Computable.fst.comp Computable.snd)
      (computablePred_comp_of_eq computablePred_polyZeroP
        (Computable.pair (Computable.fst.comp (Computable.fst.comp
          (Computable.fst.comp Computable.fst))) Computable.snd)).not).of_eq fun _ ↦ Iff.rfl
  have hSB : ComputablePred fun p : α ↦ ∀ r < p.1.2.length,
      (p.2.2.1.getD r []).length = p.2.1.length ∧
      polyEqP p.1.1.1 (p.1.2.getD r []) (polyLinComb p.1.1.1 (p.2.2.1.getD r []) p.2.1) := by
    let β := α × ℕ
    have hq : Computable fun q : β ↦ q.1.2.2.1.getD q.2 [] :=
      computable_list_getD
        (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)))
        Computable.snd (Computable.const [])
    have hB : Computable fun q : β ↦ q.1.2.1 :=
      Computable.fst.comp (Computable.snd.comp Computable.fst)
    have hS : Computable fun q : β ↦ q.1.1.2.getD q.2 [] :=
      computable_list_getD
        (Computable.snd.comp (Computable.fst.comp Computable.fst))
        Computable.snd (Computable.const [])
    have hm : Computable fun q : β ↦ q.1.1.1.1 :=
      Computable.fst.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
    have hlen := Computable.computablePred_eq
      (computable_list_length hq) (computable_list_length hB)
    have hlin : Computable fun q : β ↦ polyLinComb q.1.1.1.1 (q.1.2.2.1.getD q.2 []) q.1.2.1 :=
      computable_comp_of_eq computable_polyLinComb (Computable.pair hm (Computable.pair hq hB))
    have heq : ComputablePred fun q : β ↦
        polyEqP q.1.1.1.1 (q.1.1.2.getD q.2 [])
          (polyLinComb q.1.1.1.1 (q.1.2.2.1.getD q.2 []) q.1.2.1) :=
      computablePred_comp_of_eq computablePred_polyEqP
        (Computable.pair hm (Computable.pair hS hlin))
    exact (computablePred_forall_lt_nat
      (computable_list_length (Computable.snd.comp Computable.fst))
      (computablePred_and hlen heq)).of_eq fun _ ↦ Iff.rfl
  have hBS : ComputablePred fun p : α ↦ ∀ i < p.2.1.length,
      (p.2.2.2.1.getD i []).length = p.1.2.length ∧
      polyEqP p.1.1.1 (p.2.1.getD i []) (polyLinComb p.1.1.1 (p.2.2.2.1.getD i []) p.1.2) := by
    let β := α × ℕ
    have hq : Computable fun q : β ↦ q.1.2.2.2.1.getD q.2 [] :=
      computable_list_getD
        (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp
          (Computable.snd.comp Computable.fst))))
        Computable.snd (Computable.const [])
    have hS : Computable fun q : β ↦ q.1.1.2 :=
      Computable.snd.comp (Computable.fst.comp Computable.fst)
    have hBi : Computable fun q : β ↦ q.1.2.1.getD q.2 [] :=
      computable_list_getD
        (Computable.fst.comp (Computable.snd.comp Computable.fst))
        Computable.snd (Computable.const [])
    have hm : Computable fun q : β ↦ q.1.1.1.1 :=
      Computable.fst.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
    have hlen := Computable.computablePred_eq
      (computable_list_length hq) (computable_list_length hS)
    have hlin : Computable fun q : β ↦ polyLinComb q.1.1.1.1 (q.1.2.2.2.1.getD q.2 []) q.1.1.2 :=
      computable_comp_of_eq computable_polyLinComb (Computable.pair hm (Computable.pair hq hS))
    have heq : ComputablePred fun q : β ↦
        polyEqP q.1.1.1.1 (q.1.2.1.getD q.2 [])
          (polyLinComb q.1.1.1.1 (q.1.2.2.2.1.getD q.2 []) q.1.1.2) :=
      computablePred_comp_of_eq computablePred_polyEqP
        (Computable.pair hm (Computable.pair hBi hlin))
    exact (computablePred_forall_lt_nat
      (computable_list_length (Computable.fst.comp Computable.snd))
      (computablePred_and hlen heq)).of_eq fun _ ↦ Iff.rfl
  have hSpoly : ComputablePred fun p : α ↦ ∀ i < p.2.1.length, ∀ j < p.2.1.length,
      isZeroRemP p.1.1.1 p.1.1.2
        (polySPoly p.1.1.1 p.1.1.2 (p.2.1.getD i []) (p.2.1.getD j []))
        p.2.1 ((p.2.2.2.2.getD i []).getD j []) := by
    let β := α × ℕ
    let γ := β × ℕ
    have hmW : Computable fun r : γ ↦ r.1.1.1.1 :=
      Computable.fst.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
    have hB : Computable fun r : γ ↦ r.1.1.2.1 :=
      Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))
    have hBi : Computable fun r : γ ↦ r.1.1.2.1.getD r.1.2 [] :=
      computable_list_getD hB (Computable.snd.comp Computable.fst) (Computable.const [])
    have hBj : Computable fun r : γ ↦ r.1.1.2.1.getD r.2 [] :=
      computable_list_getD hB Computable.snd (Computable.const [])
    have hsp : Computable fun r : γ ↦
        polySPoly r.1.1.1.1.1 r.1.1.1.1.2 (r.1.1.2.1.getD r.1.2 []) (r.1.1.2.1.getD r.2 []) :=
      computable_comp_of_eq computable_polySPoly
        (Computable.pair hmW (Computable.pair hBi hBj))
    have hqrow : Computable fun r : γ ↦ r.1.1.2.2.2.2.getD r.1.2 [] :=
      computable_list_getD
        (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
          (Computable.snd.comp (Computable.fst.comp Computable.fst)))))
        (Computable.snd.comp Computable.fst) (Computable.const [])
    have hqij : Computable fun r : γ ↦ (r.1.1.2.2.2.2.getD r.1.2 []).getD r.2 [] :=
      computable_list_getD hqrow Computable.snd (Computable.const [])
    have hrem : ComputablePred fun r : γ ↦
        isZeroRemP r.1.1.1.1.1 r.1.1.1.1.2
          (polySPoly r.1.1.1.1.1 r.1.1.1.1.2 (r.1.1.2.1.getD r.1.2 []) (r.1.1.2.1.getD r.2 []))
          r.1.1.2.1 ((r.1.1.2.2.2.2.getD r.1.2 []).getD r.2 []) :=
      computablePred_comp_of_eq computablePred_isZeroRemP
        (Computable.pair (Computable.pair hmW hsp) (Computable.pair hB hqij))
    have hforj : ComputablePred fun q : β ↦ ∀ j < q.1.2.1.length,
        isZeroRemP q.1.1.1.1 q.1.1.1.2
          (polySPoly q.1.1.1.1 q.1.1.1.2 (q.1.2.1.getD q.2 []) (q.1.2.1.getD j []))
          q.1.2.1 ((q.1.2.2.2.2.getD q.2 []).getD j []) :=
      (computablePred_forall_lt_nat
        (computable_list_length (Computable.fst.comp (Computable.snd.comp Computable.fst)))
        hrem).of_eq fun _ ↦ Iff.rfl
    exact (computablePred_forall_lt_nat
      (computable_list_length (Computable.fst.comp Computable.snd)) hforj).of_eq fun _ ↦ Iff.rfl
  exact (computablePred_and hB0 (computablePred_and hSB
    (computablePred_and hBS hSpoly))).of_eq fun _ ↦ Iff.rfl

end GBCertComp

/-! ### 3. Computable Affine Motzkin Certificate Checker -/

section MotzkinComp

/-- Convert a list-encoded affine integer hyperplane to `(Fin n → ℤ) × ℤ`. -/
def ofHyperplane (n : ℕ) (h : IntHyperplane) : (Fin n → ℤ) × ℤ :=
  (fun i ↦ h.1.getD i.val 0, h.2)

theorem ofHyperplane_def (n : ℕ) (h : IntHyperplane) :
    ofHyperplane n h = (fun i ↦ h.1.getD i.val 0, h.2) := by
  rfl

/-- Convert `(Fin n → ℤ) × ℤ` to a length-`n` `IntHyperplane`. -/
def toHyperplane (n : ℕ) (h : (Fin n → ℤ) × ℤ) : IntHyperplane :=
  ((List.range n).map fun i ↦ if hi : i < n then h.1 ⟨i, hi⟩ else 0, h.2)

theorem ofHyperplane_toHyperplane (n : ℕ) (h : (Fin n → ℤ) × ℤ) :
    ofHyperplane n (toHyperplane n h) = h := by
  ext i
  · simp [ofHyperplane, toHyperplane, List.getD_eq_getElem?_getD]
  · rfl

/-- Computable check that `mw = (u, y, y0)` is a valid rational affine Motzkin witness for
`(n, H, code)`. -/
def isAffineMotzkinP (n : ℕ) (H : List IntHyperplane) (code : ℕ) (mw : MotzkinWitness) : Prop :=
  let u := mw.1
  let y := mw.2.1
  let y0 := mw.2.2
  (0 : ℚ) ≤ y0 ∧
  (∀ j < H.length, signCode code j ≠ 1 → u.getD j 0 = 0) ∧
  (∀ j < H.length, (0 : ℚ) ≤ y.getD j 0 ∧ (signCode code j = 1 → y.getD j 0 = 0)) ∧
  ((0 : ℚ) < y0 ∨ ∃ j < H.length, (0 : ℚ) < y.getD j 0) ∧
  (∀ i < n,
    ((List.range H.length).map fun j ↦
      let c : ℚ := (((H.getD j ([], 0)).1.getD i 0 : ℤ) : ℚ)
      u.getD j 0 * c + y.getD j 0 * (if signCode code j = 0 then -c else c)).sum = 0) ∧
  ((List.range H.length).map fun j ↦
    let c : ℚ := (((H.getD j ([], 0)).2 : ℤ) : ℚ)
    u.getD j 0 * c + y.getD j 0 * (if signCode code j = 0 then -c else c)).sum + y0 = 0

theorem isAffineMotzkinP_iff (n : ℕ) (H : List IntHyperplane) (code : ℕ) (mw : MotzkinWitness) :
    isAffineMotzkinP n H code mw ↔
      IsAffineMotzkinWitness n (H.map (ofHyperplane n)) code mw.1 mw.2.1 mw.2.2 := by
  rw [isAffineMotzkinP, isAffineMotzkinWitness_def]
  have hlen : (H.map (ofHyperplane n)).length = H.length := List.length_map _
  have hforallH : ∀ P : ℕ → Prop,
      (∀ j < H.length, P j) ↔ ∀ j : Fin (H.map (ofHyperplane n)).length, P j.val :=
    fun _ ↦ ⟨fun h j ↦ h j.val (hlen ▸ j.isLt), fun h j hj ↦ h ⟨j, hlen.symm ▸ hj⟩⟩
  have hexistsH : ∀ P : ℕ → Prop,
      (∃ j < H.length, P j) ↔ ∃ j : Fin (H.map (ofHyperplane n)).length, P j.val :=
    fun _ ↦ ⟨fun ⟨j, hj, hp⟩ ↦ ⟨⟨j, hlen.symm ▸ hj⟩, hp⟩,
      fun ⟨j, hp⟩ ↦ ⟨j.val, hlen ▸ j.isLt, hp⟩⟩
  have hsum_i : ∀ i : Fin n,
      ((List.range H.length).map fun j ↦
        let c : ℚ := (((H.getD j ([], 0)).1.getD i.val 0 : ℤ) : ℚ)
        mw.1.getD j 0 * c + mw.2.1.getD j 0 * (if signCode code j = 0 then -c else c)).sum =
      ∑ j : Fin (H.map (ofHyperplane n)).length,
        (mw.1.getD j.val 0 * (((H.map (ofHyperplane n)).get j).1 i : ℚ) +
          mw.2.1.getD j.val 0 *
            (if signCode code j.val = 0 then -(((H.map (ofHyperplane n)).get j).1 i : ℚ)
              else (((H.map (ofHyperplane n)).get j).1 i : ℚ))) := by
    intro i
    rw [list_map_range_sum]
    refine Fintype.sum_equiv (finCongr hlen.symm) _ _ fun j ↦ ?_
    simp [ofHyperplane, List.getD_eq_getElem?_getD, j.isLt]
  have hsum_c :
      ((List.range H.length).map fun j ↦
        let c : ℚ := (((H.getD j ([], 0)).2 : ℤ) : ℚ)
        mw.1.getD j 0 * c + mw.2.1.getD j 0 * (if signCode code j = 0 then -c else c)).sum =
      ∑ j : Fin (H.map (ofHyperplane n)).length,
        (mw.1.getD j.val 0 * (((H.map (ofHyperplane n)).get j).2 : ℚ) +
          mw.2.1.getD j.val 0 *
            (if signCode code j.val = 0 then -(((H.map (ofHyperplane n)).get j).2 : ℚ)
              else (((H.map (ofHyperplane n)).get j).2 : ℚ))) := by
    rw [list_map_range_sum]
    refine Fintype.sum_equiv (finCongr hlen.symm) _ _ fun j ↦ ?_
    simp [ofHyperplane, List.getD_eq_getElem?_getD, j.isLt]
  rw [hforallH, hforallH, hexistsH, hsum_c]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  constructor
  · intro h i; rw [← hsum_i i]; exact h i.val i.isLt
  · intro h i hi; rw [hsum_i ⟨i, hi⟩]; exact h ⟨i, hi⟩

theorem computablePred_isAffineMotzkinP :
    ComputablePred fun p : ((ℕ × List IntHyperplane) × ℕ) × MotzkinWitness ↦
      isAffineMotzkinP p.1.1.1 p.1.1.2 p.1.2 p.2 := by
  let α := ((ℕ × List IntHyperplane) × ℕ) × MotzkinWitness
  have hy0 : Computable fun p : α ↦ p.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have hlenH : Computable fun p : α ↦ p.1.1.2.length :=
    computable_list_length (Computable.snd.comp (Computable.fst.comp Computable.fst))
  have h1 : ComputablePred fun p : α ↦ (0 : ℚ) ≤ p.2.2.2 :=
    computablePred_rat_le_of (Computable.const (0 : ℚ)) hy0
  have hsc : Computable fun q : α × ℕ ↦ signCode q.1.1.2 q.2 :=
    computable_comp_of_eq computable_signCode
      (Computable.pair (Computable.snd.comp (Computable.fst.comp Computable.fst)) Computable.snd)
  have hu : Computable fun q : α × ℕ ↦ q.1.2.1.getD q.2 0 :=
    computable_list_getD (Computable.fst.comp (Computable.snd.comp Computable.fst))
      Computable.snd (Computable.const (0 : ℚ))
  have hy : Computable fun q : α × ℕ ↦ q.1.2.2.1.getD q.2 0 :=
    computable_list_getD
      (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)))
      Computable.snd (Computable.const (0 : ℚ))
  have h2 : ComputablePred fun p : α ↦ ∀ j < p.1.1.2.length,
      signCode p.1.2 j ≠ 1 → p.2.1.getD j 0 = 0 :=
    (computablePred_forall_lt_nat hlenH
      (computablePred_imp (Computable.computablePred_eq hsc (Computable.const 1)).not
        (Computable.computablePred_eq hu (Computable.const (0 : ℚ))))).of_eq fun _ ↦ Iff.rfl
  have h3 : ComputablePred fun p : α ↦ ∀ j < p.1.1.2.length,
      (0 : ℚ) ≤ p.2.2.1.getD j 0 ∧ (signCode p.1.2 j = 1 → p.2.2.1.getD j 0 = 0) :=
    (computablePred_forall_lt_nat hlenH
      (computablePred_and (computablePred_rat_le_of (Computable.const (0 : ℚ)) hy)
        (computablePred_imp (Computable.computablePred_eq hsc (Computable.const 1))
          (Computable.computablePred_eq hy (Computable.const (0 : ℚ)))))).of_eq fun _ ↦ Iff.rfl
  have h4 : ComputablePred fun p : α ↦
      (0 : ℚ) < p.2.2.2 ∨ ∃ j < p.1.1.2.length, (0 : ℚ) < p.2.2.1.getD j 0 :=
    computablePred_or (computablePred_rat_lt_of (Computable.const (0 : ℚ)) hy0)
      ((computablePred_exists_lt_nat hlenH
        (computablePred_rat_lt_of (Computable.const (0 : ℚ)) hy)).of_eq fun _ ↦ Iff.rfl)
  have h5 : ComputablePred fun p : α ↦ ∀ i < p.1.1.1,
      ((List.range p.1.1.2.length).map fun j ↦
        let c : ℚ := (((p.1.1.2.getD j ([], 0)).1.getD i 0 : ℤ) : ℚ)
        p.2.1.getD j 0 * c + p.2.2.1.getD j 0 * (if signCode p.1.2 j = 0 then -c else c)).sum =
        0 := by
    let β := α × ℕ
    let γ := β × ℕ
    have hH : Computable fun r : γ ↦ r.1.1.1.1.2.getD r.2 ([], 0) :=
      computable_list_getD
        (Computable.snd.comp (Computable.fst.comp (Computable.fst.comp
          (Computable.fst.comp Computable.fst))))
        Computable.snd (Computable.const (([] : List ℤ), (0 : ℤ)))
    have hcZ : Computable fun r : γ ↦ (r.1.1.1.1.2.getD r.2 ([], 0)).1.getD r.1.2 0 :=
      computable_list_getD (Computable.fst.comp hH) (Computable.snd.comp Computable.fst)
        (Computable.const (0 : ℤ))
    have hc : Computable fun r : γ ↦ (((r.1.1.1.1.2.getD r.2 ([], 0)).1.getD r.1.2 0 : ℤ) : ℚ) :=
      computable_comp_of_eq Computability.computable_rat_ofInt hcZ
    have hur : Computable fun r : γ ↦ r.1.1.2.1.getD r.2 0 :=
      computable_comp_of_eq hu (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd)
    have hyr : Computable fun r : γ ↦ r.1.1.2.2.1.getD r.2 0 :=
      computable_comp_of_eq hy (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd)
    have hscr : Computable fun r : γ ↦ signCode r.1.1.1.2 r.2 :=
      computable_comp_of_eq hsc
        (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd)
    have hsgn : Computable fun r : γ ↦
        if signCode r.1.1.1.2 r.2 = 0 then
          -(((r.1.1.1.1.2.getD r.2 ([], 0)).1.getD r.1.2 0 : ℤ) : ℚ)
        else (((r.1.1.1.1.2.getD r.2 ([], 0)).1.getD r.1.2 0 : ℤ) : ℚ) :=
      computable_ite (Computable.computablePred_eq hscr (Computable.const 0))
        (Computable.neg hc) hc
    have hterm : Computable fun r : γ ↦
        let c : ℚ := (((r.1.1.1.1.2.getD r.2 ([], 0)).1.getD r.1.2 0 : ℤ) : ℚ)
        r.1.1.2.1.getD r.2 0 * c +
          r.1.1.2.2.1.getD r.2 0 * (if signCode r.1.1.1.2 r.2 = 0 then -c else c) :=
      (Computable.add (Computable.mul hur hc) (Computable.mul hyr hsgn)).of_eq fun _ ↦ rfl
    have hrng : Computable fun q : β ↦ List.range q.1.1.1.2.length :=
      computable_list_range (computable_comp_of_eq hlenH Computable.fst)
    have hsum := Computable.list_sum (Computable.list_map hrng hterm.to₂)
    exact (computablePred_forall_lt_nat
      (Computable.fst.comp (Computable.fst.comp Computable.fst))
      (Computable.computablePred_eq hsum (Computable.const (0 : ℚ)))).of_eq fun _ ↦ Iff.rfl
  have h6 : ComputablePred fun p : α ↦
      ((List.range p.1.1.2.length).map fun j ↦
        let c : ℚ := (((p.1.1.2.getD j ([], 0)).2 : ℤ) : ℚ)
        p.2.1.getD j 0 * c + p.2.2.1.getD j 0 * (if signCode p.1.2 j = 0 then -c else c)).sum +
        p.2.2.2 = 0 := by
    let β := α × ℕ
    have hH : Computable fun q : β ↦ q.1.1.1.2.getD q.2 ([], 0) :=
      computable_list_getD
        (Computable.snd.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)))
        Computable.snd (Computable.const (([] : List ℤ), (0 : ℤ)))
    have hc : Computable fun q : β ↦ (((q.1.1.1.2.getD q.2 ([], 0)).2 : ℤ) : ℚ) :=
      computable_comp_of_eq Computability.computable_rat_ofInt (Computable.snd.comp hH)
    have hsgn : Computable fun q : β ↦
        if signCode q.1.1.2 q.2 = 0 then -(((q.1.1.1.2.getD q.2 ([], 0)).2 : ℤ) : ℚ)
        else (((q.1.1.1.2.getD q.2 ([], 0)).2 : ℤ) : ℚ) :=
      computable_ite (Computable.computablePred_eq hsc (Computable.const 0))
        (Computable.neg hc) hc
    have hterm : Computable fun q : β ↦
        let c : ℚ := (((q.1.1.1.2.getD q.2 ([], 0)).2 : ℤ) : ℚ)
        q.1.2.1.getD q.2 0 * c +
          q.1.2.2.1.getD q.2 0 * (if signCode q.1.1.2 q.2 = 0 then -c else c) :=
      (Computable.add (Computable.mul hu hc) (Computable.mul hy hsgn)).of_eq fun _ ↦ rfl
    have hsum := Computable.list_sum
      (Computable.list_map (computable_list_range hlenH) hterm.to₂)
    exact (Computable.computablePred_eq (Computable.add hsum hy0) (Computable.const (0 : ℚ))).of_eq
      fun _ ↦ Iff.rfl
  exact (computablePred_and h1 (computablePred_and h2 (computablePred_and h3
    (computablePred_and h4 (computablePred_and h5 h6))))).of_eq fun _ ↦ Iff.rfl

end MotzkinComp

end PaperLib
