module

public import PaperLib.Computability.Complexity.PromiseCSP.Defs

import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

/-!
# Boolean-List Retracts, Decision and Search Promise CSPs, and Homomorphic Relaxation

Builds on `PaperLib.Computability.Complexity.PromiseCSP.Defs` (strictly under standard Lean
axioms) to establish Boolean-list retracts and cross-arity $\mathrm{NP}$-hardness transfer for
`FinRelInstance`, decision and search formulations of promise constraint satisfaction problems
($\mathrm{PCSP}(\mathcal{A}, \mathcal{B})$), search-to-decision reduction, and homomorphic
relaxation for both decision and search PCSPs.

## Main declarations

- **Retracts & cross-arity transfer**: `Computability.embedBoolListToFinRel`,
  `Computability.retractFinRelToBoolList`,
  `Computability.retractFinRelToBoolList_embedBoolListToFinRel`,
  `Computability.computableInPolyTime_embedBoolListToFinRel`,
  `Computability.computableInPolyTime_retractFinRelToBoolList`,
  `PaperLib.Complexity.PromiseCSP.IsPromiseNPHard.of_boolRetract_reducible`,
  `PaperLib.Complexity.PromiseCSP.IsPromiseNPHard.of_finRel_reducible`,
  `Computability.inP_threeSATLanguage_of_boolRetract_isPromiseNPHard_of_promiseInP`,
  `Computability.inP_threeSATLanguage_of_finRel_isPromiseNPHard_of_promiseInP`.
- **Decision & search PCSPs and homomorphic relaxation**: `Computability.pcspYes`,
  `Computability.pcspNo`, `Computability.disjoint_pcspYes_pcspNo`,
  `Computability.encodeFinColoring`, `Computability.decodeFinColoring`,
  `Computability.decodeFinColoring_encodeFinColoring`, `Computability.PCSPSearchInP`,
  `Computability.promiseInP_of_pcspSearchInP`, `Computability.polyTimePromiseReducible_of_hom`,
  `Computability.promiseInP_of_hom`, `Computability.pcspSearchInP_of_hom`.
-/

public section

namespace Computability

/-! ### Section 1: Boolean-List Retracts and Cross-Arity Transfer -/

/-- Canonical embedding of `List Bool` into `FinRelInstance r` over two vertices `{0, 1}`. -/
def embedBoolListToFinRel (r : ℕ) (w : List Bool) : FinRelInstance r where
  numVerts := 2
  tuples := w.map fun b _ ↦ if b then ⟨1, by decide⟩ else ⟨0, by decide⟩

/-- Canonical retraction `FinRelInstance r → List Bool` reading coordinate `0` of each tuple. -/
def retractFinRelToBoolList {r : ℕ} (hr : 1 ≤ r) (I : FinRelInstance r) : List Bool :=
  I.tuples.map fun t ↦ decide ((t ⟨0, hr⟩).1 = 1)

@[simp, grind =]
theorem retractFinRelToBoolList_embedBoolListToFinRel {r : ℕ} (hr : 1 ≤ r) (w : List Bool) :
    retractFinRelToBoolList hr (embedBoolListToFinRel r w) = w := by
  simp only [retractFinRelToBoolList, embedBoolListToFinRel, List.map_map]
  have hfn : ((fun t : Fin r → Fin 2 ↦ decide ((t ⟨0, hr⟩).1 = 1)) ∘
      (fun b : Bool ↦ fun _ : Fin r ↦ if b then (⟨1, by decide⟩ : Fin 2) else ⟨0, by decide⟩)) =
      id := by
    funext b; cases b <;> rfl
  rw [hfn, List.map_id]

/-- `embedBoolListToFinRel r` is computable in polynomial time. -/
theorem computableInPolyTime_embedBoolListToFinRel (r : ℕ) :
    ComputableInPolyTime (id : List Bool → List Bool) (encodeFinRelInstance r)
      (embedBoolListToFinRel r) := by
  let eid := (id : List Bool → List Bool)
  have hp1 := computableInPolyTime_fst eid unaryUnit
  have hp2 := computableInPolyTime_snd eid unaryUnit
  have hbit := (hp1.prodMk hp2).comp computableInPolyTime_list_getD
  let htrueChunk : List Bool := (List.finRange r).flatMap fun _ ↦ encodeUnaryNat 1
  let hfalseChunk : List Bool := (List.finRange r).flatMap fun _ ↦ encodeUnaryNat 0
  have hchunk := ComputableInPolyTime.ite hbit
    (computableInPolyTime_const _ eid htrueChunk)
    (computableInPolyTime_const _ eid hfalseChunk)
  have hbody := (computableInPolyTime_length eid).build_flatMap_bool hchunk
  have hhead := computableInPolyTime_const eid eid (encodeUnaryNat 2)
  refine ((hhead.prodMk hbody).comp computableInPolyTime_list_append).of_encode_eq fun w ↦ ?_
  dsimp only [embedBoolListToFinRel, Function.comp_apply]
  rw [encodeFinRelInstance_def]
  congr 1
  have hw : w = (List.range w.length).map fun m ↦ w.getD m false :=
    List.ext_getElem (by simp) fun m hm _ ↦ by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm]
  rw [List.flatMap_map]
  conv_lhs => rw [hw]
  rw [List.flatMap_map]
  refine List.flatMap_congr fun m _ ↦ ?_
  simp only [List.getD_eq_getElem?_getD]
  by_cases hb : w[m]?.getD false = true <;> simp [hb, htrueChunk, hfalseChunk]

/-- `retractFinRelToBoolList hr` is computable in polynomial time. -/
theorem computableInPolyTime_retractFinRelToBoolList {r : ℕ} (hr : 1 ≤ r) :
    ComputableInPolyTime (encodeFinRelInstance r) (id : List Bool → List Bool)
      (retractFinRelToBoolList hr) := by
  have hcoord0 := computableInPolyTime_tupleCoord (r := r) ⟨0, hr⟩
  have hbit := (hcoord0.prodMk (computableInPolyTime_const _ unaryUnit 1)).comp
    computableInPolyTime_eq_unary
  refine ((computableInPolyTime_numTuples hr).build_bool_list hbit).of_eq fun I ↦ ?_
  refine List.ext_getElem (by simp [retractFinRelToBoolList]) fun m hm _ ↦ ?_
  simp only [List.length_map, List.length_range] at hm
  simp [retractFinRelToBoolList, List.getElem?_eq_getElem hm]

end Computability

namespace PaperLib.Complexity.PromiseCSP

open Computability

/-- Upward transfer of `IsPromiseNPHard` between `FinRelInstance r₁` (`1 ≤ r₁`) and any target
carrier `(β, eb)` encoded over `List Bool` admitting a polynomial-time left inverse `decodeB`. -/
theorem IsPromiseNPHard.of_boolRetract_reducible {r₁ : ℕ} (hr₁ : 1 ≤ r₁)
    {β : Type} {eb : β → List Bool} {yes₁ no₁ : Set (FinRelInstance r₁)} {yes₂ no₂ : Set β}
    (h₁ : IsPromiseNPHard (encodeFinRelInstance r₁) yes₁ no₁)
    (hred : PolyTimePromiseReducible (encodeFinRelInstance r₁) eb yes₁ no₁ yes₂ no₂)
    (decodeB : List Bool → β)
    (hdec_poly : ComputableInPolyTime (id : List Bool → List Bool) eb decodeB)
    (hdec_eq : ∀ y : β, decodeB (eb y) = y) :
    IsPromiseNPHard eb yes₂ no₂ := by
  have hembB : ComputableInPolyTime eb (encodeFinRelInstance r₁)
      (fun y ↦ embedBoolListToFinRel r₁ (eb y)) :=
    ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl).comp
      (computableInPolyTime_embedBoolListToFinRel r₁)
  have hretB : ComputableInPolyTime (encodeFinRelInstance r₁) eb
      (fun I ↦ decodeB (retractFinRelToBoolList hr₁ I)) :=
    (computableInPolyTime_retractFinRelToBoolList hr₁).comp hdec_poly
  exact h₁.of_retract_reducible hred _ _ hembB hretB fun y ↦ by
    rw [retractFinRelToBoolList_embedBoolListToFinRel hr₁, hdec_eq y]

/-- Upward transfer of `IsPromiseNPHard` between `FinRelInstance r₁` and `FinRelInstance r₂`
for `1 ≤ r₁` and `1 ≤ r₂`. -/
theorem IsPromiseNPHard.of_finRel_reducible {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    {yes₁ no₁ : Set (FinRelInstance r₁)} {yes₂ no₂ : Set (FinRelInstance r₂)}
    (h₁ : IsPromiseNPHard (encodeFinRelInstance r₁) yes₁ no₁)
    (hred : PolyTimePromiseReducible (encodeFinRelInstance r₁) (encodeFinRelInstance r₂)
      yes₁ no₁ yes₂ no₂) :
    IsPromiseNPHard (encodeFinRelInstance r₂) yes₂ no₂ :=
  h₁.of_boolRetract_reducible hr₁ hred (decodeFinRelInstance r₂)
    (computableInPolyTime_decodeFinRelInstance r₂)
    (decodeFinRelInstance_encodeFinRelInstance hr₂)

end PaperLib.Complexity.PromiseCSP

namespace Computability

private def decodeThreeSATFromBoolList (bs : List Bool) : ThreeSATInstance :=
  let V := nthUnaryToken bs 0
  let M := (falseBefore bs bs.length - 1) / 6
  if hV : 0 < V then
    { numVars := V
      clauses := (List.range M).map fun j ↦
        ((⟨min (nthUnaryToken bs (6 * j + 1)) (V - 1), by omega⟩,
            decide (nthUnaryToken bs (6 * j + 2) = 1)),
         (⟨min (nthUnaryToken bs (6 * j + 3)) (V - 1), by omega⟩,
            decide (nthUnaryToken bs (6 * j + 4) = 1)),
         (⟨min (nthUnaryToken bs (6 * j + 5)) (V - 1), by omega⟩,
            decide (nthUnaryToken bs (6 * j + 6) = 1))) }
  else
    { numVars := 0, clauses := [] }

private lemma decodeThreeSATFromBoolList_encodeThreeSAT (Φ : ThreeSATInstance) :
    decodeThreeSATFromBoolList (encodeThreeSAT Φ) = Φ := by
  have hflat : encodeThreeSAT Φ =
      (Φ.numVars :: Φ.clauses.flatMap (fun c ↦
        [c.1.1.1, cond c.1.2 1 0, c.2.1.1.1, cond c.2.1.2 1 0,
         c.2.2.1.1, cond c.2.2.2 1 0])).flatMap encodeUnaryNat := by
    rw [encodeThreeSAT_def, List.flatMap_cons, List.flatMap_assoc]
    congr 1
    refine List.flatMap_congr fun c _ ↦ ?_
    simp [List.append_assoc]
  have hV : nthUnaryToken (encodeThreeSAT Φ) 0 = Φ.numVars := by
    rw [hflat, nthUnaryToken_flatMap_encodeUnaryNat]; rfl
  have hfb : falseBefore (encodeThreeSAT Φ) (encodeThreeSAT Φ).length =
      1 + 6 * Φ.clauses.length := by
    rw [hflat, falseBefore_flatMap_encodeUnaryNat, List.length_cons]
    have hlen6 : ∀ cs : List (ThreeSATClause Φ.numVars),
        (cs.flatMap fun c ↦
          [c.1.1.1, cond c.1.2 1 0, c.2.1.1.1, cond c.2.1.2 1 0,
           c.2.2.1.1, cond c.2.2.2 1 0]).length = 6 * cs.length := by
      intro cs
      induction cs with
      | nil => simp
      | cons c cs ih =>
        rw [List.flatMap_cons, List.length_append, ih]
        simp [Nat.mul_succ]
        omega
    rw [hlen6, Nat.add_comm]
  have hM : (falseBefore (encodeThreeSAT Φ) (encodeThreeSAT Φ).length - 1) / 6 =
      Φ.clauses.length := by
    rw [hfb, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by decide)]
  let bs := encodeThreeSAT Φ
  change decodeThreeSATFromBoolList bs = Φ
  dsimp only [decodeThreeSATFromBoolList]
  by_cases hpos : 0 < Φ.numVars
  · have hpos' : 0 < nthUnaryToken bs 0 := by dsimp only [bs]; rwa [hV]
    simp only [hpos', ↓reduceDIte]
    have hM' : (falseBefore bs bs.length - 1) / 6 = Φ.clauses.length := hM
    rw [hM']
    refine ThreeSATInstance.ext hV ?_
    suffices hheq : ∀ (V₀ : ℕ) (hV₀ : V₀ = Φ.numVars) (hpos₀ : 0 < V₀),
        (List.map (fun j ↦
          (((⟨min (nthUnaryToken bs (6 * j + 1)) (V₀ - 1), by omega⟩ : Fin V₀),
              decide (nthUnaryToken bs (6 * j + 2) = 1)),
           ((⟨min (nthUnaryToken bs (6 * j + 3)) (V₀ - 1), by omega⟩ : Fin V₀),
              decide (nthUnaryToken bs (6 * j + 4) = 1)),
           ((⟨min (nthUnaryToken bs (6 * j + 5)) (V₀ - 1), by omega⟩ : Fin V₀),
              decide (nthUnaryToken bs (6 * j + 6) = 1))))
          (List.range Φ.clauses.length)) ≍ Φ.clauses from hheq _ hV hpos'
    rintro V₀ rfl _
    rw [heq_eq_eq]
    refine List.ext_getElem (by simp) fun j hj1 hj2 ↦ ?_
    simp only [List.getElem_map, List.getElem_range]
    have htok6 : ∀ (cs : List (ThreeSATClause Φ.numVars)) (k r : ℕ), r < 6 →
        (hk : k < cs.length) →
        (cs.flatMap fun c ↦
          [c.1.1.1, cond c.1.2 1 0, c.2.1.1.1, cond c.2.1.2 1 0,
           c.2.2.1.1, cond c.2.2.2 1 0]).getD (6 * k + r) 0 =
        ([cs[k].1.1.1, cond cs[k].1.2 1 0, cs[k].2.1.1.1, cond cs[k].2.1.2 1 0,
          cs[k].2.2.1.1, cond cs[k].2.2.2 1 0]).getD r 0 := by
      intro cs
      induction cs with
      | nil => intro _ _ _ hk; simp at hk
      | cons c cs ih =>
        intro k r hr hk
        rw [List.flatMap_cons]
        cases k with
        | zero =>
          simp only [Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
          rw [List.getD_append _ _ _ _ (by simp; omega)]
        | succ k' =>
          simp only [List.length_cons] at hk
          rw [List.getD_append_right _ _ _ _ (by simp; omega)]
          have hsub : 6 * (k' + 1) + r - 6 = 6 * k' + r := by omega
          simp only [List.length_cons, List.length_nil, Nat.reduceAdd, hsub,
            List.getElem_cons_succ]
          exact ih k' r hr (by omega)
    have hget : ∀ (r : ℕ), r < 6 →
        nthUnaryToken bs (6 * j + (r + 1)) =
        ([Φ.clauses[j].1.1.1, cond Φ.clauses[j].1.2 1 0,
          Φ.clauses[j].2.1.1.1, cond Φ.clauses[j].2.1.2 1 0,
          Φ.clauses[j].2.2.1.1, cond Φ.clauses[j].2.2.2 1 0]).getD r 0 := by
      intro r hr
      dsimp only [bs]
      rw [hflat, nthUnaryToken_flatMap_encodeUnaryNat,
        show 6 * j + (r + 1) = (6 * j + r) + 1 by omega, List.getD_cons_succ]
      exact htok6 Φ.clauses j r hr hj2
    have hpol : ∀ b : Bool, decide ((cond b 1 0 : ℕ) = 1) = b := fun b ↦ by cases b <;> rfl
    have h1 := hget 0 (by decide); simp only [List.getD_cons_zero] at h1
    have h2 := hget 1 (by decide); simp only [List.getD_cons_succ, List.getD_cons_zero] at h2
    have h3 := hget 2 (by decide); simp only [List.getD_cons_succ, List.getD_cons_zero] at h3
    have h4 := hget 3 (by decide); simp only [List.getD_cons_succ, List.getD_cons_zero] at h4
    have h5 := hget 4 (by decide); simp only [List.getD_cons_succ, List.getD_cons_zero] at h5
    have h6 := hget 5 (by decide); simp only [List.getD_cons_succ, List.getD_cons_zero] at h6
    refine Prod.ext (Prod.ext (Fin.ext ?_) ?_)
      (Prod.ext (Prod.ext (Fin.ext ?_) ?_) (Prod.ext (Fin.ext ?_) ?_))
    · dsimp only; rw [h1]; exact Nat.min_eq_left (by have := Φ.clauses[j].1.1.2; omega)
    · dsimp only; rw [h2, hpol]
    · dsimp only; rw [h3]; exact Nat.min_eq_left (by have := Φ.clauses[j].2.1.1.2; omega)
    · dsimp only; rw [h4, hpol]
    · dsimp only; rw [h5]; exact Nat.min_eq_left (by have := Φ.clauses[j].2.2.1.2; omega)
    · dsimp only; rw [h6, hpol]
  · have h0 : Φ.numVars = 0 := by omega
    have hpos' : ¬ 0 < nthUnaryToken bs 0 := by dsimp only [bs]; rw [hV]; omega
    simp only [hpos', ↓reduceDIte]
    refine ThreeSATInstance.ext h0.symm ?_
    cases Φ with
    | mk nv cs =>
      dsimp only at h0
      subst h0
      rw [heq_eq_eq]
      cases cs with
      | nil => rfl
      | cons c _ => exact Fin.elim0 c.1.1

private lemma computableInPolyTime_decodeThreeSATFromBoolList :
    ComputableInPolyTime (id : List Bool → List Bool) encodeThreeSAT
      decodeThreeSATFromBoolList := by
  have hid := computableInPolyTime_id (id : List Bool → List Bool)
  have hV : ComputableInPolyTime (id : List Bool → List Bool) unaryUnit
      (fun bs ↦ nthUnaryToken bs 0) :=
    (hid.prodMk (computableInPolyTime_const _ unaryUnit 0)).comp
      computableInPolyTime_nthUnaryToken
  have hfb : ComputableInPolyTime (id : List Bool → List Bool) unaryUnit
      (fun bs ↦ falseBefore bs bs.length) :=
    (hid.prodMk (computableInPolyTime_length (id : List Bool → List Bool))).comp
      computableInPolyTime_falseBefore
  have hM : ComputableInPolyTime (id : List Bool → List Bool) unaryUnit
      (fun bs ↦ (falseBefore bs bs.length - 1) / 6) :=
    (((hfb.prodMk (computableInPolyTime_const _ unaryUnit 1)).comp
      computableInPolyTime_sub_unary).prodMk
      (computableInPolyTime_const _ unaryUnit 6)).comp computableInPolyTime_div_unary
  have hp1 := computableInPolyTime_fst (id : List Bool → List Bool) unaryUnit
  have hp2 := computableInPolyTime_snd (id : List Bool → List Bool) unaryUnit
  have htokOff : ∀ off : ℕ, ComputableInPolyTime
      (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit
      (fun p ↦ nthUnaryToken p.1 (6 * p.2 + off)) := fun off ↦ by
    have hmul := ((computableInPolyTime_const _ unaryUnit 6).prodMk hp2).comp
      computableInPolyTime_mul_unary
    have hidx := (hmul.prodMk (computableInPolyTime_const _ unaryUnit off)).comp
      computableInPolyTime_add_unary
    exact (hp1.prodMk hidx).comp computableInPolyTime_nthUnaryToken
  have hvarTok : ∀ off : ℕ, ComputableInPolyTime
      (encodeProdList (id : List Bool → List Bool) unaryUnit) (id : List Bool → List Bool)
      (fun p ↦ encodeUnaryNat (min (nthUnaryToken p.1 (6 * p.2 + off))
        (nthUnaryToken p.1 0 - 1))) := fun off ↦ by
    have ht := htokOff off
    have hv1 := ((hp1.comp hV).prodMk (computableInPolyTime_const _ unaryUnit 1)).comp
      computableInPolyTime_sub_unary
    have hmin : ComputableInPolyTime
        (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit
        (fun p ↦ min (nthUnaryToken p.1 (6 * p.2 + off)) (nthUnaryToken p.1 0 - 1)) :=
      (ComputableInPolyTime.ite ((ht.prodMk hv1).comp computableInPolyTime_le_unary)
        ht hv1).of_eq fun p ↦ by
        dsimp only [Function.comp_apply]
        by_cases h : nthUnaryToken p.1 (6 * p.2 + off) ≤ nthUnaryToken p.1 0 - 1 <;>
          simp [h, Nat.min_def]
    exact hmin.comp computableInPolyTime_encodeUnaryNat
  have hpolTok : ∀ off : ℕ, ComputableInPolyTime
      (encodeProdList (id : List Bool → List Bool) unaryUnit) (id : List Bool → List Bool)
      (fun p ↦ encodeUnaryNat (cond (decide (nthUnaryToken p.1 (6 * p.2 + off) = 1)) 1 0)) :=
    fun off ↦ by
      have heq1 := ((htokOff off).prodMk (computableInPolyTime_const _ unaryUnit 1)).comp
        computableInPolyTime_eq_unary
      exact (ComputableInPolyTime.ite heq1
        (computableInPolyTime_const _ (id : List Bool → List Bool) (encodeUnaryNat 1))
        (computableInPolyTime_const _ (id : List Bool → List Bool) (encodeUnaryNat 0))).of_eq
        fun p ↦ by
          dsimp only [Function.comp_apply]
          by_cases h : nthUnaryToken p.1 (6 * p.2 + off) = 1 <;> simp [h]
  have hrow :=
    ((((((hvarTok 1).prodMk (hpolTok 2)).comp computableInPolyTime_list_append).prodMk
      (hvarTok 3)).comp computableInPolyTime_list_append).prodMk
      ((((hpolTok 4).prodMk (hvarTok 5)).comp computableInPolyTime_list_append).prodMk
        (hpolTok 6) |>.comp computableInPolyTime_list_append)).comp
      computableInPolyTime_list_append
  have hpos := ((hV.comp computableInPolyTime_encodeUnaryNat).prodMk
    (ComputableInPolyTime.build_flatMap_bool hM hrow)).comp computableInPolyTime_list_append
  have hzero := computableInPolyTime_const (id : List Bool → List Bool)
    (id : List Bool → List Bool) (encodeUnaryNat 0)
  have hcond := ((computableInPolyTime_const (id : List Bool → List Bool) unaryUnit 0).prodMk
    hV).comp computableInPolyTime_lt_unary
  refine (ComputableInPolyTime.ite hcond hpos hzero).of_encode_eq fun bs ↦ ?_
  dsimp only [decodeThreeSATFromBoolList, Function.comp_apply]
  by_cases h : 0 < nthUnaryToken bs 0
  · simp [h, encodeThreeSAT_def, List.flatMap_map, List.append_assoc]
  · simp [h, encodeThreeSAT_def]

/-- If `(yes, no)` over `(α, ea)` (`ea : α → List Bool`) is both
`PaperLib.Complexity.PromiseCSP.IsPromiseNPHard` and `PromiseInP` and `List Bool` embeds as a
polynomial-time retract into `(α, ea)`, then `threeSATLanguage` lies in `InP encodeThreeSAT`. -/
theorem inP_threeSATLanguage_of_boolRetract_isPromiseNPHard_of_promiseInP {α : Type}
    {ea : α → List Bool} {yes no : Set α}
    (hhard : PaperLib.Complexity.PromiseCSP.IsPromiseNPHard ea yes no)
    (hp : PromiseInP ea yes no)
    (embed : List Bool → α) (retract : α → List Bool)
    (hembed : ComputableInPolyTime (id : List Bool → List Bool) ea embed)
    (hretract : ComputableInPolyTime ea (id : List Bool → List Bool) retract)
    (hret : ∀ w : List Bool, retract (embed w) = w) :
    InP encodeThreeSAT threeSATLanguage := by
  have hdec : ComputableInPolyTime ea encodeThreeSAT
      (fun x ↦ decodeThreeSATFromBoolList (retract x)) :=
    hretract.comp computableInPolyTime_decodeThreeSATFromBoolList
  have hpull_red : PolyTimeManyOneReducible ea encodeThreeSAT
      {x : α | decodeThreeSATFromBoolList (retract x) ∈ threeSATLanguage} threeSATLanguage :=
    polyTimeManyOneReducible_iff.mpr ⟨_, hdec, fun _ ↦ Iff.rfl⟩
  have hpull_np : InNP ea {x : α | decodeThreeSATFromBoolList (retract x) ∈ threeSATLanguage} :=
    threeSATLanguage_inNP.of_manyOneReducible hpull_red
  have hpull_inP : InP ea {x : α | decodeThreeSATFromBoolList (retract x) ∈ threeSATLanguage} :=
    inP_of_isPromiseNPHard_of_promiseInP hhard hp hpull_np
  have henc_red : PolyTimeManyOneReducible encodeThreeSAT ea threeSATLanguage
      {x : α | decodeThreeSATFromBoolList (retract x) ∈ threeSATLanguage} :=
    polyTimeManyOneReducible_iff.mpr
      ⟨fun Φ ↦ embed (encodeThreeSAT Φ), threeSAT_encode_id.comp hembed, fun Φ ↦ by
        change Φ ∈ threeSATLanguage ↔
          decodeThreeSATFromBoolList (retract (embed (encodeThreeSAT Φ))) ∈ threeSATLanguage
        rw [hret, decodeThreeSATFromBoolList_encodeThreeSAT]⟩
  exact hpull_inP.of_manyOneReducible henc_red

/-- Specialization of `inP_threeSATLanguage_of_boolRetract_isPromiseNPHard_of_promiseInP` to
`FinRelInstance r` (`1 ≤ r`). -/
theorem inP_threeSATLanguage_of_finRel_isPromiseNPHard_of_promiseInP {r : ℕ} (hr : 1 ≤ r)
    {yes no : Set (FinRelInstance r)}
    (hhard : PaperLib.Complexity.PromiseCSP.IsPromiseNPHard (encodeFinRelInstance r) yes no)
    (hp : PromiseInP (encodeFinRelInstance r) yes no) :
    InP encodeThreeSAT threeSATLanguage :=
  inP_threeSATLanguage_of_boolRetract_isPromiseNPHard_of_promiseInP hhard hp
    (embedBoolListToFinRel r) (retractFinRelToBoolList hr)
    (computableInPolyTime_embedBoolListToFinRel r)
    (computableInPolyTime_retractFinRelToBoolList hr)
    (retractFinRelToBoolList_embedBoolListToFinRel hr)

/-! ### Section 2: Decision and Search PCSPs and Homomorphic Relaxation -/

/-- Yes-instances of $\mathrm{PCSP}(\mathcal{A}, \mathcal{B})$: instances admitting a
homomorphism to `𝒜`. -/
def pcspYes {A : Type*} {r : ℕ} (𝒜 : RelStruct A r) : Set (FinRelInstance r) :=
  {I | HasRelHom I.toRelStruct 𝒜}

lemma pcspYes_def {A : Type*} {r : ℕ} (𝒜 : RelStruct A r) :
    pcspYes 𝒜 = {I | HasRelHom I.toRelStruct 𝒜} := by rfl

@[simp, grind =]
lemma mem_pcspYes_iff {A : Type*} {r : ℕ} {𝒜 : RelStruct A r} {I : FinRelInstance r} :
    I ∈ pcspYes 𝒜 ↔ HasRelHom I.toRelStruct 𝒜 := Iff.rfl

/-- No-instances of $\mathrm{PCSP}(\mathcal{A}, \mathcal{B})$: instances admitting no
homomorphism to `ℬ`. -/
def pcspNo {B : Type*} {r : ℕ} (ℬ : RelStruct B r) : Set (FinRelInstance r) :=
  {I | ¬ HasRelHom I.toRelStruct ℬ}

lemma pcspNo_def {B : Type*} {r : ℕ} (ℬ : RelStruct B r) :
    pcspNo ℬ = {I | ¬ HasRelHom I.toRelStruct ℬ} := by rfl

@[simp, grind =]
lemma mem_pcspNo_iff {B : Type*} {r : ℕ} {ℬ : RelStruct B r} {I : FinRelInstance r} :
    I ∈ pcspNo ℬ ↔ ¬ HasRelHom I.toRelStruct ℬ := Iff.rfl

/-- Whenever `HasRelHom 𝒜 ℬ`, the yes- and no-sets of $\mathrm{PCSP}(\mathcal{A}, \mathcal{B})$
are disjoint. -/
theorem disjoint_pcspYes_pcspNo {A B : Type*} {r : ℕ} {𝒜 : RelStruct A r} {ℬ : RelStruct B r}
    (hAB : HasRelHom 𝒜 ℬ) : Disjoint (pcspYes 𝒜) (pcspNo ℬ) :=
  Set.disjoint_left.mpr fun _ hA hB ↦ mem_pcspNo_iff.mp hB ((mem_pcspYes_iff.mp hA).trans hAB)

/-- Canonical unary bit-string encoding of a finite colouring `c : Fin n → Fin l`. -/
def encodeFinColoring {n l : ℕ} (c : Fin n → Fin l) : List Bool :=
  (List.finRange n).flatMap fun v ↦ encodeUnaryNat (c v).1

lemma encodeFinColoring_def {n l : ℕ} (c : Fin n → Fin l) :
    encodeFinColoring c = (List.finRange n).flatMap fun v ↦ encodeUnaryNat (c v).1 := by rfl

/-- Canonical total decoder reconstructing `Option (Fin n → Fin l)` from a unary token stream `w`.
Returns `some Fin.elim0` when `n = 0`, `some (fun v ↦ ⟨min (nthUnaryToken w v.1) (l - 1), _⟩)`
when `n > 0` and `l > 0`, and `none` when `n > 0` and `l = 0`. -/
def decodeFinColoring (l n : ℕ) (w : List Bool) : Option (Fin n → Fin l) :=
  if hn : n = 0 then
    some fun v ↦ (Nat.not_lt_zero v.1 (hn ▸ v.2)).elim
  else if hl : 0 < l then
    some fun v ↦ ⟨min (nthUnaryToken w v.1) (l - 1), by omega⟩
  else
    none

lemma decodeFinColoring_def (l n : ℕ) (w : List Bool) :
    decodeFinColoring l n w =
      if hn : n = 0 then
        some fun v ↦ (Nat.not_lt_zero v.1 (hn ▸ v.2)).elim
      else if hl : 0 < l then
        some fun v ↦ ⟨min (nthUnaryToken w v.1) (l - 1), by omega⟩
      else
        none := by rfl

/-- `decodeFinColoring` left-inverts `encodeFinColoring` on every `c : Fin n → Fin l`. -/
@[simp, grind =]
theorem decodeFinColoring_encodeFinColoring {n l : ℕ} (c : Fin n → Fin l) :
    decodeFinColoring l n (encodeFinColoring c) = some c := by
  dsimp only [decodeFinColoring]
  by_cases hn : n = 0
  · subst hn
    simp only [↓reduceDIte, Option.some.injEq]
    funext v
    exact Fin.elim0 v
  · have hl : 0 < l := by
      have hv0 : Fin n := ⟨0, by omega⟩
      exact Nat.zero_le (c hv0).1 |>.trans_lt (c hv0).2
    simp only [hn, hl, ↓reduceDIte, Option.some.injEq]
    funext v
    apply Fin.ext
    dsimp only
    have hflat : encodeFinColoring c =
        ((List.finRange n).map fun u ↦ (c u).1).flatMap encodeUnaryNat := by
      rw [encodeFinColoring_def, List.flatMap_map]
    rw [hflat, nthUnaryToken_flatMap_encodeUnaryNat]
    have hget : ((List.finRange n).map fun u ↦ (c u).1).getD v.1 0 = (c v).1 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by rw [List.length_finRange]; exact v.2)]
      simp
    rw [hget]
    exact Nat.min_eq_left (by have := (c v).2; omega)

/-- Search-version polynomial-time solvability of $\mathrm{PCSP}(\mathcal{A}, \mathcal{B})$:
there exists a polynomial-time algorithm `solve` outputting an encoded `l`-colouring that decodes
to a valid homomorphism `I.toRelStruct → ℬ` on every yes-instance `I ∈ pcspYes 𝒜`. -/
def PCSPSearchInP {k l r : ℕ} (𝒜 : RelStruct (Fin k) r) (ℬ : RelStruct (Fin l) r) : Prop :=
  ∃ solve : FinRelInstance r → List Bool,
    ComputableInPolyTime (encodeFinRelInstance r) (id : List Bool → List Bool) solve ∧
    ∀ I ∈ pcspYes 𝒜,
      ∃ c : Fin I.numVerts → Fin l,
        decodeFinColoring l I.numVerts (solve I) = some c ∧ IsRelHom I.toRelStruct ℬ c

lemma pcspSearchInP_def {k l r : ℕ} (𝒜 : RelStruct (Fin k) r) (ℬ : RelStruct (Fin l) r) :
    PCSPSearchInP 𝒜 ℬ =
      (∃ solve : FinRelInstance r → List Bool,
        ComputableInPolyTime (encodeFinRelInstance r) (id : List Bool → List Bool) solve ∧
        ∀ I ∈ pcspYes 𝒜,
          ∃ c : Fin I.numVerts → Fin l,
            decodeFinColoring l I.numVerts (solve I) = some c ∧ IsRelHom I.toRelStruct ℬ c) := by
  rfl

@[simp, grind =]
lemma pcspSearchInP_iff {k l r : ℕ} {𝒜 : RelStruct (Fin k) r} {ℬ : RelStruct (Fin l) r} :
    PCSPSearchInP 𝒜 ℬ ↔
      ∃ solve : FinRelInstance r → List Bool,
        ComputableInPolyTime (encodeFinRelInstance r) (id : List Bool → List Bool) solve ∧
        ∀ I ∈ pcspYes 𝒜,
          ∃ c : Fin I.numVerts → Fin l,
            decodeFinColoring l I.numVerts (solve I) = some c ∧ IsRelHom I.toRelStruct ℬ c :=
  Iff.rfl

/-- Decision reduces to search for $\mathrm{PCSP}(\mathcal{A}, \mathcal{B})$ (`1 ≤ r`): any
polynomial-time search solver yields a polynomial-time decision procedure (`PromiseInP`) by
running `solve` and verifying all constraint tuples against `ℬ.rel`. -/
theorem promiseInP_of_pcspSearchInP {k l r : ℕ} (hr : 1 ≤ r)
    {𝒜 : RelStruct (Fin k) r} {ℬ : RelStruct (Fin l) r}
    (hsearch : PCSPSearchInP 𝒜 ℬ) :
    PromiseInP (encodeFinRelInstance r) (pcspYes 𝒜) (pcspNo ℬ) := by
  classical
  rcases pcspSearchInP_iff.mp hsearch with ⟨solve, hsolve, hspec⟩
  by_cases hl : 0 < l
  · let validTuples : List (Fin r → Fin l) :=
      (Finset.univ.filter (fun x : Fin r → Fin l ↦ x ∈ ℬ.rel)).toList
    let pairEnc := encodeProdList (encodeFinRelInstance r) (id : List Bool → List Bool)
    have hpI := computableInPolyTime_fst (encodeFinRelInstance r) (id : List Bool → List Bool)
    have hpW := computableInPolyTime_snd (encodeFinRelInstance r) (id : List Bool → List Bool)
    have hE := hpI.comp (computableInPolyTime_numTuples hr)
    let stepEnc := encodeProdList pairEnc unaryUnit
    have hsP := computableInPolyTime_fst pairEnc unaryUnit
    have hsM := computableInPolyTime_snd pairEnc unaryUnit
    have hsI := hsP.comp hpI
    have hsW := hsP.comp hpW
    have hcolAt : ∀ i : Fin r, ComputableInPolyTime stepEnc unaryUnit
        (fun z ↦ min (nthUnaryToken z.1.2
          ((z.1.1.tuples[z.2]?.map fun t ↦ (t i).1).getD 0)) (l - 1)) := fun i ↦ by
      have hvi := (hsI.prodMk hsM).comp (computableInPolyTime_tupleCoord i)
      have htok := (hsW.prodMk hvi).comp computableInPolyTime_nthUnaryToken
      have hl1 := computableInPolyTime_const stepEnc unaryUnit (l - 1)
      exact (ComputableInPolyTime.ite ((htok.prodMk hl1).comp computableInPolyTime_le_unary)
        htok hl1).of_eq fun z ↦ by
        dsimp only [Function.comp_apply]
        by_cases h : nthUnaryToken z.1.2 ((z.1.1.tuples[z.2]?.map fun t ↦ (t i).1).getD 0) ≤
            l - 1 <;> simp [h, Nat.min_def]
    have hmatchTuple : ∀ x : Fin r → Fin l, ComputableInPolyTime stepEnc encodeBool
        (fun z ↦ (List.finRange r).all fun i ↦
          decide (min (nthUnaryToken z.1.2
            ((z.1.1.tuples[z.2]?.map fun t ↦ (t i).1).getD 0)) (l - 1) = (x i).1)) := fun x ↦ by
      have hrec : ∀ is : List (Fin r), ComputableInPolyTime stepEnc encodeBool
          (fun z ↦ is.all fun i ↦
            decide (min (nthUnaryToken z.1.2
              ((z.1.1.tuples[z.2]?.map fun t ↦ (t i).1).getD 0)) (l - 1) = (x i).1)) := by
        intro is
        induction is with
        | nil => exact computableInPolyTime_const stepEnc encodeBool true
        | cons i is' ih =>
          have heqi := ((hcolAt i).prodMk
            (computableInPolyTime_const stepEnc unaryUnit (x i).1)).comp
            computableInPolyTime_eq_unary
          exact (heqi.and ih).of_eq fun _ ↦ rfl
      exact hrec (List.finRange r)
    have hmemValid : ComputableInPolyTime stepEnc encodeBool
        (fun z ↦ validTuples.any fun x ↦ (List.finRange r).all fun i ↦
          decide (min (nthUnaryToken z.1.2
            ((z.1.1.tuples[z.2]?.map fun t ↦ (t i).1).getD 0)) (l - 1) = (x i).1)) := by
      have hrec : ∀ xs : List (Fin r → Fin l), ComputableInPolyTime stepEnc encodeBool
          (fun z ↦ xs.any fun x ↦ (List.finRange r).all fun i ↦
            decide (min (nthUnaryToken z.1.2
              ((z.1.1.tuples[z.2]?.map fun t ↦ (t i).1).getD 0)) (l - 1) = (x i).1)) := by
        intro xs
        induction xs with
        | nil => exact computableInPolyTime_const stepEnc encodeBool false
        | cons x xs' ih => exact ((hmatchTuple x).or ih).of_eq fun _ ↦ rfl
      exact hrec validTuples
    have hchk : ComputableInPolyTime pairEnc encodeBool
        (fun p ↦ (List.range p.1.tuples.length).all fun m ↦
          validTuples.any fun x ↦ (List.finRange r).all fun i ↦
            decide (min (nthUnaryToken p.2
              ((p.1.tuples[m]?.map fun t ↦ (t i).1).getD 0)) (l - 1) = (x i).1)) :=
      (hE.forall_lt hmemValid).of_eq fun _ ↦ rfl
    let decFn : FinRelInstance r → Bool := fun I ↦
      (List.range I.tuples.length).all fun m ↦
        validTuples.any fun x ↦ (List.finRange r).all fun i ↦
          decide (min (nthUnaryToken (solve I)
            ((I.tuples[m]?.map fun t ↦ (t i).1).getD 0)) (l - 1) = (x i).1)
    have hdec_poly : ComputableInPolyTime (encodeFinRelInstance r) encodeBool decFn :=
      ((computableInPolyTime_id (encodeFinRelInstance r)).prodMk hsolve).comp hchk
    have hdec_iff : ∀ I : FinRelInstance r, decFn I = true ↔
        IsRelHom I.toRelStruct ℬ
          (fun v ↦ ⟨min (nthUnaryToken (solve I) v.1) (l - 1), by omega⟩) := by
      intro I
      simp only [decFn, List.all_eq_true, List.mem_range, List.any_eq_true, List.mem_finRange,
        decide_eq_true_eq, isRelHom_iff, FinRelInstance.mem_toRelStruct_iff]
      constructor
      · intro hall t ht
        obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp ht
        obtain ⟨x, hx_mem, hx_eq⟩ := hall m hm
        have hx_rel : x ∈ ℬ.rel := (Finset.mem_filter.mp (Finset.mem_toList.mp hx_mem)).2
        have hfun_eq : (fun i : Fin r ↦
            (⟨min (nthUnaryToken (solve I) (I.tuples[m] i).1) (l - 1), by omega⟩ : Fin l)) = x := by
          ext i
          have hi := hx_eq i trivial
          rw [List.getElem?_eq_getElem hm] at hi
          simpa using hi
        rwa [hfun_eq]
      · intro hhom m hm
        let x : Fin r → Fin l := fun i ↦
          ⟨min (nthUnaryToken (solve I) (I.tuples[m] i).1) (l - 1), by omega⟩
        have hx_rel : x ∈ ℬ.rel := hhom (I.tuples[m]) (List.getElem_mem hm)
        refine ⟨x, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx_rel⟩),
          fun i _ ↦ ?_⟩
        rw [List.getElem?_eq_getElem hm]
        rfl
    refine promiseInP_iff.mpr ⟨decFn, hdec_poly, ?_, ?_⟩
    · intro I hI
      obtain ⟨c, hdec_c, hhom_c⟩ := hspec I hI
      rw [hdec_iff]
      by_cases hn0 : I.numVerts = 0
      · rw [isRelHom_iff]
        intro t _
        have := (t ⟨0, hr⟩).2
        omega
      · dsimp only [decodeFinColoring] at hdec_c
        simp only [hn0, hl, ↓reduceDIte, Option.some.injEq] at hdec_c
        rwa [hdec_c]
    · intro I hI
      cases hd : decFn I with
      | false => rfl
      | true => exact (mem_pcspNo_iff.mp hI (hasRelHom_iff.mpr ⟨_, (hdec_iff I).mp hd⟩)).elim
  · have hl0 : l = 0 := by omega
    subst hl0
    have hV0 : ComputableInPolyTime (encodeFinRelInstance r) encodeBool
        (fun I ↦ decide (I.numVerts = 0)) :=
      ((computableInPolyTime_numVerts r).prodMk
        (computableInPolyTime_const _ unaryUnit 0)).comp computableInPolyTime_eq_unary
    refine promiseInP_iff.mpr ⟨fun I ↦ decide (I.numVerts = 0), hV0, ?_, ?_⟩
    · intro I hI
      obtain ⟨c, hdec_c, _⟩ := hspec I hI
      by_cases hn0 : I.numVerts = 0
      · exact decide_eq_true hn0
      · simp [decodeFinColoring, hn0] at hdec_c
    · intro I hI
      by_cases hn0 : I.numVerts = 0
      · exfalso
        apply mem_pcspNo_iff.mp hI
        refine hasRelHom_iff.mpr ⟨fun v ↦ by have := v.2; omega, ?_⟩
        rw [isRelHom_iff]
        intro t _
        have := (t ⟨0, hr⟩).2
        omega
      · exact decide_eq_false hn0

/-- Homomorphic relaxation (`𝒜 → 𝒜'` and `ℬ' → ℬ`) yields a polynomial-time promise reduction
`PCSP(𝒜, ℬ) ≤_p PCSP(𝒜', ℬ')` via the identity map. -/
theorem polyTimePromiseReducible_of_hom {A B A' B' : Type*} {r : ℕ}
    {𝒜 : RelStruct A r} {ℬ : RelStruct B r}
    {𝒜' : RelStruct A' r} {ℬ' : RelStruct B' r}
    (hAA' : HasRelHom 𝒜 𝒜') (hB'B : HasRelHom ℬ' ℬ) :
    PolyTimePromiseReducible (encodeFinRelInstance r) (encodeFinRelInstance r)
      (pcspYes 𝒜) (pcspNo ℬ) (pcspYes 𝒜') (pcspNo ℬ') :=
  polyTimePromiseReducible_iff.mpr
    ⟨id, computableInPolyTime_id (encodeFinRelInstance r),
      fun _ hI ↦ (mem_pcspYes_iff.mp hI).trans hAA',
      fun _ hI hIB' ↦ mem_pcspNo_iff.mp hI ((mem_pcspYes_iff.mp hIB').trans hB'B)⟩

/-- Polynomial-time decision tractability (`PromiseInP`) transfers downward under homomorphic
relaxation. -/
theorem promiseInP_of_hom {A B A' B' : Type*} {r : ℕ}
    {𝒜 : RelStruct A r} {ℬ : RelStruct B r}
    {𝒜' : RelStruct A' r} {ℬ' : RelStruct B' r}
    (hAA' : HasRelHom 𝒜 𝒜') (hB'B : HasRelHom ℬ' ℬ)
    (hP : PromiseInP (encodeFinRelInstance r) (pcspYes 𝒜') (pcspNo ℬ')) :
    PromiseInP (encodeFinRelInstance r) (pcspYes 𝒜) (pcspNo ℬ) :=
  hP.of_reducible (polyTimePromiseReducible_of_hom hAA' hB'B)

private lemma computableInPolyTime_boundedNatLookup (m : ℕ) (f : ℕ → ℕ) (dflt : ℕ) :
    ComputableInPolyTime unaryUnit unaryUnit (fun raw ↦ if raw < m then f raw else dflt) := by
  induction m with
  | zero =>
    exact (computableInPolyTime_const unaryUnit unaryUnit dflt).of_eq fun raw ↦ by simp
  | succ m ih =>
    have heq := ((computableInPolyTime_id unaryUnit).prodMk
      (computableInPolyTime_const unaryUnit unaryUnit m)).comp computableInPolyTime_eq_unary
    exact (ComputableInPolyTime.ite heq
      (computableInPolyTime_const unaryUnit unaryUnit (f m)) ih).of_eq fun raw ↦ by
      dsimp only [Function.comp_apply, id_eq]
      by_cases hrm : raw = m
      · subst hrm; simp
      · have hlt_iff : (raw < m + 1) ↔ (raw < m) := by omega
        simp [hrm, hlt_iff]

/-- Polynomial-time search tractability (`PCSPSearchInP`) transfers downward under homomorphic
relaxation (`𝒜 → 𝒜'` and `ℬ' → ℬ`). -/
theorem pcspSearchInP_of_hom {k l k' l' r : ℕ}
    {𝒜 : RelStruct (Fin k) r} {ℬ : RelStruct (Fin l) r}
    {𝒜' : RelStruct (Fin k') r} {ℬ' : RelStruct (Fin l') r}
    (hAA' : HasRelHom 𝒜 𝒜') (hB'B : HasRelHom ℬ' ℬ)
    (hS : PCSPSearchInP 𝒜' ℬ') :
    PCSPSearchInP 𝒜 ℬ := by
  rcases hasRelHom_iff.mp hB'B with ⟨g, hg⟩
  rcases pcspSearchInP_iff.mp hS with ⟨solve', hsolve', hspec'⟩
  by_cases hl' : 0 < l'
  · let gNat : ℕ → ℕ := fun raw ↦
      if h : raw < l' then (g ⟨raw, h⟩).1 else (g ⟨l' - 1, by omega⟩).1
    have hgNat_poly : ComputableInPolyTime unaryUnit unaryUnit gNat :=
      (computableInPolyTime_boundedNatLookup l'
        (fun raw ↦ if h : raw < l' then (g ⟨raw, h⟩).1 else 0)
        (g ⟨l' - 1, by omega⟩).1).of_eq fun raw ↦ by
        dsimp only [gNat]
        by_cases h : raw < l' <;> simp [h]
    have hp1 := computableInPolyTime_fst (encodeFinRelInstance r) unaryUnit
    have hp2 := computableInPolyTime_snd (encodeFinRelInstance r) unaryUnit
    have htok := ((hp1.comp hsolve').prodMk hp2).comp computableInPolyTime_nthUnaryToken
    have hchunk := (htok.comp hgNat_poly).comp computableInPolyTime_encodeUnaryNat
    let solve : FinRelInstance r → List Bool := fun I ↦
      (List.range I.numVerts).flatMap fun v ↦
        encodeUnaryNat (gNat (nthUnaryToken (solve' I) v))
    have hsolve_poly : ComputableInPolyTime (encodeFinRelInstance r)
        (id : List Bool → List Bool) solve :=
      ((computableInPolyTime_numVerts r).build_flatMap_bool hchunk).of_eq fun _ ↦ rfl
    refine pcspSearchInP_iff.mpr ⟨solve, hsolve_poly, fun I hI ↦ ?_⟩
    obtain ⟨c', hdec', hhom'⟩ := hspec' I ((mem_pcspYes_iff.mp hI).trans hAA')
    refine ⟨g ∘ c', ?_, hg.comp hhom'⟩
    by_cases hn0 : I.numVerts = 0
    · dsimp only [decodeFinColoring]
      simp only [hn0, ↓reduceDIte, Option.some.injEq]
      funext v
      exact (Nat.not_lt_zero v.1 (hn0 ▸ v.2)).elim
    · dsimp only [decodeFinColoring] at hdec'
      simp only [hn0, hl', ↓reduceDIte, Option.some.injEq] at hdec'
      have hsolve_eq : solve I = encodeFinColoring (g ∘ c') := by
        dsimp only [solve, encodeFinColoring]
        have hfr : List.range I.numVerts = (List.finRange I.numVerts).map Fin.val := by
          apply List.ext_getElem (by simp)
          intro m _ _
          simp
        rw [hfr, List.flatMap_map]
        refine List.flatMap_congr fun v _ ↦ ?_
        have hc'_v : c' v = ⟨min (nthUnaryToken (solve' I) v.1) (l' - 1), by omega⟩ := by
          rw [← hdec']
        dsimp only [Function.comp_apply, gNat]
        congr 1
        by_cases hlt : nthUnaryToken (solve' I) v.1 < l'
        · simp only [hlt, ↓reduceDIte]
          have hmin : min (nthUnaryToken (solve' I) v.1) (l' - 1) =
              nthUnaryToken (solve' I) v.1 :=
            Nat.min_eq_left (by omega)
          rw [hc'_v]
          congr 2
          exact Fin.ext hmin.symm
        · simp only [hlt, ↓reduceDIte]
          have hmin : min (nthUnaryToken (solve' I) v.1) (l' - 1) = l' - 1 :=
            Nat.min_eq_right (by omega)
          rw [hc'_v]
          congr 2
          exact Fin.ext hmin.symm
      rw [hsolve_eq, decodeFinColoring_encodeFinColoring]
  · refine pcspSearchInP_iff.mpr
      ⟨fun _ ↦ [], computableInPolyTime_const _ (id : List Bool → List Bool) [], fun I hI ↦ ?_⟩
    obtain ⟨c', _, hhom'⟩ := hspec' I ((mem_pcspYes_iff.mp hI).trans hAA')
    have hn0 : I.numVerts = 0 := by
      by_contra hne
      have hv0 : Fin I.numVerts := ⟨0, by omega⟩
      have := (c' hv0).2
      omega
    refine ⟨g ∘ c', ?_, hg.comp hhom'⟩
    dsimp only [decodeFinColoring]
    simp only [hn0, ↓reduceDIte, Option.some.injEq]
    funext v
    exact (Nat.not_lt_zero v.1 (hn0 ▸ v.2)).elim

end Computability
