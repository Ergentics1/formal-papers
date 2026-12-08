module

public import PaperLib.Computability.Complexity.PromiseCSP.Minors

import PaperLib.Computability.Complexity.Bipartite
import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge
import PaperLib.Computability.Complexity.PromiseCSP.Hardness
import PaperLib.Computability.Complexity.ThreeColoring
import CslibFrontier.Computability.Complexity.Problems.SAT
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListMap
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import Mathlib.Tactic.FinCases

/-!
# Chain-of-Minors $\mathrm{NP}$-Hardness Criterion and Graph Colouring Boundary Cases

Formalizes and proves under standard Lean axioms the Brandts–Wrochna–Živný bounded-size
chain-of-minors $\mathrm{NP}$-hardness criterion for promise constraint satisfaction problems
(Alex Brandts, Marcin Wrochna, and Stanislav Živný, "The complexity of promise SAT on
non-Boolean domains", *ACM Trans. Comput. Theory* 13(4), Art. 26, 2021, Theorem 4.1), together with
unconditional positive ($K_3$) and negative ($K_2$) base cases.

## Main declarations

- **Chain-of-minors $\mathrm{NP}$-hardness theorem & corollaries**:
  `Computability.brandts_wrochna_zivny_chain_hardness`,
  `Computability.isPromiseNPHard_pcsp_of_exists_chainMinorSelector`,
  `Computability.isPromiseNPHard_pcsp_of_hom_of_chainMinorSelector`.
- **$K_3$ 3-colouring base case**:
  `Computability.k3RelStruct`, `Computability.k3RelStruct_def`,
  `Computability.mem_k3RelStruct_iff`, `Computability.isPolymorphism_k3RelStruct_iff`,
  `Computability.hasChainMinorSelector_k3RelStruct`,
  `Computability.isPromiseNPHard_pcsp_k3RelStruct`.
- **$K_2$ 2-colouring sharpness case**:
  `Computability.k2RelStruct`, `Computability.k2RelStruct_def`,
  `Computability.mem_k2RelStruct_iff`, `Computability.majOddFin2`,
  `Computability.isPolymorphism_k2RelStruct_majOdd`,
  `Computability.not_hasChainMinorSelector_k2RelStruct`,
  `Computability.promiseInP_pcsp_k2RelStruct`.
-/

public section

namespace Computability

open PaperLib.Complexity.PromiseCSP

/-! ### Section 1: Brandts–Wrochna–Živný Chain-of-Minors Hardness Theorem -/

private def singleRelLang (r : ℕ) : FirstOrder.Language.{0, 0} where
  Functions := fun _ ↦ PEmpty
  Relations := fun n ↦ PLift (n = r)

private instance instIsRelationalSingleRelLang (r : ℕ) : (singleRelLang r).IsRelational :=
  fun _ ↦ ⟨fun f ↦ f.elim⟩

private def singleRelVocab (r : ℕ) : Cslib.Logic.Vocabulary (singleRelLang r) where
  count := 1
  symbol :=
    { toFun := fun _ ↦ ⟨r, ⟨rfl⟩⟩
      invFun := fun _ ↦ 0
      left_inv := fun i ↦ Subsingleton.elim _ _
      right_inv := fun ⟨_, ⟨hn⟩⟩ ↦ by subst hn; rfl }

@[instance_reducible]
private def singleRelStruct {A : Type} {r : ℕ} (𝒜 : RelStruct A r) :
    (singleRelLang r).Structure A where
  funMap := fun f ↦ f.elim
  RelMap := fun {_} h t ↦ (fun i : Fin r ↦ t (Fin.cast h.down.symm i)) ∈ 𝒜.rel

private def relHomToFOHom {A B : Type} {r : ℕ} {𝒜 : RelStruct A r} {ℬ : RelStruct B r}
    {f : A → B} (hf : IsRelHom 𝒜 ℬ f) :
    let _ := singleRelStruct 𝒜
    let _ := singleRelStruct ℬ
    (singleRelLang r).Hom A B := by
  let _ := singleRelStruct 𝒜
  let _ := singleRelStruct ℬ
  exact
    { toFun := f
      map_fun' := fun g ↦ g.elim
      map_rel' := fun {n} h t ht ↦ by
        rcases h with ⟨rfl⟩
        exact isRelHom_iff.mp hf t ht }

private def threeSATTokens (Φ : ThreeSATInstance) : List ℕ :=
  Φ.numVars :: Φ.clauses.flatMap fun c ↦
    [c.1.1.1, cond c.1.2 1 0, c.2.1.1.1, cond c.2.1.2 1 0, c.2.2.1.1, cond c.2.2.2 1 0]

private def threeSATToCNF (Φ : ThreeSATInstance) : Cslib.Logic.PL.CNF ℕ :=
  Φ.clauses.map fun c ↦ [(c.1.1.1, c.1.2), (c.2.1.1.1, c.2.1.2), (c.2.2.1.1, c.2.2.2)]

private def tokensToCNF (xs : List ℕ) : Cslib.Logic.PL.CNF ℕ :=
  (List.range ((xs.length - 1) / 6)).map fun j ↦
    [(xs.getD (6 * j + 1) 0, xs.getD (6 * j + 2) 0 == 1),
     (xs.getD (6 * j + 3) 0, xs.getD (6 * j + 4) 0 == 1),
     (xs.getD (6 * j + 5) 0, xs.getD (6 * j + 6) 0 == 1)]

private theorem tokensToCNF_threeSATTokens (Φ : ThreeSATInstance) :
    tokensToCNF (threeSATTokens Φ) = threeSATToCNF Φ := by
  let body := Φ.clauses.flatMap fun c ↦
    [c.1.1.1, cond c.1.2 1 0, c.2.1.1.1, cond c.2.1.2 1 0, c.2.2.1.1, cond c.2.2.2 1 0]
  have hlen : body.length = Φ.clauses.length * 6 := by
    simp [body, List.length_flatMap]
  have hdiv : ((threeSATTokens Φ).length - 1) / 6 = Φ.clauses.length := by
    change (body.length + 1 - 1) / 6 = Φ.clauses.length
    rw [Nat.add_sub_cancel, hlen, Nat.mul_div_cancel _ (by decide)]
  unfold tokensToCNF threeSATToCNF
  rw [hdiv]
  refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
  simp only [List.getElem_map, List.getElem_range]
  have hj' : j < Φ.clauses.length := by simpa using hj
  have hget : ∀ k < 6, (threeSATTokens Φ).getD (6 * j + (k + 1)) 0 =
      ([Φ.clauses[j].1.1.1, cond Φ.clauses[j].1.2 1 0,
        Φ.clauses[j].2.1.1.1, cond Φ.clauses[j].2.1.2 1 0,
        Φ.clauses[j].2.2.1.1, cond Φ.clauses[j].2.2.2 1 0]).getD k 0 := by
    intro k hk
    have hidx : 6 * j + (k + 1) = (j * 6 + k) + 1 := by omega
    rw [hidx, threeSATTokens, List.getD_cons_succ]
    exact PaperLib.Computability.getD_flatMap_const (m := 6) (fun _ ↦ rfl) Φ.clauses 0 hj' hk
  have h0 := hget 0 (by decide)
  have h1 := hget 1 (by decide)
  have h2 := hget 2 (by decide)
  have h3 := hget 3 (by decide)
  have h4 := hget 4 (by decide)
  have h5 := hget 5 (by decide)
  simp only [List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h2 h3 h4 h5
  rw [h0, h1, h2, h3, h4, h5]
  cases Φ.clauses[j].1.2 <;> cases Φ.clauses[j].2.1.2 <;> cases Φ.clauses[j].2.2.2 <;> rfl

private theorem threeSATToCNF_mem_SAT_iff (Φ : ThreeSATInstance) :
    threeSATToCNF Φ ∈ Cslib.Complexity.SAT ↔ Φ ∈ threeSATLanguage := by
  simp only [Cslib.Complexity.SAT, Set.mem_ofPred_eq, Cslib.Logic.PL.CNF.Satisfiable,
    Cslib.Logic.PL.CNF.eval_eq_true_iff, Cslib.Logic.PL.Clause.eval_eq_true_iff,
    threeSATToCNF, List.mem_map, mem_threeSATLanguage_iff, ThreeSATInstance.isSatisfiable_iff,
    ThreeSATClause.satisfies_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨fun v ↦ σ v.1, fun c hc ↦ ?_⟩
    rcases hσ _ ⟨c, hc, rfl⟩ with ⟨l, hl, hsat⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact Or.inl hsat
    · exact Or.inr (Or.inl hsat)
    · exact Or.inr (Or.inr hsat)
  · rintro ⟨τ, hτ⟩
    refine ⟨fun v ↦ if hv : v < Φ.numVars then τ ⟨v, hv⟩ else false, ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    rcases hτ c hc with h1 | h2 | h3
    · exact ⟨(c.1.1.1, c.1.2), by simp, by simp [c.1.1.2, h1]⟩
    · exact ⟨(c.2.1.1.1, c.2.1.2), by simp, by simp [c.2.1.1.2, h2]⟩
    · exact ⟨(c.2.2.1.1, c.2.2.2), by simp, by simp [c.2.2.1.2, h3]⟩

private theorem computableInPolyTime_threeSATToCNF :
    ComputableInPolyTime encodeThreeSAT Cslib.Complexity.encCNF threeSATToCNF := by
  have henc : ∀ Φ : ThreeSATInstance, encodeThreeSAT Φ =
      (threeSATTokens Φ).flatMap fun d ↦ List.replicate d true ++ [false] := fun Φ ↦ by
    rw [encodeThreeSAT_def, threeSATTokens, List.flatMap_cons, List.flatMap_assoc,
      encodeUnaryNat_def]
    congr 1
    refine List.flatMap_congr fun c _ ↦ ?_
    simp [encodeUnaryNat_def, List.append_assoc]
  have hbridge := PaperLib.Computability.HasCslibEncoding.of_unaryTokenList
    (eList := fun xs : List ℕ ↦ xs.flatMap fun d ↦ List.replicate d true ++ [false])
    fun _ ↦ rfl
  have htok : ComputableInPolyTime encodeThreeSAT
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary) threeSATTokens :=
    PaperLib.Computability.computableInPolyTime_reencode_along hbridge.to_cslib
      threeSATTokens henc fun _ ↦ rfl
  have hcnf : Turing.MultiTapeTM.ComputableInPolyTime tokensToCNF
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary) Cslib.Complexity.encCNF := by
    have hlen : Turing.MultiTapeTM.ComputableInPolyTime (fun xs : List ℕ ↦ (xs.length - 1) / 6)
        (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary) Turing.MultiTapeTM.encUnary :=
      Turing.MultiTapeTM.ComputableInPolyTime.unary_div'
        (Turing.MultiTapeTM.ComputableInPolyTime.unary_sub'
          (Turing.MultiTapeTM.ComputableInPolyTime.length_list Turing.MultiTapeTM.encUnary)
          (Turing.MultiTapeTM.ComputableInPolyTime.const 1))
        (Turing.MultiTapeTM.ComputableInPolyTime.const 6)
    have htokAt : ∀ k : ℕ, Turing.MultiTapeTM.ComputableInPolyTime
        (fun p : List ℕ × ℕ ↦ p.1.getD (6 * p.2 + k) 0)
        (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary)
          Turing.MultiTapeTM.encUnary)
        Turing.MultiTapeTM.encUnary := fun k ↦
      Turing.MultiTapeTM.ComputableInPolyTime.listGetDWithInput
        (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _)
        (Turing.MultiTapeTM.ComputableInPolyTime.unary_add'
          (Turing.MultiTapeTM.ComputableInPolyTime.unary_mul'
            (Turing.MultiTapeTM.ComputableInPolyTime.const 6)
            (Turing.MultiTapeTM.ComputableInPolyTime.snd _ _))
          (Turing.MultiTapeTM.ComputableInPolyTime.const k)) 0
    have hlit : ∀ k₁ k₂ : ℕ, Turing.MultiTapeTM.ComputableInPolyTime
        (fun p : List ℕ × ℕ ↦
          (p.1.getD (6 * p.2 + k₁) 0, p.1.getD (6 * p.2 + k₂) 0 == 1))
        (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary)
          Turing.MultiTapeTM.encUnary)
        (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encBool) :=
      fun k₁ k₂ ↦
        (Turing.MultiTapeTM.ComputableInPolyTime.unary_to_binary.comp (htokAt k₁)).prod
          (Turing.MultiTapeTM.ComputableInPolyTime.unary_beq (htokAt k₂)
            (Turing.MultiTapeTM.ComputableInPolyTime.const 1))
    have hclause : Turing.MultiTapeTM.ComputableInPolyTime
        (fun p : List ℕ × ℕ ↦
          [(p.1.getD (6 * p.2 + 1) 0, p.1.getD (6 * p.2 + 2) 0 == 1),
           (p.1.getD (6 * p.2 + 3) 0, p.1.getD (6 * p.2 + 4) 0 == 1),
           (p.1.getD (6 * p.2 + 5) 0, p.1.getD (6 * p.2 + 6) 0 == 1)])
        (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary)
          Turing.MultiTapeTM.encUnary)
        (Turing.MultiTapeTM.encList
          (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encBool)) :=
      (Turing.MultiTapeTM.ComputableInPolyTime.cons _).comp ((hlit 1 2).prod
        ((Turing.MultiTapeTM.ComputableInPolyTime.cons _).comp ((hlit 3 4).prod
          ((Turing.MultiTapeTM.ComputableInPolyTime.cons _).comp ((hlit 5 6).prod
            (Turing.MultiTapeTM.ComputableInPolyTime.const []))))))
    exact Turing.MultiTapeTM.ComputableInPolyTime.mapWithInput
      (Turing.MultiTapeTM.ComputableInPolyTime.unary_range' hlen) hclause
  exact (htok.comp (PaperLib.Computability.computableInPolyTime_of_multiTape hcnf)).of_eq
    tokensToCNF_threeSATTokens

private def encodedStructToFinRel (r : ℕ) (a : Cslib.Logic.EncodedStructure) :
    FinRelInstance r where
  numVerts := a.1
  tuples :=
    if ha : 0 < a.1 then
      let tbl := a.2.getD 0 []
      ((List.range tbl.length).filter fun idx ↦ tbl.getD idx false).map fun idx j ↦
        ⟨idx / a.1 ^ j.val % a.1, Nat.mod_lt _ ha⟩
    else []

private def encodedStructTokens (r : ℕ) (a : Cslib.Logic.EncodedStructure) : List ℕ :=
  if a.1 == 0 then [0]
  else
    let tbl := a.2.getD 0 []
    a.1 :: (((List.range tbl.length).filter fun idx ↦ tbl.getD idx false).flatMap fun idx ↦
      (List.finRange r).map fun j ↦ idx / a.1 ^ j.val % a.1)

private theorem encodeFinRelInstance_encodedStructToFinRel (r : ℕ)
    (a : Cslib.Logic.EncodedStructure) :
    encodeFinRelInstance r (encodedStructToFinRel r a) =
      (encodedStructTokens r a).flatMap fun d ↦ List.replicate d true ++ [false] := by
  by_cases ha : 0 < a.1
  · have hne : (a.1 == 0) = false := by simp [Nat.ne_of_gt ha]
    simp only [encodedStructToFinRel, ha, ↓reduceDIte, encodedStructTokens, hne,
      Bool.false_eq_true, ↓reduceIte, encodeFinRelInstance_def, List.flatMap_cons,
      encodeUnaryNat_def, List.flatMap_map, List.flatMap_assoc]
  · have h0 : a.1 = 0 := by omega
    simp [encodedStructToFinRel, encodedStructTokens, h0, encodeFinRelInstance_def,
      encodeUnaryNat_def]

private theorem computableInPolyTime_encodedStructToFinRel (r : ℕ) :
    ComputableInPolyTime Cslib.Logic.encStructure (encodeFinRelInstance r)
      (encodedStructToFinRel r) := by
  have htok : Turing.MultiTapeTM.ComputableInPolyTime (encodedStructTokens r)
      Cslib.Logic.encStructure (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary) := by
    have hV : Turing.MultiTapeTM.ComputableInPolyTime (fun a : Cslib.Logic.EncodedStructure ↦ a.1)
        Cslib.Logic.encStructure Turing.MultiTapeTM.encUnary :=
      Turing.MultiTapeTM.ComputableInPolyTime.fst Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits)
    have htbl : Turing.MultiTapeTM.ComputableInPolyTime
        (fun a : Cslib.Logic.EncodedStructure ↦ a.2.getD 0 [])
        Cslib.Logic.encStructure Turing.MultiTapeTM.encBits :=
      Turing.MultiTapeTM.ComputableInPolyTime.listGetDWithInput
        (Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encUnary
          (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits))
        (Turing.MultiTapeTM.ComputableInPolyTime.const 0) []
    have hrange : Turing.MultiTapeTM.ComputableInPolyTime
        (fun a : Cslib.Logic.EncodedStructure ↦
          (List.range (a.2.getD 0 []).length).filter fun idx ↦ (a.2.getD 0 []).getD idx false)
        Cslib.Logic.encStructure (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary) :=
      Turing.MultiTapeTM.ComputableInPolyTime.filterWithInput
        (Turing.MultiTapeTM.ComputableInPolyTime.unary_range'
          (Turing.MultiTapeTM.ComputableInPolyTime.length_bits.comp htbl))
        (Turing.MultiTapeTM.ComputableInPolyTime.bitsGetDWithInput
          (htbl.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _))
          (Turing.MultiTapeTM.ComputableInPolyTime.snd _ _) false)
    have hbody : Turing.MultiTapeTM.ComputableInPolyTime
        (fun a : Cslib.Logic.EncodedStructure ↦
          (((List.range (a.2.getD 0 []).length).filter fun idx ↦
            (a.2.getD 0 []).getD idx false).flatMap fun idx ↦
              (List.finRange r).map fun j ↦ idx / a.1 ^ j.val % a.1))
        Cslib.Logic.encStructure (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary) :=
      Turing.MultiTapeTM.ComputableInPolyTime.flatMapWithInput hrange
        (Turing.MultiTapeTM.ComputableInPolyTime.mapConst (List.finRange r) fun j _ ↦
          Turing.MultiTapeTM.ComputableInPolyTime.unary_mod'
            (Turing.MultiTapeTM.ComputableInPolyTime.unary_div'
              (Turing.MultiTapeTM.ComputableInPolyTime.snd _ _)
              ((Turing.MultiTapeTM.ComputableInPolyTime.unary_pow j.val).comp
                (hV.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _))))
            (hV.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _)))
    exact Turing.MultiTapeTM.ComputableInPolyTime.ite'
      (Turing.MultiTapeTM.ComputableInPolyTime.unary_beq hV
        (Turing.MultiTapeTM.ComputableInPolyTime.const 0))
      (Turing.MultiTapeTM.ComputableInPolyTime.const [0])
      ((Turing.MultiTapeTM.ComputableInPolyTime.cons Turing.MultiTapeTM.encUnary).comp
        (hV.prod hbody))
  have hbridge := PaperLib.Computability.HasCslibEncoding.of_unaryTokenList
    (eList := fun xs : List ℕ ↦ xs.flatMap fun d ↦ List.replicate d true ++ [false])
    fun _ ↦ rfl
  exact PaperLib.Computability.computableInPolyTime_of_encode_eq
    ((PaperLib.Computability.computableInPolyTime_of_multiTape htok).comp hbridge.of_cslib)
    (encodeFinRelInstance_encodedStructToFinRel r)

private theorem relHom_encodedStructToFinRel_iff {r : ℕ} (hr : 1 ≤ r)
    {C : Type} (𝒞 : RelStruct C r) {a : Cslib.Logic.EncodedStructure}
    (hwf : (singleRelVocab r).WellFormed a) :
    (let _ := (singleRelVocab r).decode a; let _ := singleRelStruct 𝒞
      Nonempty ((singleRelLang r).Hom (Fin a.1) C)) ↔
      HasRelHom (encodedStructToFinRel r a).toRelStruct 𝒞 := by
  let _ := (singleRelVocab r).decode a
  let _ := singleRelStruct 𝒞
  by_cases ha : 0 < a.1
  · have hlen : (a.2.getD 0 []).length = a.1 ^ r := by
      have h := Cslib.Logic.Vocabulary.WellFormed.length_table (singleRelVocab r) hwf
        ((singleRelVocab r).symbol ⟨0, Nat.zero_lt_one⟩)
      dsimp only [Cslib.Logic.Vocabulary.table, Cslib.Logic.Vocabulary.index, singleRelVocab] at h
      exact h
    let relSym : (singleRelLang r).Relations r := ⟨rfl⟩
    have hrel_iff : ∀ t : Fin r → Fin a.1,
        (t ∈ (encodedStructToFinRel r a).toRelStruct.rel) ↔
          ((singleRelVocab r).decode a).RelMap relSym t := by
      intro t
      have hmem : (t ∈ (encodedStructToFinRel r a).toRelStruct.rel) ↔
          t ∈ (encodedStructToFinRel r a).tuples :=
        FinRelInstance.mem_toRelStruct_iff (I := encodedStructToFinRel r a) (t := t)
      have hdec := Cslib.Logic.Vocabulary.relMap_decode (singleRelVocab r) a relSym t
      refine hmem.trans (Iff.trans ?_ hdec.symm)
      change t ∈ (if ha : 0 < a.1 then
          let tbl := a.2.getD 0 []
          ((List.range tbl.length).filter fun idx ↦ tbl.getD idx false).map fun idx j ↦
            ⟨idx / a.1 ^ j.val % a.1, Nat.mod_lt _ ha⟩
        else []) ↔ _
      simp only [ha, ↓reduceDIte, List.mem_map, List.mem_filter, List.mem_range, hlen,
        Cslib.Logic.Vocabulary.table, Cslib.Logic.Vocabulary.index, singleRelVocab]
      constructor
      · rintro ⟨idx, ⟨hidx, hbit⟩, rfl⟩
        have ht : finFunctionFinEquiv
            (fun j : Fin r ↦ (⟨idx / a.1 ^ j.val % a.1, Nat.mod_lt _ ha⟩ : Fin a.1)) =
            ⟨idx, hidx⟩ := by
          apply finFunctionFinEquiv.symm.injective
          rw [Equiv.symm_apply_apply]
          funext j; apply Fin.ext
          exact (finFunctionFinEquiv_symm_apply_val ⟨idx, hidx⟩ j).symm
        change (a.2.getD 0 []).getD
          (finFunctionFinEquiv (fun j : Fin r ↦
            (⟨idx / a.1 ^ j.val % a.1, Nat.mod_lt _ ha⟩ : Fin a.1))).val false = true
        rw [ht]; exact hbit
      · intro hbit
        refine ⟨(finFunctionFinEquiv t).val, ⟨(finFunctionFinEquiv t).isLt, hbit⟩, ?_⟩
        funext j; apply Fin.ext
        have h := finFunctionFinEquiv_symm_apply_val (finFunctionFinEquiv t) j
        simpa using h.symm
    constructor
    · rintro ⟨f⟩
      refine hasRelHom_iff.mpr ⟨f, isRelHom_iff.mpr fun t ht ↦ ?_⟩
      exact f.map_rel (⟨rfl⟩ : (singleRelLang r).Relations r) t ((hrel_iff t).mp ht)
    · intro hhom
      rcases hasRelHom_iff.mp hhom with ⟨f, hf⟩
      refine ⟨{ toFun := f
                map_fun' := fun g ↦ g.elim
                map_rel' := fun {n} h t ht ↦ by
                  rcases h with ⟨rfl⟩
                  exact isRelHom_iff.mp hf t ((hrel_iff t).mpr ht) }⟩
  · have ha0 : a.1 = 0 := by omega
    constructor
    · intro _
      refine hasRelHom_iff.mpr ⟨fun x ↦ Fin.elim0 (ha0 ▸ x),
        isRelHom_iff.mpr fun t _ ↦ Fin.elim0 (ha0 ▸ t ⟨0, hr⟩)⟩
    · intro _
      refine ⟨{ toFun := fun x ↦ Fin.elim0 (ha0 ▸ x)
                map_fun' := fun g ↦ g.elim
                map_rel' := fun {n} h t _ ↦ by
                  rcases h with ⟨rfl⟩
                  exact Fin.elim0 (ha0 ▸ t ⟨0, hr⟩) }⟩

private theorem composeMinorChain_eq_functorial {l : ℕ} {arity : Fin (l + 1) → ℕ}
    (π : ∀ j₁ j₂ : Fin (l + 1), j₁ ≤ j₂ → Fin (arity j₁) → Fin (arity j₂))
    (hid : ∀ j x, π j j le_rfl x = x)
    (hcomp : ∀ j₁ j₂ j₃ (h₁₂ : j₁ ≤ j₂) (h₂₃ : j₂ ≤ j₃) x,
      π j₂ j₃ h₂₃ (π j₁ j₂ h₁₂ x) = π j₁ j₃ (h₁₂.trans h₂₃) x)
    (j₁ j₂ : Fin (l + 1)) (hle : j₁ ≤ j₂) (x : Fin (arity j₁)) :
    composeMinorChain (n := arity)
      (fun k : Fin l ↦ π k.castSucc k.succ (le_of_lt k.castSucc_lt_succ)) hle x =
      π j₁ j₂ hle x := by
  have haux : ∀ (d : ℕ) (j : Fin (l + 1)) (h : j₁ ≤ j), j.1 - j₁.1 = d →
      composeMinorChain (n := arity)
        (fun k : Fin l ↦ π k.castSucc k.succ (le_of_lt k.castSucc_lt_succ)) h x =
        π j₁ j h x := by
    intro d
    induction d with
    | zero =>
      intro j h hd
      have heq : j₁ = j := Fin.ext (by have := Fin.le_iff_val_le_val.mp h; omega)
      subst heq
      rw [composeMinorChain_refl, hid]
    | succ d ih =>
      intro j h hd
      have hj_pos : 0 < j.1 := by have := Fin.le_iff_val_le_val.mp h; omega
      let k : Fin l := ⟨j.1 - 1, by omega⟩
      have hk_succ : k.succ = j := Fin.ext (by dsimp [k]; omega)
      have hle' : j₁ ≤ k.castSucc :=
        Fin.le_iff_val_le_val.mpr (by have := Fin.le_iff_val_le_val.mp h; dsimp [k]; omega)
      have hstep : ∀ (j' : Fin (l + 1)) (hj' : k.succ = j') (h' : j₁ ≤ j'),
          composeMinorChain (n := arity)
            (fun m : Fin l ↦ π m.castSucc m.succ (le_of_lt m.castSucc_lt_succ)) h' x =
            π j₁ j' h' x := by
        intro j' hj'
        subst hj'
        intro _
        rw [composeMinorChain_step_right _ hle' x, ih k.castSucc hle' (by dsimp [k]; omega),
          hcomp j₁ k.castSucc k.succ hle' (le_of_lt k.castSucc_lt_succ) x]
      exact hstep j hk_succ h
  exact haux (j₂.1 - j₁.1) j₂ hle rfl

/-- Brandts–Wrochna–Živný (2021, Theorem 4.1) chain-of-minors $\mathrm{NP}$-hardness criterion:
for finite single-relation templates `𝒜 : RelStruct (Fin a) r` and `ℬ : RelStruct (Fin b) r` with
`1 ≤ r` and `HasRelHom 𝒜 ℬ`, if `(𝒜, ℬ)` admits a bounded-size chain-of-minors selector
`HasChainMinorSelector 𝒜 ℬ k l`, then $\mathrm{PCSP}(\mathcal{A}, \mathcal{B})$ is
$\mathrm{NP}$-hard (`IsPromiseNPHard`). -/
theorem brandts_wrochna_zivny_chain_hardness {a b r k l : ℕ} (hr : 1 ≤ r)
    (𝒜 : RelStruct (Fin a) r) (ℬ : RelStruct (Fin b) r)
    (hAB : HasRelHom 𝒜 ℬ) (hsel : HasChainMinorSelector 𝒜 ℬ k l) :
    IsPromiseNPHard (encodeFinRelInstance r) (pcspYes 𝒜) (pcspNo ℬ) := by
  let _ := singleRelStruct 𝒜
  let _ := singleRelStruct ℬ
  have hAB' : Nonempty ((singleRelLang r).Hom (Fin a) (Fin b)) := by
    rcases hasRelHom_iff.mp hAB with ⟨f, hf⟩
    exact ⟨relHomToFOHom hf⟩
  have hl_pos : 0 < l := by
    by_contra hl0
    have heq : l = 0 := by omega
    subst heq
    exact not_hasChainMinorSelector_zero_chain hAB hsel
  have hk_pos : 0 < k := by
    by_contra hk0
    have heq : k = 0 := by omega
    subst heq
    rcases hasRelHom_iff.mp hAB with ⟨h, hh⟩
    rcases hasChainMinorSelector_iff.mp hsel with ⟨sel, hcard, hchain⟩
    let f₀ : PolyElem 𝒜 ℬ :=
      { arity := 1
        arity_pos := le_rfl
        fn := fun x ↦ h (x ⟨0, Nat.zero_lt_one⟩)
        isPoly := IsPolymorphism.proj_hom hh ⟨0, Nat.zero_lt_one⟩ }
    obtain ⟨i, j, hij, ⟨y, hy⟩⟩ := hchain (fun _ ↦ f₀) (fun _ ↦ id) fun _ ↦
      isMinor_iff.mpr fun _ ↦ rfl
    have hmem : y ∈ sel f₀ := (Finset.mem_inter.mp hy).2
    have hcard0 : (sel f₀).card = 0 := Nat.le_zero.mp (hcard f₀)
    exact Finset.notMem_empty y (Finset.card_eq_zero.mp hcard0 ▸ hmem)
  let toPolyElem : ∀ {n : ℕ} [NeZero n],
      PaperLib.Computability.PCSP.Polymorphism (L := singleRelLang r) (Fin a) (Fin b) n →
      PolyElem 𝒜 ℬ := fun {n} _ p ↦
    { arity := n
      arity_pos := Nat.pos_of_ne_zero (NeZero.ne n)
      fn := p.toFun
      isPoly := by
        rw [isPolymorphism_iff]
        intro M hM
        exact p.map_rel (⟨rfl⟩ : (singleRelLang r).Relations r) M hM }
  have hchainSel :
      (PaperLib.Computability.PCSP.polymorphismMinion (L := singleRelLang r) (Fin a)
        (Fin b)).HasChainSelection k l := by
    rcases hasChainMinorSelector_iff.mp hsel with ⟨sel, hcard, hchain⟩
    refine ⟨fun p ↦ sel (toPolyElem p), fun p ↦ hcard (toPolyElem p), ?_⟩
    intro arity _ p π hmin hid hcomp
    let f : Fin (l + 1) → PolyElem 𝒜 ℬ := fun j ↦ toPolyElem (p j)
    let πAdj : ∀ j : Fin l, Fin (f j.castSucc).arity → Fin (f j.succ).arity :=
      fun j ↦ π j.castSucc j.succ (le_of_lt j.castSucc_lt_succ)
    have hπAdj : ∀ j : Fin l, IsMinor (f j.castSucc).fn (πAdj j) (f j.succ).fn := fun j ↦ by
      rw [isMinor_iff]
      intro x
      have hm := hmin j.castSucc j.succ (le_of_lt j.castSucc_lt_succ)
      exact (congrFun (congrArg PaperLib.Computability.PCSP.Polymorphism.toFun hm) x).symm
    obtain ⟨i, j, hij, ⟨b₀, hb₀⟩⟩ := hchain f πAdj hπAdj
    rcases Finset.mem_inter.mp hb₀ with ⟨himg, hmemj⟩
    rcases Finset.mem_image.mp himg with ⟨a₀, ha₀, hab⟩
    refine ⟨i, j, hij, a₀, ha₀, ?_⟩
    have hceq := composeMinorChain_eq_functorial π hid hcomp i j (le_of_lt hij) a₀
    rw [← hceq, hab]
    exact hmemj
  have hhard := PaperLib.Computability.PCSP.npHard_of_chainSelection
    (singleRelVocab r) (Fin a) (Fin b) hAB' hk_pos hl_pos hchainSel
  rcases hhard Cslib.Complexity.encCNF Cslib.Complexity.SAT Cslib.Complexity.SAT.mem_NP with
    ⟨red, hred_pt, hred_yes, hred_no⟩
  refine IsPromiseNPHard.of_threeSAT_reducible ?_
  have hred_all : ComputableInPolyTime encodeThreeSAT (encodeFinRelInstance r)
      (fun Φ ↦ encodedStructToFinRel r (red (threeSATToCNF Φ))) :=
    (computableInPolyTime_threeSATToCNF.comp
      (PaperLib.Computability.computableInPolyTime_of_multiTape hred_pt)).comp
      (computableInPolyTime_encodedStructToFinRel r)
  refine polyTimePromiseReducible_iff.mpr ⟨_, hred_all, ?_, ?_⟩
  · intro Φ hΦ
    have hyes := hred_yes ((threeSATToCNF_mem_SAT_iff Φ).mpr hΦ)
    rw [PaperLib.Computability.PCSP.mem_yes_pcspProblem] at hyes
    exact mem_pcspYes_iff.mpr ((relHom_encodedStructToFinRel_iff hr 𝒜 hyes.1).mp hyes.2)
  · intro Φ hΦ
    have hno := hred_no (fun hsat ↦ hΦ ((threeSATToCNF_mem_SAT_iff Φ).mp hsat))
    rw [PaperLib.Computability.PCSP.mem_no_pcspProblem] at hno
    exact mem_pcspNo_iff.mpr fun hhom ↦
      hno.2.false ((relHom_encodedStructToFinRel_iff hr ℬ hno.1).mpr hhom).some

/-- Existential wrapper around `brandts_wrochna_zivny_chain_hardness`: if there exist bounds
`k l : ℕ` with `HasChainMinorSelector 𝒜 ℬ k l`, then $\mathrm{PCSP}(\mathcal{A}, \mathcal{B})$
is $\mathrm{NP}$-hard. -/
theorem isPromiseNPHard_pcsp_of_exists_chainMinorSelector {a b r : ℕ} (hr : 1 ≤ r)
    {𝒜 : RelStruct (Fin a) r} {ℬ : RelStruct (Fin b) r}
    (hAB : HasRelHom 𝒜 ℬ) (hsel : ∃ k l : ℕ, HasChainMinorSelector 𝒜 ℬ k l) :
    IsPromiseNPHard (encodeFinRelInstance r) (pcspYes 𝒜) (pcspNo ℬ) :=
  let ⟨_, _, h⟩ := hsel; brandts_wrochna_zivny_chain_hardness hr 𝒜 ℬ hAB h

/-- Homomorphic-relaxation corollary of `brandts_wrochna_zivny_chain_hardness`: if `𝒜 → 𝒜'`,
`ℬ' → ℬ`, `HasRelHom 𝒜' ℬ'`, and `(𝒜, ℬ)` admits a chain-of-minors selector, then
$\mathrm{PCSP}(\mathcal{A}', \mathcal{B}')$ is $\mathrm{NP}$-hard. -/
theorem isPromiseNPHard_pcsp_of_hom_of_chainMinorSelector {a b a' b' r k l : ℕ} (hr : 1 ≤ r)
    {𝒜 : RelStruct (Fin a) r} {ℬ : RelStruct (Fin b) r}
    {𝒜' : RelStruct (Fin a') r} {ℬ' : RelStruct (Fin b') r}
    (hAA' : HasRelHom 𝒜 𝒜') (hB'B : HasRelHom ℬ' ℬ) (hA'B' : HasRelHom 𝒜' ℬ')
    (hsel : HasChainMinorSelector 𝒜 ℬ k l) :
    IsPromiseNPHard (encodeFinRelInstance r) (pcspYes 𝒜') (pcspNo ℬ') :=
  brandts_wrochna_zivny_chain_hardness hr 𝒜' ℬ' hA'B' (hsel.of_hom hAA' hB'B)

/-! ### Section 2: Unconditional Base Case $K_3$ (Standard Lean Axioms) -/

/-- Canonical triangle template `K_3` as a binary `RelStruct (Fin 3) 2` (`t 0 ≠ t 1`). -/
@[expose]
def k3RelStruct : RelStruct (Fin 3) 2 where rel := {t | t 0 ≠ t 1}

lemma k3RelStruct_def : k3RelStruct = ⟨{t : Fin 2 → Fin 3 | t 0 ≠ t 1}⟩ := by rfl

@[simp, grind =]
lemma mem_k3RelStruct_iff {t : Fin 2 → Fin 3} : t ∈ k3RelStruct.rel ↔ t 0 ≠ t 1 := Iff.rfl

private def fin3PermOfDistinct {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    Equiv.Perm (Fin 3) :=
  let toFun : Fin 3 → Fin 3 := fun | 0 => a | 1 => b | 2 => c
  let invFun : Fin 3 → Fin 3 := fun x ↦ if x = a then 0 else if x = b then 1 else 2
  have h3 : ∀ x : Fin 3, x = a ∨ x = b ∨ x = c := fun x ↦ by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases x <;> simp_all
  ⟨toFun, invFun, fun y ↦ by fin_cases y <;> simp [toFun, invFun, hab.symm, hac.symm, hbc.symm],
    fun x ↦ by rcases h3 x with rfl | rfl | rfl <;> simp [toFun, invFun, hab.symm, hac.symm,
      hbc.symm]⟩

private lemma k3_poly_disj_ne {n : ℕ} {f : (Fin n → Fin 3) → Fin 3}
    (hf : IsPolymorphism k3RelStruct k3RelStruct f)
    {u v : Fin n → Fin 3} (huv : ∀ i : Fin n, u i ≠ v i) : f u ≠ f v :=
  mem_k3RelStruct_iff.mp (isPolymorphism_iff.mp hf
    (fun r i ↦ if r = 0 then u i else v i) fun i ↦ mem_k3RelStruct_iff.mpr (huv i))

private lemma k3_poly_const_perm {n : ℕ} {f : (Fin n → Fin 3) → Fin 3}
    (hf : IsPolymorphism k3RelStruct k3RelStruct f) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ c : Fin 3, f (fun _ ↦ c) = σ c :=
  ⟨fin3PermOfDistinct (k3_poly_disj_ne hf fun _ ↦ (by decide : (0 : Fin 3) ≠ 1))
    (k3_poly_disj_ne hf fun _ ↦ (by decide : (1 : Fin 3) ≠ 2))
    (k3_poly_disj_ne hf fun _ ↦ (by decide : (0 : Fin 3) ≠ 2)),
    fun c ↦ by fin_cases c <;> rfl⟩

private lemma fin3_or (z : Fin 3) : z = 0 ∨ z = 1 ∨ z = 2 := by fin_cases z <;> simp

private lemma k3_poly_binary_proj {f : (Fin 2 → Fin 3) → Fin 3}
    (hf : IsPolymorphism k3RelStruct k3RelStruct f) :
    ∃ (j : Fin 2) (σ : Equiv.Perm (Fin 3)), ∀ x : Fin 2 → Fin 3, f x = σ (x j) := by
  obtain ⟨σ, hσ⟩ := k3_poly_const_perm hf
  let g : (Fin 2 → Fin 3) → Fin 3 := fun x ↦ σ.symm (f x)
  have hg_idem : ∀ c : Fin 3, g (fun _ ↦ c) = c := fun c ↦ by
    dsimp only [g]; rw [hσ c, Equiv.symm_apply_apply]
  have hadj_g : ∀ u v : Fin 2 → Fin 3, (∀ i, u i ≠ v i) → g u ≠ g v := fun u v huv heq ↦
    k3_poly_disj_ne hf huv (σ.symm.injective heq)
  let p (a b : Fin 3) : Fin 2 → Fin 3 := ![a, b]
  have g_pair : ∀ a b : Fin 3, a ≠ b → g (p a b) = a ∨ g (p a b) = b := by
    intro a b hab
    obtain ⟨c, hac, hbc⟩ : ∃ c : Fin 3, a ≠ c ∧ b ≠ c := by
      fin_cases a <;> fin_cases b <;>
        first | exact absurd rfl hab | exact ⟨0, by decide⟩ |
          exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩
    have hne : g (p a b) ≠ c := by
      rw [← hg_idem c]
      exact hadj_g (p a b) (fun _ ↦ c) fun i ↦ by fin_cases i <;> [exact hac; exact hbc]
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      first | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hbc |
        (rcases fin3_or (g (p _ _)) with h | h | h <;> rw [h] at hne ⊢ <;> simp_all)
  have hp_step : ∀ {a b a' b' : Fin 3}, a ≠ a' → b ≠ b' → a' ≠ b' → g (p a b) = a' →
      g (p a' b') = b' := fun {a b a' b'} haa' hbb' ha'b' hval ↦ by
    have hadj := hadj_g (p a b) (p a' b') fun i ↦ by fin_cases i <;> [exact haa'; exact hbb']
    rw [hval] at hadj; exact (g_pair a' b' ha'b').resolve_left hadj.symm
  have hp_step_r : ∀ {a b a' b' : Fin 3}, a ≠ a' → b ≠ b' → a' ≠ b' → g (p a b) = b' →
      g (p a' b') = a' := fun {a b a' b'} haa' hbb' ha'b' hval ↦ by
    have hadj := hadj_g (p a b) (p a' b') fun i ↦ by fin_cases i <;> [exact haa'; exact hbb']
    rw [hval] at hadj; exact (g_pair a' b' ha'b').resolve_right hadj.symm
  have hwrap (j : Fin 2) (hj : ∀ a b : Fin 3, a ≠ b → g (p a b) = p a b j) :
      ∃ (j' : Fin 2) (σ' : Equiv.Perm (Fin 3)), ∀ x, f x = σ' (x j') := by
    refine ⟨j, σ, fun x ↦ (Equiv.symm_apply_eq σ).mp ?_⟩
    by_cases heq : x 0 = x 1
    · have hx : x = fun _ ↦ x j := funext fun i ↦ by fin_cases i <;> fin_cases j <;> simp [heq]
      conv_lhs => rw [hx]; exact hg_idem (x j)
    · rw [show x = p (x 0) (x 1) from funext fun i ↦ by fin_cases i <;> rfl]; exact hj _ _ heq
  rcases g_pair 0 1 (by decide) with h01 | h01
  · have h10 : g (p 1 0) = 1 := hp_step_r (by decide) (by decide) (by decide) h01
    have h02 : g (p 0 2) = 0 := (g_pair 0 2 (by decide)).elim id fun h ↦
      False.elim (hadj_g (p 2 1) (p 1 0) (fun i ↦ by fin_cases i <;> decide)
        ((hp_step (by decide) (by decide) (by decide) h).trans h10.symm))
    have h20 : g (p 2 0) = 2 := hp_step_r (by decide) (by decide) (by decide) h02
    have h12 : g (p 1 2) = 1 := hp_step_r (by decide) (by decide) (by decide) h20
    have h21 : g (p 2 1) = 2 := hp_step_r (by decide) (by decide) (by decide) h12
    exact hwrap 0 fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | assumption
  · have h10 : g (p 1 0) = 0 := hp_step (by decide) (by decide) (by decide) h01
    have h02 : g (p 0 2) = 2 := hp_step (by decide) (by decide) (by decide) h10
    have h20 : g (p 2 0) = 0 := hp_step (by decide) (by decide) (by decide) h02
    have h21 : g (p 2 1) = 1 := (g_pair 2 1 (by decide)).elim
      (fun h ↦ False.elim (hadj_g (p 2 1) (p 0 2) (fun i ↦ by fin_cases i <;> decide)
        (h.trans h02.symm))) id
    have h12 : g (p 1 2) = 2 := hp_step (by decide) (by decide) (by decide) h21
    exact hwrap 1 fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | assumption

private lemma k3_poly_exists_coord_and_perm :
    ∀ (n : ℕ), 1 ≤ n → ∀ f : (Fin n → Fin 3) → Fin 3,
      IsPolymorphism k3RelStruct k3RelStruct f →
      ∃ (j : Fin n) (σ : Equiv.Perm (Fin 3)), ∀ x : Fin n → Fin 3, f x = σ (x j) := by
  intro n; induction n with
  | zero => intro hn; omega
  | succ m ih =>
    intro _ f hf
    rcases m with _ | _ | k
    · obtain ⟨σ, hσ⟩ := k3_poly_const_perm hf
      exact ⟨0, σ, fun x ↦ by
        rw [show x = fun _ ↦ x 0 from funext fun i ↦ by fin_cases i; rfl, hσ]⟩
    · exact k3_poly_binary_proj hf
    · have hv0 : (0 : Fin (k + 3)).1 = 0 := rfl
      have hv1 : (1 : Fin (k + 3)).1 = 1 := by
        change 1 % (k + 3) = 1; exact Nat.mod_eq_of_lt (by omega)
      have hv2 : (2 : Fin (k + 3)).1 = 2 := by
        change 2 % (k + 3) = 2; exact Nat.mod_eq_of_lt (by omega)
      let π (a : Fin (k + 2)) (b : Fin (k + 3)) (r : Fin (k + 3)) : Fin (k + 2) :=
        a.predAbove (if r = a.castSucc then b else r)
      have hminor_pred (a : Fin (k + 2)) (b : Fin (k + 3)) :
          ∃ (j : Fin (k + 2)) (σ : Equiv.Perm (Fin 3)),
            ∀ y : Fin (k + 2) → Fin 3, f (fun i ↦ y (π a b i)) = σ (y j) :=
        ih (by omega) _ (hf.minor (isMinor_iff.mpr fun _ ↦ rfl))
      obtain ⟨j₀₁, σ₀₁, h₀₁⟩ := hminor_pred 0 1
      obtain ⟨j₀₂, σ₀₂, h₀₂⟩ := hminor_pred 0 2
      obtain ⟨j₁₂, σ₁₂, h₁₂⟩ := hminor_pred 1 2
      have hσ_eq : σ₀₁ = σ₀₂ ∧ σ₀₂ = σ₁₂ := ⟨
        Equiv.ext fun c ↦ (h₀₁ (fun _ ↦ c)).symm.trans (h₀₂ (fun _ ↦ c)),
        Equiv.ext fun c ↦ (h₀₂ (fun _ ↦ c)).symm.trans (h₁₂ (fun _ ↦ c))⟩
      rcases hσ_eq with ⟨rfl, rfl⟩
      have hlift (a : Fin (k + 2)) (b : Fin (k + 3)) (hab : a.castSucc ≠ b) (j : Fin (k + 2))
          (hj : ∀ y : Fin (k + 2) → Fin 3, f (fun i ↦ y (π a b i)) = σ₀₁ (y j))
          (x : Fin (k + 3) → Fin 3) (hxab : x a.castSucc = x b) :
          f x = σ₀₁ (x (a.castSucc.succAbove j)) := by
        let y : Fin (k + 2) → Fin 3 := fun r ↦ x (a.castSucc.succAbove r)
        have hxy : x = fun i ↦ y (π a b i) := by
          ext i; dsimp only [y, π]; by_cases hia : i = a.castSucc
          · subst hia; simp [Fin.succAbove_predAbove hab.symm, hxab]
          · simp [hia, Fin.succAbove_predAbove hia]
        exact (congrArg f hxy).trans (hj y)
      let j₁ := (0 : Fin (k + 3)).succAbove j₀₁
      let j₂ := (0 : Fin (k + 3)).succAbove j₀₂
      let j₃ := (1 : Fin (k + 3)).succAbove j₁₂
      have h01f : (0 : Fin (k + 2)).castSucc ≠ (1 : Fin (k + 3)) :=
        Fin.ne_of_val_ne (by change 0 ≠ (1 : Fin (k + 3)).1; omega)
      have h02f : (0 : Fin (k + 2)).castSucc ≠ (2 : Fin (k + 3)) :=
        Fin.ne_of_val_ne (by change 0 ≠ (2 : Fin (k + 3)).1; omega)
      have h12f : (1 : Fin (k + 2)).castSucc ≠ (2 : Fin (k + 3)) := Fin.ne_of_val_ne (by
        have h1 : (1 : Fin (k + 2)).castSucc.1 = 1 := by
          change 1 % (k + 2) = 1; exact Nat.mod_eq_of_lt (by omega)
        rw [h1, hv2]; omega)
      have hagree (x : Fin (k + 3) → Fin 3) :
          (x 0 = x 1 → f x = σ₀₁ (x j₁)) ∧ (x 0 = x 2 → f x = σ₀₁ (x j₂)) ∧
          (x 1 = x 2 → f x = σ₀₁ (x j₃)) :=
        ⟨hlift 0 1 h01f j₀₁ h₀₁ x, hlift 0 2 h02f j₀₂ h₀₂ x, hlift 1 2 h12f j₁₂ h₁₂ x⟩
      have hall_rep (j : Fin (k + 3))
          (hj : ∀ x : Fin (k + 3) → Fin 3, (x 0 = x 1 ∨ x 0 = x 2 ∨ x 1 = x 2) → f x = σ₀₁ (x j))
          (x : Fin (k + 3) → Fin 3) : f x = σ₀₁ (x j) := by
        by_cases hrep : x 0 = x 1 ∨ x 0 = x 2 ∨ x 1 = x 2
        · exact hj x hrep
        · push Not at hrep; rcases hrep with ⟨h01, h02, h12⟩
          obtain ⟨c, hc⟩ : ∃ c : Fin 3, f x = σ₀₁ c :=
            ⟨σ₀₁.symm (f x), (Equiv.apply_symm_apply σ₀₁ (f x)).symm⟩
          by_cases hcx : c = x j
          · rw [hc, hcx]
          · exfalso
            let pickNe (q : Fin 3) : Fin 3 := if q = 0 then 1 else 0
            have hpickNe : ∀ q : Fin 3, pickNe q ≠ q := fun q ↦ by fin_cases q <;> decide
            let a : Fin (k + 3) := if j = 0 then 1 else 0
            let b : Fin (k + 3) := if j = 0 then 2 else if j = 1 then 2 else 1
            let v : Fin 3 := if j = 0 then x 0 else if j = 1 then x 1 else x 2
            let u : Fin (k + 3) → Fin 3 :=
              fun i ↦ if i = j then c else if i = a ∨ i = b then v else pickNe (x i)
            have hu_ne : ∀ i : Fin (k + 3), u i ≠ x i := fun i ↦ by
              dsimp only [u]; split_ifs with hij hiab
              · subst hij; exact hcx
              · dsimp only [a, b, v] at hiab ⊢
                split_ifs at hiab ⊢ <;> rcases hiab with rfl | rfl <;>
                  first | exact h01 | exact h01.symm | exact h02 | exact h02.symm |
                    exact h12 | exact h12.symm
              · exact hpickNe (x i)
            have h10 : (1 : Fin (k + 3)) ≠ 0 := Fin.ne_of_val_ne (by omega)
            have h20 : (2 : Fin (k + 3)) ≠ 0 := Fin.ne_of_val_ne (by omega)
            have h21 : (2 : Fin (k + 3)) ≠ 1 := Fin.ne_of_val_ne (by omega)
            have hu_rep : u 0 = u 1 ∨ u 0 = u 2 ∨ u 1 = u 2 := by
              have hval (z : Fin (k + 3)) (hzj : z ≠ j) (hz : z = a ∨ z = b) : u z = v := by
                simp [u, hzj, hz]
              by_cases hj0 : j = 0
              · right; right; exact (hval 1 (hj0 ▸ h10) (Or.inl (by simp [a, hj0]))).trans
                  (hval 2 (hj0 ▸ h20) (Or.inr (by simp [b, hj0]))).symm
              · by_cases hj1 : j = 1
                · right; left; exact (hval 0 (Ne.symm hj0) (Or.inl (by simp [a, hj0]))).trans
                    (hval 2 (hj1 ▸ h21) (Or.inr (by simp [b, hj1]))).symm
                · left; exact (hval 0 (Ne.symm hj0) (Or.inl (by simp [a, hj0]))).trans
                    (hval 1 (Ne.symm hj1) (Or.inr (by simp [b, hj0, hj1]))).symm
            have hfu : f u = σ₀₁ c := by rw [hj u hu_rep]; simp [u]
            exact k3_poly_disj_ne hf hu_ne (hfu.trans hc.symm)
      have hge3 (r : Fin (k + 3)) (hr3 : 3 ≤ r.1) : (j₁ = r ↔ j₂ = r) ∧ (j₂ = r ↔ j₃ = r) := by
        let x : Fin (k + 3) → Fin 3 := fun i ↦ if i = r then 1 else 0
        have hr0 : (0 : Fin (k + 3)) ≠ r := Fin.ne_of_val_ne (by omega)
        have hr1 : (1 : Fin (k + 3)) ≠ r := Fin.ne_of_val_ne (by omega)
        have hr2 : (2 : Fin (k + 3)) ≠ r := Fin.ne_of_val_ne (by omega)
        have h1 := (hagree x).1 (by simp [x, hr0, hr1])
        have h2 := (hagree x).2.1 (by simp [x, hr0, hr2])
        have h3 := (hagree x).2.2 (by simp [x, hr1, hr2])
        have hiff : ∀ q : Fin (k + 3), f x = σ₀₁ (x q) → (f x = σ₀₁ 1 ↔ q = r) := fun q hq ↦ by
          rw [hq]; exact ⟨fun h ↦ by by_contra hne; have := σ₀₁.injective h; simp [x, hne] at this,
            fun h ↦ by simp [x, h]⟩
        exact ⟨(hiff j₁ h1).symm.trans (hiff j₂ h2), (hiff j₂ h2).symm.trans (hiff j₃ h3)⟩
      by_cases hj1_ge : 3 ≤ j₁.1
      · refine ⟨j₁, σ₀₁, hall_rep j₁ fun x hrep ↦ ?_⟩
        have hj2_eq : j₂ = j₁ := (hge3 j₁ hj1_ge).1.mp rfl
        have hj3_eq : j₃ = j₁ := (hge3 j₁ hj1_ge).2.mp hj2_eq
        rcases hrep with h | h | h
        · exact (hagree x).1 h
        · exact ((hagree x).2.1 h).trans (congrArg (fun q ↦ σ₀₁ (x q)) hj2_eq)
        · exact ((hagree x).2.2 h).trans (congrArg (fun q ↦ σ₀₁ (x q)) hj3_eq)
      · have hj2_lt : j₂.1 < 3 := by
          by_contra hge; exact absurd (congrArg Fin.val ((hge3 j₂ (by omega)).1.mpr rfl)) (by omega)
        have hj3_lt : j₃.1 < 3 := by
          by_contra hge; exact absurd (congrArg Fin.val ((hge3 j₃ (by omega)).2.mpr rfl)) (by omega)
        have hj1_c : j₁ = 1 ∨ j₁ = 2 := by
          have := Fin.val_ne_of_ne (Fin.succAbove_ne 0 j₀₁); rw [hv0] at this
          rcases (by omega : j₁.1 = 1 ∨ j₁.1 = 2) with h | h <;>
            [exact Or.inl (Fin.ext (h.trans hv1.symm)); exact Or.inr (Fin.ext (h.trans hv2.symm))]
        have hj2_c : j₂ = 1 ∨ j₂ = 2 := by
          have := Fin.val_ne_of_ne (Fin.succAbove_ne 0 j₀₂); rw [hv0] at this
          rcases (by omega : j₂.1 = 1 ∨ j₂.1 = 2) with h | h <;>
            [exact Or.inl (Fin.ext (h.trans hv1.symm)); exact Or.inr (Fin.ext (h.trans hv2.symm))]
        have hj3_c : j₃ = 0 ∨ j₃ = 2 := by
          have := Fin.val_ne_of_ne (Fin.succAbove_ne 1 j₁₂); rw [hv1] at this
          rcases (by omega : j₃.1 = 0 ∨ j₃.1 = 2) with h | h <;>
            [exact Or.inl (Fin.ext (h.trans hv0.symm)); exact Or.inr (Fin.ext (h.trans hv2.symm))]
        let mk3 (d a b c : Fin 3) : Fin (k + 3) → Fin 3 := fun i ↦
          if i.1 = 0 then a else if i.1 = 1 then b else if i.1 = 2 then c else d
        have hmk0 (d a b c : Fin 3) : mk3 d a b c 0 = a := by simp [mk3]
        have hmk1 (d a b c : Fin 3) : mk3 d a b c 1 = b := by dsimp only [mk3]; rw [hv1]; simp
        have hmk2 (d a b c : Fin 3) : mk3 d a b c 2 = c := by dsimp only [mk3]; rw [hv2]; simp
        have hne_mk (a b c a' b' c' : Fin 3) (ha : a ≠ a') (hb : b ≠ b') (hc : c ≠ c')
            (i : Fin (k + 3)) : mk3 0 a b c i ≠ mk3 1 a' b' c' i := by
          dsimp only [mk3]; split_ifs <;> first | exact ha | exact hb | exact hc | decide
        have hcontra {a b c a' b' c' : Fin 3} (ha : a ≠ a') (hb : b ≠ b') (hc : c ≠ c')
            {v : Fin 3} (h1 : f (mk3 0 a b c) = σ₀₁ v) (h2 : f (mk3 1 a' b' c') = σ₀₁ v) :
            False :=
          k3_poly_disj_ne hf (hne_mk a b c a' b' c' ha hb hc) (h1.trans h2.symm)
        have h001 (h : j₁ = 2) : f (mk3 0 0 0 1) = σ₀₁ 1 := by
          have ha := (hagree (mk3 0 0 0 1)).1 (by rw [hmk0, hmk1])
          rwa [h, hmk2] at ha
        have h122 (h : j₃ = 0) : f (mk3 1 1 2 2) = σ₀₁ 1 := by
          have ha := (hagree (mk3 1 1 2 2)).2.2 (by rw [hmk1, hmk2])
          rwa [h, hmk0] at ha
        rcases hj1_c with hj1 | hj1 <;> rcases hj2_c with hj2 | hj2 <;>
          rcases hj3_c with hj3 | hj3
        · have ha := (hagree (mk3 0 0 1 0)).2.1 (by rw [hmk0, hmk2])
          rw [hj2, hmk1] at ha
          exact False.elim (hcontra (by decide) (by decide) (by decide) ha (h122 hj3))
        · refine ⟨1, σ₀₁, hall_rep 1 fun x hrep ↦ ?_⟩
          rcases hrep with h | h | h <;> [exact ((hagree x).1 h).trans (by rw [hj1]);
            exact ((hagree x).2.1 h).trans (by rw [hj2]);
            exact ((hagree x).2.2 h).trans (by rw [hj3, h])]
        · refine ⟨0, σ₀₁, hall_rep 0 fun x hrep ↦ ?_⟩
          rcases hrep with h | h | h <;> [exact ((hagree x).1 h).trans (by rw [hj1, h]);
            exact ((hagree x).2.1 h).trans (by rw [hj2, h]);
            exact ((hagree x).2.2 h).trans (by rw [hj3])]
        · exfalso
          obtain ⟨c, hc⟩ : ∃ c : Fin 3, f (mk3 0 0 1 2) = σ₀₁ c :=
            ⟨σ₀₁.symm (f (mk3 0 0 1 2)), (Equiv.apply_symm_apply σ₀₁ _).symm⟩
          have hv₀ : f (mk3 1 1 0 0) = σ₀₁ 0 := by
            have h := (hagree (mk3 1 1 0 0)).2.2 (by rw [hmk1, hmk2]); rwa [hj3, hmk2] at h
          have hv₁ : f (mk3 1 1 2 1) = σ₀₁ 1 := by
            have h := (hagree (mk3 1 1 2 1)).2.1 (by rw [hmk0, hmk2]); rwa [hj2, hmk2] at h
          have hv₂ : f (mk3 1 2 2 0) = σ₀₁ 2 := by
            have h := (hagree (mk3 1 2 2 0)).1 (by rw [hmk0, hmk1]); rwa [hj1, hmk1] at h
          fin_cases c <;> [exact hcontra (by decide) (by decide) (by decide) hc hv₀;
            exact hcontra (by decide) (by decide) (by decide) hc hv₁;
            exact hcontra (by decide) (by decide) (by decide) hc hv₂]
        · exact False.elim (hcontra (by decide) (by decide) (by decide) (h001 hj1) (h122 hj3))
        · have hb := (hagree (mk3 1 2 1 2)).2.1 (by rw [hmk0, hmk2]); rw [hj2, hmk1] at hb
          exact False.elim (hcontra (by decide) (by decide) (by decide) (h001 hj1) hb)
        · exact False.elim (hcontra (by decide) (by decide) (by decide) (h001 hj1) (h122 hj3))
        · refine ⟨2, σ₀₁, hall_rep 2 fun x hrep ↦ ?_⟩
          rcases hrep with h | h | h <;> [exact ((hagree x).1 h).trans (by rw [hj1]);
            exact ((hagree x).2.1 h).trans (by rw [hj2]);
            exact ((hagree x).2.2 h).trans (by rw [hj3])]

/-- Complete characterization of positive-arity polymorphisms of `(K_3, K_3)`: every `n`-ary
polymorphism (`1 ≤ n`) is an automorphism-twisted coordinate projection `x ↦ σ (x j)`. -/
theorem isPolymorphism_k3RelStruct_iff {n : ℕ} (hn : 1 ≤ n)
    (f : (Fin n → Fin 3) → Fin 3) :
    IsPolymorphism k3RelStruct k3RelStruct f ↔
      ∃ (j : Fin n) (σ : Equiv.Perm (Fin 3)), ∀ x : Fin n → Fin 3, f x = σ (x j) := by
  refine ⟨fun hf ↦ k3_poly_exists_coord_and_perm n hn f hf, ?_⟩
  rintro ⟨j, σ, hσ⟩; rw [isPolymorphism_iff]; intro M hM
  rw [mem_k3RelStruct_iff, hσ (M 0), hσ (M 1)]
  exact fun heq ↦ mem_k3RelStruct_iff.mp (hM j) (σ.injective heq)

/-- Positive base case (proved under standard Lean axioms): `(K_3, K_3)` admits a bounded-size
chain-of-minors selector with `k = 1, l = 1`. -/
theorem hasChainMinorSelector_k3RelStruct :
    HasChainMinorSelector k3RelStruct k3RelStruct 1 1 := by
  classical
  let pick (f : PolyElem k3RelStruct k3RelStruct) :=
    k3_poly_exists_coord_and_perm f.arity f.arity_pos f.fn f.isPoly
  let sel (f : PolyElem k3RelStruct k3RelStruct) : Finset (Fin f.arity) :=
    {Classical.choose (pick f)}
  refine hasChainMinorSelector_iff.mpr ⟨sel, fun f ↦ by simp [sel], fun f π hπ ↦ ⟨0, 1, by decide,
    ?_⟩⟩
  let j₀ := Classical.choose (pick (f 0))
  let σ₀ := Classical.choose (Classical.choose_spec (pick (f 0)))
  have h₀ : ∀ x, (f 0).fn x = σ₀ (x j₀) :=
    Classical.choose_spec (Classical.choose_spec (pick (f 0)))
  let j₁ := Classical.choose (pick (f 1))
  let σ₁ := Classical.choose (Classical.choose_spec (pick (f 1)))
  have h₁ : ∀ x, (f 1).fn x = σ₁ (x j₁) :=
    Classical.choose_spec (Classical.choose_spec (pick (f 1)))
  have hmin : (π 0) j₀ = j₁ := by
    by_contra hne
    let y : Fin (f 1).arity → Fin 3 := fun r ↦ if r = j₁ then 1 else 0
    have hσ_eq : σ₀ = σ₁ := Equiv.ext fun c ↦
      (h₀ (fun _ ↦ c)).symm.trans ((isMinor_iff.mp (hπ 0) (fun _ ↦ c)).symm.trans (h₁ (fun _ ↦ c)))
    have heq_y := (h₁ y).symm.trans ((isMinor_iff.mp (hπ 0) y).trans (h₀ (fun i ↦ y (π 0 i))))
    rw [hσ_eq] at heq_y; have hy_eq := σ₁.injective heq_y; simp [y, hne] at hy_eq
  have hstep_eq : composeMinorChain (n := fun m ↦ (f m).arity) π
      (le_of_lt (by decide : (0 : Fin 2) < 1)) j₀ = π 0 j₀ := by
    have hle : (0 : Fin 2) ≤ (0 : Fin 1).castSucc := le_refl 0
    simpa [composeMinorChain_refl] using
      composeMinorChain_step_right (n := fun m ↦ (f m).arity) π hle j₀
  exact ⟨j₁, Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨j₀, Finset.mem_singleton_self j₀,
    by rw [hstep_eq, hmin]⟩, Finset.mem_singleton_self j₁⟩⟩

private noncomputable def finGraphToK3Instance (I : SimpleGraph.FinGraph) : FinRelInstance 2 where
  numVerts := I.1
  tuples :=
    let _ := Classical.decRel I.2.Adj
    (List.range I.1).flatMap fun u ↦ (List.range I.1).flatMap fun v ↦
      if hu : u < I.1 then if hv : v < I.1 then if u < v ∧ I.2.Adj ⟨u, hu⟩ ⟨v, hv⟩ then
        [fun i ↦ if i = 0 then ⟨u, hu⟩ else ⟨v, hv⟩] else [] else [] else []

private lemma mem_finGraphToK3Instance_iff (I : SimpleGraph.FinGraph) :
    I ∈ threeColorableLanguage ↔ finGraphToK3Instance I ∈ pcspYes k3RelStruct := by
  classical
  rw [mem_threeColorableLanguage_iff, mem_pcspYes_iff, hasRelHom_iff]; constructor
  · rintro ⟨C⟩; refine ⟨C, isRelHom_iff.mpr fun t ht ↦ ?_⟩
    rw [FinRelInstance.mem_toRelStruct_iff] at ht; dsimp only [finGraphToK3Instance] at ht
    rcases List.mem_flatMap.mp ht with ⟨u, hu_mem, ht'⟩
    rcases List.mem_flatMap.mp ht' with ⟨v, hv_mem, ht''⟩
    have hu := List.mem_range.mp hu_mem; have hv := List.mem_range.mp hv_mem
    simp only [hu, hv, ↓reduceDIte] at ht''; split_ifs at ht'' with hadj
    · rcases List.mem_singleton.mp ht'' with rfl; exact mem_k3RelStruct_iff.mpr (C.valid hadj.2)
    · cases ht''
  · rintro ⟨c, hc⟩; refine ⟨SimpleGraph.Coloring.mk c fun {u v} huv ↦ ?_⟩
    rcases lt_trichotomy u.1 v.1 with hlt | heq | hgt
    · have ht : (fun i : Fin 2 ↦ if i = 0 then u else v) ∈ (finGraphToK3Instance I).tuples := by
        dsimp only [finGraphToK3Instance]
        exact List.mem_flatMap.mpr ⟨u.1, List.mem_range.mpr u.2,
          List.mem_flatMap.mpr ⟨v.1, List.mem_range.mpr v.2, by simp [u.2, v.2, hlt, huv]⟩⟩
      exact mem_k3RelStruct_iff.mp (isRelHom_iff.mp hc _ ht)
    · exact False.elim (I.2.loopless.irrefl u (Fin.ext heq ▸ huv))
    · have ht : (fun i : Fin 2 ↦ if i = 0 then v else u) ∈ (finGraphToK3Instance I).tuples := by
        dsimp only [finGraphToK3Instance]
        exact List.mem_flatMap.mpr ⟨v.1, List.mem_range.mpr v.2,
          List.mem_flatMap.mpr ⟨u.1, List.mem_range.mpr u.2, by simp [v.2, u.2, hgt, huv.symm]⟩⟩
      exact (mem_k3RelStruct_iff.mp (isRelHom_iff.mp hc _ ht)).symm

private lemma getD_encodeFinGraph_eq_decide (I : SimpleGraph.FinGraph) {u v : ℕ}
    (hu : u < I.1) (hv : v < I.1) :
    (SimpleGraph.encodeFinGraph I).getD (u * I.1 + v) false =
      let _ := Classical.decRel I.2.Adj; decide (I.2.Adj ⟨u, hu⟩ ⟨v, hv⟩) := by
  classical
  have hlen : u * I.1 + v < (SimpleGraph.encodeFinGraph I).length := by
    rw [SimpleGraph.length_encodeFinGraph]; nlinarith
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
  let f : Fin I.1 → List Bool := fun a ↦ (List.finRange I.1).map fun b ↦ decide (I.2.Adj a b)
  have hf_len : ∀ a, (f a).length = I.1 := fun _ ↦ by simp [f]
  have haux : ∀ (L : List (Fin I.1)) (k : ℕ) (hk : k < L.length),
      (L.flatMap f)[k * I.1 + v]'(by
        rw [List.length_flatMap, List.map_congr_left fun a _ ↦ hf_len a,
          List.map_const', List.sum_replicate, smul_eq_mul]; nlinarith) =
        (f (L[k]'hk))[v]'(by rw [hf_len]; exact hv) := by
    intro L; induction L with
    | nil => intro _ hk; cases hk
    | cons a as ih =>
      intro k hk; cases k with
      | zero => simpa using List.getElem_append_left (by rw [hf_len]; exact hv)
      | succ k =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        rw [List.getElem_append_right (by rw [hf_len]; nlinarith)]
        have hsub : (k + 1) * I.1 + v - (f a).length = k * I.1 + v := by
          rw [hf_len, Nat.add_one_mul]; omega
        simp only [hsub]; exact ih k (Nat.lt_of_succ_lt_succ hk)
  have hres := haux (List.finRange I.1) u (by simp [hu])
  have heq : (SimpleGraph.encodeFinGraph I)[u * I.1 + v]'hlen =
      ((List.finRange I.1).flatMap f)[u * I.1 + v]'(hlen.trans_eq
        (congrArg List.length (SimpleGraph.encodeFinGraph_def I))) :=
    List.getElem_of_eq (SimpleGraph.encodeFinGraph_def I) _
  rw [heq, hres]; simp [f, List.getElem_finRange]

private lemma computableInPolyTime_finGraphToK3Instance :
    ComputableInPolyTime SimpleGraph.encodeFinGraph (encodeFinRelInstance 2)
      finGraphToK3Instance := by
  classical
  have hbits0 : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hN : ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit (fun I ↦ I.1) :=
    ((computableInPolyTime_length SimpleGraph.encodeFinGraph).comp
      computableInPolyTime_isqrt_unary).of_eq fun I ↦ by
      dsimp only [Function.comp_apply]; rw [SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]
  let encU := encodeProdList SimpleGraph.encodeFinGraph unaryUnit
  let encUV := encodeProdList encU unaryUnit
  have hI_uv := (computableInPolyTime_fst encU unaryUnit).comp
    (computableInPolyTime_fst SimpleGraph.encodeFinGraph unaryUnit)
  have hu_uv := (computableInPolyTime_fst encU unaryUnit).comp
    (computableInPolyTime_snd SimpleGraph.encodeFinGraph unaryUnit)
  have hv_uv := computableInPolyTime_snd encU unaryUnit
  have hadj_uv := ((hI_uv.comp hbits0).prodMk
    (((hu_uv.prodMk (hI_uv.comp hN)).comp computableInPolyTime_mul_unary |>.prodMk hv_uv).comp
      computableInPolyTime_add_unary)).comp computableInPolyTime_list_getD
  have hcond_uv := ((hu_uv.prodMk hv_uv).comp computableInPolyTime_lt_unary).and hadj_uv
  have hpair_bits := ComputableInPolyTime.ite hcond_uv
    (((hu_uv.comp computableInPolyTime_encodeUnaryNat).prodMk
      (hv_uv.comp computableInPolyTime_encodeUnaryNat)).comp computableInPolyTime_list_append)
    (computableInPolyTime_const encUV (id : List Bool → List Bool) [])
  have hrow := ComputableInPolyTime.build_flatMap_bool
    ((computableInPolyTime_fst SimpleGraph.encodeFinGraph unaryUnit).comp hN) hpair_bits
  refine (((hN.comp computableInPolyTime_encodeUnaryNat).prodMk
    (ComputableInPolyTime.build_flatMap_bool hN hrow)).comp
      computableInPolyTime_list_append).of_encode_eq fun I ↦ ?_
  dsimp only [Function.comp_apply]; rw [encodeFinRelInstance_def]
  refine congrArg₂ (· ++ ·) rfl ?_
  change (finGraphToK3Instance I).tuples.flatMap
      (fun t ↦ (List.finRange 2).flatMap fun i ↦ encodeUnaryNat (t i).1) =
    (List.range I.1).flatMap fun u ↦ (List.range I.1).flatMap fun v ↦
      if (decide (u < v) && (SimpleGraph.encodeFinGraph I).getD (u * I.1 + v) false) = true then
        encodeUnaryNat u ++ encodeUnaryNat v else []
  dsimp only [finGraphToK3Instance]; rw [List.flatMap_assoc]
  refine List.flatMap_congr fun u hu_mem ↦ ?_; have hu : u < I.1 := List.mem_range.mp hu_mem
  rw [List.flatMap_assoc]; refine List.flatMap_congr fun v hv_mem ↦ ?_
  have hv : v < I.1 := List.mem_range.mp hv_mem
  rw [getD_encodeFinGraph_eq_decide I hu hv]
  by_cases hc : u < v ∧ I.2.Adj ⟨u, hu⟩ ⟨v, hv⟩ <;>
    simp [hu, hv, hc, decide_eq_true_eq, List.finRange_succ]

/-- Positive base case (proved unconditionally under standard Lean axioms): `PCSP(K_3, K_3)` is
`IsPromiseNPHard` by polynomial-time reduction from `threeColorableLanguage`. -/
theorem isPromiseNPHard_pcsp_k3RelStruct :
    IsPromiseNPHard (encodeFinRelInstance 2) (pcspYes k3RelStruct) (pcspNo k3RelStruct) :=
  IsPromiseNPHard.of_threeSAT_reducible
    (((polyTimePromiseReducible_compl_iff encodeThreeSAT SimpleGraph.encodeFinGraph
      threeSATLanguage threeColorableLanguage).mpr
        polyTimeManyOneReducible_threeSAT_threeColorable).trans
      (polyTimePromiseReducible_iff.mpr
        ⟨finGraphToK3Instance, computableInPolyTime_finGraphToK3Instance,
          fun I hI ↦ (mem_finGraphToK3Instance_iff I).mp hI,
          fun I hI ↦ mem_pcspNo_iff.mpr fun hhom ↦
            hI ((mem_finGraphToK3Instance_iff I).mpr (mem_pcspYes_iff.mpr hhom))⟩))

/-! ### Section 3: Unconditional Negative / Sharpness Case $K_2$ (Standard Lean Axioms) -/

/-- Canonical single-edge template `K_2` as a binary `RelStruct (Fin 2) 2` (`t 0 ≠ t 1`). -/
@[expose]
def k2RelStruct : RelStruct (Fin 2) 2 where rel := {t | t 0 ≠ t 1}

lemma k2RelStruct_def : k2RelStruct = ⟨{t : Fin 2 → Fin 2 | t 0 ≠ t 1}⟩ := by rfl

@[simp, grind =]
lemma mem_k2RelStruct_iff {t : Fin 2 → Fin 2} : t ∈ k2RelStruct.rel ↔ t 0 ≠ t 1 := Iff.rfl

/-- Odd-arity Boolean majority function `Fin (2 * m + 1) → Fin 2 → Fin 2`: outputs `1` iff
strictly more than half of the coordinates equal `1`. -/
def majOddFin2 (m : ℕ) (x : Fin (2 * m + 1) → Fin 2) : Fin 2 :=
  if (Finset.univ.filter fun j ↦ x j = 1).card ≥ m + 1 then 1 else 0

/-- Every odd-arity Boolean majority `majOddFin2 m` is a polymorphism of `(K_2, K_2)`. -/
theorem isPolymorphism_k2RelStruct_majOdd (m : ℕ) :
    IsPolymorphism k2RelStruct k2RelStruct (majOddFin2 m) := by
  rw [isPolymorphism_iff]; intro M hM; rw [mem_k2RelStruct_iff]
  have hcomp : (Finset.univ.filter fun j : Fin (2 * m + 1) ↦ M 1 j = 1) =
      (Finset.univ.filter fun j : Fin (2 * m + 1) ↦ M 0 j = 1)ᶜ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
    have hne : M 0 j ≠ M 1 j := mem_k2RelStruct_iff.mp (hM j)
    rcases (by omega : (M 0 j).1 = 0 ∨ (M 0 j).1 = 1) with h0 | h0 <;>
      rcases (by omega : (M 1 j).1 = 0 ∨ (M 1 j).1 = 1) with h1 | h1 <;>
      first | exact absurd (Fin.ext (h0.trans h1.symm)) hne | simp [Fin.ext_iff, h0, h1]
  have hsum := congrArg Finset.card hcomp ▸
    Finset.card_add_card_compl (Finset.univ.filter fun j : Fin (2 * m + 1) ↦ M 0 j = 1)
  rw [Fintype.card_fin] at hsum; dsimp only [majOddFin2]
  split_ifs with h0 h1 <;> intro heq <;> [omega; cases heq; cases heq; omega]

private lemma majOddFin2_minor_perm (m : ℕ) (σ : Equiv.Perm (Fin (2 * m + 1))) :
    IsMinor (majOddFin2 m) σ (majOddFin2 m) := by
  rw [isMinor_iff]; intro x; dsimp only [majOddFin2]
  have hcard : (Finset.univ.filter fun j : Fin (2 * m + 1) ↦ x (σ j) = 1).card =
      (Finset.univ.filter fun j : Fin (2 * m + 1) ↦ x j = 1).card :=
    Finset.card_bij (fun j _ ↦ σ j)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h ↦ σ.injective h)
      (fun j hj ↦ ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa using (Finset.mem_filter.mp hj).2⟩, by simp⟩)
  rw [hcard]

private lemma composeMinorChain_const_eq_iterate {l N : ℕ} (σ : Fin N → Fin N) :
    ∀ (d : ℕ) {a b : Fin (l + 1)} (hab : a ≤ b), b.1 - a.1 = d → ∀ (z : Fin N),
      composeMinorChain (n := fun _ ↦ N) (fun _ ↦ σ) hab z = σ^[d] z
  | 0, a, b, hab, hd, z => by
    obtain rfl : a = b := Fin.ext (by change a.1 ≤ b.1 at hab; omega)
    rw [composeMinorChain_refl]; rfl
  | d + 1, a, b, hab, hd, z => by
    rcases b with ⟨_ | m, hm⟩
    · have : a.1 ≤ 0 := Fin.le_def.mp hab; change (0 : ℕ) - a.1 = d + 1 at hd; omega
    · have ha_le : a.1 ≤ m := by
        have hab' : a.1 ≤ m + 1 := Fin.le_def.mp hab; have hsub : m + 1 - a.1 = d + 1 := hd; omega
      have hik : a ≤ (⟨m, Nat.lt_of_succ_lt_succ hm⟩ : Fin l).castSucc := Fin.le_def.mpr ha_le
      have heq : composeMinorChain (n := fun _ ↦ N) (fun _ ↦ σ) hab z =
          σ (composeMinorChain (n := fun _ ↦ N) (fun _ ↦ σ) hik z) := by
        simpa using composeMinorChain_step_right (n := fun _ ↦ N) (fun _ ↦ σ) hik z
      have hsub : m - a.1 = d := by change (m + 1) - a.1 = d + 1 at hd; omega
      rw [heq, composeMinorChain_const_eq_iterate σ d hik hsub z, Function.iterate_succ_apply']

/-- Sharpness obstruction (proved under standard Lean axioms): `(K_2, K_2)` fails
`HasChainMinorSelector k2RelStruct k2RelStruct k l` for ALL bounds `k, l : ℕ`. -/
theorem not_hasChainMinorSelector_k2RelStruct (k l : ℕ) :
    ¬ HasChainMinorSelector k2RelStruct k2RelStruct k l := by
  classical
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · exact not_hasChainMinorSelector_zero_chain (HasRelHom.refl k2RelStruct)
  · intro hsel; rcases hasChainMinorSelector_iff.mp hsel with ⟨sel, hcard, hchain⟩
    let M := (l + 1) * k; let N := 2 * M + 1
    let f₀ : PolyElem k2RelStruct k2RelStruct :=
      { arity := N, arity_pos := by omega, fn := majOddFin2 M
        isPoly := isPolymorphism_k2RelStruct_majOdd M }
    let S := sel f₀; let s := S.card
    have hls_le : (l + 1) * s ≤ N := by
      have : (l + 1) * s ≤ (l + 1) * k := Nat.mul_le_mul_left _ (hcard f₀); omega
    have hN_split : s + (N - s) = N := by
      have : s ≤ N := (Finset.card_le_univ S).trans_eq (Fintype.card_fin N); omega
    let eS : ↥S ≃ Fin s := Fintype.equivFinOfCardEq (by simp [s])
    let eC : ↥(Finset.univ \ S) ≃ Fin (N - s) := Fintype.equivFinOfCardEq (by
      rw [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ S),
        Finset.card_univ, Fintype.card_fin])
    let permPos : Fin N ≃ Fin N := (Equiv.sumCompl (· ∈ S)).symm.trans
      ((eS.sumCongr ((Equiv.subtypeEquivRight fun a ↦ by simp).trans eC)).trans
        (finSumFinEquiv.trans (Fin.castOrderIso hN_split).toEquiv))
    let blockEquiv : Fin ((l + 1) * s) ≃ Fin (l + 1) × Fin s := finProdFinEquiv.symm
    let shiftBlock : Equiv.Perm (Fin ((l + 1) * s)) :=
      blockEquiv.symm.permCongr ((Equiv.addRight (1 : Fin (l + 1))).prodCongr (Equiv.refl (Fin s)))
    let domSubEquiv : Fin ((l + 1) * s) ≃ {a : Fin N // a.1 < (l + 1) * s} :=
      { toFun := fun c ↦ ⟨⟨c.1, lt_of_lt_of_le c.2 hls_le⟩, c.2⟩
        invFun := fun a ↦ ⟨a.1.1, a.2⟩
        left_inv := fun _ ↦ Fin.ext rfl, right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) }
    let shiftIdx : Equiv.Perm (Fin N) := shiftBlock.extendDomain domSubEquiv
    let σ : Equiv.Perm (Fin N) := permPos.symm.permCongr shiftIdx
    obtain ⟨i, j, hij, y, hy⟩ := hchain (fun _ ↦ f₀) (fun _ ↦ σ) fun _ ↦ majOddFin2_minor_perm M σ
    rcases Finset.mem_inter.mp hy with ⟨hy_img, hy_sel⟩
    rcases Finset.mem_image.mp hy_img with ⟨x, hx_sel, hxy⟩
    rw [composeMinorChain_const_eq_iterate (σ : Fin N → Fin N) (j.1 - i.1) (le_of_lt hij) rfl x]
      at hxy
    have permPos_lt : ∀ z ∈ S, (permPos z).1 < s := fun z hz ↦ by
      have hz_in : (Equiv.sumCompl (· ∈ S)).symm z = Sum.inl ⟨z, hz⟩ := by simp [hz]
      have h_eq : permPos z = Fin.cast hN_split (finSumFinEquiv (Sum.inl (eS ⟨z, hz⟩))) := by
        dsimp only [permPos, Equiv.trans_apply]; rw [hz_in]; rfl
      rw [h_eq]; simp
    have hx_lt := permPos_lt x hx_sel; have hy_lt := permPos_lt y hy_sel
    let d := j.1 - i.1; have hd_pos : 1 ≤ d := Nat.sub_pos_of_lt (Fin.lt_def.mp hij)
    have hd_lt : d < l + 1 := by have := j.2; omega
    have hperm_pow : ∀ m : ℕ, σ ^ m = permPos.symm.permCongr (shiftIdx ^ m) := fun m ↦ by
      induction m with | zero => ext a; simp | succ m ih => rw [pow_succ, ih, pow_succ,
        ← Equiv.permCongr_mul]
    let x' : Fin ((l + 1) * s) :=
      ⟨(permPos x).1, lt_of_lt_of_le hx_lt (Nat.le_mul_of_pos_left s (Nat.succ_pos l))⟩
    have hblk_pow : ∀ m : ℕ, shiftBlock ^ m = blockEquiv.symm.permCongr
        (((Equiv.addRight (1 : Fin (l + 1))) ^ m).prodCongr (Equiv.refl (Fin s))) := fun m ↦ by
      induction m with | zero => ext p; simp | succ m ih =>
        rw [pow_succ, ih, pow_succ]
        change (blockEquiv.symm.permCongr _) * (blockEquiv.symm.permCongr _) = _
        rw [← Equiv.permCongr_mul]; congr 1
    have hx_pair0 : (blockEquiv x').1 = (0 : Fin (l + 1)) := by
      ext; simp [blockEquiv, finProdFinEquiv_symm_apply, x', Fin.coe_divNat, Nat.div_eq_of_lt hx_lt]
    have hadd_pow : ∀ m : ℕ, ((Equiv.addRight (1 : Fin (l + 1))) ^ m) 0 = ⟨m % (l + 1),
        Nat.mod_lt m (Nat.succ_pos l)⟩ := fun m ↦ by
      induction m with | zero => ext; simp | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, Equiv.coe_addRight, ih]
        ext; simp [Fin.add_def, Nat.mod_add_mod]
    have hfin_eq : permPos y =
        (domSubEquiv (blockEquiv.symm (⟨d, hd_lt⟩, (blockEquiv x').2))).1 := by
      have h1 : permPos y = (shiftIdx ^ d) (permPos x) := by
        have hxy' : (σ ^ d) x = y := by simpa [Equiv.Perm.coe_pow] using hxy
        rw [← hxy', hperm_pow d, Equiv.permCongr_apply]; simp
      have h2 : (shiftIdx ^ d) (permPos x) = (domSubEquiv ((shiftBlock ^ d) x')).1 := by
        rw [(Equiv.Perm.extendDomain_pow shiftBlock domSubEquiv d).symm]
        exact Equiv.Perm.extendDomain_apply_image (shiftBlock ^ d) domSubEquiv x'
      have h3 : (shiftBlock ^ d) x' = blockEquiv.symm (⟨d, hd_lt⟩, (blockEquiv x').2) := by
        rw [hblk_pow d, Equiv.permCongr_apply, Equiv.prodCongr_apply]
        simp only [blockEquiv, Equiv.symm_symm, Equiv.coe_refl]
        change finProdFinEquiv ((Equiv.addRight 1 ^ d) (finProdFinEquiv.symm x').1,
          (finProdFinEquiv.symm x').2) = _
        rw [show (finProdFinEquiv.symm x').1 = 0 from hx_pair0, hadd_pow d]
        exact congrArg (fun q ↦ finProdFinEquiv (q, (finProdFinEquiv.symm x').2))
          (Fin.ext (Nat.mod_eq_of_lt hd_lt))
      exact h1.trans (h2.trans (congrArg (fun q ↦ (domSubEquiv q).1) h3))
    have hy_ge : s ≤ (permPos y).1 := by
      have hval : (permPos y).1 = (blockEquiv x').2.1 + s * d := congrArg Fin.val hfin_eq
      have : s ≤ s * d := Nat.le_mul_of_pos_right s hd_pos; omega
    omega

/-- Negative / sharpness boundary (proved under standard Lean axioms): `PCSP(K_2, K_2)` is
decidable in deterministic polynomial time (`PromiseInP`) by reduction to
`bipartiteFinGraphLanguage_inP`. -/
theorem promiseInP_pcsp_k2RelStruct :
    PromiseInP (encodeFinRelInstance 2) (pcspYes k2RelStruct) (pcspNo k2RelStruct) := by
  classical
  let toGraph : FinRelInstance 2 → SimpleGraph.FinGraph := fun I ↦
    ⟨I.numVerts,
      { Adj := fun u v ↦ u ≠ v ∧ ∃ t ∈ I.tuples, (t 0 = u ∧ t 1 = v) ∨ (t 0 = v ∧ t 1 = u)
        symm := ⟨fun _ _ ⟨hne, t, ht, h⟩ ↦ ⟨hne.symm, t, ht, h.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ }⟩
  let hasLoop : FinRelInstance 2 → Bool := fun I ↦ I.tuples.any fun t ↦ decide (t 0 = t 1)
  have hdec_iff (I : FinRelInstance 2) :
      (!(hasLoop I) && isBipartiteFinGraphDecider (toGraph I)) = true ↔
        HasRelHom I.toRelStruct k2RelStruct := by
    rw [Bool.and_eq_true, Bool.not_eq_true', isBipartiteFinGraphDecider_eq_true_iff]
    simp only [hasLoop, List.any_eq_false, decide_eq_true_eq]; rw [hasRelHom_iff]; constructor
    · rintro ⟨hnoloop, ⟨C⟩⟩
      exact ⟨C, isRelHom_iff.mpr fun t ht ↦
        mem_k2RelStruct_iff.mpr (C.valid ⟨hnoloop t ht, t, ht, Or.inl ⟨rfl, rfl⟩⟩)⟩
    · rintro ⟨c, hc⟩
      have hnoloop : ∀ t ∈ I.tuples, t 0 ≠ t 1 := fun t ht heq ↦
        (mem_k2RelStruct_iff.mp (isRelHom_iff.mp hc t ht)) (congrArg c heq)
      refine ⟨hnoloop, ⟨SimpleGraph.Coloring.mk c fun {u v} huv ↦ ?_⟩⟩
      rcases huv with ⟨_, t, ht, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
        [exact mem_k2RelStruct_iff.mp (isRelHom_iff.mp hc t ht);
         exact (mem_k2RelStruct_iff.mp (isRelHom_iff.mp hc t ht)).symm]
  have hloop_poly : ComputableInPolyTime (encodeFinRelInstance 2) encodeBool hasLoop := by
    refine ((computableInPolyTime_numTuples (by decide : 1 ≤ 2)).exists_lt
      (((computableInPolyTime_tupleCoord (r := 2) 0).prodMk
        (computableInPolyTime_tupleCoord (r := 2) 1)).comp
          computableInPolyTime_eq_unary)).of_eq fun I ↦ ?_
    dsimp only [hasLoop, Function.comp_apply]; apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, decide_eq_true_eq]; constructor
    · rintro ⟨m, hm, heqm⟩; have hm' := List.mem_range.mp hm
      rw [List.getElem?_eq_getElem hm'] at heqm
      exact ⟨I.tuples[m], List.getElem_mem hm', Fin.ext heqm⟩
    · rintro ⟨t, ht, heqt⟩; obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp ht
      exact ⟨m, List.mem_range.mpr hm, by
        rw [List.getElem?_eq_getElem hm]; exact congrArg Fin.val heqt⟩
  have htoGraph_poly : ComputableInPolyTime (encodeFinRelInstance 2) SimpleGraph.encodeFinGraph
      toGraph := by
    let encU := encodeProdList (encodeFinRelInstance 2) unaryUnit
    have hV0 := computableInPolyTime_numVerts 2
    have hE0 := computableInPolyTime_numTuples (by decide : 1 ≤ 2)
    have hI_u := computableInPolyTime_fst (encodeFinRelInstance 2) unaryUnit
    have hk_u := computableInPolyTime_snd (encodeFinRelInstance 2) unaryUnit
    have hu_u := (hk_u.prodMk (hI_u.comp hV0)).comp computableInPolyTime_div_unary
    have hv_u := (hk_u.prodMk (hI_u.comp hV0)).comp computableInPolyTime_mod_unary
    have hI_m := (computableInPolyTime_fst encU unaryUnit).comp hI_u
    have hk_m := (computableInPolyTime_fst encU unaryUnit).comp hk_u
    have hm_m := computableInPolyTime_snd encU unaryUnit
    have ht0 := (hI_m.prodMk hm_m).comp (computableInPolyTime_tupleCoord (r := 2) 0)
    have ht1 := (hI_m.prodMk hm_m).comp (computableInPolyTime_tupleCoord (r := 2) 1)
    have hu_m := (hk_m.prodMk (hI_m.comp hV0)).comp computableInPolyTime_div_unary
    have hv_m := (hk_m.prodMk (hI_m.comp hV0)).comp computableInPolyTime_mod_unary
    have hbit := ((hu_u.prodMk hv_u).comp computableInPolyTime_eq_unary).not.and
      ((hI_u.comp hE0).exists_lt
        ((((ht0.prodMk hu_m).comp computableInPolyTime_eq_unary).and
          ((ht1.prodMk hv_m).comp computableInPolyTime_eq_unary)).or
         (((ht0.prodMk hv_m).comp computableInPolyTime_eq_unary).and
          ((ht1.prodMk hu_m).comp computableInPolyTime_eq_unary))))
    refine (((hV0.prodMk hV0).comp computableInPolyTime_mul_unary).build_bool_list
      hbit).of_encode_eq fun I ↦ ?_
    have hlen : (SimpleGraph.encodeFinGraph (toGraph I)).length = I.numVerts * I.numVerts :=
      SimpleGraph.length_encodeFinGraph _
    refine List.ext_getElem (by simp [hlen]) fun k hk1 _ ↦ ?_; rw [hlen] at hk1
    have hn_pos : 0 < I.numVerts := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hk1
    let u : Fin I.numVerts := ⟨k / I.numVerts, Nat.div_lt_of_lt_mul hk1⟩
    let v : Fin I.numVerts := ⟨k % I.numVerts, Nat.mod_lt k hn_pos⟩
    have hmul : u.1 * I.numVerts + v.1 = k := by
      dsimp only [u, v]; rw [Nat.mul_comm]; exact Nat.div_add_mod k I.numVerts
    have hget := getD_encodeFinGraph_eq_decide (toGraph I) u.2 v.2
    rw [hmul, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; exact hk1),
      Option.getD_some] at hget
    rw [hget]; simp only [List.getElem_map, List.getElem_range]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true,
      List.any_eq_true, List.mem_range, toGraph, Function.comp_apply]
    constructor
    · rintro ⟨hne, t, ht, hdir⟩; obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp ht
      refine ⟨decide_eq_false_iff_not.mpr fun h ↦ hne (Fin.ext h), m, hm, ?_⟩
      rw [List.getElem?_eq_getElem hm]
      rcases hdir with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> [left; right] <;>
        exact ⟨congrArg Fin.val h0, congrArg Fin.val h1⟩
    · rintro ⟨hne, m, hm, hdir⟩
      refine ⟨fun h ↦ by simp only [decide_eq_false_iff_not] at hne; exact hne (congrArg Fin.val h),
        I.tuples[m], List.getElem_mem hm, ?_⟩
      rw [List.getElem?_eq_getElem hm] at hdir
      rcases hdir with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> [left; right] <;> exact ⟨Fin.ext h0, Fin.ext h1⟩
  have hdec_poly : ComputableInPolyTime (encodeFinRelInstance 2) encodeBool
      (fun I ↦ !(hasLoop I) && isBipartiteFinGraphDecider (toGraph I)) :=
    (hloop_poly.not.and (htoGraph_poly.comp computableInPolyTime_isBipartiteFinGraph)).of_eq
      fun _ ↦ rfl
  refine promiseInP_iff.mpr ⟨_, hdec_poly, fun I hI ↦ (hdec_iff I).mpr (mem_pcspYes_iff.mp hI),
    fun I hI ↦ by
      cases hval : !(hasLoop I) && isBipartiteFinGraphDecider (toGraph I) with
      | false => rfl | true => exact False.elim ((mem_pcspNo_iff.mp hI) ((hdec_iff I).mp hval))⟩

end Computability
