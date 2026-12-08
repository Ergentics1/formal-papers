module

public import PaperLib.Logic.ProofTheory.FormulaCodec

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Operations on $4$-Bit Prefix Polish De Morgan Formulas

Deterministic polynomial-time operations on $4$-bit Prefix Polish encoded De Morgan formulas
(`BooleanCircuit.Formula.encodeFormula`): syntactic combinators, an $8$-bit bottom-up tree
automaton recognizing width-$3$ depth-$1$/$3/2$ formulas, variable-set extraction, polynomial-time
evaluation, auxiliary bitmask and capped-doubling helpers, and prefix-free disjunction splitting.

## Main declarations

- **Syntactic combinators (`BooleanCircuit.Formula`)**: `botBits`, `topBits`, `complBits`,
  `infBits`, `supBits`, `computableInPolyTime_complBits`, `computableInPolyTime_infBits`,
  `computableInPolyTime_supBits`.
- **Width-$3$ depth-$1$/$3/2$ automaton (`BooleanCircuit.Formula`)**: `depthTag`, `depthTag_spec`,
  `evalDepthTagBits`, `evalDepthTagBits_encodeFormula`, `isPiDepthOneBits`, `isSigmaDepthOneBits`,
  `isDepth32Bits`, `isPiDepthOneBits_iff`, `isSigmaDepthOneBits_iff`, `isDepth32Bits_iff`,
  `computableInPolyTime_isPiDepthOneBits`, `computableInPolyTime_isSigmaDepthOneBits`,
  `computableInPolyTime_isDepth32Bits`.
- **Evaluation & variable extraction (`BooleanCircuit.Formula`)**: `listMemEncoded`,
  `listMemEncoded_iff`, `computableInPolyTime_listMemEncoded`, `subsetByMask`,
  `mem_decodeBoolListList_subsetByMask`, `computableInPolyTime_subsetByMask`, `evalFormulaBits`,
  `evalFormulaBits_encodeFormula`, `computableInPolyTime_evalFormulaBits`, `varsOfFormulaBits`,
  `varsOfFormulaBits_spec`, `segCount_varsOfFormulaBits`,
  `computableInPolyTime_varsOfFormulaBits`, `pow2Capped`, `pow2Capped_eq`,
  `computableInPolyTime_pow2Capped`.
- **Disjunction splitting (`BooleanCircuit.Formula`)**: `firstFormulaEnd`,
  `firstFormulaEnd_encodeFormula_append`, `computableInPolyTime_firstFormulaEnd`,
  `unDisjListEncoded`, `unDisjListEncoded_disjList`, `computableInPolyTime_unDisjListEncoded`.
-/

public section

namespace BooleanCircuit.Formula

open Computability

section OpsPolyHelpers
private abbrev idB : List Bool → List Bool := id
private abbrev PT {α β αΓ βΓ : Type} := @ComputableInPolyTime α β αΓ βΓ
private lemma ptId {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) : PT ea ea id :=
  computableInPolyTime_id ea
private lemma ptK {α β αΓ βΓ : Type} [Finite αΓ] (ea : α → List αΓ) (eb : β → List βΓ)
    (b : β) : PT ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma ptFst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} : PT (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma ptSnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} : PT (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma ptLen {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool} (hf : PT ea idB f) :
    PT ea unaryUnit (fun x ↦ (f x).length) := hf.comp (computableInPolyTime_length idB)
private lemma ptAdd {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : PT ea unaryUnit f) (hg : PT ea unaryUnit g) : PT ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma ptSub {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : PT ea unaryUnit f) (hg : PT ea unaryUnit g) : PT ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma ptMul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : PT ea unaryUnit f) (hg : PT ea unaryUnit g) : PT ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma ptDiv {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : PT ea unaryUnit f) (hg : PT ea unaryUnit g) : PT ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma ptLe {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : PT ea unaryUnit f) (hg : PT ea unaryUnit g) :
    PT ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma ptGetD {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool} {g : α → ℕ}
    (hf : PT ea idB f) (hg : PT ea unaryUnit g) :
    PT ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
private lemma ptTail {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool} (hf : PT ea idB f) :
    PT ea idB (fun x ↦ (f x).tail) := hf.comp computableInPolyTime_list_tail
private lemma ptCons {α αΓ : Type} {ea : α → List αΓ} {b : α → Bool} {f : α → List Bool}
    (hb : PT ea encodeBool b) (hf : PT ea idB f) : PT ea idB (fun x ↦ b x :: f x) :=
  (hb.prodMk hf).comp computableInPolyTime_list_cons
private lemma ptBitL {α αΓ : Type} {ea : α → List αΓ} {b : α → Bool}
    (hb : PT ea encodeBool b) : PT ea idB (fun x ↦ [b x]) :=
  hb.comp computableInPolyTime_list_encodeBool_to_list
private lemma ptApp {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : PT ea idB f) (hg : PT ea idB g) : PT ea idB (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append
private lemma ptRep {α αΓ : Type} {ea : α → List αΓ} {n : α → ℕ} {b : α → Bool}
    (hn : PT ea unaryUnit n) (hb : PT ea encodeBool b) :
    PT ea idB (fun x ↦ List.replicate (n x) (b x)) :=
  (hn.prodMk hb).comp computableInPolyTime_list_replicate
private lemma ptDrop {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {f : α → List Bool}
    {k : α → ℕ} (hf : PT ea idB f) (hk : PT ea unaryUnit k) :
    PT ea idB (fun x ↦ (f x).drop (k x)) :=
  ((ptSub (ptLen hf) hk).build_bool_list
    (ptGetD (ptFst.comp hf) (ptAdd (ptFst.comp hk) ptSnd))).of_eq fun x ↦
    List.ext_getElem (by simp) fun i hi _ ↦ by
      simp only [List.length_map, List.length_range] at hi
      simp [List.getD_eq_getElem?_getD, show k x + i < (f x).length by omega]
private lemma ptTake {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {f : α → List Bool}
    {k : α → ℕ} (hf : PT ea idB f) (hk : PT ea unaryUnit k) :
    PT ea idB (fun x ↦ (f x).take (k x)) :=
  ((ComputableInPolyTime.ite (ptLe hk (ptLen hf)) hk (ptLen hf)).build_bool_list
    (ptGetD (ptFst.comp hf) ptSnd)).of_eq fun x ↦
    List.ext_getElem (by
      simp only [List.length_map, List.length_range, List.length_take]
      split_ifs with h
      · simp only [decide_eq_true_eq] at h; omega
      · simp only [Bool.not_eq_true, decide_eq_false_iff_not] at h; omega) fun i hi _ ↦ by
      simp only [List.length_map, List.length_range] at hi
      have hlt : i < (f x).length := by
        split_ifs at hi with h
        · simp only [decide_eq_true_eq] at h; omega
        · exact hi
      simp [List.getD_eq_getElem?_getD, hlt]
private lemma ptEncSeg {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool} (hf : PT ea idB f) :
    PT ea idB (fun x ↦ encodeBoolList (f x)) := hf.comp computableInPolyTime_encodeBoolList
private lemma ptSegGet {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool} {i : α → ℕ}
    (hf : PT ea idB f) (hi : PT ea unaryUnit i) : PT ea idB (fun x ↦ segGet (f x) (i x)) :=
  (hf.prodMk hi).comp computableInPolyTime_segGet
private lemma ptSeg3 {α αΓ : Type} {ea : α → List αΓ} {f₁ f₂ f₃ : α → List Bool}
    (h₁ : PT ea idB f₁) (h₂ : PT ea idB f₂) (h₃ : PT ea idB f₃) :
    PT ea idB (fun x ↦ encodeBoolListList [f₁ x, f₂ x, f₃ x]) :=
  (ptApp (ptEncSeg h₁) (ptApp (ptEncSeg h₂) (ptEncSeg h₃))).of_eq fun _ ↦ by
    simp [encodeBoolListList_cons, encodeBoolListList_nil]
private abbrev ptIte := @ComputableInPolyTime.ite
private def nibEq (w : List Bool) (k : ℕ) (c0 c1 c2 c3 : Bool) : Bool :=
  (w.getD (4 * k) false == c0) && (w.getD (4 * k + 1) false == c1) &&
  (w.getD (4 * k + 2) false == c2) && (w.getD (4 * k + 3) false == c3)
private lemma ptNibEq {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {w : α → List Bool}
    {k : α → ℕ} (c0 c1 c2 c3 : Bool) (hw : PT ea idB w) (hk : PT ea unaryUnit k) :
    PT ea encodeBool (fun x ↦ nibEq (w x) (k x) c0 c1 c2 c3) :=
  let b (r : ℕ) := ptGetD hw (ptAdd (ptMul (ptK ea unaryUnit 4) hk) (ptK ea unaryUnit r))
  ((((b 0).beq_bool (ptK ea encodeBool c0)).and ((b 1).beq_bool (ptK ea encodeBool c1))).and
    ((b 2).beq_bool (ptK ea encodeBool c2))).and ((b 3).beq_bool (ptK ea encodeBool c3))
private lemma nibEq_append_mid (pre mid suf : List Bool) (hpre : pre.length % 4 = 0)
    {k : ℕ} (hk : 4 * k + 3 < mid.length) (c0 c1 c2 c3 : Bool) :
    nibEq (pre ++ mid ++ suf) (pre.length / 4 + k) c0 c1 c2 c3 = nibEq mid k c0 c1 c2 c3 := by
  have hr : ∀ r ≤ 3, (pre ++ mid ++ suf).getD (4 * (pre.length / 4 + k) + r) false =
      mid.getD (4 * k + r) false := fun r hr ↦ by
    simp only [show 4 * (pre.length / 4 + k) + r = pre.length + (4 * k + r) by omega,
      List.getD_eq_getElem?_getD, List.append_assoc,
      List.getElem?_append_right (by omega : pre.length ≤ pre.length + (4 * k + r)),
      Nat.add_sub_cancel_left, List.getElem?_append_left (by omega : 4 * k + r < mid.length)]
  have h0 := hr 0 (by omega); simp only [Nat.add_zero] at h0
  simp only [nibEq, h0, hr 1 (by omega), hr 2 (by omega), hr 3 (by omega)]
private lemma iterUnary_range' {α : Type} {s₁ s₂ : (α × ℕ) × List Bool → List Bool}
    {i₁ : α → List Bool} {x₁ x₂ : α} {st₀ : List Bool} (j₀ m : ℕ)
    (h0 : iterUnary s₁ i₁ x₁ j₀ = st₀)
    (hstep : ∀ t < m, ∀ st, s₁ ((x₁, j₀ + t), st) = s₂ ((x₂, t), st)) :
    iterUnary s₁ i₁ x₁ (j₀ + m) = iterUnary s₂ (fun _ ↦ st₀) x₂ m := by
  induction m with
  | zero => simpa using h0
  | succ m ih =>
    rw [← Nat.add_assoc, iterUnary_succ, ih fun t ht ↦ hstep t (by omega), iterUnary_succ,
      hstep m (Nat.lt_succ_self m)]
private lemma iterUnary_r2l_mid' {γ : Type} {s : ((γ × List Bool) × ℕ) × List Bool → List Bool}
    {i : γ × List Bool → List Bool} (c : γ)
    (hs : ∀ pre mid suf t st, pre.length % 4 = 0 → suf.length % 4 = 0 → t < mid.length / 4 →
      s (((c, pre ++ mid ++ suf), suf.length / 4 + t), st) = s (((c, mid), t), st))
    (pre mid suf : List Bool) (hp : pre.length % 4 = 0) (hsuf : suf.length % 4 = 0) :
    iterUnary s i (c, pre ++ mid ++ suf) (suf.length / 4 + mid.length / 4) =
      iterUnary s (fun _ ↦ iterUnary s i (c, pre ++ mid ++ suf) (suf.length / 4))
        (c, mid) (mid.length / 4) :=
  iterUnary_range' (suf.length / 4) (mid.length / 4) rfl fun t ht st ↦
    hs pre mid suf t st hp hsuf ht
private lemma iterUnary_r2l_nil' {γ : Type} {s : ((γ × List Bool) × ℕ) × List Bool → List Bool}
    {st₀ : List Bool} (c : γ)
    (hs : ∀ pre mid suf t st, pre.length % 4 = 0 → suf.length % 4 = 0 → t < mid.length / 4 →
      s (((c, pre ++ mid ++ suf), suf.length / 4 + t), st) = s (((c, mid), t), st))
    (pre mid : List Bool) (hp : pre.length % 4 = 0) :
    iterUnary s (fun _ ↦ st₀) (c, pre ++ mid) (mid.length / 4) =
      iterUnary s (fun _ ↦ st₀) (c, mid) (mid.length / 4) := by
  simpa using iterUnary_r2l_mid' c hs pre mid [] hp rfl (i := fun _ ↦ st₀)
end OpsPolyHelpers

/-! ### Syntactic Combinators on Encoded Formulas -/

section SyntacticCombinators

/-- Encoded `.bot` formula (`[false, false, false, false]`). -/
def botBits : List Bool := [false, false, false, false]
/-- Definitional unfolding of `Formula.botBits`. -/
lemma botBits_def : botBits = [false, false, false, false] := by rfl
/-- `botBits = encodeFormula .bot`. -/
@[simp, grind =] lemma botBits_eq : botBits = encodeFormula .bot := by
  simp [botBits_def, encodeFormula_bot]
/-- Encoded `.top` formula (`[false, false, false, true]`). -/
def topBits : List Bool := [false, false, false, true]
/-- Definitional unfolding of `Formula.topBits`. -/
lemma topBits_def : topBits = [false, false, false, true] := by rfl
/-- `topBits = encodeFormula .top`. -/
@[simp, grind =] lemma topBits_eq : topBits = encodeFormula .top := by
  simp [topBits_def, encodeFormula_top]
/-- Prepends the negation nibble `[false, false, true, false]` to an encoded formula. -/
def complBits (w : List Bool) : List Bool := [false, false, true, false] ++ w
/-- Definitional unfolding of `Formula.complBits`. -/
lemma complBits_def (w : List Bool) : complBits w = [false, false, true, false] ++ w := by rfl
/-- `complBits (encodeFormula φ) = encodeFormula φ.compl`. -/
@[simp, grind =] lemma complBits_encodeFormula (φ : Formula ℕ) :
    complBits (encodeFormula φ) = encodeFormula φ.compl := by
  simp [complBits_def, encodeFormula_compl]
/-- Prepends the conjunction nibble `[false, false, true, true]` to two encoded formulas. -/
def infBits (w₁ w₂ : List Bool) : List Bool := [false, false, true, true] ++ w₁ ++ w₂
/-- Definitional unfolding of `Formula.infBits`. -/
lemma infBits_def (w₁ w₂ : List Bool) :
    infBits w₁ w₂ = [false, false, true, true] ++ w₁ ++ w₂ := by rfl
/-- `infBits (encodeFormula φ₁) (encodeFormula φ₂) = encodeFormula (φ₁.inf φ₂)`. -/
@[simp, grind =] lemma infBits_encodeFormula (φ₁ φ₂ : Formula ℕ) :
    infBits (encodeFormula φ₁) (encodeFormula φ₂) = encodeFormula (φ₁.inf φ₂) := by
  simp [infBits_def, encodeFormula_inf]
/-- Prepends the disjunction nibble `[false, true, false, false]` to two encoded formulas. -/
def supBits (w₁ w₂ : List Bool) : List Bool := [false, true, false, false] ++ w₁ ++ w₂
/-- Definitional unfolding of `Formula.supBits`. -/
lemma supBits_def (w₁ w₂ : List Bool) :
    supBits w₁ w₂ = [false, true, false, false] ++ w₁ ++ w₂ := by rfl
/-- `supBits (encodeFormula φ₁) (encodeFormula φ₂) = encodeFormula (φ₁.sup φ₂)`. -/
@[simp, grind =] lemma supBits_encodeFormula (φ₁ φ₂ : Formula ℕ) :
    supBits (encodeFormula φ₁) (encodeFormula φ₂) = encodeFormula (φ₁.sup φ₂) := by
  simp [supBits_def, encodeFormula_sup]
/-- `complBits` is computable in polynomial time. -/
theorem computableInPolyTime_complBits :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) complBits :=
  ptApp (ptK idB idB [false, false, true, false]) (ptId idB)
/-- `infBits` is computable in polynomial time. -/
theorem computableInPolyTime_infBits :
    ComputableInPolyTime
      (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ infBits p.1 p.2) :=
  ptApp (ptApp (ptK _ idB [false, false, true, true]) ptFst) ptSnd
/-- `supBits` is computable in polynomial time. -/
theorem computableInPolyTime_supBits :
    ComputableInPolyTime
      (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ supBits p.1 p.2) :=
  ptApp (ptApp (ptK _ idB [false, true, false, false]) ptFst) ptSnd

end SyntacticCombinators

/-! ### Bottom-Up $8$-Bit Bounded-Depth Tree Automaton -/

section BoundedDepthAutomaton

/-- Bottom-up $8$-bit bounded-depth syntactic classification vector
`[isAtom, isLit, isCl2, isCl3, isTm2, isTm3, isPi1, isSig1]` of `φ : Formula ℕ`. -/
def depthTag : Formula ℕ → List Bool
  | .bot | .top | .var _ => [true, true, false, false, false, false, true, true]
  | .compl φ =>
    let t := depthTag φ
    [false, t.getD 0 false, false, false, false, false, t.getD 0 false, t.getD 6 false]
  | .inf φ₁ φ₂ =>
    let a := depthTag φ₁; let b := depthTag φ₂
    let tm2 := a.getD 1 false && b.getD 1 false
    let tm3 := a.getD 1 false && b.getD 4 false
    [false, false, false, false, tm2, tm3, a.getD 6 false && b.getD 6 false, tm2 || tm3]
  | .sup φ₁ φ₂ =>
    let a := depthTag φ₁; let b := depthTag φ₂
    let cl2 := a.getD 1 false && b.getD 1 false
    let cl3 := a.getD 1 false && b.getD 2 false
    [false, false, cl2, cl3, false, false, cl2 || cl3, a.getD 7 false && b.getD 7 false]
/-- Definitional unfolding of `Formula.depthTag`. -/
lemma depthTag_def (φ : Formula ℕ) : depthTag φ = match φ with
    | .bot | .top | .var _ => [true, true, false, false, false, false, true, true]
    | .compl ψ =>
      let t := depthTag ψ
      [false, t.getD 0 false, false, false, false, false, t.getD 0 false, t.getD 6 false]
    | .inf φ₁ φ₂ =>
      let a := depthTag φ₁; let b := depthTag φ₂
      let tm2 := a.getD 1 false && b.getD 1 false
      let tm3 := a.getD 1 false && b.getD 4 false
      [false, false, false, false, tm2, tm3, a.getD 6 false && b.getD 6 false, tm2 || tm3]
    | .sup φ₁ φ₂ =>
      let a := depthTag φ₁; let b := depthTag φ₂
      let cl2 := a.getD 1 false && b.getD 1 false
      let cl3 := a.getD 1 false && b.getD 2 false
      [false, false, cl2, cl3, false, false, cl2 || cl3, a.getD 7 false && b.getD 7 false] := by
  cases φ <;> rfl
/-- Every `depthTag φ` has length `8`. -/
@[simp, grind =] lemma length_depthTag (φ : Formula ℕ) : (depthTag φ).length = 8 := by
  cases φ <;> rfl

/-- Exact specification of all eight bits of `depthTag φ`. -/
theorem depthTag_spec (φ : Formula ℕ) :
    ((depthTag φ).getD 0 false = true ↔ φ = .bot ∨ φ = .top ∨ ∃ x, φ = .var x) ∧
    ((depthTag φ).getD 1 false = true ↔ φ.IsLiteral) ∧
    ((depthTag φ).getD 2 false = true ↔
      ∃ ℓ₁ ℓ₂ : Formula ℕ, φ = ℓ₁.sup ℓ₂ ∧ ℓ₁.IsLiteral ∧ ℓ₂.IsLiteral) ∧
    ((depthTag φ).getD 3 false = true ↔
      ∃ ℓ₁ ℓ₂ ℓ₃ : Formula ℕ, φ = ℓ₁.sup (ℓ₂.sup ℓ₃) ∧
        ℓ₁.IsLiteral ∧ ℓ₂.IsLiteral ∧ ℓ₃.IsLiteral) ∧
    ((depthTag φ).getD 4 false = true ↔
      ∃ ℓ₁ ℓ₂ : Formula ℕ, φ = ℓ₁.inf ℓ₂ ∧ ℓ₁.IsLiteral ∧ ℓ₂.IsLiteral) ∧
    ((depthTag φ).getD 5 false = true ↔
      ∃ ℓ₁ ℓ₂ ℓ₃ : Formula ℕ, φ = ℓ₁.inf (ℓ₂.inf ℓ₃) ∧
        ℓ₁.IsLiteral ∧ ℓ₂.IsLiteral ∧ ℓ₃.IsLiteral) ∧
    ((depthTag φ).getD 6 false = true ↔ φ.IsPiDepthOne) ∧
    ((depthTag φ).getD 7 false = true ↔ φ.IsSigmaDepthOne) := by
  induction φ with
  | bot =>
    refine ⟨by simp [depthTag], by simp [depthTag, IsLiteral.bot], by simp [depthTag],
      by simp [depthTag], by simp [depthTag], by simp [depthTag],
      by simp [depthTag, IsPiDepthOne.bot], by simp [depthTag, IsSigmaDepthOne.bot]⟩
  | top =>
    refine ⟨by simp [depthTag], by simp [depthTag, IsLiteral.top], by simp [depthTag],
      by simp [depthTag], by simp [depthTag], by simp [depthTag],
      by simp [depthTag, IsPiDepthOne.top], by simp [depthTag, IsSigmaDepthOne.top]⟩
  | var x =>
    refine ⟨by simp [depthTag], by simp [depthTag, IsLiteral.var], by simp [depthTag],
      by simp [depthTag], by simp [depthTag], by simp [depthTag],
      by simp [depthTag, IsPiDepthOne.clause (IsWidth3Clause.lit (IsLiteral.var x))],
      by simp [depthTag, IsSigmaDepthOne.term (IsWidth3Term.lit (IsLiteral.var x))]⟩
  | compl ψ ih =>
    obtain ⟨h0, _, _, _, _, _, h6, _⟩ := ih
    have hlit : ψ.compl.IsLiteral ↔ (depthTag ψ).getD 0 false = true := by
      rw [h0]; constructor
      · intro h; cases h with
        | compl_bot => exact Or.inl rfl | compl_top => exact Or.inr (Or.inl rfl)
        | compl_var x => exact Or.inr (Or.inr ⟨x, rfl⟩)
      · rintro (rfl | rfl | ⟨x, rfl⟩)
        exacts [.compl_bot, .compl_top, .compl_var x]
    have hpi : ψ.compl.IsPiDepthOne ↔ (depthTag ψ).getD 0 false = true := by
      rw [← hlit]; constructor
      · intro h; cases h with | clause hc => cases hc with | lit hl => exact hl
      · exact fun hl ↦ .clause (.lit hl)
    have hsig : ψ.compl.IsSigmaDepthOne ↔ (depthTag ψ).getD 6 false = true := by
      rw [h6]; constructor
      · intro h; cases h with
        | term ht => cases ht with
          | lit hl => cases hl with
            | compl_bot => exact .bot | compl_top => exact .top
            | compl_var x => exact .clause (.lit (.var x))
        | compl_pi hp => exact hp
      · exact .compl_pi
    refine ⟨by simp [depthTag], by simpa [depthTag] using hlit.symm, by simp [depthTag],
      by simp [depthTag], by simp [depthTag], by simp [depthTag],
      by simpa [depthTag] using hpi.symm, by simpa [depthTag] using hsig.symm⟩
  | inf φ₁ φ₂ ih₁ ih₂ =>
    obtain ⟨_, h1₁, _, _, _, _, h6₁, _⟩ := ih₁
    obtain ⟨_, h1₂, _, _, h4₂, _, h6₂, _⟩ := ih₂
    have htm2 : ((depthTag φ₁).getD 1 false && (depthTag φ₂).getD 1 false) = true ↔
        ∃ ℓ₁ ℓ₂ : Formula ℕ, φ₁.inf φ₂ = ℓ₁.inf ℓ₂ ∧ ℓ₁.IsLiteral ∧ ℓ₂.IsLiteral := by
      simp only [Bool.and_eq_true, h1₁, h1₂]
      refine ⟨fun ⟨a, b⟩ ↦ ⟨φ₁, φ₂, rfl, a, b⟩, fun ⟨_, _, h, a, b⟩ ↦ ?_⟩
      injection h with e1 e2; subst e1; subst e2; exact ⟨a, b⟩
    have htm3 : ((depthTag φ₁).getD 1 false && (depthTag φ₂).getD 4 false) = true ↔
        ∃ ℓ₁ ℓ₂ ℓ₃ : Formula ℕ, φ₁.inf φ₂ = ℓ₁.inf (ℓ₂.inf ℓ₃) ∧
          ℓ₁.IsLiteral ∧ ℓ₂.IsLiteral ∧ ℓ₃.IsLiteral := by
      simp only [Bool.and_eq_true, h1₁, h4₂]
      refine ⟨fun ⟨a, ℓ₂, ℓ₃, e, b, c⟩ ↦ ⟨φ₁, ℓ₂, ℓ₃, by rw [e], a, b, c⟩,
        fun ⟨_, ℓ₂, ℓ₃, h, a, b, c⟩ ↦ ?_⟩
      injection h with e1 e2; subst e1; exact ⟨a, ℓ₂, ℓ₃, e2, b, c⟩
    have hpi : ((depthTag φ₁).getD 6 false && (depthTag φ₂).getD 6 false) = true ↔
        (φ₁.inf φ₂).IsPiDepthOne := by
      simp only [Bool.and_eq_true, h6₁, h6₂]
      exact ⟨fun ⟨a, b⟩ ↦ .inf a b, fun h ↦ by cases h with
        | clause hc => cases hc with | lit hl => cases hl
        | inf a b => exact ⟨a, b⟩⟩
    have hsig : (((depthTag φ₁).getD 1 false && (depthTag φ₂).getD 1 false) ||
        ((depthTag φ₁).getD 1 false && (depthTag φ₂).getD 4 false)) = true ↔
        (φ₁.inf φ₂).IsSigmaDepthOne := by
      simp only [Bool.or_eq_true, htm2, htm3]
      constructor
      · rintro (⟨_, _, h, a, b⟩ | ⟨_, _, _, h, a, b, c⟩) <;> rw [h]
        exacts [.term (.inf₂ a b), .term (.inf₃ a b c)]
      · intro h; cases h with
        | term ht => cases ht with
          | lit hl => cases hl
          | inf₂ a b => exact Or.inl ⟨_, _, rfl, a, b⟩
          | inf₃ a b c => exact Or.inr ⟨_, _, _, rfl, a, b, c⟩
    refine ⟨by simp [depthTag], ⟨fun h ↦ by simp [depthTag] at h, fun h ↦ by cases h⟩,
      by simp [depthTag], by simp [depthTag], by simpa [depthTag] using htm2,
      by simpa [depthTag] using htm3, by simpa [depthTag] using hpi,
      by simpa [depthTag] using hsig⟩
  | sup φ₁ φ₂ ih₁ ih₂ =>
    obtain ⟨_, h1₁, _, _, _, _, _, h7₁⟩ := ih₁
    obtain ⟨_, h1₂, h2₂, _, _, _, _, h7₂⟩ := ih₂
    have hcl2 : ((depthTag φ₁).getD 1 false && (depthTag φ₂).getD 1 false) = true ↔
        ∃ ℓ₁ ℓ₂ : Formula ℕ, φ₁.sup φ₂ = ℓ₁.sup ℓ₂ ∧ ℓ₁.IsLiteral ∧ ℓ₂.IsLiteral := by
      simp only [Bool.and_eq_true, h1₁, h1₂]
      refine ⟨fun ⟨a, b⟩ ↦ ⟨φ₁, φ₂, rfl, a, b⟩, fun ⟨_, _, h, a, b⟩ ↦ ?_⟩
      injection h with e1 e2; subst e1; subst e2; exact ⟨a, b⟩
    have hcl3 : ((depthTag φ₁).getD 1 false && (depthTag φ₂).getD 2 false) = true ↔
        ∃ ℓ₁ ℓ₂ ℓ₃ : Formula ℕ, φ₁.sup φ₂ = ℓ₁.sup (ℓ₂.sup ℓ₃) ∧
          ℓ₁.IsLiteral ∧ ℓ₂.IsLiteral ∧ ℓ₃.IsLiteral := by
      simp only [Bool.and_eq_true, h1₁, h2₂]
      refine ⟨fun ⟨a, ℓ₂, ℓ₃, e, b, c⟩ ↦ ⟨φ₁, ℓ₂, ℓ₃, by rw [e], a, b, c⟩,
        fun ⟨_, ℓ₂, ℓ₃, h, a, b, c⟩ ↦ ?_⟩
      injection h with e1 e2; subst e1; exact ⟨a, ℓ₂, ℓ₃, e2, b, c⟩
    have hpi : (((depthTag φ₁).getD 1 false && (depthTag φ₂).getD 1 false) ||
        ((depthTag φ₁).getD 1 false && (depthTag φ₂).getD 2 false)) = true ↔
        (φ₁.sup φ₂).IsPiDepthOne := by
      simp only [Bool.or_eq_true, hcl2, hcl3]
      constructor
      · rintro (⟨_, _, h, a, b⟩ | ⟨_, _, _, h, a, b, c⟩) <;> rw [h]
        exacts [.clause (.sup₂ a b), .clause (.sup₃ a b c)]
      · intro h; cases h with
        | clause hc => cases hc with
          | lit hl => cases hl
          | sup₂ a b => exact Or.inl ⟨_, _, rfl, a, b⟩
          | sup₃ a b c => exact Or.inr ⟨_, _, _, rfl, a, b, c⟩
    have hsig : ((depthTag φ₁).getD 7 false && (depthTag φ₂).getD 7 false) = true ↔
        (φ₁.sup φ₂).IsSigmaDepthOne := by
      simp only [Bool.and_eq_true, h7₁, h7₂]
      exact ⟨fun ⟨a, b⟩ ↦ .sup a b, fun h ↦ by cases h with
        | term ht => cases ht with | lit hl => cases hl
        | sup a b => exact ⟨a, b⟩⟩
    refine ⟨by simp [depthTag], ⟨fun h ↦ by simp [depthTag] at h, fun h ↦ by cases h⟩,
      by simpa [depthTag] using hcl2, by simpa [depthTag] using hcl3,
      by simp [depthTag], by simp [depthTag],
      by simpa [depthTag] using hpi, by simpa [depthTag] using hsig⟩

private def depthStep (p : ((Unit × List Bool) × ℕ) × List Bool) : List Bool :=
  let w := p.1.1.2; let k := w.length / 4 - 1 - p.1.2; let s := p.2
  if s.getD 0 false then
    if nibEq w k false true false true then
      [false, true, true, false, false, false, false, true, true] ++ s.tail
    else s
  else if nibEq w k false false false false || nibEq w k false false false true then
    [false, true, true, false, false, false, false, true, true] ++ s.tail
  else if nibEq w k true false false false then true :: s.tail
  else if nibEq w k false false true false then
    [false, false, s.getD 1 false, false, false, false, false, s.getD 1 false, s.getD 7 false] ++
      s.drop 9
  else if nibEq w k false false true true then
    let tm2 := s.getD 2 false && s.getD 10 false
    let tm3 := s.getD 2 false && s.getD 13 false
    [false, false, false, false, false, tm2, tm3, s.getD 7 false && s.getD 15 false,
      tm2 || tm3] ++ s.drop 17
  else if nibEq w k false true false false then
    let cl2 := s.getD 2 false && s.getD 10 false
    let cl3 := s.getD 2 false && s.getD 11 false
    [false, false, false, cl2, cl3, false, false, cl2 || cl3,
      s.getD 8 false && s.getD 16 false] ++ s.drop 17
  else s

/-- Bottom-up R2L stack automaton computing `depthTag` on $4$-bit Polish bitstrings. -/
def evalDepthTagBits (w : List Bool) : List Bool :=
  (iterUnary depthStep (fun _ ↦ [false]) ((), w) (w.length / 4)).tail
/-- Legacy definitional unfolding of `Formula.evalDepthTagBits` (retained for downstream
compatibility; callers should prefer `evalDepthTagBits_encodeFormula`). -/
lemma evalDepthTagBits_def (w : List Bool) :
    evalDepthTagBits w =
      let step : ((Unit × List Bool) × ℕ) × List Bool → List Bool := fun p ↦
        let w' := p.1.1.2; let k := w'.length / 4 - 1 - p.1.2; let s := p.2
        let n a b c d := (w'.getD (4 * k) false == a) && (w'.getD (4 * k + 1) false == b) &&
          (w'.getD (4 * k + 2) false == c) && (w'.getD (4 * k + 3) false == d)
        if s.getD 0 false then
          if n false true false true then
            [false, true, true, false, false, false, false, true, true] ++ s.tail
          else s
        else if n false false false false || n false false false true then
          [false, true, true, false, false, false, false, true, true] ++ s.tail
        else if n true false false false then true :: s.tail
        else if n false false true false then
          [false, false, s.getD 1 false, false, false, false, false, s.getD 1 false,
            s.getD 7 false] ++ s.drop 9
        else if n false false true true then
          let tm2 := s.getD 2 false && s.getD 10 false
          let tm3 := s.getD 2 false && s.getD 13 false
          [false, false, false, false, false, tm2, tm3, s.getD 7 false && s.getD 15 false,
            tm2 || tm3] ++ s.drop 17
        else if n false true false false then
          let cl2 := s.getD 2 false && s.getD 10 false
          let cl3 := s.getD 2 false && s.getD 11 false
          [false, false, false, cl2, cl3, false, false, cl2 || cl3,
            s.getD 8 false && s.getD 16 false] ++ s.drop 17
        else s
      (iterUnary step (fun _ ↦ [false]) ((), w) (w.length / 4)).tail := by rfl

private lemma depthStep_local (pre mid suf : List Bool) (t : ℕ) (st : List Bool)
    (hp : pre.length % 4 = 0) (hs : suf.length % 4 = 0) (ht : t < mid.length / 4) :
    depthStep ((((), pre ++ mid ++ suf), suf.length / 4 + t), st) =
      depthStep ((((), mid), t), st) := by
  have hk : (pre ++ mid ++ suf).length / 4 - 1 - (suf.length / 4 + t) =
      pre.length / 4 + (mid.length / 4 - 1 - t) := by simp only [List.length_append]; omega
  have hlt : 4 * (mid.length / 4 - 1 - t) + 3 < mid.length := by omega
  dsimp only [depthStep]; rw [hk]; simp only [nibEq_append_mid pre mid suf hp hlt]

private lemma depthStep_head (fr suf st : List Bool) (hfr : fr.length = 4)
    (hs : suf.length % 4 = 0) :
    depthStep ((((), fr ++ suf), suf.length / 4), st) = depthStep ((((), fr), 0), st) := by
  simpa using depthStep_local [] fr suf 0 st rfl hs (by simp [hfr])

private lemma depthStep_varBits (bs stk : List Bool) :
    iterUnary depthStep (fun _ ↦ false :: stk) ((), (bs.flatMap fun b ↦ [false, true, true, b]) ++
      [true, false, false, false]) (1 + bs.length) = true :: stk := by
  induction bs with
  | nil => simp [depthStep, nibEq]
  | cons b bs' ih =>
    let fr := [false, true, true, b]
    let mid := (bs'.flatMap fun c ↦ [false, true, true, c]) ++ [true, false, false, false]
    have h1 : iterUnary depthStep (fun _ ↦ false :: stk) ((), fr ++ mid) (mid.length / 4) =
        true :: stk := by
      rw [iterUnary_r2l_nil' () depthStep_local fr mid (by simp [fr]),
        show mid.length / 4 = 1 + bs'.length by simp [mid]; omega]; exact ih
    rw [show ((b :: bs').flatMap fun c ↦ [false, true, true, c]) ++ [true, false, false, false] =
        fr ++ mid by simp [fr, mid], List.length_cons,
      show 1 + (bs'.length + 1) = mid.length / 4 + 1 by simp [mid]; omega,
      iterUnary_succ, h1, depthStep_head fr mid _ rfl (by simp [mid])]
    cases b <;> simp [depthStep, nibEq, fr]

private lemma length_eight_eq {α : Type*} {L : List α} (h : L.length = 8) :
    ∃ a0 a1 a2 a3 a4 a5 a6 a7, L = [a0, a1, a2, a3, a4, a5, a6, a7] := by
  rcases L with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6,
    _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  case cons.cons.cons.cons.cons.cons.cons.cons.nil => exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl⟩
  all_goals simp at h

private lemma depthStep_formula (φ : Formula ℕ) (stk : List Bool) :
    iterUnary depthStep (fun _ ↦ false :: stk) ((), encodeFormula φ)
      ((encodeFormula φ).length / 4) = false :: (depthTag φ ++ stk) := by
  induction φ generalizing stk with
  | bot => simp [encodeFormula_bot, depthStep, nibEq, depthTag]
  | top => simp [encodeFormula_top, depthStep, nibEq, depthTag]
  | var x =>
    let bs := natToBitsLSB x
    let mid := (bs.flatMap fun b ↦ [false, true, true, b]) ++ [true, false, false, false]
    have h1 : iterUnary depthStep (fun _ ↦ false :: stk) ((), [false, true, false, true] ++ mid)
        (mid.length / 4) = true :: stk := by
      rw [iterUnary_r2l_nil' () depthStep_local _ mid rfl,
        show mid.length / 4 = 1 + bs.length by simp [mid]; omega]
      exact depthStep_varBits bs stk
    rw [encodeFormula_var, show [false, true, false, true] ++ (bs.flatMap fun b ↦
        [false, true, true, b]) ++ [true, false, false, false] = [false, true, false, true] ++ mid
        by simp [mid, bs],
      show ([false, true, false, true] ++ mid).length / 4 = mid.length / 4 + 1 by simp; omega,
      iterUnary_succ, h1, depthStep_head [false, true, false, true] mid _ rfl (by simp [mid])]
    simp [depthStep, nibEq, depthTag]
  | compl φ₁ ih =>
    have h1 : iterUnary depthStep (fun _ ↦ false :: stk)
        ((), [false, false, true, false] ++ encodeFormula φ₁) ((encodeFormula φ₁).length / 4) =
        false :: (depthTag φ₁ ++ stk) := by
      rw [iterUnary_r2l_nil' () depthStep_local _ (encodeFormula φ₁) rfl]; exact ih stk
    rw [encodeFormula_compl, show ([false, false, true, false] ++ encodeFormula φ₁).length / 4 =
        (encodeFormula φ₁).length / 4 + 1 by simp; omega, iterUnary_succ, h1,
      depthStep_head [false, false, true, false] _ _ rfl (length_encodeFormula_mod_four φ₁)]
    obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, hd⟩ := length_eight_eq (length_depthTag φ₁)
    simp [depthStep, nibEq, depthTag, hd]
  | inf φ₁ φ₂ ih₁ ih₂ | sup φ₁ φ₂ ih₁ ih₂ =>
    have hbin : ∀ op : List Bool, op.length = 4 →
        iterUnary depthStep (fun _ ↦ false :: stk) ((), op ++ encodeFormula φ₁ ++ encodeFormula φ₂)
          ((op ++ encodeFormula φ₁ ++ encodeFormula φ₂).length / 4) =
          depthStep ((((), op), 0), false :: (depthTag φ₁ ++ depthTag φ₂ ++ stk)) := fun op hop ↦ by
      have hm₁ := length_encodeFormula_mod_four φ₁; have hm₂ := length_encodeFormula_mod_four φ₂
      have h2 : iterUnary depthStep (fun _ ↦ false :: stk)
          ((), op ++ encodeFormula φ₁ ++ encodeFormula φ₂) ((encodeFormula φ₂).length / 4) =
          false :: (depthTag φ₂ ++ stk) := by
        rw [iterUnary_r2l_nil' () depthStep_local (op ++ encodeFormula φ₁) _ (by simp [hop])]
        exact ih₂ stk
      have h1 := iterUnary_r2l_mid' () depthStep_local op (encodeFormula φ₁) (encodeFormula φ₂)
        (by simp [hop]) hm₂ (i := fun _ ↦ false :: stk)
      rw [h2] at h1
      rw [show (op ++ encodeFormula φ₁ ++ encodeFormula φ₂).length / 4 =
          (encodeFormula φ₂).length / 4 + (encodeFormula φ₁).length / 4 + 1 by simp [hop]; omega,
        iterUnary_succ, h1.trans (ih₁ (depthTag φ₂ ++ stk)), List.append_assoc,
        show (encodeFormula φ₂).length / 4 + (encodeFormula φ₁).length / 4 =
          (encodeFormula φ₁ ++ encodeFormula φ₂).length / 4 by simp; omega,
        depthStep_head op _ _ hop (by simp; omega), List.append_assoc]
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, hd₁⟩ := length_eight_eq (length_depthTag φ₁)
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hd₂⟩ := length_eight_eq (length_depthTag φ₂)
    first
    | (rw [encodeFormula_inf, hbin [false, false, true, true] rfl];
        simp [depthStep, nibEq, depthTag, hd₁, hd₂])
    | (rw [encodeFormula_sup, hbin [false, true, false, false] rfl];
        simp [depthStep, nibEq, depthTag, hd₁, hd₂])

/-- On every encoded formula `encodeFormula φ`, `evalDepthTagBits` returns `depthTag φ`. -/
@[simp, grind =] theorem evalDepthTagBits_encodeFormula (φ : Formula ℕ) :
    evalDepthTagBits (encodeFormula φ) = depthTag φ := by
  have h := depthStep_formula φ []; simp only [List.append_nil] at h
  simp [evalDepthTagBits, h]

/-- Recognizes encoded $\Pi$-depth-$1$ formulas `encodeFormula φ` with `φ.IsPiDepthOne`. -/
def isPiDepthOneBits (w : List Bool) : Bool :=
  isWellFormedFormulaBits w && (evalDepthTagBits w).getD 6 false
/-- Definitional unfolding of `Formula.isPiDepthOneBits`. -/
lemma isPiDepthOneBits_def (w : List Bool) :
    isPiDepthOneBits w = (isWellFormedFormulaBits w && (evalDepthTagBits w).getD 6 false) := by rfl
/-- Recognizes encoded $\Sigma$-depth-$1$ formulas `encodeFormula φ` with `φ.IsSigmaDepthOne`. -/
def isSigmaDepthOneBits (w : List Bool) : Bool :=
  isWellFormedFormulaBits w && (evalDepthTagBits w).getD 7 false
/-- Definitional unfolding of `Formula.isSigmaDepthOneBits`. -/
lemma isSigmaDepthOneBits_def (w : List Bool) :
    isSigmaDepthOneBits w =
      (isWellFormedFormulaBits w && (evalDepthTagBits w).getD 7 false) := by rfl
/-- Recognizes encoded depth-$3/2$ formulas `encodeFormula φ` with `φ.IsDepth32`. -/
def isDepth32Bits (w : List Bool) : Bool :=
  isWellFormedFormulaBits w &&
    ((evalDepthTagBits w).getD 6 false || (evalDepthTagBits w).getD 7 false)
/-- Definitional unfolding of `Formula.isDepth32Bits`. -/
lemma isDepth32Bits_def (w : List Bool) : isDepth32Bits w = (isWellFormedFormulaBits w &&
    ((evalDepthTagBits w).getD 6 false || (evalDepthTagBits w).getD 7 false)) := by rfl

/-- Exact characterization of `isPiDepthOneBits`. -/
theorem isPiDepthOneBits_iff {w : List Bool} :
    isPiDepthOneBits w = true ↔ ∃ φ : Formula ℕ, w = encodeFormula φ ∧ φ.IsPiDepthOne := by
  simp only [isPiDepthOneBits, Bool.and_eq_true, isWellFormedFormulaBits_iff]
  refine ⟨fun ⟨⟨φ, hφ⟩, h⟩ ↦ ⟨φ, hφ, (depthTag_spec φ).2.2.2.2.2.2.1.mp (by simpa [hφ] using h)⟩,
    fun ⟨φ, hφ, h⟩ ↦ ⟨⟨φ, hφ⟩, by simpa [hφ] using (depthTag_spec φ).2.2.2.2.2.2.1.mpr h⟩⟩
/-- Exact characterization of `isSigmaDepthOneBits`. -/
theorem isSigmaDepthOneBits_iff {w : List Bool} :
    isSigmaDepthOneBits w = true ↔ ∃ φ : Formula ℕ, w = encodeFormula φ ∧ φ.IsSigmaDepthOne := by
  simp only [isSigmaDepthOneBits, Bool.and_eq_true, isWellFormedFormulaBits_iff]
  refine ⟨fun ⟨⟨φ, hφ⟩, h⟩ ↦ ⟨φ, hφ, (depthTag_spec φ).2.2.2.2.2.2.2.mp (by simpa [hφ] using h)⟩,
    fun ⟨φ, hφ, h⟩ ↦ ⟨⟨φ, hφ⟩, by simpa [hφ] using (depthTag_spec φ).2.2.2.2.2.2.2.mpr h⟩⟩
/-- Exact characterization of `isDepth32Bits`. -/
theorem isDepth32Bits_iff {w : List Bool} :
    isDepth32Bits w = true ↔ ∃ φ : Formula ℕ, w = encodeFormula φ ∧ φ.IsDepth32 := by
  simp only [isDepth32Bits, Bool.and_eq_true, Bool.or_eq_true, isWellFormedFormulaBits_iff,
    isDepth32_iff]
  refine ⟨fun ⟨⟨φ, hφ⟩, h⟩ ↦ ⟨φ, hφ, ?_⟩, fun ⟨φ, hφ, h⟩ ↦ ⟨⟨φ, hφ⟩, ?_⟩⟩
  · rcases h with h6 | h7
    · exact Or.inr ((depthTag_spec φ).2.2.2.2.2.2.1.mp (by simpa [hφ] using h6))
    · exact Or.inl ((depthTag_spec φ).2.2.2.2.2.2.2.mp (by simpa [hφ] using h7))
  · rcases h with hs | hp
    · exact Or.inr (by simpa [hφ] using (depthTag_spec φ).2.2.2.2.2.2.2.mpr hs)
    · exact Or.inl (by simpa [hφ] using (depthTag_spec φ).2.2.2.2.2.2.1.mpr hp)

private lemma computableInPolyTime_evalDepthTagBits :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      evalDepthTagBits := by
  let encP := encodeProdList (fun _ : Unit ↦ ([] : List Bool)) idB
  let encS := encodeProdList (encodeProdList encP unaryUnit) idB
  have hw : PT encS idB (fun p ↦ p.1.1.2) := ptFst.comp (ptFst.comp ptSnd)
  have hk : PT encS unaryUnit (fun p ↦ p.1.1.2.length / 4 - 1 - p.1.2) :=
    ptSub (ptSub (ptDiv (ptLen hw) (ptK encS unaryUnit 4)) (ptK encS unaryUnit 1))
      (ptFst.comp ptSnd)
  have sg (i : ℕ) : PT encS encodeBool (fun p ↦ p.2.getD i false) :=
    ptGetD ptSnd (ptK encS unaryUnit i)
  have hpush := ptApp (ptK encS idB [false, true, true, false, false, false, false, true, true])
    (ptTail ptSnd)
  have hcompl := ptApp (ptCons (ptK encS encodeBool false) (ptCons (ptK encS encodeBool false)
    (ptCons (sg 1) (ptCons (ptK encS encodeBool false) (ptCons (ptK encS encodeBool false)
      (ptCons (ptK encS encodeBool false) (ptCons (ptK encS encodeBool false)
        (ptCons (sg 1) (ptBitL (sg 7)))))))))) (ptDrop ptSnd (ptK encS unaryUnit 9))
  have htm2 := (sg 2).and (sg 10); have htm3 := (sg 2).and (sg 13)
  have hinf := ptApp (ptCons (ptK encS encodeBool false) (ptCons (ptK encS encodeBool false)
    (ptCons (ptK encS encodeBool false) (ptCons (ptK encS encodeBool false)
      (ptCons (ptK encS encodeBool false) (ptCons htm2 (ptCons htm3
        (ptCons ((sg 7).and (sg 15)) (ptBitL (htm2.or htm3))))))))))
    (ptDrop ptSnd (ptK encS unaryUnit 17))
  have hcl2 := (sg 2).and (sg 10); have hcl3 := (sg 2).and (sg 11)
  have hsup := ptApp (ptCons (ptK encS encodeBool false) (ptCons (ptK encS encodeBool false)
    (ptCons (ptK encS encodeBool false) (ptCons hcl2 (ptCons hcl3
      (ptCons (ptK encS encodeBool false) (ptCons (ptK encS encodeBool false)
        (ptCons (hcl2.or hcl3) (ptBitL ((sg 8).and (sg 16)))))))))))
    (ptDrop ptSnd (ptK encS unaryUnit 17))
  have hstep : PT encS idB depthStep :=
    (ptIte (sg 0) (ptIte (ptNibEq false true false true hw hk) hpush ptSnd)
      (ptIte ((ptNibEq false false false false hw hk).or (ptNibEq false false false true hw hk))
        hpush (ptIte (ptNibEq true false false false hw hk)
          (ptCons (ptK encS encodeBool true) (ptTail ptSnd))
          (ptIte (ptNibEq false false true false hw hk) hcompl
            (ptIte (ptNibEq false false true true hw hk) hinf
              (ptIte (ptNibEq false true false false hw hk) hsup ptSnd)))))).of_eq fun p ↦ by
        simp [depthStep]
  have hpair : PT idB encP (fun w ↦ ((), w)) :=
    (ptK idB (fun _ : Unit ↦ ([] : List Bool)) ()).prodMk (ptId idB)
  have hiter := ((ptDiv (ptLen ptSnd) (ptK encP unaryUnit 4)).iterate_unary
    (ptK encP idB [false]) hstep (Polynomial.C 8 * Polynomial.X + Polynomial.C 1) fun q j hj ↦ by
      have hb : (iterUnary depthStep (fun _ ↦ [false]) q j).length ≤ 8 * j + 1 := by
        induction j with
        | zero => simp
        | succ j ih =>
          rw [iterUnary_succ]; dsimp only [depthStep]; split_ifs <;> (try simp) <;> omega
      exact hb.trans (by
        simp only [length_encodeProdList, List.length_nil, zero_add, id_eq,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hj ⊢
        omega))
  exact (ptTail (hpair.comp hiter)).of_eq fun _ ↦ rfl

/-- `isPiDepthOneBits` is computable in polynomial time. -/
theorem computableInPolyTime_isPiDepthOneBits :
    ComputableInPolyTime (id : List Bool → List Bool) encodeBool isPiDepthOneBits :=
  computableInPolyTime_isWellFormedFormulaBits.and
    (ptGetD computableInPolyTime_evalDepthTagBits (ptK idB unaryUnit 6))
/-- `isSigmaDepthOneBits` is computable in polynomial time. -/
theorem computableInPolyTime_isSigmaDepthOneBits :
    ComputableInPolyTime (id : List Bool → List Bool) encodeBool isSigmaDepthOneBits :=
  computableInPolyTime_isWellFormedFormulaBits.and
    (ptGetD computableInPolyTime_evalDepthTagBits (ptK idB unaryUnit 7))
/-- `isDepth32Bits` is computable in polynomial time. -/
theorem computableInPolyTime_isDepth32Bits :
    ComputableInPolyTime (id : List Bool → List Bool) encodeBool isDepth32Bits :=
  computableInPolyTime_isWellFormedFormulaBits.and
    ((ptGetD computableInPolyTime_evalDepthTagBits (ptK idB unaryUnit 6)).or
      (ptGetD computableInPolyTime_evalDepthTagBits (ptK idB unaryUnit 7)))

end BoundedDepthAutomaton

/-! ### Variable Extraction, Evaluation, and Capped Power of Two -/

section EvaluationAndVars

/-- Tests whether `xBits` occurs as a segment in `posVars = encodeBoolListList L`. -/
def listMemEncoded (posVars xBits : List Bool) : Bool :=
  (List.range (segCount posVars)).any fun r ↦ listBeq (segGet posVars r) xBits
/-- Definitional unfolding of `Formula.listMemEncoded`. -/
lemma listMemEncoded_def (posVars xBits : List Bool) :
    listMemEncoded posVars xBits =
      (List.range (segCount posVars)).any fun r ↦ listBeq (segGet posVars r) xBits := by rfl
/-- Membership characterization for `Formula.listMemEncoded`. -/
@[simp, grind =] theorem listMemEncoded_iff {posVars xBits : List Bool} :
    listMemEncoded posVars xBits = true ↔ xBits ∈ decodeBoolListList posVars := by
  simp only [listMemEncoded_def, decodeBoolListList_def, List.any_eq_true, List.mem_range,
    listBeq_iff, List.mem_map]
/-- `listMemEncoded` is computable in polynomial time. -/
theorem computableInPolyTime_listMemEncoded :
    ComputableInPolyTime
      (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      encodeBool (fun p ↦ listMemEncoded p.1 p.2) :=
  ((ptFst.comp computableInPolyTime_segCount).exists_lt
    (((ptSegGet (ptFst.comp ptFst) ptSnd).prodMk (ptFst.comp ptSnd)).comp
      computableInPolyTime_listBeq)).of_eq fun _ ↦ rfl

/-- Selects the segments of `varsEnc` whose index `r` has bit `r` set in `natToBitsLSB j`. -/
def subsetByMask (varsEnc : List Bool) (j : ℕ) : List Bool :=
  (List.range (segCount varsEnc)).flatMap fun r ↦
    if (natToBitsLSB j).getD r false then encodeBoolList (segGet varsEnc r) else []
/-- Definitional unfolding of `Formula.subsetByMask`. -/
lemma subsetByMask_def (varsEnc : List Bool) (j : ℕ) :
    subsetByMask varsEnc j = (List.range (segCount varsEnc)).flatMap fun r ↦
      if (natToBitsLSB j).getD r false then encodeBoolList (segGet varsEnc r) else [] := by rfl
/-- Segments of `subsetByMask (encodeBoolListList L) j` are precisely those `L[r]` with
`(natToBitsLSB j).getD r false = true`. -/
theorem mem_decodeBoolListList_subsetByMask (L : List (List Bool)) (j : ℕ) (x : List Bool) :
    x ∈ decodeBoolListList (subsetByMask (encodeBoolListList L) j) ↔
      ∃ r : Fin L.length, L[r.val] = x ∧ (natToBitsLSB j).getD r.val false = true := by
  let Ls : List (List Bool) :=
    ((List.range L.length).filter fun r ↦ (natToBitsLSB j).getD r false).map fun r ↦ L.getD r []
  have hsub : subsetByMask (encodeBoolListList L) j = encodeBoolListList Ls := by
    rw [subsetByMask_def, segCount_encodeBoolListList]
    have hfl : ∀ xs : List ℕ, (xs.flatMap fun r ↦ if (natToBitsLSB j).getD r false then
        encodeBoolList (segGet (encodeBoolListList L) r) else []) =
        encodeBoolListList ((xs.filter fun r ↦ (natToBitsLSB j).getD r false).map fun r ↦
          L.getD r []) := fun xs ↦ by
      induction xs with
      | nil => rw [List.flatMap_nil, List.filter_nil, List.map_nil, encodeBoolListList_nil]
      | cons r rs ih =>
        simp only [segGet_encodeBoolListList] at ih
        simp only [List.flatMap_cons, List.filter_cons, segGet_encodeBoolListList]
        cases (natToBitsLSB j).getD r false
        · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, ih]
        · simp only [↓reduceIte, List.map_cons, encodeBoolListList_cons, ih]
    exact hfl (List.range L.length)
  rw [hsub, decodeBoolListList_encodeBoolListList]
  simp only [Ls, List.mem_map, List.mem_filter, List.mem_range]
  refine ⟨fun ⟨r, ⟨hr, hb⟩, hx⟩ ↦ ⟨⟨r, hr⟩, by simpa [List.getD_eq_getElem?_getD, hr] using hx, hb⟩,
    fun ⟨r, hx, hb⟩ ↦ ⟨r.val, ⟨r.isLt, hb⟩, by simpa [List.getD_eq_getElem?_getD, r.isLt] using hx⟩⟩
/-- `subsetByMask` is computable in polynomial time. -/
theorem computableInPolyTime_subsetByMask :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (id : List Bool → List Bool) (fun p ↦ subsetByMask p.1 p.2) :=
  ((ptFst.comp computableInPolyTime_segCount).build_flatMap_bool
    (ptIte (ptGetD ((ptFst.comp ptSnd).comp computableInPolyTime_natToBitsLSB_unary) ptSnd)
      (ptEncSeg (ptSegGet (ptFst.comp ptFst) ptSnd)) (ptK _ idB []))).of_eq fun _ ↦ rfl

private def evalStep (p : ((List Bool × List Bool) × ℕ) × List Bool) : List Bool :=
  let posVars := p.1.1.1; let w := p.1.1.2; let k := w.length / 4 - 1 - p.1.2; let s := p.2
  let inVar := (segGet s 0).getD 0 false; let vb := segGet s 1; let vs := segGet s 2
  if inVar then
    if nibEq w k false true true false then encodeBoolListList [[true], false :: vb, vs]
    else if nibEq w k false true true true then encodeBoolListList [[true], true :: vb, vs]
    else if nibEq w k false true false true then
      encodeBoolListList [[false], [], listMemEncoded posVars vb :: vs]
    else s
  else if nibEq w k false false false false then encodeBoolListList [[false], [], false :: vs]
  else if nibEq w k false false false true then encodeBoolListList [[false], [], true :: vs]
  else if nibEq w k true false false false then encodeBoolListList [[true], [], vs]
  else if nibEq w k false false true false then
    encodeBoolListList [[false], [], (!(vs.getD 0 false)) :: vs.tail]
  else if nibEq w k false false true true then
    encodeBoolListList [[false], [], (vs.getD 0 false && vs.getD 1 false) :: vs.drop 2]
  else if nibEq w k false true false false then
    encodeBoolListList [[false], [], (vs.getD 0 false || vs.getD 1 false) :: vs.drop 2]
  else s

/-- Evaluates encoded formula `w = encodeFormula φ` under positive variable list `posVars`. -/
def evalFormulaBits (posVars w : List Bool) : Bool :=
  (segGet (iterUnary evalStep (fun _ ↦ encodeBoolListList [[false], [], []])
    (posVars, w) (w.length / 4)) 2).getD 0 false
/-- Definitional unfolding of `Formula.evalFormulaBits`. -/
lemma evalFormulaBits_def (posVars w : List Bool) : evalFormulaBits posVars w =
    let step : ((List Bool × List Bool) × ℕ) × List Bool → List Bool := fun p ↦
      let pv := p.1.1.1; let w' := p.1.1.2; let k := w'.length / 4 - 1 - p.1.2; let s := p.2
      let inVar := (segGet s 0).getD 0 false; let vb := segGet s 1; let vs := segGet s 2
      let n a b c d := (w'.getD (4 * k) false == a) && (w'.getD (4 * k + 1) false == b) &&
        (w'.getD (4 * k + 2) false == c) && (w'.getD (4 * k + 3) false == d)
      if inVar then
        if n false true true false then encodeBoolListList [[true], false :: vb, vs]
        else if n false true true true then encodeBoolListList [[true], true :: vb, vs]
        else if n false true false true then
          encodeBoolListList [[false], [], listMemEncoded pv vb :: vs]
        else s
      else if n false false false false then encodeBoolListList [[false], [], false :: vs]
      else if n false false false true then encodeBoolListList [[false], [], true :: vs]
      else if n true false false false then encodeBoolListList [[true], [], vs]
      else if n false false true false then
        encodeBoolListList [[false], [], (!(vs.getD 0 false)) :: vs.tail]
      else if n false false true true then
        encodeBoolListList [[false], [], (vs.getD 0 false && vs.getD 1 false) :: vs.drop 2]
      else if n false true false false then
        encodeBoolListList [[false], [], (vs.getD 0 false || vs.getD 1 false) :: vs.drop 2]
      else s
    (segGet (iterUnary step (fun _ ↦ encodeBoolListList [[false], [], []])
      (posVars, w) (w.length / 4)) 2).getD 0 false := by rfl

private lemma evalStep_local (posVars pre mid suf : List Bool) (t : ℕ) (st : List Bool)
    (hp : pre.length % 4 = 0) (hs : suf.length % 4 = 0) (ht : t < mid.length / 4) :
    evalStep (((posVars, pre ++ mid ++ suf), suf.length / 4 + t), st) =
      evalStep (((posVars, mid), t), st) := by
  have hk : (pre ++ mid ++ suf).length / 4 - 1 - (suf.length / 4 + t) =
      pre.length / 4 + (mid.length / 4 - 1 - t) := by simp only [List.length_append]; omega
  have hlt : 4 * (mid.length / 4 - 1 - t) + 3 < mid.length := by omega
  dsimp only [evalStep]; rw [hk]; simp only [nibEq_append_mid pre mid suf hp hlt]

private lemma evalStep_head (posVars fr suf st : List Bool) (hfr : fr.length = 4)
    (hs : suf.length % 4 = 0) :
    evalStep (((posVars, fr ++ suf), suf.length / 4), st) = evalStep (((posVars, fr), 0), st) := by
  simpa using evalStep_local posVars [] fr suf 0 st rfl hs (by simp [hfr])

private lemma evalStep_varBits (posVars bs vs : List Bool) :
    iterUnary evalStep (fun _ ↦ encodeBoolListList [[false], [], vs])
      (posVars, (bs.flatMap fun b ↦ [false, true, true, b]) ++ [true, false, false, false])
      (1 + bs.length) = encodeBoolListList [[true], bs, vs] := by
  induction bs with
  | nil =>
    rw [List.flatMap_nil, List.nil_append, List.length_nil, Nat.add_zero,
      show (1 : ℕ) = 0 + 1 by rfl, iterUnary_succ, iterUnary_zero]
    dsimp only [evalStep]; simp only [segGet_encodeBoolListList]; simp [nibEq]
  | cons b bs' ih =>
    let fr := [false, true, true, b]
    let mid := (bs'.flatMap fun c ↦ [false, true, true, c]) ++ [true, false, false, false]
    have h1 : iterUnary evalStep (fun _ ↦ encodeBoolListList [[false], [], vs])
        (posVars, fr ++ mid) (mid.length / 4) = encodeBoolListList [[true], bs', vs] := by
      rw [iterUnary_r2l_nil' posVars (evalStep_local posVars) fr mid (by simp [fr]),
        show mid.length / 4 = 1 + bs'.length by simp [mid]; omega]; exact ih
    rw [show ((b :: bs').flatMap fun c ↦ [false, true, true, c]) ++ [true, false, false, false] =
        fr ++ mid by simp [fr, mid], List.length_cons,
      show 1 + (bs'.length + 1) = mid.length / 4 + 1 by simp [mid]; omega,
      iterUnary_succ, h1, evalStep_head posVars fr mid _ rfl (by simp [mid])]
    cases b <;> (dsimp only [evalStep]; simp only [segGet_encodeBoolListList]; simp [nibEq, fr])

private lemma evalStep_formula (posVars : List Bool) (φ : Formula ℕ) (vs : List Bool) :
    iterUnary evalStep (fun _ ↦ encodeBoolListList [[false], [], vs])
      (posVars, encodeFormula φ) ((encodeFormula φ).length / 4) =
      encodeBoolListList [[false], [],
        φ.eval (fun x ↦ listMemEncoded posVars (natToBitsLSB x)) :: vs] := by
  induction φ generalizing vs with
  | bot =>
    rw [encodeFormula_bot,
      show ([false, false, false, false] : List Bool).length / 4 = 0 + 1 by rfl,
      iterUnary_succ, iterUnary_zero]
    dsimp only [evalStep]; simp only [segGet_encodeBoolListList]; simp [nibEq]
  | top =>
    rw [encodeFormula_top,
      show ([false, false, false, true] : List Bool).length / 4 = 0 + 1 by rfl,
      iterUnary_succ, iterUnary_zero]
    dsimp only [evalStep]; simp only [segGet_encodeBoolListList]; simp [nibEq]
  | var x =>
    let bs := natToBitsLSB x
    let mid := (bs.flatMap fun b ↦ [false, true, true, b]) ++ [true, false, false, false]
    have h1 : iterUnary evalStep (fun _ ↦ encodeBoolListList [[false], [], vs])
        (posVars, [false, true, false, true] ++ mid) (mid.length / 4) =
        encodeBoolListList [[true], bs, vs] := by
      rw [iterUnary_r2l_nil' posVars (evalStep_local posVars) _ mid rfl,
        show mid.length / 4 = 1 + bs.length by simp [mid]; omega]
      exact evalStep_varBits posVars bs vs
    rw [encodeFormula_var, show [false, true, false, true] ++ (bs.flatMap fun b ↦
        [false, true, true, b]) ++ [true, false, false, false] = [false, true, false, true] ++ mid
        by simp [mid, bs],
      show ([false, true, false, true] ++ mid).length / 4 = mid.length / 4 + 1 by simp; omega,
      iterUnary_succ, h1,
      evalStep_head posVars [false, true, false, true] mid _ rfl (by simp [mid])]
    dsimp only [evalStep]; simp only [segGet_encodeBoolListList]; simp [nibEq, bs]
  | compl φ₁ ih =>
    have h1 : iterUnary evalStep (fun _ ↦ encodeBoolListList [[false], [], vs])
        (posVars, [false, false, true, false] ++ encodeFormula φ₁) ((encodeFormula φ₁).length / 4) =
        encodeBoolListList [[false], [],
          φ₁.eval (fun x ↦ listMemEncoded posVars (natToBitsLSB x)) :: vs] := by
      rw [iterUnary_r2l_nil' posVars (evalStep_local posVars) _ (encodeFormula φ₁) rfl]; exact ih vs
    rw [encodeFormula_compl, show ([false, false, true, false] ++ encodeFormula φ₁).length / 4 =
        (encodeFormula φ₁).length / 4 + 1 by simp; omega, iterUnary_succ, h1,
      evalStep_head posVars [false, false, true, false] _ _ rfl (length_encodeFormula_mod_four φ₁)]
    dsimp only [evalStep]; simp only [segGet_encodeBoolListList]; simp [nibEq, eval_compl]
  | inf φ₁ φ₂ ih₁ ih₂ | sup φ₁ φ₂ ih₁ ih₂ =>
    have hbin : ∀ op : List Bool, op.length = 4 →
        iterUnary evalStep (fun _ ↦ encodeBoolListList [[false], [], vs])
          (posVars, op ++ encodeFormula φ₁ ++ encodeFormula φ₂)
          ((op ++ encodeFormula φ₁ ++ encodeFormula φ₂).length / 4) =
          evalStep (((posVars, op), 0), encodeBoolListList [[false], [],
            φ₁.eval (fun x ↦ listMemEncoded posVars (natToBitsLSB x)) ::
            φ₂.eval (fun x ↦ listMemEncoded posVars (natToBitsLSB x)) :: vs]) := fun op hop ↦ by
      have hm₁ := length_encodeFormula_mod_four φ₁; have hm₂ := length_encodeFormula_mod_four φ₂
      have h2 : iterUnary evalStep (fun _ ↦ encodeBoolListList [[false], [], vs])
          (posVars, op ++ encodeFormula φ₁ ++ encodeFormula φ₂) ((encodeFormula φ₂).length / 4) =
          encodeBoolListList [[false], [],
            φ₂.eval (fun x ↦ listMemEncoded posVars (natToBitsLSB x)) :: vs] := by
        rw [iterUnary_r2l_nil' posVars (evalStep_local posVars) (op ++ encodeFormula φ₁) _
          (by simp [hop])]
        exact ih₂ vs
      have h1 := iterUnary_r2l_mid' posVars (evalStep_local posVars) op (encodeFormula φ₁)
        (encodeFormula φ₂) (by simp [hop]) hm₂
        (i := fun _ ↦ encodeBoolListList [[false], [], vs])
      rw [h2] at h1
      rw [show (op ++ encodeFormula φ₁ ++ encodeFormula φ₂).length / 4 =
          (encodeFormula φ₂).length / 4 + (encodeFormula φ₁).length / 4 + 1 by simp [hop]; omega,
        iterUnary_succ, h1.trans (ih₁ _), List.append_assoc,
        show (encodeFormula φ₂).length / 4 + (encodeFormula φ₁).length / 4 =
          (encodeFormula φ₁ ++ encodeFormula φ₂).length / 4 by simp; omega,
        evalStep_head posVars op _ _ hop (by simp; omega)]
    first
    | (rw [encodeFormula_inf, hbin [false, false, true, true] rfl];
        dsimp only [evalStep]; simp only [segGet_encodeBoolListList]; simp [nibEq, eval_inf])
    | (rw [encodeFormula_sup, hbin [false, true, false, false] rfl];
        dsimp only [evalStep]; simp only [segGet_encodeBoolListList]; simp [nibEq, eval_sup])

/-- Evaluating `encodeFormula φ` via `evalFormulaBits` agrees with `φ.eval`. -/
@[simp, grind =] theorem evalFormulaBits_encodeFormula (posVars : List Bool) (φ : Formula ℕ) :
    evalFormulaBits posVars (encodeFormula φ) =
      φ.eval (fun x ↦ listMemEncoded posVars (natToBitsLSB x)) := by
  dsimp only [evalFormulaBits]
  rw [evalStep_formula, segGet_encodeBoolListList]
  rfl

/-- `evalFormulaBits` is computable in polynomial time. -/
theorem computableInPolyTime_evalFormulaBits :
    ComputableInPolyTime
      (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      encodeBool (fun p ↦ evalFormulaBits p.1 p.2) := by
  let encP := encodeProdList idB idB; let encS := encodeProdList (encodeProdList encP unaryUnit) idB
  have hpos : PT encS idB (fun p ↦ p.1.1.1) := ptFst.comp (ptFst.comp ptFst)
  have hw : PT encS idB (fun p ↦ p.1.1.2) := ptFst.comp (ptFst.comp ptSnd)
  have hk : PT encS unaryUnit (fun p ↦ p.1.1.2.length / 4 - 1 - p.1.2) :=
    ptSub (ptSub (ptDiv (ptLen hw) (ptK encS unaryUnit 4)) (ptK encS unaryUnit 1))
      (ptFst.comp ptSnd)
  have hvb := ptSegGet ptSnd (ptK encS unaryUnit 1)
  have hvs := ptSegGet ptSnd (ptK encS unaryUnit 2)
  have hinv := ptGetD (ptSegGet ptSnd (ptK encS unaryUnit 0)) (ptK encS unaryUnit 0)
  have hmem : PT encS encodeBool (fun p ↦ listMemEncoded p.1.1.1 (segGet p.2 1)) :=
    (hpos.prodMk hvb).comp computableInPolyTime_listMemEncoded
  have hv0 := ptGetD hvs (ptK encS unaryUnit 0); have hv1 := ptGetD hvs (ptK encS unaryUnit 1)
  have hF := ptK encS idB [false]; have hT := ptK encS idB [true]; have hN := ptK encS idB []
  have hstep : PT encS idB evalStep :=
    (ptIte hinv
      (ptIte (ptNibEq false true true false hw hk)
        (ptSeg3 hT (ptCons (ptK encS encodeBool false) hvb) hvs)
        (ptIte (ptNibEq false true true true hw hk)
          (ptSeg3 hT (ptCons (ptK encS encodeBool true) hvb) hvs)
          (ptIte (ptNibEq false true false true hw hk) (ptSeg3 hF hN (ptCons hmem hvs)) ptSnd)))
      (ptIte (ptNibEq false false false false hw hk)
        (ptSeg3 hF hN (ptCons (ptK encS encodeBool false) hvs))
        (ptIte (ptNibEq false false false true hw hk)
          (ptSeg3 hF hN (ptCons (ptK encS encodeBool true) hvs))
          (ptIte (ptNibEq true false false false hw hk) (ptSeg3 hT hN hvs)
            (ptIte (ptNibEq false false true false hw hk)
              (ptSeg3 hF hN (ptCons hv0.not (ptTail hvs)))
              (ptIte (ptNibEq false false true true hw hk)
                (ptSeg3 hF hN (ptCons (hv0.and hv1) (ptDrop hvs (ptK encS unaryUnit 2))))
                (ptIte (ptNibEq false true false false hw hk)
                  (ptSeg3 hF hN (ptCons (hv0.or hv1) (ptDrop hvs (ptK encS unaryUnit 2))))
                  ptSnd))))))).of_eq fun _ ↦ rfl
  have hiter := (ptDiv (ptLen ptSnd) (ptK encP unaryUnit 4)).iterate_unary
    (ptK encP idB (encodeBoolListList [[false], [], []])) hstep
    (Polynomial.C 2 * Polynomial.X + Polynomial.C 10) fun q j hj ↦ by
      have hinvL : ∀ k, ∃ iv vb vs, iterUnary evalStep
          (fun _ ↦ encodeBoolListList [[false], [], []]) q k =
          encodeBoolListList [[iv], vb, vs] ∧ vb.length + vs.length ≤ k := fun k ↦ by
        induction k with
        | zero => exact ⟨false, [], [], iterUnary_zero _ _ _, le_rfl⟩
        | succ k ih =>
          rcases ih with ⟨iv, vb, vs, hst, hle⟩; rw [iterUnary_succ, hst]; dsimp only [evalStep]
          simp only [segGet_encodeBoolListList]
          split_ifs <;> first
            | exact ⟨iv, vb, vs, rfl, by omega⟩
            | exact ⟨_, _, _, rfl, by simp; omega⟩
      rcases hinvL j with ⟨iv, vb, vs, hst, hle⟩; rw [hst]
      simp only [encodeBoolListList_cons, encodeBoolListList_nil, List.append_nil,
        List.length_append, length_encodeBoolList, List.length_cons, List.length_nil]
      simp only [length_encodeProdList, id_eq, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X] at hj ⊢; omega
  exact (ptGetD (ptSegGet hiter (ptK encP unaryUnit 2)) (ptK encP unaryUnit 0)).of_eq fun _ ↦ rfl

private def varsStep (p : ((Unit × List Bool) × ℕ) × List Bool) : List Bool :=
  let w := p.1.1.2; let k := w.length / 4 - 1 - p.1.2; let s := p.2
  let inVar := (segGet s 0).getD 0 false; let vb := segGet s 1; let acc := segGet s 2
  if inVar then
    if nibEq w k false true true false then encodeBoolListList [[true], false :: vb, acc]
    else if nibEq w k false true true true then encodeBoolListList [[true], true :: vb, acc]
    else if nibEq w k false true false true then
      let acc' := if listMemEncoded acc vb then acc else encodeBoolList vb ++ acc
      encodeBoolListList [[false], [], acc']
    else s
  else if nibEq w k true false false false then encodeBoolListList [[true], [], acc]
  else s

/-- Extracts the duplicate-free `encodeBoolListList` of canonical binary variable codes occurring in
`w = encodeFormula φ`. -/
def varsOfFormulaBits (w : List Bool) : List Bool :=
  segGet (iterUnary varsStep (fun _ ↦ encodeBoolListList [[false], [], []])
    ((), w) (w.length / 4)) 2
/-- Definitional unfolding of `Formula.varsOfFormulaBits`. -/
lemma varsOfFormulaBits_def (w : List Bool) : varsOfFormulaBits w =
    let step : ((Unit × List Bool) × ℕ) × List Bool → List Bool := fun p ↦
      let w' := p.1.1.2; let k := w'.length / 4 - 1 - p.1.2; let s := p.2
      let inVar := (segGet s 0).getD 0 false; let vb := segGet s 1; let acc := segGet s 2
      let n a b c d := (w'.getD (4 * k) false == a) && (w'.getD (4 * k + 1) false == b) &&
        (w'.getD (4 * k + 2) false == c) && (w'.getD (4 * k + 3) false == d)
      if inVar then
        if n false true true false then encodeBoolListList [[true], false :: vb, acc]
        else if n false true true true then encodeBoolListList [[true], true :: vb, acc]
        else if n false true false true then
          let acc' := if listMemEncoded acc vb then acc else encodeBoolList vb ++ acc
          encodeBoolListList [[false], [], acc']
        else s
      else if n true false false false then encodeBoolListList [[true], [], acc]
      else s
    segGet (iterUnary step (fun _ ↦ encodeBoolListList [[false], [], []])
      ((), w) (w.length / 4)) 2 := by rfl

private lemma varsStep_local (pre mid suf : List Bool) (t : ℕ) (st : List Bool)
    (hp : pre.length % 4 = 0) (hs : suf.length % 4 = 0) (ht : t < mid.length / 4) :
    varsStep ((((), pre ++ mid ++ suf), suf.length / 4 + t), st) =
      varsStep ((((), mid), t), st) := by
  have hk : (pre ++ mid ++ suf).length / 4 - 1 - (suf.length / 4 + t) =
      pre.length / 4 + (mid.length / 4 - 1 - t) := by simp only [List.length_append]; omega
  have hlt : 4 * (mid.length / 4 - 1 - t) + 3 < mid.length := by omega
  dsimp only [varsStep]; rw [hk]; simp only [nibEq_append_mid pre mid suf hp hlt]

private lemma varsStep_head (fr suf st : List Bool) (hfr : fr.length = 4)
    (hs : suf.length % 4 = 0) :
    varsStep ((((), fr ++ suf), suf.length / 4), st) = varsStep ((((), fr), 0), st) := by
  simpa using varsStep_local [] fr suf 0 st rfl hs (by simp [hfr])

private lemma varsStep_varBits (bs acc : List Bool) :
    iterUnary varsStep (fun _ ↦ encodeBoolListList [[false], [], acc])
      ((), (bs.flatMap fun b ↦ [false, true, true, b]) ++ [true, false, false, false])
      (1 + bs.length) = encodeBoolListList [[true], bs, acc] := by
  induction bs with
  | nil =>
    rw [List.flatMap_nil, List.nil_append, List.length_nil, Nat.add_zero,
      show (1 : ℕ) = 0 + 1 by rfl, iterUnary_succ, iterUnary_zero]
    dsimp only [varsStep]; simp only [segGet_encodeBoolListList]; simp [nibEq]
  | cons b bs' ih =>
    let fr := [false, true, true, b]
    let mid := (bs'.flatMap fun c ↦ [false, true, true, c]) ++ [true, false, false, false]
    have h1 : iterUnary varsStep (fun _ ↦ encodeBoolListList [[false], [], acc])
        ((), fr ++ mid) (mid.length / 4) = encodeBoolListList [[true], bs', acc] := by
      rw [iterUnary_r2l_nil' () varsStep_local fr mid (by simp [fr]),
        show mid.length / 4 = 1 + bs'.length by simp [mid]; omega]; exact ih
    rw [show ((b :: bs').flatMap fun c ↦ [false, true, true, c]) ++ [true, false, false, false] =
        fr ++ mid by simp [fr, mid], List.length_cons,
      show 1 + (bs'.length + 1) = mid.length / 4 + 1 by simp [mid]; omega,
      iterUnary_succ, h1, varsStep_head fr mid _ rfl (by simp [mid])]
    cases b <;> (dsimp only [varsStep]; simp only [segGet_encodeBoolListList]; simp [nibEq, fr])

private lemma varsStep_formula (φ : Formula ℕ) (L : List (List Bool)) (hL : L.Nodup) :
    ∃ L' : List (List Bool), L'.Nodup ∧
      (∀ b, b ∈ L' ↔ b ∈ L ∨ ∃ x ∈ φ.vars, b = natToBitsLSB x) ∧
      iterUnary varsStep (fun _ ↦ encodeBoolListList [[false], [], encodeBoolListList L])
        ((), encodeFormula φ) ((encodeFormula φ).length / 4) =
        encodeBoolListList [[false], [], encodeBoolListList L'] := by
  induction φ generalizing L with
  | bot =>
    refine ⟨L, hL, by simp, ?_⟩
    rw [encodeFormula_bot,
      show ([false, false, false, false] : List Bool).length / 4 = 0 + 1 by rfl,
      iterUnary_succ, iterUnary_zero]
    dsimp only [varsStep]; simp only [segGet_encodeBoolListList]; simp [nibEq]
  | top =>
    refine ⟨L, hL, by simp, ?_⟩
    rw [encodeFormula_top,
      show ([false, false, false, true] : List Bool).length / 4 = 0 + 1 by rfl,
      iterUnary_succ, iterUnary_zero]
    dsimp only [varsStep]; simp only [segGet_encodeBoolListList]; simp [nibEq]
  | var x =>
    let bs := natToBitsLSB x
    let mid := (bs.flatMap fun b ↦ [false, true, true, b]) ++ [true, false, false, false]
    have h1 : iterUnary varsStep (fun _ ↦ encodeBoolListList [[false], [], encodeBoolListList L])
        ((), [false, true, false, true] ++ mid) (mid.length / 4) =
        encodeBoolListList [[true], bs, encodeBoolListList L] := by
      rw [iterUnary_r2l_nil' () varsStep_local _ mid rfl,
        show mid.length / 4 = 1 + bs.length by simp [mid]; omega]
      exact varsStep_varBits bs (encodeBoolListList L)
    have hrun : iterUnary varsStep (fun _ ↦ encodeBoolListList [[false], [], encodeBoolListList L])
        ((), encodeFormula (.var x)) ((encodeFormula (.var x)).length / 4) =
        encodeBoolListList [[false], [],
          if listMemEncoded (encodeBoolListList L) bs then encodeBoolListList L
          else encodeBoolList bs ++ encodeBoolListList L] := by
      rw [encodeFormula_var, show [false, true, false, true] ++ (bs.flatMap fun b ↦
          [false, true, true, b]) ++ [true, false, false, false] = [false, true, false, true] ++ mid
          by simp [mid, bs],
        show ([false, true, false, true] ++ mid).length / 4 = mid.length / 4 + 1 by simp; omega,
        iterUnary_succ, h1, varsStep_head [false, true, false, true] mid _ rfl (by simp [mid])]
      dsimp only [varsStep]; simp only [segGet_encodeBoolListList]
      simp [nibEq, bs]
    by_cases hm : bs ∈ L
    · have hmem : listMemEncoded (encodeBoolListList L) bs = true := by
        rw [listMemEncoded_iff, decodeBoolListList_encodeBoolListList]; exact hm
      refine ⟨L, hL, fun b ↦ ?_, by rw [hrun, hmem]; simp⟩
      simp only [vars_var, Finset.mem_singleton, exists_eq_left]
      exact ⟨Or.inl, fun h ↦ h.elim id fun e ↦ e ▸ hm⟩
    · have hmem : listMemEncoded (encodeBoolListList L) bs = false :=
        Bool.eq_false_iff.mpr fun h ↦ hm (by simpa using h)
      refine ⟨bs :: L, List.nodup_cons.mpr ⟨hm, hL⟩, fun b ↦ ?_, ?_⟩
      · simp only [List.mem_cons, vars_var, Finset.mem_singleton, exists_eq_left]; tauto
      · rw [hrun, hmem]; simp [encodeBoolListList_cons]
  | compl φ₁ ih =>
    obtain ⟨L', hnd, hiff, hrun⟩ := ih L hL
    refine ⟨L', hnd, by simpa using hiff, ?_⟩
    have h1 : iterUnary varsStep (fun _ ↦ encodeBoolListList [[false], [], encodeBoolListList L])
        ((), [false, false, true, false] ++ encodeFormula φ₁) ((encodeFormula φ₁).length / 4) =
        encodeBoolListList [[false], [], encodeBoolListList L'] := by
      rw [iterUnary_r2l_nil' () varsStep_local _ (encodeFormula φ₁) rfl]; exact hrun
    rw [encodeFormula_compl, show ([false, false, true, false] ++ encodeFormula φ₁).length / 4 =
        (encodeFormula φ₁).length / 4 + 1 by simp; omega, iterUnary_succ, h1,
      varsStep_head [false, false, true, false] _ _ rfl (length_encodeFormula_mod_four φ₁)]
    dsimp only [varsStep]; simp only [segGet_encodeBoolListList]; simp [nibEq]
  | inf φ₁ φ₂ ih₁ ih₂ | sup φ₁ φ₂ ih₁ ih₂ =>
    obtain ⟨L₂, hnd₂, hiff₂, hrun₂⟩ := ih₂ L hL
    obtain ⟨L₁, hnd₁, hiff₁, hrun₁⟩ := ih₁ L₂ hnd₂
    have hiff : ∀ b, b ∈ L₁ ↔ b ∈ L ∨ ∃ x ∈ φ₁.vars ∪ φ₂.vars, b = natToBitsLSB x := fun b ↦ by
      simp only [hiff₁, hiff₂, Finset.mem_union]; constructor
      · rintro ((h | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩)
        exacts [Or.inl h, Or.inr ⟨x, Or.inr hx, rfl⟩, Or.inr ⟨x, Or.inl hx, rfl⟩]
      · rintro (h | ⟨x, hx | hx, rfl⟩)
        exacts [Or.inl (Or.inl h), Or.inr ⟨x, hx, rfl⟩, Or.inl (Or.inr ⟨x, hx, rfl⟩)]
    have hbin : ∀ op : List Bool, op.length = 4 →
        varsStep ((((), op), 0), encodeBoolListList [[false], [], encodeBoolListList L₁]) =
          encodeBoolListList [[false], [], encodeBoolListList L₁] →
        iterUnary varsStep (fun _ ↦ encodeBoolListList [[false], [], encodeBoolListList L])
          ((), op ++ encodeFormula φ₁ ++ encodeFormula φ₂)
          ((op ++ encodeFormula φ₁ ++ encodeFormula φ₂).length / 4) =
          encodeBoolListList [[false], [], encodeBoolListList L₁] := fun op hop hst ↦ by
      have hm₁ := length_encodeFormula_mod_four φ₁; have hm₂ := length_encodeFormula_mod_four φ₂
      have h2 : iterUnary varsStep (fun _ ↦ encodeBoolListList [[false], [], encodeBoolListList L])
          ((), op ++ encodeFormula φ₁ ++ encodeFormula φ₂) ((encodeFormula φ₂).length / 4) =
          encodeBoolListList [[false], [], encodeBoolListList L₂] := by
        rw [iterUnary_r2l_nil' () varsStep_local (op ++ encodeFormula φ₁) _ (by simp [hop])]
        exact hrun₂
      have h1 := iterUnary_r2l_mid' () varsStep_local op (encodeFormula φ₁) (encodeFormula φ₂)
        (by simp [hop]) hm₂ (i := fun _ ↦ encodeBoolListList [[false], [], encodeBoolListList L])
      rw [h2] at h1
      rw [show (op ++ encodeFormula φ₁ ++ encodeFormula φ₂).length / 4 =
          (encodeFormula φ₂).length / 4 + (encodeFormula φ₁).length / 4 + 1 by simp [hop]; omega,
        iterUnary_succ, h1.trans hrun₁, List.append_assoc,
        show (encodeFormula φ₂).length / 4 + (encodeFormula φ₁).length / 4 =
          (encodeFormula φ₁ ++ encodeFormula φ₂).length / 4 by simp; omega,
        varsStep_head op _ _ hop (by simp; omega)]
      exact hst
    first
    | exact ⟨L₁, hnd₁, by simpa [vars_inf] using hiff, encodeFormula_inf φ₁ φ₂ ▸
        hbin [false, false, true, true] rfl
          (by dsimp only [varsStep]; simp only [segGet_encodeBoolListList]; simp [nibEq])⟩
    | exact ⟨L₁, hnd₁, by simpa [vars_sup] using hiff, encodeFormula_sup φ₁ φ₂ ▸
        hbin [false, true, false, false] rfl
          (by dsimp only [varsStep]; simp only [segGet_encodeBoolListList]; simp [nibEq])⟩

/-- Exact specification of `varsOfFormulaBits (encodeFormula φ)`. -/
theorem varsOfFormulaBits_spec (φ : Formula ℕ) :
    ∃ L : List (List Bool), L.Nodup ∧ varsOfFormulaBits (encodeFormula φ) = encodeBoolListList L ∧
      ∀ b, b ∈ L ↔ ∃ x ∈ φ.vars, b = natToBitsLSB x := by
  obtain ⟨L, hnd, hiff, hrun⟩ := varsStep_formula φ [] List.nodup_nil
  rw [encodeBoolListList_nil] at hrun
  exact ⟨L, hnd, by rw [varsOfFormulaBits, hrun, segGet_encodeBoolListList]; rfl,
    fun b ↦ by simpa using hiff b⟩

/-- The number of segments in `varsOfFormulaBits (encodeFormula φ)` equals `φ.vars.card`. -/
@[simp, grind =] theorem segCount_varsOfFormulaBits (φ : Formula ℕ) :
    segCount (varsOfFormulaBits (encodeFormula φ)) = φ.vars.card := by
  obtain ⟨L, hnd, hEq, hiff⟩ := varsOfFormulaBits_spec φ
  rw [hEq, segCount_encodeBoolListList]
  have hfs : L.toFinset = φ.vars.image natToBitsLSB := by
    ext b; simp [List.mem_toFinset, hiff, eq_comm]
  rw [← List.toFinset_card_of_nodup hnd, hfs,
    Finset.card_image_of_injective _ natToBitsLSB_injective]

/-- `varsOfFormulaBits` is computable in polynomial time. -/
theorem computableInPolyTime_varsOfFormulaBits :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      varsOfFormulaBits := by
  let encP := encodeProdList (fun _ : Unit ↦ ([] : List Bool)) idB
  let encS := encodeProdList (encodeProdList encP unaryUnit) idB
  have hw : PT encS idB (fun p ↦ p.1.1.2) := ptFst.comp (ptFst.comp ptSnd)
  have hk : PT encS unaryUnit (fun p ↦ p.1.1.2.length / 4 - 1 - p.1.2) :=
    ptSub (ptSub (ptDiv (ptLen hw) (ptK encS unaryUnit 4)) (ptK encS unaryUnit 1))
      (ptFst.comp ptSnd)
  have hinv := ptGetD (ptSegGet ptSnd (ptK encS unaryUnit 0)) (ptK encS unaryUnit 0)
  have hvb := ptSegGet ptSnd (ptK encS unaryUnit 1)
  have hacc := ptSegGet ptSnd (ptK encS unaryUnit 2)
  have hmem : PT encS encodeBool (fun p ↦ listMemEncoded (segGet p.2 2) (segGet p.2 1)) :=
    (hacc.prodMk hvb).comp computableInPolyTime_listMemEncoded
  have hF := ptK encS idB [false]; have hT := ptK encS idB [true]; have hN := ptK encS idB []
  have hacc' := ptIte hmem hacc (ptApp (ptEncSeg hvb) hacc)
  have hstep : PT encS idB varsStep :=
    (ptIte hinv
      (ptIte (ptNibEq false true true false hw hk)
        (ptSeg3 hT (ptCons (ptK encS encodeBool false) hvb) hacc)
        (ptIte (ptNibEq false true true true hw hk)
          (ptSeg3 hT (ptCons (ptK encS encodeBool true) hvb) hacc)
          (ptIte (ptNibEq false true false true hw hk) (ptSeg3 hF hN hacc') ptSnd)))
      (ptIte (ptNibEq true false false false hw hk) (ptSeg3 hT hN hacc) ptSnd)).of_eq fun _ ↦ rfl
  have hpair : PT idB encP (fun w ↦ ((), w)) :=
    (ptK idB (fun _ : Unit ↦ ([] : List Bool)) ()).prodMk (ptId idB)
  have hiter := (ptDiv (ptLen ptSnd) (ptK encP unaryUnit 4)).iterate_unary
    (ptK encP idB (encodeBoolListList [[false], [], []])) hstep
    (Polynomial.C 4 * Polynomial.X + Polynomial.C 10) fun q j hj ↦ by
      have hinvL : ∀ k, ∃ iv vb acc, iterUnary varsStep
          (fun _ ↦ encodeBoolListList [[false], [], []]) q k =
          encodeBoolListList [[iv], vb, acc] ∧ 2 * vb.length + acc.length ≤ 2 * k := fun k ↦ by
        induction k with
        | zero => exact ⟨false, [], [], iterUnary_zero _ _ _, le_rfl⟩
        | succ k ih =>
          rcases ih with ⟨iv, vb, acc, hst, hle⟩; rw [iterUnary_succ, hst]; dsimp only [varsStep]
          simp only [segGet_encodeBoolListList, List.getD_cons_zero, List.getD_cons_succ]
          split_ifs <;> first
            | exact ⟨iv, vb, acc, rfl, by omega⟩
            | exact ⟨_, _, _, rfl, by simp; omega⟩
      rcases hinvL j with ⟨iv, vb, acc, hst, hle⟩; rw [hst]
      simp only [encodeBoolListList_cons, encodeBoolListList_nil, List.append_nil,
        List.length_append, length_encodeBoolList, List.length_cons, List.length_nil]
      simp only [length_encodeProdList, List.length_nil, zero_add, id_eq,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hj ⊢
      omega
  exact (ptSegGet (hpair.comp hiter) (ptK idB unaryUnit 2)).of_eq fun _ ↦ rfl

/-- Computes `min (2 ^ m) (cap + 1)` via `m` capped doubling steps. -/
def pow2Capped (m cap : ℕ) : ℕ :=
  let step : ((ℕ × ℕ) × ℕ) × List Bool → List Bool := fun p ↦
    let dbl := 2 * p.2.length; let lim := p.1.1.2 + 1
    List.replicate (if decide (dbl ≤ lim) then dbl else lim) true
  (iterUnary step (fun _ ↦ [true]) (m, cap) m).length
/-- Definitional unfolding of `Formula.pow2Capped`. -/
lemma pow2Capped_def (m cap : ℕ) : pow2Capped m cap =
    (iterUnary (fun p : ((ℕ × ℕ) × ℕ) × List Bool ↦
      List.replicate (if decide (2 * p.2.length ≤ p.1.1.2 + 1) then 2 * p.2.length
        else p.1.1.2 + 1) true) (fun _ ↦ [true]) (m, cap) m).length := by rfl
/-- `pow2Capped m cap = min (2 ^ m) (cap + 1)`. -/
@[simp, grind =] theorem pow2Capped_eq (m cap : ℕ) : pow2Capped m cap = min (2 ^ m) (cap + 1) := by
  let step : ((ℕ × ℕ) × ℕ) × List Bool → List Bool := fun p ↦
    List.replicate (if decide (2 * p.2.length ≤ p.1.1.2 + 1) then 2 * p.2.length
      else p.1.1.2 + 1) true
  have hinv : ∀ j, (iterUnary step (fun _ ↦ [true]) (m, cap) j).length =
      min (2 ^ j) (cap + 1) := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [iterUnary_succ]; dsimp only [step]; rw [List.length_replicate, ih, pow_succ']
      split_ifs with h <;> simp at h <;> omega
  exact hinv m
/-- `pow2Capped` is computable in polynomial time on unary inputs. -/
theorem computableInPolyTime_pow2Capped :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) unaryUnit
      (fun p ↦ pow2Capped p.1 p.2) := by
  let enc := encodeProdList unaryUnit unaryUnit
  let encS := encodeProdList (encodeProdList enc unaryUnit) idB
  have hdbl := ptMul (ptK encS unaryUnit 2) (ptLen ptSnd)
  have hlim := ptAdd (ptFst.comp (ptFst.comp ptSnd)) (ptK encS unaryUnit 1)
  have hstep := ptRep (ptIte (ptLe hdbl hlim) hdbl hlim) (ptK encS encodeBool true)
  exact (ptLen (ptFst.iterate_unary (ptK enc idB [true]) hstep
    (Polynomial.X + Polynomial.C 1) fun ⟨m, cap⟩ j _ ↦ by
      have hlen : (iterUnary (fun p : ((ℕ × ℕ) × ℕ) × List Bool ↦
          List.replicate (if decide (2 * p.2.length ≤ p.1.1.2 + 1) then 2 * p.2.length
            else p.1.1.2 + 1) true) (fun _ ↦ [true]) (m, cap) j).length ≤ cap + 1 := by
        cases j with
        | zero => simp
        | succ j =>
          rw [iterUnary_succ, List.length_replicate]
          split_ifs with h
          · dsimp only at h; exact of_decide_eq_true h
          · exact le_rfl
      exact hlen.trans (by simp only [length_encodeProdList, length_unaryUnit,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]; omega))).of_eq fun _ ↦ rfl

end EvaluationAndVars

/-! ### Prefix-Free Formula Boundary Detection and Disjunction Splitting -/

section DisjunctionSplitting

/-- Returns the nibble length of the unique prefix formula in `u = encodeFormula φ ++ rem`. -/
def firstFormulaEnd (u : List Bool) : ℕ :=
  ((List.range (u.length / 4)).filter fun t ↦
    (List.range t).all fun s ↦ !(isWellFormedFormulaBits (u.take (4 * (s + 1))))).length
/-- Definitional unfolding of `Formula.firstFormulaEnd`. -/
lemma firstFormulaEnd_def (u : List Bool) : firstFormulaEnd u =
    ((List.range (u.length / 4)).filter fun t ↦
      (List.range t).all fun s ↦ !(isWellFormedFormulaBits (u.take (4 * (s + 1))))).length := by rfl

private lemma not_wf_strict_prefix_encodeFormula (φ : Formula ℕ) (rem : List Bool) {m : ℕ}
    (hm : m < (encodeFormula φ).length) :
    isWellFormedFormulaBits ((encodeFormula φ ++ rem).take m) = false := by
  refine Bool.eq_false_iff.mpr fun h ↦ ?_
  obtain ⟨ψ, hψ⟩ := isWellFormedFormulaBits_iff.mp h
  have hlenψ : (encodeFormula ψ).length = m := by
    rw [← hψ, List.length_take]; exact Nat.min_eq_left (by simp; omega)
  have htot : encodeFormula φ ++ rem = encodeFormula ψ ++ (encodeFormula φ ++ rem).drop m := by
    rw [← hψ, List.take_append_drop]
  obtain ⟨rfl, _⟩ := encodeFormula_append_inj htot; omega

private lemma filter_range_eq_lt_ops (N M : ℕ) (hMN : M ≤ N) (P : ℕ → Bool)
    (hT : ∀ k < M, P k = true) (hF : ∀ k, M ≤ k → k < N → P k = false) :
    ((List.range N).filter P).length = M := by
  have hp : (List.range N).filter P = (List.range N).filter fun k ↦ decide (k < M) :=
    List.filter_congr fun k hk ↦ by
      by_cases h : k < M
      · simp [h, hT k h]
      · simp [h, hF k (Nat.not_lt.mp h) (List.mem_range.mp hk)]
  rw [hp]; clear hp hT hF P
  induction N with
  | zero => simp [show M = 0 by omega]
  | succ N ih =>
    by_cases h : M ≤ N
    · simp only [List.range_succ, List.filter_append, List.length_append, List.filter_cons,
        List.filter_nil, show decide (N < M) = false by simp; omega]; simpa using ih h
    · obtain rfl : M = N + 1 := by omega
      rw [List.filter_eq_self.mpr fun k hk ↦ by simp [List.mem_range.mp hk], List.length_range]

/-- On `encodeFormula φ ++ rem`, `firstFormulaEnd` returns `(encodeFormula φ).length / 4`. -/
@[simp, grind =] theorem firstFormulaEnd_encodeFormula_append (φ : Formula ℕ) (rem : List Bool) :
    firstFormulaEnd (encodeFormula φ ++ rem) = (encodeFormula φ).length / 4 := by
  have hm4 := length_encodeFormula_mod_four φ; have h4 := four_le_length_encodeFormula φ
  have hle : (encodeFormula φ).length / 4 ≤ (encodeFormula φ ++ rem).length / 4 := by simp; omega
  rw [firstFormulaEnd_def]
  refine filter_range_eq_lt_ops _ _ hle _ (fun t ht ↦ List.all_eq_true.mpr fun s hs ↦ ?_)
    (fun t ht _ ↦ Bool.eq_false_iff.mpr fun hall ↦ ?_)
  · have hs' : 4 * (s + 1) < (encodeFormula φ).length := by simp at hs; omega
    simp [not_wf_strict_prefix_encodeFormula φ rem hs']
  · have hmem : (encodeFormula φ).length / 4 - 1 ∈ List.range t := List.mem_range.mpr (by omega)
    have hfalse := List.all_eq_true.mp hall _ hmem
    have heq : 4 * ((encodeFormula φ).length / 4 - 1 + 1) = (encodeFormula φ).length := by omega
    rw [heq, List.take_left] at hfalse; simp at hfalse

/-- `firstFormulaEnd` is computable in polynomial time. -/
theorem computableInPolyTime_firstFormulaEnd :
    ComputableInPolyTime (id : List Bool → List Bool) unaryUnit firstFormulaEnd := by
  let enc1 := encodeProdList idB unaryUnit; let enc2 := encodeProdList enc1 unaryUnit
  have h4s : PT enc2 unaryUnit (fun q ↦ 4 * (q.2 + 1)) :=
    ptMul (ptK enc2 unaryUnit 4) (ptAdd ptSnd (ptK enc2 unaryUnit 1))
  have hpred : PT enc2 encodeBool
      (fun q ↦ !(isWellFormedFormulaBits (q.1.1.take (4 * (q.2 + 1))))) :=
    ((ptTake (ptFst.comp ptFst) h4s).comp computableInPolyTime_isWellFormedFormulaBits).not
  exact ((ptDiv (ptLen (ptId idB)) (ptK idB unaryUnit 4)).count_lt
    (ptSnd.forall_lt hpred)).of_eq fun _ ↦ rfl

private def unDisjStep (p : (List Bool × ℕ) × List Bool) : List Bool :=
  let rem := segGet p.2 0; let acc := segGet p.2 1
  if decide (4 ≤ rem.length) && nibEq rem 0 false true false false then
    let u := rem.drop 4; let t := firstFormulaEnd u
    encodeBoolListList [u.drop (4 * t), acc ++ encodeBoolList (u.take (4 * t))]
  else p.2

/-- Unpacks an encoded formal disjunction `encodeFormula (disjList L)` into
`encodeBoolListList (L.map encodeFormula)`. -/
def unDisjListEncoded (w : List Bool) : List Bool :=
  segGet (iterUnary unDisjStep (fun x ↦ encodeBoolListList [x, []]) w (w.length / 4)) 1
/-- Definitional unfolding of `Formula.unDisjListEncoded`. -/
lemma unDisjListEncoded_def (w : List Bool) : unDisjListEncoded w =
    let step : (List Bool × ℕ) × List Bool → List Bool := fun p ↦
      let rem := segGet p.2 0; let acc := segGet p.2 1
      if decide (4 ≤ rem.length) &&
          ((rem.getD 0 false == false) && (rem.getD 1 false == true) &&
            (rem.getD 2 false == false) && (rem.getD 3 false == false)) then
        let u := rem.drop 4; let t := firstFormulaEnd u
        encodeBoolListList [u.drop (4 * t), acc ++ encodeBoolList (u.take (4 * t))]
      else p.2
    segGet (iterUnary step (fun x ↦ encodeBoolListList [x, []]) w (w.length / 4)) 1 := by rfl

private lemma unDisjStep_disjList (w : List Bool) (L : List (Formula ℕ)) (acc : List Bool)
    (k : ℕ) (hk : L.length ≤ k) :
    iterUnary unDisjStep (fun _ ↦ encodeBoolListList [encodeFormula (disjList L), acc]) w k =
      encodeBoolListList [[false, false, false, false],
        acc ++ encodeBoolListList (L.map encodeFormula)] := by
  induction L generalizing acc k with
  | nil =>
    induction k with
    | zero => rw [iterUnary_zero, disjList_nil, encodeFormula_bot]; simp [encodeBoolListList_nil]
    | succ k ih =>
      rw [iterUnary_succ, ih (Nat.zero_le _)]
      dsimp only [unDisjStep]; simp only [segGet_encodeBoolListList]
      simp [nibEq, encodeBoolListList_nil]
  | cons φ L ih =>
    cases k with
    | zero => simp at hk
    | succ k' =>
      have h1 : unDisjStep ((w, 0), encodeBoolListList [encodeFormula (disjList (φ :: L)), acc]) =
          encodeBoolListList
            [encodeFormula (disjList L), acc ++ encodeBoolList (encodeFormula φ)] := by
        dsimp only [unDisjStep]
        simp only [segGet_encodeBoolListList, List.getD_cons_zero, List.getD_cons_succ,
          disjList_cons, encodeFormula_sup, List.append_assoc]
        have hm4 := length_encodeFormula_mod_four φ
        have hcond : (decide (4 ≤ ([false, true, false, false] ++
            (encodeFormula φ ++ encodeFormula (disjList L))).length) &&
            nibEq ([false, true, false, false] ++ (encodeFormula φ ++ encodeFormula (disjList L)))
              0 false true false false) = true := by simp [nibEq]
        have hdrop : ([false, true, false, false] ++
            (encodeFormula φ ++ encodeFormula (disjList L))).drop 4 =
            encodeFormula φ ++ encodeFormula (disjList L) := by simp
        rw [hcond]; simp only [↓reduceIte]; rw [hdrop, firstFormulaEnd_encodeFormula_append,
          show 4 * ((encodeFormula φ).length / 4) = (encodeFormula φ).length by omega,
          List.drop_left, List.take_left]
      have hshift : iterUnary unDisjStep
          (fun _ ↦ encodeBoolListList [encodeFormula (disjList (φ :: L)), acc]) w (1 + k') =
          iterUnary unDisjStep (fun _ ↦ encodeBoolListList [encodeFormula (disjList L),
            acc ++ encodeBoolList (encodeFormula φ)]) w k' :=
        iterUnary_range' 1 k' (by rw [iterUnary_succ, iterUnary_zero, h1]) fun _ _ _ ↦ rfl
      rw [show k' + 1 = 1 + k' by omega, hshift, ih _ k' (by simp at hk; omega)]
      simp only [List.map_cons, encodeBoolListList_cons, List.append_assoc]

/-- On any formal disjunction `disjList L`, `unDisjListEncoded` returns the encoded list of
encoded disjuncts. -/
@[simp, grind =] theorem unDisjListEncoded_disjList (L : List (Formula ℕ)) :
    unDisjListEncoded (encodeFormula (disjList L)) = encodeBoolListList (L.map encodeFormula) := by
  have hlen : L.length ≤ (encodeFormula (disjList L)).length / 4 := by
    induction L with
    | nil => simp
    | cons φ L ih =>
      have h4 := four_le_length_encodeFormula φ; simp only [disjList_cons, encodeFormula_sup,
        List.length_append, List.length_cons, List.length_nil] at ih ⊢; omega
  dsimp only [unDisjListEncoded]
  have h := unDisjStep_disjList (encodeFormula (disjList L)) L []
    ((encodeFormula (disjList L)).length / 4) hlen
  have hconst : iterUnary unDisjStep (fun x ↦ encodeBoolListList [x, []])
      (encodeFormula (disjList L)) ((encodeFormula (disjList L)).length / 4) =
      iterUnary unDisjStep (fun _ ↦ encodeBoolListList [encodeFormula (disjList L), []])
        (encodeFormula (disjList L)) ((encodeFormula (disjList L)).length / 4) := by
    simpa using iterUnary_range' 0 ((encodeFormula (disjList L)).length / 4)
      (iterUnary_zero _ _ _) fun _ _ _ ↦ rfl
  rw [hconst, h, segGet_encodeBoolListList]; rfl

/-- `unDisjListEncoded` is computable in polynomial time. -/
theorem computableInPolyTime_unDisjListEncoded :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      unDisjListEncoded := by
  let encS := encodeProdList (encodeProdList idB unaryUnit) idB
  have hrem := ptSegGet ptSnd (ptK encS unaryUnit 0)
  have hacc := ptSegGet ptSnd (ptK encS unaryUnit 1)
  have hu := ptDrop hrem (ptK encS unaryUnit 4)
  have h4t := ptMul (ptK encS unaryUnit 4) (hu.comp computableInPolyTime_firstFormulaEnd)
  have hpair2 := ptApp (ptEncSeg (ptDrop hu h4t))
    (ptEncSeg (ptApp hacc (ptEncSeg (ptTake hu h4t))))
  have hcond := (ptLe (ptK encS unaryUnit 4) (ptLen hrem)).and
    (ptNibEq false true false false hrem (ptK encS unaryUnit 0))
  have hstep : PT encS idB unDisjStep := (ptIte hcond hpair2 ptSnd).of_eq
    fun _ ↦ by simp [unDisjStep, encodeBoolListList_cons, encodeBoolListList_nil]
  have hinit : PT idB idB (fun x ↦ encodeBoolListList [x, []]) :=
    (ptApp (ptEncSeg (ptId idB)) (ptEncSeg (ptK idB idB []))).of_eq
      fun _ ↦ by simp [encodeBoolListList_cons, encodeBoolListList_nil]
  have hiter := (ptDiv (ptLen (ptId idB)) (ptK idB unaryUnit 4)).iterate_unary hinit hstep
    (Polynomial.C 4 * Polynomial.X + Polynomial.C 4) fun w j _ ↦ by
      have hinvL : ∀ k, ∃ rem acc, iterUnary unDisjStep (fun x ↦ encodeBoolListList [x, []]) w k =
          encodeBoolListList [rem, acc] ∧ 2 * rem.length + acc.length ≤ 2 * w.length := fun k ↦ by
        induction k with
        | zero => exact ⟨w, [], iterUnary_zero _ _ _, by simp⟩
        | succ k ih =>
          rcases ih with ⟨rem, acc, hst, hle⟩; rw [iterUnary_succ, hst]; dsimp only [unDisjStep]
          simp only [segGet_encodeBoolListList]
          split_ifs with hn
          · have h4 : 4 ≤ rem.length := by
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hn; exact hn.1
            refine ⟨(rem.drop 4).drop (4 * firstFormulaEnd (rem.drop 4)),
              acc ++ encodeBoolList ((rem.drop 4).take (4 * firstFormulaEnd (rem.drop 4))),
              rfl, ?_⟩
            simp only [List.length_drop, List.length_append, length_encodeBoolList,
              List.length_take]
            omega
          · exact ⟨rem, acc, rfl, hle⟩
      rcases hinvL j with ⟨rem, acc, hst, hle⟩; rw [hst]
      simp only [encodeBoolListList_cons, encodeBoolListList_nil, List.append_nil,
        List.length_append, length_encodeBoolList, id_eq, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]; omega
  exact (ptSegGet hiter (ptK idB unaryUnit 1)).of_eq fun _ ↦ rfl

end DisjunctionSplitting
end BooleanCircuit.Formula
