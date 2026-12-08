module

public import PaperLib.RingTheory.MvPolynomial.PositiveLaurent
public import PaperLib.Computability.EffectiveAlgebra.Basic
public import TauCeti.Data.Finsupp.MonomialOrder.Refinement
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder

import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Computable Sparse Rational Polynomial Arithmetic and Monomial Orders

This module implements computable list-based operations on sparse multivariate rational polynomials
`RatPoly := List (List ℕ × ℚ)`, rational polynomial tuples `RatTuple := List RatPoly`, integer
matrices `IntMat := List (List ℤ)`, and affine integer hyperplanes `IntHyperplane := List ℤ × ℤ`,
together with exact semantic bridges to `MvPolynomial.ofMonomialList`,
`MvPolynomial.tupleOfMonomialLists`, `MonomialOrder.lex.weightRefinement`,
`MonomialOrder.sPolynomial`, and `MvPolynomial.IsPosCoeffTuple`.

It also exports reusable computable combinators (`computable_list_range`, `computable_list_length`,
`computable_nat_sub`, `computable_nat_div`, `computable_nat_mod`) used throughout the downstream
certificate-checking modules.
-/

public section

open scoped MonomialOrder

namespace PaperLib

/-! ### 1. Plain `Primcodable` Data Abbreviations and Computable Combinators -/

/-- Sparse rational polynomial encoded as a list of `(exponent list, coefficient)` terms. -/
abbrev RatPoly := List (List ℕ × ℚ)

/-- Tuple of sparse rational polynomials. -/
abbrev RatTuple := List RatPoly

/-- Integer matrix encoded as a list of rows. -/
abbrev IntMat := List (List ℤ)

/-- Affine integer hyperplane `(a, c)` representing `c + ∑ᵢ aᵢ sᵢ`. -/
abbrev IntHyperplane := List ℤ × ℤ

section ComputableCombinators

theorem list_map_range_sum {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Fin.sum_univ_castSucc]
    rfl

theorem computable_comp_of_eq {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : β → γ} {g : α → β} {h : α → γ} (hf : Computable f) (hg : Computable g)
    (heq : ∀ a, f (g a) = h a := by intro _; rfl) : Computable h :=
  (hf.comp hg).of_eq heq

theorem computablePred_comp {α β : Type*} [Primcodable α] [Primcodable β]
    {P : β → Prop} {φ : α → β} (hP : ComputablePred P) (hφ : Computable φ) :
    ComputablePred fun a ↦ P (φ a) := by
  obtain ⟨decP, hdec⟩ := hP
  exact ⟨fun a ↦ decP (φ a), hdec.comp hφ⟩

theorem computablePred_comp_of_eq {α β : Type*} [Primcodable α] [Primcodable β]
    {P : β → Prop} {φ : α → β} {Q : α → Prop} (hP : ComputablePred P) (hφ : Computable φ)
    (heq : ∀ a, P (φ a) ↔ Q a := by intro _; exact Iff.rfl) : ComputablePred Q :=
  (computablePred_comp hP hφ).of_eq heq

theorem computablePred_const {α : Type*} [Primcodable α] (p : Prop) :
    ComputablePred fun _ : α ↦ p := by
  classical
  exact ⟨fun _ ↦ inferInstance, Computable.const (decide p)⟩

theorem computablePred_and {α : Type*} [Primcodable α] {P Q : α → Prop}
    (hP : ComputablePred P) (hQ : ComputablePred Q) :
    ComputablePred fun a ↦ P a ∧ Q a := by
  classical
  refine ((Primrec.and.to_comp.comp hP.decide hQ.decide).computablePred_eq
    (Computable.const true)).of_eq fun a ↦ by simp

theorem computablePred_or {α : Type*} [Primcodable α] {P Q : α → Prop}
    (hP : ComputablePred P) (hQ : ComputablePred Q) :
    ComputablePred fun a ↦ P a ∨ Q a := by
  classical
  refine ((Primrec.or.to_comp.comp hP.decide hQ.decide).computablePred_eq
    (Computable.const true)).of_eq fun a ↦ by simp

theorem computablePred_imp {α : Type*} [Primcodable α] {P Q : α → Prop}
    (hP : ComputablePred P) (hQ : ComputablePred Q) :
    ComputablePred fun a ↦ P a → Q a :=
  (computablePred_or hP.not hQ).of_eq fun _ ↦ imp_iff_not_or.symm

theorem computable_ite {α β : Type*} [Primcodable α] [Primcodable β]
    {P : α → Prop} {dP : ∀ a, Decidable (P a)} {f g : α → β}
    (hP : ComputablePred P) (hf : Computable f) (hg : Computable g) :
    Computable fun a ↦ @ite β (P a) (dP a) (f a) (g a) := by
  obtain ⟨decP, hdec⟩ := hP
  have hcond : Computable fun a ↦ cond (@decide (P a) (decP a)) (f a) (g a) :=
    Computable.cond hdec hf hg
  refine hcond.of_eq fun a ↦ ?_
  by_cases h : P a <;> simp [h]

theorem computable_list_getD {α β : Type*} [Primcodable α] [Primcodable β]
    {fl : α → List β} {fi : α → ℕ} {fd : α → β}
    (hl : Computable fl) (hi : Computable fi) (hd : Computable fd) :
    Computable fun a ↦ (fl a).getD (fi a) (fd a) := by
  have hget : Computable fun a ↦ (fl a)[fi a]? :=
    Primrec.list_getElem?.to_comp.comp hl hi
  have hopt := Computable.option_casesOn hget hd Computable.snd.to₂
  refine hopt.of_eq fun a ↦ ?_
  cases h : (fl a)[fi a]? <;> simp [List.getD_eq_getElem?_getD, h]

theorem computable_list_foldr_param {α β γ : Type*} [Primcodable α] [Primcodable β]
    [Primcodable γ] {fl : α → List β} {op : α → β → γ → γ} {init : γ}
    (hl : Computable fl) (hop : Computable fun p : (α × β) × γ ↦ op p.1.1 p.1.2 p.2) :
    Computable fun a ↦ (fl a).foldr (op a) init := by
  have hpair : Computable fun a : α ↦ (fl a).map (a, ·) :=
    Computable.list_map hl Computable.id.to₂
  have hfold : Computable fun L : List (α × β) ↦ L.foldr (fun p acc ↦ op p.1 p.2 acc) init :=
    Computable.list_foldr hop.to₂ init
  refine (hfold.comp hpair).of_eq fun a ↦ ?_
  induction fl a with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem computable_list_flatMap {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {fl : α → List β} {fg : α → β → List γ}
    (hl : Computable fl) (hg : Computable₂ fg) :
    Computable fun a ↦ (fl a).flatMap (fg a) := by
  have hop : Computable fun p : (α × β) × List γ ↦ fg p.1.1 p.1.2 ++ p.2 :=
    Computable.list_append.comp (hg.comp (Computable.fst.comp Computable.fst)
      (Computable.snd.comp Computable.fst)) Computable.snd
  refine (computable_list_foldr_param (op := fun a b acc ↦ fg a b ++ acc)
    hl hop (init := ([] : List γ))).of_eq fun a ↦ ?_
  induction fl a with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem computable_list_filter {α β : Type*} [Primcodable α] [Primcodable β]
    {fl : α → List β} {P : α → β → Prop} {dP : ∀ a b, Decidable (P a b)}
    (hl : Computable fl) (hP : ComputablePred fun p : α × β ↦ P p.1 p.2) :
    Computable fun a ↦ (fl a).filter fun b ↦ @decide (P a b) (dP a b) := by
  have hstep : Computable fun p : (α × β) × List β ↦
      @ite (List β) (P p.1.1 p.1.2) (dP p.1.1 p.1.2) (p.1.2 :: p.2) p.2 :=
    computable_ite (computablePred_comp hP Computable.fst)
      (Computable.list_cons.comp (Computable.snd.comp Computable.fst) Computable.snd)
      Computable.snd
  refine (computable_list_foldr_param
    (op := fun a b acc ↦ @ite (List β) (P a b) (dP a b) (b :: acc) acc)
    hl hstep (init := ([] : List β))).of_eq fun a ↦ ?_
  induction fl a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldr_cons, List.filter_cons, ih]
    by_cases hx : P a x <;> simp [hx]

theorem computable_list_range {α : Type*} [Primcodable α] {fn : α → ℕ}
    (hn : Computable fn) : Computable fun a ↦ List.range (fn a) :=
  Primrec.list_range.to_comp.comp hn

theorem computable_list_length {α β : Type*} [Primcodable α] [Primcodable β] {fl : α → List β}
    (hl : Computable fl) : Computable fun a ↦ (fl a).length :=
  Computable.list_length.comp hl

theorem computable_nat_sub {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable fun a ↦ f a - g a :=
  Primrec.nat_sub.to_comp.comp hf hg

theorem computable_nat_div {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable fun a ↦ f a / g a :=
  Primrec.nat_div.to_comp.comp hf hg

theorem computable_nat_mod {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable fun a ↦ f a % g a :=
  Primrec.nat_mod.to_comp.comp hf hg

theorem computablePred_nat_le {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : ComputablePred fun a ↦ f a ≤ g a :=
  (Computable.computablePred_eq (computable_nat_sub hf hg) (Computable.const 0)).of_eq
    fun _ ↦ Nat.sub_eq_zero_iff_le

theorem computablePred_nat_lt {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : ComputablePred fun a ↦ f a < g a :=
  (computablePred_nat_le (Computable.add hf (Computable.const 1)) hg).of_eq fun _ ↦ Iff.rfl

theorem computablePred_int_le {α : Type*} [Primcodable α] {f g : α → ℤ}
    (hf : Computable f) (hg : Computable g) : ComputablePred fun a ↦ f a ≤ g a := by
  have hdiff : Computable fun a ↦ g a - f a := Computable.sub hg hf
  have habs : Computable fun a ↦ ((g a - f a).natAbs : ℤ) :=
    (Computability.primrec_int_ofNat.comp Computability.primrec_int_natAbs).to_comp.comp hdiff
  refine (Computable.computablePred_eq hdiff habs).of_eq fun a ↦ ?_
  constructor
  · intro heq
    have hnn : (0 : ℤ) ≤ g a - f a := by rw [heq]; exact Int.natCast_nonneg _
    linarith
  · intro hle
    exact (Int.natAbs_of_nonneg (by linarith)).symm

theorem computablePred_int_lt {α : Type*} [Primcodable α] {f g : α → ℤ}
    (hf : Computable f) (hg : Computable g) : ComputablePred fun a ↦ f a < g a :=
  (computablePred_int_le (Computable.add hf (Computable.const (1 : ℤ))) hg).of_eq
    fun _ ↦ Iff.rfl

theorem computable_int_toNat {α : Type*} [Primcodable α] {f : α → ℤ}
    (hf : Computable f) : Computable fun a ↦ (f a).toNat := by
  have hite : Computable fun a ↦ if (0 : ℤ) ≤ f a then (f a).natAbs else 0 :=
    computable_ite (computablePred_int_le (Computable.const (0 : ℤ)) hf)
      (Computability.primrec_int_natAbs.to_comp.comp hf) (Computable.const 0)
  refine hite.of_eq fun a ↦ ?_
  cases h : f a with
  | ofNat n => simp
  | negSucc n =>
    have hneg : ¬ (0 : ℤ) ≤ Int.negSucc n := by omega
    simp [hneg]

theorem computablePred_rat_le_of {α : Type*} [Primcodable α] {f g : α → ℚ}
    (hf : Computable f) (hg : Computable g) : ComputablePred fun a ↦ f a ≤ g a :=
  computablePred_comp_of_eq Computability.computablePred_rat_le (Computable.pair hf hg)

theorem computablePred_rat_lt_of {α : Type*} [Primcodable α] {f g : α → ℚ}
    (hf : Computable f) (hg : Computable g) : ComputablePred fun a ↦ f a < g a :=
  computablePred_comp_of_eq Computability.computablePred_rat_lt (Computable.pair hf hg)

theorem computablePred_forall_lt_nat {α : Type*} [Primcodable α]
    {fn : α → ℕ} {P : α × ℕ → Prop}
    (hn : Computable fn) (hP : ComputablePred P) :
    ComputablePred fun a ↦ ∀ i < fn a, P (a, i) := by
  have hmem : ComputablePred fun a ↦ ∀ i ∈ List.range (fn a), P (a, i) :=
    ComputablePred.forall_mem_list (computable_list_range hn) hP
  exact hmem.of_eq fun a ↦ by simp [List.mem_range]

theorem computablePred_exists_lt_nat {α : Type*} [Primcodable α]
    {fn : α → ℕ} {P : α × ℕ → Prop}
    (hn : Computable fn) (hP : ComputablePred P) :
    ComputablePred fun a ↦ ∃ i < fn a, P (a, i) := by
  have hmem : ComputablePred fun a ↦ ∃ i ∈ List.range (fn a), P (a, i) :=
    PaperLib.ComputablePred.exists_mem_list (computable_list_range hn) hP
  exact hmem.of_eq fun a ↦ by simp [List.mem_range]

end ComputableCombinators

/-! ### 2. Exponent Lists and Sparse Rational Polynomial Arithmetic -/

section SparsePolyOps

/-- Convert a list of natural exponents to `Fin m →₀ ℕ` by padding/truncating to length `m`. -/
noncomputable def ofExpList (m : ℕ) (e : List ℕ) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i : Fin m ↦ e.getD i.val 0

@[simp]
theorem ofExpList_apply (m : ℕ) (e : List ℕ) (i : Fin m) :
    ofExpList m e i = e.getD i.val 0 := by
  simp [ofExpList]

/-- Convert `Fin m →₀ ℕ` to a length-`m` list of natural exponents. -/
def toExpList (m : ℕ) (α : Fin m →₀ ℕ) : List ℕ :=
  (List.range m).map fun i ↦ if h : i < m then α ⟨i, h⟩ else 0

theorem ofExpList_toExpList (m : ℕ) (α : Fin m →₀ ℕ) :
    ofExpList m (toExpList m α) = α := by
  ext i
  simp [ofExpList, toExpList, List.getD_eq_getElem?_getD]

/-- Normalize an exponent list to exact length `m`. -/
def normExp (m : ℕ) (e : List ℕ) : List ℕ :=
  (List.range m).map fun i ↦ e.getD i 0

theorem normExp_length (m : ℕ) (e : List ℕ) : (normExp m e).length = m := by
  simp [normExp]

theorem ofExpList_normExp (m : ℕ) (e : List ℕ) :
    ofExpList m (normExp m e) = ofExpList m e := by
  ext i
  simp [normExp, List.getD_eq_getElem?_getD]

theorem normExp_eq_iff (m : ℕ) (e₁ e₂ : List ℕ) :
    normExp m e₁ = normExp m e₂ ↔ ofExpList m e₁ = ofExpList m e₂ := by
  constructor
  · intro h
    rw [← ofExpList_normExp m e₁, ← ofExpList_normExp m e₂, h]
  · intro h
    apply List.ext_getElem (by simp [normExp])
    intro i hi₁ hi₂
    have hi : i < m := by simpa [normExp] using hi₁
    have hfun := congr_arg (fun f : Fin m →₀ ℕ ↦ f ⟨i, hi⟩) h
    simpa [normExp, hi] using hfun

theorem normExp_toExpList (m : ℕ) (α : Fin m →₀ ℕ) :
    normExp m (toExpList m α) = toExpList m α := by
  apply List.ext_getElem (by simp [normExp, toExpList])
  intro i hi₁ _
  have hi : i < m := by simpa [normExp] using hi₁
  simp [normExp, toExpList, List.getD_eq_getElem?_getD, hi]

theorem computable_normExp : Computable₂ normExp := by
  have hbody : Computable fun q : (ℕ × List ℕ) × ℕ ↦ q.1.2.getD q.2 0 :=
    computable_list_getD (Computable.snd.comp Computable.fst) Computable.snd (Computable.const 0)
  exact Computable.list_map (computable_list_range Computable.fst) hbody.to₂

/-- Componentwise addition of length-`m` exponent lists. -/
def addExp (m : ℕ) (e₁ e₂ : List ℕ) : List ℕ :=
  (List.range m).map fun i ↦ e₁.getD i 0 + e₂.getD i 0

theorem ofExpList_addExp (m : ℕ) (e₁ e₂ : List ℕ) :
    ofExpList m (addExp m e₁ e₂) = ofExpList m e₁ + ofExpList m e₂ := by
  ext i
  simp [addExp, List.getD_eq_getElem?_getD]

private theorem computable_expPair_getD_fst :
    Computable fun q : (ℕ × List ℕ × List ℕ) × ℕ ↦ q.1.2.1.getD q.2 0 :=
  computable_list_getD (Computable.fst.comp (Computable.snd.comp Computable.fst))
    Computable.snd (Computable.const 0)

private theorem computable_expPair_getD_snd :
    Computable fun q : (ℕ × List ℕ × List ℕ) × ℕ ↦ q.1.2.2.getD q.2 0 :=
  computable_list_getD (Computable.snd.comp (Computable.snd.comp Computable.fst))
    Computable.snd (Computable.const 0)

theorem computable_addExp : Computable fun p : ℕ × List ℕ × List ℕ ↦ addExp p.1 p.2.1 p.2.2 :=
  Computable.list_map (computable_list_range Computable.fst)
    (Computable.add computable_expPair_getD_fst computable_expPair_getD_snd).to₂

/-- Componentwise truncated subtraction of length-`m` exponent lists. -/
def subExp (m : ℕ) (e₁ e₂ : List ℕ) : List ℕ :=
  (List.range m).map fun i ↦ e₁.getD i 0 - e₂.getD i 0

theorem ofExpList_subExp (m : ℕ) (e₁ e₂ : List ℕ) :
    ofExpList m (subExp m e₁ e₂) = ofExpList m e₁ - ofExpList m e₂ := by
  ext i
  simp [subExp, List.getD_eq_getElem?_getD]

theorem computable_subExp : Computable fun p : ℕ × List ℕ × List ℕ ↦ subExp p.1 p.2.1 p.2.2 :=
  Computable.list_map (computable_list_range Computable.fst)
    (computable_nat_sub computable_expPair_getD_fst computable_expPair_getD_snd).to₂

theorem ofMonomialList_cons_ofExpList (m : ℕ) (t : List ℕ × ℚ) (p : RatPoly) :
    MvPolynomial.ofMonomialList m (t :: p) =
      MvPolynomial.monomial (ofExpList m t.1) t.2 + MvPolynomial.ofMonomialList m p := by
  rw [MvPolynomial.ofMonomialList_cons]; rfl

/-- Evaluate the coefficient of exponent `e` in sparse rational polynomial `p` in `m` variables. -/
def evalCoeff (m : ℕ) (p : RatPoly) (e : List ℕ) : ℚ :=
  (p.map fun t ↦ if normExp m t.1 = normExp m e then t.2 else 0).sum

theorem evalCoeff_eq_coeff (m : ℕ) (p : RatPoly) (e : List ℕ) :
    evalCoeff m p e = (MvPolynomial.ofMonomialList m p).coeff (ofExpList m e) := by
  induction p with
  | nil => simp [evalCoeff, MvPolynomial.ofMonomialList_nil]
  | cons t ps ih =>
    rw [evalCoeff, List.map_cons, List.sum_cons, ← evalCoeff, ih,
      ofMonomialList_cons_ofExpList]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_monomial,
      normExp_eq_iff]

theorem coeff_ofMonomialList_eq_zero_of_notMem (m : ℕ) (p : RatPoly) (α : Fin m →₀ ℕ)
    (h : ∀ t ∈ p, ofExpList m t.1 ≠ α) :
    (MvPolynomial.ofMonomialList m p).coeff α = 0 := by
  induction p with
  | nil => simp [MvPolynomial.ofMonomialList_nil]
  | cons t ps ih =>
    rw [ofMonomialList_cons_ofExpList]
    have ht : ofExpList m t.1 ≠ α := h t (List.mem_cons_self ..)
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_monomial,
      ht, ↓reduceIte, zero_add]
    exact ih fun s hs ↦ h s (List.mem_cons_of_mem t hs)

theorem mem_support_ofMonomialList_exists_mem (m : ℕ) (p : RatPoly) {α : Fin m →₀ ℕ}
    (hα : α ∈ (MvPolynomial.ofMonomialList m p).support) :
    ∃ t ∈ p, ofExpList m t.1 = α := by
  by_contra h
  push Not at h
  exact MvPolynomial.mem_support_iff.mp hα (coeff_ofMonomialList_eq_zero_of_notMem m p α h)

theorem computable_evalCoeff :
    Computable fun p : ℕ × RatPoly × List ℕ ↦ evalCoeff p.1 p.2.1 p.2.2 := by
  have hm : Computable fun q : (ℕ × RatPoly × List ℕ) × (List ℕ × ℚ) ↦ q.1.1 :=
    Computable.fst.comp Computable.fst
  have hn1 : Computable fun q : (ℕ × RatPoly × List ℕ) × (List ℕ × ℚ) ↦ normExp q.1.1 q.2.1 :=
    computable_normExp.comp hm (Computable.fst.comp Computable.snd)
  have hn2 : Computable fun q : (ℕ × RatPoly × List ℕ) × (List ℕ × ℚ) ↦ normExp q.1.1 q.1.2.2 :=
    computable_normExp.comp hm (Computable.snd.comp (Computable.snd.comp Computable.fst))
  have hterm : Computable fun q : (ℕ × RatPoly × List ℕ) × (List ℕ × ℚ) ↦
      if normExp q.1.1 q.2.1 = normExp q.1.1 q.1.2.2 then q.2.2 else (0 : ℚ) :=
    computable_ite (Computable.computablePred_eq hn1 hn2)
      (Computable.snd.comp Computable.snd) (Computable.const (0 : ℚ))
  exact Computable.list_sum (Computable.list_map (Computable.fst.comp Computable.snd) hterm.to₂)

/-- Negation of a sparse rational polynomial. -/
def polyNeg (p : RatPoly) : RatPoly :=
  p.map fun t ↦ (t.1, -t.2)

theorem ofMonomialList_polyNeg (m : ℕ) (p : RatPoly) :
    MvPolynomial.ofMonomialList m (polyNeg p) = -MvPolynomial.ofMonomialList m p := by
  induction p with
  | nil => simp [polyNeg, MvPolynomial.ofMonomialList_nil]
  | cons t ps ih =>
    simp only [polyNeg, List.map_cons] at ih ⊢
    rw [ofMonomialList_cons_ofExpList, ofMonomialList_cons_ofExpList, ih, map_neg, neg_add_rev]
    abel

theorem computable_polyNeg : Computable polyNeg := by
  have hbody : Computable fun q : RatPoly × (List ℕ × ℚ) ↦ (q.2.1, -q.2.2) :=
    Computable.pair (Computable.fst.comp Computable.snd)
      (Computable.neg (Computable.snd.comp Computable.snd))
  exact Computable.list_map Computable.id hbody.to₂

/-- Addition of sparse rational polynomials. -/
def polyAdd (p q : RatPoly) : RatPoly := p ++ q

theorem ofMonomialList_polyAdd (m : ℕ) (p q : RatPoly) :
    MvPolynomial.ofMonomialList m (polyAdd p q) =
      MvPolynomial.ofMonomialList m p + MvPolynomial.ofMonomialList m q :=
  MvPolynomial.ofMonomialList_append m p q

theorem computable_polyAdd : Computable₂ polyAdd := Computable.list_append

/-- Subtraction of sparse rational polynomials. -/
def polySub (p q : RatPoly) : RatPoly := p ++ polyNeg q

theorem ofMonomialList_polySub (m : ℕ) (p q : RatPoly) :
    MvPolynomial.ofMonomialList m (polySub p q) =
      MvPolynomial.ofMonomialList m p - MvPolynomial.ofMonomialList m q := by
  rw [polySub, MvPolynomial.ofMonomialList_append, ofMonomialList_polyNeg, sub_eq_add_neg]

theorem computable_polySub : Computable₂ polySub :=
  (Computable.list_append.comp Computable.fst (computable_polyNeg.comp Computable.snd)).to₂

/-- Multiply a sparse rational polynomial by a single term `(e, c)`. -/
def polyMulTerm (m : ℕ) (e : List ℕ) (c : ℚ) (p : RatPoly) : RatPoly :=
  p.map fun t ↦ (addExp m e t.1, c * t.2)

theorem ofMonomialList_polyMulTerm (m : ℕ) (e : List ℕ) (c : ℚ) (p : RatPoly) :
    MvPolynomial.ofMonomialList m (polyMulTerm m e c p) =
      MvPolynomial.monomial (ofExpList m e) c * MvPolynomial.ofMonomialList m p := by
  induction p with
  | nil => simp [polyMulTerm, MvPolynomial.ofMonomialList_nil]
  | cons t ps ih =>
    simp only [polyMulTerm, List.map_cons] at ih ⊢
    rw [ofMonomialList_cons_ofExpList, ofMonomialList_cons_ofExpList, ih, mul_add,
      MvPolynomial.monomial_mul_monomial, ofExpList_addExp]

theorem computable_polyMulTerm :
    Computable fun p : (ℕ × List ℕ × ℚ) × RatPoly ↦ polyMulTerm p.1.1 p.1.2.1 p.1.2.2 p.2 := by
  have hm : Computable fun q : ((ℕ × List ℕ × ℚ) × RatPoly) × (List ℕ × ℚ) ↦ q.1.1.1 :=
    Computable.fst.comp (Computable.fst.comp Computable.fst)
  have he : Computable fun q : ((ℕ × List ℕ × ℚ) × RatPoly) × (List ℕ × ℚ) ↦ q.1.1.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))
  have hc : Computable fun q : ((ℕ × List ℕ × ℚ) × RatPoly) × (List ℕ × ℚ) ↦ q.1.1.2.2 :=
    Computable.snd.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))
  have hadd : Computable fun q : ((ℕ × List ℕ × ℚ) × RatPoly) × (List ℕ × ℚ) ↦
      addExp q.1.1.1 q.1.1.2.1 q.2.1 :=
    computable_comp_of_eq computable_addExp
      (Computable.pair hm (Computable.pair he (Computable.fst.comp Computable.snd)))
  have hmul : Computable fun q : ((ℕ × List ℕ × ℚ) × RatPoly) × (List ℕ × ℚ) ↦
      q.1.1.2.2 * q.2.2 :=
    Computable.mul hc (Computable.snd.comp Computable.snd)
  exact (Computable.list_map Computable.snd (Computable.pair hadd hmul).to₂).of_eq fun _ ↦ rfl

/-- Multiplication of sparse rational polynomials. -/
def polyMul (m : ℕ) (p q : RatPoly) : RatPoly :=
  p.flatMap fun t ↦ polyMulTerm m t.1 t.2 q

theorem ofMonomialList_polyMul (m : ℕ) (p q : RatPoly) :
    MvPolynomial.ofMonomialList m (polyMul m p q) =
      MvPolynomial.ofMonomialList m p * MvPolynomial.ofMonomialList m q := by
  induction p with
  | nil => simp [polyMul, MvPolynomial.ofMonomialList_nil]
  | cons t ps ih =>
    simp only [polyMul, List.flatMap_cons] at ih ⊢
    rw [MvPolynomial.ofMonomialList_append, ofMonomialList_polyMulTerm, ih,
      ofMonomialList_cons_ofExpList, add_mul]

theorem computable_polyMul :
    Computable fun p : ℕ × RatPoly × RatPoly ↦ polyMul p.1 p.2.1 p.2.2 := by
  have hbody : Computable fun q : (ℕ × RatPoly × RatPoly) × (List ℕ × ℚ) ↦
      polyMulTerm q.1.1 q.2.1 q.2.2 q.1.2.2 :=
    computable_comp_of_eq computable_polyMulTerm
      (Computable.pair
        (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd)
        (Computable.snd.comp (Computable.snd.comp Computable.fst)))
  exact (computable_list_flatMap (Computable.fst.comp Computable.snd) hbody.to₂).of_eq fun _ ↦ rfl

/-- Linear combination `∑ᵢ csᵢ * psᵢ` of sparse rational polynomials. -/
def polyLinComb (m : ℕ) (cs ps : List RatPoly) : RatPoly :=
  (List.range ps.length).flatMap fun i ↦ polyMul m (cs.getD i []) (ps.getD i [])

theorem ofMonomialList_polyLinComb (m : ℕ) (cs ps : List RatPoly) :
    MvPolynomial.ofMonomialList m (polyLinComb m cs ps) =
      ∑ i : Fin ps.length,
        MvPolynomial.ofMonomialList m (cs.getD i.val []) *
          MvPolynomial.ofMonomialList m (ps.get i) := by
  have hgen : ∀ l : List ℕ,
      MvPolynomial.ofMonomialList m
        (l.flatMap fun i ↦ polyMul m (cs.getD i []) (ps.getD i [])) =
      (l.map fun i ↦ MvPolynomial.ofMonomialList m (cs.getD i []) *
        MvPolynomial.ofMonomialList m (ps.getD i [])).sum := by
    intro l
    induction l with
    | nil => simp [MvPolynomial.ofMonomialList_nil]
    | cons a as ih =>
      simp only [List.flatMap_cons, List.map_cons, List.sum_cons,
        MvPolynomial.ofMonomialList_append, ofMonomialList_polyMul, ih]
  rw [polyLinComb, hgen (List.range ps.length), list_map_range_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [List.getD_eq_getElem?_getD]

theorem computable_polyLinComb :
    Computable fun p : ℕ × List RatPoly × List RatPoly ↦ polyLinComb p.1 p.2.1 p.2.2 := by
  have hrng : Computable fun p : ℕ × List RatPoly × List RatPoly ↦ List.range p.2.2.length :=
    computable_list_range (computable_list_length (Computable.snd.comp Computable.snd))
  have hc : Computable fun q : (ℕ × List RatPoly × List RatPoly) × ℕ ↦ q.1.2.1.getD q.2 [] :=
    computable_list_getD (Computable.fst.comp (Computable.snd.comp Computable.fst))
      Computable.snd (Computable.const [])
  have hp : Computable fun q : (ℕ × List RatPoly × List RatPoly) × ℕ ↦ q.1.2.2.getD q.2 [] :=
    computable_list_getD (Computable.snd.comp (Computable.snd.comp Computable.fst))
      Computable.snd (Computable.const [])
  have hbody : Computable fun q : (ℕ × List RatPoly × List RatPoly) × ℕ ↦
      polyMul q.1.1 (q.1.2.1.getD q.2 []) (q.1.2.2.getD q.2 []) :=
    computable_comp_of_eq computable_polyMul
      (Computable.pair (Computable.fst.comp Computable.fst) (Computable.pair hc hp))
  exact (computable_list_flatMap hrng hbody.to₂).of_eq fun _ ↦ rfl

/-- Decidable semantic zero test for a sparse rational polynomial in `m` variables. -/
def polyZeroP (m : ℕ) (p : RatPoly) : Prop :=
  ∀ t ∈ p, evalCoeff m p t.1 = 0

theorem polyZeroP_iff (m : ℕ) (p : RatPoly) :
    polyZeroP m p ↔ MvPolynomial.ofMonomialList m p = 0 := by
  constructor
  · intro h
    ext α
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    by_cases hmem : ∃ t ∈ p, ofExpList m t.1 = α
    · obtain ⟨t, ht, rfl⟩ := hmem
      rw [← evalCoeff_eq_coeff]
      exact h t ht
    · push Not at hmem
      exact coeff_ofMonomialList_eq_zero_of_notMem m p α hmem
  · intro h t _
    rw [evalCoeff_eq_coeff, h]
    simp

theorem computablePred_polyZeroP : ComputablePred fun p : ℕ × RatPoly ↦ polyZeroP p.1 p.2 := by
  have hev : Computable fun q : (ℕ × RatPoly) × (List ℕ × ℚ) ↦ evalCoeff q.1.1 q.1.2 q.2.1 :=
    computable_comp_of_eq computable_evalCoeff
      (Computable.pair (Computable.fst.comp Computable.fst)
        (Computable.pair (Computable.snd.comp Computable.fst)
          (Computable.fst.comp Computable.snd)))
  exact (ComputablePred.forall_mem_list Computable.snd
    (Computable.computablePred_eq hev (Computable.const (0 : ℚ)))).of_eq fun _ ↦ Iff.rfl

/-- Decidable semantic equality test for sparse rational polynomials in `m` variables. -/
def polyEqP (m : ℕ) (p q : RatPoly) : Prop :=
  polyZeroP m (polySub p q)

theorem polyEqP_iff (m : ℕ) (p q : RatPoly) :
    polyEqP m p q ↔ MvPolynomial.ofMonomialList m p = MvPolynomial.ofMonomialList m q := by
  rw [polyEqP, polyZeroP_iff, ofMonomialList_polySub, sub_eq_zero]

theorem computablePred_polyEqP :
    ComputablePred fun p : ℕ × RatPoly × RatPoly ↦ polyEqP p.1 p.2.1 p.2.2 :=
  computablePred_comp_of_eq computablePred_polyZeroP
    (Computable.pair Computable.fst
      (computable_polySub.comp (Computable.fst.comp Computable.snd)
        (Computable.snd.comp Computable.snd)))

end SparsePolyOps

/-! ### 3. Weighted Lexicographic Order, Degree, Leading Coefficient, and S-Polynomials -/

section MonomialOrderComp

/-- Lexicographic strict order on length-`m` exponent lists, matching `MonomialOrder.lex`. -/
def lexLtP (m : ℕ) (e₁ e₂ : List ℕ) : Prop :=
  ∃ i < m, (∀ j < i, e₁.getD j 0 = e₂.getD j 0) ∧ e₁.getD i 0 < e₂.getD i 0

theorem lexLtP_iff (m : ℕ) (e₁ e₂ : List ℕ) :
    lexLtP m e₁ e₂ ↔ ofExpList m e₁ ≺[MonomialOrder.lex] ofExpList m e₂ := by
  rw [MonomialOrder.lex_lt_iff]
  change lexLtP m e₁ e₂ ↔ Finsupp.Lex (· < ·) (· < ·) (ofExpList m e₁) (ofExpList m e₂)
  rw [Finsupp.lex_def]
  constructor
  · rintro ⟨i, hi, heq, hlt⟩
    refine ⟨⟨i, hi⟩, fun j hj ↦ ?_, by simpa using hlt⟩
    simpa using heq j.val hj
  · rintro ⟨i, heq, hlt⟩
    refine ⟨i.val, i.isLt, fun j hj ↦ ?_, by simpa using hlt⟩
    have hj' : (⟨j, lt_trans hj i.isLt⟩ : Fin m) < i := hj
    simpa using heq ⟨j, lt_trans hj i.isLt⟩ hj'

theorem computablePred_lexLtP :
    ComputablePred fun p : ℕ × List ℕ × List ℕ ↦ lexLtP p.1 p.2.1 p.2.2 := by
  have heq : ComputablePred fun q : (ℕ × List ℕ × List ℕ) × ℕ ↦
      ∀ j < q.2, q.1.2.1.getD j 0 = q.1.2.2.getD j 0 := by
    have hg1 : Computable fun r : ((ℕ × List ℕ × List ℕ) × ℕ) × ℕ ↦ r.1.1.2.1.getD r.2 0 :=
      computable_list_getD
        (Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Computable.fst)))
        Computable.snd (Computable.const 0)
    have hg2 : Computable fun r : ((ℕ × List ℕ × List ℕ) × ℕ) × ℕ ↦ r.1.1.2.2.getD r.2 0 :=
      computable_list_getD
        (Computable.snd.comp (Computable.snd.comp (Computable.fst.comp Computable.fst)))
        Computable.snd (Computable.const 0)
    exact (computablePred_forall_lt_nat (fn := fun q : (ℕ × List ℕ × List ℕ) × ℕ ↦ q.2)
      (P := fun r : ((ℕ × List ℕ × List ℕ) × ℕ) × ℕ ↦ r.1.1.2.1.getD r.2 0 = r.1.1.2.2.getD r.2 0)
      Computable.snd (Computable.computablePred_eq hg1 hg2)).of_eq fun _ ↦ Iff.rfl
  have hlt : ComputablePred fun q : (ℕ × List ℕ × List ℕ) × ℕ ↦
      q.1.2.1.getD q.2 0 < q.1.2.2.getD q.2 0 :=
    computablePred_nat_lt
      (computable_list_getD (Computable.fst.comp (Computable.snd.comp Computable.fst))
        Computable.snd (Computable.const 0))
      (computable_list_getD (Computable.snd.comp (Computable.snd.comp Computable.fst))
        Computable.snd (Computable.const 0))
  exact (computablePred_exists_lt_nat (fn := fun p : ℕ × List ℕ × List ℕ ↦ p.1) Computable.fst
    (computablePred_and heq hlt)).of_eq fun _ ↦ Iff.rfl

/-- Convert a list of natural weights to `Fin m → ℕ`. -/
def ofWeightList (m : ℕ) (W : List ℕ) : Fin m → ℕ :=
  fun i ↦ W.getD i.val 0

theorem ofWeightList_apply (m : ℕ) (W : List ℕ) (i : Fin m) :
    ofWeightList m W i = W.getD i.val 0 := by
  rfl

/-- Convert a weight function `Fin m → ℕ` to a length-`m` list. -/
def toWeightList (m : ℕ) (W : Fin m → ℕ) : List ℕ :=
  (List.range m).map fun i ↦ if h : i < m then W ⟨i, h⟩ else 0

theorem ofWeightList_toWeightList (m : ℕ) (W : Fin m → ℕ) :
    ofWeightList m (toWeightList m W) = W := by
  funext i
  simp [ofWeightList, toWeightList, List.getD_eq_getElem?_getD]

/-- Natural weight `∑ᵢ Wᵢ eᵢ` of an exponent list `e` in `m` variables. -/
def expWeight (m : ℕ) (W e : List ℕ) : ℕ :=
  ((List.range m).map fun i ↦ W.getD i 0 * e.getD i 0).sum

theorem expWeight_eq_weight (m : ℕ) (W e : List ℕ) :
    expWeight m W e = Finsupp.weight (ofWeightList m W) (ofExpList m e) := by
  rw [expWeight, list_map_range_sum, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [ofWeightList, mul_comm]

theorem computable_expWeight :
    Computable fun p : ℕ × List ℕ × List ℕ ↦ expWeight p.1 p.2.1 p.2.2 :=
  Computable.list_sum
    (Computable.list_map (computable_list_range Computable.fst)
      (Computable.mul computable_expPair_getD_fst computable_expPair_getD_snd).to₂)

/-- Strict weighted-lexicographic order matching `MonomialOrder.lex.weightRefinement`. -/
def wtLexLtP (m : ℕ) (W e₁ e₂ : List ℕ) : Prop :=
  expWeight m W e₁ < expWeight m W e₂ ∨
    (expWeight m W e₁ = expWeight m W e₂ ∧ lexLtP m e₁ e₂)

theorem wtLexLtP_iff (m : ℕ) (W e₁ e₂ : List ℕ) :
    wtLexLtP m W e₁ e₂ ↔
      ofExpList m e₁ ≺[MonomialOrder.lex.weightRefinement (ofWeightList m W)]
        ofExpList m e₂ := by
  rw [wtLexLtP, expWeight_eq_weight, expWeight_eq_weight, lexLtP_iff]
  constructor
  · rintro (hlt | ⟨heq, hlex⟩)
    · exact MonomialOrder.lex.weightRefinement_lt_of_weight_lt (ofWeightList m W) hlt
    · exact (MonomialOrder.lex.weightRefinement_lt_iff_of_weight_eq (ofWeightList m W) heq).mpr
        hlex
  · intro hlt
    have hle := MonomialOrder.lex.weight_le_of_weightRefinement_le (ofWeightList m W) hlt.le
    rcases lt_or_eq_of_le hle with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h,
        (MonomialOrder.lex.weightRefinement_lt_iff_of_weight_eq (ofWeightList m W) h).mp hlt⟩

theorem computablePred_wtLexLtP :
    ComputablePred fun p : (ℕ × List ℕ) × List ℕ × List ℕ ↦
      wtLexLtP p.1.1 p.1.2 p.2.1 p.2.2 := by
  have hw1 : Computable fun p : (ℕ × List ℕ) × List ℕ × List ℕ ↦
      expWeight p.1.1 p.1.2 p.2.1 :=
    computable_comp_of_eq computable_expWeight
      (Computable.pair (Computable.fst.comp Computable.fst)
        (Computable.pair (Computable.snd.comp Computable.fst)
          (Computable.fst.comp Computable.snd)))
  have hw2 : Computable fun p : (ℕ × List ℕ) × List ℕ × List ℕ ↦
      expWeight p.1.1 p.1.2 p.2.2 :=
    computable_comp_of_eq computable_expWeight
      (Computable.pair (Computable.fst.comp Computable.fst)
        (Computable.pair (Computable.snd.comp Computable.fst)
          (Computable.snd.comp Computable.snd)))
  have hlex : ComputablePred fun p : (ℕ × List ℕ) × List ℕ × List ℕ ↦
      lexLtP p.1.1 p.2.1 p.2.2 :=
    computablePred_comp_of_eq computablePred_lexLtP
      (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd)
  exact (computablePred_or (computablePred_nat_lt hw1 hw2)
    (computablePred_and (Computable.computablePred_eq hw1 hw2) hlex)).of_eq fun _ ↦ Iff.rfl

/-- Non-strict weighted-lexicographic order matching `MonomialOrder.lex.weightRefinement`. -/
def wtLexLeP (m : ℕ) (W e₁ e₂ : List ℕ) : Prop :=
  ¬ wtLexLtP m W e₂ e₁

theorem wtLexLeP_iff (m : ℕ) (W e₁ e₂ : List ℕ) :
    wtLexLeP m W e₁ e₂ ↔
      ofExpList m e₁ ≼[MonomialOrder.lex.weightRefinement (ofWeightList m W)]
        ofExpList m e₂ := by
  rw [wtLexLeP, wtLexLtP_iff, not_lt]

theorem computablePred_wtLexLeP :
    ComputablePred fun p : (ℕ × List ℕ) × List ℕ × List ℕ ↦
      wtLexLeP p.1.1 p.1.2 p.2.1 p.2.2 :=
  (computablePred_comp_of_eq computablePred_wtLexLtP
    (Computable.pair Computable.fst
      (Computable.pair (Computable.snd.comp Computable.snd)
        (Computable.fst.comp Computable.snd)))).not.of_eq fun _ ↦ Iff.rfl

/-- Decidable strict weighted-lexicographic comparison returning `Bool`. -/
def wtLexLtBool (m : ℕ) (W e₁ e₂ : List ℕ) : Bool :=
  let w₁ := expWeight m W e₁
  let w₂ := expWeight m W e₂
  if w₁ < w₂ then true
  else if w₁ = w₂ then
    (List.range m).any fun i ↦
      ((List.range i).all fun j ↦ e₁.getD j 0 == e₂.getD j 0) && (e₁.getD i 0 < e₂.getD i 0)
  else false

theorem wtLexLtBool_eq_true_iff (m : ℕ) (W e₁ e₂ : List ℕ) :
    wtLexLtBool m W e₁ e₂ = true ↔ wtLexLtP m W e₁ e₂ := by
  simp only [wtLexLtBool, wtLexLtP, lexLtP]
  split_ifs with hlt heq
  · simp [hlt]
  · simp only [heq, lt_irrefl, false_or, true_and, List.any_eq_true, List.mem_range,
      Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq]
  · have hnot : ¬ expWeight m W e₁ < expWeight m W e₂ := hlt
    simp [hnot, heq]

theorem computable_wtLexLtBool :
    Computable fun p : (ℕ × List ℕ) × List ℕ × List ℕ ↦
      wtLexLtBool p.1.1 p.1.2 p.2.1 p.2.2 := by
  classical
  refine computablePred_wtLexLtP.decide.of_eq fun p ↦ ?_
  by_cases h : wtLexLtP p.1.1 p.1.2 p.2.1 p.2.2
  · rw [decide_eq_true h, (wtLexLtBool_eq_true_iff ..).mpr h]
  · rw [decide_eq_false h, Bool.eq_false_iff.mpr (mt (wtLexLtBool_eq_true_iff ..).mp h)]

/-- Leading exponent list of `p` under `MonomialOrder.lex.weightRefinement (ofWeightList m W)`
(returns `[]` if `p` represents `0`). -/
def polyDegList (m : ℕ) (W : List ℕ) (p : RatPoly) : List ℕ :=
  let nz := p.filter fun t ↦ decide (evalCoeff m p t.1 ≠ 0)
  nz.foldr (fun t acc ↦ if wtLexLtBool m W acc t.1 then normExp m t.1 else acc) []

theorem ofExpList_polyDegList (m : ℕ) (W : List ℕ) (p : RatPoly) :
    ofExpList m (polyDegList m W p) =
      (MonomialOrder.lex.weightRefinement (ofWeightList m W)).degree
        (MvPolynomial.ofMonomialList m p) := by
  let m_W := MonomialOrder.lex.weightRefinement (ofWeightList m W)
  let P := MvPolynomial.ofMonomialList m p
  let nz := p.filter fun t ↦ decide (evalCoeff m p t.1 ≠ 0)
  have hfold_step : ∀ (l : RatPoly) (init : List ℕ),
      (∀ t ∈ l, ofExpList m t.1 ≼[m_W] ofExpList m
          (l.foldr (fun t acc ↦ if wtLexLtBool m W acc t.1 then normExp m t.1 else acc) init)) ∧
      ofExpList m init ≼[m_W] ofExpList m
          (l.foldr (fun t acc ↦ if wtLexLtBool m W acc t.1 then normExp m t.1 else acc) init) ∧
      (ofExpList m
          (l.foldr (fun t acc ↦ if wtLexLtBool m W acc t.1 then normExp m t.1 else acc) init) =
        ofExpList m init ∨
        ∃ t ∈ l, ofExpList m
          (l.foldr (fun t acc ↦ if wtLexLtBool m W acc t.1 then normExp m t.1 else acc) init) =
          ofExpList m t.1) := by
    intro l init
    induction l with
    | nil => exact ⟨fun _ h ↦ (List.not_mem_nil h).elim, le_rfl, Or.inl rfl⟩
    | cons a as ih =>
      obtain ⟨hmem_as, hinit_as, hsrc_as⟩ := ih
      set acc := as.foldr (fun t acc ↦ if wtLexLtBool m W acc t.1 then normExp m t.1 else acc) init
      have hstep_eq : (a :: as).foldr
          (fun t acc ↦ if wtLexLtBool m W acc t.1 then normExp m t.1 else acc) init =
          if wtLexLtBool m W acc a.1 then normExp m a.1 else acc := rfl
      rw [hstep_eq]
      by_cases hlt : wtLexLtBool m W acc a.1 = true
      · simp only [hlt, ↓reduceIte, ofExpList_normExp]
        have hlt' : ofExpList m acc ≺[m_W] ofExpList m a.1 :=
          (wtLexLtP_iff m W acc a.1).mp ((wtLexLtBool_eq_true_iff m W acc a.1).mp hlt)
        refine ⟨fun t ht ↦ ?_, le_trans hinit_as hlt'.le, Or.inr ⟨a, List.mem_cons_self .., rfl⟩⟩
        rcases List.mem_cons.mp ht with rfl | htas
        · exact le_rfl
        · exact le_trans (hmem_as t htas) hlt'.le
      · have hfalse : wtLexLtBool m W acc a.1 = false := Bool.eq_false_iff.mpr hlt
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
        have hle : ofExpList m a.1 ≼[m_W] ofExpList m acc := by
          rw [← not_lt, ← wtLexLtP_iff, ← wtLexLtBool_eq_true_iff]
          exact hlt
        refine ⟨fun t ht ↦ ?_, hinit_as, ?_⟩
        · rcases List.mem_cons.mp ht with rfl | htas
          · exact hle
          · exact hmem_as t htas
        · rcases hsrc_as with h0 | ⟨t, ht, hteq⟩
          · exact Or.inl h0
          · exact Or.inr ⟨t, List.mem_cons_of_mem a ht, hteq⟩
  by_cases hP0 : P = 0
  · have hnz_nil : nz = [] := by
      rw [List.filter_eq_nil_iff]
      intro t _
      simp [evalCoeff_eq_coeff, P, hP0]
    have h0 : ofExpList m [] = 0 := by ext i; simp
    rw [polyDegList, show p.filter (fun t ↦ decide (evalCoeff m p t.1 ≠ 0)) = [] from hnz_nil]
    change ofExpList m [] = m_W.degree P
    rw [h0, hP0, m_W.degree_zero]
  · obtain ⟨hmem_nz, _, hsrc_nz⟩ := hfold_step nz []
    have hdeg_supp : m_W.degree P ∈ P.support := m_W.degree_mem_support hP0
    obtain ⟨t0, ht0_mem, ht0_eq⟩ := mem_support_ofMonomialList_exists_mem m p hdeg_supp
    have ht0_nz : t0 ∈ nz := by
      refine List.mem_filter.mpr ⟨ht0_mem, decide_eq_true ?_⟩
      rw [evalCoeff_eq_coeff, ht0_eq]
      exact MvPolynomial.mem_support_iff.mp hdeg_supp
    have hle1 : m_W.degree P ≼[m_W] ofExpList m (polyDegList m W p) := by
      rw [← ht0_eq]
      exact hmem_nz t0 ht0_nz
    have hle2 : ofExpList m (polyDegList m W p) ≼[m_W] m_W.degree P := by
      rcases hsrc_nz with hnil | ⟨t, ht_nz, hteq⟩
      · have h0 : ofExpList m (polyDegList m W p) = 0 := by
          rw [polyDegList, hnil]; ext i; simp
        rw [h0]
        exact m_W.toSyn_monotone (bot_le : (0 : Fin m →₀ ℕ) ≤ m_W.degree P)
      · have ht_ne : evalCoeff m p t.1 ≠ 0 :=
          decide_eq_true_eq.mp (List.mem_filter.mp ht_nz).2
        rw [evalCoeff_eq_coeff] at ht_ne
        have hsupp : ofExpList m t.1 ∈ P.support := MvPolynomial.mem_support_iff.mpr ht_ne
        rw [polyDegList, hteq]
        exact m_W.le_degree hsupp
    exact m_W.toSyn.injective (le_antisymm hle2 hle1)

theorem computable_polyDegList :
    Computable fun p : (ℕ × List ℕ) × RatPoly ↦ polyDegList p.1.1 p.1.2 p.2 := by
  have hev : Computable fun q : ((ℕ × List ℕ) × RatPoly) × (List ℕ × ℚ) ↦
      evalCoeff q.1.1.1 q.1.2 q.2.1 :=
    computable_comp_of_eq computable_evalCoeff
      (Computable.pair (Computable.fst.comp (Computable.fst.comp Computable.fst))
        (Computable.pair (Computable.snd.comp Computable.fst)
          (Computable.fst.comp Computable.snd)))
  have hnz : Computable fun p : (ℕ × List ℕ) × RatPoly ↦
      p.2.filter fun t ↦ decide (evalCoeff p.1.1 p.2 t.1 ≠ 0) :=
    computable_list_filter Computable.snd
      (Computable.computablePred_eq hev (Computable.const (0 : ℚ))).not
  have hcond : Computable fun q : (((ℕ × List ℕ) × RatPoly) × (List ℕ × ℚ)) × List ℕ ↦
      wtLexLtBool q.1.1.1.1 q.1.1.1.2 q.2 q.1.2.1 :=
    computable_comp_of_eq computable_wtLexLtBool
      (Computable.pair (Computable.fst.comp (Computable.fst.comp Computable.fst))
        (Computable.pair Computable.snd
          (Computable.fst.comp (Computable.snd.comp Computable.fst))))
  have hnorm : Computable fun q : (((ℕ × List ℕ) × RatPoly) × (List ℕ × ℚ)) × List ℕ ↦
      normExp q.1.1.1.1 q.1.2.1 :=
    computable_comp_of_eq computable_normExp
      (Computable.pair
        (Computable.fst.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)))
        (Computable.fst.comp (Computable.snd.comp Computable.fst)))
  have hstep : Computable fun q : (((ℕ × List ℕ) × RatPoly) × (List ℕ × ℚ)) × List ℕ ↦
      if wtLexLtBool q.1.1.1.1 q.1.1.1.2 q.2 q.1.2.1 then normExp q.1.1.1.1 q.1.2.1 else q.2 :=
    (Computable.cond hcond hnorm Computable.snd).of_eq fun q ↦ by
      cases wtLexLtBool q.1.1.1.1 q.1.1.1.2 q.2 q.1.2.1 <;> rfl
  exact (computable_list_foldr_param
    (op := fun (p : (ℕ × List ℕ) × RatPoly) (t : List ℕ × ℚ) (acc : List ℕ) ↦
      if wtLexLtBool p.1.1 p.1.2 acc t.1 then normExp p.1.1 t.1 else acc)
    hnz hstep (init := ([] : List ℕ))).of_eq fun _ ↦ rfl

/-- Leading coefficient of `p` under `MonomialOrder.lex.weightRefinement (ofWeightList m W)`. -/
def polyLeadCoeff (m : ℕ) (W : List ℕ) (p : RatPoly) : ℚ :=
  evalCoeff m p (polyDegList m W p)

theorem polyLeadCoeff_eq (m : ℕ) (W : List ℕ) (p : RatPoly) :
    polyLeadCoeff m W p =
      (MonomialOrder.lex.weightRefinement (ofWeightList m W)).leadingCoeff
        (MvPolynomial.ofMonomialList m p) := by
  rw [polyLeadCoeff, evalCoeff_eq_coeff, ofExpList_polyDegList]
  rfl

theorem computable_polyLeadCoeff :
    Computable fun p : (ℕ × List ℕ) × RatPoly ↦ polyLeadCoeff p.1.1 p.1.2 p.2 :=
  computable_comp_of_eq computable_evalCoeff
    (Computable.pair (Computable.fst.comp Computable.fst)
      (Computable.pair Computable.snd computable_polyDegList))

/-- S-polynomial of sparse rational polynomials `f` and `g` under weighted lex order `W`. -/
def polySPoly (m : ℕ) (W : List ℕ) (f g : RatPoly) : RatPoly :=
  let df := polyDegList m W f
  let dg := polyDegList m W g
  polySub
    (polyMulTerm m (subExp m dg df) (polyLeadCoeff m W g) f)
    (polyMulTerm m (subExp m df dg) (polyLeadCoeff m W f) g)

theorem ofMonomialList_polySPoly (m : ℕ) (W : List ℕ) (f g : RatPoly) :
    MvPolynomial.ofMonomialList m (polySPoly m W f g) =
      (MonomialOrder.lex.weightRefinement (ofWeightList m W)).sPolynomial
        (MvPolynomial.ofMonomialList m f) (MvPolynomial.ofMonomialList m g) := by
  rw [polySPoly, ofMonomialList_polySub, ofMonomialList_polyMulTerm, ofMonomialList_polyMulTerm,
    ofExpList_subExp, ofExpList_subExp, ofExpList_polyDegList, ofExpList_polyDegList,
    polyLeadCoeff_eq, polyLeadCoeff_eq, MonomialOrder.sPolynomial]

theorem computable_polySPoly :
    Computable fun p : (ℕ × List ℕ) × RatPoly × RatPoly ↦ polySPoly p.1.1 p.1.2 p.2.1 p.2.2 := by
  have hm : Computable fun p : (ℕ × List ℕ) × RatPoly × RatPoly ↦ p.1.1 :=
    Computable.fst.comp Computable.fst
  have hf : Computable fun p : (ℕ × List ℕ) × RatPoly × RatPoly ↦ p.2.1 :=
    Computable.fst.comp Computable.snd
  have hg : Computable fun p : (ℕ × List ℕ) × RatPoly × RatPoly ↦ p.2.2 :=
    Computable.snd.comp Computable.snd
  have hdf : Computable fun p : (ℕ × List ℕ) × RatPoly × RatPoly ↦
      polyDegList p.1.1 p.1.2 p.2.1 :=
    computable_comp_of_eq computable_polyDegList (Computable.pair Computable.fst hf)
  have hdg : Computable fun p : (ℕ × List ℕ) × RatPoly × RatPoly ↦
      polyDegList p.1.1 p.1.2 p.2.2 :=
    computable_comp_of_eq computable_polyDegList (Computable.pair Computable.fst hg)
  have hlcf : Computable fun p : (ℕ × List ℕ) × RatPoly × RatPoly ↦
      polyLeadCoeff p.1.1 p.1.2 p.2.1 :=
    computable_comp_of_eq computable_polyLeadCoeff (Computable.pair Computable.fst hf)
  have hlcg : Computable fun p : (ℕ × List ℕ) × RatPoly × RatPoly ↦
      polyLeadCoeff p.1.1 p.1.2 p.2.2 :=
    computable_comp_of_eq computable_polyLeadCoeff (Computable.pair Computable.fst hg)
  have hsub1 : Computable fun p : (ℕ × List ℕ) × RatPoly × RatPoly ↦
      subExp p.1.1 (polyDegList p.1.1 p.1.2 p.2.2) (polyDegList p.1.1 p.1.2 p.2.1) :=
    computable_comp_of_eq computable_subExp (Computable.pair hm (Computable.pair hdg hdf))
  have hsub2 : Computable fun p : (ℕ × List ℕ) × RatPoly × RatPoly ↦
      subExp p.1.1 (polyDegList p.1.1 p.1.2 p.2.1) (polyDegList p.1.1 p.1.2 p.2.2) :=
    computable_comp_of_eq computable_subExp (Computable.pair hm (Computable.pair hdf hdg))
  have ht1 : Computable fun p : (ℕ × List ℕ) × RatPoly × RatPoly ↦
      polyMulTerm p.1.1 (subExp p.1.1 (polyDegList p.1.1 p.1.2 p.2.2)
        (polyDegList p.1.1 p.1.2 p.2.1)) (polyLeadCoeff p.1.1 p.1.2 p.2.2) p.2.1 :=
    computable_comp_of_eq computable_polyMulTerm
      (Computable.pair (Computable.pair hm (Computable.pair hsub1 hlcg)) hf)
  have ht2 : Computable fun p : (ℕ × List ℕ) × RatPoly × RatPoly ↦
      polyMulTerm p.1.1 (subExp p.1.1 (polyDegList p.1.1 p.1.2 p.2.1)
        (polyDegList p.1.1 p.1.2 p.2.2)) (polyLeadCoeff p.1.1 p.1.2 p.2.1) p.2.2 :=
    computable_comp_of_eq computable_polyMulTerm
      (Computable.pair (Computable.pair hm (Computable.pair hsub2 hlcf)) hg)
  exact (computable_polySub.comp ht1 ht2).of_eq fun _ ↦ rfl

end MonomialOrderComp

/-! ### 4. Computable Positive-Coefficient Tuple Checker -/

section PosCoeffComp

/-- Decidable check that a sparse rational polynomial has nonnegative coefficients and is
nonzero. -/
def isPosCoeffP (m : ℕ) (p : RatPoly) : Prop :=
  (∀ t ∈ p, 0 ≤ evalCoeff m p t.1) ∧ (∃ t ∈ p, 0 < evalCoeff m p t.1)

theorem isPosCoeffP_iff (m : ℕ) (p : RatPoly) :
    isPosCoeffP m p ↔ MvPolynomial.IsPosCoeff (MvPolynomial.ofMonomialList m p) := by
  rw [isPosCoeffP, MvPolynomial.isPosCoeff_def, MvPolynomial.isNonnegCoeff_def]
  constructor
  · rintro ⟨hnn, t₀, ht₀, hpos⟩
    refine ⟨fun α ↦ ?_, fun h0 ↦ ?_⟩
    · by_cases hmem : ∃ t ∈ p, ofExpList m t.1 = α
      · obtain ⟨t, ht, rfl⟩ := hmem
        rw [← evalCoeff_eq_coeff]
        exact hnn t ht
      · push Not at hmem
        rw [coeff_ofMonomialList_eq_zero_of_notMem m p α hmem]
    · rw [evalCoeff_eq_coeff, h0] at hpos
      simp at hpos
  · rintro ⟨hnn, hne⟩
    refine ⟨fun t _ ↦ by rw [evalCoeff_eq_coeff]; exact hnn _, ?_⟩
    have hsupp : (MvPolynomial.ofMonomialList m p).support.Nonempty :=
      MvPolynomial.support_nonempty.mpr hne
    obtain ⟨α, hα⟩ := hsupp
    obtain ⟨t, ht, rfl⟩ := mem_support_ofMonomialList_exists_mem m p hα
    refine ⟨t, ht, ?_⟩
    rw [evalCoeff_eq_coeff]
    have hge := hnn (ofExpList m t.1)
    have hnz := MvPolynomial.mem_support_iff.mp hα
    exact lt_of_le_of_ne hge (Ne.symm hnz)

theorem computablePred_isPosCoeffP :
    ComputablePred fun p : ℕ × RatPoly ↦ isPosCoeffP p.1 p.2 := by
  have hev : Computable fun q : (ℕ × RatPoly) × (List ℕ × ℚ) ↦ evalCoeff q.1.1 q.1.2 q.2.1 :=
    computable_comp_of_eq computable_evalCoeff
      (Computable.pair (Computable.fst.comp Computable.fst)
        (Computable.pair (Computable.snd.comp Computable.fst)
          (Computable.fst.comp Computable.snd)))
  exact (computablePred_and
    (ComputablePred.forall_mem_list Computable.snd
      (computablePred_rat_le_of (Computable.const (0 : ℚ)) hev))
    (PaperLib.ComputablePred.exists_mem_list Computable.snd
      (computablePred_rat_lt_of (Computable.const (0 : ℚ)) hev))).of_eq fun _ ↦ Iff.rfl

/-- Linear combination of `n`-tuples of `k`-variable sparse rational polynomials. -/
def tupleLinComb (k n : ℕ) (cs : List RatPoly) (G : List RatTuple) : RatTuple :=
  (List.range n).map fun i ↦
    (List.range G.length).flatMap fun j ↦
      polyMul k (cs.getD j []) ((G.getD j []).getD i [])

theorem tupleOfMonomialLists_tupleLinComb (k n : ℕ) (cs : List RatPoly) (G : List RatTuple) :
    MvPolynomial.tupleOfMonomialLists k n (tupleLinComb k n cs G) =
      ∑ j : Fin G.length,
        MvPolynomial.ofMonomialList k (cs.getD j.val []) •
          MvPolynomial.tupleOfMonomialLists k n (G.get j) := by
  funext i
  rw [MvPolynomial.tupleOfMonomialLists_apply, Finset.sum_apply]
  have hget : (tupleLinComb k n cs G).getD i.val [] =
      (List.range G.length).flatMap fun j ↦
        polyMul k (cs.getD j []) ((G.getD j []).getD i.val []) := by
    simp [tupleLinComb, List.getD_eq_getElem?_getD, i.isLt]
  rw [hget]
  have hflat : ∀ l : List ℕ,
      MvPolynomial.ofMonomialList k
        (l.flatMap fun j ↦ polyMul k (cs.getD j []) ((G.getD j []).getD i.val [])) =
      (l.map fun j ↦ MvPolynomial.ofMonomialList k (cs.getD j []) *
        MvPolynomial.ofMonomialList k ((G.getD j []).getD i.val [])).sum := by
    intro l
    induction l with
    | nil => simp [MvPolynomial.ofMonomialList_nil]
    | cons a as ih =>
      simp only [List.flatMap_cons, List.map_cons, List.sum_cons,
        MvPolynomial.ofMonomialList_append, ofMonomialList_polyMul, ih]
  rw [hflat, list_map_range_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Pi.smul_apply, smul_eq_mul, MvPolynomial.tupleOfMonomialLists_apply,
    List.getD_eq_getElem?_getD]

theorem computable_tupleLinComb :
    Computable fun p : (ℕ × ℕ) × List RatPoly × List RatTuple ↦
      tupleLinComb p.1.1 p.1.2 p.2.1 p.2.2 := by
  have hrngG : Computable fun q : ((ℕ × ℕ) × List RatPoly × List RatTuple) × ℕ ↦
      List.range q.1.2.2.length :=
    computable_list_range
      (computable_list_length (Computable.snd.comp (Computable.snd.comp Computable.fst)))
  have hinner : Computable fun r : (((ℕ × ℕ) × List RatPoly × List RatTuple) × ℕ) × ℕ ↦
      polyMul r.1.1.1.1 (r.1.1.2.1.getD r.2 []) ((r.1.1.2.2.getD r.2 []).getD r.1.2 []) := by
    have hk : Computable fun r : (((ℕ × ℕ) × List RatPoly × List RatTuple) × ℕ) × ℕ ↦ r.1.1.1.1 :=
      Computable.fst.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
    have hc : Computable fun r : (((ℕ × ℕ) × List RatPoly × List RatTuple) × ℕ) × ℕ ↦
        r.1.1.2.1.getD r.2 [] :=
      computable_list_getD
        (Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Computable.fst)))
        Computable.snd (Computable.const [])
    have hg : Computable fun r : (((ℕ × ℕ) × List RatPoly × List RatTuple) × ℕ) × ℕ ↦
        r.1.1.2.2.getD r.2 [] :=
      computable_list_getD
        (Computable.snd.comp (Computable.snd.comp (Computable.fst.comp Computable.fst)))
        Computable.snd (Computable.const [])
    have hgi : Computable fun r : (((ℕ × ℕ) × List RatPoly × List RatTuple) × ℕ) × ℕ ↦
        (r.1.1.2.2.getD r.2 []).getD r.1.2 [] :=
      computable_list_getD hg (Computable.snd.comp Computable.fst) (Computable.const [])
    exact computable_comp_of_eq computable_polyMul (Computable.pair hk (Computable.pair hc hgi))
  have hcoord : Computable fun q : ((ℕ × ℕ) × List RatPoly × List RatTuple) × ℕ ↦
      (List.range q.1.2.2.length).flatMap fun j ↦
        polyMul q.1.1.1 (q.1.2.1.getD j []) ((q.1.2.2.getD j []).getD q.2 []) :=
    (computable_list_flatMap hrngG hinner.to₂).of_eq fun _ ↦ rfl
  exact (Computable.list_map (computable_list_range (Computable.snd.comp Computable.fst))
    hcoord.to₂).of_eq fun _ ↦ rfl

/-- Decidable check that an `n`-tuple of `k`-variable sparse rational polynomials is strictly
positive in every coordinate. -/
def isPosCoeffTupleP (k n : ℕ) (t : RatTuple) : Prop :=
  ∀ i < n, isPosCoeffP k (t.getD i [])

theorem isPosCoeffTupleP_iff (k n : ℕ) (t : RatTuple) :
    isPosCoeffTupleP k n t ↔
      MvPolynomial.IsPosCoeffTuple (MvPolynomial.tupleOfMonomialLists k n t) := by
  rw [isPosCoeffTupleP, MvPolynomial.isPosCoeffTuple_def]
  constructor
  · intro h i
    rw [MvPolynomial.tupleOfMonomialLists_apply, ← isPosCoeffP_iff]
    exact h i.val i.isLt
  · intro h i hi
    rw [isPosCoeffP_iff, ← MvPolynomial.tupleOfMonomialLists_apply k n t ⟨i, hi⟩]
    exact h ⟨i, hi⟩

theorem computablePred_isPosCoeffTupleP :
    ComputablePred fun p : (ℕ × ℕ) × RatTuple ↦ isPosCoeffTupleP p.1.1 p.1.2 p.2 :=
  (computablePred_forall_lt_nat (Computable.snd.comp Computable.fst)
    (computablePred_comp_of_eq computablePred_isPosCoeffP
      (Computable.pair (Computable.fst.comp (Computable.fst.comp Computable.fst))
        (computable_list_getD (Computable.snd.comp Computable.fst) Computable.snd
          (Computable.const []))))).of_eq fun _ ↦ Iff.rfl

end PosCoeffComp

end PaperLib
