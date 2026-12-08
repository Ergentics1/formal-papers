module

public import PaperLib.GroupTheory.Automorphism.RoseNorm
public import PaperLib.GroupTheory.OneRelator.MagnusHelpers
public import Mathlib.GroupTheory.SemidirectProduct

import Mathlib.Data.List.Chain
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.FreeGroup.Conjugacy.Basic

/-!
# Reidemeister–Schreier Rewriting and Magnus's Substitution on Free Groups

This module provides the two (under standard Lean axioms) free-group rewriting primitives underlying
Magnus's
induction on one-relator groups:

1. **Zero-exponent-sum Reidemeister–Schreier rewriting**: Given a generator $t \in \alpha$,
   the semidirect product $\mathrm{FreeGroup}(\{x \neq t\} \times \mathbb{Z}) \rtimes \mathbb{Z}$
   yields a canonical isomorphism between $\ker(\varepsilon_t : F(\alpha) \to \mathbb{Z})$ and
   $F(\{x \neq t\} \times \mathbb{Z})$, mapping $t^i x t^{-i} \mapsto (x, i)$. On a cyclically
   reduced word $w$ of zero $t$-exponent sum in which $t$ occurs, the rewritten word $w_1$ is
   cyclically reduced, strictly shorter than $w$, not a proper power whenever $w$ is not, and
   contains letters at at least two distinct $\mathbb{Z}$-indices.
2. **Magnus's power-substitution map**: Given distinct generators $x \neq y$ and an integer
   $\beta$ with $m \ge 1$, the endomorphism $\Phi : F(\alpha) \to F(\alpha)$ sending
   $x \mapsto x y^{-\beta}$, $y \mapsto y^m$, and $z \mapsto z$ satisfies
   $\varepsilon_y(\Phi(w)) = m \varepsilon_y(w) - \beta \varepsilon_x(w)$, preserves
   non-proper-power words when $w$ contains a generator other than $y$, and strictly decreases
   the non-$y$ letter count of the cyclic reduction of $\Phi(w)$ below $|w|$ whenever $y$ occurs
   in $w$.

## Main declarations

- `FreeGroup.expSumHom`, `FreeGroup.listExpSum`: exponent-sum homomorphism and word-level exponent
  sum (interoperating with `FreeGroup.expSum` from `PaperLib.GroupTheory.Automorphism.RoseNorm`).
- `FreeGroup.rsAction`, `FreeGroup.rsSemidirectHom`, `FreeGroup.rsEval`, `FreeGroup.rsRewrite`:
  Reidemeister–Schreier semidirect-product homomorphism and evaluation inverse for a generator $t$.
- `FreeGroup.rsRewriteList`, `FreeGroup.isCyclicallyReduced_rsRewriteList`,
  `FreeGroup.toWord_rsRewrite_length_lt`, `FreeGroup.exists_snd_ne_zero_of_mem_rsRewriteList`:
  word-level properties of the rewritten word.
- `FreeGroup.magnusSubst'`, `FreeGroup.expSum_magnusSubst'_eq_zero`,
  `FreeGroup.not_isProperPower_magnusSubst'`,
  `FreeGroup.nonYCount_reduceCyclically_magnusSubst'_lt`: Magnus's Case 2 substitution.
-/

@[expose] public section

namespace FreeGroup

section ExpSum

variable {α : Type*} [DecidableEq α]

/-- The homomorphism `FreeGroup α →* Multiplicative ℤ` computing the total exponent sum of a
generator `t : α`. -/
def expSumHom (t : α) : FreeGroup α →* Multiplicative ℤ :=
  FreeGroup.lift fun a ↦ if a = t then Multiplicative.ofAdd (1 : ℤ) else 1

@[simp] theorem expSumHom_of_eq (t : α) :
    expSumHom t (FreeGroup.of t) = Multiplicative.ofAdd (1 : ℤ) := by simp [expSumHom]

@[simp] theorem expSumHom_of_ne {t a : α} (h : a ≠ t) :
    expSumHom t (FreeGroup.of a) = 1 := by simp [expSumHom, h]

private lemma toAdd_expSumHom (t : α) (w : FreeGroup α) :
    Multiplicative.toAdd (expSumHom t w) = expSum t w := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of a =>
    by_cases ha : a = t
    · subst ha; simp
    · simp [ha]
  | inv_of a =>
    by_cases ha : a = t
    · subst ha; simp
    · simp [ha]
  | mul u v ihu ihv =>
    rw [_root_.map_mul, toAdd_mul, expSum_mul, ihu, ihv]

omit [DecidableEq α] in
theorem expSum_of_eq (t : α) : expSum t (FreeGroup.of t) = 1 :=
  expSum_of_self t

theorem expSumHom_eq_one_iff (t : α) (w : FreeGroup α) :
    expSumHom t w = 1 ↔ expSum t w = 0 := by
  rw [← toAdd_expSumHom]
  change expSumHom t w = Multiplicative.ofAdd (0 : ℤ) ↔ Multiplicative.toAdd (expSumHom t w) = 0
  constructor
  · intro h; rw [h]; rfl
  · intro h; rw [← h]; rfl

/-- Exponent sum of a word `L : List (α × Bool)` as a sum of `±1` over occurrences of `t`. -/
def listExpSum (t : α) : List (α × Bool) → ℤ
  | [] => 0
  | (a, b) :: L =>
      (if a = t then (if b then (1 : ℤ) else -1) else 0) + listExpSum t L

@[simp] theorem listExpSum_nil (t : α) : listExpSum t [] = 0 := rfl

@[simp] theorem listExpSum_cons (t a : α) (b : Bool) (L : List (α × Bool)) :
    listExpSum t ((a, b) :: L) =
      (if a = t then (if b then (1 : ℤ) else -1) else 0) + listExpSum t L := rfl

@[simp]
theorem listExpSum_append (t : α) (L₁ L₂ : List (α × Bool)) :
    listExpSum t (L₁ ++ L₂) = listExpSum t L₁ + listExpSum t L₂ := by
  induction L₁ with
  | nil => simp
  | cons p L₁ ih =>
    rcases p with ⟨a, b⟩
    simp [ih, add_assoc]

omit [DecidableEq α] in
private lemma mk_cons_eq (a : α) (b : Bool) (L : List (α × Bool)) :
    FreeGroup.mk ((a, b) :: L) =
      (if b then FreeGroup.of a else (FreeGroup.of a)⁻¹) * FreeGroup.mk L := by
  cases b <;> rfl

theorem expSum_mk (t : α) (L : List (α × Bool)) :
    expSum t (FreeGroup.mk L) = listExpSum t L := by
  induction L with
  | nil =>
    have h1 : FreeGroup.mk ([] : List (α × Bool)) = 1 := rfl
    rw [h1, expSum_one, listExpSum_nil]
  | cons p L ih =>
    rcases p with ⟨a, b⟩
    rw [mk_cons_eq, expSum_mul, ih, listExpSum_cons]
    by_cases ha : a = t
    · subst ha
      cases b <;> simp
    · cases b <;> simp [ha]

theorem expSum_eq_listExpSum_toWord (t : α) (w : FreeGroup α) :
    expSum t w = listExpSum t w.toWord := by
  rw [← expSum_mk, FreeGroup.mk_toWord]

omit [DecidableEq α] in
theorem expSum_eq_of_isConj (t : α) {u v : FreeGroup α} (h : IsConj u v) :
    expSum t u = expSum t v := by
  obtain ⟨c, hc⟩ := isConj_iff.mp h
  rw [← hc, expSum_conj]

end ExpSum

section ReidemeisterSchreier

variable {α : Type*}

/-- Shift automorphism of `FreeGroup ({x : α // x ≠ t} × ℤ)` induced by translating the
`ℤ`-coordinate by `k`. -/
def rsShiftAut (t : α) (k : ℤ) : MulAut (FreeGroup ({x : α // x ≠ t} × ℤ)) :=
  FreeGroup.freeGroupCongr (Equiv.prodCongr (Equiv.refl _) (Equiv.addRight k))

@[simp]
theorem rsShiftAut_of (t : α) (k : ℤ) (x : {x : α // x ≠ t}) (i : ℤ) :
    rsShiftAut t k (FreeGroup.of (x, i)) = FreeGroup.of (x, i + k) := by
  simp [rsShiftAut]

/-- Action of `Multiplicative ℤ` on `FreeGroup ({x : α // x ≠ t} × ℤ)` by shifting the `ℤ` index. -/
def rsAction (t : α) : Multiplicative ℤ →* MulAut (FreeGroup ({x : α // x ≠ t} × ℤ)) where
  toFun k := rsShiftAut t (Multiplicative.toAdd k)
  map_one' := by
    ext w
    induction w using FreeGroup.induction_on with
    | one => simp
    | of p => rcases p with ⟨x, i⟩; simp
    | inv_of p => rcases p with ⟨x, i⟩; simp
    | mul u v ihu ihv =>
      change rsShiftAut t 0 (u * v) = u * v
      rw [_root_.map_mul]
      exact congrArg₂ (· * ·) ihu ihv
  map_mul' k₁ k₂ := by
    ext w
    induction w using FreeGroup.induction_on with
    | one => simp
    | of p =>
      rcases p with ⟨x, i⟩
      simp only [toAdd_mul, rsShiftAut_of, MulAut.mul_apply]
      congr 2; ring
    | inv_of p =>
      rcases p with ⟨x, i⟩
      change rsShiftAut t (Multiplicative.toAdd (k₁ * k₂)) (FreeGroup.of (x, i))⁻¹ =
        rsShiftAut t (Multiplicative.toAdd k₁)
          (rsShiftAut t (Multiplicative.toAdd k₂) (FreeGroup.of (x, i))⁻¹)
      simp only [_root_.map_inv, toAdd_mul, rsShiftAut_of]
      congr 3; ring
    | mul u v ihu ihv =>
      change rsShiftAut t (Multiplicative.toAdd (k₁ * k₂)) (u * v) =
        (rsShiftAut t (Multiplicative.toAdd k₁) * rsShiftAut t (Multiplicative.toAdd k₂)) (u * v)
      rw [MulEquiv.map_mul, MulEquiv.map_mul]
      exact congrArg₂ (· * ·) ihu ihv

@[simp]
theorem rsAction_ofAdd_of (t : α) (k : ℤ) (x : {x : α // x ≠ t}) (i : ℤ) :
    rsAction t (Multiplicative.ofAdd k) (FreeGroup.of (x, i)) = FreeGroup.of (x, i + k) := by
  simp [rsAction]

/-- Evaluation homomorphism `FreeGroup ({x // x ≠ t} × ℤ) →* FreeGroup α` sending
`(x, i) ↦ t^i * x * t^{-i}`. -/
def rsEval (t : α) : FreeGroup ({x : α // x ≠ t} × ℤ) →* FreeGroup α :=
  FreeGroup.lift fun p ↦ FreeGroup.of t ^ p.2 * FreeGroup.of p.1.1 * (FreeGroup.of t ^ p.2)⁻¹

@[simp]
theorem rsEval_of (t : α) (x : {x : α // x ≠ t}) (i : ℤ) :
    rsEval t (FreeGroup.of (x, i)) =
      FreeGroup.of t ^ i * FreeGroup.of x.1 * (FreeGroup.of t ^ i)⁻¹ := by
  simp [rsEval]

theorem rsEval_rsAction (t : α) (k : ℤ) (z : FreeGroup ({x : α // x ≠ t} × ℤ)) :
    rsEval t (rsAction t (Multiplicative.ofAdd k) z) =
      FreeGroup.of t ^ k * rsEval t z * (FreeGroup.of t ^ k)⁻¹ := by
  induction z using FreeGroup.induction_on with
  | one => simp
  | of p =>
    rcases p with ⟨x, i⟩
    simp only [rsAction_ofAdd_of, rsEval_of]
    have hadd : FreeGroup.of t ^ (i + k) = FreeGroup.of t ^ k * FreeGroup.of t ^ i := by
      rw [add_comm, zpow_add]
    rw [hadd]; group
  | inv_of p =>
    rcases p with ⟨x, i⟩
    rw [_root_.map_inv, _root_.map_inv, _root_.map_inv, rsAction_ofAdd_of, rsEval_of, rsEval_of]
    have hadd : FreeGroup.of t ^ (i + k) = FreeGroup.of t ^ k * FreeGroup.of t ^ i := by
      rw [add_comm, zpow_add]
    rw [hadd]; group
  | mul z₁ z₂ ih₁ ih₂ =>
    rw [_root_.map_mul, _root_.map_mul, _root_.map_mul, ih₁, ih₂]; group

variable [DecidableEq α]

/-- The canonical homomorphism
`FreeGroup α →* FreeGroup ({x // x ≠ t} × ℤ) ⋊[rsAction t] Multiplicative ℤ`
sending `t ↦ (1, 1)` and `x ≠ t ↦ (of (x, 0), 0)`. -/
def rsSemidirectHom (t : α) :
    FreeGroup α →* FreeGroup ({x : α // x ≠ t} × ℤ) ⋊[rsAction t] Multiplicative ℤ :=
  FreeGroup.lift fun a ↦
    if h : a = t then SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ))
    else SemidirectProduct.inl (FreeGroup.of (⟨a, h⟩, (0 : ℤ)))

@[simp]
theorem rsSemidirectHom_of_eq (t : α) :
    rsSemidirectHom t (FreeGroup.of t) = SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) := by
  simp [rsSemidirectHom]

@[simp]
theorem rsSemidirectHom_of_ne {t a : α} (h : a ≠ t) :
    rsSemidirectHom t (FreeGroup.of a) =
      SemidirectProduct.inl (FreeGroup.of (⟨a, h⟩, (0 : ℤ))) := by
  simp [rsSemidirectHom, h]

theorem rsSemidirectHom_right (t : α) (w : FreeGroup α) :
    (rsSemidirectHom t w).right = expSumHom t w := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of a =>
    by_cases h : a = t
    · subst h; simp
    · simp [h]
  | inv_of a =>
    by_cases h : a = t
    · subst h; simp
    · simp [h]
  | mul u v ihu ihv =>
    simp [ihu, ihv]

theorem rsSemidirectHom_rsEval (t : α) (v : FreeGroup ({x : α // x ≠ t} × ℤ)) :
    rsSemidirectHom t (rsEval t v) = SemidirectProduct.inl v := by
  have hinr_zpow : ∀ i : ℤ,
      (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) :
        FreeGroup ({x : α // x ≠ t} × ℤ) ⋊[rsAction t] Multiplicative ℤ) ^ i =
        SemidirectProduct.inr (Multiplicative.ofAdd i) := by
    intro i
    rw [← _root_.map_zpow]
    congr 1
    simp [← ofAdd_zsmul]
  induction v using FreeGroup.induction_on with
  | one => simp
  | of p =>
    rcases p with ⟨x, i⟩
    rw [rsEval_of, _root_.map_mul, _root_.map_mul, _root_.map_inv, _root_.map_zpow,
      rsSemidirectHom_of_eq, rsSemidirectHom_of_ne x.2, hinr_zpow]
    ext
    · simp [rsAction_ofAdd_of]
    · simp
  | inv_of p =>
    rcases p with ⟨x, i⟩
    rw [_root_.map_inv, _root_.map_inv, rsEval_of, _root_.map_mul, _root_.map_mul,
      _root_.map_inv, _root_.map_zpow, rsSemidirectHom_of_eq, rsSemidirectHom_of_ne x.2,
      hinr_zpow]
    ext
    · simp [rsAction_ofAdd_of]
    · simp
  | mul u v ihu ihv =>
    simp [ihu, ihv]

omit [DecidableEq α] in
theorem rsEval_injective (t : α) : Function.Injective (rsEval t) := by
  classical
  intro u v huv
  have h := congrArg (fun g ↦ (rsSemidirectHom t g).left) huv
  simpa [rsSemidirectHom_rsEval] using h

theorem rsEval_rsSemidirectHom_left (t : α) (w : FreeGroup α) :
    rsEval t (rsSemidirectHom t w).left * FreeGroup.of t ^ expSum t w = w := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of a =>
    by_cases h : a = t
    · subst h; simp
    · simp [h]
  | inv_of a =>
    by_cases h : a = t
    · subst h; simp
    · simp [h]
  | mul u v ihu ihv =>
    have hleft : (rsSemidirectHom t (u * v)).left =
        (rsSemidirectHom t u).left *
          rsAction t (rsSemidirectHom t u).right (rsSemidirectHom t v).left := by
      rw [_root_.map_mul, SemidirectProduct.mul_left]
    have hright : (rsSemidirectHom t u).right = Multiplicative.ofAdd (expSum t u) := by
      rw [rsSemidirectHom_right, ← toAdd_expSumHom]; rfl
    rw [hleft, _root_.map_mul, hright, rsEval_rsAction, expSum_mul, zpow_add]
    calc
      rsEval t (rsSemidirectHom t u).left *
          (FreeGroup.of t ^ expSum t u * rsEval t (rsSemidirectHom t v).left *
            (FreeGroup.of t ^ expSum t u)⁻¹) *
          (FreeGroup.of t ^ expSum t u * FreeGroup.of t ^ expSum t v)
          = (rsEval t (rsSemidirectHom t u).left * FreeGroup.of t ^ expSum t u) *
              (rsEval t (rsSemidirectHom t v).left * FreeGroup.of t ^ expSum t v) := by group
      _ = u * v := by rw [ihu, ihv]

/-- Rewriting a word in `ker(expSumHom t)` to `FreeGroup ({x // x ≠ t} × ℤ)`. -/
def rsRewrite (t : α) (w : FreeGroup α) : FreeGroup ({x : α // x ≠ t} × ℤ) :=
  (rsSemidirectHom t w).left

theorem rsEval_rsRewrite_of_expSum_eq_zero (t : α) {w : FreeGroup α} (hw : expSum t w = 0) :
    rsEval t (rsRewrite t w) = w := by
  have h := rsEval_rsSemidirectHom_left t w
  simpa [rsRewrite, hw] using h

theorem rsRewrite_mul_of_expSum_eq_zero (t : α) {u v : FreeGroup α} (hu : expSum t u = 0) :
    rsRewrite t (u * v) = rsRewrite t u * rsRewrite t v := by
  have hright : (rsSemidirectHom t u).right = 1 := by
    rw [rsSemidirectHom_right]
    exact (expSumHom_eq_one_iff t u).mpr hu
  simp [rsRewrite, hright]

theorem rsRewrite_pow_of_expSum_eq_zero (t : α) {u : FreeGroup α} (hu : expSum t u = 0)
    (n : ℕ) : rsRewrite t (u ^ n) = rsRewrite t u ^ n := by
  induction n with
  | zero => simp [rsRewrite]
  | succ n ih =>
    rw [pow_succ, pow_succ, rsRewrite_mul_of_expSum_eq_zero t (by simp [hu]), ih]

theorem rsRewrite_conj_t_zpow (t : α) (k : ℤ) {w : FreeGroup α} (hw : expSum t w = 0) :
    rsRewrite t (FreeGroup.of t ^ k * w * (FreeGroup.of t ^ k)⁻¹) =
      rsAction t (Multiplicative.ofAdd k) (rsRewrite t w) := by
  apply rsEval_injective t
  have h0 : expSum t (FreeGroup.of t ^ k * w * (FreeGroup.of t ^ k)⁻¹) = 0 := by
    rw [expSum_conj, hw]
  rw [rsEval_rsRewrite_of_expSum_eq_zero t h0, rsEval_rsAction,
    rsEval_rsRewrite_of_expSum_eq_zero t hw]

theorem not_isProperPower_rsRewrite (t : α) {w : FreeGroup α}
    (hw0 : expSum t w = 0) (hnp : ¬ Group.IsProperPower w) :
    ¬ Group.IsProperPower (rsRewrite t w) := by
  intro hpp
  rw [Group.isProperPower_iff] at hpp
  obtain ⟨u, d, hd, hu⟩ := hpp
  apply hnp
  rw [Group.isProperPower_iff]
  refine ⟨rsEval t u, d, hd, ?_⟩
  rw [← map_pow, ← hu, rsEval_rsRewrite_of_expSum_eq_zero t hw0]

/-- Word-level Reidemeister–Schreier rewriting tracking running `t`-exponent `c : ℤ`. -/
def rsRewriteList (t : α) : ℤ → List (α × Bool) → List (({x : α // x ≠ t} × ℤ) × Bool)
  | _, [] => []
  | c, (a, b) :: L =>
      if h : a = t then
        rsRewriteList t (c + if b then 1 else -1) L
      else
        ((⟨a, h⟩, c), b) :: rsRewriteList t c L

@[simp]
theorem rsRewriteList_nil (t : α) (c : ℤ) : rsRewriteList t c [] = [] := rfl

theorem rsRewriteList_append (t : α) (c : ℤ) (L₁ L₂ : List (α × Bool)) :
    rsRewriteList t c (L₁ ++ L₂) =
      rsRewriteList t c L₁ ++ rsRewriteList t (c + listExpSum t L₁) L₂ := by
  induction L₁ generalizing c with
  | nil => simp
  | cons p L₁ ih =>
    rcases p with ⟨a, b⟩
    by_cases h : a = t
    · subst h
      simp only [List.cons_append, rsRewriteList, ↓reduceDIte, listExpSum_cons, ↓reduceIte]
      rw [ih, add_assoc]
    · simp only [List.cons_append, rsRewriteList, h, ↓reduceDIte, listExpSum_cons, ↓reduceIte,
        zero_add]
      rw [ih]

theorem length_rsRewriteList (t : α) (c : ℤ) (L : List (α × Bool)) :
    (rsRewriteList t c L).length = (L.filter fun p ↦ decide (p.1 ≠ t)).length := by
  induction L generalizing c with
  | nil => simp
  | cons p L ih =>
    rcases p with ⟨a, b⟩
    by_cases h : a = t <;> simp [rsRewriteList, h, ih]

theorem length_rsRewriteList_le (t : α) (c : ℤ) (L : List (α × Bool)) :
    (rsRewriteList t c L).length ≤ L.length := by
  rw [length_rsRewriteList]
  exact List.length_filter_le _ _

theorem length_rsRewriteList_lt_of_mem (t : α) (c : ℤ) {L : List (α × Bool)}
    (ht : t ∈ L.map Prod.fst) :
    (rsRewriteList t c L).length < L.length := by
  induction L generalizing c with
  | nil => simp at ht
  | cons p L ih =>
    rcases p with ⟨a, b⟩
    by_cases h : a = t
    · simp only [rsRewriteList, h, ↓reduceDIte, List.length_cons]
      exact Nat.lt_succ_of_le (length_rsRewriteList_le t _ L)
    · simp only [List.map_cons, List.mem_cons] at ht
      have ht' : t ∈ L.map Prod.fst := ht.resolve_left (Ne.symm h)
      simp only [rsRewriteList, h, ↓reduceDIte, List.length_cons]
      exact Nat.succ_lt_succ (ih c ht')

theorem rsSemidirectHom_mk_eq (t : α) (c : ℤ) (L : List (α × Bool)) :
    rsAction t (Multiplicative.ofAdd c) (rsSemidirectHom t (FreeGroup.mk L)).left =
      FreeGroup.mk (rsRewriteList t c L) := by
  induction L generalizing c with
  | nil =>
    change rsAction t (Multiplicative.ofAdd c) (rsSemidirectHom t 1).left = 1
    simp
  | cons p L ih =>
    rcases p with ⟨a, b⟩
    rw [mk_cons_eq]
    have hmul : (rsSemidirectHom t
        ((if b then FreeGroup.of a else (FreeGroup.of a)⁻¹) * FreeGroup.mk L)).left =
        (rsSemidirectHom t (if b then FreeGroup.of a else (FreeGroup.of a)⁻¹)).left *
          rsAction t (rsSemidirectHom t (if b then FreeGroup.of a else (FreeGroup.of a)⁻¹)).right
            (rsSemidirectHom t (FreeGroup.mk L)).left := by
      rw [MonoidHom.map_mul, SemidirectProduct.mul_left]
    rw [hmul]
    by_cases h : a = t
    · subst h
      simp only [rsRewriteList, ↓reduceDIte]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [_root_.map_inv, rsSemidirectHom_of_eq]
        simp only [SemidirectProduct.inv_left, SemidirectProduct.right_inr,
          SemidirectProduct.left_inr, inv_one, SemidirectProduct.inv_right]
        rw [_root_.map_one, one_mul]
        have hcomp : rsAction a (Multiplicative.ofAdd c)
            (rsAction a (Multiplicative.ofAdd (1 : ℤ))⁻¹
              (rsSemidirectHom a (FreeGroup.mk L)).left) =
            rsAction a (Multiplicative.ofAdd (c + -1))
              (rsSemidirectHom a (FreeGroup.mk L)).left := by
          rw [← MulAut.mul_apply, ← _root_.map_mul]
          congr 2
        rw [hcomp, ih]
      · simp only [↓reduceIte, rsSemidirectHom_of_eq, SemidirectProduct.left_inr,
          SemidirectProduct.right_inr, one_mul]
        have hcomp : rsAction a (Multiplicative.ofAdd c)
            (rsAction a (Multiplicative.ofAdd (1 : ℤ))
              (rsSemidirectHom a (FreeGroup.mk L)).left) =
            rsAction a (Multiplicative.ofAdd (c + 1))
              (rsSemidirectHom a (FreeGroup.mk L)).left := by
          rw [← MulAut.mul_apply, ← _root_.map_mul]
          congr 2
        rw [hcomp, ih]
    · simp only [rsRewriteList, h, ↓reduceDIte]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [_root_.map_inv, rsSemidirectHom_of_ne h]
        simp only [SemidirectProduct.inv_left, SemidirectProduct.right_inl, inv_one,
          SemidirectProduct.left_inl, SemidirectProduct.inv_right]
        rw [_root_.map_one, MulAut.one_apply, MulAut.one_apply,
          _root_.map_mul, _root_.map_inv, rsAction_ofAdd_of, zero_add, ih]
        rfl
      · simp only [↓reduceIte, rsSemidirectHom_of_ne h, SemidirectProduct.left_inl,
          SemidirectProduct.right_inl]
        rw [_root_.map_one, MulAut.one_apply, _root_.map_mul, rsAction_ofAdd_of, zero_add, ih]
        rfl

theorem rsRewrite_mk (t : α) (L : List (α × Bool)) :
    rsRewrite t (FreeGroup.mk L) = FreeGroup.mk (rsRewriteList t 0 L) := by
  have h := rsSemidirectHom_mk_eq t 0 L
  have h0 : Multiplicative.ofAdd (0 : ℤ) = 1 := rfl
  rw [h0, _root_.map_one, MulAut.one_apply] at h
  exact h

theorem rsRewrite_eq_mk_rsRewriteList (t : α) (w : FreeGroup α) :
    rsRewrite t w = FreeGroup.mk (rsRewriteList t 0 w.toWord) := by
  rw [← rsRewrite_mk, FreeGroup.mk_toWord]

/-- Auxiliary lemma: in a freely reduced list of `t`-letters alone, all signs agree, so a nonempty
list has nonzero `t`-exponent sum. -/
private lemma listExpSum_ne_zero_of_all_eq {t : α} {M : List (α × Bool)}
    (hred : FreeGroup.IsReduced M) (hall : ∀ p ∈ M, p.1 = t) (hne : M ≠ []) :
    listExpSum t M ≠ 0 := by
  cases M with
  | nil => exact (hne rfl).elim
  | cons p M' =>
    rcases p with ⟨a, b⟩
    have ha : a = t := hall (a, b) (List.mem_cons_self ..)
    subst ha
    have hsame : ∀ q ∈ M', q = (a, b) := by
      clear hne
      induction M' generalizing b with
      | nil => intro q hq; simp at hq
      | cons q M'' ih =>
        rcases q with ⟨a', b'⟩
        have ha' : a' = a := hall (a', b') (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        subst ha'
        rw [FreeGroup.IsReduced, List.isChain_cons_cons] at hred
        have hb' : b' = b := (hred.1 rfl).symm
        subst hb'
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr'
        · rfl
        · exact ih b' hred.2 (fun z hz ↦ hall z (List.mem_cons_of_mem _ hz)) r hr'
    have hsum : listExpSum a ((a, b) :: M') =
        (1 + (M'.length : ℤ)) * (if b then 1 else -1) := by
      clear hred hne
      induction M' with
      | nil => simp
      | cons q M'' ih =>
        have hq : q = (a, b) := hsame q (List.mem_cons_self ..)
        subst hq
        have ih' := ih (fun z hz ↦ by
          rcases List.mem_cons.mp hz with rfl | hz'
          · rfl
          · exact hall z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz')))
          (fun z hz ↦ hsame z (List.mem_cons_of_mem _ hz))
        simp only [listExpSum_cons, ↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one]
          at ih' ⊢
        linarith
    rw [hsum]
    cases b
    · simp; omega
    · simp; omega

private lemma mem_takeWhile_pred {β : Type*} {p : β → Bool} {L : List β} {x : β}
    (hx : x ∈ L.takeWhile p) : p x = true := by
  induction L with
  | nil => simp at hx
  | cons a L ih =>
    simp only [List.takeWhile_cons] at hx
    cases hp : p a
    · simp [hp] at hx
    · simp only [hp, ↓reduceIte, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact hp
      · exact ih hx'

private lemma head_dropWhile_eq_false {β : Type*} {p : β → Bool} {L : List β} {a : β} {R : List β}
    (h : L.dropWhile p = a :: R) : p a = false := by
  induction L with
  | nil => simp at h
  | cons x L ih =>
    simp only [List.dropWhile_cons] at h
    cases hp : p x
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, List.cons.injEq] at h
      rw [← h.1]; exact hp
    · simp only [hp, ↓reduceIte] at h
      exact ih h

/-- If `L` is freely reduced (`FreeGroup.IsReduced L`), then `rsRewriteList t c L` is freely
reduced. -/
theorem isReduced_rsRewriteList (t : α) (c : ℤ) {L : List (α × Bool)}
    (hred : FreeGroup.IsReduced L) :
    FreeGroup.IsReduced (rsRewriteList t c L) := by
  induction hlen : L.length using Nat.strong_induction_on generalizing L c with
  | ind n ih =>
    cases L with
    | nil => simp [FreeGroup.IsReduced]
    | cons p L' =>
      rcases p with ⟨a, b⟩
      by_cases hat : a = t
      · subst hat
        simp only [rsRewriteList, ↓reduceDIte]
        exact ih L'.length (by simp [← hlen]) (c + if b then 1 else -1)
          (List.IsChain.tail hred) rfl
      · simp only [rsRewriteList, hat, ↓reduceDIte]
        let M := L'.takeWhile (fun q ↦ decide (q.1 = t))
        let R := L'.dropWhile (fun q ↦ decide (q.1 = t))
        have hL' : L' = M ++ R := (List.takeWhile_append_dropWhile ..).symm
        have hM_all : ∀ q ∈ M, q.1 = t := fun q hq ↦
          of_decide_eq_true (mem_takeWhile_pred (p := fun q : α × Bool ↦ decide (q.1 = t)) hq)
        have hM_rw : rsRewriteList t c M = [] := by
          have haux : ∀ (K : List (α × Bool)) (d : ℤ),
              (∀ q ∈ K, q.1 = t) → rsRewriteList t d K = [] := by
            intro K
            induction K with
            | nil => intro _ _; rfl
            | cons q K' ihK =>
              intro d hK
              have hqt : q.1 = t := hK q (List.mem_cons_self ..)
              rcases q with ⟨qa, qb⟩
              dsimp at hqt; subst hqt
              simp only [rsRewriteList, ↓reduceDIte]
              exact ihK _ (fun z hz ↦ hK z (List.mem_cons_of_mem _ hz))
          exact haux M c hM_all
        have hR_rw : rsRewriteList t c L' = rsRewriteList t (c + listExpSum t M) R := by
          rw [hL', rsRewriteList_append, hM_rw, List.nil_append]
        rw [hR_rw]
        have hR_red : FreeGroup.IsReduced R := by
          have hL'_red : FreeGroup.IsReduced L' := List.IsChain.tail hred
          rw [hL'] at hL'_red
          exact (List.isChain_append.mp hL'_red).2.1
        have hR_ih : FreeGroup.IsReduced (rsRewriteList t (c + listExpSum t M) R) := by
          have hR_len : R.length < n := by
            rw [← hlen, List.length_cons]
            have : R.length ≤ L'.length := by rw [hL', List.length_append]; omega
            omega
          exact ih R.length hR_len (c + listExpSum t M) hR_red rfl
        cases hR : R with
        | nil => simp [FreeGroup.IsReduced]
        | cons q R' =>
          rcases q with ⟨qa, qb⟩
          have hqat : qa ≠ t :=
            of_decide_eq_false
              (head_dropWhile_eq_false (p := fun q : α × Bool ↦ decide (q.1 = t)) hR)
          rw [hR] at hR_ih
          simp only [rsRewriteList, hqat, ↓reduceDIte] at hR_ih ⊢
          rw [FreeGroup.IsReduced, List.isChain_cons_cons]
          refine ⟨?_, hR_ih⟩
          intro heq
          have hxa : a = qa := congrArg (fun p ↦ p.1.1) heq
          have hci : c = c + listExpSum t M := congrArg Prod.snd heq
          have hM0 : listExpSum t M = 0 := by linarith
          by_cases hMnil : M = []
          · rw [hMnil, List.nil_append, hR] at hL'
            rw [hL', FreeGroup.IsReduced, List.isChain_cons_cons] at hred
            exact hred.1 hxa
          · have hMred : FreeGroup.IsReduced M := by
              have hL'_red : FreeGroup.IsReduced L' := List.IsChain.tail hred
              rw [hL'] at hL'_red
              exact (List.isChain_append.mp hL'_red).1
            exact (listExpSum_ne_zero_of_all_eq hMred hM_all hMnil hM0).elim

/-- If `w : FreeGroup α` is cyclically reduced with `expSum t w = 0`, then
`rsRewriteList t 0 w.toWord` is cyclically reduced. -/
theorem isCyclicallyReduced_rsRewriteList (t : α) {w : FreeGroup α}
    (hcr : FreeGroup.IsCyclicallyReduced w.toWord) (hw0 : expSum t w = 0) :
    FreeGroup.IsCyclicallyReduced (rsRewriteList t 0 w.toWord) := by
  have hred_w : FreeGroup.IsReduced w.toWord := hcr.1
  have hred : FreeGroup.IsReduced (rsRewriteList t 0 w.toWord) :=
    isReduced_rsRewriteList t 0 hred_w
  refine ⟨hred, ?_⟩
  have hww_red : FreeGroup.IsReduced (w.toWord ++ w.toWord) := by
    rw [FreeGroup.IsReduced, List.isChain_append]
    exact ⟨hred_w, hred_w, hcr.2⟩
  have hrr_red := isReduced_rsRewriteList t 0 hww_red
  have hsum0 : listExpSum t w.toWord = 0 := by
    rw [← expSum_eq_listExpSum_toWord]; exact hw0
  rw [rsRewriteList_append, hsum0, add_zero, FreeGroup.IsReduced, List.isChain_append] at hrr_red
  exact hrr_red.2.2

theorem toWord_rsRewrite_of_isCyclicallyReduced (t : α) {w : FreeGroup α}
    (hcr : FreeGroup.IsCyclicallyReduced w.toWord) (hw0 : expSum t w = 0) :
    (rsRewrite t w).toWord = rsRewriteList t 0 w.toWord := by
  rw [rsRewrite_eq_mk_rsRewriteList, FreeGroup.toWord_mk]
  exact (isCyclicallyReduced_rsRewriteList t hcr hw0).1.reduce_eq

theorem toWord_rsRewrite_length_lt (t : α) {w : FreeGroup α}
    (hcr : FreeGroup.IsCyclicallyReduced w.toWord) (hw0 : expSum t w = 0)
    (ht : t ∈ w.toWord.map Prod.fst) :
    (rsRewrite t w).toWord.length < w.toWord.length := by
  rw [toWord_rsRewrite_of_isCyclicallyReduced t hcr hw0]
  exact length_rsRewriteList_lt_of_mem t 0 ht

/-- If `w` is cyclically reduced, `expSum t w = 0`, and `t` occurs in `w.toWord`, then
`rsRewriteList t 0 w.toWord` contains a letter whose `ℤ`-index is nonzero. -/
theorem exists_snd_ne_zero_of_mem_rsRewriteList (t : α) {w : FreeGroup α}
    (hcr : FreeGroup.IsCyclicallyReduced w.toWord) (hw0 : expSum t w = 0)
    (ht : t ∈ w.toWord.map Prod.fst) :
    ∃ p ∈ rsRewriteList t 0 w.toWord, p.1.2 ≠ 0 := by
  have hex : ∃ p ∈ w.toWord, p.1 = t := by
    simpa [List.mem_map] using ht
  let P := w.toWord.takeWhile (fun q ↦ decide (q.1 ≠ t))
  let S := w.toWord.dropWhile (fun q ↦ decide (q.1 ≠ t))
  have hsplit : w.toWord = P ++ S := (List.takeWhile_append_dropWhile ..).symm
  have hP_no_t : ∀ q ∈ P, q.1 ≠ t := fun q hq ↦
    of_decide_eq_true (mem_takeWhile_pred (p := fun q : α × Bool ↦ decide (q.1 ≠ t)) hq)
  have hSne : S ≠ [] := by
    intro hS0
    rw [hS0, List.append_nil] at hsplit
    obtain ⟨p, hp, hpt⟩ := hex
    rw [hsplit] at hp
    exact hP_no_t p hp hpt
  have hP_sum : listExpSum t P = 0 := by
    have haux : ∀ L : List (α × Bool), (∀ q ∈ L, q.1 ≠ t) → listExpSum t L = 0 := by
      intro L hL
      induction L with
      | nil => rfl
      | cons q L' ih =>
        rcases q with ⟨qa, qb⟩
        have hqt : qa ≠ t := hL (qa, qb) (List.mem_cons_self ..)
        simp [hqt, ih (fun z hz ↦ hL z (List.mem_cons_of_mem _ hz))]
    exact haux P hP_no_t
  let M := S.takeWhile (fun q ↦ decide (q.1 = t))
  let R := S.dropWhile (fun q ↦ decide (q.1 = t))
  have hSsplit : S = M ++ R := (List.takeWhile_append_dropWhile ..).symm
  have hMne : M ≠ [] := by
    cases hS : S with
    | nil => exact (hSne hS).elim
    | cons q S' =>
      have hqt : q.1 = t := by
        have hnot := of_decide_eq_false
          (head_dropWhile_eq_false (p := fun q : α × Bool ↦ decide (q.1 ≠ t)) hS)
        exact not_not.mp hnot
      simp [M, hS, hqt]
  have hM_all : ∀ q ∈ M, q.1 = t := fun q hq ↦
    of_decide_eq_true (mem_takeWhile_pred (p := fun q : α × Bool ↦ decide (q.1 = t)) hq)
  have hM_red : FreeGroup.IsReduced M := by
    have hred_w : FreeGroup.IsReduced w.toWord := hcr.1
    rw [hsplit, hSsplit] at hred_w
    exact (List.isChain_append.mp (List.isChain_append.mp hred_w).2.1).1
  have hM_sum_ne : listExpSum t M ≠ 0 :=
    listExpSum_ne_zero_of_all_eq hM_red hM_all hMne
  have hRne : R ≠ [] := by
    intro hR0
    have hsum0 : listExpSum t w.toWord = 0 := by
      rw [← expSum_eq_listExpSum_toWord]; exact hw0
    rw [hsplit, hSsplit, hR0, List.append_nil, listExpSum_append, hP_sum, zero_add] at hsum0
    exact hM_sum_ne hsum0
  cases hR : R with
  | nil => exact (hRne hR).elim
  | cons q R' =>
    rcases q with ⟨qa, qb⟩
    have hqat : qa ≠ t :=
      of_decide_eq_false
        (head_dropWhile_eq_false (p := fun q : α × Bool ↦ decide (q.1 = t)) hR)
    refine ⟨((⟨qa, hqat⟩, listExpSum t M), qb), ?_, hM_sum_ne⟩
    rw [hsplit, hSsplit, hR, rsRewriteList_append, rsRewriteList_append, hP_sum, zero_add,
      zero_add]
    apply List.mem_append_right
    apply List.mem_append_right
    simp [rsRewriteList, hqat]

/-- Every letter appearing in `rsRewriteList t c L` has first coordinate occurring in `L`. -/
theorem mem_map_fst_of_mem_rsRewriteList (t : α) (c : ℤ) (L : List (α × Bool))
    {p : ({x : α // x ≠ t} × ℤ) × Bool} (hp : p ∈ rsRewriteList t c L) :
    p.1.1.1 ∈ L.map Prod.fst := by
  induction L generalizing c with
  | nil => simp at hp
  | cons q L ih =>
    rcases q with ⟨a, b⟩
    by_cases h : a = t
    · simp only [rsRewriteList, h, ↓reduceDIte] at hp
      exact List.mem_cons_of_mem _ (ih _ hp)
    · simp only [rsRewriteList, h, ↓reduceDIte, List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih _ hp')

/-- Every non-`t` generator occurring in `L` occurs in `rsRewriteList t c L`. -/
theorem exists_mem_rsRewriteList_of_mem_map_fst (t : α) (c : ℤ) (L : List (α × Bool))
    {a : α} (ha : a ∈ L.map Prod.fst) (hat : a ≠ t) :
    ∃ (i : ℤ) (b : Bool), ((⟨a, hat⟩, i), b) ∈ rsRewriteList t c L := by
  induction L generalizing c with
  | nil => simp at ha
  | cons q L ih =>
    rcases q with ⟨qa, qb⟩
    simp only [List.map_cons, List.mem_cons] at ha
    by_cases h : qa = t
    · simp only [rsRewriteList, h, ↓reduceDIte]
      have ha' : a ∈ L.map Prod.fst := ha.resolve_left (by rintro rfl; exact hat h)
      exact ih _ ha'
    · simp only [rsRewriteList, h, ↓reduceDIte]
      rcases ha with rfl | ha'
      · exact ⟨c, qb, List.mem_cons_self ..⟩
      · obtain ⟨i, b, hi⟩ := ih c ha'
        exact ⟨i, b, List.mem_cons_of_mem _ hi⟩

end ReidemeisterSchreier

section MagnusSubst

variable {α : Type*} [DecidableEq α]

/-- The free-group automorphism `x ↦ x * y^(-β)`, fixing all other generators (for `x ≠ y`). -/
def magnusShear {x y : α} (hxy : x ≠ y) (β : ℤ) : FreeGroup α ≃* FreeGroup α :=
  MonoidHom.toMulEquiv
    (FreeGroup.lift fun a ↦ if a = x then FreeGroup.of x * FreeGroup.of y ^ (-β)
                            else FreeGroup.of a)
    (FreeGroup.lift fun a ↦ if a = x then FreeGroup.of x * FreeGroup.of y ^ β
                            else FreeGroup.of a)
    (by
      apply FreeGroup.ext_hom
      intro a
      by_cases h : a = x
      · subst h
        simp [Ne.symm hxy, _root_.map_zpow]
      · simp [h])
    (by
      apply FreeGroup.ext_hom
      intro a
      by_cases h : a = x
      · subst h
        simp [Ne.symm hxy, _root_.map_zpow]
      · simp [h])

/-- The power-substitution endomorphism `y ↦ y^m` (for `m : ℕ`), fixing all other generators. -/
def powerSubst (y : α) (m : ℕ) : FreeGroup α →* FreeGroup α :=
  FreeGroup.lift fun a ↦ if a = y then FreeGroup.of y ^ m else FreeGroup.of a

@[simp]
theorem powerSubst_of_eq (y : α) (m : ℕ) :
    powerSubst y m (FreeGroup.of y) = FreeGroup.of y ^ m := by
  simp [powerSubst]

@[simp]
theorem powerSubst_of_ne {y a : α} (h : a ≠ y) (m : ℕ) :
    powerSubst y m (FreeGroup.of a) = FreeGroup.of a := by
  simp [powerSubst, h]

/-- Magnus's Case 2 substitution `x ↦ x * y^(-β)`, `y ↦ y^m`, `z ↦ z`, which satisfies
`expSum y (magnusSubst' x y m β w) = m * expSum y w - β * expSum x w`. -/
def magnusSubst' (x y : α) (m : ℕ) (β : ℤ) : FreeGroup α →* FreeGroup α :=
  FreeGroup.lift fun a ↦
    if a = x then FreeGroup.of x * FreeGroup.of y ^ (-β)
    else if a = y then FreeGroup.of y ^ m
    else FreeGroup.of a

@[simp]
theorem magnusSubst'_of_x (x y : α) (m : ℕ) (β : ℤ) :
    magnusSubst' x y m β (FreeGroup.of x) = FreeGroup.of x * FreeGroup.of y ^ (-β) := by
  simp [magnusSubst']

@[simp]
theorem magnusSubst'_of_y {x y : α} (hxy : x ≠ y) (m : ℕ) (β : ℤ) :
    magnusSubst' x y m β (FreeGroup.of y) = FreeGroup.of y ^ m := by
  simp [magnusSubst', Ne.symm hxy]

@[simp]
theorem magnusSubst'_of_other {x y z : α} (hzx : z ≠ x) (hzy : z ≠ y) (m : ℕ) (β : ℤ) :
    magnusSubst' x y m β (FreeGroup.of z) = FreeGroup.of z := by
  simp [magnusSubst', hzx, hzy]

theorem magnusSubst'_eq_comp {x y : α} (hxy : x ≠ y) (m : ℕ) (β : ℤ) :
    magnusSubst' x y m β = (magnusShear hxy β).toMonoidHom.comp (powerSubst y m) := by
  apply FreeGroup.ext_hom
  intro a
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  by_cases hax : a = x
  · subst hax
    simp [magnusSubst', magnusShear, powerSubst, hxy]
  · by_cases hay : a = y
    · subst hay
      simp [magnusSubst', magnusShear, powerSubst, Ne.symm hxy, _root_.map_pow]
    · simp [magnusSubst', magnusShear, powerSubst, hax, hay]

theorem expSum_magnusSubst' {x y : α} (hxy : x ≠ y) (m : ℕ) (β : ℤ) (w : FreeGroup α) :
    expSum y (magnusSubst' x y m β w) = (m : ℤ) * expSum y w - β * expSum x w := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of a =>
    by_cases hax : a = x
    · subst hax; simp [hxy]
    · by_cases hay : a = y
      · subst hay; rw [magnusSubst'_of_y hxy]; simp [hax]
      · simp [hax, hay]
  | inv_of a =>
    by_cases hax : a = x
    · subst hax; simp [hxy]
    · by_cases hay : a = y
      · subst hay; rw [_root_.map_inv, magnusSubst'_of_y hxy]; simp [hax]
      · simp [hax, hay]
  | mul u v ihu ihv =>
    rw [_root_.map_mul, expSum_mul, expSum_mul, expSum_mul, ihu, ihv]
    ring

theorem expSum_magnusSubst'_eq_zero {x y : α} (hxy : x ≠ y) {w : FreeGroup α}
    {m : ℕ} (hm : (m : ℤ) = expSum x w) :
    expSum y (magnusSubst' x y m (expSum y w) w) = 0 := by
  rw [expSum_magnusSubst' hxy, hm]
  ring

/-- Expanding each `(y, b)` in a word list into `m` copies of `(y, b)`. -/
def expandY (y : α) (m : ℕ) : List (α × Bool) → List (α × Bool)
  | [] => []
  | (a, b) :: L =>
      (if a = y then List.replicate m (y, b) else [(a, b)]) ++ expandY y m L

@[simp]
theorem expandY_nil (y : α) (m : ℕ) : expandY y m [] = [] := rfl

@[simp]
theorem expandY_cons_eq (y : α) (m : ℕ) (b : Bool) (L : List (α × Bool)) :
    expandY y m ((y, b) :: L) = List.replicate m (y, b) ++ expandY y m L := by
  simp [expandY]

@[simp]
theorem expandY_cons_ne {y a : α} (h : a ≠ y) (m : ℕ) (b : Bool) (L : List (α × Bool)) :
    expandY y m ((a, b) :: L) = (a, b) :: expandY y m L := by
  simp [expandY, h]

@[simp]
theorem expandY_append (y : α) (m : ℕ) (L₁ L₂ : List (α × Bool)) :
    expandY y m (L₁ ++ L₂) = expandY y m L₁ ++ expandY y m L₂ := by
  induction L₁ with
  | nil => simp
  | cons p L₁ ih =>
    rcases p with ⟨a, b⟩
    simp [expandY, ih, List.append_assoc]

omit [DecidableEq α] in
private lemma mk_append_eq (L₁ L₂ : List (α × Bool)) :
    FreeGroup.mk (L₁ ++ L₂) = FreeGroup.mk L₁ * FreeGroup.mk L₂ :=
  rfl

omit [DecidableEq α] in
private lemma mk_replicate_eq (a : α) (b : Bool) (k : ℕ) :
    FreeGroup.mk (List.replicate k (a, b)) =
      (if b then FreeGroup.of a else (FreeGroup.of a)⁻¹) ^ k := by
  induction k with
  | zero => rfl
  | succ k ihk =>
    rw [List.replicate_succ, pow_succ', mk_cons_eq, ihk]

omit [DecidableEq α] in
private lemma mk_flatten_replicate_eq (L : List (α × Bool)) (d : ℕ) :
    FreeGroup.mk (List.replicate d L).flatten = FreeGroup.mk L ^ d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [List.replicate_succ, List.flatten_cons, mk_append_eq, ih, pow_succ']

omit [DecidableEq α] in
private lemma mk_singleton_false (a : α) :
    FreeGroup.mk [(a, false)] = (FreeGroup.of a)⁻¹ := rfl

omit [DecidableEq α] in
private lemma mk_singleton_true (a : α) :
    FreeGroup.mk [(a, true)] = FreeGroup.of a := rfl

theorem mk_expandY (y : α) (m : ℕ) (L : List (α × Bool)) :
    FreeGroup.mk (expandY y m L) = powerSubst y m (FreeGroup.mk L) := by
  induction L with
  | nil =>
    change FreeGroup.mk ([] : List (α × Bool)) = powerSubst y m 1
    rw [_root_.map_one]; rfl
  | cons p L ih =>
    rcases p with ⟨a, b⟩
    rw [expandY, mk_append_eq, ih, mk_cons_eq, _root_.map_mul]
    congr 1
    by_cases h : a = y
    · subst h
      simp only [↓reduceIte, mk_replicate_eq]
      cases b <;> simp [powerSubst, inv_pow]
    · simp only [h, ↓reduceIte]
      cases b
      · rw [mk_singleton_false]
        simp [powerSubst, h]
      · rw [mk_singleton_true]
        simp [powerSubst, h]

/-- Expanding `(y, b) ↦ m` copies (`m ≥ 1`) preserves reducedness. -/
theorem isReduced_expandY (y : α) {m : ℕ} (hm : 1 ≤ m) {L : List (α × Bool)}
    (hred : FreeGroup.IsReduced L) : FreeGroup.IsReduced (expandY y m L) := by
  induction L with
  | nil => simp [FreeGroup.IsReduced]
  | cons p L ih =>
    rcases p with ⟨a, b⟩
    simp only [expandY]
    have hhead_rep : FreeGroup.IsReduced (if a = y then List.replicate m (y, b) else [(a, b)]) := by
      split_ifs with h
      · exact List.isChain_replicate_of_rel m (fun _ ↦ rfl)
      · simp [FreeGroup.IsReduced]
    rw [FreeGroup.IsReduced, List.isChain_append]
    refine ⟨hhead_rep, ih (List.IsChain.tail hred), fun u hu v hv ↦ ?_⟩
    have hu_eq : u = (a, b) := by
      split_ifs at hu with h
      · subst h
        have hne : List.replicate m (a, b) ≠ [] := by simp; omega
        rw [List.getLast?_eq_some_getLast hne, Option.mem_some_iff] at hu
        exact hu ▸ List.eq_of_mem_replicate (List.getLast_mem hne)
      · simp at hu; exact hu.symm
    subst hu_eq
    cases L with
    | nil => simp at hv
    | cons q L' =>
      rcases q with ⟨qa, qb⟩
      have hv_eq : v = (qa, qb) := by
        simp only [expandY] at hv
        split_ifs at hv with hq
        · subst hq
          have hne : List.replicate m (qa, qb) ≠ [] := by simp; omega
          rw [List.head?_append_of_ne_nil _ hne, List.head?_eq_some_head hne,
            Option.mem_some_iff] at hv
          exact hv ▸ List.eq_of_mem_replicate (List.head_mem hne)
        · simp at hv; exact hv.symm
      subst hv_eq; exact (List.isChain_cons_cons.mp hred).1

/-- Expanding `(y, b) ↦ m` copies (`m ≥ 1`) preserves cyclic reducedness. -/
theorem isCyclicallyReduced_expandY (y : α) {m : ℕ} (hm : 1 ≤ m) {L : List (α × Bool)}
    (hcr : FreeGroup.IsCyclicallyReduced L) : FreeGroup.IsCyclicallyReduced (expandY y m L) := by
  refine ⟨isReduced_expandY y hm hcr.1, ?_⟩
  have hexp_red := isReduced_expandY y hm
    (show FreeGroup.IsReduced (L ++ L) by
      rw [FreeGroup.IsReduced, List.isChain_append]; exact ⟨hcr.1, hcr.1, hcr.2⟩)
  rw [expandY_append, FreeGroup.IsReduced, List.isChain_append] at hexp_red
  exact hexp_red.2.2

theorem expandY_injective (y : α) {m : ℕ} (hm : 1 ≤ m) : Function.Injective (expandY y m) := by
  intro L₁ L₂ heq
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => rfl
    | cons q L₂ =>
      rcases q with ⟨qa, qb⟩
      by_cases hq : qa = y
      · subst hq; rw [expandY_nil, expandY_cons_eq] at heq
        have := congrArg List.length heq
        simp only [List.length_nil, List.length_append, List.length_replicate] at this; omega
      · rw [expandY_nil, expandY_cons_ne hq] at heq; cases heq
  | cons p L₁ ih =>
    rcases p with ⟨a, b⟩
    cases L₂ with
    | nil =>
      by_cases ha : a = y
      · subst ha; rw [expandY_cons_eq, expandY_nil] at heq
        have := congrArg List.length heq
        simp only [List.length_nil, List.length_append, List.length_replicate] at this; omega
      · rw [expandY_cons_ne ha, expandY_nil] at heq; cases heq
    | cons q L₂ =>
      rcases q with ⟨qa, qb⟩
      have hhead : (a, b) = (qa, qb) := by
        have h1 : (expandY y (m' + 1) ((a, b) :: L₁)).head? = some (a, b) := by
          by_cases ha : a = y <;> simp [ha, List.replicate_succ]
        have h2 : (expandY y (m' + 1) ((qa, qb) :: L₂)).head? = some (qa, qb) := by
          by_cases hq : qa = y <;> simp [hq, List.replicate_succ]
        exact Option.some.inj (h1.symm.trans ((congrArg List.head? heq).trans h2))
      rcases Prod.mk.inj hhead with ⟨rfl, rfl⟩
      by_cases ha : a = y
      · subst ha; rw [expandY_cons_eq, expandY_cons_eq, List.append_cancel_left_eq] at heq
        exact congrArg _ (ih heq)
      · rw [expandY_cons_ne ha, expandY_cons_ne ha, List.cons.injEq] at heq
        exact congrArg _ (ih heq.2)

private lemma exists_expandY_of_append_eq {y : α} {m : ℕ}
    {L₁ L₂ M : List (α × Bool)}
    (h2_ne : ∀ h : L₂ ≠ [], (L₂.head h).1 ≠ y)
    (heq : expandY y m M = L₁ ++ L₂) :
    ∃ M₁ M₂, M = M₁ ++ M₂ ∧ expandY y m M₁ = L₁ ∧ expandY y m M₂ = L₂ := by
  induction M generalizing L₁ with
  | nil =>
    simp only [expandY_nil] at heq
    have h1 : L₁ = [] := (List.append_eq_nil_iff.mp heq.symm).1
    have h2 : L₂ = [] := (List.append_eq_nil_iff.mp heq.symm).2
    exact ⟨[], [], rfl, by simp [h1], by simp [h2]⟩
  | cons p M ih =>
    rcases p with ⟨a, b⟩
    cases L₁ with
    | nil =>
      exact ⟨[], (a, b) :: M, rfl, rfl, by simpa using heq⟩
    | cons q L₁' =>
      by_cases hay : a = y
      · subst hay
        simp only [expandY, ↓reduceIte] at heq
        have hlen : m ≤ (q :: L₁').length := by
          by_contra hlt
          push Not at hlt
          have hL2_ne : L₂ ≠ [] := by
            intro h0
            rw [h0, List.append_nil] at heq
            have := congrArg List.length heq
            simp only [List.length_append, List.length_replicate] at this
            omega
          have hidx : (q :: L₁').length < (List.replicate m (a, b)).length := by
            simpa using hlt
          have hlhs : (List.replicate m (a, b) ++ expandY a m M)[(q :: L₁').length]'(by
              rw [List.length_append]; omega) = (a, b) := by
            rw [List.getElem_append_left hidx, List.getElem_replicate]
          have hrhs : ((q :: L₁') ++ L₂)[(q :: L₁').length]'(by
              rw [List.length_append]
              exact Nat.lt_add_of_pos_right (List.length_pos_of_ne_nil hL2_ne)) =
              L₂.head hL2_ne := by
            rw [List.getElem_append_right (le_refl _)]
            simp [List.head_eq_getElem_zero]
          have hget : (a, b) = L₂.head hL2_ne := by
            rw [← hlhs, ← hrhs]
            congr 1
          exact h2_ne hL2_ne (congrArg Prod.fst hget.symm)
        have htake : (q :: L₁').take m = List.replicate m (a, b) := by
          have := congrArg (List.take m) heq
          rw [List.take_append_of_le_length (by simp), List.take_replicate, min_self] at this
          rw [List.take_append_of_le_length hlen] at this
          exact this.symm
        have hdrop : expandY a m M = (q :: L₁').drop m ++ L₂ := by
          have := congrArg (List.drop m) heq
          rw [List.drop_append_of_le_length (by simp), List.drop_replicate, Nat.sub_self,
            List.replicate_zero, List.nil_append] at this
          rw [List.drop_append_of_le_length hlen] at this
          exact this
        obtain ⟨M₁, M₂, rfl, hM₁, hM₂⟩ := ih hdrop
        refine ⟨(a, b) :: M₁, M₂, rfl, ?_, hM₂⟩
        simp only [expandY, ↓reduceIte, hM₁, ← htake, List.take_append_drop]
      · simp only [expandY, hay, ↓reduceIte, List.cons_append] at heq
        rcases List.cons.inj heq with ⟨rfl, htail⟩
        obtain ⟨M₁, M₂, rfl, hM₁, hM₂⟩ := ih htail
        refine ⟨(a, b) :: M₁, M₂, rfl, ?_, hM₂⟩
        simp [expandY, hay, hM₁]

/-- Rotating a list starting with a non-`y` letter preserves membership in the range of
`expandY y m`. -/
private lemma exists_expandY_of_isRotated {y : α} {m : ℕ}
    {L M : List (α × Bool)}
    (hL_ne : ∀ h : L ≠ [], (L.head h).1 ≠ y)
    (hrot : (expandY y m M).IsRotated L) :
    ∃ M', M.IsRotated M' ∧ expandY y m M' = L := by
  obtain ⟨k, hk⟩ := hrot
  let n := k % (expandY y m M).length
  let A := (expandY y m M).take n
  let B := (expandY y m M).drop n
  have hAB : expandY y m M = A ++ B := (List.take_append_drop n _).symm
  have hBA : B ++ A = L := by
    rw [← hk, List.rotate_eq_drop_append_take_mod]
  by_cases hB : B = []
  · rw [hB, List.nil_append] at hBA
    rw [hB, List.append_nil] at hAB
    exact ⟨M, List.IsRotated.refl M, hAB.trans hBA⟩
  · have hB_head : (B.head hB).1 ≠ y := by
      have hLne : L ≠ [] := by
        rw [← hBA]; exact List.append_ne_nil_of_left_ne_nil hB A
      have hhd : B.head hB = L.head hLne := by
        subst hBA
        exact (List.head_append_of_ne_nil hB).symm
      rw [hhd]
      exact hL_ne hLne
    obtain ⟨M₁, M₂, rfl, hM₁, hM₂⟩ :=
      exists_expandY_of_append_eq (fun _ ↦ hB_head) hAB
    refine ⟨M₂ ++ M₁, List.isRotated_append, ?_⟩
    rw [expandY_append, hM₂, hM₁, hBA]

/-- A cyclically reduced word is fixed by `FreeGroup.reduceCyclically`. -/
theorem reduceCyclically_eq_self {L : List (α × Bool)}
    (hcr : FreeGroup.IsCyclicallyReduced L) :
    FreeGroup.reduceCyclically L = L := by
  induction L using List.bidirectionalRec with
  | nil => simp
  | singleton x => simp
  | cons_append a l b _ =>
    rw [FreeGroup.reduceCyclically.cons_append]
    have hnot : ¬ (b.1 = a.1 ∧ (!b.2) = a.2) := by
      rintro ⟨h1, h2⟩
      have heq := (FreeGroup.isCyclicallyReduced_cons_append_iff.mp hcr).2 h1
      cases ha : a.2 <;> cases hb : b.2 <;> simp [ha, hb] at h2 heq
    simp only [hnot, ↓reduceIte, List.cons_append]

end MagnusSubst

section MagnusSubst2

variable {α : Type*} [DecidableEq α]

/-- If `w : FreeGroup α` is not a proper power and its cyclic reduction contains a letter
different from `y`, then `powerSubst y m w` (for `m ≥ 1`) is not a proper power. -/
theorem not_isProperPower_powerSubst (y : α) {m : ℕ} (hm : 1 ≤ m) {w : FreeGroup α}
    (hnp : ¬ Group.IsProperPower w)
    (hnon_y : ∃ a ∈ (FreeGroup.reduceCyclically w.toWord).map Prod.fst, a ≠ y) :
    ¬ Group.IsProperPower (powerSubst y m w) := by
  set L₀ := FreeGroup.reduceCyclically w.toWord
  have hcr₀ : FreeGroup.IsCyclicallyReduced L₀ :=
    FreeGroup.reduceCyclically.isCyclicallyReduced FreeGroup.isReduced_toWord
  have hconj_w : IsConj w (FreeGroup.mk L₀) := by
    rw [← FreeGroup.mk_toWord (x := w)]
    exact FreeGroup.isConj_mk_reduceCyclically w.toWord
  obtain ⟨a, ha_mem, hay⟩ := hnon_y
  obtain ⟨b, hab_mem⟩ : ∃ b, (a, b) ∈ L₀ := by
    obtain ⟨⟨a', b⟩, hmem, rfl⟩ := List.mem_map.mp ha_mem
    exact ⟨b, hmem⟩
  obtain ⟨P, Q, hL₀_eq⟩ := List.append_of_mem hab_mem
  let M : List (α × Bool) := (a, b) :: Q ++ P
  have hrot_M : L₀.IsRotated M := by
    rw [hL₀_eq]
    simpa [M] using (List.isRotated_append : (P ++ (a, b) :: Q).IsRotated ((a, b) :: Q ++ P))
  have hcr_M : FreeGroup.IsCyclicallyReduced M :=
    hrot_M.isCyclicallyReduced_iff.mp hcr₀
  have hconj_M : IsConj w (FreeGroup.mk M) :=
    hconj_w.trans (FreeGroup.isConj_mk_of_isRotated hrot_M)
  intro hpp
  rw [Group.isProperPower_iff] at hpp
  obtain ⟨v, d, hd, hv⟩ := hpp
  have hconj_pow : IsConj (powerSubst y m (FreeGroup.mk M)) (v ^ d) := by
    rw [← hv]
    obtain ⟨c, hc⟩ := isConj_iff.mp hconj_M.symm
    rw [isConj_iff]
    refine ⟨powerSubst y m c, ?_⟩
    rw [← _root_.map_inv, ← _root_.map_mul, ← _root_.map_mul, hc]
  set V₀ := FreeGroup.reduceCyclically v.toWord
  have hcr_V₀ : FreeGroup.IsCyclicallyReduced V₀ :=
    FreeGroup.reduceCyclically.isCyclicallyReduced FreeGroup.isReduced_toWord
  have hconj_v : IsConj v (FreeGroup.mk V₀) := by
    rw [← FreeGroup.mk_toWord (x := v)]
    exact FreeGroup.isConj_mk_reduceCyclically v.toWord
  have hcr_V₀d : FreeGroup.IsCyclicallyReduced (List.replicate d V₀).flatten :=
    hcr_V₀.flatten_replicate d
  have hcr_expM : FreeGroup.IsCyclicallyReduced (expandY y m M) :=
    isCyclicallyReduced_expandY y hm hcr_M
  have hrot_exp : (expandY y m M).IsRotated (List.replicate d V₀).flatten := by
    have hc : IsConj (FreeGroup.mk (expandY y m M))
        (FreeGroup.mk (List.replicate d V₀).flatten) := by
      rw [mk_expandY, mk_flatten_replicate_eq]
      exact hconj_pow.trans (hconj_v.pow d)
    have hrc1 : FreeGroup.reduceCyclically (FreeGroup.mk (expandY y m M)).toWord =
        expandY y m M := by
      rw [FreeGroup.toWord_mk, hcr_expM.1.reduce_eq]
      exact reduceCyclically_eq_self hcr_expM
    have hrc2 : FreeGroup.reduceCyclically (FreeGroup.mk (List.replicate d V₀).flatten).toWord =
        (List.replicate d V₀).flatten := by
      rw [FreeGroup.toWord_mk, hcr_V₀d.1.reduce_eq]
      exact reduceCyclically_eq_self hcr_V₀d
    rw [FreeGroup.isConj_iff_isRotated_reduceCyclically, hrc1, hrc2] at hc
    exact hc
  have hab_exp : (a, b) ∈ expandY y m M := by simp [M, hay]
  have hab_V₀d : (a, b) ∈ (List.replicate d V₀).flatten := hrot_exp.mem_iff.mp hab_exp
  have hab_V₀ : (a, b) ∈ V₀ := by
    obtain ⟨l, hl, hmem⟩ := List.mem_flatten.mp hab_V₀d
    rwa [List.eq_of_mem_replicate hl] at hmem
  obtain ⟨P', Q', hV₀_eq⟩ := List.append_of_mem hab_V₀
  let V : List (α × Bool) := (a, b) :: Q' ++ P'
  have hrot_V : V₀.IsRotated V := by
    rw [hV₀_eq]
    simpa [V] using (List.isRotated_append : (P' ++ (a, b) :: Q').IsRotated ((a, b) :: Q' ++ P'))
  have hV_head : ∀ h : V ≠ [], (V.head h).1 ≠ y := fun _ ↦ by simp [V, hay]
  have hVd_head : ∀ h : (List.replicate d V).flatten ≠ [],
      ((List.replicate d V).flatten.head h).1 ≠ y := by
    intro h
    obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ d)
    have hVne : V ≠ [] := List.cons_ne_nil _ _
    have hhd : ((List.replicate (d' + 1) V).flatten).head h = V.head hVne := by
      simp only [List.replicate_succ, List.flatten_cons]; exact List.head_append_of_ne_nil hVne
    rw [hhd]; exact hV_head hVne
  have hrot_Vd : (List.replicate d V₀).flatten.IsRotated (List.replicate d V).flatten := by
    have hcr_V : FreeGroup.IsCyclicallyReduced V := hrot_V.isCyclicallyReduced_iff.mp hcr_V₀
    have hcr_Vd : FreeGroup.IsCyclicallyReduced (List.replicate d V).flatten :=
      hcr_V.flatten_replicate d
    have hc : IsConj (FreeGroup.mk (List.replicate d V₀).flatten)
        (FreeGroup.mk (List.replicate d V).flatten) := by
      rw [mk_flatten_replicate_eq, mk_flatten_replicate_eq]
      exact (FreeGroup.isConj_mk_of_isRotated hrot_V).pow d
    have hrc1 : FreeGroup.reduceCyclically (FreeGroup.mk (List.replicate d V₀).flatten).toWord =
        (List.replicate d V₀).flatten := by
      rw [FreeGroup.toWord_mk, hcr_V₀d.1.reduce_eq]; exact reduceCyclically_eq_self hcr_V₀d
    have hrc2 : FreeGroup.reduceCyclically (FreeGroup.mk (List.replicate d V).flatten).toWord =
        (List.replicate d V).flatten := by
      rw [FreeGroup.toWord_mk, hcr_Vd.1.reduce_eq]; exact reduceCyclically_eq_self hcr_Vd
    rwa [FreeGroup.isConj_iff_isRotated_reduceCyclically, hrc1, hrc2] at hc
  obtain ⟨M', hrot_M', hM'_eq⟩ :=
    exists_expandY_of_isRotated hVd_head (hrot_exp.trans hrot_Vd)
  have hsplit_pow : ∀ (k : ℕ) (N : List (α × Bool)),
      expandY y m N = (List.replicate (k + 1) V).flatten →
      ∃ U : List (α × Bool), expandY y m U = V ∧ N = (List.replicate (k + 1) U).flatten := by
    intro k
    induction k with
    | zero =>
      intro N hN
      simp only [Nat.zero_add, List.replicate_one, List.flatten_singleton] at hN
      exact ⟨N, hN, by simp⟩
    | succ k ih =>
      intro N hN
      simp only [List.replicate_succ, List.flatten_cons] at hN
      have htail_head : ∀ h : (List.replicate (k + 1) V).flatten ≠ [],
          ((List.replicate (k + 1) V).flatten.head h).1 ≠ y := by
        intro h
        have hVne : V ≠ [] := List.cons_ne_nil _ _
        have hhd : ((List.replicate (k + 1) V).flatten).head h = V.head hVne := by
          simp only [List.replicate_succ, List.flatten_cons]; exact List.head_append_of_ne_nil hVne
        rw [hhd]; exact hV_head hVne
      obtain ⟨N₁, N₂, rfl, hN₁, hN₂⟩ := exists_expandY_of_append_eq htail_head hN
      obtain ⟨U, hU, rfl⟩ := ih N₂ hN₂
      obtain rfl : N₁ = U := expandY_injective y hm (hN₁.trans hU.symm)
      exact ⟨N₁, hU, by simp [List.replicate_succ]⟩
  obtain ⟨d', hd'⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ d)
  rw [hd'] at hM'_eq
  obtain ⟨U, _, rfl⟩ := hsplit_pow d' M' hM'_eq
  rw [← hd'] at hrot_M'
  have hconj_U : IsConj w (FreeGroup.mk U ^ d) := by
    rw [← mk_flatten_replicate_eq]
    exact hconj_M.trans (FreeGroup.isConj_mk_of_isRotated hrot_M')
  obtain ⟨c, hc⟩ := isConj_iff.mp hconj_U.symm
  apply hnp
  rw [← hc, Group.isProperPower_conj_iff]
  exact Group.isProperPower_iff.mpr ⟨FreeGroup.mk U, d, hd, rfl⟩

/-- `magnusSubst' x y m β` preserves non-proper-power words when `m ≥ 1` and `w` contains a
generator other than `y`. -/
theorem not_isProperPower_magnusSubst' {x y : α} (hxy : x ≠ y) {m : ℕ} (hm : 1 ≤ m) (β : ℤ)
    {w : FreeGroup α} (hnp : ¬ Group.IsProperPower w)
    (hnon_y : ∃ a ∈ (FreeGroup.reduceCyclically w.toWord).map Prod.fst, a ≠ y) :
    ¬ Group.IsProperPower (magnusSubst' x y m β w) := by
  rw [magnusSubst'_eq_comp hxy, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  intro hpp
  rw [Group.isProperPower_iff] at hpp
  obtain ⟨u, d, hd, hu⟩ := hpp
  apply not_isProperPower_powerSubst y hm hnp hnon_y
  rw [Group.isProperPower_iff]
  refine ⟨(magnusShear hxy β).symm u, d, hd, ?_⟩
  rw [← _root_.map_pow, ← hu, MulEquiv.symm_apply_apply]

/-- Number of non-`y` letters in a word list `L`. -/
def nonYCount (y : α) (L : List (α × Bool)) : ℕ :=
  (L.filter fun p ↦ decide (p.1 ≠ y)).length

@[simp]
theorem nonYCount_nil (y : α) : nonYCount y [] = 0 := rfl

@[simp]
theorem nonYCount_cons (y a : α) (b : Bool) (L : List (α × Bool)) :
    nonYCount y ((a, b) :: L) = (if a = y then 0 else 1) + nonYCount y L := by
  by_cases h : a = y <;> simp [nonYCount, h, add_comm]

@[simp]
theorem nonYCount_append (y : α) (L₁ L₂ : List (α × Bool)) :
    nonYCount y (L₁ ++ L₂) = nonYCount y L₁ + nonYCount y L₂ := by
  simp [nonYCount, List.filter_append]

theorem nonYCount_def (y : α) (L : List (α × Bool)) :
    nonYCount y L = (L.filter fun p ↦ decide (p.1 ≠ y)).length := rfl

theorem nonYCount_eq_length_of_not_mem {y : α} {L : List (α × Bool)}
    (hy : y ∉ L.map Prod.fst) : nonYCount y L = L.length := by
  rw [nonYCount_def, List.filter_eq_self.mpr]
  intro p hp
  exact decide_eq_true fun hpy ↦ hy (List.mem_map.mpr ⟨p, hp, hpy⟩)

/-- Free reduction never increases the number of non-`y` letters. -/
theorem nonYCount_reduce_le (y : α) (L : List (α × Bool)) :
    nonYCount y (FreeGroup.reduce L) ≤ nonYCount y L := by
  have hstep : ∀ {L₁ L₂ : List (α × Bool)}, FreeGroup.Red.Step L₁ L₂ →
      nonYCount y L₂ ≤ nonYCount y L₁ := by
    intro L₁ L₂ h
    rcases h with ⟨L₁, L₂, x, b⟩
    simp only [nonYCount_append, nonYCount_cons]
    omega
  have hred : ∀ {L₁ L₂ : List (α × Bool)}, FreeGroup.Red L₁ L₂ →
      nonYCount y L₂ ≤ nonYCount y L₁ := by
    intro L₁ L₂ h
    induction h with
    | refl => exact le_refl _
    | tail _ hst ih => exact (hstep hst).trans ih
  exact hred FreeGroup.reduce.red

/-- Cyclic reduction never increases the number of non-`y` letters. -/
theorem nonYCount_reduceCyclically_le (y : α) (L : List (α × Bool)) :
    nonYCount y (FreeGroup.reduceCyclically L) ≤ nonYCount y L := by
  induction L using List.bidirectionalRec with
  | nil => simp
  | singleton x => simp
  | cons_append a l b ih =>
    rw [FreeGroup.reduceCyclically.cons_append]
    split_ifs with h
    · rcases a with ⟨aa, ab⟩
      rcases b with ⟨ba, bb⟩
      calc
        nonYCount y (FreeGroup.reduceCyclically l) ≤ nonYCount y l := ih
        _ ≤ nonYCount y ((aa, ab) :: (l ++ [(ba, bb)])) := by
          simp only [nonYCount_cons, nonYCount_append]; omega
    · exact le_refl _

/-- Applying `magnusSubst' x y m β` to a word `w` produces a word whose cyclic reduction has at
most `nonYCount y w.toWord` non-`y` letters. -/
theorem nonYCount_reduceCyclically_magnusSubst'_le {x y : α} (hxy : x ≠ y) (m : ℕ) (β : ℤ)
    (w : FreeGroup α) :
    nonYCount y (FreeGroup.reduceCyclically (magnusSubst' x y m β w).toWord) ≤
      nonYCount y w.toWord := by
  let yPowList : ℤ → List (α × Bool) := fun k ↦
    if 0 ≤ k then List.replicate k.toNat (y, true)
    else List.replicate (-k).toNat (y, false)
  have hyPow_mk : ∀ k : ℤ, FreeGroup.mk (yPowList k) = FreeGroup.of y ^ k := by
    intro k; dsimp only [yPowList]; split_ifs with hk
    · rw [mk_replicate_eq]; simp only [↓reduceIte]; rw [← zpow_natCast, Int.toNat_of_nonneg hk]
    · rw [mk_replicate_eq]; simp only [Bool.false_eq_true, ↓reduceIte, inv_pow]
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ -k), zpow_neg, inv_inv]
  have hyPow_nonY : ∀ k : ℤ, nonYCount y (yPowList k) = 0 := fun k ↦ by
    dsimp only [yPowList, nonYCount]; split_ifs <;> simp
  let substList : List (α × Bool) → List (α × Bool) := fun L ↦
    L.flatMap fun p ↦
      if p.1 = x then if p.2 then (x, true) :: yPowList (-β) else yPowList β ++ [(x, false)]
      else if p.1 = y then if p.2 then yPowList m else yPowList (-(m : ℤ))
      else [p]
  have hsubst_mk : ∀ L : List (α × Bool),
      FreeGroup.mk (substList L) = magnusSubst' x y m β (FreeGroup.mk L) := by
    intro L
    induction L with
    | nil =>
      change FreeGroup.mk ([] : List (α × Bool)) = magnusSubst' x y m β 1
      rw [_root_.map_one]; rfl
    | cons p L ih =>
      rcases p with ⟨a, b⟩
      rw [mk_cons_eq, _root_.map_mul, ← ih]
      simp only [substList, List.flatMap_cons, mk_append_eq]
      congr 1
      by_cases hax : a = x
      · subst hax; cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, mk_append_eq, hyPow_mk, mk_singleton_false]
          rw [_root_.map_inv, magnusSubst'_of_x, mul_inv_rev, zpow_neg, inv_inv]
        · simp only [↓reduceIte, magnusSubst'_of_x]; rw [mk_cons_eq, hyPow_mk]; simp
      · by_cases hay : a = y
        · subst hay; cases b <;> simp [hax, hyPow_mk, magnusSubst'_of_y hxy, zpow_neg]
        · cases b
          · simp only [hax, hay, ↓reduceIte, Bool.false_eq_true]
            rw [mk_singleton_false, _root_.map_inv, magnusSubst'_of_other hax hay]
          · simp only [hax, hay, ↓reduceIte]
            rw [mk_singleton_true, magnusSubst'_of_other hax hay]
  have hsubst_nonY : ∀ L : List (α × Bool), nonYCount y (substList L) = nonYCount y L := by
    intro L
    induction L with
    | nil => simp [substList]
    | cons p L ih =>
      rcases p with ⟨a, b⟩
      simp only [substList, List.flatMap_cons, nonYCount_append, ih, nonYCount_cons]
      by_cases hax : a = x
      · subst hax; cases b <;> simp [hxy, hyPow_nonY]
      · by_cases hay : a = y
        · subst hay; cases b <;> simp [hax, hyPow_nonY]
        · simp [hax, hay]
  have htw : (magnusSubst' x y m β w).toWord = FreeGroup.reduce (substList w.toWord) := by
    conv_lhs => rw [← FreeGroup.mk_toWord (x := w)]
    rw [← hsubst_mk, FreeGroup.toWord_mk]
  calc
    nonYCount y (FreeGroup.reduceCyclically (magnusSubst' x y m β w).toWord)
        ≤ nonYCount y (magnusSubst' x y m β w).toWord := nonYCount_reduceCyclically_le y _
    _ = nonYCount y (FreeGroup.reduce (substList w.toWord)) := by rw [htw]
    _ ≤ nonYCount y (substList w.toWord) := nonYCount_reduce_le y _
    _ = nonYCount y w.toWord := hsubst_nonY w.toWord

theorem nonYCount_reduceCyclically_magnusSubst'_lt {x y : α} (hxy : x ≠ y) (m : ℕ) (β : ℤ)
    {w : FreeGroup α} (hy : y ∈ w.toWord.map Prod.fst) :
    nonYCount y (FreeGroup.reduceCyclically (magnusSubst' x y m β w).toWord) <
      w.toWord.length := by
  have hle := nonYCount_reduceCyclically_magnusSubst'_le hxy m β w
  have hlt : nonYCount y w.toWord < w.toWord.length := by
    rw [nonYCount, ← length_rsRewriteList y 0 w.toWord]
    exact length_rsRewriteList_lt_of_mem y 0 hy
  omega

end MagnusSubst2

end FreeGroup

end
