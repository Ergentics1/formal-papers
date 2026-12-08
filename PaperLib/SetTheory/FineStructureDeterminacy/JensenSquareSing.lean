module

public import PaperLib.SetTheory.FineStructureDeterminacy.JensenParam
public import PaperLib.SetTheory.FineStructureDeterminacy.JensenSquareClub

/-!
# Amenable $J$-Structures, $\Delta_0(A)$ Formulas, and $\Sigma_1(A)$-Uniformization

This module builds the lightweight fine-structural engine over amenable structures
`⟨jensen ρ, A⟩` (`A ⊆ jensen ρ`, `∀ u ∈ jensen ρ, u.sep (· ∈ A) ∈ jensen ρ`) needed to
construct Jensen's $\Box_\kappa$ sequence in $L$:

1. **`ZFSet.Delta0A n`**: syntactic $\Delta_0$ formulas in the language `{∈, A}` with a single
   unary predicate `A`, equipped with absolute transitive semantics `Delta0A.Eval A`, variable
   reindexing `Delta0A.mapVars`, countable coding `Delta0A.encodeList` / `Delta0A.code`,
   translation `Delta0A.toDelta0WithSet` to `Language.set` $\Delta_0$ formulas with parameter
   `A ∩ S`, and import `Delta0A.ofIsDelta0` from `Language.set`.
2. **`ZFSet.IsAmenable ρ A`** and $\Delta_0(A)$-separation inside `jensen ρ`
   (`ZFSet.sep_delta0A_mem_jensen`).
3. **Parameter-free strict $\Sigma_1(A)$-uniformization (`ZFSet.unifDelta0A`)** via `<_J`-minimal
   stage-bounded witnesses (`sStage`, `sOrder`), valid for every `0 < ρ` (limit or successor)
   without requiring `HasLevyCollection`.
-/

@[expose] public section

universe u

open scoped Cardinal FirstOrder Ordinal
open Cardinal FirstOrder FirstOrder.Language Order Ordinal

namespace ZFSet

/-! ### 1. Syntactic $\Delta_0(A)$ Formulas and Absolute Semantics -/

/-- Syntactic $\Delta_0$ formulas in the language `{∈, A}` with `n` free variables (`Fin n`). -/
inductive Delta0A : ℕ → Type
  | falsum {n : ℕ} : Delta0A n
  | eq {n : ℕ} (i j : Fin n) : Delta0A n
  | mem {n : ℕ} (i j : Fin n) : Delta0A n
  | pred {n : ℕ} (i : Fin n) : Delta0A n
  | imp {n : ℕ} (φ₁ φ₂ : Delta0A n) : Delta0A n
  | bdAll {n : ℕ} (b : Fin n) (ψ : Delta0A (n + 1)) : Delta0A n

namespace Delta0A

/-- Negation `∼ φ` in `Delta0A`. -/
def not {n : ℕ} (φ : Delta0A n) : Delta0A n := .imp φ .falsum

/-- Truth `⊤` in `Delta0A`. -/
def top {n : ℕ} : Delta0A n := (.falsum : Delta0A n).not

/-- Disjunction `φ₁ ∨ φ₂` in `Delta0A`. -/
def or {n : ℕ} (φ₁ φ₂ : Delta0A n) : Delta0A n := .imp φ₁.not φ₂

/-- Conjunction `φ₁ ∧ φ₂` in `Delta0A`. -/
def and {n : ℕ} (φ₁ φ₂ : Delta0A n) : Delta0A n := (Delta0A.imp φ₁ φ₂.not).not

/-- Biconditional `φ₁ ↔ φ₂` in `Delta0A`. -/
def iff {n : ℕ} (φ₁ φ₂ : Delta0A n) : Delta0A n := (Delta0A.imp φ₁ φ₂).and (Delta0A.imp φ₂ φ₁)

/-- Bounded existential quantifier `∃ z ∈ b, ψ` in `Delta0A`. -/
def bdEx {n : ℕ} (b : Fin n) (ψ : Delta0A (n + 1)) : Delta0A n := (Delta0A.bdAll b ψ.not).not

/-- Absolute evaluation of `φ : Delta0A n` over any transitive class with unary predicate `A`. -/
def Eval (A : Set ZFSet.{u}) : {n : ℕ} → Delta0A n → (Fin n → ZFSet.{u}) → Prop
  | _, .falsum, _ => False
  | _, .eq i j, xs => xs i = xs j
  | _, .mem i j, xs => xs i ∈ xs j
  | _, .pred i, xs => xs i ∈ A
  | _, .imp φ₁ φ₂, xs => φ₁.Eval A xs → φ₂.Eval A xs
  | _, .bdAll b ψ, xs => ∀ z : ZFSet.{u}, z ∈ xs b → ψ.Eval A (Fin.snoc xs z)

@[simp] theorem eval_falsum {n : ℕ} (A : Set ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (Delta0A.falsum : Delta0A n).Eval A xs ↔ False := Iff.rfl

@[simp] theorem eval_eq {n : ℕ} (A : Set ZFSet.{u}) (i j : Fin n) (xs : Fin n → ZFSet.{u}) :
    (Delta0A.eq i j).Eval A xs ↔ xs i = xs j := Iff.rfl

@[simp] theorem eval_mem {n : ℕ} (A : Set ZFSet.{u}) (i j : Fin n) (xs : Fin n → ZFSet.{u}) :
    (Delta0A.mem i j).Eval A xs ↔ xs i ∈ xs j := Iff.rfl

@[simp] theorem eval_pred {n : ℕ} (A : Set ZFSet.{u}) (i : Fin n) (xs : Fin n → ZFSet.{u}) :
    (Delta0A.pred i).Eval A xs ↔ xs i ∈ A := Iff.rfl

@[simp] theorem eval_imp {n : ℕ} (A : Set ZFSet.{u}) (φ₁ φ₂ : Delta0A n)
    (xs : Fin n → ZFSet.{u}) :
    (Delta0A.imp φ₁ φ₂).Eval A xs ↔ (φ₁.Eval A xs → φ₂.Eval A xs) := Iff.rfl

@[simp] theorem eval_bdAll {n : ℕ} (A : Set ZFSet.{u}) (b : Fin n) (ψ : Delta0A (n + 1))
    (xs : Fin n → ZFSet.{u}) :
    (Delta0A.bdAll b ψ).Eval A xs ↔ ∀ z : ZFSet.{u}, z ∈ xs b → ψ.Eval A (Fin.snoc xs z) :=
  Iff.rfl

@[simp] theorem eval_not {n : ℕ} (A : Set ZFSet.{u}) (φ : Delta0A n) (xs : Fin n → ZFSet.{u}) :
    φ.not.Eval A xs ↔ ¬ φ.Eval A xs := Iff.rfl

@[simp] theorem eval_top {n : ℕ} (A : Set ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (Delta0A.top : Delta0A n).Eval A xs ↔ True := by
  simp [top]

@[simp] theorem eval_or {n : ℕ} (A : Set ZFSet.{u}) (φ₁ φ₂ : Delta0A n) (xs : Fin n → ZFSet.{u}) :
    (φ₁.or φ₂).Eval A xs ↔ φ₁.Eval A xs ∨ φ₂.Eval A xs := by
  simp only [or, eval_imp, eval_not, imp_iff_not_or, not_not]

@[simp] theorem eval_and {n : ℕ} (A : Set ZFSet.{u}) (φ₁ φ₂ : Delta0A n)
    (xs : Fin n → ZFSet.{u}) :
    (φ₁.and φ₂).Eval A xs ↔ φ₁.Eval A xs ∧ φ₂.Eval A xs := by
  simp [and]

@[simp] theorem eval_iff {n : ℕ} (A : Set ZFSet.{u}) (φ₁ φ₂ : Delta0A n)
    (xs : Fin n → ZFSet.{u}) :
    (φ₁.iff φ₂).Eval A xs ↔ (φ₁.Eval A xs ↔ φ₂.Eval A xs) := by
  simp only [iff, eval_and, eval_imp, iff_iff_implies_and_implies]

@[simp] theorem eval_bdEx {n : ℕ} (A : Set ZFSet.{u}) (b : Fin n) (ψ : Delta0A (n + 1))
    (xs : Fin n → ZFSet.{u}) :
    (Delta0A.bdEx b ψ).Eval A xs ↔ ∃ z : ZFSet.{u}, z ∈ xs b ∧ ψ.Eval A (Fin.snoc xs z) := by
  simp [bdEx]

/-- Variable reindexing for `Delta0A`. -/
def mapVars {n m : ℕ} (f : Fin n → Fin m) : Delta0A n → Delta0A m
  | .falsum => .falsum
  | .eq i j => .eq (f i) (f j)
  | .mem i j => .mem (f i) (f j)
  | .pred i => .pred (f i)
  | .imp φ₁ φ₂ => .imp (φ₁.mapVars f) (φ₂.mapVars f)
  | .bdAll b ψ => .bdAll (f b) (ψ.mapVars (liftMapFin f))

@[simp] theorem mapVars_eval (A : Set ZFSet.{u}) {n m : ℕ} (f : Fin n → Fin m)
    (φ : Delta0A n) (xs : Fin m → ZFSet.{u}) :
    (φ.mapVars f).Eval A xs ↔ φ.Eval A (xs ∘ f) := by
  induction φ generalizing m with
  | falsum => rfl
  | eq i j => rfl
  | mem i j => rfl
  | pred i => rfl
  | imp φ₁ φ₂ ih₁ ih₂ =>
    simp only [mapVars, eval_imp, ih₁, ih₂]
  | bdAll b ψ ih =>
    simp only [mapVars, eval_bdAll]
    refine forall_congr' fun z ↦ imp_congr Iff.rfl ?_
    rw [ih (liftMapFin f) (Fin.snoc xs z)]
    have hcomp : Fin.snoc xs z ∘ liftMapFin f = Fin.snoc (xs ∘ f) z := by
      funext idx
      cases idx using Fin.lastCases with
      | last => simp
      | cast i => simp
    rw [hcomp]

/-- `Eval A` depends only on `A ∩ S` whenever `S` is transitive and contains every `xs i`. -/
theorem eval_congr_pred {A B : Set ZFSet.{u}} {S : ZFSet.{u}} (hS : S.IsTransitive)
    (hAB : ∀ x ∈ S, x ∈ A ↔ x ∈ B) {n : ℕ} (φ : Delta0A n) {xs : Fin n → ZFSet.{u}}
    (hxs : ∀ i, xs i ∈ S) :
    φ.Eval A xs ↔ φ.Eval B xs := by
  induction φ with
  | falsum => rfl
  | eq i j => rfl
  | mem i j => rfl
  | pred i => exact hAB (xs i) (hxs i)
  | imp φ₁ φ₂ ih₁ ih₂ => exact imp_congr (ih₁ hxs) (ih₂ hxs)
  | bdAll b ψ ih =>
    refine forall_congr' fun z ↦ imp_congr_right fun hzb ↦ ?_
    refine ih fun idx ↦ ?_
    cases idx using Fin.lastCases with
    | last => simpa using hS.mem_trans hzb (hxs b)
    | cast i => simpa using hxs i

/-- Any `∈`- and `A`-preserving map `π : M → N` between transitive sets preserves `Delta0A.Eval`
when `π` preserves bounded quantification (`∀ z ∈ π x, ∃ w ∈ x, π w = z`). -/
theorem eval_pres_of_emb {M : ZFSet.{u}} {A B : Set ZFSet.{u}} {π : ZFSet.{u} → ZFSet.{u}}
    (hM : M.IsTransitive)
    (hinj : ∀ x ∈ M, ∀ y ∈ M, π x = π y → x = y)
    (hmem : ∀ x ∈ M, ∀ y ∈ M, x ∈ y ↔ π x ∈ π y)
    (hpred : ∀ x ∈ M, x ∈ A ↔ π x ∈ B)
    (hcov : ∀ x ∈ M, ∀ z ∈ π x, ∃ w ∈ M, w ∈ x ∧ π w = z)
    {n : ℕ} (φ : Delta0A n) {xs : Fin n → ZFSet.{u}} (hxs : ∀ i, xs i ∈ M) :
    φ.Eval A xs ↔ φ.Eval B (π ∘ xs) := by
  induction φ with
  | falsum => rfl
  | eq i j =>
    exact ⟨fun h ↦ congrArg π h, fun h ↦ hinj _ (hxs i) _ (hxs j) h⟩
  | mem i j => exact hmem _ (hxs i) _ (hxs j)
  | pred i => exact hpred _ (hxs i)
  | imp φ₁ φ₂ ih₁ ih₂ => exact imp_congr (ih₁ hxs) (ih₂ hxs)
  | bdAll b ψ ih =>
    constructor
    · intro h z hz
      obtain ⟨w, hwM, hwb, rfl⟩ := hcov _ (hxs b) z hz
      have hsnoc : Fin.snoc (π ∘ xs) (π w) = π ∘ Fin.snoc xs w := by
        funext idx
        cases idx using Fin.lastCases <;> simp
      rw [hsnoc]
      refine (ih (xs := Fin.snoc xs w) (fun idx ↦ ?_)).mp (h w hwb)
      cases idx using Fin.lastCases with
      | last => simpa using hwM
      | cast i => simpa using hxs i
    · intro h w hwb
      have hwM : w ∈ M := hM.mem_trans hwb (hxs b)
      have hsnoc : Fin.snoc (π ∘ xs) (π w) = π ∘ Fin.snoc xs w := by
        funext idx
        cases idx using Fin.lastCases <;> simp
      have h1 := h (π w) ((hmem _ hwM _ (hxs b)).mp hwb)
      rw [hsnoc] at h1
      refine (ih (xs := Fin.snoc xs w) (fun idx ↦ ?_)).mpr h1
      cases idx using Fin.lastCases with
      | last => simpa using hwM
      | cast i => simpa using hxs i

/-- Translation of `Delta0A n` into a `Language.set` $\Delta_0$ formula with one extra bound
variable (`Fin.last n`) representing the truncated predicate `A' = A ∩ S`. -/
def toDelta0WithSet : {n : ℕ} → Delta0A n → Language.set.BoundedFormula Empty (n + 1)
  | _, .falsum => ⊥
  | _, .eq i j => (Term.var (Sum.inr i.castSucc)).bdEqual (Term.var (Sum.inr j.castSucc))
  | _, .mem i j => (Term.var (Sum.inr i.castSucc)).bdMem (Term.var (Sum.inr j.castSucc))
  | n, .pred i => (Term.var (Sum.inr i.castSucc)).bdMem (Term.var (Sum.inr (Fin.last n)))
  | _, .imp φ₁ φ₂ => φ₁.toDelta0WithSet.imp φ₂.toDelta0WithSet
  | n, .bdAll b ψ =>
      -- Swap `Fin.last n` (`A'`) and `Fin.last (n + 1)` (`z`) inside the binder so `A'` stays last.
      let fSwap : Fin (n + 2) → Fin (n + 2) :=
        Fin.lastCases (Fin.last n).castSucc
          (Fin.lastCases (Fin.last (n + 1)) (fun i : Fin n ↦ i.castSucc.castSucc))
      BoundedFormula.bdAll (Term.var (Sum.inr b.castSucc)) (ZFSet.mapVars fSwap ψ.toDelta0WithSet)

theorem isDelta0_toDelta0WithSet {n : ℕ} (φ : Delta0A n) : φ.toDelta0WithSet.IsDelta0 := by
  induction φ with
  | falsum => exact .falsum
  | eq _ _ => exact .equal _ _
  | mem _ _ => exact .mem _ _
  | pred _ => exact .mem _ _
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂
  | bdAll _ _ ih => exact .bdAll _ (isDelta0_mapVars ih _)

theorem realize_toDelta0WithSet {M S A' : ZFSet.{u}} {A : Set ZFSet.{u}}
    (hS : S.IsTransitive) (hSM : S ⊆ M) (hA'M : A' ∈ M)
    (hA' : ∀ x ∈ S, x ∈ A' ↔ x ∈ A)
    {n : ℕ} (φ : Delta0A n) {xs : Fin n → ZFSet.{u}} (hxs : ∀ i, xs i ∈ S) :
    φ.toDelta0WithSet.Realize Empty.elim
        (Fin.snoc (fun i ↦ (⟨xs i, hSM (hxs i)⟩ : (M : ZFClass.{u}))) ⟨A', hA'M⟩) ↔
      φ.Eval A xs := by
  induction φ with
  | falsum => simp [toDelta0WithSet]
  | eq i j =>
    simp [toDelta0WithSet, BoundedFormula.realize_bdEqual]
  | mem i j =>
    simp only [toDelta0WithSet, Term.realize_bdMem, Term.realize_var, Sum.elim_inr,
      Fin.snoc_castSucc, eval_mem]
    rfl
  | pred i =>
    simp only [toDelta0WithSet, Term.realize_bdMem, Term.realize_var, Sum.elim_inr,
      Fin.snoc_castSucc, Fin.snoc_last, eval_pred]
    exact hA' (xs i) (hxs i)
  | imp φ₁ φ₂ ih₁ ih₂ =>
    simp only [toDelta0WithSet, BoundedFormula.realize_imp, eval_imp, ih₁ hxs, ih₂ hxs]
  | @bdAll n b ψ ih =>
    simp only [toDelta0WithSet, BoundedFormula.realize_bdAll, Term.realize_var, Sum.elim_inr,
      Fin.snoc_castSucc, mapVars_realize, eval_bdAll]
    constructor
    · intro h z hzb
      have hzS : z ∈ S := hS.mem_trans hzb (hxs b)
      have h1 := h ⟨z, hSM hzS⟩ hzb
      have hsnocS : ∀ i : Fin (n + 1), Fin.snoc (α := fun _ ↦ ZFSet.{u}) xs z i ∈ S := fun i ↦ by
        cases i using Fin.lastCases with
        | last => simpa using hzS
        | cast j => simpa using hxs j
      have hcomp :
          Fin.snoc (Fin.snoc (fun i ↦ (⟨xs i, hSM (hxs i)⟩ : (M : ZFClass.{u}))) ⟨A', hA'M⟩)
              ⟨z, hSM hzS⟩ ∘
            Fin.lastCases (Fin.last n).castSucc
              (Fin.lastCases (Fin.last (n + 1)) (fun i : Fin n ↦ i.castSucc.castSucc)) =
          Fin.snoc (fun i : Fin (n + 1) ↦
            (⟨Fin.snoc (α := fun _ ↦ ZFSet.{u}) xs z i, hSM (hsnocS i)⟩ :
              (M : ZFClass.{u}))) ⟨A', hA'M⟩ := by
        funext idx
        cases idx using Fin.lastCases with
        | last => simp
        | cast idx1 =>
          cases idx1 using Fin.lastCases with
          | last => simp
          | cast i => simp
      rw [hcomp] at h1
      exact (ih (xs := Fin.snoc (α := fun _ ↦ ZFSet.{u}) xs z) hsnocS).mp h1
    · intro h z hzb
      have hzS : z.1 ∈ S := hS.mem_trans hzb (hxs b)
      have hsnocS : ∀ i : Fin (n + 1), Fin.snoc (α := fun _ ↦ ZFSet.{u}) xs z.1 i ∈ S := fun i ↦ by
        cases i using Fin.lastCases with
        | last => simpa using hzS
        | cast j => simpa using hxs j
      have hcomp :
          Fin.snoc (Fin.snoc (fun i ↦ (⟨xs i, hSM (hxs i)⟩ : (M : ZFClass.{u}))) ⟨A', hA'M⟩) z ∘
            Fin.lastCases (Fin.last n).castSucc
              (Fin.lastCases (Fin.last (n + 1)) (fun i : Fin n ↦ i.castSucc.castSucc)) =
          Fin.snoc (fun i : Fin (n + 1) ↦
            (⟨Fin.snoc (α := fun _ ↦ ZFSet.{u}) xs z.1 i, hSM (hsnocS i)⟩ :
              (M : ZFClass.{u}))) ⟨A', hA'M⟩ := by
        funext idx
        cases idx using Fin.lastCases with
        | last => simp
        | cast idx1 =>
          cases idx1 using Fin.lastCases with
          | last => simp
          | cast i => simp
      rw [hcomp]
      exact (ih (xs := Fin.snoc (α := fun _ ↦ ZFSet.{u}) xs z.1) hsnocS).mpr (h z.1 hzb)

/-- Extract the bound-variable index from a `Language.set.Term (Empty ⊕ Fin n)`. -/
def termVarIndex {n : ℕ} : Language.set.Term (Empty ⊕ Fin n) → Fin n
  | .var (Sum.inl e) => e.elim
  | .var (Sum.inr i) => i
  | .func f _ => Empty.elim f

@[simp] theorem termVarIndex_realize {M : Type*} [Language.set.Structure M] {n : ℕ}
    (t : Language.set.Term (Empty ⊕ Fin n)) (xs : Fin n → M) :
    t.realize (Sum.elim Empty.elim xs) = xs (termVarIndex t) := by
  cases t with
  | var v =>
    rcases v with e | i
    · exact e.elim
    · rfl
  | func f _ => exact Empty.elim f

/-- Every `Language.set` $\Delta_0$ formula has an equivalent `Delta0A` formula (using no `pred`
atoms) over `ZFSet.{u}`. -/
theorem exists_ofIsDelta0 {n : ℕ} {φ : Language.set.BoundedFormula Empty n}
    (hφ : φ.IsDelta0) :
    ∃ ψ : Delta0A n, ∀ (A : Set ZFSet.{u}) (xs : Fin n → ZFSet.{u}),
      ψ.Eval A xs ↔ φ.Realize Empty.elim xs := by
  induction hφ with
  | falsum => exact ⟨.falsum, fun _ _ ↦ Iff.rfl⟩
  | equal t₁ t₂ =>
    refine ⟨.eq (termVarIndex t₁) (termVarIndex t₂), fun _ xs ↦ ?_⟩
    simp [BoundedFormula.realize_bdEqual]
  | mem t₁ t₂ =>
    refine ⟨.mem (termVarIndex t₁) (termVarIndex t₂), fun _ xs ↦ ?_⟩
    simp only [eval_mem, Term.realize_bdMem, termVarIndex_realize]
    rfl
  | imp _ _ ih₁ ih₂ =>
    obtain ⟨ψ₁, h₁⟩ := ih₁
    obtain ⟨ψ₂, h₂⟩ := ih₂
    exact ⟨.imp ψ₁ ψ₂, fun A xs ↦ imp_congr (h₁ A xs) (h₂ A xs)⟩
  | bdAll b _ ih =>
    obtain ⟨ψ, hψ⟩ := ih
    refine ⟨.bdAll (termVarIndex b) ψ, fun A xs ↦ ?_⟩
    simp only [eval_bdAll, BoundedFormula.realize_bdAll, termVarIndex_realize]
    exact forall_congr' fun z ↦ imp_congr Iff.rfl (hψ A (Fin.snoc xs z))
  | bdEx b _ ih =>
    obtain ⟨ψ, hψ⟩ := ih
    refine ⟨bdEx (termVarIndex b) ψ, fun A xs ↦ ?_⟩
    simp only [eval_bdEx, BoundedFormula.realize_bdEx, termVarIndex_realize]
    exact exists_congr fun z ↦ and_congr Iff.rfl (hψ A (Fin.snoc xs z))

/-- Translate any `Language.set` `IsDelta0` formula into `Delta0A` (using zero `pred` atoms). -/
noncomputable def ofIsDelta0 {n : ℕ} {φ : Language.set.BoundedFormula Empty n}
    (hφ : φ.IsDelta0) : Delta0A n :=
  (exists_ofIsDelta0.{u} hφ).choose

/-- Direct evaluation of `ofIsDelta0` over the universe `ZFSet.{u}` itself. -/
theorem eval_ofIsDelta0_zfset (A : Set ZFSet.{u})
    {n : ℕ} {φ : Language.set.BoundedFormula Empty n} (hφ : φ.IsDelta0)
    (xs : Fin n → ZFSet.{u}) :
    (ofIsDelta0.{u} hφ).Eval A xs ↔ φ.Realize Empty.elim xs :=
  (exists_ofIsDelta0.{u} hφ).choose_spec A xs

/-- Evaluation of `ofIsDelta0` over any transitive set `M`. -/
theorem eval_ofIsDelta0 {M : ZFSet.{u}} (hM : M.IsTransitive) (A : Set ZFSet.{u})
    {n : ℕ} {φ : Language.set.BoundedFormula Empty n} (hφ : φ.IsDelta0)
    (xs : Fin n → (M : ZFClass.{u})) :
    (ofIsDelta0.{u} hφ).Eval A (fun i ↦ (xs i).1) ↔ φ.Realize Empty.elim xs := by
  rw [eval_ofIsDelta0_zfset A hφ]
  have htr : ZFClass.IsTransitiveClass (M : ZFClass.{u}) :=
    ZFClass.isTransitiveClass_coe_iff.mpr hM
  have habs := hφ.realize_subtype_iff htr Empty.elim xs
  have hv : Subtype.val ∘ (Empty.elim : Empty → (M : ZFClass.{u})) = Empty.elim :=
    funext fun e ↦ e.elim
  rw [hv] at habs
  exact habs

/-- Prefix-free list encoding of `Delta0A n` into `List ℕ` for countability and Gödel coding. -/
def encodeList : {n : ℕ} → Delta0A n → List ℕ
  | _, .falsum => [0]
  | _, .eq i j => [1, i.1, j.1]
  | _, .mem i j => [2, i.1, j.1]
  | _, .pred i => [3, i.1]
  | _, .imp φ₁ φ₂ => 4 :: encodeList φ₁ ++ encodeList φ₂
  | _, .bdAll b ψ => 5 :: b.1 :: encodeList ψ

private lemma encodeList_injective_aux :
    ∀ {n : ℕ} (φ₁ φ₂ : Delta0A n) (t₁ t₂ : List ℕ),
      encodeList φ₁ ++ t₁ = encodeList φ₂ ++ t₂ → φ₁ = φ₂ ∧ t₁ = t₂ := by
  intro n φ₁
  induction φ₁ with
  | falsum =>
    intro φ₂ t₁ t₂ h
    cases φ₂ <;> simp only [encodeList, List.cons_append, List.nil_append, List.cons.injEq] at h
    · exact ⟨rfl, h.2⟩
    · exact (by omega : (0 : ℕ) ≠ 1) h.1 |>.elim
    · exact (by omega : (0 : ℕ) ≠ 2) h.1 |>.elim
    · exact (by omega : (0 : ℕ) ≠ 3) h.1 |>.elim
    · exact (by omega : (0 : ℕ) ≠ 4) h.1 |>.elim
    · exact (by omega : (0 : ℕ) ≠ 5) h.1 |>.elim
  | eq i j =>
    intro φ₂ t₁ t₂ h
    cases φ₂ <;> simp only [encodeList, List.cons_append, List.nil_append, List.cons.injEq] at h
    · exact (by omega : (1 : ℕ) ≠ 0) h.1 |>.elim
    · rcases h with ⟨_, hi, hj, ht⟩
      exact ⟨by rw [Fin.ext hi, Fin.ext hj], ht⟩
    · exact (by omega : (1 : ℕ) ≠ 2) h.1 |>.elim
    · exact (by omega : (1 : ℕ) ≠ 3) h.1 |>.elim
    · exact (by omega : (1 : ℕ) ≠ 4) h.1 |>.elim
    · exact (by omega : (1 : ℕ) ≠ 5) h.1 |>.elim
  | mem i j =>
    intro φ₂ t₁ t₂ h
    cases φ₂ <;> simp only [encodeList, List.cons_append, List.nil_append, List.cons.injEq] at h
    · exact (by omega : (2 : ℕ) ≠ 0) h.1 |>.elim
    · exact (by omega : (2 : ℕ) ≠ 1) h.1 |>.elim
    · rcases h with ⟨_, hi, hj, ht⟩
      exact ⟨by rw [Fin.ext hi, Fin.ext hj], ht⟩
    · exact (by omega : (2 : ℕ) ≠ 3) h.1 |>.elim
    · exact (by omega : (2 : ℕ) ≠ 4) h.1 |>.elim
    · exact (by omega : (2 : ℕ) ≠ 5) h.1 |>.elim
  | pred i =>
    intro φ₂ t₁ t₂ h
    cases φ₂ <;> simp only [encodeList, List.cons_append, List.nil_append, List.cons.injEq] at h
    · exact (by omega : (3 : ℕ) ≠ 0) h.1 |>.elim
    · exact (by omega : (3 : ℕ) ≠ 1) h.1 |>.elim
    · exact (by omega : (3 : ℕ) ≠ 2) h.1 |>.elim
    · rcases h with ⟨_, hi, ht⟩
      exact ⟨by rw [Fin.ext hi], ht⟩
    · exact (by omega : (3 : ℕ) ≠ 4) h.1 |>.elim
    · exact (by omega : (3 : ℕ) ≠ 5) h.1 |>.elim
  | imp a₁ b₁ iha ihb =>
    intro φ₂ t₁ t₂ h
    cases φ₂ <;> simp only [encodeList, List.cons_append, List.append_assoc,
      List.cons.injEq] at h
    · exact (by omega : (4 : ℕ) ≠ 0) h.1 |>.elim
    · exact (by omega : (4 : ℕ) ≠ 1) h.1 |>.elim
    · exact (by omega : (4 : ℕ) ≠ 2) h.1 |>.elim
    · exact (by omega : (4 : ℕ) ≠ 3) h.1 |>.elim
    · rcases h with ⟨_, hrest⟩
      obtain ⟨ha, hmid⟩ := iha _ _ _ hrest
      obtain ⟨hb, ht⟩ := ihb _ _ _ hmid
      exact ⟨by rw [ha, hb], ht⟩
    · exact (by omega : (4 : ℕ) ≠ 5) h.1 |>.elim
  | bdAll b ψ ih =>
    intro φ₂ t₁ t₂ h
    cases φ₂ <;> simp only [encodeList, List.cons_append, List.cons.injEq] at h
    · exact (by omega : (5 : ℕ) ≠ 0) h.1 |>.elim
    · exact (by omega : (5 : ℕ) ≠ 1) h.1 |>.elim
    · exact (by omega : (5 : ℕ) ≠ 2) h.1 |>.elim
    · exact (by omega : (5 : ℕ) ≠ 3) h.1 |>.elim
    · exact (by omega : (5 : ℕ) ≠ 4) h.1 |>.elim
    · rcases h with ⟨_, hb, hrest⟩
      obtain ⟨hψ, ht⟩ := ih _ _ _ hrest
      exact ⟨by rw [Fin.ext hb, hψ], ht⟩

theorem encodeList_injective {n : ℕ} : Function.Injective (encodeList (n := n)) := by
  intro φ₁ φ₂ h
  exact (encodeList_injective_aux φ₁ φ₂ [] [] (by simpa using h)).1

/-- Explicit injection `Delta0A n → ℕ` using `Encodable (List ℕ)`. -/
def code {n : ℕ} (φ : Delta0A n) : ℕ := Encodable.encode (encodeList φ)

theorem code_injective {n : ℕ} : Function.Injective (code (n := n)) :=
  Encodable.encode_injective.comp encodeList_injective

instance instCountable (n : ℕ) : Countable (Delta0A n) :=
  Function.Injective.countable (code_injective (n := n))

/-- Convert any `IsD0 n R` predicate into a `Delta0A n` formula realizing `R` everywhere. -/
theorem exists_delta0A_of_isD0 {n : ℕ} {R : (Fin n → ZFSet.{u}) → Prop} (hR : IsD0 n R) :
    ∃ ψ : Delta0A n, ∀ (A : Set ZFSet.{u}) (xs : Fin n → ZFSet.{u}), ψ.Eval A xs ↔ R xs := by
  obtain ⟨φ, hφ, hreal⟩ := hR
  let φ' : Language.set.BoundedFormula Empty n :=
    BoundedFormula.relabel (fun i : Fin n ↦ (Sum.inr i : Empty ⊕ Fin n)) φ
  have hφ' : φ'.IsDelta0 := hφ.relabel _
  refine ⟨ofIsDelta0.{u} hφ', fun A xs ↦ ?_⟩
  rw [eval_ofIsDelta0_zfset A hφ' xs, hreal xs]
  simp only [φ', BoundedFormula.realize_relabel, Formula.Realize]
  have h1 : (Sum.elim Empty.elim (xs ∘ Fin.castAdd 0) ∘
      fun i : Fin n ↦ (Sum.inr i : Empty ⊕ Fin n)) = xs := by
    funext i; rfl
  exact iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) h1 (Subsingleton.elim _ _))

/-- `Delta0A` helper asserting `∃ x ∈ ⋃ p, ψ` (bounded existential over union of a set). -/
def bdExUnion {n : ℕ} (p : Fin n) (ψ : Delta0A (n + 1)) : Delta0A n :=
  bdEx p (bdEx (Fin.last n) (ψ.mapVars (Fin.snoc (fun i : Fin n ↦ i.castSucc.castSucc)
    (Fin.last (n + 1)))))

@[simp] theorem eval_bdExUnion (A : Set ZFSet.{u}) {n : ℕ} (p : Fin n) (ψ : Delta0A (n + 1))
    (xs : Fin n → ZFSet.{u}) :
    (bdExUnion p ψ).Eval A xs ↔
      ∃ t, t ∈ xs p ∧ ∃ z, z ∈ t ∧ ψ.Eval A (Fin.snoc xs z) := by
  simp only [bdExUnion, eval_bdEx, Fin.snoc_last, mapVars_eval]
  refine exists_congr fun t ↦ and_congr Iff.rfl (exists_congr fun z ↦ and_congr Iff.rfl ?_)
  have hcomp : Fin.snoc (Fin.snoc xs t) z ∘
      Fin.snoc (fun i : Fin n ↦ i.castSucc.castSucc) (Fin.last (n + 1)) =
      Fin.snoc xs z := by
    funext idx
    cases idx using Fin.lastCases <;> simp
  rw [hcomp]

/-- `a` is in the union of `pair a b`, witnessed by `{a} ∈ pair a b`. -/
theorem exists_mem_pair_left (a b : ZFSet.{u}) : ∃ t ∈ pair a b, a ∈ t :=
  ⟨{a}, by simp [pair], by simp⟩

/-- `b` is in the union of `pair a b`, witnessed by `{a, b} ∈ pair a b`. -/
theorem exists_mem_pair_right (a b : ZFSet.{u}) : ∃ t ∈ pair a b, b ∈ t :=
  ⟨{a, b}, by simp [pair], by simp⟩

end Delta0A

/-! ### 2. Built-in `Delta0A` Primitives and Amenable $J$-Structures -/

/-- `Delta0A 4` formula asserting `isStagePair(ν, F, S, R)`. -/
noncomputable def d0AIsStagePair : Delta0A 4 :=
  (Delta0A.exists_delta0A_of_isD0 isD0_isStagePair.{u}).choose

theorem eval_d0A_isStagePair (A : Set ZFSet.{u}) {ν F S R : ZFSet.{u}} :
    d0AIsStagePair.{u}.Eval A ![ν, F, S, R] ↔
      ∃ o : Ordinal.{u}, ν = o.toZFSet ∧ F = sOrdSeq o ∧ S = sStage o ∧ R = sOrder o :=
  ((Delta0A.exists_delta0A_of_isD0 isD0_isStagePair.{u}).choose_spec A ![ν, F, S, R]).trans
    isStagePair_iff

/-- `Delta0A 3` formula asserting `p = pair a b`. -/
noncomputable def d0AEqPair : Delta0A 3 :=
  (Delta0A.exists_delta0A_of_isD0 isD0_eq_pair.{u}).choose

theorem eval_d0A_eq_pair (A : Set ZFSet.{u}) {p a b : ZFSet.{u}} :
    d0AEqPair.{u}.Eval A ![p, a, b] ↔ p = pair a b :=
  (Delta0A.exists_delta0A_of_isD0 isD0_eq_pair.{u}).choose_spec A ![p, a, b]

/-- `Delta0A 3` formula asserting `pair a b ∈ R`. -/
noncomputable def d0APairMem : Delta0A 3 :=
  (Delta0A.exists_delta0A_of_isD0 isD0_pair_mem.{u}).choose

theorem eval_d0A_pair_mem (A : Set ZFSet.{u}) {a b R : ZFSet.{u}} :
    d0APairMem.{u}.Eval A ![a, b, R] ↔ pair a b ∈ R :=
  (Delta0A.exists_delta0A_of_isD0 isD0_pair_mem.{u}).choose_spec A ![a, b, R]

/-- `Delta0A 1` formula asserting `x.IsOrdinal`. -/
noncomputable def d0AIsOrdinal : Delta0A 1 :=
  (Delta0A.exists_delta0A_of_isD0 isD0_isOrdinal.{u}).choose

theorem eval_d0A_isOrdinal (A : Set ZFSet.{u}) {x : ZFSet.{u}} :
    d0AIsOrdinal.{u}.Eval A ![x] ↔ x.IsOrdinal :=
  (Delta0A.exists_delta0A_of_isD0 isD0_isOrdinal.{u}).choose_spec A ![x]

/-- `IsAmenable ρ A` asserts that `A ⊆ jensen ρ` and `u.sep (· ∈ A) ∈ jensen ρ` for every
`u ∈ jensen ρ`. -/
def IsAmenable (ρ : Ordinal.{u}) (A : Set ZFSet.{u}) : Prop :=
  (∀ x ∈ A, x ∈ jensen ρ) ∧ ∀ u ∈ jensen ρ, u.sep (· ∈ A) ∈ jensen ρ

theorem isAmenable_empty (ρ : Ordinal.{u}) : IsAmenable ρ ∅ := by
  refine ⟨fun _ hx ↦ hx.elim, fun u hu ↦ ?_⟩
  have hsep : u.sep (· ∈ (∅ : Set ZFSet.{u})) = ∅ := by ext x; simp
  rw [hsep]
  by_cases hρ : 0 < ρ
  · exact Ordinal.toZFSet_zero ▸ toZFSet_mem_jensen_iff.mpr
      (Ordinal.isSuccLimit_mul_left Ordinal.isSuccLimit_omega0 hρ).pos
  · have h0 : ρ = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hρ)
    rw [h0, jensen_zero] at hu
    exact (notMem_empty _ hu).elim

/-- Every element of `jensen ρ` (`0 < ρ`) belongs to `sStage ν` for some `ν < ω * ρ`. -/
theorem exists_sStage_of_mem_jensen {ρ : Ordinal.{u}} (hρ : 0 < ρ) {x : ZFSet.{u}}
    (hx : x ∈ jensen ρ) : ∃ ν < Ordinal.omega0 * ρ, x ∈ sStage ν := by
  have hlim : IsSuccLimit (Ordinal.omega0 * ρ) :=
    Ordinal.isSuccLimit_mul_left Ordinal.isSuccLimit_omega0 hρ
  rw [← sStage_omega0_mul, sStage_of_isSuccLimit hlim, mem_iUnion] at hx
  obtain ⟨⟨ν, hν⟩, hxν⟩ := hx
  exact ⟨ν, hν, hxν⟩

/-- Any finite tuple of elements of `jensen ρ` (`0 < ρ`) lies in a single `sStage ν`. -/
theorem exists_sStage_of_fin_mem_jensen {ρ : Ordinal.{u}} (hρ : 0 < ρ) {n : ℕ}
    {xs : Fin n → ZFSet.{u}} (hxs : ∀ i, xs i ∈ jensen ρ) :
    ∃ ν < Ordinal.omega0 * ρ, ∀ i, xs i ∈ sStage ν := by
  have hlim : IsSuccLimit (Ordinal.omega0 * ρ) :=
    Ordinal.isSuccLimit_mul_left Ordinal.isSuccLimit_omega0 hρ
  choose νs hνs using fun i ↦ exists_sStage_of_mem_jensen hρ (hxs i)
  refine ⟨Finset.univ.sup νs, ?_, fun i ↦
    sStage_subset_of_le (Finset.le_sup (Finset.mem_univ i)) (hνs i).2⟩
  exact (Finset.sup_lt_iff hlim.pos).mpr fun i _ ↦ (hνs i).1

/-- Universe-level realization of `toDelta0WithSet` when parameters lie in a transitive set `S`. -/
theorem realize_toDelta0WithSet_zfset {S A' : ZFSet.{u}} {A : Set ZFSet.{u}}
    (hS : S.IsTransitive) (hA' : ∀ x ∈ S, x ∈ A' ↔ x ∈ A)
    {n : ℕ} (φ : Delta0A n) {xs : Fin n → ZFSet.{u}} (hxs : ∀ i, xs i ∈ S) :
    φ.toDelta0WithSet.Realize Empty.elim (Fin.snoc xs A') ↔ φ.Eval A xs := by
  induction φ with
  | falsum => simp [Delta0A.toDelta0WithSet]
  | eq i j => simp [Delta0A.toDelta0WithSet, BoundedFormula.realize_bdEqual]
  | mem i j =>
    simp only [Delta0A.toDelta0WithSet, Term.realize_bdMem, Term.realize_var,
      Sum.elim_inr, Fin.snoc_castSucc, Delta0A.eval_mem]
    rfl
  | pred i =>
    simp only [Delta0A.toDelta0WithSet, Term.realize_bdMem, Term.realize_var,
      Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last, Delta0A.eval_pred]
    exact hA' (xs i) (hxs i)
  | imp φ₁ φ₂ ih₁ ih₂ =>
    simp only [Delta0A.toDelta0WithSet, BoundedFormula.realize_imp, Delta0A.eval_imp,
      ih₁ hxs, ih₂ hxs]
  | @bdAll n b ψ ih =>
    simp only [Delta0A.toDelta0WithSet, BoundedFormula.realize_bdAll, Term.realize_var,
      Sum.elim_inr, Fin.snoc_castSucc, mapVars_realize, Delta0A.eval_bdAll]
    refine forall_congr' fun z ↦ imp_congr_right fun hzb ↦ ?_
    have hcomp :
        Fin.snoc (Fin.snoc xs A') z ∘
          Fin.lastCases (Fin.last n).castSucc
            (Fin.lastCases (Fin.last (n + 1)) (fun i : Fin n ↦ i.castSucc.castSucc)) =
        Fin.snoc (Fin.snoc xs z) A' := by
      funext idx
      cases idx using Fin.lastCases with
      | last => simp
      | cast idx1 =>
        cases idx1 using Fin.lastCases with
        | last => simp
        | cast i => simp
    rw [hcomp]
    refine ih (xs := Fin.snoc xs z) fun idx ↦ ?_
    cases idx using Fin.lastCases with
    | last => simpa using hS.mem_trans hzb (hxs b)
    | cast i => simpa using hxs i

/-- **$\Delta_0(A)$-Separation in Amenable $J_\rho$**: if `0 < ρ` and `IsAmenable ρ A`, then
`jensen ρ` is closed under bounded separation for every `φ : Delta0A (n + 1)`. -/
theorem sep_delta0A_mem_jensen {ρ : Ordinal.{u}} {A : Set ZFSet.{u}}
    (hρ : 0 < ρ) (hA : IsAmenable ρ A) {n : ℕ} (φ : Delta0A (n + 1))
    {u : ZFSet.{u}} (hu : u ∈ jensen ρ) {ps : Fin n → ZFSet.{u}} (hps : ∀ i, ps i ∈ jensen ρ) :
    u.sep (fun z ↦ φ.Eval A (Fin.snoc ps z)) ∈ jensen ρ := by
  obtain ⟨ν, hν, hS⟩ := exists_sStage_of_fin_mem_jensen hρ (xs := Fin.cons u ps)
    (Fin.cases hu hps)
  have huS : u ∈ sStage ν := hS 0
  have hpsS : ∀ i, ps i ∈ sStage ν := fun i ↦ hS i.succ
  have hSJ : sStage ν ∈ jensen ρ := (sStage_sOrder_mem_jensen hν).1
  have hA'J : (sStage ν).sep (· ∈ A) ∈ jensen ρ := hA.2 _ hSJ
  let f : Fin (n + 2) → Fin (n + 2) :=
    Fin.lastCases (Fin.last (n + 1))
      (Fin.lastCases 0 (fun i : Fin n ↦ i.succ.castSucc))
  let ψ : Language.set.BoundedFormula Empty (n + 2) :=
    mapVars f φ.toDelta0WithSet
  have hψD0 : ψ.IsDelta0 := isDelta0_mapVars (Delta0A.isDelta0_toDelta0WithSet φ) f
  let qs : Fin (n + 1) → ZFSet.{u} := Fin.snoc ps ((sStage ν).sep (· ∈ A))
  have hqsJ : ∀ i, qs i ∈ jensen ρ := fun i ↦ by
    cases i using Fin.lastCases with
    | last => simpa [qs] using hA'J
    | cast j => simpa [qs] using hps j
  have hsep_mem := (isRudClosedSet_jensen_of_pos hρ).sep_mem_of_isDelta0 hu hqsJ hψD0
  have hEq : u.sep (fun z ↦ ψ.Realize Empty.elim (Fin.cons z qs)) =
      u.sep (fun z ↦ φ.Eval A (Fin.snoc ps z)) := by
    ext z
    simp only [mem_sep]
    refine and_congr_right fun hzu ↦ ?_
    have hzS : z ∈ sStage ν := (isTransitive_sStage ν).mem_trans hzu huS
    have hcomp : Fin.cons z qs ∘ f = Fin.snoc (Fin.snoc ps z) ((sStage ν).sep (· ∈ A)) := by
      funext idx
      cases idx using Fin.lastCases with
      | last => simp [f, qs]
      | cast idx1 =>
        cases idx1 using Fin.lastCases with
        | last => simp [f]
        | cast i => simp [f, qs]
    simp only [ψ, mapVars_realize, hcomp]
    refine realize_toDelta0WithSet_zfset (isTransitive_sStage ν)
      (fun x hx ↦ by simp [hx]) φ fun idx ↦ ?_
    cases idx using Fin.lastCases with
    | last => simpa using hzS
    | cast i => simpa using hpsS i
  rwa [← hEq]

/-! ### 3. Parameter-Free Strict $\Sigma_1(A)$-Uniformization -/

/-- Parameter-free strict $\Sigma_1(A)$-uniformization kernel `unifDelta0A φ : Delta0A (n + 2)`
for `φ : Delta0A (n + 2)` (interpreting variables `(xs : Fin n, y, z)` and producing a
uniformized relation on `(xs : Fin n, y)` witnessed by a single 6-element stage witness `u`).
Works for every `0 < ρ` (limit or successor) without requiring `HasLevyCollection`. -/
noncomputable def unifDelta0A {n : ℕ} (φ : Delta0A (n + 2)) : Delta0A (n + 2) :=
  -- Outer context `Fin (n + 2)`: `xs` at `0..n-1`, `y` at `n`, `u` at `n+1`.
  -- Bind 6 elements from `u`: `z` (`n+2`), `w` (`n+3`), `ν` (`n+4`), `F` (`n+5`),
  -- `S` (`n+6`), `R` (`n+7`).
  let u0 : Fin (n + 2) := Fin.last (n + 1)
  let u1 : Fin (n + 3) := u0.castSucc
  let u2 : Fin (n + 4) := u1.castSucc
  let u3 : Fin (n + 5) := u2.castSucc
  let u4 : Fin (n + 6) := u3.castSucc
  let u5 : Fin (n + 7) := u4.castSucc
  -- Indices inside `Fin (n + 8)`:
  let idxX (i : Fin n) : Fin (n + 8) :=
    i.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
  let idxY : Fin (n + 8) :=
    (Fin.last n).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
  let idxZ : Fin (n + 8) :=
    (Fin.last (n + 2)).castSucc.castSucc.castSucc.castSucc.castSucc
  let idxW : Fin (n + 8) := (Fin.last (n + 3)).castSucc.castSucc.castSucc.castSucc
  let idxNu : Fin (n + 8) := (Fin.last (n + 4)).castSucc.castSucc.castSucc
  let idxF : Fin (n + 8) := (Fin.last (n + 5)).castSucc.castSucc
  let idxS : Fin (n + 8) := (Fin.last (n + 6)).castSucc
  let idxR : Fin (n + 8) := Fin.last (n + 7)
  -- (1) `isStagePair(ν, F, S, R)`
  let cStage : Delta0A (n + 8) := d0AIsStagePair.{u}.mapVars ![idxNu, idxF, idxS, idxR]
  -- (2) `w = pair y z`
  let cPair : Delta0A (n + 8) := d0AEqPair.{u}.mapVars ![idxW, idxY, idxZ]
  -- (3) `w ∈ S`
  let cMem : Delta0A (n + 8) := Delta0A.mem idxW idxS
  -- (4) `φ(xs, y, z)`
  let cPhi : Delta0A (n + 8) := φ.mapVars (Fin.snoc (Fin.snoc idxX idxY) idxZ)
  -- (5) Minimality of `w` under `R`:
  -- `∀ w' ∈ S, pair w' w ∈ R → ∀ y' ∈ S, ∀ z' ∈ S, w' = pair y' z' → ¬ φ(xs, y', z')`
  let idxW' : Fin (n + 9) := Fin.last (n + 8)
  let cLt : Delta0A (n + 9) :=
    d0APairMem.{u}.mapVars ![idxW', idxW.castSucc, idxR.castSucc]
  let idxW'3 : Fin (n + 11) := idxW'.castSucc.castSucc
  let idxY'3 : Fin (n + 11) := (Fin.last (n + 9)).castSucc
  let idxZ'3 : Fin (n + 11) := Fin.last (n + 10)
  let cEq' : Delta0A (n + 11) := d0AEqPair.{u}.mapVars ![idxW'3, idxY'3, idxZ'3]
  let cPhi' : Delta0A (n + 11) :=
    φ.mapVars (Fin.snoc (Fin.snoc (fun i ↦ (idxX i).castSucc.castSucc.castSucc) idxY'3) idxZ'3)
  let cMin : Delta0A (n + 8) :=
    Delta0A.bdAll idxS
      (Delta0A.imp cLt
        (Delta0A.bdAll idxS.castSucc
          (Delta0A.bdAll idxS.castSucc.castSucc (Delta0A.imp cEq' cPhi'.not))))
  let body : Delta0A (n + 8) := (((cStage.and cPair).and cMem).and cPhi).and cMin
  Delta0A.bdEx u0 (Delta0A.bdEx u1 (Delta0A.bdEx u2
    (Delta0A.bdEx u3 (Delta0A.bdEx u4 (Delta0A.bdEx u5 body)))))

private theorem eval_unifDelta0A_iff {n : ℕ} (φ : Delta0A (n + 2)) (A : Set ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) (y u : ZFSet.{u}) :
    (unifDelta0A.{u} φ).Eval A (Fin.snoc (Fin.snoc xs y) u) ↔
      ∃ z ∈ u, ∃ w ∈ u, ∃ ν ∈ u, ∃ F ∈ u, ∃ S ∈ u, ∃ R ∈ u,
        (∃ o : Ordinal.{u}, ν = o.toZFSet ∧ F = sOrdSeq o ∧ S = sStage o ∧ R = sOrder o) ∧
        w = pair y z ∧ w ∈ S ∧ φ.Eval A (Fin.snoc (Fin.snoc xs y) z) ∧
        ∀ w' ∈ S, pair w' w ∈ R →
          ∀ y' ∈ S, ∀ z' ∈ S, w' = pair y' z' → ¬ φ.Eval A (Fin.snoc (Fin.snoc xs y') z') := by
  simp only [unifDelta0A, Delta0A.eval_bdEx, Delta0A.eval_and, Delta0A.eval_mem,
    Delta0A.eval_bdAll, Delta0A.eval_imp, Delta0A.eval_not, Delta0A.mapVars_eval]
  refine exists_congr fun z ↦ and_congr (by simp) (exists_congr fun w ↦ and_congr (by simp)
    (exists_congr fun ν ↦ and_congr (by simp) (exists_congr fun F ↦ and_congr (by simp)
    (exists_congr fun S ↦ and_congr (by simp) (exists_congr fun R ↦ and_congr (by simp) ?_)))))
  have h1 : ∀ (v : Fin (n + 8) → ZFSet.{u}),
      v = Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
        (Fin.snoc (Fin.snoc xs y) u) z) w) ν) F) S) R →
      ((((d0AIsStagePair.{u}.Eval A (v ∘ ![(Fin.last (n + 4)).castSucc.castSucc.castSucc,
          (Fin.last (n + 5)).castSucc.castSucc, (Fin.last (n + 6)).castSucc, Fin.last (n + 7)]) ∧
        d0AEqPair.{u}.Eval A (v ∘ ![(Fin.last (n + 3)).castSucc.castSucc.castSucc.castSucc,
          (Fin.last n).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc,
          (Fin.last (n + 2)).castSucc.castSucc.castSucc.castSucc.castSucc])) ∧
        v (Fin.last (n + 3)).castSucc.castSucc.castSucc.castSucc ∈ v (Fin.last (n + 6)).castSucc) ∧
        φ.Eval A (v ∘ Fin.snoc (Fin.snoc
          (fun i : Fin n ↦
            i.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc)
          (Fin.last n).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc)
          (Fin.last (n + 2)).castSucc.castSucc.castSucc.castSucc.castSucc)) ∧
        (∀ w' : ZFSet.{u}, w' ∈ v (Fin.last (n + 6)).castSucc →
          d0APairMem.{u}.Eval A (Fin.snoc v w' ∘ ![Fin.last (n + 8),
            (Fin.last (n + 3)).castSucc.castSucc.castSucc.castSucc.castSucc,
            (Fin.last (n + 7)).castSucc]) →
          ∀ y' : ZFSet.{u}, y' ∈ (Fin.snoc v w' : Fin (n + 9) → ZFSet.{u})
              ((Fin.last (n + 6)).castSucc.castSucc) →
          ∀ z' : ZFSet.{u},
            z' ∈ (Fin.snoc (Fin.snoc v w') y' : Fin (n + 10) → ZFSet.{u})
              ((Fin.last (n + 6)).castSucc.castSucc.castSucc) →
          d0AEqPair.{u}.Eval A (Fin.snoc (Fin.snoc (Fin.snoc v w') y') z' ∘
            ![(Fin.last (n + 8)).castSucc.castSucc, (Fin.last (n + 9)).castSucc,
              Fin.last (n + 10)]) →
          ¬ φ.Eval A (Fin.snoc (Fin.snoc (Fin.snoc v w') y') z' ∘
            Fin.snoc (Fin.snoc (fun i : Fin n ↦
              ((i.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
                : Fin (n + 8)).castSucc.castSucc.castSucc))
              (Fin.last (n + 9)).castSucc) (Fin.last (n + 10)))) ↔
      ((∃ o : Ordinal.{u}, ν = o.toZFSet ∧ F = sOrdSeq o ∧ S = sStage o ∧ R = sOrder o) ∧
      w = pair y z ∧ w ∈ S ∧ φ.Eval A (Fin.snoc (Fin.snoc xs y) z) ∧
      ∀ w' ∈ S, pair w' w ∈ R →
        ∀ y' ∈ S, ∀ z' ∈ S, w' = pair y' z' → ¬ φ.Eval A (Fin.snoc (Fin.snoc xs y') z'))) := by
    intro v hv
    subst hv
    have hv1 : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
        (Fin.snoc (Fin.snoc xs y) u) z) w) ν) F) S) R ∘
        ![(Fin.last (n + 4)).castSucc.castSucc.castSucc,
          (Fin.last (n + 5)).castSucc.castSucc, (Fin.last (n + 6)).castSucc, Fin.last (n + 7)] =
        ![ν, F, S, R] := by
      funext i; match i with | 0 | 1 | 2 | 3 => simp
    have hv2 : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
        (Fin.snoc (Fin.snoc xs y) u) z) w) ν) F) S) R ∘
        ![(Fin.last (n + 3)).castSucc.castSucc.castSucc.castSucc,
          (Fin.last n).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc,
          (Fin.last (n + 2)).castSucc.castSucc.castSucc.castSucc.castSucc] = ![w, y, z] := by
      funext i; match i with | 0 | 1 | 2 => simp
    have hv3 : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
        (Fin.snoc (Fin.snoc xs y) u) z) w) ν) F) S) R ∘
        Fin.snoc (Fin.snoc
          (fun i : Fin n ↦
            i.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc)
          (Fin.last n).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc)
          (Fin.last (n + 2)).castSucc.castSucc.castSucc.castSucc.castSucc =
        Fin.snoc (Fin.snoc xs y) z := by
      funext idx
      cases idx using Fin.lastCases with
      | last => simp
      | cast idx1 =>
        cases idx1 using Fin.lastCases with
        | last => simp
        | cast i => simp
    rw [hv1, hv2, hv3, eval_d0A_isStagePair, eval_d0A_eq_pair]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    refine ⟨fun h ↦ ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, fun w' hw' hlt y' hy' z' hz' heq ↦ ?_⟩,
      fun h ↦ ⟨⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2.1⟩, fun w' hw' hlt y' hy' z' hz' heq ↦ ?_⟩⟩
    · have hmin := h.2 w' hw' (by
        have hlt' : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
            (Fin.snoc (Fin.snoc xs y) u) z) w) ν) F) S) R) w' ∘
            ![Fin.last (n + 8),
              (Fin.last (n + 3)).castSucc.castSucc.castSucc.castSucc.castSucc,
              (Fin.last (n + 7)).castSucc] = ![w', w, R] := by
          funext i; match i with | 0 | 1 | 2 => simp
        rw [hlt', eval_d0A_pair_mem]; exact hlt) y' hy' z' hz' (by
        have heq' : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
            (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs y) u) z) w) ν) F) S) R) w') y') z' ∘
            ![(Fin.last (n + 8)).castSucc.castSucc, (Fin.last (n + 9)).castSucc,
              Fin.last (n + 10)] = ![w', y', z'] := by
          funext i; match i with | 0 | 1 | 2 => simp
        rw [heq', eval_d0A_eq_pair]; exact heq)
      have hphi' : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
          (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs y) u) z) w) ν) F) S) R) w') y') z' ∘
          Fin.snoc (Fin.snoc (fun i : Fin n ↦
            ((i.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
              : Fin (n + 8)).castSucc.castSucc.castSucc))
            (Fin.last (n + 9)).castSucc) (Fin.last (n + 10)) =
          Fin.snoc (Fin.snoc xs y') z' := by
        funext idx
        cases idx using Fin.lastCases with
        | last => simp
        | cast idx1 =>
          cases idx1 using Fin.lastCases with
          | last => simp
          | cast i => simp
      rwa [hphi'] at hmin
    · have hlt' : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
          (Fin.snoc (Fin.snoc xs y) u) z) w) ν) F) S) R) w' ∘
          ![Fin.last (n + 8),
            (Fin.last (n + 3)).castSucc.castSucc.castSucc.castSucc.castSucc,
            (Fin.last (n + 7)).castSucc] = ![w', w, R] := by
        funext i; match i with | 0 | 1 | 2 => simp
      rw [hlt', eval_d0A_pair_mem] at hlt
      have heq' : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
          (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs y) u) z) w) ν) F) S) R) w') y') z' ∘
          ![(Fin.last (n + 8)).castSucc.castSucc, (Fin.last (n + 9)).castSucc,
            Fin.last (n + 10)] = ![w', y', z'] := by
        funext i; match i with | 0 | 1 | 2 => simp
      rw [heq', eval_d0A_eq_pair] at heq
      have hphi' : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
          (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs y) u) z) w) ν) F) S) R) w') y') z' ∘
          Fin.snoc (Fin.snoc (fun i : Fin n ↦
            ((i.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
              : Fin (n + 8)).castSucc.castSucc.castSucc))
            (Fin.last (n + 9)).castSucc) (Fin.last (n + 10)) =
          Fin.snoc (Fin.snoc xs y') z' := by
        funext idx
        cases idx using Fin.lastCases with
        | last => simp
        | cast idx1 =>
          cases idx1 using Fin.lastCases with
          | last => simp
          | cast i => simp
      rw [hphi']
      exact h.2.2.2.2 w' hw' hlt y' hy' z' hz' heq
  exact h1 _ rfl

/-- Soundness of `unifDelta0A`: any witness `u ∈ jensen ρ` yields a witness `z ∈ jensen ρ`. -/
theorem unifDelta0A_sound {ρ : Ordinal.{u}} {A : Set ZFSet.{u}} {n : ℕ} (φ : Delta0A (n + 2))
    {xs : Fin n → ZFSet.{u}} {y u : ZFSet.{u}} (hu : u ∈ jensen ρ)
    (h : (unifDelta0A.{u} φ).Eval A (Fin.snoc (Fin.snoc xs y) u)) :
    ∃ z ∈ jensen ρ, φ.Eval A (Fin.snoc (Fin.snoc xs y) z) := by
  obtain ⟨z, hzu, _, _, _, _, _, _, _, _, _, _, _, _, _, hφ, _⟩ :=
    (eval_unifDelta0A_iff φ A xs y u).mp h
  exact ⟨z, (isTransitive_jensen ρ).mem_trans hzu hu, hφ⟩

private lemma pair_mem_components {S a b : ZFSet.{u}} (hS : S.IsTransitive)
    (hp : pair a b ∈ S) : a ∈ S ∧ b ∈ S := by
  have h1 : ({a} : ZFSet.{u}) ∈ S := hS.mem_trans (by simp [pair]) hp
  have h2 : ({a, b} : ZFSet.{u}) ∈ S := hS.mem_trans (by simp [pair]) hp
  exact ⟨hS.mem_trans (by simp) h1, hS.mem_trans (by simp) h2⟩

/-- Uniqueness of `unifDelta0A`: at most one `y ∈ jensen ρ` is selected for a given `xs`. -/
theorem unifDelta0A_unique {ρ : Ordinal.{u}} {A : Set ZFSet.{u}} {n : ℕ} (φ : Delta0A (n + 2))
    {xs : Fin n → ZFSet.{u}} {y₁ y₂ u₁ u₂ : ZFSet.{u}}
    (hu₁ : u₁ ∈ jensen ρ) (hu₂ : u₂ ∈ jensen ρ)
    (h₁ : (unifDelta0A.{u} φ).Eval A (Fin.snoc (Fin.snoc xs y₁) u₁))
    (h₂ : (unifDelta0A.{u} φ).Eval A (Fin.snoc (Fin.snoc xs y₂) u₂)) :
    y₁ = y₂ := by
  obtain ⟨z₁, _, w₁, _, ν₁, hν₁u, F₁, _, S₁, _, R₁, _, ⟨o₁, rfl, rfl, rfl, rfl⟩,
    hw₁, hw₁S, hφ₁, hmin₁⟩ := (eval_unifDelta0A_iff φ A xs y₁ u₁).mp h₁
  obtain ⟨z₂, _, w₂, _, ν₂, hν₂u, F₂, _, S₂, _, R₂, _, ⟨o₂, rfl, rfl, rfl, rfl⟩,
    hw₂, hw₂S, hφ₂, hmin₂⟩ := (eval_unifDelta0A_iff φ A xs y₂ u₂).mp h₂
  have ho₁ : o₁ < Ordinal.omega0 * ρ :=
    toZFSet_mem_jensen_iff.mp ((isTransitive_jensen ρ).mem_trans hν₁u hu₁)
  have ho₂ : o₂ < Ordinal.omega0 * ρ :=
    toZFSet_mem_jensen_iff.mp ((isTransitive_jensen ρ).mem_trans hν₂u hu₂)
  have hw₁J : w₁ ∈ sStage (Ordinal.omega0 * ρ) := sStage_subset_of_le ho₁.le hw₁S
  have hw₂J : w₂ ∈ sStage (Ordinal.omega0 * ρ) := sStage_subset_of_le ho₂.le hw₂S
  have hwo := isWellOrder_sOrder (Ordinal.omega0 * ρ)
  by_cases hlt : pair w₁ w₂ ∈ sOrder (Ordinal.omega0 * ρ)
  · have hlt₂ := sStage_initSeg_sOrder ho₂.le hw₂S hlt
    have ⟨hy₁S, hz₁S⟩ := pair_mem_components (isTransitive_sStage o₂) (hw₁ ▸ hlt₂.1)
    exact (hmin₂ w₁ hlt₂.1 hlt₂.2 y₁ hy₁S z₁ hz₁S hw₁ hφ₁).elim
  · by_cases hgt : pair w₂ w₁ ∈ sOrder (Ordinal.omega0 * ρ)
    · have hlt₁ := sStage_initSeg_sOrder ho₁.le hw₁S hgt
      have ⟨hy₂S, hz₂S⟩ := pair_mem_components (isTransitive_sStage o₁) (hw₂ ▸ hlt₁.1)
      exact (hmin₁ w₂ hlt₁.1 hlt₁.2 y₂ hy₂S z₂ hz₂S hw₂ hφ₂).elim
    · have heq : (⟨w₁, hw₁J⟩ : sStage (Ordinal.omega0 * ρ)) = ⟨w₂, hw₂J⟩ :=
        hwo.trichotomous ⟨w₁, hw₁J⟩ ⟨w₂, hw₂J⟩ hlt hgt
      have hw : w₁ = w₂ := congrArg Subtype.val heq
      rw [hw₁, hw₂] at hw
      exact (pair_injective hw).1

/-- Existence + uniqueness of `unifDelta0A` for every `0 < ρ` (no `HasLevyCollection` required). -/
theorem unifDelta0A_exists_unique {ρ : Ordinal.{u}} {A : Set ZFSet.{u}} (hρ : 0 < ρ)
    {n : ℕ} (φ : Delta0A (n + 2)) {xs : Fin n → ZFSet.{u}}
    (hex : ∃ y ∈ jensen ρ, ∃ z ∈ jensen ρ, φ.Eval A (Fin.snoc (Fin.snoc xs y) z)) :
    ∃! y : ZFSet.{u}, y ∈ jensen ρ ∧
      ∃ u ∈ jensen ρ, (unifDelta0A.{u} φ).Eval A (Fin.snoc (Fin.snoc xs y) u) := by
  have hrc := isRudClosedSet_jensen_of_pos hρ
  obtain ⟨y₀, hy₀, z₀, hz₀, hφ₀⟩ := hex
  let P : sStage (Ordinal.omega0 * ρ) → Prop := fun w ↦
    ∃ y ∈ jensen ρ, ∃ z ∈ jensen ρ, w.1 = pair y z ∧ φ.Eval A (Fin.snoc (Fin.snoc xs y) z)
  have hw₀J : pair y₀ z₀ ∈ sStage (Ordinal.omega0 * ρ) := by
    rw [sStage_omega0_mul]
    exact hrc.pair_mem hy₀ hz₀
  have hne : Set.Nonempty {w : sStage (Ordinal.omega0 * ρ) | P w} :=
    ⟨⟨pair y₀ z₀, hw₀J⟩, y₀, hy₀, z₀, hz₀, rfl, hφ₀⟩
  have hwo := isWellOrder_sOrder (Ordinal.omega0 * ρ)
  let wMin : sStage (Ordinal.omega0 * ρ) := hwo.wf.min {w | P w} hne
  have hwMinP : P wMin := hwo.wf.min_mem {w | P w} hne
  obtain ⟨y, hyJ, z, hzJ, hwMin_eq, hφy⟩ := hwMinP
  have hwMinJ : wMin.1 ∈ jensen ρ := sStage_omega0_mul ρ ▸ wMin.2
  obtain ⟨o, ho, hwMinS⟩ := exists_sStage_of_mem_jensen hρ hwMinJ
  have hoJ : o.toZFSet ∈ jensen ρ := toZFSet_mem_jensen_iff.mpr ho
  have hFJ : sOrdSeq o ∈ jensen ρ := sOrdSeq_mem_jensen ho
  obtain ⟨hSJ, hRJ⟩ := sStage_sOrder_mem_jensen ho
  let u : ZFSet.{u} := insert z (insert wMin.1 (insert o.toZFSet
    (insert (sOrdSeq o) (insert (sStage o) {sOrder o}))))
  have huJ : u ∈ jensen ρ :=
    hrc.insert_mem hzJ (hrc.insert_mem hwMinJ (hrc.insert_mem hoJ
      (hrc.insert_mem hFJ (hrc.insert_mem hSJ (hrc.singleton_mem hRJ)))))
  have hu_eval : (unifDelta0A.{u} φ).Eval A (Fin.snoc (Fin.snoc xs y) u) :=
    (eval_unifDelta0A_iff φ A xs y u).mpr
      ⟨z, by simp [u], wMin.1, by simp [u], o.toZFSet, by simp [u], sOrdSeq o, by simp [u],
        sStage o, by simp [u], sOrder o, by simp [u], ⟨o, rfl, rfl, rfl, rfl⟩, hwMin_eq, hwMinS,
        hφy, fun w' hw'S hlt y' hy'S z' hz'S hw'eq hφ' ↦ by
          have hw'J : w' ∈ sStage (Ordinal.omega0 * ρ) := sStage_subset_of_le ho.le hw'S
          have hy'J : y' ∈ jensen ρ := sStage_omega0_mul ρ ▸ sStage_subset_of_le ho.le hy'S
          have hz'J : z' ∈ jensen ρ := sStage_omega0_mul ρ ▸ sStage_subset_of_le ho.le hz'S
          have hmem : (⟨w', hw'J⟩ : sStage (Ordinal.omega0 * ρ)) ∈ {w | P w} :=
            ⟨y', hy'J, z', hz'J, hw'eq, hφ'⟩
          exact hwo.wf.not_lt_min {w | P w} hmem (sOrder_subset_of_le ho.le hlt)⟩
  refine ⟨y, ⟨hyJ, u, huJ, hu_eval⟩, fun y' ⟨_, u', hu'J, h'⟩ ↦
    unifDelta0A_unique φ hu'J huJ h' hu_eval⟩

end ZFSet

