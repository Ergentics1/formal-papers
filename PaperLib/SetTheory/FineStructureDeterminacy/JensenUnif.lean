module

public import PaperLib.SetTheory.FineStructureDeterminacy.JensenCondensation

/-!
# $\Sigma_n$ Uniformization on Jensen Stages via the Collection Dichotomy

Establishes the $\Sigma_n$-uniformization half of pillar **C6** of
`ZFSet.godel_jensen_fine_structure` under standard Lean axioms: for every ordinal `α > 0` and
every `n ≥ 1`,
every $\Sigma_n$-definable binary relation over `(jensen α, ∈)` admits a $\Sigma_n$-definable
uniformizing function over `(jensen α, ∈)`.

## Proof outline
1. **Bound-variable reindexing (`ZFSet.mapVars`) and syntactic Lévy negation**:
   define structural reindexing of `Language.set.BoundedFormula Empty n` preserving `IsDelta0`,
   `IsLevySigma`, and `IsLevyPi`, plus parameter substitution `ZFSet.substParams` (yielding
   `ZFSet.mem_jensen_add_one_of_realize`) and mutual negation duality between `IsLevySigma n` and
   `IsLevyPi n`.
2. **Exact `IsLevySigma n`-Collection dichotomy on `jensen α`**:
   - **Branch A (`¬ HasLevyCollection α n`)**: using a cofinal family of stages `sStage ν`
     indexed by the collection-failure domain `b ∈ jensen α`, every first-order formula over
     `jensen α` is equivalent to an `IsLevySigma n` formula (with fixed parameters from `jensen α`).
   - **Branch B (`HasLevyCollection α (k + 1)`)**: every `IsLevySigma (k + 1)` formula is
     equivalent over `jensen α` to a strict prenex formula `∃ z, θ(z, xs)` with `θ.IsLevyPi k`,
     using zero extra parameters.
3. **$\Sigma_n$-Uniformization (`ZFSet.hasSigmaUniformization_jensen_aux`)**:
   - In **Branch B**, stage-bounded `<_L`-minimization of the witness pair `pair y z` produces a
     **parameter-free** `IsLevySigma (k + 1)` uniformizing formula
     (`ZFSet.exists_paramFree_sigmaUnif_of_hasLevyCollection`).
   - In **Branch A**, direct `<_L`-minimization via `phiGlobalWL` is first-order, hence translates
     to `IsLevySigma n`.

## Main declarations
* `ZFSet.mapVars`, `ZFSet.substParams`, `ZFSet.mem_jensen_add_one_of_realize`,
  `ZFSet.exists_isLevyPi_not_of_isLevySigma`, `ZFSet.exists_isLevySigma_not_of_isLevyPi`,
  `ZFSet.HasLevyCollection`, `ZFSet.exists_isLevySigma_equiv_of_not_hasLevyCollection`,
  `ZFSet.exists_isLevyPi_ex_of_hasLevyCollection`,
  `ZFSet.exists_paramFree_sigmaUnif_of_hasLevyCollection`,
  `ZFSet.hasSigmaUniformization_jensen_aux`.
-/

@[expose] public section

universe u

open scoped FirstOrder Ordinal
open FirstOrder FirstOrder.Language Order Ordinal

namespace ZFSet

open PaperLib.SetTheory.FineStructureDeterminacy

/-! ### 1. Bound-Variable Reindexing, Parameter Substitution, and Lévy Negation -/

/-- Lift a bound-variable reindexing map `f : Fin n → Fin m` under one binder. -/
def liftMapFin {n m : ℕ} (f : Fin n → Fin m) : Fin (n + 1) → Fin (m + 1) :=
  Fin.snoc (fun i ↦ (f i).castSucc) (Fin.last m)

@[simp] theorem liftMapFin_castSucc {n m : ℕ} (f : Fin n → Fin m) (i : Fin n) :
    liftMapFin f i.castSucc = (f i).castSucc :=
  Fin.snoc_castSucc _ _ _

@[simp] theorem liftMapFin_last {n m : ℕ} (f : Fin n → Fin m) :
    liftMapFin f (Fin.last n) = Fin.last m :=
  Fin.snoc_last _ _

/-- Structural bound-variable reindexing for `Language.set.BoundedFormula Empty n`. -/
def mapVars {n m : ℕ} (f : Fin n → Fin m) :
    Language.set.BoundedFormula Empty n → Language.set.BoundedFormula Empty m
  | .falsum => .falsum
  | .equal t₁ t₂ => .equal (t₁.relabel (Sum.map id f)) (t₂.relabel (Sum.map id f))
  | .rel r ts => .rel r (fun i ↦ (ts i).relabel (Sum.map id f))
  | .imp φ₁ φ₂ => .imp (mapVars f φ₁) (mapVars f φ₂)
  | .all φ => .all (mapVars (liftMapFin f) φ)

@[simp] theorem mapVars_falsum {n m : ℕ} (f : Fin n → Fin m) :
    mapVars f (⊥ : Language.set.BoundedFormula Empty n) = ⊥ := rfl

@[simp] theorem mapVars_equal {n m : ℕ} (f : Fin n → Fin m)
    (t₁ t₂ : Language.set.Term (Empty ⊕ Fin n)) :
    mapVars f (t₁.bdEqual t₂) =
      (t₁.relabel (Sum.map id f)).bdEqual (t₂.relabel (Sum.map id f)) := rfl

@[simp] theorem mapVars_imp {n m : ℕ} (f : Fin n → Fin m)
    (φ₁ φ₂ : Language.set.BoundedFormula Empty n) :
    mapVars f (φ₁.imp φ₂) = (mapVars f φ₁).imp (mapVars f φ₂) := rfl

@[simp] theorem mapVars_all {n m : ℕ} (f : Fin n → Fin m)
    (φ : Language.set.BoundedFormula Empty (n + 1)) :
    mapVars f φ.all = (mapVars (liftMapFin f) φ).all := rfl

@[simp] theorem mapVars_not {n m : ℕ} (f : Fin n → Fin m)
    (φ : Language.set.BoundedFormula Empty n) :
    mapVars f φ.not = (mapVars f φ).not := rfl

@[simp] theorem mapVars_inf {n m : ℕ} (f : Fin n → Fin m)
    (φ₁ φ₂ : Language.set.BoundedFormula Empty n) :
    mapVars f (φ₁ ⊓ φ₂) = mapVars f φ₁ ⊓ mapVars f φ₂ := rfl

@[simp] theorem mapVars_sup {n m : ℕ} (f : Fin n → Fin m)
    (φ₁ φ₂ : Language.set.BoundedFormula Empty n) :
    mapVars f (φ₁ ⊔ φ₂) = mapVars f φ₁ ⊔ mapVars f φ₂ := rfl

@[simp] theorem mapVars_ex {n m : ℕ} (f : Fin n → Fin m)
    (φ : Language.set.BoundedFormula Empty (n + 1)) :
    mapVars f φ.ex = (mapVars (liftMapFin f) φ).ex := rfl

@[simp] theorem mapVars_bdMem {n m : ℕ} (f : Fin n → Fin m)
    (t₁ t₂ : Language.set.Term (Empty ⊕ Fin n)) :
    mapVars f (t₁.bdMem t₂) =
      (t₁.relabel (Sum.map id f)).bdMem (t₂.relabel (Sum.map id f)) := by
  simp only [Term.bdMem_def, Relations.boundedFormula₂, Relations.boundedFormula, mapVars]
  exact congrArg (BoundedFormula.rel memSymb)
    (funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩))

private lemma relabel_liftAt_one_liftMapFin {n m : ℕ} (f : Fin n → Fin m)
    (b : Language.set.Term (Empty ⊕ Fin n)) :
    (b.liftAt 1 n).relabel (Sum.map id (liftMapFin f)) =
      (b.relabel (Sum.map id f)).liftAt 1 m := by
  simp only [Term.liftAt, Term.relabel_relabel]
  refine congrArg (fun g ↦ b.relabel g) (funext fun x ↦ ?_)
  rcases x with e | i
  · exact e.elim
  · simp only [Function.comp_apply, Sum.map_inr, Fin.is_lt, ↓reduceIte]
    exact congrArg Sum.inr (liftMapFin_castSucc f i)

private lemma relabel_last_liftMapFin {n m : ℕ} (f : Fin n → Fin m) :
    ((&(Fin.last n) : Language.set.Term (Empty ⊕ Fin (n + 1))).relabel
      (Sum.map id (liftMapFin f))) = &(Fin.last m) := by
  simp [liftMapFin_last]

@[simp] theorem mapVars_bdAll {n m : ℕ} (f : Fin n → Fin m)
    (b : Language.set.Term (Empty ⊕ Fin n))
    (ψ : Language.set.BoundedFormula Empty (n + 1)) :
    mapVars f (BoundedFormula.bdAll b ψ) =
      BoundedFormula.bdAll (b.relabel (Sum.map id f)) (mapVars (liftMapFin f) ψ) := by
  simp only [BoundedFormula.bdAll_def, mapVars_all, mapVars_imp, mapVars_bdMem,
    relabel_liftAt_one_liftMapFin, relabel_last_liftMapFin]

@[simp] theorem mapVars_bdEx {n m : ℕ} (f : Fin n → Fin m)
    (b : Language.set.Term (Empty ⊕ Fin n))
    (ψ : Language.set.BoundedFormula Empty (n + 1)) :
    mapVars f (BoundedFormula.bdEx b ψ) =
      BoundedFormula.bdEx (b.relabel (Sum.map id f)) (mapVars (liftMapFin f) ψ) := by
  simp only [BoundedFormula.bdEx_def, mapVars_ex, mapVars_inf, mapVars_bdMem,
    relabel_liftAt_one_liftMapFin, relabel_last_liftMapFin]

private lemma term_realize_relabel_map {M : Type*} [Language.set.Structure M]
    {n m : ℕ} (f : Fin n → Fin m) (xs : Fin m → M)
    (t : Language.set.Term (Empty ⊕ Fin n)) :
    (t.relabel (Sum.map id f)).realize (Sum.elim Empty.elim xs) =
      t.realize (Sum.elim Empty.elim (xs ∘ f)) := by
  rw [Term.realize_relabel]
  refine congrArg (fun g ↦ t.realize g) (funext fun x ↦ ?_)
  rcases x with e | i
  · exact e.elim
  · rfl

/-- Realization of `mapVars f φ` over any `Language.set`-structure. -/
@[simp] theorem mapVars_realize {M : Type*} [Language.set.Structure M]
    {n m : ℕ} (f : Fin n → Fin m) (φ : Language.set.BoundedFormula Empty n) (xs : Fin m → M) :
    (mapVars f φ).Realize Empty.elim xs ↔ φ.Realize Empty.elim (xs ∘ f) := by
  induction φ generalizing m with
  | falsum => exact Iff.rfl
  | equal t₁ t₂ =>
    simp only [mapVars, BoundedFormula.Realize, term_realize_relabel_map]
  | rel r ts =>
    simp only [mapVars, BoundedFormula.Realize]
    refine iff_of_eq (congrArg (Structure.RelMap r)
      (funext fun i ↦ term_realize_relabel_map f xs (ts i)))
  | imp φ₁ φ₂ ih₁ ih₂ =>
    simp only [mapVars, BoundedFormula.Realize, ih₁, ih₂]
  | all φ ih =>
    simp only [mapVars, BoundedFormula.Realize]
    refine forall_congr' fun a ↦ (ih (liftMapFin f) (Fin.snoc xs a)).trans ?_
    have hcomp : Fin.snoc xs a ∘ liftMapFin f = Fin.snoc (xs ∘ f) a := by
      funext i
      cases i using Fin.lastCases with
      | last => simp [liftMapFin_last]
      | cast j => simp [liftMapFin_castSucc]
    rw [hcomp]

/-- `IsDelta0` is preserved by `mapVars`. -/
theorem isDelta0_mapVars {n m : ℕ} {φ : Language.set.BoundedFormula Empty n}
    (hφ : φ.IsDelta0) (f : Fin n → Fin m) : (mapVars f φ).IsDelta0 := by
  induction hφ generalizing m with
  | falsum => exact .falsum
  | equal t₁ t₂ => exact .equal _ _
  | mem t₁ t₂ => rw [mapVars_bdMem]; exact .mem _ _
  | imp _ _ ih₁ ih₂ => exact (ih₁ f).imp (ih₂ f)
  | bdAll b _ ih => rw [mapVars_bdAll]; exact .bdAll _ (ih (liftMapFin f))
  | bdEx b _ ih => rw [mapVars_bdEx]; exact .bdEx _ (ih (liftMapFin f))

/-- `IsLevySigmaStep` is preserved by `mapVars` whenever its base predicate is. -/
theorem isLevySigmaStep_mapVars
    {P : ∀ {k : ℕ}, Language.set.BoundedFormula Empty k → Prop}
    (hP : ∀ {k l : ℕ} {ψ : Language.set.BoundedFormula Empty k} (g : Fin k → Fin l),
      P ψ → P (ZFSet.mapVars g ψ))
    {n m : ℕ} {φ : Language.set.BoundedFormula Empty n}
    (hφ : IsLevySigmaStep P φ) (f : Fin n → Fin m) :
    IsLevySigmaStep P (ZFSet.mapVars f φ) := by
  induction hφ generalizing m with
  | of_base hp => exact .of_base (hP f hp)
  | inf _ _ ih₁ ih₂ => exact (ih₁ f).inf (ih₂ f)
  | sup _ _ ih₁ ih₂ => exact (ih₁ f).sup (ih₂ f)
  | bdAll b _ ih => rw [mapVars_bdAll]; exact .bdAll _ (ih (liftMapFin f))
  | bdEx b _ ih => rw [mapVars_bdEx]; exact .bdEx _ (ih (liftMapFin f))
  | ex _ ih => rw [mapVars_ex]; exact (ih (liftMapFin f)).ex

/-- `IsLevyPiStep` is preserved by `mapVars` whenever its base predicate is. -/
theorem isLevyPiStep_mapVars
    {P : ∀ {k : ℕ}, Language.set.BoundedFormula Empty k → Prop}
    (hP : ∀ {k l : ℕ} {ψ : Language.set.BoundedFormula Empty k} (g : Fin k → Fin l),
      P ψ → P (ZFSet.mapVars g ψ))
    {n m : ℕ} {φ : Language.set.BoundedFormula Empty n}
    (hφ : IsLevyPiStep P φ) (f : Fin n → Fin m) :
    IsLevyPiStep P (ZFSet.mapVars f φ) := by
  induction hφ generalizing m with
  | of_base hp => exact .of_base (hP f hp)
  | inf _ _ ih₁ ih₂ => exact (ih₁ f).inf (ih₂ f)
  | sup _ _ ih₁ ih₂ => exact (ih₁ f).sup (ih₂ f)
  | bdAll b _ ih => rw [mapVars_bdAll]; exact .bdAll _ (ih (liftMapFin f))
  | bdEx b _ ih => rw [mapVars_bdEx]; exact .bdEx _ (ih (liftMapFin f))
  | all _ ih => rw [mapVars_all]; exact (ih (liftMapFin f)).all

private lemma isLevy_mapVars_aux (k : ℕ) :
    (∀ {n m : ℕ} {φ : Language.set.BoundedFormula Empty n} (f : Fin n → Fin m),
      IsLevySigma k φ → IsLevySigma k (mapVars f φ)) ∧
    (∀ {n m : ℕ} {φ : Language.set.BoundedFormula Empty n} (f : Fin n → Fin m),
      IsLevyPi k φ → IsLevyPi k (mapVars f φ)) := by
  induction k with
  | zero => exact ⟨fun f h ↦ isDelta0_mapVars h f, fun f h ↦ isDelta0_mapVars h f⟩
  | succ k ih =>
    exact ⟨fun f h ↦ isLevySigmaStep_mapVars (fun g h' ↦ ih.2 g h') h f,
      fun f h ↦ isLevyPiStep_mapVars (fun g h' ↦ ih.1 g h') h f⟩

/-- `IsLevySigma k` is preserved by `mapVars`. -/
theorem isLevySigma_mapVars {k n m : ℕ} {φ : Language.set.BoundedFormula Empty n}
    (hφ : IsLevySigma k φ) (f : Fin n → Fin m) : IsLevySigma k (ZFSet.mapVars f φ) :=
  (isLevy_mapVars_aux k).1 f hφ

/-- `IsLevyPi k` is preserved by `mapVars`. -/
theorem isLevyPi_mapVars {k n m : ℕ} {φ : Language.set.BoundedFormula Empty n}
    (hφ : IsLevyPi k φ) (f : Fin n → Fin m) : IsLevyPi k (ZFSet.mapVars f φ) :=
  (isLevy_mapVars_aux k).2 f hφ

/-- General substitution of bound variables into free parameters and a target bound-variable
context. -/
def substVars {M : Type*} {n m : ℕ} (g : Fin n → M ⊕ Fin m) :
    Language.set.BoundedFormula Empty n → Language.set.BoundedFormula M m
  | .falsum => .falsum
  | .equal t₁ t₂ => .equal (t₁.relabel (Sum.elim Empty.elim g))
      (t₂.relabel (Sum.elim Empty.elim g))
  | .rel r ts => .rel r (fun i ↦ (ts i).relabel (Sum.elim Empty.elim g))
  | .imp φ₁ φ₂ => .imp (substVars g φ₁) (substVars g φ₂)
  | .all φ => .all (substVars
      (Fin.snoc (fun i ↦ Sum.map id Fin.castSucc (g i)) (Sum.inr (Fin.last m))) φ)

private lemma term_realize_substVars {M : Type*} [Language.set.Structure M]
    {n m : ℕ} (g : Fin n → M ⊕ Fin m) (xs : Fin m → M)
    (t : Language.set.Term (Empty ⊕ Fin n)) :
    (t.relabel (Sum.elim Empty.elim g)).realize (Sum.elim id xs) =
      t.realize (Sum.elim Empty.elim (fun i ↦ Sum.elim id xs (g i))) := by
  rw [Term.realize_relabel]
  refine congrArg (fun h ↦ t.realize h) (funext fun x ↦ ?_)
  rcases x with e | i
  · exact e.elim
  · rfl

theorem substVars_realize {M : Type*} [Language.set.Structure M]
    {n m : ℕ} (g : Fin n → M ⊕ Fin m) (φ : Language.set.BoundedFormula Empty n) (xs : Fin m → M) :
    (substVars g φ).Realize id xs ↔
      φ.Realize Empty.elim (fun i ↦ Sum.elim id xs (g i)) := by
  induction φ generalizing m with
  | falsum => exact Iff.rfl
  | equal t₁ t₂ => simp only [substVars, BoundedFormula.Realize, term_realize_substVars]
  | rel r ts =>
    simp only [substVars, BoundedFormula.Realize]
    exact iff_of_eq (congrArg (Structure.RelMap r)
      (funext fun i ↦ term_realize_substVars g xs (ts i)))
  | imp φ₁ φ₂ ih₁ ih₂ => simp only [substVars, BoundedFormula.Realize, ih₁, ih₂]
  | all φ ih =>
    simp only [substVars, BoundedFormula.Realize]
    refine forall_congr' fun a ↦ (ih _ (Fin.snoc xs a)).trans ?_
    have hcomp :
        (fun i ↦ Sum.elim id (Fin.snoc xs a)
          (Fin.snoc (α := fun _ ↦ M ⊕ Fin (m + 1))
            (fun j ↦ Sum.map id Fin.castSucc (g j)) (Sum.inr (Fin.last m)) i)) =
        Fin.snoc (fun i ↦ Sum.elim id xs (g i)) a := by
      funext i
      cases i using Fin.lastCases with
      | last => simp
      | cast j =>
        simp only [Fin.snoc_castSucc]
        cases g j <;> simp
    rw [hcomp]

/-- Substitute parameter tuple `ps : Fin k → M` into slots `1 .. k` of a `(k + 1)`-ary formula,
leaving slot `0` as the single bound variable `0 : Fin 1`. -/
def substParams {M : Type*} {k : ℕ} (ps : Fin k → M)
    (φ : Language.set.BoundedFormula Empty (k + 1)) : Language.set.BoundedFormula M 1 :=
  substVars (Fin.cons (Sum.inr (0 : Fin 1)) (fun i ↦ Sum.inl (ps i))) φ

theorem substParams_realize {M : Type*} [Language.set.Structure M] {k : ℕ} (ps : Fin k → M)
    (φ : Language.set.BoundedFormula Empty (k + 1)) (z : M) :
    (substParams ps φ).Realize id ![z] ↔ φ.Realize Empty.elim (Fin.cons z ps) := by
  rw [substParams, substVars_realize]
  refine iff_of_eq (congrArg (φ.Realize Empty.elim) (funext fun i ↦ ?_))
  cases i using Fin.cases with
  | zero => simp
  | succ j => simp

/-- Any subset `A ⊆ jensen β` defined over `(jensen β, ∈)` by a bounded formula with parameters
in `jensen β` belongs to `jensen (β + 1)`. -/
theorem mem_jensen_add_one_of_realize {β : Ordinal.{u}} {A : ZFSet.{u}}
    (hAsub : A ⊆ jensen β) {k : ℕ} (ps : Fin k → (jensen β : ZFClass.{u}))
    (φ : Language.set.BoundedFormula Empty (k + 1))
    (hdef : ∀ z : (jensen β : ZFClass.{u}), z.1 ∈ A ↔ φ.Realize Empty.elim (Fin.cons z ps)) :
    A ∈ jensen (β + 1) := by
  rw [jensen_add_one]
  refine definablePowerset_subset_rudClosure_insert (jensen β) ?_
  refine mem_definablePowerset_iff_boundedFormula.mpr ⟨hAsub, substParams ps φ, fun z ↦ ?_⟩
  rw [substParams_realize]
  exact hdef z

/-- Mutual syntactic negation duality between `IsLevySigma k` and `IsLevyPi k` over all
`Language.set`-structures. -/
private lemma exists_neg_levy_aux (k : ℕ) :
    (∀ {n : ℕ} (φ : Language.set.BoundedFormula Empty n), IsLevySigma k φ →
      ∃ ψ : Language.set.BoundedFormula Empty n, IsLevyPi k ψ ∧
        ∀ (M : Type u) [Language.set.Structure M] (xs : Fin n → M),
          ψ.Realize Empty.elim xs ↔ ¬ φ.Realize Empty.elim xs) ∧
    (∀ {n : ℕ} (φ : Language.set.BoundedFormula Empty n), IsLevyPi k φ →
      ∃ ψ : Language.set.BoundedFormula Empty n, IsLevySigma k ψ ∧
        ∀ (M : Type u) [Language.set.Structure M] (xs : Fin n → M),
          ψ.Realize Empty.elim xs ↔ ¬ φ.Realize Empty.elim xs) := by
  induction k with
  | zero =>
    refine ⟨fun φ hφ ↦ ⟨φ.not, hφ.not, fun _ _ xs ↦ BoundedFormula.realize_not⟩,
      fun φ hφ ↦ ⟨φ.not, hφ.not, fun _ _ xs ↦ BoundedFormula.realize_not⟩⟩
  | succ k ih =>
    constructor
    · intro n φ hφ
      induction hφ with
      | of_base hp =>
        obtain ⟨ψ, hψS, hψR⟩ := ih.2 _ hp
        exact ⟨ψ, hψS.isLevyPi_succ, hψR⟩
      | inf _ _ ih₁ ih₂ =>
        obtain ⟨ψ₁, h₁, hR₁⟩ := ih₁
        obtain ⟨ψ₂, h₂, hR₂⟩ := ih₂
        refine ⟨ψ₁ ⊔ ψ₂, h₁.sup h₂, fun M _ xs ↦ ?_⟩
        simp only [BoundedFormula.realize_sup, BoundedFormula.realize_inf, hR₁, hR₂, not_and_or]
      | sup _ _ ih₁ ih₂ =>
        obtain ⟨ψ₁, h₁, hR₁⟩ := ih₁
        obtain ⟨ψ₂, h₂, hR₂⟩ := ih₂
        refine ⟨ψ₁ ⊓ ψ₂, h₁.inf h₂, fun M _ xs ↦ ?_⟩
        simp only [BoundedFormula.realize_inf, BoundedFormula.realize_sup, hR₁, hR₂, not_or]
      | bdAll b _ ihψ =>
        obtain ⟨ψ', hψ', hR'⟩ := ihψ
        refine ⟨BoundedFormula.bdEx b ψ', hψ'.bdEx b, fun M _ xs ↦ ?_⟩
        simp only [BoundedFormula.realize_bdEx, BoundedFormula.realize_bdAll, hR', not_forall,
          exists_prop]
      | bdEx b _ ihψ =>
        obtain ⟨ψ', hψ', hR'⟩ := ihψ
        refine ⟨BoundedFormula.bdAll b ψ', hψ'.bdAll b, fun M _ xs ↦ ?_⟩
        simp only [BoundedFormula.realize_bdAll, BoundedFormula.realize_bdEx, hR', not_exists,
          not_and]
      | ex _ ihψ =>
        obtain ⟨ψ', hψ', hR'⟩ := ihψ
        refine ⟨ψ'.all, hψ'.all, fun M _ xs ↦ ?_⟩
        simp only [BoundedFormula.realize_all, BoundedFormula.realize_ex, hR', not_exists]
    · intro n φ hφ
      induction hφ with
      | of_base hs =>
        obtain ⟨ψ, hψP, hψR⟩ := ih.1 _ hs
        exact ⟨ψ, hψP.isLevySigma_succ, hψR⟩
      | inf _ _ ih₁ ih₂ =>
        obtain ⟨ψ₁, h₁, hR₁⟩ := ih₁
        obtain ⟨ψ₂, h₂, hR₂⟩ := ih₂
        refine ⟨ψ₁ ⊔ ψ₂, h₁.sup h₂, fun M _ xs ↦ ?_⟩
        simp only [BoundedFormula.realize_sup, BoundedFormula.realize_inf, hR₁, hR₂, not_and_or]
      | sup _ _ ih₁ ih₂ =>
        obtain ⟨ψ₁, h₁, hR₁⟩ := ih₁
        obtain ⟨ψ₂, h₂, hR₂⟩ := ih₂
        refine ⟨ψ₁ ⊓ ψ₂, h₁.inf h₂, fun M _ xs ↦ ?_⟩
        simp only [BoundedFormula.realize_inf, BoundedFormula.realize_sup, hR₁, hR₂, not_or]
      | bdAll b _ ihψ =>
        obtain ⟨ψ', hψ', hR'⟩ := ihψ
        refine ⟨BoundedFormula.bdEx b ψ', hψ'.bdEx b, fun M _ xs ↦ ?_⟩
        simp only [BoundedFormula.realize_bdEx, BoundedFormula.realize_bdAll, hR', not_forall,
          exists_prop]
      | bdEx b _ ihψ =>
        obtain ⟨ψ', hψ', hR'⟩ := ihψ
        refine ⟨BoundedFormula.bdAll b ψ', hψ'.bdAll b, fun M _ xs ↦ ?_⟩
        simp only [BoundedFormula.realize_bdAll, BoundedFormula.realize_bdEx, hR', not_exists,
          not_and]
      | all _ ihψ =>
        obtain ⟨ψ', hψ', hR'⟩ := ihψ
        refine ⟨ψ'.ex, hψ'.ex, fun M _ xs ↦ ?_⟩
        simp only [BoundedFormula.realize_ex, BoundedFormula.realize_all, hR', not_forall]

/-- Every `IsLevySigma k` formula has an equivalent `IsLevyPi k` negation across all structures. -/
theorem exists_isLevyPi_not_of_isLevySigma {k n : ℕ} {φ : Language.set.BoundedFormula Empty n}
    (hφ : IsLevySigma k φ) :
    ∃ ψ : Language.set.BoundedFormula Empty n, IsLevyPi k ψ ∧
      ∀ (M : Type u) [Language.set.Structure M] (xs : Fin n → M),
        ψ.Realize Empty.elim xs ↔ ¬ φ.Realize Empty.elim xs :=
  (exists_neg_levy_aux k).1 φ hφ

/-- Every `IsLevyPi k` formula has an equivalent `IsLevySigma k` negation across all structures. -/
theorem exists_isLevySigma_not_of_isLevyPi {k n : ℕ} {φ : Language.set.BoundedFormula Empty n}
    (hφ : IsLevyPi k φ) :
    ∃ ψ : Language.set.BoundedFormula Empty n, IsLevySigma k ψ ∧
      ∀ (M : Type u) [Language.set.Structure M] (xs : Fin n → M),
        ψ.Realize Empty.elim xs ↔ ¬ φ.Realize Empty.elim xs :=
  (exists_neg_levy_aux k).2 φ hφ

/-! ### 2. Stage-Pair $\Delta_0$ Predicate and the Collection Dichotomy on `jensen α` -/

/-- $\Delta_0$ characterization of the quadruple `(ν, sOrdSeq ν, sStage ν, sOrder ν)`. -/
theorem isD0_isStagePair :
    IsD0 4 (fun xs : Fin 4 → ZFSet.{u} ↦
      IsSOrdSeq (xs 0) (xs 1) ∧
      ∃ p ∈ xs 1, ∃ a b, p = pair a b ∧ a = xs 0 ∧ b = pair (xs 2) (xs 3)) :=
  (isD0_isSOrdSeq.relabel ![0, 1]).and <|
    IsD0.bdEx 1 <| IsD0.bdEx_eq_pair 0 <|
      (IsD0.of_eq 0 3).and (isD0_eq_pair.relabel ![1, 5, 6])

theorem isStagePair_iff {ν F S R : ZFSet.{u}} :
    (IsSOrdSeq ν F ∧ ∃ p ∈ F, ∃ a b, p = pair a b ∧ a = ν ∧ b = pair S R) ↔
      ∃ o : Ordinal.{u}, ν = o.toZFSet ∧ F = sOrdSeq o ∧ S = sStage o ∧ R = sOrder o := by
  constructor
  · rintro ⟨hS, p, hp, a, b, rfl, rfl, rfl⟩
    obtain ⟨o, rfl, rfl⟩ := isSOrdSeq_iff.mp hS
    obtain ⟨_, hEq⟩ := pair_mem_sOrdSeq_iff.mp hp
    obtain ⟨hSEq, hREq⟩ := pair_injective hEq
    exact ⟨o, rfl, rfl, hSEq, hREq⟩
  · rintro ⟨o, rfl, rfl, rfl, rfl⟩
    exact ⟨isSOrdSeq_iff.mpr ⟨o, rfl, rfl⟩, pair o.toZFSet (pair (sStage o) (sOrder o)),
      pair_mem_sOrdSeq_iff.mpr ⟨le_rfl, rfl⟩, o.toZFSet, pair (sStage o) (sOrder o), rfl, rfl, rfl⟩

private lemma relMap_mem_coe_iff {C : ZFClass.{u}} (x y : C) :
    Structure.RelMap (L := Language.set) memSymb ![x, y] ↔ x.1 ∈ y.1 := Iff.rfl

private lemma pair_mem_left_right_tr {C : ZFClass.{u}} (hC : C.IsTransitiveClass)
    {a b : ZFSet.{u}} (hp : pair a b ∈ C) : a ∈ C ∧ b ∈ C := by
  change ({{a}, {a, b}} : ZFSet.{u}) ∈ C at hp
  have h1 : {a} ∈ C := hC.mem_of_mem hp (mem_insert _ _)
  have h2 : {a, b} ∈ C := hC.mem_of_mem hp (mem_insert_iff.mpr (Or.inr (mem_singleton.mpr rfl)))
  exact ⟨hC.mem_of_mem h1 (mem_singleton.mpr rfl),
    hC.mem_of_mem h2 (mem_insert_iff.mpr (Or.inr (mem_singleton.mpr rfl)))⟩

/-- Every `sStage ν` and `sOrder ν` for `ν < ω * α` belongs to `jensen α`. -/
theorem sStage_sOrder_mem_jensen {α ν : Ordinal.{u}} (hν : ν < Ordinal.omega0 * α) :
    sStage ν ∈ jensen α ∧ sOrder ν ∈ jensen α := by
  have htr : ZFClass.IsTransitiveClass (jensen α : ZFClass.{u}) :=
    ZFClass.isTransitiveClass_coe_iff.mpr (isTransitive_jensen α)
  have hF : sOrdSeq ν ∈ jensen α := sOrdSeq_mem_jensen hν
  have hp : pair ν.toZFSet (pair (sStage ν) (sOrder ν)) ∈ jensen α :=
    htr.mem_of_mem hF (pair_mem_sOrdSeq_iff.mpr ⟨le_rfl, rfl⟩)
  exact pair_mem_left_right_tr htr (pair_mem_left_right_tr htr hp).2

/-- Helper translating `IsD0` directly to a `BoundedFormula` realized over `(jensen α, ∈)`. -/
theorem IsD0.exists_boundedFormula_jensen {k : ℕ} {P : (Fin k → ZFSet.{u}) → Prop}
    (hP : IsD0 k P) :
    ∃ θ : Language.set.BoundedFormula Empty k, θ.IsDelta0 ∧
      ∀ (α : Ordinal.{u}) (xs : Fin k → (jensen α : ZFClass.{u})),
        θ.Realize Empty.elim xs ↔ P (fun i ↦ (xs i).1) := by
  obtain ⟨θ, hθD0, hθR⟩ := hP.toBoundedFormula
  refine ⟨θ, hθD0, fun α xs ↦ ?_⟩
  have htr : ZFClass.IsTransitiveClass (jensen α : ZFClass.{u}) :=
    ZFClass.isTransitiveClass_coe_iff.mpr (isTransitive_jensen α)
  have habs := hθD0.realize_subtype_iff htr Empty.elim xs
  have hv : Subtype.val ∘ (Empty.elim : Empty → (jensen α : ZFClass.{u})) = Empty.elim :=
    funext fun e ↦ e.elim
  rw [hv, ← hθR] at habs
  exact habs.symm

/-- Predicate asserting that `(jensen α, ∈)` satisfies `IsLevySigma n`-Collection. -/
def HasLevyCollection (α : Ordinal.{u}) (n : ℕ) : Prop :=
  ∀ (m : ℕ) (ψ : Language.set.BoundedFormula Empty (m + 2))
    (ps : Fin m → (jensen α : ZFClass.{u})) (b : (jensen α : ZFClass.{u})),
    IsLevySigma n ψ →
    (∀ u : (jensen α : ZFClass.{u}), u.1 ∈ b.1 →
      ∃ z : (jensen α : ZFClass.{u}), ψ.Realize Empty.elim (Fin.cons z (Fin.cons u ps))) →
    ∃ w : (jensen α : ZFClass.{u}),
      ∀ u : (jensen α : ZFClass.{u}), u.1 ∈ b.1 →
        ∃ z : (jensen α : ZFClass.{u}), z.1 ∈ w.1 ∧
          ψ.Realize Empty.elim (Fin.cons z (Fin.cons u ps))

/-- **Branch A (Failure of `IsLevySigma n`-Collection)**: if `0 < α`, `1 ≤ n`, and
`¬ HasLevyCollection α n`, then there exists a fixed finite tuple of parameters in `jensen α`
such that EVERY first-order formula over `(jensen α, ∈)` is equivalent to an `IsLevySigma n`
formula with those parameters appended. -/
theorem exists_isLevySigma_equiv_of_not_hasLevyCollection {α : Ordinal.{u}} {n : ℕ}
    (hα : 0 < α) (hn : 1 ≤ n) (hnot : ¬ HasLevyCollection α n) :
    ∃ (r : ℕ) (params : Fin r → (jensen α : ZFClass.{u})),
      ∀ (k : ℕ) (φ : Language.set.BoundedFormula Empty k),
        ∃ ψ : Language.set.BoundedFormula Empty (k + r), IsLevySigma n ψ ∧
          ∀ xs : Fin k → (jensen α : ZFClass.{u}),
            φ.Realize Empty.elim xs ↔ ψ.Realize Empty.elim (Fin.addCases xs params) := by
  unfold HasLevyCollection at hnot
  push Not at hnot
  obtain ⟨m, θ, ps, b, hθS, htot, hnobd⟩ := hnot
  have hlimα : IsSuccLimit (Ordinal.omega0 * α) :=
    Ordinal.isSuccLimit_mul_left Ordinal.isSuccLimit_omega0 hα
  -- Stage predicate IsStage(S) := ∃ ν F R, isStagePair(ν, F, S, R) (arity 1).
  obtain ⟨θSP, hθSP0, hθSPR⟩ := isD0_isStagePair.{u}.exists_boundedFormula_jensen
  -- Order of variables for θSP: ![ν, F, S, R]. Reindex to ![S, ν, F, R] then apply .ex.ex.ex.
  let φStage : Language.set.BoundedFormula Empty 1 :=
    (mapVars ![1, 2, 0, 3] θSP).ex.ex.ex
  have hφStageS : IsLevySigma n φStage := by
    have h1 : IsLevySigma 1 φStage :=
      (((isDelta0_mapVars hθSP0 _).isLevySigma 1).ex).ex.ex
    exact h1.mono hn
  have hφStageR : ∀ S : (jensen α : ZFClass.{u}),
      φStage.Realize Empty.elim ![S] ↔ ∃ o < Ordinal.omega0 * α, S.1 = sStage o := by
    intro S
    simp only [φStage, BoundedFormula.realize_ex, mapVars_realize, hθSPR]
    constructor
    · rintro ⟨ν, F, R, h⟩
      have h1 : IsSOrdSeq ν.1 F.1 ∧
          ∃ p ∈ F.1, ∃ a c, p = pair a c ∧ a = ν.1 ∧ c = pair S.1 R.1 := h
      obtain ⟨o, hν, _, hS, _⟩ := isStagePair_iff.mp h1
      exact ⟨o, toZFSet_mem_jensen_iff.mp (hν ▸ ν.2), hS⟩
    · rintro ⟨o, ho, hS⟩
      obtain ⟨hSJ, hRJ⟩ := sStage_sOrder_mem_jensen ho
      refine ⟨⟨o.toZFSet, toZFSet_mem_jensen_iff.mpr ho⟩,
        ⟨sOrdSeq o, sOrdSeq_mem_jensen ho⟩, ⟨sOrder o, hRJ⟩, ?_⟩
      exact isStagePair_iff.mpr ⟨o, rfl, rfl, hS, rfl⟩
  let r : ℕ := m + 1
  let params : Fin r → (jensen α : ZFClass.{u}) := Fin.cons b ps
  refine ⟨r, params, fun k φ ↦ ?_⟩
  -- Prove simultaneously for φ and ¬ φ by structural induction on φ.
  suffices hboth :
      (∃ ψ₁ : Language.set.BoundedFormula Empty (k + r), IsLevySigma n ψ₁ ∧
        ∀ xs : Fin k → (jensen α : ZFClass.{u}),
          φ.Realize Empty.elim xs ↔ ψ₁.Realize Empty.elim (Fin.addCases xs params)) ∧
      (∃ ψ₂ : Language.set.BoundedFormula Empty (k + r), IsLevySigma n ψ₂ ∧
        ∀ xs : Fin k → (jensen α : ZFClass.{u}),
          (¬ φ.Realize Empty.elim xs) ↔ ψ₂.Realize Empty.elim (Fin.addCases xs params)) from
    hboth.1
  induction φ with
  | falsum =>
    refine ⟨⟨⊥, BoundedFormula.isDelta0_bot.isLevySigma n,
        fun _ ↦ by simp [BoundedFormula.Realize]⟩,
      ⟨⊤, BoundedFormula.isDelta0_top.isLevySigma n,
        fun _ ↦ by simp [BoundedFormula.Realize]⟩⟩
  | @equal k₀ t₁ t₂ =>
    let f : Fin k₀ → Fin (k₀ + r) := Fin.castAdd r
    let ψ₁ := mapVars f (t₁.bdEqual t₂)
    have hD0 : ψ₁.IsDelta0 := isDelta0_mapVars (BoundedFormula.IsDelta0.equal t₁ t₂) f
    refine ⟨⟨ψ₁, hD0.isLevySigma n, fun xs ↦ ?_⟩,
      ⟨ψ₁.not, hD0.not.isLevySigma n, fun xs ↦ ?_⟩⟩
    · have hc : Fin.addCases xs params ∘ f = xs := by funext i; simp [f]
      simp only [ψ₁, mapVars_realize, hc]; exact Iff.rfl
    · have hc : Fin.addCases xs params ∘ f = xs := by funext i; simp [f]
      simp only [ψ₁, BoundedFormula.realize_not, mapVars_realize, hc]; exact Iff.rfl
  | @rel k₀ l relSym ts =>
    cases relSym
    let f : Fin k₀ → Fin (k₀ + r) := Fin.castAdd r
    have hD0 : (BoundedFormula.rel memSymb ts).IsDelta0 := by
      have hEq : BoundedFormula.rel memSymb ts = (ts 0).bdMem (ts 1) := by
        simp only [Term.bdMem_def, Relations.boundedFormula₂, Relations.boundedFormula]
        exact congrArg (BoundedFormula.rel memSymb)
          (funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩))
      rw [hEq]; exact BoundedFormula.IsDelta0.mem _ _
    let ψ₁ := mapVars f (BoundedFormula.rel memSymb ts)
    have hD0' : ψ₁.IsDelta0 := isDelta0_mapVars hD0 f
    refine ⟨⟨ψ₁, hD0'.isLevySigma n, fun xs ↦ ?_⟩,
      ⟨ψ₁.not, hD0'.not.isLevySigma n, fun xs ↦ ?_⟩⟩
    · have hc : Fin.addCases xs params ∘ f = xs := by funext i; simp [f]
      simp only [ψ₁, mapVars_realize, hc]
    · have hc : Fin.addCases xs params ∘ f = xs := by funext i; simp [f]
      simp only [ψ₁, BoundedFormula.realize_not, mapVars_realize, hc]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    obtain ⟨⟨p₁, hp₁, hR₁⟩, ⟨n₁, hn₁, hRn₁⟩⟩ := ih₁
    obtain ⟨⟨p₂, hp₂, hR₂⟩, ⟨n₂, hn₂, hRn₂⟩⟩ := ih₂
    refine ⟨⟨n₁ ⊔ p₂, hn₁.sup hp₂, fun xs ↦ ?_⟩, ⟨p₁ ⊓ n₂, hp₁.inf hn₂, fun xs ↦ ?_⟩⟩
    · simp only [BoundedFormula.realize_imp, BoundedFormula.realize_sup, ← hRn₁, ← hR₂,
        imp_iff_not_or]
    · simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, ← hR₁, ← hRn₂,
        Classical.not_imp]
  | @all k₀ φ ih =>
    obtain ⟨⟨p, hpS, hpR⟩, ⟨q, hqS, hqR⟩⟩ := ih
    -- Negative case: ¬ (∀ w, φ(xs, w)) ↔ ∃ w, q(xs, w, params).
    -- Reindex q from Fin ((k₀ + 1) + r) to Fin ((k₀ + r) + 1) moving k₀ to last.
    let fNeg : Fin ((k₀ + 1) + r) → Fin ((k₀ + r) + 1) :=
      Fin.addCases (Fin.snoc (fun i : Fin k₀ ↦ (Fin.castAdd r i).castSucc) (Fin.last (k₀ + r)))
        (fun j : Fin r ↦ (Fin.natAdd k₀ j).castSucc)
    let ψNeg : Language.set.BoundedFormula Empty (k₀ + r) := (mapVars fNeg q).ex
    have hψNegS : IsLevySigma n ψNeg := by
      cases n with
      | zero => exact (Nat.not_succ_le_zero 0 hn).elim
      | succ n' => exact (isLevySigma_mapVars hqS fNeg).ex
    have hcomp_snoc : ∀ (xs : Fin k₀ → (jensen α : ZFClass.{u})) (w : (jensen α : ZFClass.{u})),
        Fin.snoc (Fin.addCases xs params) w ∘ fNeg = Fin.addCases (Fin.snoc xs w) params := by
      intro xs w; funext idx
      refine Fin.addCases (m := k₀ + 1) (n := r) (fun i ↦ ?_) (fun j ↦ ?_) idx
      · cases i using Fin.lastCases with
        | last => simp [fNeg]
        | cast i₀ => simp [fNeg]
      · simp only [Function.comp_apply, fNeg, Fin.addCases_right, Fin.snoc_castSucc]
    have hψNegR : ∀ xs : Fin k₀ → (jensen α : ZFClass.{u}),
        (¬ φ.all.Realize Empty.elim xs) ↔ ψNeg.Realize Empty.elim (Fin.addCases xs params) := by
      intro xs
      simp only [ψNeg, BoundedFormula.realize_all, not_forall, BoundedFormula.realize_ex,
        mapVars_realize, hcomp_snoc, ← hqR]
    -- Positive case:
    -- ∀ w, φ(xs, w) ↔ ∀ u ∈ b, ∃ y, φStage(y) ∧ (∃ z ∈ y, θ(z, u, ps)) ∧ ∀ w ∈ y, p(xs, w, params)
    let bTerm : Language.set.Term (Empty ⊕ Fin (k₀ + r)) :=
      Term.var (Sum.inr (Fin.natAdd k₀ (0 : Fin r)))
    let yTerm : Language.set.Term (Empty ⊕ Fin ((k₀ + r) + 2)) :=
      Term.var (Sum.inr (Fin.last ((k₀ + r) + 1)))
    let fStage : Fin 1 → Fin ((k₀ + r) + 2) := fun _ ↦ Fin.last ((k₀ + r) + 1)
    let fTheta : Fin (m + 2) → Fin ((k₀ + r) + 3) :=
      Fin.cons (Fin.last ((k₀ + r) + 2))
        (Fin.cons (Fin.last (k₀ + r)).castSucc.castSucc
          (fun j : Fin m ↦ (Fin.natAdd k₀ j.succ).castSucc.castSucc.castSucc))
    let fPos : Fin ((k₀ + 1) + r) → Fin ((k₀ + r) + 3) :=
      Fin.addCases
        (Fin.snoc (fun i : Fin k₀ ↦ (Fin.castAdd r i).castSucc.castSucc.castSucc)
          (Fin.last ((k₀ + r) + 2)))
        (fun j : Fin r ↦ (Fin.natAdd k₀ j).castSucc.castSucc.castSucc)
    let innerBody : Language.set.BoundedFormula Empty ((k₀ + r) + 2) :=
      (mapVars fStage φStage) ⊓
      (BoundedFormula.bdEx yTerm (mapVars fTheta θ)) ⊓
      (BoundedFormula.bdAll yTerm (mapVars fPos p))
    let ψPos : Language.set.BoundedFormula Empty (k₀ + r) :=
      BoundedFormula.bdAll bTerm innerBody.ex
    have hψPosS : IsLevySigma n ψPos := by
      have h1 : IsLevySigma n innerBody :=
        ((isLevySigma_mapVars hφStageS fStage).inf
          ((isLevySigma_mapVars hθS fTheta).bdEx yTerm)).inf
          ((isLevySigma_mapVars hpS fPos).bdAll yTerm)
      cases n with
      | zero => exact (Nat.not_succ_le_zero 0 hn).elim
      | succ n' => exact h1.ex.bdAll bTerm
    have hψPosR : ∀ xs : Fin k₀ → (jensen α : ZFClass.{u}),
        φ.all.Realize Empty.elim xs ↔ ψPos.Realize Empty.elim (Fin.addCases xs params) := by
      intro xs
      let base : Fin (k₀ + r) → (jensen α : ZFClass.{u}) := Fin.addCases xs params
      have hbVal : bTerm.realize (Sum.elim Empty.elim base) = b := by
        simp [bTerm, base, params]
      have hEval : ψPos.Realize Empty.elim base ↔
          ∀ u : (jensen α : ZFClass.{u}), u.1 ∈ b.1 →
            ∃ y : (jensen α : ZFClass.{u}),
              (∃ o < Ordinal.omega0 * α, y.1 = sStage o) ∧
              (∃ z : (jensen α : ZFClass.{u}), z.1 ∈ y.1 ∧
                θ.Realize Empty.elim (Fin.cons z (Fin.cons u ps))) ∧
              (∀ w : (jensen α : ZFClass.{u}), w.1 ∈ y.1 →
                φ.Realize Empty.elim (Fin.snoc xs w)) := by
        simp only [ψPos, innerBody, BoundedFormula.realize_bdAll, BoundedFormula.realize_ex,
          BoundedFormula.realize_inf, BoundedFormula.realize_bdEx, mapVars_realize,
          relMap_mem_coe_iff, hbVal]
        refine forall_congr' fun u ↦ imp_congr Iff.rfl (exists_congr fun y ↦ ?_)
        have hyVal : yTerm.realize (Sum.elim Empty.elim (Fin.snoc (Fin.snoc base u) y)) = y := by
          simp [yTerm]
        have hSt : (Fin.snoc (Fin.snoc base u) y ∘ fStage) = ![y] :=
          funext fun i ↦ by
            have hi : i = 0 := Subsingleton.elim i 0
            subst hi; simp [fStage]
        have hTh : ∀ z : (jensen α : ZFClass.{u}),
            Fin.snoc (Fin.snoc (Fin.snoc base u) y) z ∘ fTheta = Fin.cons z (Fin.cons u ps) := by
          intro z; funext idx
          cases idx using Fin.cases with
          | zero => simp [fTheta]
          | succ idx1 =>
            cases idx1 using Fin.cases with
            | zero => simp [fTheta]
            | succ j =>
              simp only [Function.comp_apply, fTheta, Fin.cons_succ, Fin.snoc_castSucc, base,
                Fin.addCases_right, params]
        have hPo : ∀ w : (jensen α : ZFClass.{u}),
            Fin.snoc (Fin.snoc (Fin.snoc base u) y) w ∘ fPos =
              Fin.addCases (Fin.snoc xs w) params := by
          intro w; funext idx
          refine Fin.addCases (m := k₀ + 1) (n := r) (fun i ↦ ?_) (fun j ↦ ?_) idx
          · cases i using Fin.lastCases with
            | last => simp [fPos]
            | cast i₀ => simp [fPos, base]
          · simp only [Function.comp_apply, fPos, Fin.addCases_right, Fin.snoc_castSucc, base]
        simp only [hSt, hφStageR y, hyVal, hTh, hPo, ← hpR, and_assoc]
      rw [hEval, BoundedFormula.realize_all]
      constructor
      · intro hall u hub
        obtain ⟨z, hzθ⟩ := htot u hub
        have hzS : z.1 ∈ sStage (Ordinal.omega0 * α) :=
          (ZFSet.ext_iff.mp (sStage_omega0_mul α) z.1).mpr z.2
        rw [sStage_of_isSuccLimit hlimα, mem_iUnion] at hzS
        obtain ⟨⟨o, ho⟩, hzo⟩ := hzS
        exact ⟨⟨sStage o, (sStage_sOrder_mem_jensen ho).1⟩, ⟨o, ho, rfl⟩, ⟨z, hzo, hzθ⟩,
          fun w _ ↦ hall w⟩
      · intro hPsi w₀
        have hw0S : w₀.1 ∈ sStage (Ordinal.omega0 * α) :=
          (ZFSet.ext_iff.mp (sStage_omega0_mul α) w₀.1).mpr w₀.2
        rw [sStage_of_isSuccLimit hlimα, mem_iUnion] at hw0S
        obtain ⟨⟨ν₀, hν₀⟩, hw0ν₀⟩ := hw0S
        -- There must exist u ∈ b whose witness stage y = sStage o has o > ν₀.
        have hexGt : ∃ u : (jensen α : ZFClass.{u}), u.1 ∈ b.1 ∧
            ∃ y : (jensen α : ZFClass.{u}),
              (∃ o < Ordinal.omega0 * α, y.1 = sStage o ∧ ν₀ < o) ∧
              ∀ w : (jensen α : ZFClass.{u}), w.1 ∈ y.1 →
                φ.Realize Empty.elim (Fin.snoc xs w) := by
          by_contra hno
          push Not at hno
          have hSν₀J : sStage ν₀ ∈ jensen α := (sStage_sOrder_mem_jensen hν₀).1
          obtain ⟨u, hub, hnu⟩ := hnobd ⟨sStage ν₀, hSν₀J⟩
          obtain ⟨y, ⟨o, ho, hyEq⟩, ⟨z, hzy, hzθ⟩, hall⟩ := hPsi u hub
          have hgt : ν₀ < o := by
            by_contra hle
            exact hnu z (sStage_subset_of_le (le_of_not_gt hle) (hyEq ▸ hzy)) hzθ
          obtain ⟨w, hwy, hnw⟩ := hno u hub y ⟨o, ho, hyEq, hgt⟩
          exact hnw (hall w hwy)
        obtain ⟨_, _, y, ⟨o, _, hyEq, hlt⟩, hall⟩ := hexGt
        exact hall w₀ (hyEq ▸ sStage_subset_of_le hlt.le hw0ν₀)
    exact ⟨⟨ψPos, hψPosS, hψPosR⟩, ⟨ψNeg, hψNegS, hψNegR⟩⟩

/-- **Branch B (Prenex reduction under `IsLevySigma (k + 1)`-Collection)**: if `0 < α` and
`HasLevyCollection α (k + 1)`, then every `IsLevySigma (k + 1)` formula is equivalent over
`(jensen α, ∈)` to a single existential quantifier `∃ z, θ(xs, z)` with `θ.IsLevyPi k`,
introducing **zero** extra parameters. -/
theorem exists_isLevyPi_ex_of_hasLevyCollection {α : Ordinal.{u}} {k : ℕ}
    (hα : 0 < α) (hColl : HasLevyCollection α (k + 1))
    {m : ℕ} {φ : Language.set.BoundedFormula Empty m} (hφ : IsLevySigma (k + 1) φ) :
    ∃ θ : Language.set.BoundedFormula Empty (m + 1), IsLevyPi k θ ∧
      ∀ xs : Fin m → (jensen α : ZFClass.{u}),
        φ.Realize Empty.elim xs ↔
          ∃ z : (jensen α : ZFClass.{u}), θ.Realize Empty.elim (Fin.snoc xs z) := by
  have hrc : (jensen α).IsRudClosedSet := isRudClosedSet_jensen_of_pos hα
  have h0J : (∅ : ZFSet.{u}) ∈ jensen α := hrc.empty_mem
  have hφStep : IsLevySigmaStep (fun ψ ↦ IsLevyPi k ψ) φ :=
    isLevySigma_succ_iff.mp hφ
  clear hφ
  induction hφStep with
  | @of_base m₀ φ₀ hp =>
    refine ⟨mapVars Fin.castSucc φ₀, isLevyPi_mapVars hp Fin.castSucc, fun xs ↦ ?_⟩
    simp only [mapVars_realize]
    have hcomp : ∀ z : (jensen α : ZFClass.{u}), Fin.snoc xs z ∘ Fin.castSucc = xs :=
      fun z ↦ funext fun i ↦ Fin.snoc_castSucc _ _ _
    simp only [hcomp]
    exact ⟨fun h ↦ ⟨⟨∅, h0J⟩, h⟩, fun ⟨_, h⟩ ↦ h⟩
  | @inf m₀ φ₁ φ₂ _ _ ih₁ ih₂ =>
    obtain ⟨θ₁, hθ₁, hR₁⟩ := ih₁
    obtain ⟨θ₂, hθ₂, hR₂⟩ := ih₂
    -- ∃ w, (∃ z₁ ∈ w, θ₁(xs, z₁)) ∧ (∃ z₂ ∈ w, θ₂(xs, z₂))
    let wTerm : Language.set.Term (Empty ⊕ Fin (m₀ + 1)) := Term.var (Sum.inr (Fin.last m₀))
    let fZ : Fin (m₀ + 1) → Fin (m₀ + 2) :=
      Fin.snoc (fun i : Fin m₀ ↦ i.castSucc.castSucc) (Fin.last (m₀ + 1))
    let θ : Language.set.BoundedFormula Empty (m₀ + 1) :=
      (BoundedFormula.bdEx wTerm (mapVars fZ θ₁)) ⊓ (BoundedFormula.bdEx wTerm (mapVars fZ θ₂))
    refine ⟨θ, ((isLevyPi_mapVars hθ₁ fZ).bdEx wTerm).inf ((isLevyPi_mapVars hθ₂ fZ).bdEx wTerm),
      fun xs ↦ ?_⟩
    have hcomp : ∀ w z : (jensen α : ZFClass.{u}),
        Fin.snoc (Fin.snoc xs w) z ∘ fZ = Fin.snoc xs z := fun w z ↦ by
      funext idx
      cases idx using Fin.lastCases with
      | last => simp [fZ]
      | cast i => simp [fZ]
    have hwVal : ∀ w : (jensen α : ZFClass.{u}),
        wTerm.realize (Sum.elim Empty.elim (Fin.snoc xs w)) = w := fun w ↦ by simp [wTerm]
    rw [BoundedFormula.realize_inf, hR₁, hR₂]
    constructor
    · rintro ⟨⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩⟩
      refine ⟨⟨{z₁.1, z₂.1}, hrc.upair_mem z₁.2 z₂.2⟩, ?_⟩
      simp only [θ, BoundedFormula.realize_inf, BoundedFormula.realize_bdEx, mapVars_realize,
        relMap_mem_coe_iff, hwVal, hcomp]
      exact ⟨⟨z₁, mem_insert z₁.1 {z₂.1}, hz₁⟩,
        ⟨z₂, mem_insert_iff.mpr (Or.inr (mem_singleton.mpr rfl)), hz₂⟩⟩
    · rintro ⟨w, h⟩
      simp only [θ, BoundedFormula.realize_inf, BoundedFormula.realize_bdEx, mapVars_realize,
        hcomp] at h
      exact ⟨let ⟨z₁, _, hz₁⟩ := h.1; ⟨z₁, hz₁⟩, let ⟨z₂, _, hz₂⟩ := h.2; ⟨z₂, hz₂⟩⟩
  | @sup m₀ φ₁ φ₂ _ _ ih₁ ih₂ =>
    obtain ⟨θ₁, hθ₁, hR₁⟩ := ih₁
    obtain ⟨θ₂, hθ₂, hR₂⟩ := ih₂
    refine ⟨θ₁ ⊔ θ₂, hθ₁.sup hθ₂, fun xs ↦ ?_⟩
    simp only [BoundedFormula.realize_sup, hR₁, hR₂, exists_or]
  | @ex m₀ ψ _ ih =>
    obtain ⟨θ, hθ, hR⟩ := ih
    -- ∃ w, ∃ x ∈ w, ∃ z ∈ w, θ(xs, x, z)
    let wTerm1 : Language.set.Term (Empty ⊕ Fin (m₀ + 1)) := Term.var (Sum.inr (Fin.last m₀))
    let wTerm2 : Language.set.Term (Empty ⊕ Fin (m₀ + 2)) :=
      Term.var (Sum.inr (Fin.last m₀).castSucc)
    let fXZ : Fin (m₀ + 2) → Fin (m₀ + 3) :=
      Fin.snoc (Fin.snoc (fun i : Fin m₀ ↦ i.castSucc.castSucc.castSucc)
        (Fin.last (m₀ + 1)).castSucc) (Fin.last (m₀ + 2))
    let θ' : Language.set.BoundedFormula Empty (m₀ + 1) :=
      BoundedFormula.bdEx wTerm1 (BoundedFormula.bdEx wTerm2 (mapVars fXZ θ))
    refine ⟨θ', ((isLevyPi_mapVars hθ fXZ).bdEx wTerm2).bdEx wTerm1, fun xs ↦ ?_⟩
    have hcomp : ∀ w x z : (jensen α : ZFClass.{u}),
        Fin.snoc (Fin.snoc (Fin.snoc xs w) x) z ∘ fXZ =
          Fin.snoc (Fin.snoc xs x) z := fun w x z ↦ by
      funext idx
      cases idx using Fin.lastCases with
      | last => simp [fXZ]
      | cast idx1 =>
        cases idx1 using Fin.lastCases with
        | last => simp [fXZ]
        | cast i => simp [fXZ]
    rw [BoundedFormula.realize_ex]
    simp_rw [hR]
    constructor
    · rintro ⟨x, z, hxz⟩
      refine ⟨⟨{x.1, z.1}, hrc.upair_mem x.2 z.2⟩, ?_⟩
      simp only [θ', BoundedFormula.realize_bdEx, mapVars_realize, relMap_mem_coe_iff, hcomp]
      refine ⟨x, ?_, z, ?_, hxz⟩
      · simp [wTerm1]
      · simp [wTerm2]
    · rintro ⟨w, h⟩
      simp only [θ', BoundedFormula.realize_bdEx, mapVars_realize, hcomp] at h
      obtain ⟨x, _, z, _, hxz⟩ := h
      exact ⟨x, z, hxz⟩
  | @bdEx m₀ b ψ _ ih =>
    obtain ⟨θ, hθ, hR⟩ := ih
    -- ∃ z, ∃ u ∈ b, θ(xs, u, z)
    let b' : Language.set.Term (Empty ⊕ Fin (m₀ + 1)) := b.relabel (Sum.map id Fin.castSucc)
    let fSwap : Fin (m₀ + 2) → Fin (m₀ + 2) :=
      Fin.snoc (Fin.snoc (fun i : Fin m₀ ↦ i.castSucc.castSucc) (Fin.last (m₀ + 1)))
        (Fin.last m₀).castSucc
    let θ' : Language.set.BoundedFormula Empty (m₀ + 1) :=
      BoundedFormula.bdEx b' (mapVars fSwap θ)
    refine ⟨θ', (isLevyPi_mapVars hθ fSwap).bdEx b', fun xs ↦ ?_⟩
    have hcomp : ∀ z u : (jensen α : ZFClass.{u}),
        Fin.snoc (Fin.snoc xs z) u ∘ fSwap = Fin.snoc (Fin.snoc xs u) z := fun z u ↦ by
      funext idx
      cases idx using Fin.lastCases with
      | last => simp [fSwap]
      | cast idx1 =>
        cases idx1 using Fin.lastCases with
        | last => simp [fSwap]
        | cast i => simp [fSwap]
    have hbVal : ∀ z : (jensen α : ZFClass.{u}),
        b'.realize (Sum.elim Empty.elim (Fin.snoc xs z)) = b.realize (Sum.elim Empty.elim xs) := by
      intro z; rw [term_realize_relabel_map]
      have hc : Fin.snoc xs z ∘ Fin.castSucc = xs := funext fun i ↦ Fin.snoc_castSucc _ _ _
      rw [hc]
    simp only [BoundedFormula.realize_bdEx, θ', mapVars_realize, relMap_mem_coe_iff, hbVal,
      hcomp, hR]
    exact ⟨fun ⟨u, hub, z, hθuz⟩ ↦ ⟨z, u, hub, hθuz⟩, fun ⟨z, u, hub, hθuz⟩ ↦ ⟨u, hub, z, hθuz⟩⟩
  | @bdAll m₀ b ψ _ ih =>
    obtain ⟨θ, hθ, hR⟩ := ih
    -- ∀ u ∈ b, ∃ z, θ(xs, u, z) ↔ ∃ w, ∀ u ∈ b, ∃ z ∈ w, θ(xs, u, z) by HasLevyCollection!
    let b' : Language.set.Term (Empty ⊕ Fin (m₀ + 1)) := b.relabel (Sum.map id Fin.castSucc)
    let wTerm : Language.set.Term (Empty ⊕ Fin (m₀ + 2)) :=
      Term.var (Sum.inr (Fin.last m₀).castSucc)
    let fUZ : Fin (m₀ + 2) → Fin (m₀ + 3) :=
      Fin.snoc (Fin.snoc (fun i : Fin m₀ ↦ i.castSucc.castSucc.castSucc)
        (Fin.last (m₀ + 1)).castSucc) (Fin.last (m₀ + 2))
    let θ' : Language.set.BoundedFormula Empty (m₀ + 1) :=
      BoundedFormula.bdAll b' (BoundedFormula.bdEx wTerm (mapVars fUZ θ))
    refine ⟨θ', ((isLevyPi_mapVars hθ fUZ).bdEx wTerm).bdAll b', fun xs ↦ ?_⟩
    have hcomp : ∀ w u z : (jensen α : ZFClass.{u}),
        Fin.snoc (Fin.snoc (Fin.snoc xs w) u) z ∘ fUZ =
          Fin.snoc (Fin.snoc xs u) z := fun w u z ↦ by
      funext idx
      cases idx using Fin.lastCases with
      | last => simp [fUZ]
      | cast idx1 =>
        cases idx1 using Fin.lastCases with
        | last => simp [fUZ]
        | cast i => simp [fUZ]
    have hbVal : ∀ w : (jensen α : ZFClass.{u}),
        b'.realize (Sum.elim Empty.elim (Fin.snoc xs w)) = b.realize (Sum.elim Empty.elim xs) := by
      intro w; rw [term_realize_relabel_map]
      have hc : Fin.snoc xs w ∘ Fin.castSucc = xs := funext fun i ↦ Fin.snoc_castSucc _ _ _
      rw [hc]
    simp only [BoundedFormula.realize_bdAll, θ', BoundedFormula.realize_bdEx, mapVars_realize,
      relMap_mem_coe_iff, hbVal, hcomp, hR]
    constructor
    · intro hall
      -- Apply HasLevyCollection α (k + 1) to θ reindexed to Fin.cons z (Fin.cons u xs).
      let fColl : Fin (m₀ + 2) → Fin (m₀ + 2) :=
        Fin.snoc (Fin.snoc (fun i : Fin m₀ ↦ i.succ.succ) (1 : Fin (m₀ + 2))) (0 : Fin (m₀ + 2))
      have hθCollS : IsLevySigma (k + 1) (mapVars fColl θ) :=
        (isLevyPi_mapVars hθ fColl).isLevySigma_succ
      have hCollComp : ∀ u z : (jensen α : ZFClass.{u}),
          Fin.cons z (Fin.cons u xs) ∘ fColl = Fin.snoc (Fin.snoc xs u) z := fun u z ↦ by
        funext idx
        cases idx using Fin.lastCases with
        | last => simp [fColl]
        | cast idx1 =>
          cases idx1 using Fin.lastCases with
          | last => simp [fColl]
          | cast i => simp [fColl]
      obtain ⟨w, hw⟩ := hColl m₀ (mapVars fColl θ) xs (b.realize (Sum.elim Empty.elim xs))
        hθCollS fun u hub ↦ by
          obtain ⟨z, hz⟩ := hall u hub
          exact ⟨z, by rw [mapVars_realize, hCollComp]; exact hz⟩
      refine ⟨w, fun u hub ↦ ?_⟩
      obtain ⟨z, hzw, hz⟩ := hw u hub
      rw [mapVars_realize, hCollComp] at hz
      exact ⟨z, by simp [wTerm, hzw], hz⟩
    · rintro ⟨w, hw⟩ u hub
      obtain ⟨z, _, hz⟩ := hw u hub
      exact ⟨z, hz⟩

/-! ### 3. $\Sigma_n$-Uniformization on `jensen α` (Pillar C6, Part 1) -/

/-- **Parameter-free $\Sigma_{k+1}$-Uniformization under `HasLevyCollection α (k + 1)`**:
given any `IsLevySigma (k + 1)` formula `φ(y, x, p)`, constructs an `IsLevySigma (k + 1)` formula
`ψ(y, x, p)` with the **exact same parameters** `p` uniformizing `φ` over `(jensen α, ∈)`. -/
theorem exists_paramFree_sigmaUnif_of_hasLevyCollection {α : Ordinal.{u}} {k : ℕ}
    (hα : 0 < α) (hColl : HasLevyCollection α (k + 1))
    {m : ℕ} (φ : Language.set.BoundedFormula Empty (m + 2)) (hφ : IsLevySigma (k + 1) φ) :
    ∃ ψ : Language.set.BoundedFormula Empty (m + 2), IsLevySigma (k + 1) ψ ∧
      (∀ (p : Fin m → (jensen α : ZFClass.{u})) (x y : (jensen α : ZFClass.{u})),
        ψ.Realize Empty.elim (Fin.cons y (Fin.cons x p)) →
        φ.Realize Empty.elim (Fin.cons y (Fin.cons x p))) ∧
      ∀ (p : Fin m → (jensen α : ZFClass.{u})) (x : (jensen α : ZFClass.{u})),
        (∃ y : (jensen α : ZFClass.{u}), φ.Realize Empty.elim (Fin.cons y (Fin.cons x p))) →
        ∃ y : (jensen α : ZFClass.{u}),
          ψ.Realize Empty.elim (Fin.cons y (Fin.cons x p)) ∧
          ∀ y' : (jensen α : ZFClass.{u}),
            ψ.Realize Empty.elim (Fin.cons y' (Fin.cons x p)) → y' = y := by
  have hrc := isRudClosedSet_jensen_of_pos hα
  have hlimα : IsSuccLimit (Ordinal.omega0 * α) :=
    Ordinal.isSuccLimit_mul_left Ordinal.isSuccLimit_omega0 hα
  obtain ⟨θ, hθPi, hθR⟩ := exists_isLevyPi_ex_of_hasLevyCollection hα hColl hφ
  obtain ⟨θNeg, hθNegS, hθNegR⟩ := exists_isLevySigma_not_of_isLevyPi.{u + 1} hθPi
  obtain ⟨φSP, hφSP0, hφSPR⟩ := isD0_isStagePair.{u}.exists_boundedFormula_jensen
  obtain ⟨φPair, hφPair0, hφPairR⟩ := isD0_eq_pair.{u}.exists_boundedFormula_jensen
  obtain ⟨φPM, hφPM0, hφPMR⟩ := isD0_pair_mem.{u}.exists_boundedFormula_jensen
  -- Build ψ(y, x, p) := ∃ z w ν F S R,
  --   isStagePair(ν, F, S, R) ∧ w = pair y z ∧ w ∈ S ∧ θ(y, x, p, z) ∧
  --   ∀ w' ∈ S, ¬ (pair w' w ∈ R) ∨
  --     ∀ y' ∈ S, ∀ z' ∈ S, ¬ (w' = pair y' z') ∨ θNeg(y', x, p, z').
  -- Base context: Fin (m + 2): 0=y, 1=x, i+2=p_i.
  -- After 6 `.ex`s (Fin (m + 8)):
  --   0=y, 1=x, 2..m+1=p, m+2=z, m+3=w, m+4=ν, m+5=F, m+6=S, m+7=R.
  let idxBase (j : Fin (m + 2)) : Fin (m + 8) :=
    j.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
  let idxZ : Fin (m + 8) := (Fin.last (m + 2)).castSucc.castSucc.castSucc.castSucc.castSucc
  let idxW : Fin (m + 8) := (Fin.last (m + 3)).castSucc.castSucc.castSucc.castSucc
  let idxV : Fin (m + 8) := (Fin.last (m + 4)).castSucc.castSucc.castSucc
  let idxF : Fin (m + 8) := (Fin.last (m + 5)).castSucc.castSucc
  let idxS : Fin (m + 8) := (Fin.last (m + 6)).castSucc
  let idxR : Fin (m + 8) := Fin.last (m + 7)
  let idxY : Fin (m + 8) := idxBase 0
  let fSP : Fin 4 → Fin (m + 8) := ![idxV, idxF, idxS, idxR]
  let fPairW : Fin 3 → Fin (m + 8) := ![idxW, idxY, idxZ]
  let fTheta : Fin (m + 3) → Fin (m + 8) := Fin.snoc idxBase idxZ
  let memWS : Language.set.BoundedFormula Empty (m + 8) :=
    (Term.var (Sum.inr idxW)).bdMem (Term.var (Sum.inr idxS))
  -- Inside bdAll S (w' at m+8), bdAll S (y' at m+9), bdAll S (z' at m+10):
  let sTerm0 : Language.set.Term (Empty ⊕ Fin (m + 8)) := Term.var (Sum.inr idxS)
  let sTerm1 : Language.set.Term (Empty ⊕ Fin (m + 9)) := Term.var (Sum.inr idxS.castSucc)
  let sTerm2 : Language.set.Term (Empty ⊕ Fin (m + 10)) := Term.var (Sum.inr idxS.castSucc.castSucc)
  let fLt : Fin 3 → Fin (m + 9) := ![Fin.last (m + 8), idxW.castSucc, idxR.castSucc]
  let fPairW' : Fin 3 → Fin (m + 11) :=
    ![(Fin.last (m + 8)).castSucc.castSucc, (Fin.last (m + 9)).castSucc, Fin.last (m + 10)]
  let fThetaNeg : Fin (m + 3) → Fin (m + 11) :=
    Fin.snoc
      (Fin.cons (Fin.last (m + 9)).castSucc
        (Fin.cons (idxBase 1).castSucc.castSucc.castSucc
          (fun j : Fin m ↦ (idxBase j.succ.succ).castSucc.castSucc.castSucc)))
      (Fin.last (m + 10))
  let minClause : Language.set.BoundedFormula Empty (m + 8) :=
    BoundedFormula.bdAll sTerm0 <|
      (mapVars fLt φPM).not ⊔
      (BoundedFormula.bdAll sTerm1 <| BoundedFormula.bdAll sTerm2 <|
        (mapVars fPairW' φPair).not ⊔ mapVars fThetaNeg θNeg)
  let body : Language.set.BoundedFormula Empty (m + 8) :=
    mapVars fSP φSP ⊓ mapVars fPairW φPair ⊓ memWS ⊓ mapVars fTheta θ ⊓ minClause
  let ψ : Language.set.BoundedFormula Empty (m + 2) := body.ex.ex.ex.ex.ex.ex
  have hψS : IsLevySigma (k + 1) ψ := by
    have h1 : IsLevySigma (k + 1) (mapVars fSP φSP) :=
      (isDelta0_mapVars hφSP0 fSP).isLevySigma (k + 1)
    have h2 : IsLevySigma (k + 1) (mapVars fPairW φPair) :=
      (isDelta0_mapVars hφPair0 fPairW).isLevySigma (k + 1)
    have h3 : IsLevySigma (k + 1) memWS := (BoundedFormula.IsDelta0.mem _ _).isLevySigma (k + 1)
    have h4 : IsLevySigma (k + 1) (mapVars fTheta θ) :=
      (isLevyPi_mapVars hθPi fTheta).isLevySigma_succ
    have h5 : IsLevySigma (k + 1) minClause :=
      (((isDelta0_mapVars hφPM0 fLt).not.isLevySigma (k + 1)).sup <|
        ((((isDelta0_mapVars hφPair0 fPairW').not.isLevySigma (k + 1)).sup
          ((isLevySigma_mapVars hθNegS fThetaNeg).mono (Nat.le_succ k))).bdAll sTerm2).bdAll
            sTerm1).bdAll sTerm0
    exact ((((h1.inf h2).inf h3).inf h4).inf h5).ex.ex.ex.ex.ex.ex
  -- Helper characterization of ψ.Realize:
  have hψR : ∀ (p : Fin m → (jensen α : ZFClass.{u})) (x y : (jensen α : ZFClass.{u})),
      ψ.Realize Empty.elim (Fin.cons y (Fin.cons x p)) ↔
        ∃ z : (jensen α : ZFClass.{u}), ∃ o < Ordinal.omega0 * α,
          pair y.1 z.1 ∈ sStage o ∧
          θ.Realize Empty.elim (Fin.snoc (Fin.cons y (Fin.cons x p)) z) ∧
          ∀ w' : (jensen α : ZFClass.{u}), w'.1 ∈ sStage o →
            pair w'.1 (pair y.1 z.1) ∈ sOrder o →
            ∀ y' z' : (jensen α : ZFClass.{u}), y'.1 ∈ sStage o → z'.1 ∈ sStage o →
              w'.1 = pair y'.1 z'.1 →
              ¬ θ.Realize Empty.elim (Fin.snoc (Fin.cons y' (Fin.cons x p)) z') := by
    intro p x y
    let base : Fin (m + 2) → (jensen α : ZFClass.{u}) := Fin.cons y (Fin.cons x p)
    have hstep : ∀ (z w ν F S R : (jensen α : ZFClass.{u})),
        body.Realize Empty.elim
          (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc base z) w) ν) F) S) R) ↔
          (∃ o : Ordinal.{u}, ν.1 = o.toZFSet ∧ F.1 = sOrdSeq o ∧ S.1 = sStage o ∧
            R.1 = sOrder o) ∧
          w.1 = pair y.1 z.1 ∧ w.1 ∈ S.1 ∧
          θ.Realize Empty.elim (Fin.snoc base z) ∧
          ∀ w' : (jensen α : ZFClass.{u}), w'.1 ∈ S.1 → pair w'.1 w.1 ∈ R.1 →
            ∀ y' z' : (jensen α : ZFClass.{u}), y'.1 ∈ S.1 → z'.1 ∈ S.1 →
              w'.1 = pair y'.1 z'.1 →
              ¬ θ.Realize Empty.elim (Fin.snoc (Fin.cons y' (Fin.cons x p)) z') := by
      intro z w ν F S R
      generalize hEnvDef :
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc base z) w) ν) F) S) R :
          Fin (m + 8) → (jensen α : ZFClass.{u})) = env
      have hEnv : ∀ (j : Fin (m + 2)), env (idxBase j) = base j := fun j ↦ by
        rw [← hEnvDef]; simp only [idxBase, Fin.snoc_castSucc]
      have hEnvZ : env idxZ = z := by
        rw [← hEnvDef]; simp only [idxZ, Fin.snoc_castSucc, Fin.snoc_last]
      have hEnvW : env idxW = w := by
        rw [← hEnvDef]; simp only [idxW, Fin.snoc_castSucc, Fin.snoc_last]
      have hEnvV : env idxV = ν := by
        rw [← hEnvDef]; simp only [idxV, Fin.snoc_castSucc, Fin.snoc_last]
      have hEnvF : env idxF = F := by
        rw [← hEnvDef]; simp only [idxF, Fin.snoc_castSucc, Fin.snoc_last]
      have hEnvS : env idxS = S := by
        rw [← hEnvDef]; simp only [idxS, Fin.snoc_castSucc, Fin.snoc_last]
      have hEnvR : env idxR = R := by
        rw [← hEnvDef]; simp only [idxR, Fin.snoc_last]
      have hEnvY : env idxY = y := by
        simpa [idxY, base] using hEnv 0
      have hThC : env ∘ fTheta = Fin.snoc base z := by
        funext idx
        cases idx using Fin.lastCases with
        | last => simpa [fTheta] using hEnvZ
        | cast j => simpa [fTheta] using hEnv j
      have hSP0 : (env ∘ fSP) 0 = ν := by simp [fSP, hEnvV]
      have hSP1 : (env ∘ fSP) 1 = F := by simp [fSP, hEnvF]
      have hSP2 : (env ∘ fSP) 2 = S := by simp [fSP, hEnvS]
      have hSP3 : (env ∘ fSP) 3 = R := by simp [fSP, hEnvR]
      have hPW0 : (env ∘ fPairW) 0 = w := by simp [fPairW, hEnvW]
      have hPW1 : (env ∘ fPairW) 1 = y := by simp [fPairW, hEnvY]
      have hPW2 : (env ∘ fPairW) 2 = z := by simp [fPairW, hEnvZ]
      have hmemWS : memWS.Realize Empty.elim env ↔ w.1 ∈ S.1 := by
        simp [memWS, Term.realize_bdMem, hEnvW, hEnvS]
      simp only [body, BoundedFormula.realize_inf, mapVars_realize, hφSPR, hφPairR,
        hSP0, hSP1, hSP2, hSP3, hPW0, hPW1, hPW2, isStagePair_iff, hThC, hmemWS, minClause,
        BoundedFormula.realize_bdAll, BoundedFormula.realize_sup, BoundedFormula.realize_not,
        hφPMR, hθNegR, relMap_mem_coe_iff]
      have hMin : (∀ w' : (jensen α : ZFClass.{u}),
          w'.1 ∈ (sTerm0.realize (Sum.elim Empty.elim env)).1 →
          ¬ pair ((Fin.snoc env w' ∘ fLt) 0).1 ((Fin.snoc env w' ∘ fLt) 1).1 ∈
              ((Fin.snoc env w' ∘ fLt) 2).1 ∨
          ∀ y' : (jensen α : ZFClass.{u}),
            y'.1 ∈ (sTerm1.realize (Sum.elim Empty.elim (Fin.snoc env w'))).1 →
            ∀ z' : (jensen α : ZFClass.{u}),
              z'.1 ∈ (sTerm2.realize (Sum.elim Empty.elim (Fin.snoc (Fin.snoc env w') y'))).1 →
              ¬ ((Fin.snoc (Fin.snoc (Fin.snoc env w') y') z' ∘ fPairW') 0).1 =
                  pair ((Fin.snoc (Fin.snoc (Fin.snoc env w') y') z' ∘ fPairW') 1).1
                    ((Fin.snoc (Fin.snoc (Fin.snoc env w') y') z' ∘ fPairW') 2).1 ∨
              ¬ θ.Realize Empty.elim
                  (Fin.snoc (Fin.snoc (Fin.snoc env w') y') z' ∘ fThetaNeg)) ↔
        (∀ w' : (jensen α : ZFClass.{u}), w'.1 ∈ S.1 → pair w'.1 w.1 ∈ R.1 →
          ∀ y' z' : (jensen α : ZFClass.{u}), y'.1 ∈ S.1 → z'.1 ∈ S.1 →
            w'.1 = pair y'.1 z'.1 →
            ¬ θ.Realize Empty.elim (Fin.snoc (Fin.cons y' (Fin.cons x p)) z')) := by
        refine forall_congr' fun w' ↦ ?_
        have hs0 : sTerm0.realize (Sum.elim Empty.elim env) = S := by simp [sTerm0, hEnvS]
        have hlt0 : (Fin.snoc env w' ∘ fLt) 0 = w' := by simp [fLt]
        have hlt1 : (Fin.snoc env w' ∘ fLt) 1 = w := by simp [fLt, hEnvW]
        have hlt2 : (Fin.snoc env w' ∘ fLt) 2 = R := by simp [fLt, hEnvR]
        simp only [hs0, hlt0, hlt1, hlt2, or_iff_not_imp_left, not_not]
        refine imp_congr Iff.rfl (imp_congr Iff.rfl (forall_congr' fun y' ↦ ?_))
        have hs1 : sTerm1.realize (Sum.elim Empty.elim (Fin.snoc env w')) = S := by
          simp [sTerm1, hEnvS]
        rw [hs1, imp_forall_iff]
        refine forall_congr' fun z' ↦ imp_congr Iff.rfl ?_
        have hs2 : sTerm2.realize (Sum.elim Empty.elim (Fin.snoc (Fin.snoc env w') y')) = S := by
          simp [sTerm2, hEnvS]
        have hpw0 : (Fin.snoc (Fin.snoc (Fin.snoc env w') y') z' ∘ fPairW') 0 = w' := by
          simp [fPairW']
        have hpw1 : (Fin.snoc (Fin.snoc (Fin.snoc env w') y') z' ∘ fPairW') 1 = y' := by
          simp [fPairW']
        have hpw2 : (Fin.snoc (Fin.snoc (Fin.snoc env w') y') z' ∘ fPairW') 2 = z' := by
          simp [fPairW']
        have hTN : Fin.snoc (Fin.snoc (Fin.snoc env w') y') z' ∘ fThetaNeg =
            Fin.snoc (Fin.cons y' (Fin.cons x p)) z' := by
          funext idx
          cases idx using Fin.lastCases with
          | last => simp [fThetaNeg]
          | cast idx1 =>
            cases idx1 using Fin.cases with
            | zero => simp [fThetaNeg]
            | succ idx2 =>
              cases idx2 using Fin.cases with
              | zero =>
                simp only [Function.comp_apply, fThetaNeg, Fin.snoc_castSucc, Fin.cons_succ,
                  Fin.cons_zero, hEnv 1]
                rfl
              | succ j =>
                simp only [Function.comp_apply, fThetaNeg, Fin.snoc_castSucc, Fin.cons_succ,
                  hEnv j.succ.succ]
                rfl
        simp only [hs2, hpw0, hpw1, hpw2, hTN]
      rw [hMin]
      tauto
    simp only [ψ, BoundedFormula.realize_ex]
    constructor
    · rintro ⟨z, w, ν, F, S, R, h⟩
      obtain ⟨⟨o, hν, _, hS, hR⟩, hwEq, hwS, hθz, hmin⟩ := (hstep z w ν F S R).mp h
      refine ⟨z, o, toZFSet_mem_jensen_iff.mp (hν ▸ ν.2), hS ▸ hwEq ▸ hwS, hθz,
        fun w' hw' hlt y' z' hy' hz' hEq ↦
          hmin w' (hS.symm ▸ hw') (hR.symm ▸ hwEq.symm ▸ hlt) y' z' (hS.symm ▸ hy')
            (hS.symm ▸ hz') hEq⟩
    · rintro ⟨z, o, ho, hwS, hθz, hmin⟩
      obtain ⟨hSJ, hRJ⟩ := sStage_sOrder_mem_jensen ho
      refine ⟨z, ⟨pair y.1 z.1, hrc.pair_mem y.2 z.2⟩,
        ⟨o.toZFSet, toZFSet_mem_jensen_iff.mpr ho⟩,
        ⟨sOrdSeq o, sOrdSeq_mem_jensen ho⟩, ⟨sStage o, hSJ⟩, ⟨sOrder o, hRJ⟩,
        (hstep _ _ _ _ _ _).mpr ⟨⟨o, rfl, rfl, rfl, rfl⟩, rfl, hwS, hθz, hmin⟩⟩
  refine ⟨ψ, hψS, fun p x y hψxy ↦ ?_, fun p x ⟨y₀, hy₀⟩ ↦ ?_⟩
  · obtain ⟨z, _, _, _, hθz, _⟩ := (hψR p x y).mp hψxy
    exact (hθR _).mpr ⟨z, hθz⟩
  · -- Pick the sOrder (ω * α)-least pair w = pair y z in jensen α with θ(y, x, p, z).
    have hwo : IsWellOrder (jensen α)
        (fun a b : jensen α ↦ pair a.1 b.1 ∈ sOrder (Ordinal.omega0 * α)) := by
      rw [← sStage_omega0_mul α]; exact isWellOrder_sOrder (Ordinal.omega0 * α)
    obtain ⟨z₀, hz₀⟩ := (hθR _).mp hy₀
    let Good : Set (jensen α : ZFClass.{u}) :=
      {w | ∃ y z : (jensen α : ZFClass.{u}), w.1 = pair y.1 z.1 ∧
        θ.Realize Empty.elim (Fin.snoc (Fin.cons y (Fin.cons x p)) z)}
    have hne : Good.Nonempty :=
      ⟨⟨pair y₀.1 z₀.1, hrc.pair_mem y₀.2 z₀.2⟩, y₀, z₀, rfl, hz₀⟩
    let wMin : (jensen α : ZFClass.{u}) := WellFounded.min hwo.wf Good hne
    have hwMinG : wMin ∈ Good := WellFounded.min_mem hwo.wf Good hne
    obtain ⟨yMin, zMin, hwEq, hθMin⟩ := hwMinG
    have hwS : wMin.1 ∈ sStage (Ordinal.omega0 * α) :=
      (ZFSet.ext_iff.mp (sStage_omega0_mul α) wMin.1).mpr wMin.2
    rw [sStage_of_isSuccLimit hlimα, mem_iUnion] at hwS
    obtain ⟨⟨o, ho⟩, hwSo⟩ := hwS
    have hψMin : ψ.Realize Empty.elim (Fin.cons yMin (Fin.cons x p)) := by
      refine (hψR p x yMin).mpr ⟨zMin, o, ho, hwEq ▸ hwSo, hθMin,
        fun w' hw' hlt y' z' _ _ hw'Eq hθ' ↦ ?_⟩
      have hltAll : pair w'.1 wMin.1 ∈ sOrder (Ordinal.omega0 * α) :=
        hwEq.symm ▸ sOrder_subset_of_le ho.le hlt
      exact WellFounded.not_lt_min hwo.wf Good ⟨y', z', hw'Eq, hθ'⟩ hltAll
    refine ⟨yMin, hψMin, fun y' hψ' ↦ ?_⟩
    obtain ⟨z', o', ho', hw'So', hθ', hmin'⟩ := (hψR p x y').mp hψ'
    let w' : (jensen α : ZFClass.{u}) := ⟨pair y'.1 z'.1, hrc.pair_mem y'.2 z'.2⟩
    have hEqW : w' = wMin := by
      by_cases hlt : pair w'.1 wMin.1 ∈ sOrder (Ordinal.omega0 * α)
      · exact (WellFounded.not_lt_min hwo.wf Good ⟨y', z', rfl, hθ'⟩ hlt).elim
      · by_cases hgt : pair wMin.1 w'.1 ∈ sOrder (Ordinal.omega0 * α)
        · -- wMin < w' in sOrder (ω * α), so wMin ∈ sStage o' and pair wMin w' ∈ sOrder o'.
          have hlt_o' : pair wMin.1 w'.1 ∈ sOrder o' :=
            (pair_mem_sOrder_iff_of_le ho'.le hw'So').mp hgt
          have hwMin_o' : wMin.1 ∈ sStage o' :=
            (pair_mem_prod.mp (sOrder_subset_prod o' hlt_o')).1
          have htr_o' := ZFClass.isTransitiveClass_coe_iff.mpr (isTransitive_sStage o')
          have hyMin_o' : yMin.1 ∈ sStage o' := (pair_mem_left_right_tr htr_o' (hwEq ▸ hwMin_o')).1
          have hzMin_o' : zMin.1 ∈ sStage o' := (pair_mem_left_right_tr htr_o' (hwEq ▸ hwMin_o')).2
          exact (hmin' wMin hwMin_o' hlt_o' yMin zMin hyMin_o' hzMin_o' hwEq hθMin).elim
        · exact hwo.trichotomous w' wMin hlt hgt
    exact Subtype.ext (pair_injective (congrArg Subtype.val hEqW |>.trans hwEq)).1

/-- **Pillar C6, Part 1 ($\Sigma_n$-Uniformization over $J_\alpha$)**: for every `0 < α` and
`1 ≤ n`, every `IsLevySigma n` binary relation over `(jensen α, ∈)` is uniformized by an
`IsLevySigma n` binary relation over `(jensen α, ∈)`. -/
theorem hasSigmaUniformization_jensen_aux {α : Ordinal.{u}} {n : ℕ} (hα : 0 < α) (hn : 1 ≤ n) :
    ∀ (k : ℕ) (φ : Language.set.BoundedFormula Empty (k + 2))
      (p : Fin k → (jensen α : ZFClass.{u})), IsLevySigma n φ →
      ∃ (m : ℕ) (ψ : Language.set.BoundedFormula Empty (m + 2))
        (q : Fin m → (jensen α : ZFClass.{u})),
        IsLevySigma n ψ ∧
        (∀ x y : (jensen α : ZFClass.{u}),
          ψ.Realize Empty.elim (Fin.cons y (Fin.cons x q)) →
          φ.Realize Empty.elim (Fin.cons y (Fin.cons x p))) ∧
        ∀ x : (jensen α : ZFClass.{u}),
          (∃ y : (jensen α : ZFClass.{u}), φ.Realize Empty.elim (Fin.cons y (Fin.cons x p))) →
          ∃ y : (jensen α : ZFClass.{u}),
            ψ.Realize Empty.elim (Fin.cons y (Fin.cons x q)) ∧
            ∀ y' : (jensen α : ZFClass.{u}),
              ψ.Realize Empty.elim (Fin.cons y' (Fin.cons x q)) → y' = y := by
  by_cases hColl : HasLevyCollection α n
  · cases n with
    | zero => exact (Nat.not_succ_le_zero 0 hn).elim
    | succ k' =>
      intro k φ p hφ
      obtain ⟨ψ, hψS, hsub, hunif⟩ :=
        exists_paramFree_sigmaUnif_of_hasLevyCollection hα hColl φ hφ
      exact ⟨k, ψ, p, hψS, hsub p, hunif p⟩
  · obtain ⟨r, params, htrans⟩ :=
      exists_isLevySigma_equiv_of_not_hasLevyCollection hα hn hColl
    intro k φ p _
    -- Build first-order formula: φ(y, x, p) ∧ ∀ y', (phiGlobalWL(y', y) → ¬ φ(y', x, p)).
    let fWL : Fin 2 → Fin (k + 3) := ![Fin.last (k + 2), 0]
    let fShift : Fin (k + 2) → Fin (k + 3) :=
      Fin.cons (Fin.last (k + 2)) (fun i : Fin (k + 1) ↦ i.succ.castSucc)
    let φMin : Language.set.BoundedFormula Empty (k + 2) :=
      φ ⊓ ((mapVars fWL phiGlobalWL.{u}).imp (mapVars fShift φ).not).all
    obtain ⟨ψ₀, hψ₀S, hψ₀R⟩ := htrans (k + 2) φMin
    -- Reindex ψ₀ from `Fin ((k + 2) + r)` to `Fin ((k + r) + 2)` keeping 0=y, 1=x, then p, params.
    let fRe : Fin ((k + 2) + r) → Fin ((k + r) + 2) :=
      Fin.addCases
        (Fin.cons (0 : Fin ((k + r) + 2))
          (Fin.cons (1 : Fin ((k + r) + 2))
            (fun i : Fin k ↦ (Fin.castAdd r i).succ.succ)))
        (fun j : Fin r ↦ (Fin.natAdd k j).succ.succ)
    let ψ : Language.set.BoundedFormula Empty ((k + r) + 2) := mapVars fRe ψ₀
    let q : Fin (k + r) → (jensen α : ZFClass.{u}) := Fin.addCases p params
    have hψR : ∀ x y : (jensen α : ZFClass.{u}),
        ψ.Realize Empty.elim (Fin.cons y (Fin.cons x q)) ↔
          φ.Realize Empty.elim (Fin.cons y (Fin.cons x p)) ∧
          ∀ y' : (jensen α : ZFClass.{u}),
            pair y'.1 y.1 ∈ sOrder (Ordinal.omega0 * α) →
            ¬ φ.Realize Empty.elim (Fin.cons y' (Fin.cons x p)) := by
      intro x y
      have hcomp : Fin.cons y (Fin.cons x q) ∘ fRe =
          Fin.addCases (Fin.cons y (Fin.cons x p)) params := by
        funext idx
        refine Fin.addCases (m := k + 2) (n := r) (fun i ↦ ?_) (fun j ↦ ?_) idx
        · cases i using Fin.cases with
          | zero => simp [fRe]
          | succ i1 =>
            cases i1 using Fin.cases with
            | zero => simp [fRe]
            | succ i2 => simp [fRe, q]
        · simp [fRe, q]
      rw [mapVars_realize, hcomp, ← hψ₀R]
      simp only [φMin, BoundedFormula.realize_inf, BoundedFormula.realize_all,
        BoundedFormula.realize_imp, BoundedFormula.realize_not, mapVars_realize]
      refine and_congr Iff.rfl (forall_congr' fun y' ↦ ?_)
      have h1 : Fin.snoc (Fin.cons y (Fin.cons x p)) y' ∘ fWL = ![y', y] := by
        funext i
        match i with
        | 0 => simp [fWL]
        | 1 => simp [fWL]
      have h2 : Fin.snoc (Fin.cons y (Fin.cons x p)) y' ∘ fShift =
          Fin.cons y' (Fin.cons x p) := by
        funext i
        cases i using Fin.cases with
        | zero => simp [fShift]
        | succ j => simp only [Function.comp_apply, fShift, Fin.cons_succ, Fin.snoc_castSucc]
      rw [h1, h2, realize_phiGlobalWL_jensen_iff hα]
    have hwo : IsWellOrder (jensen α)
        (fun a b : jensen α ↦ pair a.1 b.1 ∈ sOrder (Ordinal.omega0 * α)) := by
      rw [← sStage_omega0_mul α]; exact isWellOrder_sOrder (Ordinal.omega0 * α)
    refine ⟨k + r, ψ, q, isLevySigma_mapVars hψ₀S fRe,
      fun x y h ↦ ((hψR x y).mp h).1, fun x ⟨y₀, hy₀⟩ ↦ ?_⟩
    let Sx : Set (jensen α : ZFClass.{u}) :=
      {y | φ.Realize Empty.elim (Fin.cons y (Fin.cons x p))}
    let yMin := WellFounded.min hwo.wf Sx ⟨y₀, hy₀⟩
    have hyMin : ψ.Realize Empty.elim (Fin.cons yMin (Fin.cons x q)) :=
      (hψR x yMin).mpr ⟨WellFounded.min_mem hwo.wf Sx ⟨y₀, hy₀⟩,
        fun y' hlt hφ' ↦ WellFounded.not_lt_min hwo.wf Sx hφ' hlt⟩
    refine ⟨yMin, hyMin, fun y' hψ' ↦ ?_⟩
    obtain ⟨hφ', hmin'⟩ := (hψR x y').mp hψ'
    obtain ⟨hφM, hminM⟩ := (hψR x yMin).mp hyMin
    by_cases hlt : pair y'.1 yMin.1 ∈ sOrder (Ordinal.omega0 * α)
    · exact (hminM y' hlt hφ').elim
    · by_cases hgt : pair yMin.1 y'.1 ∈ sOrder (Ordinal.omega0 * α)
      · exact (hmin' yMin hgt hφM).elim
      · exact hwo.trichotomous y' yMin hlt hgt

end ZFSet
