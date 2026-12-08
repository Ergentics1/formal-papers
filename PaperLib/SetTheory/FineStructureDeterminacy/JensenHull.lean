module

public import PaperLib.SetTheory.FineStructureDeterminacy.JensenUnif

/-!
# Fine-Structural $\Sigma_n$-Skolem Hulls on `jensen α`

This module provides the core fine-structural hull infrastructure used to construct Jensen's
standard parameters `p_n(J_α)` in `JensenParam.lean`:

* `ZFSet.wf_lex_pairwise_gt` — well-foundedness of `List.Lex (· < ·)` on strictly decreasing
  lists of ordinals.
* `ZFSet.InJensenSigmaHull` — fine-structural $\Sigma_n$-Skolem hull membership predicate over
  `(jensen α, ∈)`, together with parameter elimination, rank-wise $\Sigma_1$-definability from
  ordinals `< ω * α`, and Tarski–Vaught / Lévy-elementarity preservation under
  `HasLevyCollection α (k + 1)`.
* `ZFSet.unique_fo_def_of_mem_skolemHull` — unique first-order definability of elements of the
  canonical `<_L`-Skolem hull `skolemHull (jensen α) (sOrder (ω * α)) S` from `S`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Order

universe u

namespace ZFSet

open PaperLib.SetTheory.FineStructureDeterminacy

private lemma relMap_mem_coe_iff {C : ZFClass.{u}} (x y : C) :
    Structure.RelMap (L := Language.set) memSymb ![x, y] ↔ x.1 ∈ y.1 := Iff.rfl

private lemma term_realize_coe_val {H U : ZFSet.{u}} (hHU : H ⊆ U) {m : ℕ}
    (xs : Fin m → (H : ZFClass.{u})) (t : Language.set.Term (Empty ⊕ Fin m)) :
    (t.realize (Sum.elim Empty.elim xs)).1 =
      (t.realize (Sum.elim Empty.elim
        (fun i ↦ (⟨(xs i).1, hHU (xs i).2⟩ : (U : ZFClass.{u}))))).1 := by
  cases t with
  | var v =>
    rcases v with e | i
    · exact e.elim
    · rfl
  | func f _ => exact f.elim

/-! ### 1. Strictly Decreasing Ordinal Lists and Lexicographic Well-Foundedness -/

/-- Lexicographic strict order `List.Lex (· < ·)` is well-founded on strictly decreasing lists
of ordinals. -/
theorem wf_lex_pairwise_gt :
    WellFounded (Subrel (List.Lex (· < ·)) (fun p : List Ordinal.{u} ↦ p.Pairwise (· > ·))) := by
  let R := Subrel (List.Lex (· < ·)) (fun p : List Ordinal.{u} ↦ p.Pairwise (· > ·))
  have hAccBound : ∀ (b : Ordinal.{u}) (p : List Ordinal.{u}) (hp : p.Pairwise (· > ·)),
      (∀ x ∈ p, x < b) → Acc R ⟨p, hp⟩ := by
    intro b
    refine wellFounded_lt.induction b
      (C := fun b ↦ ∀ (p : List Ordinal.{u}) (hp : p.Pairwise (· > ·)),
        (∀ x ∈ p, x < b) → Acc R ⟨p, hp⟩) fun b ihb p hp hpb ↦ ?_
    cases p with
    | nil =>
      exact Acc.intro _ fun q hlex ↦ by rcases q with ⟨q, hq⟩; cases hlex
    | cons a t =>
      have ha : a < b := hpb a (List.mem_cons_self ..)
      have hpair := List.pairwise_cons.mp hp
      have ht : t.Pairwise (· > ·) := hpair.2
      have hta : ∀ x ∈ t, x < a := fun x hx ↦ hpair.1 x hx
      have hAccT : Acc R ⟨t, ht⟩ := ihb a ha t ht hta
      have hstep : ∀ (u : {l : List Ordinal.{u} // l.Pairwise (· > ·)}), Acc R u →
          ∀ (hua : ∀ x ∈ u.1, x < a),
            Acc R ⟨a :: u.1, List.pairwise_cons.mpr ⟨fun x hx ↦ hua x hx, u.2⟩⟩ := by
        intro u hAccU
        induction hAccU with
        | intro u _ ihu =>
          intro hua
          refine Acc.intro _ fun ⟨q, hq⟩ hlex ↦ ?_
          cases hlex with
          | nil => exact Acc.intro _ fun q' h' ↦ by rcases q' with ⟨q', _⟩; cases h'
          | @rel c s _ _ hca =>
            have hqa : ∀ x ∈ c :: s, x < a := by
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hxs
              · exact hca
              · exact lt_trans ((List.pairwise_cons.mp hq).1 x hxs) hca
            exact ihb a ha (c :: s) hq hqa
          | @cons _ s _ hsu =>
            have hpairq := List.pairwise_cons.mp hq
            have hs : s.Pairwise (· > ·) := hpairq.2
            have hsa : ∀ x ∈ s, x < a := fun x hx ↦ hpairq.1 x hx
            exact ihu ⟨s, hs⟩ hsu hsa
      exact hstep ⟨t, ht⟩ hAccT hta
  refine WellFounded.intro fun ⟨p, hp⟩ ↦ ?_
  cases p with
  | nil => exact hAccBound 0 [] hp fun _ h ↦ (List.not_mem_nil h).elim
  | cons a t =>
    refine hAccBound (a + 1) (a :: t) hp fun x hx ↦ ?_
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact Order.lt_succ x
    · exact lt_trans ((List.pairwise_cons.mp hp).1 x hxt) (Order.lt_succ a)

private noncomputable def insertOrdDec (a : Ordinal.{u}) : List Ordinal.{u} → List Ordinal.{u}
  | [] => [a]
  | b :: l =>
    if b < a then a :: b :: l
    else if a = b then b :: l
    else b :: insertOrdDec a l

private lemma mem_insertOrdDec {a x : Ordinal.{u}} {l : List Ordinal.{u}} :
    x ∈ insertOrdDec a l ↔ x = a ∨ x ∈ l := by
  induction l with
  | nil => simp [insertOrdDec]
  | cons b l ih =>
    simp only [insertOrdDec]
    split_ifs with hlt heq
    · simp [List.mem_cons]
    · subst heq; simp only [List.mem_cons]; tauto
    · simp only [List.mem_cons, ih]; tauto

private lemma pairwise_insertOrdDec {a : Ordinal.{u}} {l : List Ordinal.{u}}
    (hl : l.Pairwise (· > ·)) : (insertOrdDec a l).Pairwise (· > ·) := by
  induction l with
  | nil => simp [insertOrdDec]
  | cons b l ih =>
    have hp := List.pairwise_cons.mp hl
    simp only [insertOrdDec]
    split_ifs with hlt heq
    · refine List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, hl⟩
      rcases List.mem_cons.mp hx with rfl | hxl
      · exact hlt
      · exact lt_trans (hp.1 x hxl) hlt
    · exact hl
    · have hab : a < b := lt_of_le_of_ne (not_lt.mp hlt) heq
      refine List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, ih hp.2⟩
      rcases mem_insertOrdDec.mp hx with rfl | hxl
      · exact hab
      · exact hp.1 x hxl

/-- Merge an arbitrary finite list `xs` of ordinals into a strictly decreasing base list `base`,
producing a strictly decreasing list containing exactly `xs ∪ base`. -/
theorem exists_mergeOrdDec (xs : List Ordinal.{u}) {base : List Ordinal.{u}}
    (hb : base.Pairwise (· > ·)) :
    ∃ p : List Ordinal.{u}, p.Pairwise (· > ·) ∧ ∀ x : Ordinal.{u}, x ∈ p ↔ x ∈ xs ∨ x ∈ base := by
  induction xs with
  | nil => exact ⟨base, hb, fun x ↦ by simp⟩
  | cons a xs ih =>
    obtain ⟨p, hpPair, hpMem⟩ := ih
    refine ⟨insertOrdDec a p, pairwise_insertOrdDec hpPair, fun x ↦ ?_⟩
    rw [mem_insertOrdDec, hpMem, List.mem_cons]
    tauto

/-- Two distinct ordinal lists of equal length satisfying `q₁[j] ≤ q₂[j]` pointwise satisfy
`List.Lex (· < ·) q₁ q₂`. -/
theorem list_lex_of_pointwise_le :
    ∀ {q₁ q₂ : List Ordinal.{u}} (hlen : q₁.length = q₂.length),
      (∀ j : Fin q₁.length, q₁.get j ≤ q₂.get ⟨j.1, hlen ▸ j.2⟩) →
      q₁ ≠ q₂ → List.Lex (· < ·) q₁ q₂
  | [], [], _, _, hne => (hne rfl).elim
  | _ :: _, [], hlen, _, _ => (Nat.succ_ne_zero _ hlen).elim
  | [], _ :: _, hlen, _, _ => (Nat.zero_ne_add_one _ hlen).elim
  | a₁ :: t₁, a₂ :: t₂, hlen, hle, hne => by
    have h0 : a₁ ≤ a₂ := hle ⟨0, Nat.zero_lt_succ _⟩
    rcases lt_or_eq_of_le h0 with hlt | rfl
    · exact List.Lex.rel hlt
    · have htne : t₁ ≠ t₂ := fun h ↦ hne (congrArg (a₁ :: ·) h)
      have htlen : t₁.length = t₂.length := Nat.succ.inj hlen
      refine List.Lex.cons (list_lex_of_pointwise_le htlen (fun j ↦ ?_) htne)
      exact hle ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩

/-! ### 2. Fine-Structural $\Sigma_n$-Hull Closure and Parameter Elimination -/

/-- Fine-structural $\Sigma_n$-Skolem hull membership predicate over `(jensen α, ∈)` with
ordinal parameters `< ρ` and finite parameter list `p`. -/
def InJensenSigmaHull (α : Ordinal.{u}) (n : ℕ) (ρ : Ordinal.{u}) (p : List Ordinal.{u})
    (y : ZFSet.{u}) : Prop :=
  ∃ hy : y ∈ jensen α,
    ∃ (r : ℕ) (φ : Language.set.BoundedFormula Empty ((r + p.length) + 1))
      (ξ : Fin r → Ordinal.{u})
      (hξM : ∀ i, (ξ i).toZFSet ∈ jensen α)
      (hpM : ∀ j : Fin p.length, (p.get j).toZFSet ∈ jensen α),
      (∀ i, ξ i < ρ) ∧ IsLevySigma n φ ∧
      ∀ z : (jensen α : ZFClass.{u}), z = ⟨y, hy⟩ ↔
        φ.Realize Empty.elim
          (Fin.cons z (@Fin.addCases r p.length (fun _ ↦ (jensen α : ZFClass.{u}))
            (fun i ↦ ⟨(ξ i).toZFSet, hξM i⟩) (fun j ↦ ⟨(p.get j).toZFSet, hpM j⟩)))

/-- Definitional unfolding of `ZFSet.InJensenSigmaHull`. -/
theorem inJensenSigmaHull_def (α : Ordinal.{u}) (n : ℕ) (ρ : Ordinal.{u})
    (p : List Ordinal.{u}) (y : ZFSet.{u}) :
    InJensenSigmaHull α n ρ p y =
      (∃ hy : y ∈ jensen α,
        ∃ (r : ℕ) (φ : Language.set.BoundedFormula Empty ((r + p.length) + 1))
          (ξ : Fin r → Ordinal.{u})
          (hξM : ∀ i, (ξ i).toZFSet ∈ jensen α)
          (hpM : ∀ j : Fin p.length, (p.get j).toZFSet ∈ jensen α),
          (∀ i, ξ i < ρ) ∧ IsLevySigma n φ ∧
          ∀ z : (jensen α : ZFClass.{u}), z = ⟨y, hy⟩ ↔
            φ.Realize Empty.elim
              (Fin.cons z (@Fin.addCases r p.length (fun _ ↦ (jensen α : ZFClass.{u}))
                (fun i ↦ ⟨(ξ i).toZFSet, hξM i⟩) (fun j ↦ ⟨(p.get j).toZFSet, hpM j⟩)))) := rfl

@[simp] theorem inJensenSigmaHull_iff {α ρ : Ordinal.{u}} {n : ℕ}
    {p : List Ordinal.{u}} {y : ZFSet.{u}} :
    InJensenSigmaHull α n ρ p y ↔
      ∃ hy : y ∈ jensen α,
        ∃ (r : ℕ) (φ : Language.set.BoundedFormula Empty ((r + p.length) + 1))
          (ξ : Fin r → Ordinal.{u})
          (hξM : ∀ i, (ξ i).toZFSet ∈ jensen α)
          (hpM : ∀ j : Fin p.length, (p.get j).toZFSet ∈ jensen α),
          (∀ i, ξ i < ρ) ∧ IsLevySigma n φ ∧
          ∀ z : (jensen α : ZFClass.{u}), z = ⟨y, hy⟩ ↔
            φ.Realize Empty.elim
              (Fin.cons z (@Fin.addCases r p.length (fun _ ↦ (jensen α : ZFClass.{u}))
                (fun i ↦ ⟨(ξ i).toZFSet, hξM i⟩) (fun j ↦ ⟨(p.get j).toZFSet, hpM j⟩))) :=
  Iff.rfl

theorem inJensenSigmaHull_mono_level {α ρ : Ordinal.{u}} {m n : ℕ} (hmn : m ≤ n)
    {p : List Ordinal.{u}} {y : ZFSet.{u}} (h : InJensenSigmaHull α m ρ p y) :
    InJensenSigmaHull α n ρ p y := by
  obtain ⟨hy, r, φ, ξ, hξM, hpM, hξlt, hφS, huniq⟩ := h
  exact ⟨hy, r, φ, ξ, hξM, hpM, hξlt, hφS.mono hmn, huniq⟩

theorem inJensenSigmaHull_of_ord_lt {α ρ : Ordinal.{u}} {n : ℕ} {p : List Ordinal.{u}}
    (hpM : ∀ j : Fin p.length, (p.get j).toZFSet ∈ jensen α)
    {η : Ordinal.{u}} (hηρ : η < ρ) (hηM : η.toZFSet ∈ jensen α) :
    InJensenSigmaHull α n ρ p η.toZFSet := by
  let φ : Language.set.BoundedFormula Empty ((1 + p.length) + 1) :=
    (Term.var (Sum.inr (0 : Fin ((1 + p.length) + 1)))).bdEqual
      (Term.var (Sum.inr (Fin.castAdd p.length (0 : Fin 1)).succ))
  refine ⟨hηM, 1, φ, ![η], fun i ↦ by match i with | 0 => exact hηM, hpM,
    fun i ↦ by match i with | 0 => exact hηρ,
    (BoundedFormula.IsDelta0.equal _ _).isLevySigma n, fun z ↦ ?_⟩
  simp only [φ, BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr,
    Fin.cons_zero, Fin.cons_succ, Fin.addCases_left, Matrix.cons_val_zero]

theorem inJensenSigmaHull_of_mem_list {α ρ : Ordinal.{u}} {n : ℕ} {p : List Ordinal.{u}}
    (hpM : ∀ j : Fin p.length, (p.get j).toZFSet ∈ jensen α)
    (j : Fin p.length) :
    InJensenSigmaHull α n ρ p (p.get j).toZFSet := by
  let φ : Language.set.BoundedFormula Empty ((0 + p.length) + 1) :=
    (Term.var (Sum.inr (0 : Fin ((0 + p.length) + 1)))).bdEqual
      (Term.var (Sum.inr (Fin.natAdd 0 j).succ))
  refine ⟨hpM j, 0, φ, Fin.elim0, fun i ↦ i.elim0, hpM, fun i ↦ i.elim0,
    (BoundedFormula.IsDelta0.equal _ _).isLevySigma n, fun z ↦ ?_⟩
  simp only [φ, BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr,
    Fin.cons_zero, Fin.cons_succ, Fin.addCases_right]

theorem inJensenSigmaHull_empty {α ρ : Ordinal.{u}} {n : ℕ} (hα : 0 < α) {p : List Ordinal.{u}}
    (hpM : ∀ j : Fin p.length, (p.get j).toZFSet ∈ jensen α) :
    InJensenSigmaHull α n ρ p ∅ := by
  have h0M : (∅ : ZFSet.{u}) ∈ jensen α := (isRudClosedSet_jensen_of_pos hα).empty_mem
  obtain ⟨φ₀, hφ₀D0, hφ₀R⟩ := isD0_eq_empty.{u}.exists_boundedFormula_jensen
  let f : Fin 1 → Fin ((0 + p.length) + 1) := fun _ ↦ 0
  refine ⟨h0M, 0, mapVars f φ₀, Fin.elim0, fun i ↦ i.elim0, hpM, fun i ↦ i.elim0,
    (isDelta0_mapVars hφ₀D0 f).isLevySigma n, fun z ↦ ?_⟩
  rw [mapVars_realize, hφ₀R]
  exact ⟨fun h ↦ by simpa [f] using congrArg Subtype.val h,
    fun h ↦ Subtype.ext (by simpa [f] using h)⟩

/-- Eliminating arbitrary parameters `ps : Fin m → jensen α` that belong to
`InJensenSigmaHull α n ρ p` from any `IsLevySigma n` formula (`1 ≤ n`), yielding an equivalent
`IsLevySigma n` formula whose only parameters are ordinals `< ρ` and the fixed list `p`. -/
private lemma subst_inHull_params {α ρ : Ordinal.{u}} {n : ℕ} (hn : 1 ≤ n)
    {p : List Ordinal.{u}} (hpM : ∀ j : Fin p.length, (p.get j).toZFSet ∈ jensen α) :
    ∀ {m rAcc : ℕ}
      (ps : Fin m → (jensen α : ZFClass.{u}))
      (ξAcc : Fin rAcc → Ordinal.{u})
      (hξAccM : ∀ i, (ξAcc i).toZFSet ∈ jensen α)
      (_hξAcclt : ∀ i, ξAcc i < ρ)
      (_hps : ∀ i, InJensenSigmaHull α n ρ p (ps i).1)
      (φ : Language.set.BoundedFormula Empty (((m + rAcc) + p.length) + 1)),
      IsLevySigma n φ →
      ∃ (r : ℕ) (χ : Language.set.BoundedFormula Empty ((r + p.length) + 1))
        (ξ : Fin r → Ordinal.{u}) (hξM : ∀ i, (ξ i).toZFSet ∈ jensen α),
        (∀ i, ξ i < ρ) ∧ IsLevySigma n χ ∧
        ∀ z : (jensen α : ZFClass.{u}),
          φ.Realize Empty.elim
            (Fin.cons z (@Fin.addCases (m + rAcc) p.length (fun _ ↦ (jensen α : ZFClass.{u}))
              (@Fin.addCases m rAcc (fun _ ↦ (jensen α : ZFClass.{u})) ps
                (fun i ↦ ⟨(ξAcc i).toZFSet, hξAccM i⟩))
              (fun j ↦ ⟨(p.get j).toZFSet, hpM j⟩))) ↔
          χ.Realize Empty.elim
            (Fin.cons z (@Fin.addCases r p.length (fun _ ↦ (jensen α : ZFClass.{u}))
              (fun i ↦ ⟨(ξ i).toZFSet, hξM i⟩)
              (fun j ↦ ⟨(p.get j).toZFSet, hpM j⟩))) := by
  intro m
  induction m with
  | zero =>
    intro rAcc ps ξAcc hξAccM hξAcclt _ φ hφS
    let f : Fin (((0 + rAcc) + p.length) + 1) → Fin ((rAcc + p.length) + 1) :=
      Fin.cons 0 (Fin.addCases
        (Fin.addCases (m := 0) (n := rAcc) Fin.elim0
          (fun i : Fin rAcc ↦ (Fin.castAdd p.length i).succ))
        (fun j : Fin p.length ↦ (Fin.natAdd rAcc j).succ))
    refine ⟨rAcc, mapVars f φ, ξAcc, hξAccM, hξAcclt, isLevySigma_mapVars hφS f, fun z ↦ ?_⟩
    rw [mapVars_realize]
    refine iff_of_eq (congrArg (φ.Realize Empty.elim) (funext fun idx ↦ ?_))
    cases idx using Fin.cases with
    | zero => simp [f]
    | succ idx1 =>
      refine Fin.addCases (m := 0 + rAcc) (n := p.length) (fun i ↦ ?_) (fun j ↦ ?_) idx1
      · refine Fin.addCases (m := 0) (n := rAcc) (fun e ↦ e.elim0) (fun k ↦ ?_) i
        simp only [Function.comp_apply, f, Fin.cons_succ, Fin.addCases_left, Fin.addCases_right]
      · simp only [Function.comp_apply, f, Fin.cons_succ, Fin.addCases_right]
  | succ m ih =>
    intro rAcc ps ξAcc hξAccM hξAcclt hps φ hφS
    obtain ⟨hy0, r0, φ0, ξ0, hξ0M, hpM0, hξ0lt, hφ0S, huniq0⟩ := hps 0
    have hps0_eq : (⟨(ps 0).1, hy0⟩ : (jensen α : ZFClass.{u})) = ps 0 := Subtype.ext rfl
    let rNext : ℕ := r0 + rAcc
    let fDef : Fin ((r0 + p.length) + 1) → Fin ((((m + rNext) + p.length) + 1) + 1) :=
      Fin.cons (Fin.last (((m + rNext) + p.length) + 1))
        (Fin.addCases (m := r0) (n := p.length)
          (fun i : Fin r0 ↦
            (Fin.castAdd p.length (Fin.natAdd m (Fin.castAdd rAcc i))).succ.castSucc)
          (fun j : Fin p.length ↦ (Fin.natAdd (m + rNext) j).succ.castSucc))
    let fPhi : Fin ((((m + 1) + rAcc) + p.length) + 1) →
        Fin ((((m + rNext) + p.length) + 1) + 1) :=
      Fin.cons (0 : Fin (((m + rNext) + p.length) + 1)).castSucc
        (Fin.addCases (m := (m + 1) + rAcc) (n := p.length)
          (Fin.addCases (m := m + 1) (n := rAcc)
            (Fin.cons (Fin.last (((m + rNext) + p.length) + 1))
              (fun i : Fin m ↦ (Fin.castAdd p.length (Fin.castAdd rNext i)).succ.castSucc))
            (fun i : Fin rAcc ↦
              (Fin.castAdd p.length (Fin.natAdd m (Fin.natAdd r0 i))).succ.castSucc))
          (fun j : Fin p.length ↦ (Fin.natAdd (m + rNext) j).succ.castSucc))
    let φNext : Language.set.BoundedFormula Empty (((m + rNext) + p.length) + 1) :=
      (mapVars fDef φ0 ⊓ mapVars fPhi φ).ex
    have hφNextS : IsLevySigma n φNext := by
      cases n with
      | zero => exact (Nat.not_succ_le_zero 0 hn).elim
      | succ n' => exact ((isLevySigma_mapVars hφ0S fDef).inf (isLevySigma_mapVars hφS fPhi)).ex
    let psTail : Fin m → (jensen α : ZFClass.{u}) := fun i ↦ ps i.succ
    let ξNext : Fin rNext → Ordinal.{u} := Fin.addCases (m := r0) (n := rAcc) ξ0 ξAcc
    have hξNextM : ∀ i : Fin rNext, (ξNext i).toZFSet ∈ jensen α := fun i ↦
      Fin.addCases (m := r0) (n := rAcc) (motive := fun i ↦ (ξNext i).toZFSet ∈ jensen α)
        (fun a ↦ by simpa [ξNext] using hξ0M a)
        (fun b ↦ by simpa [ξNext] using hξAccM b) i
    have hξNextlt : ∀ i : Fin rNext, ξNext i < ρ := fun i ↦
      Fin.addCases (m := r0) (n := rAcc) (motive := fun i ↦ ξNext i < ρ)
        (fun a ↦ by simpa [ξNext] using hξ0lt a)
        (fun b ↦ by simpa [ξNext] using hξAcclt b) i
    obtain ⟨r, χ, ξ, hξM, hξlt, hχS, hχR⟩ :=
      ih psTail ξNext hξNextM hξNextlt (fun i ↦ hps i.succ) φNext hφNextS
    refine ⟨r, χ, ξ, hξM, hξlt, hχS, fun z ↦ ?_⟩
    rw [← hχR z]
    let envNext : Fin (((m + rNext) + p.length) + 1) → (jensen α : ZFClass.{u}) :=
      Fin.cons z (@Fin.addCases (m + rNext) p.length (fun _ ↦ (jensen α : ZFClass.{u}))
        (@Fin.addCases m rNext (fun _ ↦ (jensen α : ZFClass.{u})) psTail
          (fun i ↦ ⟨(ξNext i).toZFSet, hξNextM i⟩))
        (fun j ↦ ⟨(p.get j).toZFSet, hpM j⟩))
    have hEqNext : φNext.Realize Empty.elim envNext ↔
        φ.Realize Empty.elim
          (Fin.cons z (@Fin.addCases ((m + 1) + rAcc) p.length (fun _ ↦ (jensen α : ZFClass.{u}))
            (@Fin.addCases (m + 1) rAcc (fun _ ↦ (jensen α : ZFClass.{u})) ps
              (fun i ↦ ⟨(ξAcc i).toZFSet, hξAccM i⟩))
            (fun j ↦ ⟨(p.get j).toZFSet, hpM j⟩))) := by
      simp only [φNext, BoundedFormula.realize_ex, BoundedFormula.realize_inf, mapVars_realize]
      have hDefComp : ∀ w : (jensen α : ZFClass.{u}),
          Fin.snoc envNext w ∘ fDef =
            Fin.cons w (@Fin.addCases r0 p.length (fun _ ↦ (jensen α : ZFClass.{u}))
              (fun i ↦ ⟨(ξ0 i).toZFSet, hξ0M i⟩)
              (fun j ↦ ⟨(p.get j).toZFSet, hpM0 j⟩)) := fun w ↦ by
        funext idx
        cases idx using Fin.cases with
        | zero => simp only [Function.comp_apply, fDef, Fin.cons_zero, Fin.snoc_last]
        | succ idx1 =>
          refine Fin.addCases (m := r0) (n := p.length) (fun i ↦ ?_) (fun j ↦ ?_) idx1
          · apply Subtype.ext
            simp only [Function.comp_apply, fDef, Fin.cons_succ, Fin.addCases_left,
              Fin.snoc_castSucc, envNext, Fin.addCases_right, ξNext]
          · apply Subtype.ext
            simp only [Function.comp_apply, fDef, Fin.cons_succ, Fin.addCases_right,
              Fin.snoc_castSucc, envNext]
      have hPhiComp : ∀ w : (jensen α : ZFClass.{u}),
          Fin.snoc envNext w ∘ fPhi =
            Fin.cons z (@Fin.addCases ((m + 1) + rAcc) p.length (fun _ ↦ (jensen α : ZFClass.{u}))
              (@Fin.addCases (m + 1) rAcc (fun _ ↦ (jensen α : ZFClass.{u}))
                (Fin.cons w psTail) (fun i ↦ ⟨(ξAcc i).toZFSet, hξAccM i⟩))
              (fun j ↦ ⟨(p.get j).toZFSet, hpM j⟩)) := fun w ↦ by
        funext idx
        cases idx using Fin.cases with
        | zero => simp only [Function.comp_apply, fPhi, Fin.cons_zero, Fin.snoc_castSucc, envNext]
        | succ idx1 =>
          refine Fin.addCases (m := (m + 1) + rAcc) (n := p.length) (fun i ↦ ?_) (fun j ↦ ?_) idx1
          · refine Fin.addCases (m := m + 1) (n := rAcc) (fun k ↦ ?_) (fun l ↦ ?_) i
            · cases k using Fin.cases with
              | zero =>
                simp only [Function.comp_apply, fPhi, Fin.cons_succ, Fin.addCases_left,
                  Fin.cons_zero, Fin.snoc_last]
              | succ k' =>
                simp only [Function.comp_apply, fPhi, Fin.cons_succ, Fin.addCases_left,
                  Fin.snoc_castSucc, envNext]
            · apply Subtype.ext
              simp only [Function.comp_apply, fPhi, Fin.cons_succ, Fin.addCases_left,
                Fin.addCases_right, Fin.snoc_castSucc, envNext, ξNext]
          · apply Subtype.ext
            simp only [Function.comp_apply, fPhi, Fin.cons_succ, Fin.addCases_right,
              Fin.snoc_castSucc, envNext]
      have hpsEq : Fin.cons (ps 0) psTail = ps := by
        funext i
        cases i using Fin.cases with
        | zero => simp
        | succ j => simp [psTail]
      constructor
      · rintro ⟨w, hwDef, hwPhi⟩
        rw [hDefComp w] at hwDef
        have hwEq : w = ps 0 := ((huniq0 w).mpr hwDef).trans hps0_eq
        rw [hPhiComp w, hwEq, hpsEq] at hwPhi
        exact hwPhi
      · intro hφ
        refine ⟨ps 0, ?_, ?_⟩
        · rw [hDefComp (ps 0)]
          exact (huniq0 (ps 0)).mp hps0_eq.symm
        · rw [hPhiComp (ps 0), hpsEq]
          exact hφ
    exact hEqNext.symm

/-- Closure of `InJensenSigmaHull α n ρ p` under unique `IsLevySigma n`-definability from
parameters in `InJensenSigmaHull α n ρ p`. -/
theorem inJensenSigmaHull_of_unique_def {α ρ : Ordinal.{u}} {n : ℕ} (hn : 1 ≤ n)
    {p : List Ordinal.{u}} (hpM : ∀ j : Fin p.length, (p.get j).toZFSet ∈ jensen α)
    {m : ℕ} (ps : Fin m → (jensen α : ZFClass.{u}))
    (hps : ∀ i, InJensenSigmaHull α n ρ p (ps i).1)
    {φ : Language.set.BoundedFormula Empty (m + 1)} (hφS : IsLevySigma n φ)
    {y : ZFSet.{u}} (hy : y ∈ jensen α)
    (huniq : ∀ z : (jensen α : ZFClass.{u}), z = ⟨y, hy⟩ ↔ φ.Realize Empty.elim (Fin.cons z ps)) :
    InJensenSigmaHull α n ρ p y := by
  let f : Fin (m + 1) → Fin (((m + 0) + p.length) + 1) :=
    Fin.cons 0 (fun i : Fin m ↦ (Fin.castAdd p.length (Fin.castAdd 0 i)).succ)
  obtain ⟨r, χ, ξ, hξM, hξlt, hχS, hχR⟩ :=
    subst_inHull_params hn hpM ps Fin.elim0 (fun i ↦ i.elim0) (fun i ↦ i.elim0) hps
      (mapVars f φ) (isLevySigma_mapVars hφS f)
  refine ⟨hy, r, χ, ξ, hξM, hpM, hξlt, hχS, fun z ↦ (huniq z).trans ?_⟩
  rw [← hχR z, mapVars_realize]
  refine iff_of_eq (congrArg (φ.Realize Empty.elim) (funext fun idx ↦ ?_))
  cases idx using Fin.cases with
  | zero => simp only [Function.comp_apply, f, Fin.cons_zero]
  | succ i => simp only [Function.comp_apply, f, Fin.cons_succ, Fin.addCases_left]

/-- Every element of `jensen α` (`0 < α`) is uniquely `IsLevySigma 1`-definable over `jensen α`
from finitely many ordinals `< ω * α`. -/
theorem mem_inJensenSigmaHull_full {α : Ordinal.{u}} (hα : 0 < α) {y : ZFSet.{u}}
    (hy : y ∈ jensen α) :
    InJensenSigmaHull α 1 (Ordinal.omega0 * α) [] y := by
  have hlimα : IsSuccLimit (Ordinal.omega0 * α) :=
    Ordinal.isSuccLimit_mul_left Ordinal.isSuccLimit_omega0 hα
  have hyS : y ∈ sStage (Ordinal.omega0 * α) := (sStage_omega0_mul α).symm ▸ hy
  rw [sStage_of_isSuccLimit hlimα, mem_iUnion] at hyS
  obtain ⟨⟨ν, hνlt⟩, hyν⟩ := hyS
  obtain ⟨φSP, hφSP0, hφSPR⟩ := isD0_isStagePair.{u}.exists_boundedFormula_jensen
  have hStageDef : ∀ (μ : Ordinal.{u}) (hμ : μ < Ordinal.omega0 * α),
      InJensenSigmaHull α 1 (Ordinal.omega0 * α) [] (sStage μ) := by
    intro μ hμ
    have hSM : sStage μ ∈ jensen α := (sStage_sOrder_mem_jensen hμ).1
    have hμM : μ.toZFSet ∈ jensen α := toZFSet_mem_jensen_iff.mpr hμ
    let fSP : Fin 4 → Fin (((1 + 0) + 1) + 2) :=
      ![(Fin.castAdd 0 (0 : Fin 1)).succ.castSucc.castSucc,
        (Fin.last ((1 + 0) + 1)).castSucc,
        (0 : Fin ((1 + 0) + 1)).castSucc.castSucc,
        Fin.last (((1 + 0) + 1) + 1)]
    let φS : Language.set.BoundedFormula Empty ((1 + 0) + 1) := (mapVars fSP φSP).ex.ex
    have hφSS : IsLevySigma 1 φS := ((isDelta0_mapVars hφSP0 fSP).isLevySigma 1).ex.ex
    refine ⟨hSM, 1, φS, fun _ ↦ μ, fun _ ↦ hμM, fun j ↦ j.elim0,
      fun _ ↦ hμ, hφSS, fun z ↦ ?_⟩
    simp only [φS, BoundedFormula.realize_ex, mapVars_realize, hφSPR]
    have hComp : ∀ F R : (jensen α : ZFClass.{u}),
        let env := Fin.snoc (Fin.snoc (Fin.cons z
          (@Fin.addCases 1 [].length (fun _ ↦ (jensen α : ZFClass.{u}))
            (fun _ ↦ ⟨μ.toZFSet, hμM⟩)
            (fun j ↦ ⟨Ordinal.toZFSet (([] : List Ordinal.{u}).get j), j.elim0⟩))) F) R
        (env ∘ fSP) 0 = ⟨μ.toZFSet, hμM⟩ ∧ (env ∘ fSP) 1 = F ∧
        (env ∘ fSP) 2 = z ∧ (env ∘ fSP) 3 = R := fun F R ↦ by
      refine ⟨?_, ?_, ?_, ?_⟩
      · apply Subtype.ext
        simp only [Function.comp_apply, fSP, Matrix.cons_val_zero, Fin.snoc_castSucc, Fin.cons_succ]
        rw [Fin.addCases_left (m := 1) (n := 0)]
      · simp only [Function.comp_apply, fSP, Matrix.cons_val_one, Matrix.cons_val_zero,
          Fin.snoc_castSucc, Fin.snoc_last]
      · simp only [Function.comp_apply, fSP, Matrix.cons_val, Fin.snoc_castSucc, Fin.cons_zero]
      · simp only [Function.comp_apply, fSP, Matrix.cons_val, Fin.snoc_last]
    constructor
    · rintro rfl
      refine ⟨⟨sOrdSeq μ, sOrdSeq_mem_jensen hμ⟩, ⟨sOrder μ, (sStage_sOrder_mem_jensen hμ).2⟩, ?_⟩
      obtain ⟨h0, h1, h2, h3⟩ := hComp ⟨sOrdSeq μ, sOrdSeq_mem_jensen hμ⟩
        ⟨sOrder μ, (sStage_sOrder_mem_jensen hμ).2⟩
      rw [h0, h1, h2, h3]
      exact isStagePair_iff.mpr ⟨μ, rfl, rfl, rfl, rfl⟩
    · rintro ⟨F, R, hSP⟩
      obtain ⟨h0, h1, h2, h3⟩ := hComp F R
      rw [h0, h1, h2, h3] at hSP
      obtain ⟨o, ho, _, hS, _⟩ := isStagePair_iff.mp hSP
      have hμo : μ = o := Ordinal.toZFSet_injective ho
      subst hμo
      exact Subtype.ext hS
  have hMain : ∀ (o : Ordinal.{u}), o < Ordinal.omega0 * α →
      ∀ x ∈ sStage o, InJensenSigmaHull α 1 (Ordinal.omega0 * α) [] x := by
    intro o
    induction o using Ordinal.limitRecOn with
    | zero => intro _ x hx; rw [sStage_zero] at hx; exact (notMem_empty x hx).elim
    | add_one μ ih =>
      intro hμ1 x hx
      have hμlt : μ < Ordinal.omega0 * α := lt_trans (Order.lt_succ μ) hμ1
      have hIns : ∀ u ∈ insert (sStage μ) (sStage μ),
          InJensenSigmaHull α 1 (Ordinal.omega0 * α) [] u := by
        intro u hu
        rcases mem_insert_iff.mp hu with rfl | huS
        · exact hStageDef μ hμlt
        · exact ih hμlt u huS
      rw [sStage_add_one, mem_basisStep_iff] at hx
      rcases hx with hxIns | ⟨i, a, ha, b, hb, rfl⟩
      · exact hIns x hxIns
      · have haH := hIns a ha
        have hbH := hIns b hb
        have hxM : basisOp i a b ∈ jensen α :=
          sStage_omega0_mul α ▸ sStage_subset_of_le hμ1.le
            (sStage_add_one μ ▸ basisOp_mem_basisStep i ha hb)
        obtain ⟨φOp, hφOp0, hφOpR⟩ := (isD0_eq_basisOp.{u} i).exists_boundedFormula_jensen
        refine inJensenSigmaHull_of_unique_def (n := 1) (p := []) le_rfl (fun j ↦ j.elim0)
          ![⟨a, haH.1⟩, ⟨b, hbH.1⟩] (fun idx ↦ by match idx with | 0 => exact haH | 1 => exact hbH)
          (hφOp0.isLevySigma 1) hxM fun z ↦ ?_
        rw [hφOpR]
        exact ⟨fun h ↦ by simpa using congrArg Subtype.val h,
          fun h ↦ Subtype.ext (by simpa using h)⟩
    | limit o ho ih =>
      intro holt x hx
      rw [sStage_of_isSuccLimit ho, mem_iUnion] at hx
      obtain ⟨⟨ξ, hξo⟩, hxξ⟩ := hx
      exact ih ξ hξo (lt_trans hξo holt) x hxξ
  exact hMain ν hνlt y hyν

/-- Lifting an `IsLevySigma n` definition over `jensen α` with arbitrary parameters in `jensen α`
to one using only ordinals `< ρ` and a strictly decreasing list `q` of ordinals `< ω * α`. -/
theorem replace_params_by_ord_list {α ρ : Ordinal.{u}} {n : ℕ}
    (hα : 0 < α) (hn : 1 ≤ n)
    {m : ℕ} (ps : Fin m → (jensen α : ZFClass.{u}))
    (φ : Language.set.BoundedFormula Empty (m + 1)) (hφS : IsLevySigma n φ) :
    ∃ (q : List Ordinal.{u}) (r : ℕ)
      (ψ : Language.set.BoundedFormula Empty ((r + q.length) + 1))
      (ξ : Fin r → Ordinal.{u})
      (hξM : ∀ i, (ξ i).toZFSet ∈ jensen α)
      (hqM : ∀ j : Fin q.length, (q.get j).toZFSet ∈ jensen α),
      q.Pairwise (· > ·) ∧ (∀ o ∈ q, o < Ordinal.omega0 * α) ∧
      (∀ i, ξ i < ρ) ∧ IsLevySigma n ψ ∧
      ∀ z : (jensen α : ZFClass.{u}),
        φ.Realize Empty.elim (Fin.cons z ps) ↔
          ψ.Realize Empty.elim
            (Fin.cons z (@Fin.addCases r q.length (fun _ ↦ (jensen α : ZFClass.{u}))
              (fun i ↦ ⟨(ξ i).toZFSet, hξM i⟩)
              (fun j ↦ ⟨(q.get j).toZFSet, hqM j⟩))) := by
  have hpsFull : ∀ i : Fin m, InJensenSigmaHull α n (Ordinal.omega0 * α) [] (ps i).1 :=
    fun i ↦ inJensenSigmaHull_mono_level hn (mem_inJensenSigmaHull_full hα (ps i).2)
  let f0 : Fin (m + 1) → Fin (((m + 0) + 0) + 1) :=
    Fin.cons 0 (fun i : Fin m ↦ (Fin.castAdd 0 (Fin.castAdd 0 i)).succ)
  obtain ⟨rAll, χ, ξAll, hξAllM, hξAlllt, hχS, hχR⟩ :=
    subst_inHull_params hn (p := []) (fun j ↦ j.elim0) ps Fin.elim0
      (fun i ↦ i.elim0) (fun i ↦ i.elim0) hpsFull (mapVars f0 φ) (isLevySigma_mapVars hφS f0)
  obtain ⟨q, hqPair, hqMem⟩ := exists_mergeOrdDec (List.ofFn ξAll) List.Pairwise.nil
  have hqLt : ∀ o ∈ q, o < Ordinal.omega0 * α := by
    intro o ho
    rcases (hqMem o).mp ho with hmem | hnil
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hmem
      exact hξAlllt i
    · exact (List.not_mem_nil hnil).elim
  have hqM : ∀ j : Fin q.length, (q.get j).toZFSet ∈ jensen α :=
    fun j ↦ toZFSet_mem_jensen_iff.mpr (hqLt _ (List.get_mem q j))
  have hfind : ∀ i : Fin rAll, ∃ j : Fin q.length, q.get j = ξAll i := fun i ↦
    List.mem_iff_get.mp ((hqMem (ξAll i)).mpr (Or.inl (List.mem_ofFn.mpr ⟨i, rfl⟩)))
  choose idx hidx using hfind
  let fMap : Fin ((rAll + 0) + 1) → Fin ((0 + q.length) + 1) :=
    Fin.cons 0 (Fin.addCases (m := rAll) (n := 0)
      (fun i : Fin rAll ↦ (Fin.natAdd 0 (idx i)).succ) Fin.elim0)
  refine ⟨q, 0, mapVars fMap χ, Fin.elim0, fun i ↦ i.elim0, hqM, hqPair, hqLt,
    fun i ↦ i.elim0, isLevySigma_mapVars hχS fMap, fun z ↦ ?_⟩
  have h1 : φ.Realize Empty.elim (Fin.cons z ps) ↔
      (mapVars f0 φ).Realize Empty.elim
        (Fin.cons z (@Fin.addCases (m + 0) [].length (fun _ ↦ (jensen α : ZFClass.{u}))
          (@Fin.addCases m 0 (fun _ ↦ (jensen α : ZFClass.{u})) ps
            (fun i : Fin 0 ↦ ⟨Ordinal.toZFSet (Fin.elim0 i), i.elim0⟩))
          (fun j : Fin [].length ↦
            ⟨Ordinal.toZFSet (([] : List Ordinal.{u}).get j), j.elim0⟩))) := by
    rw [mapVars_realize]
    refine iff_of_eq (congrArg (φ.Realize Empty.elim) (funext fun i ↦ ?_))
    cases i using Fin.cases with
    | zero => simp only [Function.comp_apply, f0, Fin.cons_zero]
    | succ k =>
      simp only [Function.comp_apply, f0, Fin.cons_succ]
      rw [Fin.addCases_left (m := m + 0) (n := 0), Fin.addCases_left (m := m) (n := 0)]
  rw [h1, hχR z, mapVars_realize]
  refine iff_of_eq (congrArg (χ.Realize Empty.elim) (funext fun i ↦ ?_))
  cases i using Fin.cases with
  | zero => simp only [Function.comp_apply, fMap, Fin.cons_zero]
  | succ k =>
    refine Fin.addCases (m := rAll) (n := 0) (fun a ↦ ?_) (fun e ↦ e.elim0) k
    apply Subtype.ext
    simp only [Function.comp_apply, fMap, Fin.cons_succ]
    rw [Fin.addCases_left (m := rAll) (n := 0), Fin.addCases_left (m := rAll) (n := 0),
      Fin.cons_succ, Fin.addCases_right (m := 0) (n := q.length)]
    exact congrArg Ordinal.toZFSet (hidx a).symm

/-- Order-preserving embeddings on ordinals in `jensen α` never move any ordinal downward. -/
theorem ord_le_of_mem_preserving {α : Ordinal.{u}} {π : ZFSet.{u} → ZFSet.{u}}
    (hord : ∀ x ∈ jensen α, x.IsOrdinal → (π x).IsOrdinal)
    (hmem : ∀ x ∈ jensen α, ∀ y ∈ jensen α, x ∈ y → π x ∈ π y)
    {o o' : Ordinal.{u}} (ho : o < Ordinal.omega0 * α)
    (hEq : π o.toZFSet = o'.toZFSet) : o ≤ o' := by
  refine wellFounded_lt.induction o
    (C := fun o ↦ o < Ordinal.omega0 * α → ∀ o', π o.toZFSet = o'.toZFSet → o ≤ o')
    (fun o ih ho o' hEq ↦ ?_) ho o' hEq
  by_contra hnot
  have hlt : o' < o := not_le.mp hnot
  have ho'M : o'.toZFSet ∈ jensen α := toZFSet_mem_jensen_iff.mpr (lt_trans hlt ho)
  have hoM : o.toZFSet ∈ jensen α := toZFSet_mem_jensen_iff.mpr ho
  let o'' : Ordinal.{u} := (π o'.toZFSet).rank
  have ho'' : o''.toZFSet = π o'.toZFSet :=
    (hord o'.toZFSet ho'M (isOrdinal_toZFSet o')).toZFSet_rank_eq
  have hle : o' ≤ o'' := ih o' hlt (lt_trans hlt ho) o'' ho''.symm
  have hmem' : π o'.toZFSet ∈ π o.toZFSet :=
    hmem _ ho'M _ hoM (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt)
  rw [← ho'', hEq, Ordinal.toZFSet_mem_toZFSet_iff] at hmem'
  exact not_lt.mpr hle hmem'

/-- Extracting a witness subset `A ⊆ ρ.toZFSet` (`A ∉ jensen α`) when
`ρ := sigmaProjectum n (jensen α) < ω * α`. -/
theorem exists_projectum_witness {α : Ordinal.{u}} {n : ℕ}
    (hρlt : sigmaProjectum n (jensen α) < Ordinal.omega0 * α) :
    ∃ A : ZFSet.{u}, A ⊆ (sigmaProjectum n (jensen α)).toZFSet ∧
      IsBoldfaceSigmaDef n (jensen α) A ∧ A ∉ jensen α := by
  let S : Set Ordinal.{u} :=
    {(jensen α).rank} ∪ {γ : Ordinal.{u} |
      γ ≤ (jensen α).rank ∧ ∃ A : ZFSet.{u},
        A ⊆ γ.toZFSet ∧ IsBoldfaceSigmaDef n (jensen α) A ∧ A ∉ jensen α}
  have hne : S.Nonempty := ⟨(jensen α).rank, Set.mem_union_left _ rfl⟩
  have hmem : sigmaProjectum n (jensen α) ∈ S := by
    rw [sigmaProjectum_def]
    exact csInf_mem hne
  rcases hmem with hEq | ⟨_, A, hAρ, hAdef, hAnot⟩
  · have hlt' : sigmaProjectum n (jensen α) < (jensen α).rank := by
      rw [rank_jensen]; exact hρlt
    exact (ne_of_lt hlt' hEq).elim
  · exact ⟨A, hAρ, hAdef, hAnot⟩

/-! ### 3. Unique First-Order Definability in Canonical `<_L`-Skolem Hulls -/

/-- Every element of `skolemHull (jensen α) (sOrder (ω * α)) S` is uniquely first-order definable
over `jensen α` from finitely many parameters in `S`. -/
theorem unique_fo_def_of_mem_skolemHull {α : Ordinal.{u}} (hα : 0 < α)
    {S : ZFSet.{u}} (hSU : S ⊆ jensen α) :
    ∀ x ∈ skolemHull (jensen α) (sOrder (Ordinal.omega0 * α)) S,
      ∃ hx : x ∈ jensen α,
        ∃ (k : ℕ) (ps : Fin k → (jensen α : ZFClass.{u}))
          (φ : Language.set.BoundedFormula Empty (k + 1)),
          (∀ i, (ps i).1 ∈ S) ∧
          ∀ z : (jensen α : ZFClass.{u}),
            z = ⟨x, hx⟩ ↔ φ.Realize Empty.elim (Fin.cons z ps) := by
  have hElim : ∀ (m rAcc : ℕ)
      (bs : Fin m → (jensen α : ZFClass.{u}))
      (psAcc : Fin rAcc → (jensen α : ZFClass.{u}))
      (_hpsAccS : ∀ j, (psAcc j).1 ∈ S),
      (∀ i, ∃ (k : ℕ) (ps : Fin k → (jensen α : ZFClass.{u}))
        (φ : Language.set.BoundedFormula Empty (k + 1)),
        (∀ j, (ps j).1 ∈ S) ∧
        ∀ z : (jensen α : ZFClass.{u}), z = bs i ↔ φ.Realize Empty.elim (Fin.cons z ps)) →
      ∀ (φ : Language.set.BoundedFormula Empty ((m + rAcc) + 1)),
        ∃ (k : ℕ) (ps : Fin k → (jensen α : ZFClass.{u}))
          (ψ : Language.set.BoundedFormula Empty (k + 1)),
          (∀ j, (ps j).1 ∈ S) ∧
          ∀ z : (jensen α : ZFClass.{u}),
            φ.Realize Empty.elim (Fin.cons z (Fin.addCases bs psAcc)) ↔
              ψ.Realize Empty.elim (Fin.cons z ps) := by
    intro m
    induction m with
    | zero =>
      intro rAcc bs psAcc hpsAccS _ φ
      let f : Fin ((0 + rAcc) + 1) → Fin (rAcc + 1) :=
        Fin.cons 0 (Fin.addCases (m := 0) (n := rAcc) Fin.elim0 (fun j : Fin rAcc ↦ j.succ))
      refine ⟨rAcc, psAcc, mapVars f φ, hpsAccS, fun z ↦ ?_⟩
      rw [mapVars_realize]
      refine iff_of_eq (congrArg (φ.Realize Empty.elim) (funext fun idx ↦ ?_))
      cases idx using Fin.cases with
      | zero => simp only [Function.comp_apply, f, Fin.cons_zero]
      | succ i =>
        refine Fin.addCases (m := 0) (n := rAcc) (fun e ↦ e.elim0) (fun j ↦ ?_) i
        simp only [Function.comp_apply, f, Fin.cons_succ, Fin.addCases_right]
    | succ m ih =>
      intro rAcc bs psAcc hpsAccS hbs φ
      obtain ⟨k0, ps0, φ0, hps0S, huniq0⟩ := hbs 0
      let rNext : ℕ := k0 + rAcc
      let bsTail : Fin m → (jensen α : ZFClass.{u}) := fun i ↦ bs i.succ
      let psNext : Fin rNext → (jensen α : ZFClass.{u}) :=
        Fin.addCases (m := k0) (n := rAcc) ps0 psAcc
      have hpsNextS : ∀ j : Fin rNext, (psNext j).1 ∈ S := fun j ↦
        Fin.addCases (m := k0) (n := rAcc) (motive := fun j ↦ (psNext j).1 ∈ S)
          (fun a ↦ by simpa [psNext] using hps0S a)
          (fun b ↦ by simpa [psNext] using hpsAccS b) j
      let fDef : Fin (k0 + 1) → Fin (((m + rNext) + 1) + 1) :=
        Fin.cons (Fin.last ((m + rNext) + 1))
          (fun j : Fin k0 ↦ (Fin.natAdd m (Fin.castAdd rAcc j)).succ.castSucc)
      let fPhi : Fin (((m + 1) + rAcc) + 1) → Fin (((m + rNext) + 1) + 1) :=
        Fin.cons (0 : Fin ((m + rNext) + 1)).castSucc
          (Fin.addCases (m := m + 1) (n := rAcc)
            (Fin.cons (Fin.last ((m + rNext) + 1))
              (fun i : Fin m ↦ (Fin.castAdd rNext i).succ.castSucc))
            (fun j : Fin rAcc ↦ (Fin.natAdd m (Fin.natAdd k0 j)).succ.castSucc))
      let φNext : Language.set.BoundedFormula Empty ((m + rNext) + 1) :=
        (mapVars fDef φ0 ⊓ mapVars fPhi φ).ex
      obtain ⟨k, ps, ψ, hpsS, hψR⟩ :=
        ih rNext bsTail psNext hpsNextS (fun i ↦ hbs i.succ) φNext
      refine ⟨k, ps, ψ, hpsS, fun z ↦ ?_⟩
      rw [← hψR z]
      let env : Fin ((m + rNext) + 1) → (jensen α : ZFClass.{u}) :=
        Fin.cons z (Fin.addCases bsTail psNext)
      have hDefC : ∀ w : (jensen α : ZFClass.{u}),
          Fin.snoc env w ∘ fDef = Fin.cons w ps0 := fun w ↦ by
        funext idx
        cases idx using Fin.cases with
        | zero => simp only [Function.comp_apply, fDef, Fin.cons_zero, Fin.snoc_last]
        | succ j =>
          simp only [Function.comp_apply, fDef, Fin.cons_succ, Fin.snoc_castSucc, env,
            Fin.addCases_right, psNext, Fin.addCases_left]
      have hPhiC : ∀ w : (jensen α : ZFClass.{u}),
          Fin.snoc env w ∘ fPhi = Fin.cons z (Fin.addCases (Fin.cons w bsTail) psAcc) := fun w ↦ by
        funext idx
        cases idx using Fin.cases with
        | zero => simp only [Function.comp_apply, fPhi, Fin.cons_zero, Fin.snoc_castSucc, env]
        | succ idx1 =>
          refine Fin.addCases (m := m + 1) (n := rAcc) (fun i ↦ ?_) (fun j ↦ ?_) idx1
          · cases i using Fin.cases with
            | zero =>
              simp only [Function.comp_apply, fPhi, Fin.cons_succ, Fin.addCases_left,
                Fin.cons_zero, Fin.snoc_last]
            | succ i' =>
              simp only [Function.comp_apply, fPhi, Fin.cons_succ, Fin.addCases_left,
                Fin.snoc_castSucc, env]
          · simp only [Function.comp_apply, fPhi, Fin.cons_succ, Fin.addCases_right,
              Fin.snoc_castSucc, env, psNext]
      have hbsEq : Fin.cons (bs 0) bsTail = bs := by
        funext i
        cases i using Fin.cases with
        | zero => simp
        | succ j => simp [bsTail]
      simp only [φNext, BoundedFormula.realize_ex, BoundedFormula.realize_inf, mapVars_realize]
      constructor
      · intro hφ
        refine ⟨bs 0, ?_, ?_⟩
        · rw [hDefC (bs 0)]; exact (huniq0 (bs 0)).mp rfl
        · rw [hPhiC (bs 0), hbsEq]; exact hφ
      · rintro ⟨w, hwDef, hwPhi⟩
        rw [hDefC w] at hwDef
        have hwEq : w = bs 0 := (huniq0 w).mpr hwDef
        rw [hPhiC w, hwEq, hbsEq] at hwPhi
        exact hwPhi
  have hwo : IsWellOrder (jensen α)
      (fun a b : jensen α ↦ pair a.1 b.1 ∈ sOrder (Ordinal.omega0 * α)) := by
    rw [← sStage_omega0_mul α]; exact isWellOrder_sOrder (Ordinal.omega0 * α)
  have hIter : ∀ n : ℕ, ∀ x ∈ skolemIter (jensen α) (sOrder (Ordinal.omega0 * α)) S n,
      ∃ hx : x ∈ jensen α,
        ∃ (k : ℕ) (ps : Fin k → (jensen α : ZFClass.{u}))
          (φ : Language.set.BoundedFormula Empty (k + 1)),
          (∀ i, (ps i).1 ∈ S) ∧
          ∀ z : (jensen α : ZFClass.{u}),
            z = ⟨x, hx⟩ ↔ φ.Realize Empty.elim (Fin.cons z ps) := by
    intro n
    induction n with
    | zero =>
      intro x hx
      refine ⟨hSU hx, 1, ![⟨x, hSU hx⟩],
        (Term.var (Sum.inr 0)).bdEqual (Term.var (Sum.inr 1)),
        fun i ↦ by match i with | 0 => exact hx, fun z ↦ ?_⟩
      simp [BoundedFormula.realize_bdEqual]
    | succ n ih =>
      intro x hx
      rw [skolemIter_succ, mem_skolemStep_iff] at hx
      rcases hx with hB | ⟨hxJ, c, hcForm, s, _, nZF, _, hfinB, ⟨s', _, hExt, hSat⟩, hMin⟩
      · exact ih x hB
      · obtain ⟨h, hcStage⟩ := mem_formAll_iff.mp hcForm
        obtain ⟨m, rfl, bsB, rfl⟩ := isFinSeq_iff.mp hfinB
        let bsJ : Fin m → (jensen α : ZFClass.{u}) :=
          fun i ↦ ⟨(bsB i).1, skolemIter_subset hSU n (bsB i).2⟩
        obtain ⟨ψ, hψSat⟩ := exists_boundedFormula_of_mem_formStage h hcStage (m + 1)
        let fPsi : Fin (m + 1) → Fin (m + 1) := Fin.snoc (fun i : Fin m ↦ i.succ) 0
        let fWL : Fin 2 → Fin (m + 2) := ![Fin.last (m + 1), (0 : Fin (m + 1)).castSucc]
        let fPsiW : Fin (m + 1) → Fin (m + 2) :=
          Fin.snoc (fun i : Fin m ↦ i.succ.castSucc) (Fin.last (m + 1))
        let χ : Language.set.BoundedFormula Empty (m + 1) :=
          mapVars fPsi ψ ⊓ ((mapVars fWL phiGlobalWL.{u}).imp (mapVars fPsiW ψ).not).all
        have hSatEquiv : ∀ w : (jensen α : ZFClass.{u}),
            ψ.Realize Empty.elim (Fin.snoc bsJ w) ↔
              ∃ t ∈ finSeqs (jensen α),
                IsExt (encodeTuple bsB) (natZF m) w.1 t ∧ pair c t ∈ satAll (jensen α) := by
          intro w
          have hEncEq : encodeTuple (Fin.snoc bsJ w) =
              insert (pair (natZF m) w.1) (encodeTuple bsB) := by
            rw [encodeTuple_snoc]; rfl
          constructor
          · intro hψw
            refine ⟨encodeTuple (Fin.snoc bsJ w), encodeTuple_mem_finSeqs _,
              isExt_iff.mpr hEncEq, (hψSat (jensen α) (Fin.snoc bsJ w)).mp hψw⟩
          · rintro ⟨t, _, htExt, htSat⟩
            have htEq : t = encodeTuple (Fin.snoc bsJ w) :=
              (isExt_iff.mp htExt).trans hEncEq.symm
            exact (hψSat (jensen α) (Fin.snoc bsJ w)).mpr (htEq ▸ htSat)
        have hχUniq : ∀ z : (jensen α : ZFClass.{u}),
            z = ⟨x, hxJ⟩ ↔ χ.Realize Empty.elim (Fin.cons z bsJ) := by
          intro z
          have h1 : Fin.cons z bsJ ∘ fPsi = Fin.snoc bsJ z := by
            funext i
            cases i using Fin.lastCases with
            | last => simp only [Function.comp_apply, fPsi, Fin.snoc_last, Fin.cons_zero]
            | cast j => simp only [Function.comp_apply, fPsi, Fin.snoc_castSucc, Fin.cons_succ]
          have h2 : ∀ w : (jensen α : ZFClass.{u}),
              Fin.snoc (Fin.cons z bsJ) w ∘ fWL = ![w, z] := fun w ↦ by
            funext i
            match i with
            | 0 => simp only [Function.comp_apply, fWL, Matrix.cons_val_zero, Fin.snoc_last]
            | 1 => simp only [Function.comp_apply, fWL, Matrix.cons_val_one, Matrix.cons_val_zero,
                Fin.snoc_castSucc, Fin.cons_zero]
          have h3 : ∀ w : (jensen α : ZFClass.{u}),
              Fin.snoc (Fin.cons z bsJ) w ∘ fPsiW = Fin.snoc bsJ w := fun w ↦ by
            funext i
            cases i using Fin.lastCases with
            | last => simp only [Function.comp_apply, fPsiW, Fin.snoc_last]
            | cast j => simp only [Function.comp_apply, fPsiW, Fin.snoc_castSucc, Fin.cons_succ]
          simp only [χ, BoundedFormula.realize_inf, BoundedFormula.realize_all,
            BoundedFormula.realize_imp, BoundedFormula.realize_not, mapVars_realize, h1]
          have hTail : (∀ w : (jensen α : ZFClass.{u}),
              phiGlobalWL.{u}.Realize Empty.elim (Fin.snoc (Fin.cons z bsJ) w ∘ fWL) →
              ¬ ψ.Realize Empty.elim (Fin.snoc (Fin.cons z bsJ) w ∘ fPsiW)) ↔
              (∀ w : (jensen α : ZFClass.{u}),
                pair w.1 z.1 ∈ sOrder (Ordinal.omega0 * α) →
                ¬ ψ.Realize Empty.elim (Fin.snoc bsJ w)) := by
            refine forall_congr' fun w ↦ ?_
            rw [h2 w, h3 w, realize_phiGlobalWL_jensen_iff hα]
          rw [hTail]
          have hEqS' : s' = encodeTuple (Fin.snoc bsJ ⟨x, hxJ⟩) := by
            rw [isExt_iff.mp hExt, encodeTuple_snoc]; rfl
          have hxSat : ψ.Realize Empty.elim (Fin.snoc bsJ ⟨x, hxJ⟩) :=
            (hSatEquiv ⟨x, hxJ⟩).mpr ⟨s', hEqS' ▸ encodeTuple_mem_finSeqs _, hExt, hSat⟩
          constructor
          · rintro rfl
            refine ⟨hxSat, fun w hwlt hψw ↦ ?_⟩
            rcases hMin w.1 w.2 ((hSatEquiv w).mp hψw) with hEq | hgt
            · exact hwo.wf.irrefl.irrefl w (hEq ▸ hwlt)
            · exact hwo.wf.asymm.asymm w ⟨x, hxJ⟩ hwlt hgt
          · rintro ⟨hψz, hzMin⟩
            rcases hMin z.1 z.2 ((hSatEquiv z).mp hψz) with hEq | hlt
            · exact Subtype.ext hEq
            · exact (hzMin ⟨x, hxJ⟩ hlt hxSat).elim
        have hbsDef : ∀ i : Fin m, ∃ (k : ℕ) (ps : Fin k → (jensen α : ZFClass.{u}))
            (φ : Language.set.BoundedFormula Empty (k + 1)),
            (∀ j, (ps j).1 ∈ S) ∧
            ∀ z : (jensen α : ZFClass.{u}),
              z = bsJ i ↔ φ.Realize Empty.elim (Fin.cons z ps) := fun i ↦ by
          obtain ⟨hiJ, k, ps, φ, hpsS, huniq⟩ := ih (bsB i).1 (bsB i).2
          exact ⟨k, ps, φ, hpsS, fun z ↦ (by
            have hEq : bsJ i = ⟨(bsB i).1, hiJ⟩ := Subtype.ext rfl
            rw [hEq]; exact huniq z)⟩
        let fPad : Fin (m + 1) → Fin ((m + 0) + 1) :=
          Fin.cons 0 (fun i : Fin m ↦ (Fin.castAdd 0 i).succ)
        obtain ⟨k, ps, φOut, hpsS, hφOutR⟩ :=
          hElim m 0 bsJ Fin.elim0 (fun j ↦ j.elim0) hbsDef (mapVars fPad χ)
        refine ⟨hxJ, k, ps, φOut, hpsS, fun z ↦ (hχUniq z).trans ?_⟩
        rw [← hφOutR z, mapVars_realize]
        refine iff_of_eq (congrArg (χ.Realize Empty.elim) (funext fun idx ↦ ?_))
        cases idx using Fin.cases with
        | zero => simp only [Function.comp_apply, fPad, Fin.cons_zero]
        | succ i => simp only [Function.comp_apply, fPad, Fin.cons_succ, Fin.addCases_left]
  intro x hx
  obtain ⟨n, hn⟩ := mem_skolemHull_iff.mp hx
  exact hIter n x hn

/-! ### 4. Tarski–Vaught and Lévy-Elementarity for `InJensenSigmaHull` -/

/-- Under `HasLevyCollection α (k + 1)`, the $\Sigma_{k+1}$-hull
`H := (jensen α).sep (InJensenSigmaHull α (k + 1) ρ q)` satisfies Tarski–Vaught closure for every
`IsLevySigma (k + 1)` formula. -/
theorem inJensenSigmaHull_tarskiVaught_sigma {α ρ : Ordinal.{u}} {k : ℕ}
    (hα : 0 < α) (hColl : HasLevyCollection α (k + 1))
    {q : List Ordinal.{u}} (hqM : ∀ j : Fin q.length, (q.get j).toZFSet ∈ jensen α)
    {m : ℕ} (φ : Language.set.BoundedFormula Empty (m + 1))
    (hφS : IsLevySigma (k + 1) φ)
    (xs : Fin m → (((jensen α).sep (InJensenSigmaHull α (k + 1) ρ q)) : ZFClass.{u}))
    (hex : ∃ y : (jensen α : ZFClass.{u}),
      φ.Realize Empty.elim
        (Fin.snoc (fun i ↦ (⟨(xs i).1, (mem_sep.mp (xs i).2).1⟩ : (jensen α : ZFClass.{u}))) y)) :
    ∃ y : (((jensen α).sep (InJensenSigmaHull α (k + 1) ρ q)) : ZFClass.{u}),
      φ.Realize Empty.elim
        (Fin.snoc (fun i ↦ (⟨(xs i).1, (mem_sep.mp (xs i).2).1⟩ : (jensen α : ZFClass.{u})))
          ⟨y.1, (mem_sep.mp y.2).1⟩) := by
  obtain ⟨y₀, hy₀⟩ := hex
  let xsJ : Fin m → (jensen α : ZFClass.{u}) := fun i ↦ ⟨(xs i).1, (mem_sep.mp (xs i).2).1⟩
  have h0J : (∅ : ZFSet.{u}) ∈ jensen α := (isRudClosedSet_jensen_of_pos hα).empty_mem
  let fPad : Fin (m + 1) → Fin (m + 2) := Fin.snoc (fun i : Fin m ↦ i.succ.succ) 0
  let φ' : Language.set.BoundedFormula Empty (m + 2) := mapVars fPad φ
  have hφ'R : ∀ y : (jensen α : ZFClass.{u}),
      φ'.Realize Empty.elim (Fin.cons y (Fin.cons ⟨∅, h0J⟩ xsJ)) ↔
        φ.Realize Empty.elim (Fin.snoc xsJ y) := fun y ↦ by
    rw [mapVars_realize]
    refine iff_of_eq (congrArg (φ.Realize Empty.elim) (funext fun idx ↦ ?_))
    cases idx using Fin.lastCases with
    | last => simp only [Function.comp_apply, fPad, Fin.snoc_last, Fin.cons_zero]
    | cast i => simp only [Function.comp_apply, fPad, Fin.snoc_castSucc, Fin.cons_succ]
  obtain ⟨ψ, hψS, hsub, hunif⟩ :=
    exists_paramFree_sigmaUnif_of_hasLevyCollection hα hColl φ' (isLevySigma_mapVars hφS fPad)
  obtain ⟨y, hψy, huniq⟩ := hunif xsJ ⟨∅, h0J⟩ ⟨y₀, (hφ'R y₀).mpr hy₀⟩
  have hφy : φ.Realize Empty.elim (Fin.snoc xsJ y) := (hφ'R y).mp (hsub xsJ ⟨∅, h0J⟩ y hψy)
  have hyHull : InJensenSigmaHull α (k + 1) ρ q y.1 := by
    refine inJensenSigmaHull_of_unique_def (Nat.succ_le_succ (Nat.zero_le k)) hqM
      (Fin.cons ⟨∅, h0J⟩ xsJ) (fun i ↦ ?_) hψS y.2 (fun z ↦ ⟨fun h ↦ h ▸ hψy, huniq z⟩)
    cases i using Fin.cases with
    | zero => exact inJensenSigmaHull_empty hα hqM
    | succ j => exact (mem_sep.mp (xs j).2).2
  exact ⟨⟨y.1, mem_sep.mpr ⟨y.2, hyHull⟩⟩, hφy⟩

/-- Elementarity of `H := (jensen α).sep (InJensenSigmaHull α (k + 1) ρ q)` inside `jensen α` for
all `IsDelta0` formulas, all `θ.ex` (`IsLevyPi k θ`), and all `ψ.ex.ex` (`ψ.IsDelta0`). -/
theorem inJensenSigmaHull_elem_pres {α ρ : Ordinal.{u}} {k : ℕ}
    (hα : 0 < α) (hColl : HasLevyCollection α (k + 1))
    {q : List Ordinal.{u}} (hqM : ∀ j : Fin q.length, (q.get j).toZFSet ∈ jensen α) :
    let H : ZFSet.{u} := (jensen α).sep (InJensenSigmaHull α (k + 1) ρ q)
    let coeH : ∀ {m : ℕ}, (Fin m → (H : ZFClass.{u})) → Fin m → (jensen α : ZFClass.{u}) :=
      fun xs i ↦ ⟨(xs i).1, (mem_sep.mp (xs i).2).1⟩
    (∀ {m : ℕ} (φ : Language.set.BoundedFormula Empty m), φ.IsDelta0 →
      ∀ xs : Fin m → (H : ZFClass.{u}),
        φ.Realize Empty.elim xs ↔ φ.Realize Empty.elim (coeH xs)) ∧
    (∀ {m : ℕ} (θ : Language.set.BoundedFormula Empty (m + 1)), IsLevyPi k θ →
      ∀ xs : Fin m → (H : ZFClass.{u}),
        θ.ex.Realize Empty.elim xs ↔ θ.ex.Realize Empty.elim (coeH xs)) ∧
    (∀ {m : ℕ} (ψ : Language.set.BoundedFormula Empty (m + 2)), ψ.IsDelta0 →
      ∀ xs : Fin m → (H : ZFClass.{u}),
        ψ.ex.ex.Realize Empty.elim xs ↔ ψ.ex.ex.Realize Empty.elim (coeH xs)) := by
  intro H coeH
  have hHU : H ⊆ jensen α := fun _ hx ↦ (mem_sep.mp hx).1
  have hSnocCoe : ∀ {m : ℕ} (xs : Fin m → (H : ZFClass.{u})) (a : (H : ZFClass.{u})),
      coeH (Fin.snoc xs a) = Fin.snoc (coeH xs) ⟨a.1, hHU a.2⟩ := fun xs a ↦ by
    funext i
    cases i using Fin.lastCases with
    | last => simp [coeH]
    | cast j => simp [coeH]
  have hDelta0 : ∀ {m : ℕ} (φ : Language.set.BoundedFormula Empty m), φ.IsDelta0 →
      ∀ xs : Fin m → (H : ZFClass.{u}),
        φ.Realize Empty.elim xs ↔ φ.Realize Empty.elim (coeH xs) := by
    intro m φ hφ
    induction hφ with
    | falsum => intro _; exact Iff.rfl
    | equal t₁ t₂ =>
      intro xs
      simp only [BoundedFormula.realize_bdEqual]
      constructor
      · intro h; apply Subtype.ext
        rw [← term_realize_coe_val hHU xs t₁, ← term_realize_coe_val hHU xs t₂, h]
      · intro h; apply Subtype.ext
        rw [term_realize_coe_val hHU xs t₁, term_realize_coe_val hHU xs t₂, h]
    | mem t₁ t₂ =>
      intro xs
      simp only [Term.realize_bdMem, relMap_mem_coe_iff, term_realize_coe_val hHU xs t₁,
        term_realize_coe_val hHU xs t₂]
      exact Iff.rfl
    | imp _ _ ih₁ ih₂ =>
      intro xs
      simp only [BoundedFormula.realize_imp, ih₁ xs, ih₂ xs]
    | @bdAll m₀ b ψ hψ ih =>
      intro xs
      simp only [BoundedFormula.realize_bdAll, relMap_mem_coe_iff]
      constructor
      · intro hH y hy
        by_contra hnot
        let χ : Language.set.BoundedFormula Empty (m₀ + 1) :=
          ((Term.var (Sum.inr (Fin.last m₀))).bdMem (b.liftAt 1 m₀)) ⊓ ψ.not
        have hχS : IsLevySigma (k + 1) χ :=
          ((BoundedFormula.IsDelta0.mem _ _).inf hψ.not).isLevySigma (k + 1)
        have hyχ : χ.Realize Empty.elim (Fin.snoc (coeH xs) y) := by
          simp only [χ, BoundedFormula.realize_inf, Term.realize_bdMem, BoundedFormula.realize_not,
            relMap_mem_coe_iff, Term.realize_var, Sum.elim_inr, Fin.snoc_last,
            Term.realize_liftAt_one_self]
          exact ⟨hy, hnot⟩
        obtain ⟨a, haχ⟩ :=
          inJensenSigmaHull_tarskiVaught_sigma (ρ := ρ) hα hColl hqM χ hχS xs ⟨y, hyχ⟩
        simp only [χ, BoundedFormula.realize_inf, Term.realize_bdMem, BoundedFormula.realize_not,
          relMap_mem_coe_iff, Term.realize_var, Sum.elim_inr, Fin.snoc_last,
          Term.realize_liftAt_one_self] at haχ
        rw [← term_realize_coe_val hHU xs b] at haχ
        have haH := hH a haχ.1
        rw [ih (Fin.snoc xs a), hSnocCoe] at haH
        exact haχ.2 haH
      · intro hJ a ha
        rw [ih (Fin.snoc xs a), hSnocCoe]
        exact hJ ⟨a.1, hHU a.2⟩ (term_realize_coe_val hHU xs b ▸ ha)
    | @bdEx m₀ b ψ hψ ih =>
      intro xs
      simp only [BoundedFormula.realize_bdEx, relMap_mem_coe_iff]
      constructor
      · rintro ⟨a, ha, hψa⟩
        rw [ih (Fin.snoc xs a), hSnocCoe] at hψa
        exact ⟨⟨a.1, hHU a.2⟩, term_realize_coe_val hHU xs b ▸ ha, hψa⟩
      · rintro ⟨y, hy, hψy⟩
        let χ : Language.set.BoundedFormula Empty (m₀ + 1) :=
          ((Term.var (Sum.inr (Fin.last m₀))).bdMem (b.liftAt 1 m₀)) ⊓ ψ
        have hχS : IsLevySigma (k + 1) χ :=
          ((BoundedFormula.IsDelta0.mem _ _).inf hψ).isLevySigma (k + 1)
        have hyχ : χ.Realize Empty.elim (Fin.snoc (coeH xs) y) := by
          simp only [χ, BoundedFormula.realize_inf, Term.realize_bdMem, relMap_mem_coe_iff,
            Term.realize_var, Sum.elim_inr, Fin.snoc_last, Term.realize_liftAt_one_self]
          exact ⟨hy, hψy⟩
        obtain ⟨a, haχ⟩ :=
          inJensenSigmaHull_tarskiVaught_sigma (ρ := ρ) hα hColl hqM χ hχS xs ⟨y, hyχ⟩
        simp only [χ, BoundedFormula.realize_inf, Term.realize_bdMem, relMap_mem_coe_iff,
          Term.realize_var, Sum.elim_inr, Fin.snoc_last, Term.realize_liftAt_one_self] at haχ
        refine ⟨a, term_realize_coe_val hHU xs b ▸ haχ.1, ?_⟩
        rw [ih (Fin.snoc xs a), hSnocCoe]; exact haχ.2
  have hLevy : ∀ l : ℕ, l ≤ k →
      (∀ {m : ℕ} (φ : Language.set.BoundedFormula Empty m), IsLevySigma l φ →
        ∀ xs : Fin m → (H : ZFClass.{u}),
          φ.Realize Empty.elim xs ↔ φ.Realize Empty.elim (coeH xs)) ∧
      (∀ {m : ℕ} (φ : Language.set.BoundedFormula Empty m), IsLevyPi l φ →
        ∀ xs : Fin m → (H : ZFClass.{u}),
          φ.Realize Empty.elim xs ↔ φ.Realize Empty.elim (coeH xs)) := by
    intro l
    induction l with
    | zero => intro _; exact ⟨fun φ hφ ↦ hDelta0 φ hφ, fun φ hφ ↦ hDelta0 φ hφ⟩
    | succ l ihl =>
      intro hl1
      have hSigma : ∀ {m : ℕ} (φ : Language.set.BoundedFormula Empty m), IsLevySigma (l + 1) φ →
          ∀ xs : Fin m → (H : ZFClass.{u}),
            φ.Realize Empty.elim xs ↔ φ.Realize Empty.elim (coeH xs) := by
        intro m φ hφ
        have hStep := isLevySigma_succ_iff.mp hφ
        clear hφ
        induction hStep with
        | of_base hp => exact (ihl (Nat.le_of_succ_le hl1)).2 _ hp
        | inf _ _ ih₁ ih₂ =>
          intro xs; simp only [BoundedFormula.realize_inf, ih₁ xs, ih₂ xs]
        | sup _ _ ih₁ ih₂ =>
          intro xs; simp only [BoundedFormula.realize_sup, ih₁ xs, ih₂ xs]
        | @bdAll m₀ b ψ hψ ihψ =>
          intro xs
          simp only [BoundedFormula.realize_bdAll, relMap_mem_coe_iff]
          constructor
          · intro hH y hy
            by_contra hnot
            obtain ⟨ψNeg, hψNegPi, hψNegR⟩ :=
              exists_isLevyPi_not_of_isLevySigma.{u + 1}
                (isLevySigma_succ_iff.mpr hψ)
            have hψNegS : IsLevySigma (k + 1) ψNeg := (hψNegPi.mono hl1).isLevySigma_succ
            let χ : Language.set.BoundedFormula Empty (m₀ + 1) :=
              ((Term.var (Sum.inr (Fin.last m₀))).bdMem (b.liftAt 1 m₀)) ⊓ ψNeg
            have hχS : IsLevySigma (k + 1) χ :=
              ((BoundedFormula.IsDelta0.mem _ _).isLevySigma (k + 1)).inf hψNegS
            have hyχ : χ.Realize Empty.elim (Fin.snoc (coeH xs) y) := by
              simp only [χ, BoundedFormula.realize_inf, Term.realize_bdMem, relMap_mem_coe_iff,
                Term.realize_var, Sum.elim_inr, Fin.snoc_last, Term.realize_liftAt_one_self,
                hψNegR]
              exact ⟨hy, hnot⟩
            obtain ⟨a, haχ⟩ :=
              inJensenSigmaHull_tarskiVaught_sigma (ρ := ρ) hα hColl hqM χ hχS xs ⟨y, hyχ⟩
            simp only [χ, BoundedFormula.realize_inf, Term.realize_bdMem, relMap_mem_coe_iff,
              Term.realize_var, Sum.elim_inr, Fin.snoc_last, Term.realize_liftAt_one_self,
              hψNegR] at haχ
            rw [← term_realize_coe_val hHU xs b] at haχ
            have haH := hH a haχ.1
            rw [ihψ (Fin.snoc xs a), hSnocCoe] at haH
            exact haχ.2 haH
          · intro hJ a ha
            rw [ihψ (Fin.snoc xs a), hSnocCoe]
            exact hJ ⟨a.1, hHU a.2⟩ (term_realize_coe_val hHU xs b ▸ ha)
        | @bdEx m₀ b ψ hψ ihψ =>
          intro xs
          simp only [BoundedFormula.realize_bdEx, relMap_mem_coe_iff]
          constructor
          · rintro ⟨a, ha, hψa⟩
            rw [ihψ (Fin.snoc xs a), hSnocCoe] at hψa
            exact ⟨⟨a.1, hHU a.2⟩, term_realize_coe_val hHU xs b ▸ ha, hψa⟩
          · rintro ⟨y, hy, hψy⟩
            have hψS : IsLevySigma (k + 1) ψ :=
              (isLevySigma_succ_iff.mpr hψ).mono (Nat.le_succ_of_le hl1)
            let χ : Language.set.BoundedFormula Empty (m₀ + 1) :=
              ((Term.var (Sum.inr (Fin.last m₀))).bdMem (b.liftAt 1 m₀)) ⊓ ψ
            have hχS : IsLevySigma (k + 1) χ :=
              ((BoundedFormula.IsDelta0.mem _ _).isLevySigma (k + 1)).inf hψS
            have hyχ : χ.Realize Empty.elim (Fin.snoc (coeH xs) y) := by
              simp only [χ, BoundedFormula.realize_inf, Term.realize_bdMem, relMap_mem_coe_iff,
                Term.realize_var, Sum.elim_inr, Fin.snoc_last, Term.realize_liftAt_one_self]
              exact ⟨hy, hψy⟩
            obtain ⟨a, haχ⟩ :=
              inJensenSigmaHull_tarskiVaught_sigma (ρ := ρ) hα hColl hqM χ hχS xs ⟨y, hyχ⟩
            simp only [χ, BoundedFormula.realize_inf, Term.realize_bdMem, relMap_mem_coe_iff,
              Term.realize_var, Sum.elim_inr, Fin.snoc_last, Term.realize_liftAt_one_self] at haχ
            refine ⟨a, term_realize_coe_val hHU xs b ▸ haχ.1, ?_⟩
            rw [ihψ (Fin.snoc xs a), hSnocCoe]; exact haχ.2
        | @ex m₀ ψ hψ ihψ =>
          intro xs
          simp only [BoundedFormula.realize_ex]
          constructor
          · rintro ⟨a, hψa⟩
            rw [ihψ (Fin.snoc xs a), hSnocCoe] at hψa
            exact ⟨⟨a.1, hHU a.2⟩, hψa⟩
          · rintro ⟨y, hψy⟩
            have hψS : IsLevySigma (k + 1) ψ :=
              (isLevySigma_succ_iff.mpr hψ).mono (Nat.le_succ_of_le hl1)
            obtain ⟨a, ha⟩ :=
              inJensenSigmaHull_tarskiVaught_sigma (ρ := ρ) hα hColl hqM ψ hψS xs ⟨y, hψy⟩
            refine ⟨a, ?_⟩
            rw [ihψ (Fin.snoc xs a), hSnocCoe]; exact ha
      refine ⟨hSigma, fun φ hφ xs ↦ ?_⟩
      obtain ⟨ψ, hψS, hψR⟩ := exists_isLevySigma_not_of_isLevyPi.{u + 1} hφ
      have hEq := hSigma ψ hψS xs
      rw [hψR (H : ZFClass.{u}) xs, hψR (jensen α : ZFClass.{u}) (coeH xs)] at hEq
      exact not_iff_not.mp hEq
  refine ⟨hDelta0, fun θ hθPi xs ↦ ?_, fun ψ hψD0 xs ↦ ?_⟩
  · simp only [BoundedFormula.realize_ex]
    constructor
    · rintro ⟨a, hθa⟩
      rw [(hLevy k le_rfl).2 θ hθPi (Fin.snoc xs a), hSnocCoe] at hθa
      exact ⟨⟨a.1, hHU a.2⟩, hθa⟩
    · rintro ⟨y, hθy⟩
      obtain ⟨a, ha⟩ := inJensenSigmaHull_tarskiVaught_sigma (ρ := ρ) hα hColl hqM
        θ hθPi.isLevySigma_succ xs ⟨y, hθy⟩
      refine ⟨a, ?_⟩
      rw [(hLevy k le_rfl).2 θ hθPi (Fin.snoc xs a), hSnocCoe]; exact ha
  · simp only [BoundedFormula.realize_ex]
    constructor
    · rintro ⟨a₁, a₂, hψa⟩
      rw [hDelta0 ψ hψD0 (Fin.snoc (Fin.snoc xs a₁) a₂), hSnocCoe, hSnocCoe] at hψa
      exact ⟨⟨a₁.1, hHU a₁.2⟩, ⟨a₂.1, hHU a₂.2⟩, hψa⟩
    · rintro ⟨y₁, y₂, hψy⟩
      have hEx1S : IsLevySigma (k + 1) ψ.ex :=
        ((hψD0.isLevySigma 1).ex).mono (Nat.succ_le_succ (Nat.zero_le k))
      obtain ⟨a₁, ha₁⟩ := inJensenSigmaHull_tarskiVaught_sigma (ρ := ρ) hα hColl hqM
        ψ.ex hEx1S xs ⟨y₁, BoundedFormula.realize_ex.mpr ⟨y₂, hψy⟩⟩
      rw [BoundedFormula.realize_ex] at ha₁
      obtain ⟨y₂', hy₂'⟩ := ha₁
      let xs1 : Fin (_ + 1) → (H : ZFClass.{u}) := Fin.snoc xs a₁
      have hsc : (fun i ↦ (⟨(xs1 i).1, (mem_sep.mp (xs1 i).2).1⟩ :
          (jensen α : ZFClass.{u}))) = Fin.snoc (coeH xs) ⟨a₁.1, hHU a₁.2⟩ :=
        hSnocCoe xs a₁
      obtain ⟨a₂, ha₂⟩ := inJensenSigmaHull_tarskiVaught_sigma (ρ := ρ) hα hColl hqM
        ψ (hψD0.isLevySigma (k + 1)) xs1 ⟨y₂', by rw [hsc]; exact hy₂'⟩
      refine ⟨a₁, a₂, ?_⟩
      rw [hDelta0 ψ hψD0 (Fin.snoc xs1 a₂), hSnocCoe, hSnocCoe]
      rwa [hsc] at ha₂

end ZFSet
