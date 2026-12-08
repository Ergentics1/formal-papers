module

public import PaperLib.Analysis.AnalyticOMinimality.PowerField.ModelCuts
public import PaperLib.Analysis.AnalyticOMinimality.PowerField.AnalyticStruct
public import PaperLib.Analysis.AnalyticOMinimality.PowerField.UniformFinite

/-!
# Analytic Transfer Infrastructure for `ℝ_an`-Bounded Restricted Power Models

This module provides the o-minimality, syntactic transfer, and Puiseux-curve-selection lemmas
used in the valuation-theoretic analysis of models of `realExpansionTheory
(restrictedPowerFamily K)`:

- `isStronglyOMinimal_restrictedPowerFamily`: `realExpansion (restrictedPowerFamily K)` is
  strongly o-minimal on `ℝ`.
- `isOMinimal_of_models_restrictedPowerFamily`: every model `N ⊨ realExpansionTheory
  (restrictedPowerFamily K)` is o-minimal.
- Syntactic formula combinators (`reConst`, `reAdd`, `reMul`, `reLe`, `reLt`, `reExLast`,
  `reAllLast`, `reExSuffix`, `reEvalAtConst`), parameter extraction
  (`exists_formula_graph_of_definableFun`), closure of `B`-definable unary functions under
  field operations, and the cut-preservation lemma `mem_Icc_realEmbed_of_definable₁`.
- Pure `ℝ_an` Puiseux transfer lemmas:
  - `not_eventually_superpoly_doubling_analytic` (Lemma A): rules out superpolynomial doubling
    in an `ℝ_an`-definable family of positive strictly increasing functions.
  - `exists_rat_log_div_log_two_analytic` (Lemma B): deduces `Real.log lam / Real.log 2 ∈ ℚ`
    from approximate doubling by `lam > 1` in an `ℝ_an`-definable family.
- Syntactic witness formulas (`superpolyWitnessFormula`, `approxDoublingWitnessFormula`) and
  their realization equivalences, together with `eq_rpow_of_mul_mono_or_anti` characterizing
  positive multiplicative monotone/antitone functions on `(0, ∞)`.
-/

@[expose] public section

namespace Real

open FirstOrder FirstOrder.Language Set Filter
open scoped Topology

/-! ### 1. Strong O-Minimality and `ℝ_an` Definability for `restrictedPowerFamily K` -/

/-- `realExpansion (restrictedPowerFamily K)` is strongly o-minimal on `ℝ`. -/
theorem isStronglyOMinimal_restrictedPowerFamily (K : Subfield ℝ) :
    (realExpansion (restrictedPowerFamily K)).IsStronglyOMinimal ℝ :=
  isStronglyOMinimal_realExpansion_of_isExpansion
    (analyticOMinimalStructure_isExpansion_restrictedPowerFamily K)

/-- Every definable set in `realExpansion (restrictedPowerFamily K)` on `ℝ` is definable in
`analyticOMinimalStructure` (`ℝ_an`). -/
theorem isDefinable_analytic_of_realExpansion_restrictedPower (K : Subfield ℝ) {n : ℕ}
    {S : Set (Fin n → ℝ)}
    (hS : (Set.univ : Set ℝ).Definable (realExpansion (restrictedPowerFamily K)) S) :
    analyticOMinimalStructure.IsDefinable S :=
  Real.isDefinable_of_definable_realExpansion
    (fun hQF ↦ OMinimalStructure.isDefinable_of_isQFDefinableIn
      (analyticOMinimalStructure_isExpansion_restrictedPowerFamily K) hQF)
    hS

/-- Every parameter-free formula in `realExpansion (restrictedPowerFamily K)` defines an
`ℝ_an`-definable set on `ℝ`. -/
theorem isDefinable_analytic_of_formula_restrictedPower (K : Subfield ℝ) {n : ℕ}
    (φ : (realExpansion (restrictedPowerFamily K)).Formula (Fin n)) :
    analyticOMinimalStructure.IsDefinable {x : Fin n → ℝ | φ.Realize x} := by
  have h := Real.isDefinable_of_boundedFormula_realExpansion
    (fun hQF ↦ OMinimalStructure.isDefinable_of_isQFDefinableIn
      (analyticOMinimalStructure_isExpansion_restrictedPowerFamily K) hQF)
    (BoundedFormula.relabel Sum.inr φ)
  convert h using 1
  ext x
  exact (Formula.realize_relabel_sumInr φ).symm

/-- Every model `N ⊨ realExpansionTheory (restrictedPowerFamily K)` is o-minimal. -/
theorem isOMinimal_of_models_restrictedPowerFamily (K : Subfield ℝ) (N : Type*)
    [Field N] [LinearOrder N] [IsStrictOrderedRing N]
    [(realExpansion (restrictedPowerFamily K)).Structure N]
    [CompatibleRealExpansion (restrictedPowerFamily K) N]
    [N ⊨ realExpansionTheory (restrictedPowerFamily K)] :
    (realExpansion (restrictedPowerFamily K)).IsOMinimal N :=
  isOMinimal_of_models_realExpansionTheory (isStronglyOMinimal_restrictedPowerFamily K)

/-! ### 2. Syntactic Formula Combinators and Transfer Helpers -/

lemma compatibleRealExpansion_real (F : FunctionFamily) :
    CompatibleRealExpansion F ℝ :=
  ⟨rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ Iff.rfl⟩

lemma models_realExpansionTheory_real (F : FunctionFamily) :
    ℝ ⊨ realExpansionTheory F :=
  ⟨fun _ h ↦ h⟩

lemma realEmbed_real (F : FunctionFamily) (r : ℝ) :
    @realEmbed F ℝ _ _ _ _ (compatibleRealExpansion_real F)
      (models_realExpansionTheory_real F) r = r := rfl

lemma realize_real_of_model {F : FunctionFamily} {N : Type*}
    [(realExpansion F).Structure N] [N ⊨ realExpansionTheory F]
    (σ : (realExpansion F).Sentence) (hN : N ⊨ σ) : ℝ ⊨ σ := by
  by_contra hR
  have hRnot : ℝ ⊨ ∼σ := by
    rw [Sentence.Realize, Formula.realize_not]
    exact hR
  have hNnot : N ⊨ ∼σ := realize_sentence_of_real (∼σ) hRnot
  rw [Sentence.Realize, Formula.realize_not] at hNnot
  exact hNnot hN

/-- Constant term for `r : ℝ` in `realExpansion F`. -/
def reConst (F : FunctionFamily) {k : ℕ} (r : ℝ) : (realExpansion F).Term (Fin k) :=
  Term.func (RealExpansionFunc.constSym (F := F) r : (realExpansion F).Functions 0) finZeroElim

/-- Addition term in `realExpansion F`. -/
def reAdd (F : FunctionFamily) {k : ℕ}
    (s t : (realExpansion F).Term (Fin k)) : (realExpansion F).Term (Fin k) :=
  Term.func (RealExpansionFunc.addSym (F := F) : (realExpansion F).Functions 2) ![s, t]

/-- Multiplication term in `realExpansion F`. -/
def reMul (F : FunctionFamily) {k : ℕ}
    (s t : (realExpansion F).Term (Fin k)) : (realExpansion F).Term (Fin k) :=
  Term.func (RealExpansionFunc.mulSym (F := F) : (realExpansion F).Functions 2) ![s, t]

/-- Non-strict order comparison formula `s ≤ t` in `realExpansion F`. -/
def reLe (F : FunctionFamily) {k : ℕ}
    (s t : (realExpansion F).Term (Fin k)) : (realExpansion F).Formula (Fin k) :=
  BoundedFormula.rel (RealExpansionRel.leSym : (realExpansion F).Relations 2)
    ![s.relabel Sum.inl, t.relabel Sum.inl]

/-- Strict order comparison formula `s < t` in `realExpansion F`. -/
def reLt (F : FunctionFamily) {k : ℕ}
    (s t : (realExpansion F).Term (Fin k)) : (realExpansion F).Formula (Fin k) :=
  reLe F s t ⊓ ∼(Term.equal s t)

/-- Existential quantification over the last coordinate of a `Fin (k + 1)`-formula. -/
noncomputable def reExLast {L : Language} {k : ℕ}
    (φ : L.Formula (Fin (k + 1))) : L.Formula (Fin k) :=
  (φ.relabel (Fin.snoc (fun i : Fin k ↦ Sum.inl i) (Sum.inr (0 : Fin 1)))).iExs (Fin 1)

/-- Universal quantification over the last coordinate of a `Fin (k + 1)`-formula. -/
noncomputable def reAllLast {L : Language} {k : ℕ}
    (φ : L.Formula (Fin (k + 1))) : L.Formula (Fin k) :=
  ∼(reExLast (∼φ))

/-- Existential quantification over the trailing `q` coordinates of a `Fin (p + q)`-formula. -/
noncomputable def reExSuffix {L : Language} {p q : ℕ}
    (φ : L.Formula (Fin (p + q))) : L.Formula (Fin p) :=
  (φ.relabel finSumFinEquiv.symm).iExs (Fin q)

/-- Sentence asserting that a unary formula `φ` holds at the real constant `t`. -/
noncomputable def reEvalAtConst (F : FunctionFamily) (t : ℝ)
    (φ : (realExpansion F).Formula (Fin 1)) : (realExpansion F).Sentence :=
  (reExLast (Term.equal (Term.var (0 : Fin 1)) (reConst F t) ⊓ φ)).relabel Fin.elim0

@[simp] lemma realize_reConst {F : FunctionFamily} {M : Type*}
    [Field M] [LinearOrder M] [IsStrictOrderedRing M]
    [(realExpansion F).Structure M] [CompatibleRealExpansion F M]
    [M ⊨ realExpansionTheory F] {k : ℕ} (v : Fin k → M) (r : ℝ) :
    (reConst F r).realize v = realEmbed F M r := by
  change Structure.funMap (L := realExpansion F) (M := M)
    (RealExpansionFunc.constSym (F := F) r) _ = _
  exact congrArg _ (Subsingleton.elim _ _)

@[simp] lemma realize_reAdd {F : FunctionFamily} {M : Type*}
    [Field M] [LinearOrder M] [IsStrictOrderedRing M]
    [(realExpansion F).Structure M] [CompatibleRealExpansion F M]
    {k : ℕ} (v : Fin k → M) (s t : (realExpansion F).Term (Fin k)) :
    (reAdd F s t).realize v = s.realize v + t.realize v := by
  change Structure.funMap (L := realExpansion F) (M := M)
    (RealExpansionFunc.addSym (F := F)) (fun i : Fin 2 ↦ (![s, t] i).realize v) = _
  have h : (fun i : Fin 2 ↦ (![s, t] i).realize v) = ![s.realize v, t.realize v] := by
    funext i; fin_cases i <;> rfl
  rw [h, CompatibleRealExpansion.funMap_add]
  rfl

@[simp] lemma realize_reMul {F : FunctionFamily} {M : Type*}
    [Field M] [LinearOrder M] [IsStrictOrderedRing M]
    [(realExpansion F).Structure M] [CompatibleRealExpansion F M]
    {k : ℕ} (v : Fin k → M) (s t : (realExpansion F).Term (Fin k)) :
    (reMul F s t).realize v = s.realize v * t.realize v := by
  change Structure.funMap (L := realExpansion F) (M := M)
    (RealExpansionFunc.mulSym (F := F)) (fun i : Fin 2 ↦ (![s, t] i).realize v) = _
  have h : (fun i : Fin 2 ↦ (![s, t] i).realize v) = ![s.realize v, t.realize v] := by
    funext i; fin_cases i <;> rfl
  rw [h, CompatibleRealExpansion.funMap_mul]
  rfl

lemma realize_reLe {F : FunctionFamily} {M : Type*}
    [Field M] [LinearOrder M] [IsStrictOrderedRing M]
    [(realExpansion F).Structure M] [CompatibleRealExpansion F M]
    {k : ℕ} (v : Fin k → M) (s t : (realExpansion F).Term (Fin k)) :
    (reLe F s t).Realize v ↔ s.realize v ≤ t.realize v := by
  change Structure.RelMap (L := realExpansion F) (M := M)
    RealExpansionRel.leSym
    (fun i : Fin 2 ↦ (![s.relabel Sum.inl, t.relabel Sum.inl] i).realize
      (Sum.elim v (default : Fin 0 → M))) ↔ _
  have h : (fun i : Fin 2 ↦ (![s.relabel Sum.inl, t.relabel Sum.inl] i).realize
      (Sum.elim v (default : Fin 0 → M))) = ![s.realize v, t.realize v] := by
    funext i; fin_cases i <;> simp [Term.realize_relabel]
  rw [h, CompatibleRealExpansion.relMap_le]
  rfl

lemma realize_reLt {F : FunctionFamily} {M : Type*}
    [Field M] [LinearOrder M] [IsStrictOrderedRing M]
    [(realExpansion F).Structure M] [CompatibleRealExpansion F M]
    {k : ℕ} (v : Fin k → M) (s t : (realExpansion F).Term (Fin k)) :
    (reLt F s t).Realize v ↔ s.realize v < t.realize v := by
  rw [reLt, Formula.realize_inf, Formula.realize_not, Formula.realize_equal, realize_reLe,
    lt_iff_le_and_ne]

lemma realize_reExLast {L : Language} {M : Type*} [L.Structure M] {k : ℕ}
    (φ : L.Formula (Fin (k + 1))) (v : Fin k → M) :
    (reExLast φ).Realize v ↔ ∃ z : M, φ.Realize (Fin.snoc v z) := by
  simp only [reExLast, Formula.realize_iExs, Formula.realize_relabel]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨u 0, ?_⟩, fun ⟨z, hz⟩ ↦ ⟨fun _ ↦ z, ?_⟩⟩
  · convert hu using 1
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp
    · simp
  · convert hz using 1
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp
    · simp

lemma realize_reAllLast {L : Language} {M : Type*} [L.Structure M] {k : ℕ}
    (φ : L.Formula (Fin (k + 1))) (v : Fin k → M) :
    (reAllLast φ).Realize v ↔ ∀ z : M, φ.Realize (Fin.snoc v z) := by
  rw [reAllLast, Formula.realize_not, realize_reExLast]
  simp only [Formula.realize_not, not_exists, not_not]

lemma realize_reExSuffix {L : Language} {M : Type*} [L.Structure M] {p q : ℕ}
    (φ : L.Formula (Fin (p + q))) (v : Fin p → M) :
    (reExSuffix φ).Realize v ↔ ∃ w : Fin q → M, φ.Realize (Fin.append v w) := by
  simp only [reExSuffix, Formula.realize_iExs, Formula.realize_relabel]
  refine exists_congr fun w ↦ ?_
  have h : (Sum.elim v w ∘ finSumFinEquiv.symm) = Fin.append v w := by
    funext i
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  rw [← h]

lemma realize_reEvalAtConst {F : FunctionFamily} {M : Type*}
    [Field M] [LinearOrder M] [IsStrictOrderedRing M]
    [(realExpansion F).Structure M] [CompatibleRealExpansion F M]
    [M ⊨ realExpansionTheory F] (t : ℝ) (φ : (realExpansion F).Formula (Fin 1)) :
    (M ⊨ reEvalAtConst F t φ) ↔ φ.Realize ![realEmbed F M t] := by
  rw [Sentence.Realize, reEvalAtConst, Formula.realize_relabel, realize_reExLast]
  constructor
  · rintro ⟨z, hz⟩
    rw [Formula.realize_inf, Formula.realize_equal, Term.realize_var, realize_reConst] at hz
    have hz' : z = realEmbed F M t := hz.1
    have hsnoc : Fin.snoc ((default : Empty → M) ∘ Fin.elim0 : Fin 0 → M) z =
        ![realEmbed F M t] := by
      funext i; fin_cases i; exact hz'
    rw [hsnoc] at hz
    exact hz.2
  · intro hφ
    refine ⟨realEmbed F M t, ?_⟩
    rw [Formula.realize_inf, Formula.realize_equal, Term.realize_var, realize_reConst]
    have hsnoc : Fin.snoc ((default : Empty → M) ∘ Fin.elim0 : Fin 0 → M) (realEmbed F M t) =
        ![realEmbed F M t] := by
      funext i; fin_cases i; rfl
    rw [hsnoc]
    exact ⟨rfl, hφ⟩

/-! ### 3. Parameter Extraction, Algebra of Definable Functions, and Cut Preservation -/

section ModelHelpers

variable {F : FunctionFamily} {N : Type*}
  [Field N] [LinearOrder N] [IsStrictOrderedRing N]
  [(realExpansion F).Structure N] [CompatibleRealExpansion F N]
  [hN : N ⊨ realExpansionTheory F]

omit [Field N] [IsStrictOrderedRing N] [CompatibleRealExpansion F N] hN in
/-- Every `B`-definable unary function `g : N → N` is represented by a parameter-free formula
`φ : (realExpansion F).Formula (Fin (m + 2))` evaluated at a finite parameter tuple
`c : Fin m → N` with entries in `B`. -/
lemma exists_formula_graph_of_definableFun
    (B : (realExpansion F).ElementarySubstructure N) {g : N → N}
    (hg : (B : Set N).DefinableFun (realExpansion F) (fun v : Fin 1 → N ↦ g (v 0))) :
    ∃ (m : ℕ) (c : Fin m → N) (φ : (realExpansion F).Formula (Fin (m + 2))),
      (∀ i, c i ∈ (B : Set N)) ∧
      ∀ x y : N, g x = y ↔ φ.Realize (Fin.snoc (Fin.snoc c x) y) := by
  classical
  have hg2 : (B : Set N).Definable (realExpansion F) {v : Fin 2 → N | g (v 0) = v 1} := by
    have hdef2 : (B : Set N).Definable₂ (realExpansion F) (Function.graph g) :=
      definable₂_graph_iff_definableFun.mpr hg
    simpa [Set.Definable₂, Function.graph] using hdef2
  obtain ⟨ψ, hψ⟩ := Set.definable_iff_exists_formula_sum.mp hg2
  let S : Finset (B : Set N) :=
    ψ.freeVarFinset.preimage Sum.inl fun _ _ _ _ h ↦ Sum.inl.inj h
  let m : ℕ := S.card
  let e : S ≃ Fin m := S.equivFin
  let c : Fin m → N := fun i ↦ (e.symm i).1.1
  let mapVar : (B : Set N) ⊕ Fin 2 → Fin (m + 2) := fun z ↦
    match z with
    | Sum.inl a => if ha : a ∈ S then ((e ⟨a, ha⟩).castSucc).castSucc else 0
    | Sum.inr j => if j = 0 then (Fin.last m).castSucc else Fin.last (m + 1)
  refine ⟨m, c, ψ.relabel mapVar, fun i ↦ (e.symm i).1.2, fun x y ↦ ?_⟩
  have hmem : (![x, y] : Fin 2 → N) ∈ {v : Fin 2 → N | g (v 0) = v 1} ↔
      ψ.Realize (Sum.elim (↑) ![x, y]) := by
    rw [hψ]; rfl
  rw [show (g x = y) ↔ (![x, y] : Fin 2 → N) ∈ {v : Fin 2 → N | g (v 0) = v 1} from Iff.rfl,
    hmem, Formula.realize_relabel]
  let w : Fin (m + 2) → N := Fin.snoc (Fin.snoc c x) y
  have hagree : ∀ z : ψ.freeVarFinset,
      Sum.elim (fun a : (B : Set N) ↦ a.1) ![x, y] z.1 = (w ∘ mapVar) z.1 := by
    rintro ⟨z, hz⟩
    cases z with
    | inl a =>
      have haS : a ∈ S := Finset.mem_preimage.mpr hz
      simp only [Sum.elim_inl, Function.comp_apply, mapVar, dite_eq_left_of_eq_true (eq_true haS),
        w, Fin.snoc_castSucc, c, Equiv.symm_apply_apply]
    | inr j =>
      fin_cases j <;> simp [mapVar, w]
  have h1 := BoundedFormula.realize_restrictFreeVar (φ := ψ) (f := id)
    (v := fun z : ψ.freeVarFinset ↦ Sum.elim (fun a : (B : Set N) ↦ a.1) ![x, y] z.1)
    (v' := Sum.elim (fun a : (B : Set N) ↦ a.1) ![x, y]) (xs := default)
    (fun _ ↦ rfl)
  have h2 := BoundedFormula.realize_restrictFreeVar (φ := ψ) (f := id)
    (v := fun z : ψ.freeVarFinset ↦ Sum.elim (fun a : (B : Set N) ↦ a.1) ![x, y] z.1)
    (v' := w ∘ mapVar) (xs := default)
    (fun z ↦ hagree z)
  exact h1.symm.trans h2

omit hN in
lemma definableFun_add_B (B : (realExpansion F).ElementarySubstructure N) :
    (B : Set N).DefinableFun (realExpansion F) (fun v : Fin 2 → N ↦ v 0 + v 1) := by
  have hsym := (Set.DefinableFun.fun_symbol (L := realExpansion F) (M := N)
    (RealExpansionFunc.addSym (F := F))).mono (empty_subset (B : Set N))
  convert hsym using 1
  funext v; exact (CompatibleRealExpansion.funMap_add v).symm

omit hN in
lemma definableFun_mul_B (B : (realExpansion F).ElementarySubstructure N) :
    (B : Set N).DefinableFun (realExpansion F) (fun v : Fin 2 → N ↦ v 0 * v 1) := by
  have hsym := (Set.DefinableFun.fun_symbol (L := realExpansion F) (M := N)
    (RealExpansionFunc.mulSym (F := F))).mono (empty_subset (B : Set N))
  convert hsym using 1
  funext v; exact (CompatibleRealExpansion.funMap_mul v).symm

omit hN in
lemma definableFun_mul_unary (B : (realExpansion F).ElementarySubstructure N)
    {g₁ g₂ : N → N}
    (h₁ : (B : Set N).DefinableFun (realExpansion F) (fun v : Fin 1 → N ↦ g₁ (v 0)))
    (h₂ : (B : Set N).DefinableFun (realExpansion F) (fun v : Fin 1 → N ↦ g₂ (v 0))) :
    (B : Set N).DefinableFun (realExpansion F) (fun v : Fin 1 → N ↦ g₁ (v 0) * g₂ (v 0)) :=
  (definableFun_mul_B B).comp (g := fun v ↦ ![g₁ (v 0), g₂ (v 0)]) fun i ↦ by
    fin_cases i; exacts [h₁, h₂]

lemma definableFun_inv_unary (B : (realExpansion F).ElementarySubstructure N)
    {g : N → N}
    (hg : (B : Set N).DefinableFun (realExpansion F) (fun v : Fin 1 → N ↦ g (v 0))) :
    (B : Set N).DefinableFun (realExpansion F) (fun v : Fin 1 → N ↦ (g (v 0))⁻¹) := by
  have hinv_id :
      (B : Set N).DefinableFun (realExpansion F) (fun v : Fin 1 → N ↦ (v 0)⁻¹) := by
    rw [← definable₂_graph_iff_definableFun, Set.Definable₂]
    have h0B : (0 : N) ∈ (B : Set N) := by
      simpa only [map_zero] using realEmbed_mem_elementarySubstructure (F := F) B 0
    have h1B : (1 : N) ∈ (B : Set N) := by
      simpa only [map_one] using realEmbed_mem_elementarySubstructure (F := F) B 1
    have h0 := (realExpansion F).definableFun_const (Fin 2) h0B
    have h1 := (realExpansion F).definableFun_const (Fin 2) h1B
    have hz0 := (Set.DefinableFun.proj (realExpansion F) (i := (0 : Fin 2))).ofPred_eq h0
    have hz1 := (Set.DefinableFun.proj (realExpansion F) (i := (1 : Fin 2))).ofPred_eq h0
    have hmul1 := (definableFun_mul_B B).ofPred_eq h1
    convert (hz0.inter hz1).union (hz0.compl.inter hmul1) using 1
    ext v
    simp only [Function.graph, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff,
      Set.mem_compl_iff]
    by_cases hv : v 0 = 0
    · simp [hv, eq_comm]
    · simp only [hv, false_and, false_or, not_false_eq_true, true_and]
      constructor
      · intro hv_eq; rw [← hv_eq, mul_inv_cancel₀ hv]
      · intro hv_eq; exact eq_inv_of_mul_eq_one_right hv_eq |>.symm
  exact hinv_id.comp (g := fun v ↦ ![g (v 0)]) fun j ↦ by fin_cases j; exact hg

lemma definableFun_div_unary (B : (realExpansion F).ElementarySubstructure N)
    {g₁ g₂ : N → N}
    (h₁ : (B : Set N).DefinableFun (realExpansion F) (fun v : Fin 1 → N ↦ g₁ (v 0)))
    (h₂ : (B : Set N).DefinableFun (realExpansion F) (fun v : Fin 1 → N ↦ g₂ (v 0))) :
    (B : Set N).DefinableFun (realExpansion F)
      (fun v : Fin 1 → N ↦ g₁ (v 0) / g₂ (v 0)) := by
  simpa only [div_eq_mul_inv] using
    definableFun_mul_unary (g₁ := g₁) (g₂ := fun x ↦ (g₂ x)⁻¹) B h₁
      (definableFun_inv_unary B h₂)

lemma definableFun_pow_unary (B : (realExpansion F).ElementarySubstructure N)
    {g : N → N}
    (hg : (B : Set N).DefinableFun (realExpansion F) (fun v : Fin 1 → N ↦ g (v 0))) :
    ∀ k : ℕ, (B : Set N).DefinableFun (realExpansion F) (fun v : Fin 1 → N ↦ (g (v 0)) ^ k)
  | 0 => by
    have h1B : (1 : N) ∈ (B : Set N) := by
      simpa only [map_one] using realEmbed_mem_elementarySubstructure (F := F) B 1
    simpa only [pow_zero] using (realExpansion F).definableFun_const (Fin 1) h1B
  | k + 1 => by
    simpa only [pow_succ] using
      definableFun_mul_unary (g₁ := fun x ↦ (g x) ^ k) (g₂ := g) B
        (definableFun_pow_unary B hg k) hg

lemma definableFun_zpow_unary (B : (realExpansion F).ElementarySubstructure N)
    {g : N → N}
    (hg : (B : Set N).DefinableFun (realExpansion F) (fun v : Fin 1 → N ↦ g (v 0))) (m : ℤ) :
    (B : Set N).DefinableFun (realExpansion F) (fun v : Fin 1 → N ↦ (g (v 0)) ^ m) := by
  cases m with
  | ofNat k =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast] using definableFun_pow_unary B hg k
  | negSucc k =>
    simpa only [zpow_negSucc] using
      definableFun_inv_unary (g := fun x ↦ (g x) ^ (k + 1)) B
        (definableFun_pow_unary B hg (k + 1))

lemma definableFun_comp_scale (B : (realExpansion F).ElementarySubstructure N)
    {g : N → N}
    (hg : (B : Set N).DefinableFun (realExpansion F) (fun v : Fin 1 → N ↦ g (v 0))) (r : ℝ) :
    (B : Set N).DefinableFun (realExpansion F)
      (fun v : Fin 1 → N ↦ g (realEmbed F N r * v 0)) := by
  have hsc : (B : Set N).DefinableFun (realExpansion F)
      (fun v : Fin 1 → N ↦ realEmbed F N r * v 0) :=
    definableFun_mul_unary (g₁ := fun _ ↦ realEmbed F N r) (g₂ := id) B
      ((realExpansion F).definableFun_const (Fin 1) (realEmbed_mem_elementarySubstructure B r))
      (Set.DefinableFun.proj (realExpansion F) (i := 0))
  exact hg.comp (g := fun v ↦ ![realEmbed F N r * v 0]) fun j ↦ by fin_cases j; exact hsc

/-- If `b > 0` has valuation outside `v(B)` and `S` is a `B`-definable subset of `N` with `b ∈ S`,
then `S` contains `[r₁ * b, r₂ * b]` for all `0 < r₁ ≤ 1 ≤ r₂`. -/
lemma mem_Icc_realEmbed_of_definable₁ [(realExpansion F).IsOMinimal N]
    (B : (realExpansion F).ElementarySubstructure N) {b : N} (hb : 0 < b)
    (hval : ∀ a ∈ (B : Set N), 0 < a → ¬ isPosUnitVal (b / a))
    {S : Set N} (hS : (B : Set N).Definable₁ (realExpansion F) S) (hbS : b ∈ S)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁1 : r₁ ≤ 1) (hr₂1 : 1 ≤ r₂) :
    ∀ u : N, realEmbed F N r₁ * b ≤ u → u ≤ realEmbed F N r₂ * b → u ∈ S := by
  have _ : DenselyOrdered N := denselyOrdered_of_orderedField
  have _ : (realExpansion F).OrderedStructure N := orderedStructure_of_compatibleRealExpansion
  let _ : TopologicalSpace N := Preorder.topology N
  have _ : OrderTopology N := ⟨rfl⟩
  have hS_omin : S.IsFiniteUnionOfPointsAndIntervals :=
    IsOMinimal.isFiniteUnionOfPointsAndIntervals_of_definable₁ (L := realExpansion F)
      (hS.mono (subset_univ _))
  have hFr_def : (B : Set N).Definable₁ (realExpansion F) (frontier S) := definable₁_frontier hS
  have hFr_fin : (frontier S).Finite := hS_omin.finite_frontier
  have hFr_sub_B : frontier S ⊆ (B : Set N) := fun x hx ↦ by
    rw [← B.dcl_eq, mem_dcl_iff]
    exact definable₁_singleton_of_finite_definable₁ hFr_fin hFr_def hx
  have hr₂ : 0 < r₂ := lt_of_lt_of_le one_pos hr₂1
  have hr₁_le : realEmbed F N r₁ * b ≤ b := by
    have := mul_le_mul_of_nonneg_right (realEmbed_le_of_le (F := F) (N := N) hr₁1) hb.le
    simpa only [map_one, one_mul] using this
  have hle_r₂ : b ≤ realEmbed F N r₂ * b := by
    have := mul_le_mul_of_nonneg_right (realEmbed_le_of_le (F := F) (N := N) hr₂1) hb.le
    simpa only [map_one, one_mul] using this
  intro u hu1 hu2
  by_contra huS
  have hub : u ≠ b := fun h ↦ huS (h ▸ hbS)
  have hex : ∃ x₀ ∈ frontier S,
      realEmbed F N r₁ * b ≤ x₀ ∧ x₀ ≤ realEmbed F N r₂ * b := by
    rcases lt_or_gt_of_ne hub with hlt | hgt
    · obtain ⟨x₀, hx₀, h1, h2⟩ :=
        exists_mem_frontier_Icc_of_isFiniteUnionOfPointsAndIntervals
          hS_omin.compl huS (not_not.mpr hbS) hlt
      rw [frontier_compl] at hx₀
      exact ⟨x₀, hx₀, hu1.trans h1, h2.trans hle_r₂⟩
    · obtain ⟨x₀, hx₀, h1, h2⟩ :=
        exists_mem_frontier_Icc_of_isFiniteUnionOfPointsAndIntervals
          hS_omin hbS huS hgt
      exact ⟨x₀, hx₀, hr₁_le.trans h1, h2.trans hu2⟩
  obtain ⟨x₀, hx₀Fr, hlo, hhi⟩ := hex
  have hx₀B : x₀ ∈ (B : Set N) := hFr_sub_B hx₀Fr
  have hx₀_pos : 0 < x₀ :=
    lt_of_lt_of_le (mul_pos ((realEmbed_pos_iff (F := F) (N := N)).mpr hr₁) hb) hlo
  have hunit : isPosUnitVal (b / x₀) :=
    isPosUnitVal_of_le_of_le
      (isPosUnitVal_realEmbed (F := F) (N := N) (inv_pos.mpr hr₂))
      (isPosUnitVal_realEmbed (F := F) (N := N) (inv_pos.mpr hr₁))
      (by
        rw [map_inv₀, le_div_iff₀ hx₀_pos,
          inv_mul_le_iff₀ ((realEmbed_pos_iff (F := F) (N := N)).mpr hr₂)]
        linarith)
      (by
        rw [map_inv₀, div_le_iff₀ hx₀_pos,
          le_inv_mul_iff₀ ((realEmbed_pos_iff (F := F) (N := N)).mpr hr₁)]
        linarith)
  exact hval x₀ hx₀B hx₀_pos hunit

end ModelHelpers

/-! ### 4. Pure `ℝ_an` Puiseux Transfer Lemmas (Lemmas A and B) -/

/-- **Lemma A (No Superpolynomial Doubling in `ℝ_an`)**: an `ℝ_an`-definable family of positive
strictly increasing functions on `[x, 2 * t⁻¹ * x]` cannot satisfy `f(2u) ≥ t⁻¹ * f(u)` on
`[x, t⁻¹ * x]` for arbitrarily small `t > 0`. -/
lemma not_eventually_superpoly_doubling_analytic {m : ℕ}
    {G : Set (Fin (m + 2) → ℝ)}
    {W : Set (Fin (1 + (m + 3)) → ℝ)} (hW : analyticOMinimalStructure.IsDefinable W)
    (hW_mem : ∀ (t : ℝ) (w : Fin (m + 3) → ℝ), 0 < t → Fin.append ![t] w ∈ W →
      let c : Fin m → ℝ := fun i ↦ w (i.castAdd 3)
      let x := w (Fin.natAdd m 0)
      let y₀ := w (Fin.natAdd m 1)
      let y₁ := w (Fin.natAdd m 2)
      0 < x ∧ 0 < y₀ ∧ 0 < y₁ ∧
      Fin.snoc (Fin.snoc c x) y₀ ∈ G ∧
      Fin.snoc (Fin.snoc c (t⁻¹ * x)) y₁ ∈ G ∧
      (∀ u, x ≤ u → t * u ≤ 2 * x → ∃ y, 0 < y ∧ Fin.snoc (Fin.snoc c u) y ∈ G) ∧
      (∀ u y₁' y₂', x ≤ u → t * u ≤ 2 * x →
        Fin.snoc (Fin.snoc c u) y₁' ∈ G →
        Fin.snoc (Fin.snoc c u) y₂' ∈ G → y₁' = y₂') ∧
      (∀ u₁ u₂ y₁' y₂', x ≤ u₁ → u₁ < u₂ → t * u₂ ≤ 2 * x →
        Fin.snoc (Fin.snoc c u₁) y₁' ∈ G →
        Fin.snoc (Fin.snoc c u₂) y₂' ∈ G → y₁' < y₂') ∧
      (∀ u y₁' y₂', x ≤ u → t * u ≤ x →
        Fin.snoc (Fin.snoc c u) y₁' ∈ G → Fin.snoc (Fin.snoc c (2 * u)) y₂' ∈ G →
        y₁' ≤ t * y₂'))
    (hev : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ w : Fin (m + 3) → ℝ, Fin.append ![t] w ∈ W) :
    False := by
  obtain ⟨w, hw_puis, hw_ev⟩ := exists_puiseux_witness_of_isDefinable_analytic hW
    (g := fun _ : Fin 1 ↦ fun t : ℝ ↦ t) (fun _ ↦ isPuiseuxAtZero_id)
    (hev.mono fun t ⟨wt, hwt⟩ ↦ ⟨wt, by
      convert hwt using 1
      funext i
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
      · fin_cases a; simp [Fin.append_left]
      · simp [Fin.append_right]⟩)
  let y₀ : ℝ → ℝ := w (Fin.natAdd m 1)
  let y₁ : ℝ → ℝ := w (Fin.natAdd m 2)
  let h : ℝ → ℝ := fun t ↦ y₁ t / y₀ t
  have hh_puis : IsPuiseuxAtZero h := (hw_puis _).div (hw_puis _)
  have hw_ev' : ∀ᶠ t : ℝ in 𝓝[>] 0, Fin.append ![t] (fun j ↦ w j t) ∈ W :=
    hw_ev.mono fun t ht ↦ by
      convert ht using 1
      funext i
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
      · fin_cases a; simp [Fin.append_left]
      · simp [Fin.append_right]
  have hh_pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < h t := by
    filter_upwards [hw_ev', self_mem_nhdsWithin] with t ht ht0
    have hprop := hW_mem t (fun j ↦ w j t) ht0 ht
    exact div_pos hprop.2.2.1 hprop.2.1
  have hh_ne0 : ¬ h =ᶠ[𝓝[>] 0] 0 := fun h0 ↦ by
    obtain ⟨t, ht_pos, ht_zero⟩ := (hh_pos.and h0).exists
    exact ht_pos.ne' ht_zero
  obtain ⟨q, C, _, hC⟩ := hh_puis.tendsto_div_rpow hh_ne0
  let D : ℕ := Nat.ceil (max (-(q : ℝ)) 0) + 1
  have hqD : (0 : ℝ) < (q : ℝ) + (D : ℝ) := by
    have h1 : -(q : ℝ) ≤ (Nat.ceil (max (-(q : ℝ)) 0) : ℝ) :=
      (le_max_left _ _).trans (Nat.le_ceil _)
    have hD : (D : ℝ) = (Nat.ceil (max (-(q : ℝ)) 0) : ℝ) + 1 := by simp [D]
    linarith
  have htend0 : Tendsto (fun t : ℝ ↦ h t / (t⁻¹) ^ D) (𝓝[>] 0) (𝓝 0) := by
    have hpow0 : Tendsto (fun t : ℝ ↦ t ^ ((q : ℝ) + (D : ℝ))) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ ↦ t ^ ((q : ℝ) + (D : ℝ)))
          (𝓝 0) (𝓝 ((0 : ℝ) ^ ((q : ℝ) + D))) :=
        (Real.continuous_rpow_const hqD.le).continuousAt.tendsto
      rw [Real.zero_rpow hqD.ne'] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    have hprod : Tendsto (fun t : ℝ ↦ (h t / t ^ (q : ℝ)) * t ^ ((q : ℝ) + (D : ℝ)))
        (𝓝[>] 0) (𝓝 (C * 0)) := hC.mul hpow0
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht0
    rw [Real.rpow_add ht0, Real.rpow_natCast, inv_pow, div_inv_eq_mul]
    have htp : t ^ (q : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht0 _).ne'
    field_simp [htp]
  have hlt1 : ∀ᶠ t : ℝ in 𝓝[>] 0, h t < (t⁻¹) ^ D := by
    filter_upwards [htend0.eventually (Iio_mem_nhds one_pos), self_mem_nhdsWithin] with t ht1 ht0
    exact (div_lt_one (pow_pos (inv_pos.mpr ht0) D)).mp ht1
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t < min (1 / 2 : ℝ) (((2 : ℝ) ^ (D + 1))⁻¹) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (lt_min (by positivity) (by positivity)))
  have hpos_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht0, ht_lt1, ht_small, htW⟩ :=
    (hpos_ev.and (hlt1.and (hsmall.and hw_ev'))).exists
  have hprop := hW_mem t (fun j ↦ w j t) ht0 htW
  obtain ⟨hx0, hy₀0, hy₁0, hG0, hG1, hEx, hFun, hMono, hDbl⟩ := hprop
  let c : Fin m → ℝ := fun i ↦ w (i.castAdd 3) t
  let x : ℝ := w (Fin.natAdd m 0) t
  have ht_half : t < 1 / 2 := lt_of_lt_of_le ht_small (min_le_left _ _)
  have ht_pow : t < ((2 : ℝ) ^ (D + 1))⁻¹ := lt_of_lt_of_le ht_small (min_le_right _ _)
  have h2pow_lt : (2 : ℝ) ^ (D + 1) < t⁻¹ := by
    have h1 := (lt_inv_comm₀ ht0 (by positivity)).mp ht_pow
    simpa only [inv_inv] using h1
  have hstep : ∀ j : ℕ, j ≤ D + 1 →
      ∃ y : ℝ, Fin.snoc (Fin.snoc c ((2 : ℝ) ^ j * x)) y ∈ G ∧
        (t⁻¹) ^ j * y₀ t ≤ y := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨y₀ t, ?_, ?_⟩
      · simpa only [pow_zero, one_mul] using hG0
      · simp
    | succ j ih =>
      intro hj
      obtain ⟨yj, hGj, hyj⟩ := ih (Nat.le_of_succ_le hj)
      have h2j_le : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ D :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_of_succ_le_succ hj)
      have h2j_lt_inv : (2 : ℝ) ^ j < t⁻¹ := by
        have : (2 : ℝ) ^ D < (2 : ℝ) ^ (D + 1) :=
          pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self D)
        exact lt_of_le_of_lt h2j_le (this.trans h2pow_lt)
      have h2j1_lt_inv : (2 : ℝ) ^ (j + 1) < t⁻¹ :=
        lt_of_le_of_lt (pow_le_pow_right₀ (by norm_num) hj) h2pow_lt
      have hu_ge : x ≤ (2 : ℝ) ^ j * x :=
        le_mul_of_one_le_left hx0.le (one_le_pow₀ (by norm_num))
      have htu_le : t * ((2 : ℝ) ^ j * x) ≤ x := by
        have h1 := mul_le_mul_of_nonneg_right h2j_lt_inv.le hx0.le
        have h2 := mul_le_mul_of_nonneg_left h1 ht0.le
        rw [← mul_assoc t t⁻¹, mul_inv_cancel₀ ht0.ne', one_mul] at h2
        exact h2
      have hu'_ge : x ≤ (2 : ℝ) ^ (j + 1) * x :=
        le_mul_of_one_le_left hx0.le (one_le_pow₀ (by norm_num))
      have htu'_le : t * ((2 : ℝ) ^ (j + 1) * x) ≤ 2 * x := by
        have h1 : t * ((2 : ℝ) ^ (j + 1) * x) ≤ x := by
          have ha := mul_le_mul_of_nonneg_right h2j1_lt_inv.le hx0.le
          have hb := mul_le_mul_of_nonneg_left ha ht0.le
          rw [← mul_assoc t t⁻¹, mul_inv_cancel₀ ht0.ne', one_mul] at hb
          exact hb
        linarith
      obtain ⟨y', _, hGy'⟩ := hEx ((2 : ℝ) ^ (j + 1) * x) hu'_ge htu'_le
      have h2u_eq : 2 * ((2 : ℝ) ^ j * x) = (2 : ℝ) ^ (j + 1) * x := by rw [pow_succ']; ring
      have hle : yj ≤ t * y' := hDbl ((2 : ℝ) ^ j * x) yj y' hu_ge htu_le hGj (h2u_eq ▸ hGy')
      refine ⟨y', hGy', ?_⟩
      have h1 : t⁻¹ * yj ≤ y' := by
        have := mul_le_mul_of_nonneg_left hle (inv_pos.mpr ht0).le
        rwa [← mul_assoc, inv_mul_cancel₀ ht0.ne', one_mul] at this
      have h2 : (t⁻¹) ^ (j + 1) * y₀ t ≤ t⁻¹ * yj := by
        rw [pow_succ', mul_assoc]
        exact mul_le_mul_of_nonneg_left hyj (inv_pos.mpr ht0).le
      exact h2.trans h1
  obtain ⟨yD, hGD, hyD⟩ := hstep (D + 1) le_rfl
  have hu1_ge : x ≤ (2 : ℝ) ^ (D + 1) * x :=
    le_mul_of_one_le_left hx0.le (one_le_pow₀ (by norm_num))
  have hu1_lt : (2 : ℝ) ^ (D + 1) * x < t⁻¹ * x := mul_lt_mul_of_pos_right h2pow_lt hx0
  have htu2 : t * (t⁻¹ * x) ≤ 2 * x := by
    rw [← mul_assoc, mul_inv_cancel₀ ht0.ne', one_mul]; linarith
  have hyD_lt : yD < y₁ t := hMono _ _ _ _ hu1_ge hu1_lt htu2 hGD hG1
  have hgt : (t⁻¹) ^ (D + 1) < h t := (lt_div_iff₀ hy₀0).mpr (lt_of_le_of_lt hyD hyD_lt)
  have h1_lt_inv : (1 : ℝ) < t⁻¹ := by
    have : t < 1 := by linarith
    exact one_lt_inv₀ ht0 |>.mpr this
  have hpow_lt : (t⁻¹) ^ D < (t⁻¹) ^ (D + 1) :=
    pow_lt_pow_right₀ h1_lt_inv (Nat.lt_succ_self D)
  linarith

/-- **Lemma B (Rationality of Asymptotic Doubling Exponent in `ℝ_an`)**: if `lam > 1` and an
`ℝ_an`-definable family of positive strictly increasing functions on `[x, 2 * t⁻¹ * x]`
satisfies `(lam - t) * f(u) ≤ f(2u) ≤ (lam + t) * f(u)` on `[x, t⁻¹ * x]` for arbitrarily
small `t > 0`, then `Real.log lam / Real.log 2 ∈ ℚ`. -/
lemma exists_rat_log_div_log_two_analytic {m : ℕ} {lam : ℝ} (hlam : 1 < lam)
    {G : Set (Fin (m + 2) → ℝ)}
    {W : Set (Fin (1 + (m + 3)) → ℝ)} (hW : analyticOMinimalStructure.IsDefinable W)
    (hW_mem : ∀ (t : ℝ) (w : Fin (m + 3) → ℝ), 0 < t → Fin.append ![t] w ∈ W →
      let c : Fin m → ℝ := fun i ↦ w (i.castAdd 3)
      let x := w (Fin.natAdd m 0)
      let y₀ := w (Fin.natAdd m 1)
      let y₁ := w (Fin.natAdd m 2)
      0 < x ∧ 0 < y₀ ∧ 0 < y₁ ∧
      Fin.snoc (Fin.snoc c x) y₀ ∈ G ∧
      Fin.snoc (Fin.snoc c (t⁻¹ * x)) y₁ ∈ G ∧
      (∀ u, x ≤ u → t * u ≤ 2 * x → ∃ y, 0 < y ∧ Fin.snoc (Fin.snoc c u) y ∈ G) ∧
      (∀ u y₁' y₂', x ≤ u → t * u ≤ 2 * x →
        Fin.snoc (Fin.snoc c u) y₁' ∈ G →
        Fin.snoc (Fin.snoc c u) y₂' ∈ G → y₁' = y₂') ∧
      (∀ u₁ u₂ y₁' y₂', x ≤ u₁ → u₁ < u₂ → t * u₂ ≤ 2 * x →
        Fin.snoc (Fin.snoc c u₁) y₁' ∈ G →
        Fin.snoc (Fin.snoc c u₂) y₂' ∈ G → y₁' < y₂') ∧
      (∀ u y₁' y₂', x ≤ u → t * u ≤ x →
        Fin.snoc (Fin.snoc c u) y₁' ∈ G → Fin.snoc (Fin.snoc c (2 * u)) y₂' ∈ G →
        (lam - t) * y₁' ≤ y₂' ∧ y₂' ≤ (lam + t) * y₁'))
    (hev : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ w : Fin (m + 3) → ℝ, Fin.append ![t] w ∈ W) :
    ∃ q : ℚ, Real.log lam / Real.log 2 = (q : ℝ) := by
  obtain ⟨w, hw_puis, hw_ev⟩ := exists_puiseux_witness_of_isDefinable_analytic hW
    (g := fun _ : Fin 1 ↦ fun t : ℝ ↦ t) (fun _ ↦ isPuiseuxAtZero_id)
    (hev.mono fun t ⟨wt, hwt⟩ ↦ ⟨wt, by
      convert hwt using 1
      funext i
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
      · fin_cases a; simp [Fin.append_left]
      · simp [Fin.append_right]⟩)
  let y₀ : ℝ → ℝ := w (Fin.natAdd m 1)
  let y₁ : ℝ → ℝ := w (Fin.natAdd m 2)
  let h : ℝ → ℝ := fun t ↦ y₁ t / y₀ t
  have hh_puis : IsPuiseuxAtZero h := (hw_puis _).div (hw_puis _)
  have hw_ev' : ∀ᶠ t : ℝ in 𝓝[>] 0, Fin.append ![t] (fun j ↦ w j t) ∈ W :=
    hw_ev.mono fun t ht ↦ by
      convert ht using 1
      funext i
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
      · fin_cases a; simp [Fin.append_left]
      · simp [Fin.append_right]
  have hh_pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < h t := by
    filter_upwards [hw_ev', self_mem_nhdsWithin] with t ht ht0
    have hprop := hW_mem t (fun j ↦ w j t) ht0 ht
    exact div_pos hprop.2.2.1 hprop.2.1
  have hh_ne0 : ¬ h =ᶠ[𝓝[>] 0] 0 := fun h0 ↦ by
    obtain ⟨t, ht_pos, ht_zero⟩ := (hh_pos.and h0).exists
    exact ht_pos.ne' ht_zero
  obtain ⟨q, C, hCne, hC⟩ := hh_puis.tendsto_div_rpow hh_ne0
  have hC_pos : 0 < C := by
    have hge : 0 ≤ C := ge_of_tendsto hC (by
      filter_upwards [hh_pos, self_mem_nhdsWithin] with t ht ht0
      exact div_nonneg ht.le (Real.rpow_pos_of_pos ht0 _).le)
    exact lt_of_le_of_ne hge hCne.symm
  have hlog_inv_top : Tendsto (fun t : ℝ ↦ Real.log t⁻¹) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  -- Limit 1: `Real.log (h t) / Real.log t⁻¹ → -(q : ℝ)` from Puiseux expansion
  have hlim1 :
      Tendsto (fun t : ℝ ↦ Real.log (h t) / Real.log t⁻¹)
        (𝓝[>] 0) (𝓝 (-(q : ℝ))) := by
    have hlogC :
        Tendsto (fun t : ℝ ↦ Real.log (h t / t ^ (q : ℝ))) (𝓝[>] 0) (𝓝 (Real.log C)) :=
      (Real.continuousAt_log hC_pos.ne').tendsto.comp hC
    have hdiv0 :
        Tendsto (fun t : ℝ ↦ Real.log (h t / t ^ (q : ℝ)) / Real.log t⁻¹)
          (𝓝[>] 0) (𝓝 0) :=
      hlogC.div_atTop hlog_inv_top
    have hsub := hdiv0.sub_const (q : ℝ)
    rw [zero_sub] at hsub
    refine hsub.congr' ?_
    filter_upwards [hh_pos, self_mem_nhdsWithin,
      hlog_inv_top.eventually_gt_atTop (0 : ℝ)] with t hht ht0 hlt0
    have htp : 0 < t ^ (q : ℝ) := Real.rpow_pos_of_pos ht0 _
    rw [Real.log_div hht.ne' htp.ne', Real.log_rpow ht0, sub_div]
    have hlogt : Real.log t = -Real.log t⁻¹ := by rw [Real.log_inv, neg_neg]
    rw [hlogt]
    have hne : Real.log t⁻¹ ≠ 0 := hlt0.ne'
    rw [mul_neg, neg_div, mul_div_cancel_right₀ _ hne, sub_neg_eq_add, add_sub_cancel_right]
  -- Limit 2: `Real.log (h t) / Real.log t⁻¹ → Real.log lam / Real.log 2` from doubling bounds
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let kfun : ℝ → ℕ := fun t ↦ Nat.floor (Real.log t⁻¹ / Real.log 2)
  have hinv_log_zero : Tendsto (fun t : ℝ ↦ (Real.log t⁻¹)⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hlog_inv_top
  have hk_lim : Tendsto (fun t : ℝ ↦ (kfun t : ℝ) / Real.log t⁻¹)
      (𝓝[>] 0) (𝓝 ((Real.log 2)⁻¹)) := by
    have hlo : Tendsto (fun t : ℝ ↦ (Real.log 2)⁻¹ - (Real.log t⁻¹)⁻¹)
        (𝓝[>] 0) (𝓝 ((Real.log 2)⁻¹)) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hinv_log_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [hlog_inv_top.eventually_gt_atTop (0 : ℝ)] with t hlt0
      have h1 : Real.log t⁻¹ / Real.log 2 - 1 < (kfun t : ℝ) := by
        have := Nat.lt_floor_add_one (Real.log t⁻¹ / Real.log 2)
        linarith
      have h2 := div_le_div_of_nonneg_right h1.le hlt0.le
      have hne : Real.log t⁻¹ ≠ 0 := hlt0.ne'
      have heq : (Real.log t⁻¹ / Real.log 2 - 1) / Real.log t⁻¹ =
          (Real.log 2)⁻¹ - (Real.log t⁻¹)⁻¹ := by
        rw [sub_div, div_div, mul_comm (Real.log 2), ← div_div, div_self hne, one_div, one_div]
      rwa [heq] at h2
    · filter_upwards [hlog_inv_top.eventually_gt_atTop (0 : ℝ)] with t hlt0
      have h1 : (kfun t : ℝ) ≤ Real.log t⁻¹ / Real.log 2 :=
        Nat.floor_le (div_nonneg hlt0.le hlog2_pos.le)
      have h2 := div_le_div_of_nonneg_right h1 hlt0.le
      have hne : Real.log t⁻¹ ≠ 0 := hlt0.ne'
      have heq : Real.log t⁻¹ / Real.log 2 / Real.log t⁻¹ = (Real.log 2)⁻¹ := by
        rw [div_div, mul_comm (Real.log 2), ← div_div, div_self hne, one_div]
      rwa [heq] at h2
  have hk1_lim : Tendsto (fun t : ℝ ↦ ((kfun t : ℝ) + 1) / Real.log t⁻¹)
      (𝓝[>] 0) (𝓝 ((Real.log 2)⁻¹)) := by
    have hadd : Tendsto (fun t : ℝ ↦ (kfun t : ℝ) / Real.log t⁻¹ + (Real.log t⁻¹)⁻¹)
        (𝓝[>] 0) (𝓝 ((Real.log 2)⁻¹)) := by
      simpa only [add_zero] using hk_lim.add hinv_log_zero
    refine hadd.congr' ?_
    filter_upwards [hlog_inv_top.eventually_gt_atTop (0 : ℝ)] with t hlt0
    rw [add_div, one_div]
  have hid0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlam_sub :
      Tendsto (fun t : ℝ ↦ Real.log (lam - t)) (𝓝[>] 0) (𝓝 (Real.log lam)) := by
    have h1 : Tendsto (fun t : ℝ ↦ lam - t) (𝓝[>] 0) (𝓝 lam) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hid0
    exact (Real.continuousAt_log (by linarith)).tendsto.comp h1
  have hlam_add :
      Tendsto (fun t : ℝ ↦ Real.log (lam + t)) (𝓝[>] 0) (𝓝 (Real.log lam)) := by
    have h1 : Tendsto (fun t : ℝ ↦ lam + t) (𝓝[>] 0) (𝓝 lam) := by
      simpa only [add_zero] using tendsto_const_nhds.add hid0
    exact (Real.continuousAt_log (by linarith)).tendsto.comp h1
  have hlo_lim : Tendsto (fun t : ℝ ↦ ((kfun t : ℝ) / Real.log t⁻¹) * Real.log (lam - t))
      (𝓝[>] 0) (𝓝 (Real.log lam / Real.log 2)) := by
    simpa only [inv_mul_eq_div] using hk_lim.mul hlam_sub
  have hhi_lim :
      Tendsto (fun t : ℝ ↦ (((kfun t : ℝ) + 1) / Real.log t⁻¹) * Real.log (lam + t))
        (𝓝[>] 0) (𝓝 (Real.log lam / Real.log 2)) := by
    simpa only [inv_mul_eq_div] using hk1_lim.mul hlam_add
  have hbounds : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ((kfun t : ℝ) / Real.log t⁻¹) * Real.log (lam - t) ≤
        Real.log (h t) / Real.log t⁻¹ ∧
      Real.log (h t) / Real.log t⁻¹ ≤
        (((kfun t : ℝ) + 1) / Real.log t⁻¹) * Real.log (lam + t) := by
    have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t < min (1 / 2 : ℝ) ((lam - 1) / 2) :=
      nhdsWithin_le_nhds (Iio_mem_nhds (lt_min (by positivity) (by linarith)))
    filter_upwards [self_mem_nhdsWithin, hsmall, hw_ev', hh_pos,
      hlog_inv_top.eventually_gt_atTop (0 : ℝ)] with t ht0 ht_sm htW hht hlt0
    have ht0' : 0 < t := ht0
    have ht_half : t < 1 / 2 := lt_of_lt_of_le ht_sm (min_le_left _ _)
    have ht_lam : t < (lam - 1) / 2 := lt_of_lt_of_le ht_sm (min_le_right _ _)
    have hlam_m : 1 < lam - t := by linarith
    have hlam_p : 0 < lam + t := by linarith
    have hprop := hW_mem t (fun j ↦ w j t) ht0' htW
    obtain ⟨hx0, hy₀0, hy₁0, hG0, hG1, hEx, hFun, hMono, hDbl⟩ := hprop
    let c : Fin m → ℝ := fun i ↦ w (i.castAdd 3) t
    let x : ℝ := w (Fin.natAdd m 0) t
    let k : ℕ := kfun t
    have hk_le : (k : ℝ) * Real.log 2 ≤ Real.log t⁻¹ :=
      (le_div_iff₀ hlog2_pos).mp (Nat.floor_le (div_nonneg hlt0.le hlog2_pos.le))
    have hk_lt : Real.log t⁻¹ < ((k : ℝ) + 1) * Real.log 2 :=
      (div_lt_iff₀ hlog2_pos).mp (Nat.lt_floor_add_one _)
    have h2k_le : (2 : ℝ) ^ k ≤ t⁻¹ := by
      rw [← Real.exp_log (pow_pos (by norm_num : (0 : ℝ) < 2) k),
        ← Real.exp_log (inv_pos.mpr ht0'), Real.exp_le_exp, Real.log_pow]
      exact hk_le
    have hinv_lt : t⁻¹ < (2 : ℝ) ^ (k + 1) := by
      rw [← Real.exp_log (pow_pos (by norm_num : (0 : ℝ) < 2) (k + 1)),
        ← Real.exp_log (inv_pos.mpr ht0'), Real.exp_lt_exp, Real.log_pow]
      simpa only [Nat.cast_add, Nat.cast_one] using hk_lt
    have h2k1_le : (2 : ℝ) ^ (k + 1) ≤ 2 * t⁻¹ := by
      rw [pow_succ']; linarith
    have hstep : ∀ j : ℕ, j ≤ k + 1 →
        ∃ y : ℝ, Fin.snoc (Fin.snoc c ((2 : ℝ) ^ j * x)) y ∈ G ∧
          (lam - t) ^ j * y₀ t ≤ y ∧ y ≤ (lam + t) ^ j * y₀ t := by
      intro j
      induction j with
      | zero =>
        intro _
        exact ⟨y₀ t, by simpa only [pow_zero, one_mul] using hG0, by simp, by simp⟩
      | succ j ih =>
        intro hj
        obtain ⟨yj, hGj, hyj_lo, hyj_hi⟩ := ih (Nat.le_of_succ_le hj)
        have h2j_le_inv : (2 : ℝ) ^ j ≤ t⁻¹ :=
          (pow_le_pow_right₀ (by norm_num) (Nat.le_of_succ_le_succ hj)).trans h2k_le
        have h2j1_le_2inv : (2 : ℝ) ^ (j + 1) ≤ 2 * t⁻¹ :=
          (pow_le_pow_right₀ (by norm_num) hj).trans h2k1_le
        have hu_ge : x ≤ (2 : ℝ) ^ j * x :=
          le_mul_of_one_le_left hx0.le (one_le_pow₀ (by norm_num))
        have htu_le : t * ((2 : ℝ) ^ j * x) ≤ x := by
          have h1 := mul_le_mul_of_nonneg_right h2j_le_inv hx0.le
          have h2 := mul_le_mul_of_nonneg_left h1 ht0'.le
          rw [← mul_assoc t t⁻¹, mul_inv_cancel₀ ht0'.ne', one_mul] at h2
          exact h2
        have hu'_ge : x ≤ (2 : ℝ) ^ (j + 1) * x :=
          le_mul_of_one_le_left hx0.le (one_le_pow₀ (by norm_num))
        have htu'_le : t * ((2 : ℝ) ^ (j + 1) * x) ≤ 2 * x := by
          have h1 := mul_le_mul_of_nonneg_right h2j1_le_2inv hx0.le
          have h2 := mul_le_mul_of_nonneg_left h1 ht0'.le
          have heq : t * (2 * t⁻¹ * x) = 2 * x := by field_simp [ht0'.ne']
          linarith
        obtain ⟨y', _, hGy'⟩ := hEx ((2 : ℝ) ^ (j + 1) * x) hu'_ge htu'_le
        have h2u_eq : 2 * ((2 : ℝ) ^ j * x) = (2 : ℝ) ^ (j + 1) * x := by rw [pow_succ']; ring
        obtain ⟨hlo', hhi'⟩ :=
          hDbl ((2 : ℝ) ^ j * x) yj y' hu_ge htu_le hGj (h2u_eq ▸ hGy')
        refine ⟨y', hGy', ?_, ?_⟩
        · calc (lam - t) ^ (j + 1) * y₀ t
              = (lam - t) * ((lam - t) ^ j * y₀ t) := by rw [pow_succ']; ring
            _ ≤ (lam - t) * yj := mul_le_mul_of_nonneg_left hyj_lo (by linarith)
            _ ≤ y' := hlo'
        · calc y' ≤ (lam + t) * yj := hhi'
            _ ≤ (lam + t) * ((lam + t) ^ j * y₀ t) :=
                mul_le_mul_of_nonneg_left hyj_hi hlam_p.le
            _ = (lam + t) ^ (j + 1) * y₀ t := by rw [pow_succ']; ring
    obtain ⟨yk, hGk, hyk_lo, _⟩ := hstep k (Nat.le_succ k)
    obtain ⟨yk1, hGk1, _, hyk1_hi⟩ := hstep (k + 1) le_rfl
    have h1_le_inv : (1 : ℝ) ≤ t⁻¹ := ((one_lt_inv₀ ht0').mpr (by linarith)).le
    have hyk_le_y1 : yk ≤ y₁ t := by
      rcases eq_or_lt_of_le h2k_le with hEq | hLt
      · have htu : t * (t⁻¹ * x) ≤ 2 * x := by
          rw [← mul_assoc, mul_inv_cancel₀ ht0'.ne', one_mul]; linarith
        have hu_ge : x ≤ t⁻¹ * x := le_mul_of_one_le_left hx0.le h1_le_inv
        rw [hEq] at hGk
        exact (hFun (t⁻¹ * x) yk (y₁ t) hu_ge htu hGk hG1).le
      · have htu : t * (t⁻¹ * x) ≤ 2 * x := by
          rw [← mul_assoc, mul_inv_cancel₀ ht0'.ne', one_mul]; linarith
        have hu_ge : x ≤ (2 : ℝ) ^ k * x :=
          le_mul_of_one_le_left hx0.le (one_le_pow₀ (by norm_num))
        exact (hMono _ _ _ _ hu_ge (mul_lt_mul_of_pos_right hLt hx0) htu hGk hG1).le
    have hy1_lt_yk1 : y₁ t < yk1 := by
      have hu1_ge : x ≤ t⁻¹ * x := le_mul_of_one_le_left hx0.le h1_le_inv
      have htu2 : t * ((2 : ℝ) ^ (k + 1) * x) ≤ 2 * x := by
        have h1 := mul_le_mul_of_nonneg_right h2k1_le hx0.le
        have h2 := mul_le_mul_of_nonneg_left h1 ht0'.le
        have heq : t * (2 * t⁻¹ * x) = 2 * x := by field_simp [ht0'.ne']
        linarith
      exact hMono _ _ _ _ hu1_ge (mul_lt_mul_of_pos_right hinv_lt hx0) htu2 hG1 hGk1
    have hpow_lo : (lam - t) ^ k ≤ h t := (le_div_iff₀ hy₀0).mpr (hyk_lo.trans hyk_le_y1)
    have hpow_hi : h t ≤ (lam + t) ^ (k + 1) :=
      (div_le_iff₀ hy₀0).mpr (hy1_lt_yk1.le.trans hyk1_hi)
    have hlog_lo : (k : ℝ) * Real.log (lam - t) ≤ Real.log (h t) := by
      have := Real.log_le_log (pow_pos (by linarith) k) hpow_lo
      rwa [Real.log_pow] at this
    have hlog_hi : Real.log (h t) ≤ ((k : ℝ) + 1) * Real.log (lam + t) := by
      have := Real.log_le_log hht hpow_hi
      rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at this
      exact this
    constructor
    · rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hlog_lo hlt0.le
    · rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hlog_hi hlt0.le
  have hlim2 : Tendsto (fun t : ℝ ↦ Real.log (h t) / Real.log t⁻¹) (𝓝[>] 0)
      (𝓝 (Real.log lam / Real.log 2)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim
      (hbounds.mono fun _ h ↦ h.1) (hbounds.mono fun _ h ↦ h.2)
  have heq : Real.log lam / Real.log 2 = -(q : ℝ) := tendsto_nhds_unique hlim2 hlim1
  exact ⟨-q, by simpa only [Rat.cast_neg] using heq⟩

/-! ### 5. Syntactic Transfer Formulas for Doubling Witnesses -/

/-- Syntactic witness formula encoding superpolynomial doubling behavior of a definable graph. -/
noncomputable def superpolyWitnessFormula (F : FunctionFamily) {m : ℕ}
    (φ : (realExpansion F).Formula (Fin (m + 2))) :
    (realExpansion F).Formula (Fin (1 + (m + 3))) :=
  let n := 1 + (m + 3)
  let tIdx : Fin n := Fin.castAdd (m + 3) 0
  let cIdx (i : Fin m) : Fin n := Fin.natAdd 1 (i.castAdd 3)
  let xIdx : Fin n := Fin.natAdd 1 (Fin.natAdd m 0)
  let y0Idx : Fin n := Fin.natAdd 1 (Fin.natAdd m 1)
  let y1Idx : Fin n := Fin.natAdd 1 (Fin.natAdd m 2)
  -- Pullback `φ` evaluated at `(c, uIdx, yIdx)` in context `Fin k`
  let pullG {k : ℕ} (cMap : Fin m → Fin k) (uIdx yIdx : Fin k) :
      (realExpansion F).Formula (Fin k) :=
    φ.relabel (Fin.snoc (Fin.snoc cMap uIdx) yIdx)
  -- `0 < t ∧ 0 < x ∧ 0 < y₀ ∧ 0 < y₁ ∧ G(c, x, y₀)`
  let hPos : (realExpansion F).Formula (Fin n) :=
    reLt F (reConst F 0) (Term.var tIdx) ⊓
    reLt F (reConst F 0) (Term.var xIdx) ⊓
    reLt F (reConst F 0) (Term.var y0Idx) ⊓
    reLt F (reConst F 0) (Term.var y1Idx) ⊓
    pullG cIdx xIdx y0Idx
  -- `∃ z, t * z = x ∧ G(c, z, y₁)`
  let hY1 : (realExpansion F).Formula (Fin n) :=
    reExLast
      (Term.equal (reMul F (Term.var tIdx.castSucc) (Term.var (Fin.last n)))
        (Term.var xIdx.castSucc) ⊓
      pullG (fun i ↦ (cIdx i).castSucc) (Fin.last n) y1Idx.castSucc)
  -- `∀ u, x ≤ u → t * u ≤ 2 * x → ∃ y, 0 < y ∧ G(c, u, y)`
  let hEx : (realExpansion F).Formula (Fin n) :=
    reAllLast
      ((reLe F (Term.var xIdx.castSucc) (Term.var (Fin.last n)) ⊓
        reLe F (reMul F (Term.var tIdx.castSucc) (Term.var (Fin.last n)))
          (reMul F (reConst F 2) (Term.var xIdx.castSucc))) ⟹
        reExLast
          (reLt F (reConst F 0) (Term.var (Fin.last (n + 1))) ⊓
            pullG (fun i ↦ ((cIdx i).castSucc).castSucc)
              (Fin.last n).castSucc (Fin.last (n + 1))))
  -- Functional on `[x, 2 * t⁻¹ * x]`
  let hFun : (realExpansion F).Formula (Fin n) :=
    reAllLast (reAllLast (reAllLast (
      let uI : Fin (n + 3) := ((Fin.last n).castSucc).castSucc
      let y1I : Fin (n + 3) := (Fin.last (n + 1)).castSucc
      let y2I : Fin (n + 3) := Fin.last (n + 2)
      let lift3 (j : Fin n) : Fin (n + 3) := ((j.castSucc).castSucc).castSucc
      (reLe F (Term.var (lift3 xIdx)) (Term.var uI) ⊓
       reLe F (reMul F (Term.var (lift3 tIdx)) (Term.var uI))
         (reMul F (reConst F 2) (Term.var (lift3 xIdx))) ⊓
       pullG (fun i ↦ lift3 (cIdx i)) uI y1I ⊓
       pullG (fun i ↦ lift3 (cIdx i)) uI y2I) ⟹
      Term.equal (Term.var y1I) (Term.var y2I))))
  -- Strictly increasing on `[x, 2 * t⁻¹ * x]`
  let hMono : (realExpansion F).Formula (Fin n) :=
    reAllLast (reAllLast (reAllLast (reAllLast (
      let u1I : Fin (n + 4) := (((Fin.last n).castSucc).castSucc).castSucc
      let u2I : Fin (n + 4) := ((Fin.last (n + 1)).castSucc).castSucc
      let y1I : Fin (n + 4) := (Fin.last (n + 2)).castSucc
      let y2I : Fin (n + 4) := Fin.last (n + 3)
      let lift4 (j : Fin n) : Fin (n + 4) := (((j.castSucc).castSucc).castSucc).castSucc
      (reLe F (Term.var (lift4 xIdx)) (Term.var u1I) ⊓
       reLt F (Term.var u1I) (Term.var u2I) ⊓
       reLe F (reMul F (Term.var (lift4 tIdx)) (Term.var u2I))
         (reMul F (reConst F 2) (Term.var (lift4 xIdx))) ⊓
       pullG (fun i ↦ lift4 (cIdx i)) u1I y1I ⊓
       pullG (fun i ↦ lift4 (cIdx i)) u2I y2I) ⟹
      reLt F (Term.var y1I) (Term.var y2I)))))
  -- Doubling bound `y₁ ≤ t * y₂` on `[x, t⁻¹ * x]`
  let hDbl : (realExpansion F).Formula (Fin n) :=
    reAllLast (reAllLast (reAllLast (reAllLast (
      let uI : Fin (n + 4) := (((Fin.last n).castSucc).castSucc).castSucc
      let u2I : Fin (n + 4) := ((Fin.last (n + 1)).castSucc).castSucc
      let y1I : Fin (n + 4) := (Fin.last (n + 2)).castSucc
      let y2I : Fin (n + 4) := Fin.last (n + 3)
      let lift4 (j : Fin n) : Fin (n + 4) := (((j.castSucc).castSucc).castSucc).castSucc
      (reLe F (Term.var (lift4 xIdx)) (Term.var uI) ⊓
       reLe F (reMul F (Term.var (lift4 tIdx)) (Term.var uI)) (Term.var (lift4 xIdx)) ⊓
       Term.equal (Term.var u2I) (reMul F (reConst F 2) (Term.var uI)) ⊓
       pullG (fun i ↦ lift4 (cIdx i)) uI y1I ⊓
       pullG (fun i ↦ lift4 (cIdx i)) u2I y2I) ⟹
      reLe F (Term.var y1I) (reMul F (Term.var (lift4 tIdx)) (Term.var y2I))))))
  hPos ⊓ hY1 ⊓ hEx ⊓ hFun ⊓ hMono ⊓ hDbl

/-- Syntactic witness formula encoding approximate doubling ratio `lam` for a definable graph. -/
noncomputable def approxDoublingWitnessFormula (F : FunctionFamily) {m : ℕ}
    (lam : ℝ) (φ : (realExpansion F).Formula (Fin (m + 2))) :
    (realExpansion F).Formula (Fin (1 + (m + 3))) :=
  let n := 1 + (m + 3)
  let tIdx : Fin n := Fin.castAdd (m + 3) 0
  let cIdx (i : Fin m) : Fin n := Fin.natAdd 1 (i.castAdd 3)
  let xIdx : Fin n := Fin.natAdd 1 (Fin.natAdd m 0)
  let y0Idx : Fin n := Fin.natAdd 1 (Fin.natAdd m 1)
  let y1Idx : Fin n := Fin.natAdd 1 (Fin.natAdd m 2)
  let pullG {k : ℕ} (cMap : Fin m → Fin k) (uIdx yIdx : Fin k) :
      (realExpansion F).Formula (Fin k) :=
    φ.relabel (Fin.snoc (Fin.snoc cMap uIdx) yIdx)
  let hPos : (realExpansion F).Formula (Fin n) :=
    reLt F (reConst F 0) (Term.var tIdx) ⊓
    reLt F (reConst F 0) (Term.var xIdx) ⊓
    reLt F (reConst F 0) (Term.var y0Idx) ⊓
    reLt F (reConst F 0) (Term.var y1Idx) ⊓
    pullG cIdx xIdx y0Idx
  let hY1 : (realExpansion F).Formula (Fin n) :=
    reExLast
      (Term.equal (reMul F (Term.var tIdx.castSucc) (Term.var (Fin.last n)))
        (Term.var xIdx.castSucc) ⊓
      pullG (fun i ↦ (cIdx i).castSucc) (Fin.last n) y1Idx.castSucc)
  let hEx : (realExpansion F).Formula (Fin n) :=
    reAllLast
      ((reLe F (Term.var xIdx.castSucc) (Term.var (Fin.last n)) ⊓
        reLe F (reMul F (Term.var tIdx.castSucc) (Term.var (Fin.last n)))
          (reMul F (reConst F 2) (Term.var xIdx.castSucc))) ⟹
        reExLast
          (reLt F (reConst F 0) (Term.var (Fin.last (n + 1))) ⊓
            pullG (fun i ↦ ((cIdx i).castSucc).castSucc)
              (Fin.last n).castSucc (Fin.last (n + 1))))
  let hFun : (realExpansion F).Formula (Fin n) :=
    reAllLast (reAllLast (reAllLast (
      let uI : Fin (n + 3) := ((Fin.last n).castSucc).castSucc
      let y1I : Fin (n + 3) := (Fin.last (n + 1)).castSucc
      let y2I : Fin (n + 3) := Fin.last (n + 2)
      let lift3 (j : Fin n) : Fin (n + 3) := ((j.castSucc).castSucc).castSucc
      (reLe F (Term.var (lift3 xIdx)) (Term.var uI) ⊓
       reLe F (reMul F (Term.var (lift3 tIdx)) (Term.var uI))
         (reMul F (reConst F 2) (Term.var (lift3 xIdx))) ⊓
       pullG (fun i ↦ lift3 (cIdx i)) uI y1I ⊓
       pullG (fun i ↦ lift3 (cIdx i)) uI y2I) ⟹
      Term.equal (Term.var y1I) (Term.var y2I))))
  let hMono : (realExpansion F).Formula (Fin n) :=
    reAllLast (reAllLast (reAllLast (reAllLast (
      let u1I : Fin (n + 4) := (((Fin.last n).castSucc).castSucc).castSucc
      let u2I : Fin (n + 4) := ((Fin.last (n + 1)).castSucc).castSucc
      let y1I : Fin (n + 4) := (Fin.last (n + 2)).castSucc
      let y2I : Fin (n + 4) := Fin.last (n + 3)
      let lift4 (j : Fin n) : Fin (n + 4) := (((j.castSucc).castSucc).castSucc).castSucc
      (reLe F (Term.var (lift4 xIdx)) (Term.var u1I) ⊓
       reLt F (Term.var u1I) (Term.var u2I) ⊓
       reLe F (reMul F (Term.var (lift4 tIdx)) (Term.var u2I))
         (reMul F (reConst F 2) (Term.var (lift4 xIdx))) ⊓
       pullG (fun i ↦ lift4 (cIdx i)) u1I y1I ⊓
       pullG (fun i ↦ lift4 (cIdx i)) u2I y2I) ⟹
      reLt F (Term.var y1I) (Term.var y2I)))))
  let hDbl : (realExpansion F).Formula (Fin n) :=
    reAllLast (reAllLast (reAllLast (reAllLast (
      let uI : Fin (n + 4) := (((Fin.last n).castSucc).castSucc).castSucc
      let u2I : Fin (n + 4) := ((Fin.last (n + 1)).castSucc).castSucc
      let y1I : Fin (n + 4) := (Fin.last (n + 2)).castSucc
      let y2I : Fin (n + 4) := Fin.last (n + 3)
      let lift4 (j : Fin n) : Fin (n + 4) := (((j.castSucc).castSucc).castSucc).castSucc
      (reLe F (Term.var (lift4 xIdx)) (Term.var uI) ⊓
       reLe F (reMul F (Term.var (lift4 tIdx)) (Term.var uI)) (Term.var (lift4 xIdx)) ⊓
       Term.equal (Term.var u2I) (reMul F (reConst F 2) (Term.var uI)) ⊓
       pullG (fun i ↦ lift4 (cIdx i)) uI y1I ⊓
       pullG (fun i ↦ lift4 (cIdx i)) u2I y2I) ⟹
      (reLe F (reMul F (reAdd F (reConst F lam) (reMul F (reConst F (-1)) (Term.var (lift4 tIdx))))
          (Term.var y1I)) (Term.var y2I) ⊓
       reLe F (Term.var y2I)
         (reMul F (reAdd F (reConst F lam) (Term.var (lift4 tIdx))) (Term.var y1I)))))))
  hPos ⊓ hY1 ⊓ hEx ⊓ hFun ⊓ hMono ⊓ hDbl

lemma realize_superpolyWitnessFormula {F : FunctionFamily} {M : Type*}
    [Field M] [LinearOrder M] [IsStrictOrderedRing M]
    [(realExpansion F).Structure M] [CompatibleRealExpansion F M]
    [M ⊨ realExpansionTheory F] {m : ℕ}
    (φ : (realExpansion F).Formula (Fin (m + 2))) (t : M) (w : Fin (m + 3) → M) :
    (superpolyWitnessFormula F φ).Realize (Fin.append ![t] w) ↔
      let c : Fin m → M := fun i ↦ w (i.castAdd 3)
      let x := w (Fin.natAdd m 0)
      let y₀ := w (Fin.natAdd m 1)
      let y₁ := w (Fin.natAdd m 2)
      0 < t ∧ 0 < x ∧ 0 < y₀ ∧ 0 < y₁ ∧
      φ.Realize (Fin.snoc (Fin.snoc c x) y₀) ∧
      (∃ z : M, t * z = x ∧ φ.Realize (Fin.snoc (Fin.snoc c z) y₁)) ∧
      (∀ u : M, x ≤ u → t * u ≤ 2 * x →
        ∃ y : M, 0 < y ∧ φ.Realize (Fin.snoc (Fin.snoc c u) y)) ∧
      (∀ u y₁' y₂' : M, x ≤ u → t * u ≤ 2 * x →
        φ.Realize (Fin.snoc (Fin.snoc c u) y₁') →
        φ.Realize (Fin.snoc (Fin.snoc c u) y₂') → y₁' = y₂') ∧
      (∀ u₁ u₂ y₁' y₂' : M, x ≤ u₁ → u₁ < u₂ → t * u₂ ≤ 2 * x →
        φ.Realize (Fin.snoc (Fin.snoc c u₁) y₁') →
        φ.Realize (Fin.snoc (Fin.snoc c u₂) y₂') → y₁' < y₂') ∧
      (∀ u y₁' y₂' : M, x ≤ u → t * u ≤ x →
        φ.Realize (Fin.snoc (Fin.snoc c u) y₁') →
        φ.Realize (Fin.snoc (Fin.snoc c (2 * u)) y₂') → y₁' ≤ t * y₂') := by
  have hpull : ∀ {k : ℕ} (v : Fin k → M) (cMap : Fin m → Fin k) (uI yI : Fin k),
      (φ.relabel (Fin.snoc (Fin.snoc cMap uI) yI)).Realize v ↔
        φ.Realize (Fin.snoc (Fin.snoc (fun i ↦ v (cMap i)) (v uI)) (v yI)) := by
    intro k v cMap uI yI
    rw [Formula.realize_relabel]
    apply iff_of_eq
    congr 1
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp
    · refine Fin.lastCases ?_ (fun l ↦ ?_) j <;> simp
  simp only [superpolyWitnessFormula, Formula.realize_inf, Formula.realize_imp,
    Formula.realize_equal, realize_reAllLast, realize_reExLast, realize_reLt, realize_reLe,
    realize_reMul, realize_reConst, Term.realize_var, hpull, Fin.snoc_castSucc, Fin.snoc_last,
    Fin.append_left, Fin.append_right, Matrix.cons_val_zero, map_zero, map_ofNat]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨ht, hx⟩, hy0⟩, hy1⟩, hG0⟩,
        hY1⟩, hEx⟩, hFun⟩, hMono⟩, hDbl⟩
    refine ⟨ht, hx, hy0, hy1, hG0, hY1, ?_, ?_, ?_, ?_⟩
    · intro u hu1 hu2; exact hEx u ⟨hu1, hu2⟩
    · intro u y1 y2 hu1 hu2 h1 h2; exact hFun u y1 y2 ⟨⟨⟨hu1, hu2⟩, h1⟩, h2⟩
    · intro u1 u2 y1 y2 h1 h2 h3 h4 h5
      exact hMono u1 u2 y1 y2 ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    · intro u y1 y2 h1 h2 h3 h4
      exact hDbl u (2 * u) y1 y2 ⟨⟨⟨⟨h1, h2⟩, rfl⟩, h3⟩, h4⟩
  · rintro ⟨ht, hx, hy0, hy1, hG0, hY1, hEx, hFun, hMono, hDbl⟩
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨ht, hx⟩, hy0⟩, hy1⟩, hG0⟩,
      hY1⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · intro u ⟨hu1, hu2⟩; exact hEx u hu1 hu2
    · intro u y1 y2 ⟨⟨⟨hu1, hu2⟩, h1⟩, h2⟩; exact hFun u y1 y2 hu1 hu2 h1 h2
    · intro u1 u2 y1 y2 ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
      exact hMono u1 u2 y1 y2 h1 h2 h3 h4 h5
    · rintro u u2 y1 y2 ⟨⟨⟨⟨h1, h2⟩, rfl⟩, h3⟩, h4⟩
      exact hDbl u y1 y2 h1 h2 h3 h4

lemma realize_approxDoublingWitnessFormula {F : FunctionFamily} {M : Type*}
    [Field M] [LinearOrder M] [IsStrictOrderedRing M]
    [(realExpansion F).Structure M] [CompatibleRealExpansion F M]
    [M ⊨ realExpansionTheory F] {m : ℕ} (lam : ℝ)
    (φ : (realExpansion F).Formula (Fin (m + 2))) (t : M) (w : Fin (m + 3) → M) :
    (approxDoublingWitnessFormula F lam φ).Realize (Fin.append ![t] w) ↔
      let c : Fin m → M := fun i ↦ w (i.castAdd 3)
      let x := w (Fin.natAdd m 0)
      let y₀ := w (Fin.natAdd m 1)
      let y₁ := w (Fin.natAdd m 2)
      0 < t ∧ 0 < x ∧ 0 < y₀ ∧ 0 < y₁ ∧
      φ.Realize (Fin.snoc (Fin.snoc c x) y₀) ∧
      (∃ z : M, t * z = x ∧ φ.Realize (Fin.snoc (Fin.snoc c z) y₁)) ∧
      (∀ u : M, x ≤ u → t * u ≤ 2 * x →
        ∃ y : M, 0 < y ∧ φ.Realize (Fin.snoc (Fin.snoc c u) y)) ∧
      (∀ u y₁' y₂' : M, x ≤ u → t * u ≤ 2 * x →
        φ.Realize (Fin.snoc (Fin.snoc c u) y₁') →
        φ.Realize (Fin.snoc (Fin.snoc c u) y₂') → y₁' = y₂') ∧
      (∀ u₁ u₂ y₁' y₂' : M, x ≤ u₁ → u₁ < u₂ → t * u₂ ≤ 2 * x →
        φ.Realize (Fin.snoc (Fin.snoc c u₁) y₁') →
        φ.Realize (Fin.snoc (Fin.snoc c u₂) y₂') → y₁' < y₂') ∧
      (∀ u y₁' y₂' : M, x ≤ u → t * u ≤ x →
        φ.Realize (Fin.snoc (Fin.snoc c u) y₁') →
        φ.Realize (Fin.snoc (Fin.snoc c (2 * u)) y₂') →
        (realEmbed F M lam - t) * y₁' ≤ y₂' ∧
          y₂' ≤ (realEmbed F M lam + t) * y₁') := by
  have hpull : ∀ {k : ℕ} (v : Fin k → M) (cMap : Fin m → Fin k) (uI yI : Fin k),
      (φ.relabel (Fin.snoc (Fin.snoc cMap uI) yI)).Realize v ↔
        φ.Realize (Fin.snoc (Fin.snoc (fun i ↦ v (cMap i)) (v uI)) (v yI)) := by
    intro k v cMap uI yI
    rw [Formula.realize_relabel]
    apply iff_of_eq
    congr 1
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp
    · refine Fin.lastCases ?_ (fun l ↦ ?_) j <;> simp
  simp only [approxDoublingWitnessFormula, Formula.realize_inf, Formula.realize_imp,
    Formula.realize_equal, realize_reAllLast, realize_reExLast, realize_reLt, realize_reLe,
    realize_reMul, realize_reAdd, realize_reConst, Term.realize_var, hpull, Fin.snoc_castSucc,
    Fin.snoc_last, Fin.append_left, Fin.append_right, Matrix.cons_val_zero, map_zero, map_ofNat,
    map_neg, map_one, neg_one_mul, ← sub_eq_add_neg]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨ht, hx⟩, hy0⟩, hy1⟩, hG0⟩,
        hY1⟩, hEx⟩, hFun⟩, hMono⟩, hDbl⟩
    refine ⟨ht, hx, hy0, hy1, hG0, hY1, ?_, ?_, ?_, ?_⟩
    · intro u hu1 hu2; exact hEx u ⟨hu1, hu2⟩
    · intro u y1 y2 hu1 hu2 h1 h2; exact hFun u y1 y2 ⟨⟨⟨hu1, hu2⟩, h1⟩, h2⟩
    · intro u1 u2 y1 y2 h1 h2 h3 h4 h5
      exact hMono u1 u2 y1 y2 ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    · intro u y1 y2 h1 h2 h3 h4
      exact hDbl u (2 * u) y1 y2 ⟨⟨⟨⟨h1, h2⟩, rfl⟩, h3⟩, h4⟩
  · rintro ⟨ht, hx, hy0, hy1, hG0, hY1, hEx, hFun, hMono, hDbl⟩
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨ht, hx⟩, hy0⟩, hy1⟩, hG0⟩,
      hY1⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · intro u ⟨hu1, hu2⟩; exact hEx u hu1 hu2
    · intro u y1 y2 ⟨⟨⟨hu1, hu2⟩, h1⟩, h2⟩; exact hFun u y1 y2 hu1 hu2 h1 h2
    · intro u1 u2 y1 y2 ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
      exact hMono u1 u2 y1 y2 h1 h2 h3 h4 h5
    · rintro u u2 y1 y2 ⟨⟨⟨⟨h1, h2⟩, rfl⟩, h3⟩, h4⟩
      exact hDbl u y1 y2 h1 h2 h3 h4

/-! ### 6. Multiplicative Monotone Power Helper on `(0, ∞)` -/

/-- Any positive, multiplicative, monotone or antitone function `H : ℝ → ℝ` on `(0, ∞)`
satisfies `H t = t ^ (Real.log (H 2) / Real.log 2)` for all `t > 0`. -/
lemma eq_rpow_of_mul_mono_or_anti {H : ℝ → ℝ}
    (hpos : ∀ t : ℝ, 0 < t → 0 < H t)
    (hmul : ∀ s t : ℝ, 0 < s → 0 < t → H (s * t) = H s * H t)
    (hmono : (∀ s t : ℝ, 0 < s → s ≤ t → H s ≤ H t) ∨
             (∀ s t : ℝ, 0 < s → s ≤ t → H t ≤ H s))
    {t : ℝ} (ht : 0 < t) :
    H t = t ^ (Real.log (H 2) / Real.log 2) := by
  have hH1 : H 1 = 1 := by
    have h := hmul 1 1 one_pos one_pos
    rw [one_mul] at h
    exact mul_left_cancel₀ (hpos 1 one_pos).ne' (by linarith)
  have hpow : ∀ (x : ℝ), 0 < x → ∀ n : ℕ, H (x ^ n) = (H x) ^ n := by
    intro x hx n
    induction n with
    | zero => simpa only [pow_zero] using hH1
    | succ n ih => rw [pow_succ, pow_succ, hmul _ _ (pow_pos hx n) hx, ih]
  have hzpow : ∀ (x : ℝ), 0 < x → ∀ z : ℤ, H (x ^ z) = (H x) ^ z := by
    intro x hx z
    cases z with
    | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hpow x hx n
    | negSucc n =>
      have h1 : H (x ^ (-(n + 1 : ℤ))) * H (x ^ (n + 1)) = 1 := by
        rw [← hmul _ _ (zpow_pos hx _) (pow_pos hx _)]
        have : x ^ (-(n + 1 : ℤ)) * x ^ (n + 1) = 1 := by
          rw [← zpow_natCast, ← zpow_add₀ hx.ne']; simp
        rw [this, hH1]
      have h2 : H (x ^ (Int.negSucc n)) = ((H x) ^ (n + 1))⁻¹ := by
        rw [Int.negSucc_eq, ← eq_inv_of_mul_eq_one_left (by rwa [hpow x hx] at h1)]
      simpa only [zpow_negSucc] using h2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_eq : Real.log (H t) = (Real.log (H 2) / Real.log 2) * Real.log t := by
    let α : ℝ := Real.log t / Real.log 2
    have haux_le : ∀ (q : ℚ), (q : ℝ) ≤ α →
        (∀ s u : ℝ, 0 < s → s ≤ u → H s ≤ H u) →
        (q : ℝ) * Real.log (H 2) ≤ Real.log (H t) := by
      intro q hq hinc
      have h1 : (q.num : ℝ) * Real.log 2 ≤ (q.den : ℝ) * Real.log t := by
        have hq' : (q.num : ℝ) / (q.den : ℝ) ≤ Real.log t / Real.log 2 := by
          simpa only [Rat.cast_def] using hq
        have hd : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.den_pos
        have := (div_le_div_iff₀ hd hlog2).mp hq'
        linarith
      have h2 : (2 : ℝ) ^ q.num ≤ t ^ q.den := by
        rw [← Real.exp_log (zpow_pos (by norm_num : (0 : ℝ) < 2) q.num),
          ← Real.exp_log (pow_pos ht q.den), Real.exp_le_exp, Real.log_zpow, Real.log_pow]
        exact h1
      have h3 : (H 2) ^ q.num ≤ (H t) ^ q.den := by
        rw [← hzpow 2 (by norm_num) q.num, ← hpow t ht q.den]
        exact hinc _ _ (zpow_pos (by norm_num) _) h2
      have h4 := Real.log_le_log (zpow_pos (hpos 2 (by norm_num)) _) h3
      rw [Real.log_zpow, Real.log_pow] at h4
      rw [Rat.cast_def, div_mul_eq_mul_div, div_le_iff₀ (Nat.cast_pos.mpr q.den_pos)]
      linarith
    have haux_ge : ∀ (q : ℚ), α ≤ (q : ℝ) →
        (∀ s u : ℝ, 0 < s → s ≤ u → H s ≤ H u) →
        Real.log (H t) ≤ (q : ℝ) * Real.log (H 2) := by
      intro q hq hinc
      have h1 : (q.den : ℝ) * Real.log t ≤ (q.num : ℝ) * Real.log 2 := by
        have hq' : Real.log t / Real.log 2 ≤ (q.num : ℝ) / (q.den : ℝ) := by
          simpa only [Rat.cast_def] using hq
        have hd : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.den_pos
        have := (div_le_div_iff₀ hlog2 hd).mp hq'
        linarith
      have h2 : t ^ q.den ≤ (2 : ℝ) ^ q.num := by
        rw [← Real.exp_log (zpow_pos (by norm_num : (0 : ℝ) < 2) q.num),
          ← Real.exp_log (pow_pos ht q.den), Real.exp_le_exp, Real.log_zpow, Real.log_pow]
        exact h1
      have h3 : (H t) ^ q.den ≤ (H 2) ^ q.num := by
        rw [← hzpow 2 (by norm_num) q.num, ← hpow t ht q.den]
        exact hinc _ _ (pow_pos ht _) h2
      have h4 := Real.log_le_log (pow_pos (hpos t ht) _) h3
      rw [Real.log_zpow, Real.log_pow] at h4
      rw [Rat.cast_def, div_mul_eq_mul_div, le_div_iff₀ (Nat.cast_pos.mpr q.den_pos)]
      linarith
    have hmain : ∀ (H' : ℝ → ℝ), (∀ u, 0 < u → 0 < H' u) →
        (∀ s u, 0 < s → 0 < u → H' (s * u) = H' s * H' u) →
        (∀ s u, 0 < s → s ≤ u → H' s ≤ H' u) →
        (∀ q : ℚ, (q : ℝ) ≤ α → (q : ℝ) * Real.log (H' 2) ≤ Real.log (H' t)) →
        (∀ q : ℚ, α ≤ (q : ℝ) → Real.log (H' t) ≤ (q : ℝ) * Real.log (H' 2)) →
        Real.log (H' t) = α * Real.log (H' 2) := by
      intro H' hpos' _ hinc' hle hge
      have hlogH2_nn : 0 ≤ Real.log (H' 2) := by
        have h1 : H' 1 ≤ H' 2 := hinc' 1 2 one_pos (by norm_num)
        have hH'1 : H' 1 = 1 := by
          have := ‹∀ s u, 0 < s → 0 < u → H' (s * u) = H' s * H' u› 1 1 one_pos one_pos
          rw [one_mul] at this
          exact mul_left_cancel₀ (hpos' 1 one_pos).ne' (by linarith)
        rw [hH'1] at h1
        exact Real.log_nonneg h1
      rcases eq_or_lt_of_le hlogH2_nn with h0 | hgt0
      · obtain ⟨q1, _, hq1⟩ := exists_rat_btwn (sub_one_lt α)
        obtain ⟨q2, hq2, _⟩ := exists_rat_btwn (lt_add_one α)
        have l1 := hle q1 hq1.le
        have l2 := hge q2 hq2.le
        rw [← h0, mul_zero] at l1 l2 ⊢
        linarith
      · by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · obtain ⟨q, hq1, hq2⟩ :=
            exists_rat_btwn ((div_lt_iff₀ hgt0).mpr (show Real.log (H' t) < α * Real.log (H' 2)
              from hlt))
          have := hle q hq2.le
          have := (div_lt_iff₀ hgt0).mp hq1
          linarith
        · obtain ⟨q, hq1, hq2⟩ :=
            exists_rat_btwn ((lt_div_iff₀ hgt0).mpr (show α * Real.log (H' 2) < Real.log (H' t)
              from hgt))
          have := hge q hq1.le
          have := (lt_div_iff₀ hgt0).mp hq2
          linarith
    rcases hmono with hinc | hdec
    · have hEq := hmain H hpos hmul hinc (fun q hq ↦ haux_le q hq hinc)
        (fun q hq ↦ haux_ge q hq hinc)
      rw [hEq]; dsimp only [α]; ring
    · let H' : ℝ → ℝ := fun u ↦ (H u)⁻¹
      have hpos' : ∀ u, 0 < u → 0 < H' u := fun u hu ↦ inv_pos.mpr (hpos u hu)
      have hmul' : ∀ s u, 0 < s → 0 < u → H' (s * u) = H' s * H' u := fun s u hs hu ↦ by
        simp only [H', hmul s u hs hu, mul_inv]
      have hinc' : ∀ s u, 0 < s → s ≤ u → H' s ≤ H' u := fun s u hs hsu ↦
        inv_anti₀ (hpos u (lt_of_lt_of_le hs hsu)) (hdec s u hs hsu)
      have hpow' : ∀ x, 0 < x → ∀ n : ℕ, H' (x ^ n) = (H' x) ^ n := fun x hx n ↦ by
        simp [H', hpow x hx n, inv_pow]
      have hzpow' : ∀ x, 0 < x → ∀ z : ℤ, H' (x ^ z) = (H' x) ^ z := fun x hx z ↦ by
        simp [H', hzpow x hx z]
      have hle' : ∀ q : ℚ, (q : ℝ) ≤ α →
          (q : ℝ) * Real.log (H' 2) ≤ Real.log (H' t) := by
        intro q hq
        have h1 : (q.num : ℝ) * Real.log 2 ≤ (q.den : ℝ) * Real.log t := by
          have hq' : (q.num : ℝ) / (q.den : ℝ) ≤ Real.log t / Real.log 2 := by
            simpa only [Rat.cast_def] using hq
          have hd : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.den_pos
          linarith [(div_le_div_iff₀ hd hlog2).mp hq']
        have h2 : (2 : ℝ) ^ q.num ≤ t ^ q.den := by
          rw [← Real.exp_log (zpow_pos (by norm_num : (0 : ℝ) < 2) q.num),
            ← Real.exp_log (pow_pos ht q.den), Real.exp_le_exp, Real.log_zpow, Real.log_pow]
          exact h1
        have h3 : (H' 2) ^ q.num ≤ (H' t) ^ q.den := by
          rw [← hzpow' 2 (by norm_num) q.num, ← hpow' t ht q.den]
          exact hinc' _ _ (zpow_pos (by norm_num) _) h2
        have h4 := Real.log_le_log (zpow_pos (hpos' 2 (by norm_num)) _) h3
        rw [Real.log_zpow, Real.log_pow] at h4
        rw [Rat.cast_def, div_mul_eq_mul_div, div_le_iff₀ (Nat.cast_pos.mpr q.den_pos)]
        linarith
      have hge' : ∀ q : ℚ, α ≤ (q : ℝ) →
          Real.log (H' t) ≤ (q : ℝ) * Real.log (H' 2) := by
        intro q hq
        have h1 : (q.den : ℝ) * Real.log t ≤ (q.num : ℝ) * Real.log 2 := by
          have hq' : Real.log t / Real.log 2 ≤ (q.num : ℝ) / (q.den : ℝ) := by
            simpa only [Rat.cast_def] using hq
          have hd : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.den_pos
          linarith [(div_le_div_iff₀ hlog2 hd).mp hq']
        have h2 : t ^ q.den ≤ (2 : ℝ) ^ q.num := by
          rw [← Real.exp_log (zpow_pos (by norm_num : (0 : ℝ) < 2) q.num),
            ← Real.exp_log (pow_pos ht q.den), Real.exp_le_exp, Real.log_zpow, Real.log_pow]
          exact h1
        have h3 : (H' t) ^ q.den ≤ (H' 2) ^ q.num := by
          rw [← hzpow' 2 (by norm_num) q.num, ← hpow' t ht q.den]
          exact hinc' _ _ (pow_pos ht _) h2
        have h4 := Real.log_le_log (pow_pos (hpos' t ht) _) h3
        rw [Real.log_zpow, Real.log_pow] at h4
        rw [Rat.cast_def, div_mul_eq_mul_div, le_div_iff₀ (Nat.cast_pos.mpr q.den_pos)]
        linarith
      have hEq := hmain H' hpos' hmul' hinc' hle' hge'
      simp only [H', Real.log_inv] at hEq
      have hEq' : Real.log (H t) = α * Real.log (H 2) := by linarith
      rw [hEq']; dsimp only [α]; ring
  rw [Real.rpow_def_of_pos ht, ← Real.exp_log (hpos t ht), hlog_eq, mul_comm]


end Real
