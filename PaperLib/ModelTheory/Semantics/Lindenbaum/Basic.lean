module

public import TauCeti.ModelTheory.Equivalence

/-!
# The Lindenbaum–Tarski Boolean Algebra: Construction and Functoriality

This module constructs the Lindenbaum–Tarski algebra $\mathbf{B}_n(T, \alpha)$ of bounded
first-order formulas modulo semantic equivalence over an arbitrary $\mathcal{L}$-theory $T$,
equips it with its Boolean algebra structure ordered by semantic entailment, and establishes
functoriality along theory consequence, theory inclusions, language homomorphisms, variable
relabelings, and evaluations in models.

## Main declarations

- `FirstOrder.Language.Theory.BoundedLindenbaum`,
  `FirstOrder.Language.Theory.boundedLindenbaum_def`,
  `FirstOrder.Language.Theory.Lindenbaum`,
  `FirstOrder.Language.Theory.SentenceLindenbaum`,
  `FirstOrder.Language.Theory.BoundedLindenbaum.mk`,
  `FirstOrder.Language.Theory.BoundedLindenbaum.mk_def`,
  `FirstOrder.Language.Theory.BoundedLindenbaum.mk_eq_mk`,
  `FirstOrder.Language.Theory.BoundedLindenbaum.surjective_mk`: quotient construction and basic API
  for bounded-formula, formula, and sentence Lindenbaum–Tarski algebras.
- `FirstOrder.Language.Theory.BoundedLindenbaum.instBooleanAlgebra`,
  `FirstOrder.Language.Theory.BoundedLindenbaum.mk_le_mk`,
  `FirstOrder.Language.Theory.BoundedLindenbaum.mk_eq_top`,
  `FirstOrder.Language.Theory.BoundedLindenbaum.mk_eq_bot`: Boolean algebra structure and
  characterization of order, top, and bottom.
- `FirstOrder.Language.Theory.BoundedLindenbaum.mapTheory`,
  `FirstOrder.Language.Theory.BoundedLindenbaum.ofSubset`,
  `FirstOrder.Language.Theory.BoundedLindenbaum.mapLHom`,
  `FirstOrder.Language.Theory.BoundedLindenbaum.relabelEquiv`,
  `FirstOrder.Language.Theory.BoundedLindenbaum.realizeHom`,
  `FirstOrder.Language.Theory.BoundedLindenbaum.evalBoolHom`,
  `FirstOrder.Language.Theory.Lindenbaum.relabel`,
  `FirstOrder.Language.Theory.Lindenbaum.relabelOrderIso`,
  `FirstOrder.Language.Theory.Lindenbaum.coe_relabelOrderIso_eq_relabel`: functoriality along
  theories, language homomorphisms, variable relabelings, and model valuations.
-/

@[expose] public section

universe u v u' v' u'' v'' w w₁ w₂ w₃

namespace FirstOrder.Language

open FirstOrder

namespace Theory

/-! ### 1. Quotient Construction -/

section Definitions

variable {L : Language.{u, v}} (T : L.Theory) (α : Type w) (n : ℕ)

/-- The Lindenbaum–Tarski algebra $\mathbf{B}_n(T, \alpha)$ of bounded $\mathcal{L}$-formulas in
free variables $\alpha$ and $n$ bound variables modulo semantic equivalence $\Leftrightarrow_T$. -/
def BoundedLindenbaum : Type (max u v w) :=
  Quotient (T.iffSetoid (α := α) (n := n))

/-- Explicit quotient definition of `BoundedLindenbaum`. -/
theorem boundedLindenbaum_def :
    T.BoundedLindenbaum α n = Quotient (T.iffSetoid (α := α) (n := n)) := rfl

/-- The formula Lindenbaum–Tarski algebra $\mathbf{B}(T, \alpha) = \mathbf{B}_0(T, \alpha)$ of
$\mathcal{L}$-formulas in free variables $\alpha$ modulo semantic equivalence over $T$. -/
abbrev Lindenbaum : Type (max u v w) := T.BoundedLindenbaum α 0

end Definitions

section SentenceDef

variable {L : Language.{u, v}} (T : L.Theory)

/-- The sentence Lindenbaum–Tarski algebra $\mathbf{B}(T) = \mathbf{B}_0(T, \emptyset)$ of
$\mathcal{L}$-sentences modulo semantic equivalence over $T$. -/
abbrev SentenceLindenbaum : Type (max u v) := T.Lindenbaum Empty

end SentenceDef

namespace BoundedLindenbaum

section QuotientAPI

variable {L : Language.{u, v}} {T : L.Theory} {α : Type w} {n : ℕ}

/-- The canonical quotient projection $\varphi \mapsto [\varphi]_T$ into
`T.BoundedLindenbaum α n`. -/
def mk (φ : L.BoundedFormula α n) : T.BoundedLindenbaum α n :=
  Quotient.mk T.iffSetoid φ

/-- Explicit quotient-map definition of `BoundedLindenbaum.mk`. -/
theorem mk_def (φ : L.BoundedFormula α n) :
    mk (T := T) φ = Quotient.mk T.iffSetoid φ := rfl

/-- Two bounded formulas define equal classes in `T.BoundedLindenbaum α n` iff `φ ⇔[T] ψ`. -/
@[simp, grind =]
theorem mk_eq_mk {φ ψ : L.BoundedFormula α n} :
    mk (T := T) φ = mk ψ ↔ (φ ⇔[T] ψ) := Quotient.eq

/-- Every element of `T.BoundedLindenbaum α n` is the equivalence class of a bounded formula. -/
theorem surjective_mk : Function.Surjective (mk (T := T) (α := α) (n := n)) :=
  Quotient.mk_surjective

/-- Quotient induction principle for `BoundedLindenbaum`. -/
@[elab_as_elim]
protected theorem ind {motive : T.BoundedLindenbaum α n → Prop}
    (h : ∀ φ : L.BoundedFormula α n, motive (mk φ)) (a : T.BoundedLindenbaum α n) : motive a :=
  Quotient.ind h a

/-- Two-argument quotient induction principle for `BoundedLindenbaum`. -/
@[elab_as_elim]
protected theorem ind₂ {motive : T.BoundedLindenbaum α n → T.BoundedLindenbaum α n → Prop}
    (h : ∀ φ ψ : L.BoundedFormula α n, motive (mk φ) (mk ψ))
    (a b : T.BoundedLindenbaum α n) : motive a b :=
  Quotient.ind₂ h a b

/-- Three-argument quotient induction principle for `BoundedLindenbaum`. -/
@[elab_as_elim]
protected theorem ind₃
    {motive :
      T.BoundedLindenbaum α n → T.BoundedLindenbaum α n → T.BoundedLindenbaum α n → Prop}
    (h : ∀ φ ψ χ : L.BoundedFormula α n, motive (mk φ) (mk ψ) (mk χ))
    (a b c : T.BoundedLindenbaum α n) : motive a b c :=
  Quotient.ind₂ (fun φ ψ ↦ Quotient.ind (fun χ ↦ h φ ψ χ) c) a b

/-! ### 2. Boolean Algebra Structure -/

/-- The Lindenbaum–Tarski algebra $\mathbf{B}_n(T, \alpha)$ is a Boolean algebra ordered by
semantic entailment $[\varphi]_T \le [\psi]_T \iff (\varphi \Longrightarrow_T \psi)$. -/
instance instBooleanAlgebra : BooleanAlgebra (T.BoundedLindenbaum α n) where
  le := Quotient.lift₂ (fun φ ψ ↦ φ ⟹[T] ψ) fun _ _ _ _ (h₁ : _ ⇔[T] _) (h₂ : _ ⇔[T] _) ↦
    propext ⟨fun h ↦ h₁.symm.mp.trans (h.trans h₂.mp),
      fun h ↦ h₁.mp.trans (h.trans h₂.symm.mp)⟩
  le_refl := BoundedLindenbaum.ind fun φ ↦ Imp.refl φ
  le_trans := BoundedLindenbaum.ind₃ fun _ _ _ h₁ h₂ ↦ h₁.trans h₂
  le_antisymm := BoundedLindenbaum.ind₂ fun _ _ h₁ h₂ ↦ mk_eq_mk.2 (imp_antisymm h₁ h₂)
  sup := Quotient.map₂ (· ⊔ ·) fun _ _ (h₁ : _ ⇔[T] _) _ _ (h₂ : _ ⇔[T] _) ↦ h₁.sup h₂
  le_sup_left := BoundedLindenbaum.ind₂ fun φ ψ ↦ imp_sup_left φ ψ
  le_sup_right := BoundedLindenbaum.ind₂ fun φ ψ ↦ imp_sup_right φ ψ
  sup_le := BoundedLindenbaum.ind₃ fun _ _ _ h₁ h₂ ↦ sup_imp h₁ h₂
  inf := Quotient.map₂ (· ⊓ ·) fun _ _ (h₁ : _ ⇔[T] _) _ _ (h₂ : _ ⇔[T] _) ↦ h₁.inf h₂
  inf_le_left := BoundedLindenbaum.ind₂ fun φ ψ ↦ inf_imp_left φ ψ
  inf_le_right := BoundedLindenbaum.ind₂ fun φ ψ ↦ inf_imp_right φ ψ
  le_inf := BoundedLindenbaum.ind₃ fun _ _ _ h₁ h₂ ↦ imp_inf h₁ h₂
  le_sup_inf := BoundedLindenbaum.ind₃ fun φ ψ χ M v xs ↦ by
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_sup]
    tauto
  top := mk ⊤
  bot := mk ⊥
  le_top := BoundedLindenbaum.ind fun φ ↦ imp_top φ
  bot_le := BoundedLindenbaum.ind fun φ ↦ bot_imp φ
  compl := Quotient.map (∼ ·) fun _ _ (h : _ ⇔[T] _) ↦ h.not
  sdiff := Quotient.map₂ (fun φ ψ ↦ φ ⊓ ∼ψ)
    fun _ _ (h₁ : _ ⇔[T] _) _ _ (h₂ : _ ⇔[T] _) ↦ h₁.inf h₂.not
  himp := Quotient.map₂ BoundedFormula.imp
    fun _ _ (h₁ : _ ⇔[T] _) _ _ (h₂ : _ ⇔[T] _) ↦ h₁.imp h₂
  inf_compl_le_bot := BoundedLindenbaum.ind fun _ _ _ _ ↦ by simp
  top_le_sup_compl := BoundedLindenbaum.ind fun _ _ _ _ ↦ by simp [Classical.em]
  sdiff_eq := BoundedLindenbaum.ind₂ fun _ _ ↦ rfl
  himp_eq := BoundedLindenbaum.ind₂ fun _ _ ↦ mk_eq_mk.2 fun _ _ _ ↦ by simp [imp_iff_or_not]

/-- Order in `T.BoundedLindenbaum α n` corresponds to semantic entailment `φ ⟹[T] ψ`. -/
@[simp, grind =]
theorem mk_le_mk {φ ψ : L.BoundedFormula α n} : mk (T := T) φ ≤ mk ψ ↔ (φ ⟹[T] ψ) := Iff.rfl

/-- Quotient class of `⊥` in `BoundedLindenbaum`. -/
@[simp, grind =]
theorem mk_bot : mk (T := T) (⊥ : L.BoundedFormula α n) = ⊥ := rfl

/-- Quotient class of `⊤` in `BoundedLindenbaum`. -/
@[simp, grind =]
theorem mk_top : mk (T := T) (⊤ : L.BoundedFormula α n) = ⊤ := rfl

/-- `BoundedLindenbaum.mk` preserves binary joins `⊔`. -/
@[simp, grind =]
theorem mk_sup (φ ψ : L.BoundedFormula α n) : mk (T := T) (φ ⊔ ψ) = mk φ ⊔ mk ψ := rfl

/-- `BoundedLindenbaum.mk` preserves binary meets `⊓`. -/
@[simp, grind =]
theorem mk_inf (φ ψ : L.BoundedFormula α n) : mk (T := T) (φ ⊓ ψ) = mk φ ⊓ mk ψ := rfl

/-- `BoundedLindenbaum.mk` maps syntactic negation `∼φ` to Boolean complement `(mk φ)ᶜ`. -/
@[simp, grind =]
theorem mk_not (φ : L.BoundedFormula α n) : mk (T := T) (∼φ) = (mk φ)ᶜ := rfl

/-- `BoundedLindenbaum.mk` maps syntactic implication `φ.imp ψ` to Heyting implication `⇨`. -/
@[simp, grind =]
theorem mk_imp (φ ψ : L.BoundedFormula α n) : mk (T := T) (φ.imp ψ) = mk φ ⇨ mk ψ := rfl

/-- Difference in `BoundedLindenbaum` is represented by $\varphi \wedge \neg \psi$. -/
theorem sdiff_mk (φ ψ : L.BoundedFormula α n) : mk (T := T) φ \ mk ψ = mk (φ ⊓ ∼ψ) := rfl

/-- A bounded formula represents `⊤` in $\mathbf{B}_n(T, \alpha)$ iff $T \models \varphi$. -/
@[simp, grind =]
theorem mk_eq_top {φ : L.BoundedFormula α n} : mk (T := T) φ = ⊤ ↔ T ⊨ᵇ φ := by
  rw [← mk_top, mk_eq_mk]
  refine ⟨fun h M v xs ↦ (BoundedFormula.realize_iff.1 (h M v xs)).2
    (BoundedFormula.realize_top.2 trivial), fun h M v xs ↦
    BoundedFormula.realize_iff.2 ⟨fun _ ↦ BoundedFormula.realize_top.2 trivial, fun _ ↦ h M v xs⟩⟩

/-- A bounded formula represents `⊥` in $\mathbf{B}_n(T, \alpha)$ iff $T \models \neg \varphi$. -/
@[simp, grind =]
theorem mk_eq_bot {φ : L.BoundedFormula α n} : mk (T := T) φ = ⊥ ↔ T ⊨ᵇ ∼φ := by
  rw [← compl_inj_iff, compl_bot, ← mk_not, mk_eq_top]

end QuotientAPI

/-! ### 3. Functoriality Along Theories, Language Maps, Variable Relabelings, and Models -/

section Functoriality

variable {L : Language.{u, v}} {L' : Language.{u', v'}} {L'' : Language.{u'', v''}}

/-- Whenever $T_2$ semantically entails every sentence of $T_1$, mapping $[\varphi]_{T_1} \mapsto
[\varphi]_{T_2}$ defines a surjective bounded-lattice (hence Boolean) homomorphism
$\mathbf{B}_n(T_1, \alpha) \to \mathbf{B}_n(T_2, \alpha)$. -/
def mapTheory {T₁ T₂ : L.Theory} {α : Type w} {n : ℕ} (h : ∀ σ ∈ T₁, T₂ ⊨ᵇ σ) :
    BoundedLatticeHom (T₁.BoundedLindenbaum α n) (T₂.BoundedLindenbaum α n) where
  toFun := Quotient.map id fun _ _ (hφ : _ ⇔[T₁] _) M _ _ ↦ by
    have _ : (M : Type (max u v w)) ⊨ T₁ :=
      T₁.model_iff.2 fun σ hσ ↦ (h σ hσ).realize_sentence M
    exact hφ.realize_boundedFormula M
  map_sup' := BoundedLindenbaum.ind₂ fun _ _ ↦ rfl
  map_inf' := BoundedLindenbaum.ind₂ fun _ _ ↦ rfl
  map_top' := rfl
  map_bot' := rfl

/-- `mapTheory` sends `[φ]_T₁` to `[φ]_T₂`. -/
@[simp, grind =]
theorem mapTheory_mk {T₁ T₂ : L.Theory} {α : Type w} {n : ℕ} (h : ∀ σ ∈ T₁, T₂ ⊨ᵇ σ)
    (φ : L.BoundedFormula α n) : mapTheory h (mk φ) = mk φ := rfl

/-- Commuting square characterizing `BoundedLindenbaum.mapTheory` on the quotient projection. -/
theorem mapTheory_def {T₁ T₂ : L.Theory} {α : Type w} {n : ℕ} (h : ∀ σ ∈ T₁, T₂ ⊨ᵇ σ) :
    (mapTheory (α := α) (n := n) h : T₁.BoundedLindenbaum α n → T₂.BoundedLindenbaum α n) ∘ mk =
      mk := rfl

/-- `mapTheory` is surjective onto $\mathbf{B}_n(T_2, \alpha)$. -/
theorem surjective_mapTheory {T₁ T₂ : L.Theory} {α : Type w} {n : ℕ} (h : ∀ σ ∈ T₁, T₂ ⊨ᵇ σ) :
    Function.Surjective (mapTheory (α := α) (n := n) h) :=
  BoundedLindenbaum.ind fun φ ↦ ⟨mk φ, rfl⟩

/-- `mapTheory` along self-entailment is the identity homomorphism. -/
@[simp]
theorem mapTheory_id (T : L.Theory) (α : Type w) (n : ℕ)
    (h : ∀ σ ∈ T, T ⊨ᵇ σ := fun _ hσ ↦ models_sentence_of_mem hσ) :
    mapTheory (α := α) (n := n) h = BoundedLatticeHom.id _ := by
  ext a; exact BoundedLindenbaum.ind (fun _ ↦ rfl) a

/-- `mapTheory` respects composition of theory entailments. -/
@[simp]
theorem mapTheory_comp {T₁ T₂ T₃ : L.Theory} {α : Type w} {n : ℕ}
    (h₂₃ : ∀ σ ∈ T₂, T₃ ⊨ᵇ σ) (h₁₂ : ∀ σ ∈ T₁, T₂ ⊨ᵇ σ) :
    (mapTheory (α := α) (n := n) h₂₃).comp (mapTheory h₁₂) =
      mapTheory fun σ hσ M _ _ ↦ by
        have _ : (M : Type (max u v)) ⊨ T₂ :=
          T₂.model_iff.2 fun τ hτ ↦ (h₂₃ τ hτ).realize_sentence M
        exact (h₁₂ σ hσ).realize_boundedFormula M := by
  ext a; exact BoundedLindenbaum.ind (fun _ ↦ rfl) a

/-- Theory inclusion $T_1 \subseteq T_2$ induces a surjective Boolean homomorphism
$\mathbf{B}_n(T_1, \alpha) \to \mathbf{B}_n(T_2, \alpha)$. -/
def ofSubset {T₁ T₂ : L.Theory} {α : Type w} {n : ℕ} (h : T₁ ⊆ T₂) :
    BoundedLatticeHom (T₁.BoundedLindenbaum α n) (T₂.BoundedLindenbaum α n) :=
  mapTheory fun _ hσ ↦ models_sentence_of_mem (h hσ)

/-- Explicit definition of `BoundedLindenbaum.ofSubset`. -/
theorem ofSubset_def {T₁ T₂ : L.Theory} {α : Type w} {n : ℕ} (h : T₁ ⊆ T₂) :
    ofSubset (α := α) (n := n) h = mapTheory fun _ hσ ↦ models_sentence_of_mem (h hσ) := rfl

/-- `ofSubset` sends `[φ]_T₁` to `[φ]_T₂`. -/
@[simp, grind =]
theorem ofSubset_mk {T₁ T₂ : L.Theory} {α : Type w} {n : ℕ} (h : T₁ ⊆ T₂)
    (φ : L.BoundedFormula α n) : ofSubset h (mk φ) = mk φ := rfl

/-- `ofSubset` is surjective onto $\mathbf{B}_n(T_2, \alpha)$. -/
theorem surjective_ofSubset {T₁ T₂ : L.Theory} {α : Type w} {n : ℕ} (h : T₁ ⊆ T₂) :
    Function.Surjective (ofSubset (α := α) (n := n) h) := surjective_mapTheory _

/-- Every language homomorphism $\phi : \mathcal{L} \to \mathcal{L}'$ induces a Boolean
homomorphism $\mathbf{B}_n(T, \alpha) \to \mathbf{B}_n(\phi_*(T), \alpha)$ sending
$[\varphi]_T \mapsto [\phi_*(\varphi)]_{\phi_*(T)}$. -/
def mapLHom (ϕ : L →ᴸ L') (T : L.Theory) (α : Type w) (n : ℕ) :
    BoundedLatticeHom (T.BoundedLindenbaum α n) ((ϕ.onTheory T).BoundedLindenbaum α n) where
  toFun := Quotient.map ϕ.onBoundedFormula fun _ _ (h : _ ⇔[T] _) M v xs ↦ by
    let _ : L.Structure M := ϕ.reduct M
    have _ : ϕ.IsExpansionOn M := ϕ.isExpansionOn_reduct M
    have _ : (M : Type (max u' v' w)) ⊨ T := (ϕ.onTheory_model T).1 M.is_model
    rw [BoundedFormula.realize_iff, LHom.realize_onBoundedFormula, LHom.realize_onBoundedFormula,
      ← BoundedFormula.realize_iff]
    exact h.realize_boundedFormula M
  map_sup' := BoundedLindenbaum.ind₂ fun _ _ ↦ mk_eq_mk.2 fun M _ _ ↦ by
    let _ : L.Structure M := ϕ.reduct M
    have _ : ϕ.IsExpansionOn M := ϕ.isExpansionOn_reduct M
    simp
  map_inf' := BoundedLindenbaum.ind₂ fun _ _ ↦ mk_eq_mk.2 fun M _ _ ↦ by
    let _ : L.Structure M := ϕ.reduct M
    have _ : ϕ.IsExpansionOn M := ϕ.isExpansionOn_reduct M
    simp
  map_top' := mk_eq_mk.2 fun M v xs ↦ by
    let _ : L.Structure M := ϕ.reduct M
    have _ : ϕ.IsExpansionOn M := ϕ.isExpansionOn_reduct M
    rw [BoundedFormula.realize_iff, LHom.realize_onBoundedFormula]
    simp
  map_bot' := rfl

/-- `mapLHom ϕ` sends `[φ]_T` to `[ϕ.onBoundedFormula φ]_{ϕ  T}`. -/
@[simp, grind =]
theorem mapLHom_mk (ϕ : L →ᴸ L') {T : L.Theory} {α : Type w} {n : ℕ}
    (φ : L.BoundedFormula α n) : mapLHom ϕ T α n (mk φ) = mk (ϕ.onBoundedFormula φ) := rfl

/-- Commuting square characterizing `BoundedLindenbaum.mapLHom` on the quotient projection. -/
theorem mapLHom_def (ϕ : L →ᴸ L') (T : L.Theory) (α : Type w) (n : ℕ) :
    (mapLHom ϕ T α n : T.BoundedLindenbaum α n → (ϕ.onTheory T).BoundedLindenbaum α n) ∘ mk =
      mk ∘ ϕ.onBoundedFormula := rfl

/-- `mapLHom` along `LHom.id` is compatible with the identity on `BoundedLindenbaum`. -/
@[simp]
theorem mapLHom_id (T : L.Theory) (α : Type w) (n : ℕ) :
    (mapTheory (fun _ hσ ↦ by
      rcases hσ with ⟨τ, hτ, rfl⟩
      simpa [LHom.onSentence, LHom.onFormula] using models_sentence_of_mem hτ)).comp
        (mapLHom (LHom.id L) T α n) =
      BoundedLatticeHom.id _ := by
  ext a; exact BoundedLindenbaum.ind (fun _ ↦ by simp) a

/-- Functoriality of `BoundedLindenbaum.mapLHom` under composition of language homomorphisms. -/
theorem mapLHom_comp (ψ : L' →ᴸ L'') (ϕ : L →ᴸ L') (T : L.Theory) (α : Type w) (n : ℕ)
    (a : T.BoundedLindenbaum α n) :
    mapTheory (fun _ hσ ↦ by
        rcases hσ with ⟨_, ⟨ρ, hρ, rfl⟩, rfl⟩
        exact models_sentence_of_mem ⟨ρ, hρ, by simp [LHom.onSentence, LHom.onFormula]⟩)
      (mapLHom ψ (ϕ.onTheory T) α n (mapLHom ϕ T α n a)) =
      mapLHom (ψ.comp ϕ) T α n a :=
  BoundedLindenbaum.ind (fun _ ↦ by simp) a

/-- Every bijection $e : \alpha \simeq \beta$ of free-variable index sets induces a canonical
order isomorphism $\mathbf{B}_n(T, \alpha) \simeq \mathbf{B}_n(T, \beta)$. -/
def relabelEquiv {T : L.Theory} {α : Type w₁} {β : Type w₂} (e : α ≃ β) (n : ℕ) :
    T.BoundedLindenbaum α n ≃o T.BoundedLindenbaum β n where
  toFun := Quotient.map (BoundedFormula.relabelEquiv e) fun _ _ (h : _ ⇔[T] _) M v xs ↦ by
    simp only [BoundedFormula.realize_iff, BoundedFormula.realize_relabelEquiv]
    exact h.realize_bd_iff (M := M) (v := v ∘ e) (xs := xs)
  invFun := Quotient.map (BoundedFormula.relabelEquiv e.symm) fun _ _ (h : _ ⇔[T] _) M v xs ↦ by
    simp only [BoundedFormula.realize_iff, BoundedFormula.realize_relabelEquiv]
    exact h.realize_bd_iff (M := M) (v := v ∘ e.symm) (xs := xs)
  left_inv := BoundedLindenbaum.ind fun _ ↦ mk_eq_mk.2 fun _ v _ ↦ by
    simp only [BoundedFormula.realize_iff, BoundedFormula.realize_relabelEquiv]
    have hv : (v ∘ e.symm) ∘ e = v := funext fun _ ↦ by simp
    rw [hv]
  right_inv := BoundedLindenbaum.ind fun _ ↦ mk_eq_mk.2 fun _ v _ ↦ by
    simp only [BoundedFormula.realize_iff, BoundedFormula.realize_relabelEquiv]
    have hv : (v ∘ e) ∘ e.symm = v := funext fun _ ↦ by simp
    rw [hv]
  map_rel_iff' := by
    intro a b
    refine BoundedLindenbaum.ind₂ (fun φ ψ ↦ ⟨fun h M v xs ↦ ?_, fun h M v xs ↦ ?_⟩) a b
    · have h' := BoundedFormula.realize_imp.1
        ((mk_le_mk.1 h).realize_boundedFormula M (v := v ∘ e.symm) (xs := xs))
      simp only [BoundedFormula.realize_relabelEquiv] at h'
      have hv : (v ∘ e.symm) ∘ e = v := funext fun _ ↦ by simp
      rw [hv] at h'
      exact BoundedFormula.realize_imp.2 h'
    · simp only [BoundedFormula.realize_imp, BoundedFormula.realize_relabelEquiv]
      exact BoundedFormula.realize_imp.1 (h.realize_boundedFormula M (v := v ∘ e) (xs := xs))

/-- `relabelEquiv e n` sends `[φ]_T` to `[φ.relabel e]_T`. -/
@[simp, grind =]
theorem relabelEquiv_mk {T : L.Theory} {α : Type w₁} {β : Type w₂} (e : α ≃ β) {n : ℕ}
    (φ : L.BoundedFormula α n) :
    relabelEquiv e n (mk (T := T) φ) = mk (BoundedFormula.relabelEquiv e φ) := rfl

/-- The inverse of `relabelEquiv e n` is `relabelEquiv e.symm n`. -/
@[simp]
theorem relabelEquiv_symm {T : L.Theory} {α : Type w₁} {β : Type w₂} (e : α ≃ β) (n : ℕ) :
    (relabelEquiv (T := T) e n).symm = relabelEquiv e.symm n := rfl

/-- `relabelEquiv (Equiv.refl α) n` is the identity order isomorphism. -/
@[simp]
theorem relabelEquiv_refl (T : L.Theory) (α : Type w) (n : ℕ) :
    relabelEquiv (T := T) (_root_.Equiv.refl α) n = OrderIso.refl _ := by
  ext a; exact BoundedLindenbaum.ind (fun _ ↦ mk_eq_mk.2 fun _ _ _ ↦ by simp) a

/-- Composition of variable bijections corresponds to `OrderIso.trans` on `BoundedLindenbaum`. -/
theorem relabelEquiv_trans {T : L.Theory} {α : Type w₁} {β : Type w₂} {γ : Type w₃}
    (e₁ : α ≃ β) (e₂ : β ≃ γ) (n : ℕ) :
    (relabelEquiv (T := T) e₁ n).trans (relabelEquiv e₂ n) = relabelEquiv (e₁.trans e₂) n := by
  ext a
  exact BoundedLindenbaum.ind (fun _ ↦ mk_eq_mk.2 fun _ _ _ ↦ by simp [Function.comp_def]) a

/-- Every nonempty model $M \models T$ and valuation pair $(v, x)$ induces a proposition-valued
bounded-lattice (hence Boolean) homomorphism $\mathbf{B}_n(T, \alpha) \to \mathrm{Prop}$
evaluating $[\varphi]_T$ at $(v, x)$. -/
def realizeHom (T : L.Theory) {α : Type w} {n : ℕ} (M : Type w₁) [L.Structure M] [Nonempty M]
    [M ⊨ T] (v : α → M) (xs : Fin n → M) :
    BoundedLatticeHom (T.BoundedLindenbaum α n) Prop where
  toFun := Quotient.lift (fun φ ↦ φ.Realize v xs)
    fun _ _ (h : _ ⇔[T] _) ↦ propext h.realize_bd_iff
  map_sup' := BoundedLindenbaum.ind₂ fun _ _ ↦ propext BoundedFormula.realize_sup
  map_inf' := BoundedLindenbaum.ind₂ fun _ _ ↦ propext BoundedFormula.realize_inf
  map_top' := propext BoundedFormula.realize_top
  map_bot' := propext BoundedFormula.realize_bot

/-- `realizeHom` sends `[φ]_T` to the truth value of `φ.Realize v xs`. -/
@[simp, grind =]
theorem realizeHom_mk (T : L.Theory) {α : Type w} {n : ℕ} (M : Type w₁) [L.Structure M]
    [Nonempty M] [M ⊨ T] (v : α → M) (xs : Fin n → M) (φ : L.BoundedFormula α n) :
    realizeHom T M v xs (mk φ) ↔ φ.Realize v xs := Iff.rfl

/-- Explicit action of `BoundedLindenbaum.realizeHom` on representatives. -/
theorem realizeHom_def (T : L.Theory) {α : Type w} {n : ℕ} (M : Type w₁) [L.Structure M]
    [Nonempty M] [M ⊨ T] (v : α → M) (xs : Fin n → M) (φ : L.BoundedFormula α n) :
    realizeHom T M v xs (mk φ) = φ.Realize v xs := rfl

/-- Every nonempty model $M \models T$ and valuation pair $(v, x)$ induces a two-valued Boolean
homomorphism $\mathbf{B}_n(T, \alpha) \to \mathrm{Bool}$ evaluating $[\varphi]_T$ to the classical
truth value of $\mathbf{M} \models \varphi[v, x]$. -/
noncomputable def evalBoolHom (T : L.Theory) {α : Type w} {n : ℕ} (M : Type w₁) [L.Structure M]
    [Nonempty M] [M ⊨ T] (v : α → M) (xs : Fin n → M) :
    BoundedLatticeHom (T.BoundedLindenbaum α n) Bool where
  toFun a := by classical exact decide (realizeHom T M v xs a)
  map_sup' a b := by
    classical
    by_cases ha : realizeHom T M v xs a <;> by_cases hb : realizeHom T M v xs b <;>
      simp [map_sup, ha, hb]
  map_inf' a b := by
    classical
    by_cases ha : realizeHom T M v xs a <;> by_cases hb : realizeHom T M v xs b <;>
      simp [map_inf, ha, hb]
  map_top' := by classical simp [map_top]
  map_bot' := by classical simp [map_bot]

/-- Explicit definition of `BoundedLindenbaum.evalBoolHom` via `realizeHom`. -/
theorem evalBoolHom_def (T : L.Theory) {α : Type w} {n : ℕ} (M : Type w₁) [L.Structure M]
    [Nonempty M] [M ⊨ T] (v : α → M) (xs : Fin n → M) (a : T.BoundedLindenbaum α n) :
    evalBoolHom T M v xs a =
      @decide (realizeHom T M v xs a) (Classical.propDecidable _) := rfl

/-- `evalBoolHom` evaluates `[φ]_T` to `true` iff `φ.Realize v xs` holds. -/
@[simp]
theorem evalBoolHom_mk_eq_true_iff (T : L.Theory) {α : Type w} {n : ℕ} (M : Type w₁)
    [L.Structure M] [Nonempty M] [M ⊨ T] (v : α → M) (xs : Fin n → M)
    (φ : L.BoundedFormula α n) :
    evalBoolHom T M v xs (mk φ) = true ↔ φ.Realize v xs := by
  rw [evalBoolHom_def]
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

/-- `evalBoolHom` evaluates `[φ]_T` to `false` iff `¬ φ.Realize v xs`. -/
@[simp]
theorem evalBoolHom_mk_eq_false_iff (T : L.Theory) {α : Type w} {n : ℕ} (M : Type w₁)
    [L.Structure M] [Nonempty M] [M ⊨ T] (v : α → M) (xs : Fin n → M)
    (φ : L.BoundedFormula α n) :
    evalBoolHom T M v xs (mk φ) = false ↔ ¬ φ.Realize v xs := by
  rw [evalBoolHom_def]
  exact @decide_eq_false_iff_not _ (Classical.propDecidable _)

end Functoriality

end BoundedLindenbaum

namespace Lindenbaum

section FormulaRelabel

variable {L : Language.{u, v}} {T : L.Theory}

private theorem realize_formula_relabel {M : Type*} [L.Structure M] {α : Type w₁} {β : Type w₂}
    (g : α → β) (φ : L.Formula α) (v : β → M) :
    (Formula.relabel g φ).Realize v ↔ φ.Realize (v ∘ g) := by
  dsimp only [Formula.Realize, Formula.relabel]
  rw [BoundedFormula.realize_relabel]
  exact iff_of_eq (congr (congr rfl rfl) (Subsingleton.elim _ _))

/-- Every map $g : \alpha \to \beta$ of free-variable index sets induces a Boolean homomorphism
$\mathbf{B}(T, \alpha) \to \mathbf{B}(T, \beta)$ sending $[\varphi]_T \mapsto [g_*(\varphi)]_T$. -/
def relabel {α : Type w₁} {β : Type w₂} (g : α → β) :
    BoundedLatticeHom (T.Lindenbaum α) (T.Lindenbaum β) where
  toFun := Quotient.map (Formula.relabel g) fun φ ψ (h : _ ⇔[T] _) M v xs ↦ by
    have hxs : xs = default := Subsingleton.elim _ _
    subst hxs
    rw [BoundedFormula.realize_iff]
    change (Formula.relabel g φ).Realize v ↔ (Formula.relabel g ψ).Realize v
    rw [realize_formula_relabel, realize_formula_relabel]
    exact h.realize_iff (M := M) (v := v ∘ g)
  map_sup' := BoundedLindenbaum.ind₂ fun φ ψ ↦ BoundedLindenbaum.mk_eq_mk.2 fun _ v xs ↦ by
    have hxs : xs = default := Subsingleton.elim _ _
    subst hxs
    rw [BoundedFormula.realize_iff, BoundedFormula.realize_sup]
    change (Formula.relabel g (φ ⊔ ψ)).Realize v ↔
      (Formula.relabel g φ).Realize v ∨ (Formula.relabel g ψ).Realize v
    rw [realize_formula_relabel, realize_formula_relabel, realize_formula_relabel]
    exact BoundedFormula.realize_sup
  map_inf' := BoundedLindenbaum.ind₂ fun φ ψ ↦ BoundedLindenbaum.mk_eq_mk.2 fun _ v xs ↦ by
    have hxs : xs = default := Subsingleton.elim _ _
    subst hxs
    rw [BoundedFormula.realize_iff, BoundedFormula.realize_inf]
    change (Formula.relabel g (φ ⊓ ψ)).Realize v ↔
      (Formula.relabel g φ).Realize v ∧ (Formula.relabel g ψ).Realize v
    rw [realize_formula_relabel, realize_formula_relabel, realize_formula_relabel]
    exact BoundedFormula.realize_inf
  map_top' := BoundedLindenbaum.mk_eq_mk.2 fun _ v xs ↦ by
    have hxs : xs = default := Subsingleton.elim _ _
    subst hxs
    rw [BoundedFormula.realize_iff, BoundedFormula.realize_top]
    change (Formula.relabel g ⊤).Realize v ↔ True
    rw [realize_formula_relabel]; exact BoundedFormula.realize_top
  map_bot' := BoundedLindenbaum.mk_eq_mk.2 fun _ v xs ↦ by
    have hxs : xs = default := Subsingleton.elim _ _
    subst hxs
    rw [BoundedFormula.realize_iff, BoundedFormula.realize_bot]
    change (Formula.relabel g ⊥).Realize v ↔ False
    rw [realize_formula_relabel]; exact BoundedFormula.realize_bot

/-- `Lindenbaum.relabel g` sends `[φ]_T` to `[Formula.relabel g φ]_T`. -/
@[simp, grind =]
theorem relabel_mk {α : Type w₁} {β : Type w₂} (g : α → β) (φ : L.Formula α) :
    relabel g (BoundedLindenbaum.mk (T := T) φ) = BoundedLindenbaum.mk (Formula.relabel g φ) := rfl

/-- Commuting square characterizing `Lindenbaum.relabel` on the quotient projection. -/
theorem relabel_def {α : Type w₁} {β : Type w₂} (g : α → β) :
    (relabel (T := T) g : T.Lindenbaum α → T.Lindenbaum β) ∘ BoundedLindenbaum.mk =
      BoundedLindenbaum.mk ∘ Formula.relabel g := rfl

/-- `Lindenbaum.relabel id` is the identity lattice homomorphism. -/
@[simp]
theorem relabel_id (T : L.Theory) (α : Type w) :
    relabel (T := T) (id : α → α) = BoundedLatticeHom.id _ := by
  ext a
  refine BoundedLindenbaum.ind (fun φ ↦ BoundedLindenbaum.mk_eq_mk.2 fun _ v xs ↦ ?_) a
  have hxs : xs = default := Subsingleton.elim _ _
  subst hxs
  rw [BoundedFormula.realize_iff]; exact realize_formula_relabel id φ v

/-- `Lindenbaum.relabel` respects function composition. -/
@[simp]
theorem relabel_comp {α : Type w₁} {β : Type w₂} {γ : Type w₃} (f : β → γ) (g : α → β) :
    (relabel (T := T) f).comp (relabel g) = relabel (f ∘ g) := by
  ext a
  refine BoundedLindenbaum.ind (fun φ ↦ BoundedLindenbaum.mk_eq_mk.2 fun _ v xs ↦ ?_) a
  have hxs : xs = default := Subsingleton.elim _ _
  subst hxs
  rw [BoundedFormula.realize_iff]
  change (Formula.relabel f (Formula.relabel g φ)).Realize v ↔
    (Formula.relabel (f ∘ g) φ).Realize v
  rw [realize_formula_relabel, realize_formula_relabel, realize_formula_relabel,
    Function.comp_assoc]

/-- Specialization of `BoundedLindenbaum.relabelEquiv` to the formula Lindenbaum–Tarski algebra
$\mathbf{B}(T, \alpha)$ ($n = 0$). -/
abbrev relabelOrderIso {α : Type w₁} {β : Type w₂} (e : α ≃ β) :
    T.Lindenbaum α ≃o T.Lindenbaum β :=
  BoundedLindenbaum.relabelEquiv e 0

/-- For a bijection $e : \alpha \simeq \beta$, `relabelOrderIso e` agrees pointwise with
`Lindenbaum.relabel e`. -/
theorem coe_relabelOrderIso_eq_relabel {α : Type w₁} {β : Type w₂} (e : α ≃ β) :
    (relabelOrderIso (T := T) e : T.Lindenbaum α → T.Lindenbaum β) = relabel e := by
  funext a
  refine BoundedLindenbaum.ind (fun φ ↦ BoundedLindenbaum.mk_eq_mk.2 fun _ v xs ↦ ?_) a
  have hxs : xs = default := Subsingleton.elim _ _
  subst hxs
  rw [BoundedFormula.realize_iff, BoundedFormula.realize_relabelEquiv]
  exact (realize_formula_relabel e φ v).symm

end FormulaRelabel

end Lindenbaum

end Theory

end FirstOrder.Language
