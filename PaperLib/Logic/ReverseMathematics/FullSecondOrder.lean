module

public import PaperLib.Logic.ReverseMathematics.ArithmeticalFormula

/-!
# Full Second-Order Arithmetic $\mathsf{Z}_2$ and the Suslin Hierarchy $(\mathcal{S}_k^2)$

This module extends first-order arithmetical formulas `ArithFormula` with second-order set
quantifiers (`FullArithFormula`), defines Tarskian satisfaction over $\omega$-models
$\mathcal{M} \subseteq \mathcal{P}(\mathbb{N})$, proves the Tarski–Vaught elementary-submodel
criterion and Gödel-coding countability, defines $\mathsf{Z}_2$ $\omega$-models (`IsZ2Model`),
and formalizes the inductive analytical Suslin hierarchy `SuslinPredK`, `IsSuslinFunctionalK`,
`suslinFunctionalK`, and the type-3 jump combinator `suslinStep`.

## Main declarations

- `FullArithFormula`, `FullArithFormula.Holds`, `FullArithFormula.comprehensionSet`,
  `FullArithFormula.encode`, `FullArithFormula.decode`, `FullArithFormula.encode_injective`,
  `FullArithFormula.instCountable`, `FullArithFormula.holds_iff_univ_of_tarskiVaught`.
- `ArithFormula.toFullArith`, `ArithFormula.holds_toFullArith_iff`, `IsZ2Model`,
  `IsZ2Model.isACA0Model`, `isZ2Model_univ`, `not_isZ2Model_empty`.
- `SuslinPredK`, `IsSuslinFunctionalK`, `isSuslinFunctionalK_one_iff`, `suslinFunctionalK`,
  `isSuslinFunctionalK_suslinFunctionalK`, `suslinStep`,
  `IsKleeneExists3.isSuslinFunctionalK_suslinStep`.
-/

@[expose] public section

section FullSecondOrderArithmetic

/-- Full second-order arithmetic formulas in $m$ free number variables and $k$ free set variables,
extending `ArithFormula` with universal and existential second-order set quantifiers. -/
inductive FullArithFormula : ℕ → ℕ → Type
  /-- Propositional falsity $\bot$. -/
  | bot {m k : ℕ} : FullArithFormula m k
  /-- Equality $t_1 = t_2$ of number terms. -/
  | eq {m k : ℕ} (t₁ t₂ : ArithTerm m) : FullArithFormula m k
  /-- Membership $t \in Y_i$ in the $i$-th set variable ($i < k$). -/
  | mem {m k : ℕ} (i : Fin k) (t : ArithTerm m) : FullArithFormula m k
  /-- Propositional negation $\neg \varphi$. -/
  | not {m k : ℕ} (φ : FullArithFormula m k) : FullArithFormula m k
  /-- Conjunction $\varphi \land \psi$. -/
  | and {m k : ℕ} (φ ψ : FullArithFormula m k) : FullArithFormula m k
  /-- Disjunction $\varphi \lor \psi$. -/
  | or {m k : ℕ} (φ ψ : FullArithFormula m k) : FullArithFormula m k
  /-- Implication $\varphi \to \psi$. -/
  | imp {m k : ℕ} (φ ψ : FullArithFormula m k) : FullArithFormula m k
  /-- Universal number quantification $\forall x \in \mathbb{N}$ binding variable $0$. -/
  | all {m k : ℕ} (φ : FullArithFormula (m + 1) k) : FullArithFormula m k
  /-- Existential number quantification $\exists x \in \mathbb{N}$ binding variable $0$. -/
  | ex {m k : ℕ} (φ : FullArithFormula (m + 1) k) : FullArithFormula m k
  /-- Universal set quantification $\forall X \in \mathcal{M}$ binding set variable $0$. -/
  | allSet {m k : ℕ} (φ : FullArithFormula m (k + 1)) : FullArithFormula m k
  /-- Existential set quantification $\exists X \in \mathcal{M}$ binding set variable $0$. -/
  | exSet {m k : ℕ} (φ : FullArithFormula m (k + 1)) : FullArithFormula m k
  deriving DecidableEq

namespace FullArithFormula

/-- Default full second-order formula `bot`. -/
instance instInhabited (m k : ℕ) : Inhabited (FullArithFormula m k) := ⟨.bot⟩

/-- `FullArithFormula m k` is nontrivial, witnessed by `bot` and `not bot`. -/
instance instNontrivial (m k : ℕ) : Nontrivial (FullArithFormula m k) :=
  ⟨⟨.bot, .not .bot, fun h ↦ by nomatch h⟩⟩

/-- Tarskian satisfaction $(\mathbb{N}, \mathcal{M}) \vDash \varphi[v, Y]$ in an $\omega$-model
$\mathcal{M} \subseteq \mathcal{P}(\mathbb{N})$. -/
def Holds (ℳ : Set (Set ℕ)) :
    {m k : ℕ} → FullArithFormula m k → (Fin m → ℕ) → (Fin k → Set ℕ) → Prop
  | _, _, .bot, _, _ => False
  | _, _, .eq t₁ t₂, v, _ => t₁.eval v = t₂.eval v
  | _, _, .mem i t, v, Y => t.eval v ∈ Y i
  | _, _, .not φ, v, Y => ¬ φ.Holds ℳ v Y
  | _, _, .and φ ψ, v, Y => φ.Holds ℳ v Y ∧ ψ.Holds ℳ v Y
  | _, _, .or φ ψ, v, Y => φ.Holds ℳ v Y ∨ ψ.Holds ℳ v Y
  | _, _, .imp φ ψ, v, Y => φ.Holds ℳ v Y → ψ.Holds ℳ v Y
  | _, _, .all φ, v, Y => ∀ x : ℕ, φ.Holds ℳ (Fin.cons x v) Y
  | _, _, .ex φ, v, Y => ∃ x : ℕ, φ.Holds ℳ (Fin.cons x v) Y
  | _, _, .allSet φ, v, Y => ∀ X ∈ ℳ, φ.Holds ℳ v (Fin.cons X Y)
  | _, _, .exSet φ, v, Y => ∃ X ∈ ℳ, φ.Holds ℳ v (Fin.cons X Y)

section HoldsSimp
variable (ℳ : Set (Set ℕ)) {m k : ℕ} (φ ψ : FullArithFormula m k)
  (t₁ t₂ : ArithTerm m) (v : Fin m → ℕ) (Y : Fin k → Set ℕ)

/-- Satisfaction of `bot` is `False`. -/
@[simp, grind =] theorem holds_bot : (bot : FullArithFormula m k).Holds ℳ v Y ↔ False := Iff.rfl

/-- Satisfaction of `eq t₁ t₂` is `t₁.eval v = t₂.eval v`. -/
@[simp, grind =] theorem holds_eq : (eq t₁ t₂).Holds ℳ v Y ↔ t₁.eval v = t₂.eval v := Iff.rfl

/-- Satisfaction of `mem i t` is `t.eval v ∈ Y i`. -/
@[simp, grind =] theorem holds_mem (i : Fin k) (t : ArithTerm m) :
    (mem i t).Holds ℳ v Y ↔ t.eval v ∈ Y i := Iff.rfl

/-- Satisfaction of `φ.not` is `¬ φ.Holds ℳ v Y`. -/
@[simp, grind =] theorem holds_not : φ.not.Holds ℳ v Y ↔ ¬ φ.Holds ℳ v Y := Iff.rfl

/-- Satisfaction of `and φ ψ` is `φ.Holds ℳ v Y ∧ ψ.Holds ℳ v Y`. -/
@[simp, grind =] theorem holds_and :
    (and φ ψ).Holds ℳ v Y ↔ φ.Holds ℳ v Y ∧ ψ.Holds ℳ v Y := Iff.rfl

/-- Satisfaction of `or φ ψ` is `φ.Holds ℳ v Y ∨ ψ.Holds ℳ v Y`. -/
@[simp, grind =] theorem holds_or :
    (or φ ψ).Holds ℳ v Y ↔ φ.Holds ℳ v Y ∨ ψ.Holds ℳ v Y := Iff.rfl

/-- Satisfaction of `imp φ ψ` is `φ.Holds ℳ v Y → ψ.Holds ℳ v Y`. -/
@[simp, grind =] theorem holds_imp :
    (imp φ ψ).Holds ℳ v Y ↔ (φ.Holds ℳ v Y → ψ.Holds ℳ v Y) := Iff.rfl

/-- Satisfaction of `χ.all` universally quantifies over `ℕ` in variable $0$. -/
@[simp, grind =] theorem holds_all (χ : FullArithFormula (m + 1) k) :
    χ.all.Holds ℳ v Y ↔ ∀ x : ℕ, χ.Holds ℳ (Fin.cons x v) Y := Iff.rfl

/-- Satisfaction of `χ.ex` existentially quantifies over `ℕ` in variable $0$. -/
@[simp, grind =] theorem holds_ex (χ : FullArithFormula (m + 1) k) :
    χ.ex.Holds ℳ v Y ↔ ∃ x : ℕ, χ.Holds ℳ (Fin.cons x v) Y := Iff.rfl

/-- Satisfaction of `χ.allSet` universally quantifies over `X ∈ ℳ` in set variable $0$. -/
@[simp, grind =] theorem holds_allSet (χ : FullArithFormula m (k + 1)) :
    χ.allSet.Holds ℳ v Y ↔ ∀ X ∈ ℳ, χ.Holds ℳ v (Fin.cons X Y) := Iff.rfl

/-- Satisfaction of `χ.exSet` existentially quantifies over `X ∈ ℳ` in set variable $0$. -/
@[simp, grind =] theorem holds_exSet (χ : FullArithFormula m (k + 1)) :
    χ.exSet.Holds ℳ v Y ↔ ∃ X ∈ ℳ, χ.Holds ℳ v (Fin.cons X Y) := Iff.rfl

end HoldsSimp

/-- Comprehension set $\{n \in \mathbb{N} \mid (\mathbb{N}, \mathcal{M}) \vDash \varphi[n, Y]\}$. -/
def comprehensionSet (ℳ : Set (Set ℕ)) {k : ℕ} (φ : FullArithFormula 1 k)
    (Y : Fin k → Set ℕ) : Set ℕ :=
  {n : ℕ | φ.Holds ℳ ![n] Y}

/-- Definitional unfolding of `FullArithFormula.comprehensionSet`. -/
theorem comprehensionSet_def (ℳ : Set (Set ℕ)) {k : ℕ} (φ : FullArithFormula 1 k)
    (Y : Fin k → Set ℕ) : φ.comprehensionSet ℳ Y = {n : ℕ | φ.Holds ℳ ![n] Y} := rfl

/-- Membership characterization of `φ.comprehensionSet ℳ Y`. -/
@[simp, grind =] theorem mem_comprehensionSet_iff (ℳ : Set (Set ℕ)) {k : ℕ}
    (φ : FullArithFormula 1 k) (Y : Fin k → Set ℕ) (n : ℕ) :
    n ∈ φ.comprehensionSet ℳ Y ↔ φ.Holds ℳ ![n] Y := Iff.rfl

/-- Explicit Gödel numbering of `FullArithFormula m k` into $\mathbb{N}$. -/
def encode {m k : ℕ} : FullArithFormula m k → ℕ
  | .bot => Nat.pair 0 0 + 1
  | .eq t₁ t₂ => Nat.pair 1 (Nat.pair t₁.encode t₂.encode) + 1
  | .mem i t => Nat.pair 2 (Nat.pair i.val t.encode) + 1
  | .not φ => Nat.pair 3 φ.encode + 1
  | .and φ ψ => Nat.pair 4 (Nat.pair φ.encode ψ.encode) + 1
  | .or φ ψ => Nat.pair 5 (Nat.pair φ.encode ψ.encode) + 1
  | .imp φ ψ => Nat.pair 6 (Nat.pair φ.encode ψ.encode) + 1
  | .all φ => Nat.pair 7 φ.encode + 1
  | .ex φ => Nat.pair 8 φ.encode + 1
  | .allSet φ => Nat.pair 9 φ.encode + 1
  | .exSet φ => Nat.pair 10 φ.encode + 1

/-- Partial inverse decoding of Gödel codes into `Option (FullArithFormula m k)`. -/
def decode (m k c : ℕ) : Option (FullArithFormula m k) :=
  match c with
  | 0 => none
  | n + 1 =>
    match n.unpair.1 with
    | 0 => some .bot
    | 1 => (ArithTerm.decode m n.unpair.2.unpair.1).bind
            ((ArithTerm.decode m n.unpair.2.unpair.2).map ∘ .eq)
    | 2 => if h : n.unpair.2.unpair.1 < k then
            (ArithTerm.decode m n.unpair.2.unpair.2).map (.mem ⟨n.unpair.2.unpair.1, h⟩)
          else none
    | 3 => (decode m k n.unpair.2).map .not
    | 4 => (decode m k n.unpair.2.unpair.1).bind ((decode m k n.unpair.2.unpair.2).map ∘ .and)
    | 5 => (decode m k n.unpair.2.unpair.1).bind ((decode m k n.unpair.2.unpair.2).map ∘ .or)
    | 6 => (decode m k n.unpair.2.unpair.1).bind ((decode m k n.unpair.2.unpair.2).map ∘ .imp)
    | 7 => (decode (m + 1) k n.unpair.2).map .all
    | 8 => (decode (m + 1) k n.unpair.2).map .ex
    | 9 => (decode m (k + 1) n.unpair.2).map .allSet
    | 10 => (decode m (k + 1) n.unpair.2).map .exSet
    | _ => none
termination_by c
decreasing_by
  all_goals
    first
    | exact Nat.lt_succ_of_le (Nat.unpair_right_le _)
    | exact lt_of_le_of_lt (Nat.unpair_left_le _) (Nat.lt_succ_of_le (Nat.unpair_right_le _))
    | exact lt_of_le_of_lt (Nat.unpair_right_le _) (Nat.lt_succ_of_le (Nat.unpair_right_le _))

/-- Decoding the Gödel code of $\varphi \in \mathrm{FullArithFormula}\;m\;k$ recovers `some φ`. -/
@[simp, grind =] theorem decode_encode {m k : ℕ} (φ : FullArithFormula m k) :
    decode m k φ.encode = some φ := by induction φ <;> simp [encode, decode, *]

/-- Gödel coding `FullArithFormula.encode` is injective for all $m, k \in \mathbb{N}$. -/
theorem encode_injective {m k : ℕ} :
    Function.Injective (FullArithFormula.encode (m := m) (k := k)) :=
  fun φ₁ φ₂ h ↦ Option.some.inj (by rw [← decode_encode φ₁, ← decode_encode φ₂, h])

/-- Countability of `FullArithFormula m k` via `FullArithFormula.encode`. -/
instance instCountable (m k : ℕ) : Countable (FullArithFormula m k) := encode_injective.countable

/-- **Tarski–Vaught elementary-submodel test** for `FullArithFormula`: if every formula satisfiable
over `Set.univ` with parameters in $\mathcal{M}$ already has a witness in $\mathcal{M}$, then
satisfaction in $\mathcal{M}$ agrees with satisfaction in `Set.univ` on all parameters in
$\mathcal{M}$. -/
theorem holds_iff_univ_of_tarskiVaught {ℳ : Set (Set ℕ)}
    (hTV : ∀ {m k : ℕ} (φ : FullArithFormula m (k + 1)) (v : Fin m → ℕ) (Y : Fin k → Set ℕ),
      (∀ i, Y i ∈ ℳ) → (∃ X : Set ℕ, φ.Holds Set.univ v (Fin.cons X Y)) →
      ∃ X ∈ ℳ, φ.Holds Set.univ v (Fin.cons X Y))
    {m k : ℕ} (φ : FullArithFormula m k) (v : Fin m → ℕ) {Y : Fin k → Set ℕ}
    (hY : ∀ i, Y i ∈ ℳ) :
    φ.Holds ℳ v Y ↔ φ.Holds Set.univ v Y := by
  induction φ with
  | bot | eq _ _ | mem _ _ => exact Iff.rfl
  | not _ ih => exact not_congr (ih v hY)
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ v hY) (ih₂ v hY)
  | or _ _ ih₁ ih₂ => exact or_congr (ih₁ v hY) (ih₂ v hY)
  | imp _ _ ih₁ ih₂ => exact imp_congr (ih₁ v hY) (ih₂ v hY)
  | all _ ih => exact forall_congr' fun x ↦ ih (Fin.cons x v) hY
  | ex _ ih => exact exists_congr fun x ↦ ih (Fin.cons x v) hY
  | exSet ψ ih =>
    constructor
    · rintro ⟨X, hXM, hψ⟩
      exact ⟨X, Set.mem_univ _, (ih v (Fin.cases hXM hY)).mp hψ⟩
    · rintro ⟨X, _, hψ⟩
      obtain ⟨X', hX'M, hψ'⟩ := hTV ψ v Y hY ⟨X, hψ⟩
      exact ⟨X', hX'M, (ih v (Fin.cases hX'M hY)).mpr hψ'⟩
  | allSet ψ ih =>
    constructor
    · intro hM X _
      by_contra hnot
      obtain ⟨X', hX'M, hnot'⟩ := hTV ψ.not v Y hY ⟨X, hnot⟩
      exact hnot' ((ih v (Fin.cases hX'M hY)).mp (hM X' hX'M))
    · intro hU X hXM
      exact (ih v (Fin.cases hXM hY)).mpr (hU X (Set.mem_univ _))

end FullArithFormula

/-- Embeds a first-order arithmetical formula `ArithFormula m k` into `FullArithFormula m k`. -/
def ArithFormula.toFullArith {m k : ℕ} : ArithFormula m k → FullArithFormula m k
  | .bot => .bot
  | .eq t₁ t₂ => .eq t₁ t₂
  | .mem i t => .mem i t
  | .not φ => .not φ.toFullArith
  | .and φ ψ => .and φ.toFullArith ψ.toFullArith
  | .or φ ψ => .or φ.toFullArith ψ.toFullArith
  | .imp φ ψ => .imp φ.toFullArith ψ.toFullArith
  | .all φ => .all φ.toFullArith
  | .ex φ => .ex φ.toFullArith

/-- Arithmetical formulas are absolute: satisfaction of `φ.toFullArith` in any $\mathcal{M}$
coincides with `ArithFormula.Holds`. -/
@[simp, grind =] theorem ArithFormula.holds_toFullArith_iff (ℳ : Set (Set ℕ)) {m k : ℕ}
    (φ : ArithFormula m k) (v : Fin m → ℕ) (Y : Fin k → Set ℕ) :
    φ.toFullArith.Holds ℳ v Y ↔ φ.Holds v Y := by
  induction φ with
  | bot | eq _ _ | mem _ _ => exact Iff.rfl
  | not _ ih => exact not_congr (ih v Y)
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ v Y) (ih₂ v Y)
  | or _ _ ih₁ ih₂ => exact or_congr (ih₁ v Y) (ih₂ v Y)
  | imp _ _ ih₁ ih₂ => exact imp_congr (ih₁ v Y) (ih₂ v Y)
  | all _ ih => exact forall_congr' fun x ↦ ih (Fin.cons x v) Y
  | ex _ ih => exact exists_congr fun x ↦ ih (Fin.cons x v) Y

/-- $\mathcal{M} \subseteq \mathcal{P}(\mathbb{N})$ is a model of full second-order arithmetic
$\mathsf{Z}_2$ if $\emptyset \in \mathcal{M}$ and $\mathcal{M}$ is closed under full second-order
comprehension `FullArithFormula.comprehensionSet`. -/
def IsZ2Model (ℳ : Set (Set ℕ)) : Prop :=
  ∅ ∈ ℳ ∧ ∀ {k : ℕ} (φ : FullArithFormula 1 k) (Y : Fin k → Set ℕ),
    (∀ i, Y i ∈ ℳ) → φ.comprehensionSet ℳ Y ∈ ℳ

/-- Equivalence characterization of `IsZ2Model`. -/
@[simp, grind =] theorem isZ2Model_iff {ℳ : Set (Set ℕ)} :
    IsZ2Model ℳ ↔ ∅ ∈ ℳ ∧ ∀ {k : ℕ} (φ : FullArithFormula 1 k) (Y : Fin k → Set ℕ),
      (∀ i, Y i ∈ ℳ) → φ.comprehensionSet ℳ Y ∈ ℳ := Iff.rfl

/-- Every $\mathsf{Z}_2$ $\omega$-model is an $\mathsf{ACA}_0$ $\omega$-model. -/
theorem IsZ2Model.isACA0Model {ℳ : Set (Set ℕ)} (hZ : IsZ2Model ℳ) : IsACA0Model ℳ := by
  refine ⟨hZ.1, fun φ Y hY ↦ ?_⟩
  have heq : φ.comprehensionSet Y = φ.toFullArith.comprehensionSet ℳ Y :=
    Set.ext fun n ↦ (ArithFormula.holds_toFullArith_iff ℳ φ ![n] Y).symm
  exact heq ▸ hZ.2 φ.toFullArith Y hY

/-- The full power set $\mathcal{P}(\mathbb{N}) = \mathrm{Set.univ}$ satisfies $\mathsf{Z}_2$. -/
theorem isZ2Model_univ : IsZ2Model Set.univ := ⟨Set.mem_univ ∅, fun _ _ _ ↦ Set.mem_univ _⟩

/-- The empty collection $\emptyset \subseteq \mathcal{P}(\mathbb{N})$ fails $\mathsf{Z}_2$. -/
theorem not_isZ2Model_empty : ¬ IsZ2Model ∅ := fun h ↦ h.1

end FullSecondOrderArithmetic

section AnalyticalSuslinHierarchy

/-- Inductive $\Sigma_k^1$ analytical normal-form predicate relativized to a sequence carrier
$S \subseteq \mathbb{N}^{\mathbb{N}}$, with level $k = 1$ matching the Suslin predicate
$\exists g \in S,\; \forall n,\; f(\overline{g}n) = 0$. -/
def SuslinPredK (S : Set (ℕ → ℕ)) : ℕ → (ℕ → ℕ) → Prop
  | 0, f => ∀ n : ℕ, f n = 0
  | 1, f => ∃ g ∈ S, ∀ n : ℕ, f (encodeNatPrefix g n) = 0
  | k + 2, f =>
      ∃ g ∈ S, ¬ SuslinPredK S (k + 1) (fun c ↦ f (Nat.pair (encodeNatPrefix g c) c))

/-- Level-$1$ `SuslinPredK` over `Set.univ` coincides with the standard Suslin predicate. -/
@[simp, grind =] theorem suslinPredK_one_univ (f : ℕ → ℕ) :
    SuslinPredK Set.univ 1 f ↔ ∃ g : ℕ → ℕ, ∀ n : ℕ, f (encodeNatPrefix g n) = 0 := by
  simp [SuslinPredK]

/-- A type-2 functional $F : (\mathbb{N} \to \mathbb{N}) \to \mathbb{N}$ realizes the level-$k$
analytical comprehension functional $(\mathcal{S}_k^2)$ over full Baire space if $F(f) \le 1$ and
$F(f) = 0 \iff \mathrm{SuslinPredK}\;\mathrm{univ}\;k\;f$ for all $f$. -/
def IsSuslinFunctionalK (k : ℕ) (F : (ℕ → ℕ) → ℕ) : Prop :=
  (∀ f : ℕ → ℕ, F f ≤ 1) ∧ ∀ f : ℕ → ℕ, (F f = 0 ↔ SuslinPredK Set.univ k f)

/-- Equivalence characterization of `IsSuslinFunctionalK`. -/
@[simp, grind =] theorem isSuslinFunctionalK_iff {k : ℕ} {F : (ℕ → ℕ) → ℕ} :
    IsSuslinFunctionalK k F ↔
      (∀ f : ℕ → ℕ, F f ≤ 1) ∧ ∀ f : ℕ → ℕ, (F f = 0 ↔ SuslinPredK Set.univ k f) := Iff.rfl

/-- At level $k = 1$, `IsSuslinFunctionalK 1` coincides with `IsSuslinFunctional`. -/
theorem isSuslinFunctionalK_one_iff {F : (ℕ → ℕ) → ℕ} :
    IsSuslinFunctionalK 1 F ↔ IsSuslinFunctional F := by
  simp [IsSuslinFunctionalK, IsSuslinFunctional]

/-- Canonical classical witness for the level-$k$ Suslin functional $(\mathcal{S}_k^2)$. -/
noncomputable def suslinFunctionalK (k : ℕ) (f : ℕ → ℕ) : ℕ := by
  classical exact if SuslinPredK Set.univ k f then 0 else 1

/-- `suslinFunctionalK k` satisfies `IsSuslinFunctionalK k` for every $k \in \mathbb{N}$. -/
theorem isSuslinFunctionalK_suslinFunctionalK (k : ℕ) :
    IsSuslinFunctionalK k (suslinFunctionalK k) := by
  refine ⟨fun f ↦ ?_, fun f ↦ ?_⟩
  · unfold suslinFunctionalK; split_ifs <;> omega
  · unfold suslinFunctionalK; split_ifs with h <;> simp [h]

/-- Inductive jump combinator lifting a level-$k$ Suslin functional $F$ to level $k + 1$ using a
type-3 quantifier $E_3$. -/
def suslinStep (E₃ : ((ℕ → ℕ) → ℕ) → ℕ) (F : (ℕ → ℕ) → ℕ) (f : ℕ → ℕ) : ℕ :=
  E₃ (fun g ↦ 1 - F (fun c ↦ f (Nat.pair (encodeNatPrefix g c) c)))

/-- Definitional unfolding of `suslinStep`. -/
theorem suslinStep_def (E₃ : ((ℕ → ℕ) → ℕ) → ℕ) (F : (ℕ → ℕ) → ℕ) (f : ℕ → ℕ) :
    suslinStep E₃ F f = E₃ (fun g ↦ 1 - F (fun c ↦ f (Nat.pair (encodeNatPrefix g c) c))) := rfl

/-- Applying `suslinStep` with an `IsKleeneExists3` witness lifts `IsSuslinFunctionalK k` to
`IsSuslinFunctionalK (k + 1)` for every $k \ge 1$. -/
theorem IsKleeneExists3.isSuslinFunctionalK_suslinStep {E₃ : ((ℕ → ℕ) → ℕ) → ℕ}
    (hE₃ : IsKleeneExists3 E₃) {k : ℕ} (hk : 1 ≤ k) {F : (ℕ → ℕ) → ℕ}
    (hF : IsSuslinFunctionalK k F) :
    IsSuslinFunctionalK (k + 1) (suslinStep E₃ F) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  refine ⟨fun f ↦ hE₃.apply_le_one _, fun f ↦ ?_⟩
  rw [suslinStep_def, hE₃.apply_eq_zero_iff]
  simp only [SuslinPredK, Set.mem_univ, true_and]
  refine exists_congr fun g ↦ ?_
  have hle := hF.1 (fun c ↦ f (Nat.pair (encodeNatPrefix g c) c))
  have h0 := hF.2 (fun c ↦ f (Nat.pair (encodeNatPrefix g c) c))
  rw [← h0]; omega

end AnalyticalSuslinHierarchy
