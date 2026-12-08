module

public import PaperLib.Computability.Complexity.CookLevin.Reduction
public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.NotAllEqualSAT.Defs
public import PaperLib.Computability.Complexity.PolynomialTime.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.Composition
public import PaperLib.Computability.Complexity.ThreeSAT

import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

/-!
# Promise Complexity Classes, Relational Structures, and Finite Instance Encodings

Foundational definitions and structural theorems (proved under standard Lean axioms) for
promise-problem complexity classes ($\mathrm{P}$, polynomial-time promise reductions, and
$\mathrm{NP}$-hardness), single-relation structures and homomorphisms, and canonical finite
relational instances equipped with prefix-free unary bit-string encodings and polynomial-time
coordinate extractors and decoders.

## Main declarations

- **Promise-problem complexity**: `Computability.PromiseInP`,
  `Computability.PolyTimePromiseReducible`, `PaperLib.Complexity.PromiseCSP.IsPromiseNPHard`,
  `Computability.promiseInP_compl_iff_inP`, `Computability.polyTimePromiseReducible_compl_iff`,
  `Computability.isPromiseNPHard_compl_iff_isNPHard`,
  `PaperLib.Complexity.PromiseCSP.IsPromiseNPHard.of_same_reducible`,
  `PaperLib.Complexity.PromiseCSP.IsPromiseNPHard.of_retract_reducible`,
  `PaperLib.Complexity.PromiseCSP.IsPromiseNPHard.of_threeSAT_reducible`,
  `Computability.inP_of_isPromiseNPHard_of_promiseInP`,
  `Computability.not_isPromiseNPHard_empty_no`.
- **Single-relation structures & homomorphisms**: `Computability.RelStruct`,
  `Computability.IsRelHom`, `Computability.HasRelHom`, `Computability.IsRelHom.id`,
  `Computability.IsRelHom.comp`, `Computability.HasRelHom.refl`, `Computability.HasRelHom.trans`.
- **Canonical finite instances & encodings**: `Computability.FinRelInstance`,
  `Computability.FinRelInstance.toRelStruct`, `Computability.encodeFinRelInstance`,
  `Computability.decodeFinRelInstance`, `Computability.decodeFinRelInstance_encodeFinRelInstance`,
  `Computability.computableInPolyTime_numVerts`, `Computability.computableInPolyTime_numTuples`,
  `Computability.computableInPolyTime_tupleCoord`,
  `Computability.numVerts_add_tuples_le_encode_length`,
  `Computability.computableInPolyTime_decodeFinRelInstance`.
-/

public section

namespace Computability

/-! ### Section 1: Promise-Problem Complexity Classes and Reductions -/

/-- A promise problem `(yes, no)` over `α` is solvable in deterministic polynomial time (`P`)
relative to encoding `ea` if a polynomial-time Boolean algorithm accepts every `x ∈ yes` and
rejects every `x ∈ no`. -/
def PromiseInP {α αΓ : Type} (ea : α → List αΓ) (yes no : Set α) : Prop :=
  ∃ d : α → Bool, ComputableInPolyTime ea encodeBool d ∧
    (∀ x ∈ yes, d x = true) ∧ (∀ x ∈ no, d x = false)

lemma promiseInP_def {α αΓ : Type} (ea : α → List αΓ) (yes no : Set α) :
    PromiseInP ea yes no =
      (∃ d : α → Bool, ComputableInPolyTime ea encodeBool d ∧
        (∀ x ∈ yes, d x = true) ∧ (∀ x ∈ no, d x = false)) := by rfl

@[simp, grind =]
lemma promiseInP_iff {α αΓ : Type} {ea : α → List αΓ} {yes no : Set α} :
    PromiseInP ea yes no ↔
      ∃ d : α → Bool, ComputableInPolyTime ea encodeBool d ∧
        (∀ x ∈ yes, d x = true) ∧ (∀ x ∈ no, d x = false) := Iff.rfl

/-- For a total decision language (`no = yesᶜ`), `PromiseInP ea yes yesᶜ` coincides with
`Computability.InP ea yes`. -/
theorem promiseInP_compl_iff_inP {α αΓ : Type} (ea : α → List αΓ) (yes : Set α) :
    PromiseInP ea yes yesᶜ ↔ InP ea yes := by
  rw [promiseInP_iff, inP_iff]
  constructor
  · rintro ⟨d, hd, hyes, hno⟩
    refine ⟨d, fun x ↦ ⟨fun hx ↦ hyes x hx, fun hdt ↦ ?_⟩, hd⟩
    by_contra hx
    have hdf := hno x hx
    rw [hdt] at hdf
    cases hdf
  · rintro ⟨d, hiff, hd⟩
    exact ⟨d, hd, fun x hx ↦ (hiff x).mp hx, fun x hx ↦ by
      cases hdx : d x with
      | false => rfl
      | true => exact (hx ((hiff x).mpr hdx)).elim⟩

/-- Polynomial-time many-one reducibility between promise problems `(yes₁, no₁)` and
`(yes₂, no₂)`: there exists a polynomial-time computable map sending `yes₁` into `yes₂` and
`no₁` into `no₂`. -/
def PolyTimePromiseReducible {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (yes₁ no₁ : Set α) (yes₂ no₂ : Set β) : Prop :=
  ∃ f : α → β, ComputableInPolyTime ea eb f ∧
    (∀ x ∈ yes₁, f x ∈ yes₂) ∧ (∀ x ∈ no₁, f x ∈ no₂)

lemma polyTimePromiseReducible_def {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (yes₁ no₁ : Set α) (yes₂ no₂ : Set β) :
    PolyTimePromiseReducible ea eb yes₁ no₁ yes₂ no₂ =
      (∃ f : α → β, ComputableInPolyTime ea eb f ∧
        (∀ x ∈ yes₁, f x ∈ yes₂) ∧ (∀ x ∈ no₁, f x ∈ no₂)) := by rfl

@[simp, grind =]
lemma polyTimePromiseReducible_iff {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {yes₁ no₁ : Set α} {yes₂ no₂ : Set β} :
    PolyTimePromiseReducible ea eb yes₁ no₁ yes₂ no₂ ↔
      ∃ f : α → β, ComputableInPolyTime ea eb f ∧
        (∀ x ∈ yes₁, f x ∈ yes₂) ∧ (∀ x ∈ no₁, f x ∈ no₂) := Iff.rfl

/-- For total decision languages, `PolyTimePromiseReducible ea eb L₁ L₁ᶜ L₂ L₂ᶜ` coincides with
`PolyTimeManyOneReducible ea eb L₁ L₂`. -/
theorem polyTimePromiseReducible_compl_iff {α β αΓ βΓ : Type}
    (ea : α → List αΓ) (eb : β → List βΓ) (L₁ : Set α) (L₂ : Set β) :
    PolyTimePromiseReducible ea eb L₁ L₁ᶜ L₂ L₂ᶜ ↔
      PolyTimeManyOneReducible ea eb L₁ L₂ := by
  rw [polyTimePromiseReducible_iff, polyTimeManyOneReducible_iff]
  constructor
  · rintro ⟨f, hf, hy, hn⟩
    refine ⟨f, hf, fun x ↦ ⟨fun hx ↦ hy x hx, fun hfx ↦ ?_⟩⟩
    by_contra hx
    exact hn x hx hfx
  · rintro ⟨f, hf, hiff⟩
    exact ⟨f, hf, fun x hx ↦ (hiff x).mp hx, fun x hx hfx ↦ hx ((hiff x).mpr hfx)⟩

/-- Reflexivity of `PolyTimePromiseReducible`. -/
theorem PolyTimePromiseReducible.refl {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ)
    (yes no : Set α) : PolyTimePromiseReducible ea ea yes no yes no :=
  ⟨id, computableInPolyTime_id ea, fun _ h ↦ h, fun _ h ↦ h⟩

/-- Transitivity of `PolyTimePromiseReducible`. -/
theorem PolyTimePromiseReducible.trans {α β γ αΓ βΓ γΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {yes₁ no₁ : Set α} {yes₂ no₂ : Set β} {yes₃ no₃ : Set γ}
    (h₁₂ : PolyTimePromiseReducible ea eb yes₁ no₁ yes₂ no₂)
    (h₂₃ : PolyTimePromiseReducible eb ec yes₂ no₂ yes₃ no₃) :
    PolyTimePromiseReducible ea ec yes₁ no₁ yes₃ no₃ := by
  rcases polyTimePromiseReducible_iff.mp h₁₂ with ⟨f, hf, hy₁, hn₁⟩
  rcases polyTimePromiseReducible_iff.mp h₂₃ with ⟨g, hg, hy₂, hn₂⟩
  exact polyTimePromiseReducible_iff.mpr
    ⟨g ∘ f, hf.comp hg, fun x hx ↦ hy₂ _ (hy₁ x hx), fun x hx ↦ hn₂ _ (hn₁ x hx)⟩

/-- Downward closure of `PromiseInP` under polynomial-time promise reductions. -/
theorem PromiseInP.of_reducible {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {yes₁ no₁ : Set α} {yes₂ no₂ : Set β}
    (hred : PolyTimePromiseReducible ea eb yes₁ no₁ yes₂ no₂)
    (h₂ : PromiseInP eb yes₂ no₂) : PromiseInP ea yes₁ no₁ := by
  rcases polyTimePromiseReducible_iff.mp hred with ⟨f, hf, hy, hn⟩
  rcases promiseInP_iff.mp h₂ with ⟨d, hd, hdy, hdn⟩
  exact promiseInP_iff.mpr
    ⟨d ∘ f, hf.comp hd, fun x hx ↦ hdy _ (hy x hx), fun x hx ↦ hdn _ (hn x hx)⟩

end Computability

namespace PaperLib.Complexity.PromiseCSP

open Computability

/-- A promise problem `(yes, no)` over `α` is $\mathrm{NP}$-hard relative to `ea` if every
decision language `L' ∈ InNP ea` reduces to `(yes, no)` in polynomial time. -/
def IsPromiseNPHard {α αΓ : Type} (ea : α → List αΓ) (yes no : Set α) : Prop :=
  ∀ L' : Set α, InNP ea L' → PolyTimePromiseReducible ea ea L' L'ᶜ yes no

lemma isPromiseNPHard_def {α αΓ : Type} (ea : α → List αΓ) (yes no : Set α) :
    IsPromiseNPHard ea yes no =
      (∀ L' : Set α, InNP ea L' → PolyTimePromiseReducible ea ea L' L'ᶜ yes no) := by rfl

@[simp, grind =]
lemma isPromiseNPHard_iff {α αΓ : Type} {ea : α → List αΓ} {yes no : Set α} :
    IsPromiseNPHard ea yes no ↔
      ∀ L' : Set α, InNP ea L' → PolyTimePromiseReducible ea ea L' L'ᶜ yes no := Iff.rfl

/-- Same-carrier upward transfer of `IsPromiseNPHard` under polynomial-time promise reductions. -/
theorem IsPromiseNPHard.of_same_reducible {α αΓ : Type} {ea : α → List αΓ}
    {yes₁ no₁ yes₂ no₂ : Set α}
    (h₁ : IsPromiseNPHard ea yes₁ no₁)
    (hred : PolyTimePromiseReducible ea ea yes₁ no₁ yes₂ no₂) :
    IsPromiseNPHard ea yes₂ no₂ := by
  rw [isPromiseNPHard_iff] at h₁ ⊢
  exact fun L' hL' ↦ (h₁ L' hL').trans hred

/-- Cross-carrier upward transfer of `IsPromiseNPHard` whenever `(β, eb)` embeds as a
polynomial-time retract into `(α, ea)`. -/
theorem IsPromiseNPHard.of_retract_reducible {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ}
    {yes₁ no₁ : Set α} {yes₂ no₂ : Set β}
    (h₁ : IsPromiseNPHard ea yes₁ no₁)
    (hred : PolyTimePromiseReducible ea eb yes₁ no₁ yes₂ no₂)
    (embed : β → α) (retract : α → β)
    (hembed : ComputableInPolyTime eb ea embed)
    (hretract : ComputableInPolyTime ea eb retract)
    (hret : ∀ y : β, retract (embed y) = y) :
    IsPromiseNPHard eb yes₂ no₂ := by
  rw [isPromiseNPHard_iff] at h₁ ⊢
  intro L' hL'
  have hpull_red : PolyTimeManyOneReducible ea eb (retract ⁻¹' L') L' :=
    polyTimeManyOneReducible_iff.mpr ⟨retract, hretract, fun _ ↦ Iff.rfl⟩
  have hpull_np : InNP ea (retract ⁻¹' L') := hL'.of_manyOneReducible hpull_red
  have hembed_prom : PolyTimePromiseReducible eb ea L' L'ᶜ (retract ⁻¹' L') (retract ⁻¹' L')ᶜ :=
    polyTimePromiseReducible_iff.mpr
      ⟨embed, hembed,
        fun y hy ↦ by change retract (embed y) ∈ L'; rwa [hret y],
        fun y hy hmem ↦
          hy (by have h := hmem; change retract (embed y) ∈ L' at h; rwa [hret y] at h)⟩
  exact (hembed_prom.trans (h₁ _ hpull_np)).trans hred

/-- Any promise problem `(yes, no)` admitting a polynomial-time promise reduction from
`threeSATLanguage` is $\mathrm{NP}$-hard. -/
theorem IsPromiseNPHard.of_threeSAT_reducible {β βΓ : Type} [Finite βΓ]
    {eb : β → List βΓ} {yes no : Set β}
    (hred : PolyTimePromiseReducible encodeThreeSAT eb
      threeSATLanguage threeSATLanguageᶜ yes no) :
    IsPromiseNPHard eb yes no := by
  rw [isPromiseNPHard_iff]
  intro L' hL'
  have hg_prom : PolyTimePromiseReducible eb encodeThreeSAT
      L' L'ᶜ threeSATLanguage threeSATLanguageᶜ :=
    (polyTimePromiseReducible_compl_iff eb encodeThreeSAT L' threeSATLanguage).mpr
      (polyTimeManyOneReducible_of_inNP_threeSAT hL')
  exact hg_prom.trans hred

end PaperLib.Complexity.PromiseCSP

namespace Computability

/-- For a total decision language `L`, `PaperLib.Complexity.PromiseCSP.IsPromiseNPHard ea L Lᶜ`
coincides with `Computability.IsNPHard ea L`. -/
theorem isPromiseNPHard_compl_iff_isNPHard {α αΓ : Type} (ea : α → List αΓ) (L : Set α) :
    PaperLib.Complexity.PromiseCSP.IsPromiseNPHard ea L Lᶜ ↔ IsNPHard ea L := by
  rw [PaperLib.Complexity.PromiseCSP.isPromiseNPHard_iff, isNPHard_iff]
  exact forall_congr' fun L' ↦ imp_congr_right fun _ ↦
    polyTimePromiseReducible_compl_iff ea ea L' L

/-- If `(yes, no)` is both `PaperLib.Complexity.PromiseCSP.IsPromiseNPHard ea` and
`PromiseInP ea`, then every `L' ∈ InNP ea` lies in `InP ea`. -/
theorem inP_of_isPromiseNPHard_of_promiseInP {α αΓ : Type} {ea : α → List αΓ}
    {yes no : Set α} (hhard : PaperLib.Complexity.PromiseCSP.IsPromiseNPHard ea yes no)
    (hp : PromiseInP ea yes no) {L' : Set α} (hL' : InNP ea L') : InP ea L' :=
  (promiseInP_compl_iff_inP ea L').mp
    (hp.of_reducible (PaperLib.Complexity.PromiseCSP.isPromiseNPHard_iff.mp hhard L' hL'))

/-- No promise problem `(yes, ∅)` with an empty `no`-set over a nonempty carrier `α` and finite
alphabet `αΓ` can be `PaperLib.Complexity.PromiseCSP.IsPromiseNPHard`. -/
theorem not_isPromiseNPHard_empty_no {α αΓ : Type} [Nonempty α] [Finite αΓ]
    (ea : α → List αΓ) (yes : Set α) :
    ¬ PaperLib.Complexity.PromiseCSP.IsPromiseNPHard ea yes ∅ := by
  intro hhard
  have hemp : InNP ea (∅ : Set α) := (InP.empty ea).inNP
  rcases polyTimePromiseReducible_iff.mp
      (PaperLib.Complexity.PromiseCSP.isPromiseNPHard_iff.mp hhard ∅ hemp) with ⟨f, _, _, hno⟩
  obtain ⟨x₀⟩ := ‹Nonempty α›
  exact hno x₀ (fun h ↦ h)

/-! ### Section 2: Single-Relation Structures and Homomorphisms -/

/-- A relational structure with universe `A` and a single `r`-ary relation `rel ⊆ A^r`. -/
@[ext]
structure RelStruct (A : Type*) (r : ℕ) where
  /-- The `r`-ary relation on `A`. -/
  rel : Set (Fin r → A)

/-- A map `h : A → B` is a homomorphism from `𝒜` to `ℬ` if it maps every tuple in `𝒜.rel`
componentwise into `ℬ.rel`. -/
def IsRelHom {A B : Type*} {r : ℕ} (𝒜 : RelStruct A r) (ℬ : RelStruct B r) (h : A → B) : Prop :=
  ∀ t ∈ 𝒜.rel, (fun i ↦ h (t i)) ∈ ℬ.rel

lemma isRelHom_def {A B : Type*} {r : ℕ} (𝒜 : RelStruct A r) (ℬ : RelStruct B r) (h : A → B) :
    IsRelHom 𝒜 ℬ h = (∀ t ∈ 𝒜.rel, (fun i ↦ h (t i)) ∈ ℬ.rel) := by rfl

@[simp, grind =]
lemma isRelHom_iff {A B : Type*} {r : ℕ} {𝒜 : RelStruct A r} {ℬ : RelStruct B r} {h : A → B} :
    IsRelHom 𝒜 ℬ h ↔ ∀ t ∈ 𝒜.rel, (fun i ↦ h (t i)) ∈ ℬ.rel := Iff.rfl

/-- Existence of a homomorphism `𝒜 → ℬ`. -/
def HasRelHom {A B : Type*} {r : ℕ} (𝒜 : RelStruct A r) (ℬ : RelStruct B r) : Prop :=
  ∃ h : A → B, IsRelHom 𝒜 ℬ h

lemma hasRelHom_def {A B : Type*} {r : ℕ} (𝒜 : RelStruct A r) (ℬ : RelStruct B r) :
    HasRelHom 𝒜 ℬ = ∃ h : A → B, IsRelHom 𝒜 ℬ h := by rfl

@[simp, grind =]
lemma hasRelHom_iff {A B : Type*} {r : ℕ} {𝒜 : RelStruct A r} {ℬ : RelStruct B r} :
    HasRelHom 𝒜 ℬ ↔ ∃ h : A → B, IsRelHom 𝒜 ℬ h := Iff.rfl

/-- The identity map is a relational homomorphism. -/
theorem IsRelHom.id {A : Type*} {r : ℕ} (𝒜 : RelStruct A r) : IsRelHom 𝒜 𝒜 id :=
  fun _ ht ↦ ht

/-- Relational homomorphisms compose. -/
theorem IsRelHom.comp {A B C : Type*} {r : ℕ} {𝒜 : RelStruct A r} {ℬ : RelStruct B r}
    {𝒞 : RelStruct C r} {g : B → C} {f : A → B} (hg : IsRelHom ℬ 𝒞 g) (hf : IsRelHom 𝒜 ℬ f) :
    IsRelHom 𝒜 𝒞 (g ∘ f) :=
  fun t ht ↦ hg _ (hf t ht)

/-- Reflexivity of `HasRelHom`. -/
theorem HasRelHom.refl {A : Type*} {r : ℕ} (𝒜 : RelStruct A r) : HasRelHom 𝒜 𝒜 :=
  ⟨id, IsRelHom.id 𝒜⟩

/-- Transitivity of `HasRelHom`. -/
theorem HasRelHom.trans {A B C : Type*} {r : ℕ} {𝒜 : RelStruct A r} {ℬ : RelStruct B r}
    {𝒞 : RelStruct C r} (hab : HasRelHom 𝒜 ℬ) (hbc : HasRelHom ℬ 𝒞) : HasRelHom 𝒜 𝒞 :=
  let ⟨f, hf⟩ := hab
  let ⟨g, hg⟩ := hbc
  ⟨g ∘ f, hg.comp hf⟩

/-! ### Section 3: Canonical Finite Relational Instances and Unary Encodings -/

/-- A canonical finite `r`-ary relational instance with vertex set `Fin numVerts` and explicit
constraint tuple list `tuples`. -/
structure FinRelInstance (r : ℕ) where
  /-- Number of vertices in the instance. -/
  numVerts : ℕ
  /-- List of `r`-ary constraint tuples over `Fin numVerts`. -/
  tuples : List (Fin r → Fin numVerts)
  deriving DecidableEq

/-- Extensionality for `FinRelInstance`. -/
@[ext]
theorem FinRelInstance.ext {r : ℕ} {I₁ I₂ : FinRelInstance r}
    (hn : I₁.numVerts = I₂.numVerts) (ht : HEq I₁.tuples I₂.tuples) : I₁ = I₂ := by
  cases I₁; cases I₂; simp only at hn ht; subst hn; cases ht; rfl

/-- `FinRelInstance r` is always nonempty (inhabited by the empty `0`-vertex instance). -/
instance instNonemptyFinRelInstance (r : ℕ) : Nonempty (FinRelInstance r) :=
  ⟨{ numVerts := 0, tuples := [] }⟩

/-- The relational structure on `Fin I.numVerts` determined by `I : FinRelInstance r`. -/
@[expose]
def FinRelInstance.toRelStruct {r : ℕ} (I : FinRelInstance r) : RelStruct (Fin I.numVerts) r where
  rel := {t | t ∈ I.tuples}

@[simp, grind =]
lemma FinRelInstance.mem_toRelStruct_iff {r : ℕ} (I : FinRelInstance r)
    (t : Fin r → Fin I.numVerts) : t ∈ I.toRelStruct.rel ↔ t ∈ I.tuples := Iff.rfl

/-- Prefix-free unary bit-string encoding of `FinRelInstance r`: encodes `numVerts` followed by
the flattened list of tuple coordinates in unary (`encodeUnaryNat`). -/
def encodeFinRelInstance (r : ℕ) (I : FinRelInstance r) : List Bool :=
  encodeUnaryNat I.numVerts ++
    I.tuples.flatMap (fun t ↦ (List.finRange r).flatMap (fun i ↦ encodeUnaryNat (t i).1))

lemma encodeFinRelInstance_def (r : ℕ) (I : FinRelInstance r) :
    encodeFinRelInstance r I =
      encodeUnaryNat I.numVerts ++
        I.tuples.flatMap (fun t ↦ (List.finRange r).flatMap (fun i ↦ encodeUnaryNat (t i).1)) := by
  rfl

private lemma falseBefore_cons_length (b : Bool) (L : List Bool) :
    falseBefore (b :: L) (b :: L).length = (if b then 0 else 1) + falseBefore L L.length := by
  simp only [falseBefore_def, List.length_cons, List.range_succ_eq_map, List.filter_cons,
    List.filter_map]
  have hfn : ((fun q ↦ !(b :: L).getD q false) ∘ Nat.succ) =
      (fun x ↦ !L.getD x false) := by
    funext x; simp
  rw [hfn]
  cases b <;> simp [Nat.add_comm]

private lemma falseBefore_append_self (L₁ L₂ : List Bool) :
    falseBefore (L₁ ++ L₂) (L₁ ++ L₂).length =
      falseBefore L₁ L₁.length + falseBefore L₂ L₂.length := by
  induction L₁ with
  | nil =>
    have h0 : falseBefore ([] : List Bool) 0 = 0 := by decide
    simpa using h0
  | cons b L₁ ih =>
    rw [List.cons_append, falseBefore_cons_length, falseBefore_cons_length, ih]
    omega

private lemma falseBefore_encodeUnaryNat (k : ℕ) :
    falseBefore (encodeUnaryNat k) (encodeUnaryNat k).length = 1 := by
  rw [encodeUnaryNat_def, falseBefore_append_self]
  have hrep : falseBefore (List.replicate k true) (List.replicate k true).length = 0 := by
    rw [falseBefore_def, List.length_replicate, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro q hq
    rw [List.mem_range] at hq
    simp [List.getD_eq_getElem?_getD, hq]
  have hsingle : falseBefore [false] [false].length = 1 := by decide
  rw [hrep, hsingle]

/-- Counting `false` delimiters across `ts.flatMap encodeUnaryNat` recovers `ts.length`. -/
theorem falseBefore_flatMap_encodeUnaryNat (ts : List ℕ) :
    falseBefore (ts.flatMap encodeUnaryNat) (ts.flatMap encodeUnaryNat).length = ts.length := by
  induction ts with
  | nil => decide
  | cons a rest ih =>
    rw [List.flatMap_cons, falseBefore_append_self, falseBefore_encodeUnaryNat, ih,
      List.length_cons]
    omega

private lemma encodeFinRelInstance_eq_flatMap (r : ℕ) (I : FinRelInstance r) :
    encodeFinRelInstance r I =
      encodeUnaryNat I.numVerts ++
        (I.tuples.flatMap (fun t ↦ (List.finRange r).map (fun i ↦ (t i).1))).flatMap
          encodeUnaryNat := by
  rw [encodeFinRelInstance_def]
  congr 1
  induction I.tuples with
  | nil => rfl
  | cons t ts ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_append, ih]
    congr 1
    induction List.finRange r with
    | nil => rfl
    | cons i is ih2 =>
      rw [List.flatMap_cons, List.map_cons, List.flatMap_cons, ih2]

private lemma falseBefore_encodeFinRelInstance (r : ℕ) (I : FinRelInstance r) :
    falseBefore (encodeFinRelInstance r I) (encodeFinRelInstance r I).length =
      1 + r * I.tuples.length := by
  rw [encodeFinRelInstance_eq_flatMap, falseBefore_append_self, falseBefore_encodeUnaryNat,
    falseBefore_flatMap_encodeUnaryNat]
  have hlen :
      (I.tuples.flatMap (fun t ↦ (List.finRange r).map (fun i ↦ (t i).1))).length =
        r * I.tuples.length := by
    induction I.tuples with
    | nil => simp
    | cons t ts ih =>
      rw [List.flatMap_cons, List.length_append, List.length_map, List.length_finRange, ih,
        List.length_cons, Nat.mul_succ]
      omega
  rw [hlen]

/-- Extracting `I.numVerts` from `encodeFinRelInstance r I` is computable in polynomial time. -/
theorem computableInPolyTime_numVerts (r : ℕ) :
    ComputableInPolyTime (encodeFinRelInstance r) unaryUnit (fun I ↦ I.numVerts) := by
  have henc : ComputableInPolyTime (encodeFinRelInstance r) (id : List Bool → List Bool)
      (encodeFinRelInstance r) :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have h0 : ComputableInPolyTime (encodeFinRelInstance r)
      (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (fun I ↦ (encodeFinRelInstance r I, 0)) :=
    henc.prodMk (computableInPolyTime_const (encodeFinRelInstance r) unaryUnit 0)
  exact (h0.comp computableInPolyTime_nthUnaryToken).of_eq fun I ↦ by
    dsimp only [Function.comp_apply]
    rw [encodeFinRelInstance_def, nthUnaryToken_encodeUnaryNat_append]

/-- Extracting the tuple count `I.tuples.length` from `encodeFinRelInstance r I` (`r ≥ 1`) is
computable in polynomial time. -/
theorem computableInPolyTime_numTuples {r : ℕ} (hr : 1 ≤ r) :
    ComputableInPolyTime (encodeFinRelInstance r) unaryUnit (fun I ↦ I.tuples.length) := by
  have henc : ComputableInPolyTime (encodeFinRelInstance r) (id : List Bool → List Bool)
      (encodeFinRelInstance r) :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hlen := computableInPolyTime_length (encodeFinRelInstance r)
  have hfb : ComputableInPolyTime (encodeFinRelInstance r) unaryUnit
      (fun I ↦ falseBefore (encodeFinRelInstance r I) (encodeFinRelInstance r I).length) :=
    (henc.prodMk hlen).comp computableInPolyTime_falseBefore
  have hsub : ComputableInPolyTime (encodeFinRelInstance r) unaryUnit
      (fun I ↦ falseBefore (encodeFinRelInstance r I) (encodeFinRelInstance r I).length - 1) :=
    (hfb.prodMk (computableInPolyTime_const _ unaryUnit 1)).comp computableInPolyTime_sub_unary
  have hdiv : ComputableInPolyTime (encodeFinRelInstance r) unaryUnit
      (fun I ↦
        (falseBefore (encodeFinRelInstance r I) (encodeFinRelInstance r I).length - 1) / r) :=
    (hsub.prodMk (computableInPolyTime_const _ unaryUnit r)).comp computableInPolyTime_div_unary
  exact hdiv.of_eq fun I ↦ by
    rw [falseBefore_encodeFinRelInstance, Nat.add_sub_cancel_left,
      Nat.mul_div_cancel_left _ (by omega)]

private lemma flatMap_tupleCoord_getD {r : ℕ} (tuples : List (Fin r → ℕ)) (m : ℕ) (i : Fin r) :
    (tuples.flatMap (fun t ↦ (List.finRange r).map (fun j ↦ t j))).getD (m * r + i.1) 0 =
      (tuples[m]?.map (fun t ↦ t i)).getD 0 := by
  induction tuples generalizing m with
  | nil => simp
  | cons t ts ih =>
    rw [List.flatMap_cons]
    have hchunk_len : ((List.finRange r).map (fun j ↦ t j)).length = r := by simp
    cases m with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem?_cons_zero, Option.map_some,
        Option.getD_some]
      rw [List.getD_append _ _ _ _ (by rw [hchunk_len]; exact i.2)]
      simp [List.getD_eq_getElem?_getD]
    | succ m' =>
      have hge : r ≤ (m' + 1) * r + i.1 := by
        rw [Nat.succ_mul]
        omega
      rw [List.getD_append_right _ _ _ _ (by rw [hchunk_len]; exact hge), hchunk_len]
      have hidx : (m' + 1) * r + i.1 - r = m' * r + i.1 := by
        rw [Nat.succ_mul]
        omega
      rw [hidx, ih m']
      simp

/-- Extracting coordinate `i : Fin r` of the `m`-th tuple of `I` (defaulting to `0` when
`m ≥ I.tuples.length`) is computable in polynomial time. -/
theorem computableInPolyTime_tupleCoord {r : ℕ} (i : Fin r) :
    ComputableInPolyTime (encodeProdList (encodeFinRelInstance r) unaryUnit) unaryUnit
      (fun p ↦ (p.1.tuples[p.2]?.map (fun t ↦ (t i).1)).getD 0) := by
  have hp1 := computableInPolyTime_fst (encodeFinRelInstance r) unaryUnit
  have hp2 := computableInPolyTime_snd (encodeFinRelInstance r) unaryUnit
  have henc1 : ComputableInPolyTime (encodeProdList (encodeFinRelInstance r) unaryUnit)
      (id : List Bool → List Bool) (fun p ↦ encodeFinRelInstance r p.1) :=
    hp1.comp ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)
  have hmul : ComputableInPolyTime (encodeProdList (encodeFinRelInstance r) unaryUnit) unaryUnit
      (fun p ↦ p.2 * r) :=
    (hp2.prodMk (computableInPolyTime_const _ unaryUnit r)).comp computableInPolyTime_mul_unary
  have hidx1 : ComputableInPolyTime (encodeProdList (encodeFinRelInstance r) unaryUnit) unaryUnit
      (fun p ↦ 1 + p.2 * r) :=
    ((computableInPolyTime_const _ unaryUnit 1).prodMk hmul).comp computableInPolyTime_add_unary
  have hidx : ComputableInPolyTime (encodeProdList (encodeFinRelInstance r) unaryUnit) unaryUnit
      (fun p ↦ 1 + p.2 * r + i.1) :=
    (hidx1.prodMk (computableInPolyTime_const _ unaryUnit i.1)).comp computableInPolyTime_add_unary
  have htok := (henc1.prodMk hidx).comp computableInPolyTime_nthUnaryToken
  exact htok.of_eq fun p ↦ by
    dsimp only [Function.comp_apply]
    rw [encodeFinRelInstance_eq_flatMap,
      show 1 + p.2 * r + i.1 = Nat.succ (p.2 * r + i.1) by omega,
      nthUnaryToken_encodeUnaryNat_append]
    dsimp only
    rw [nthUnaryToken_flatMap_encodeUnaryNat]
    have hmap : p.1.tuples.flatMap (fun t ↦ (List.finRange r).map (fun j ↦ (t j).1)) =
        (p.1.tuples.map (fun t j ↦ (t j).1)).flatMap
          (fun t ↦ (List.finRange r).map (fun j ↦ t j)) := by
      rw [List.flatMap_map]
    rw [hmap, flatMap_tupleCoord_getD]
    cases hget : p.1.tuples[p.2]? <;> simp [hget]

/-- Upper bound `I.numVerts + I.tuples.length ≤ (encodeFinRelInstance r I).length` for `r ≥ 1`. -/
theorem numVerts_add_tuples_le_encode_length {r : ℕ} (hr : 1 ≤ r) (I : FinRelInstance r) :
    I.numVerts + I.tuples.length ≤ (encodeFinRelInstance r I).length := by
  have h1 : I.numVerts ≤ (encodeUnaryNat I.numVerts).length := by
    rw [encodeUnaryNat_def]; simp
  have h2 : I.tuples.length ≤
      (I.tuples.flatMap (fun t ↦ (List.finRange r).flatMap
        (fun i ↦ encodeUnaryNat (t i).1))).length := by
    induction I.tuples with
    | nil => simp
    | cons t ts ih =>
      rw [List.length_cons, List.flatMap_cons, List.length_append]
      have hnonempty :
          1 ≤ ((List.finRange r).flatMap (fun i ↦ encodeUnaryNat (t i).1)).length := by
        have hmem : (⟨0, hr⟩ : Fin r) ∈ List.finRange r := List.mem_finRange _
        obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem hmem
        rw [hsplit, List.flatMap_append, List.flatMap_cons, encodeUnaryNat_def]
        simp
        omega
      omega
  rw [encodeFinRelInstance_def, List.length_append]
  omega

/-- Total polynomial-time decoder `List Bool → FinRelInstance r` inverting
`encodeFinRelInstance r` for `1 ≤ r`. -/
def decodeFinRelInstance (r : ℕ) (bs : List Bool) : FinRelInstance r :=
  let V := nthUnaryToken bs 0
  let E := (falseBefore bs bs.length - 1) / r
  if hV : 0 < V then
    { numVerts := V
      tuples := (List.range E).map fun m i ↦
        ⟨min (nthUnaryToken bs (1 + m * r + i.1)) (V - 1), by omega⟩ }
  else
    { numVerts := 0, tuples := [] }

/-- Left-inverse property `decodeFinRelInstance r (encodeFinRelInstance r I) = I` for `1 ≤ r`. -/
@[simp, grind =]
theorem decodeFinRelInstance_encodeFinRelInstance {r : ℕ} (hr : 1 ≤ r) (I : FinRelInstance r) :
    decodeFinRelInstance r (encodeFinRelInstance r I) = I := by
  rcases I with ⟨nv, ts⟩
  let bs := encodeFinRelInstance r ⟨nv, ts⟩
  have hV : nthUnaryToken bs 0 = nv := by
    dsimp only [bs]
    rw [encodeFinRelInstance_def, nthUnaryToken_encodeUnaryNat_append]
  have hE : (falseBefore bs bs.length - 1) / r = ts.length := by
    dsimp only [bs]
    rw [falseBefore_encodeFinRelInstance, Nat.add_sub_cancel_left,
      Nat.mul_div_cancel_left _ (by omega)]
  change decodeFinRelInstance r bs = ⟨nv, ts⟩
  dsimp only [decodeFinRelInstance]
  by_cases hpos : 0 < nv
  · have hpos' : 0 < nthUnaryToken bs 0 := by rwa [hV]
    simp only [hpos', ↓reduceDIte, hE]
    refine FinRelInstance.ext hV ?_
    suffices hheq : ∀ (V₀ : ℕ) (hV₀ : V₀ = nv) (hpos₀ : 0 < V₀),
        (List.map (fun m (i : Fin r) ↦
          (⟨min (nthUnaryToken bs (1 + m * r + i.1)) (V₀ - 1), by omega⟩ : Fin V₀))
          (List.range ts.length)) ≍ ts from hheq _ hV hpos'
    rintro V₀ rfl _
    rw [heq_eq_eq]
    refine List.ext_getElem (by simp) fun m hm1 hm2 ↦ ?_
    simp only [List.getElem_map, List.getElem_range]
    ext i
    simp only
    dsimp only [bs]
    rw [encodeFinRelInstance_eq_flatMap,
      show 1 + m * r + i.1 = Nat.succ (m * r + i.1) by omega,
      nthUnaryToken_encodeUnaryNat_append]
    dsimp only
    rw [nthUnaryToken_flatMap_encodeUnaryNat]
    have hmap : ts.flatMap (fun t ↦ (List.finRange r).map (fun j ↦ (t j).1)) =
        (ts.map (fun t j ↦ (t j).1)).flatMap
          (fun t ↦ (List.finRange r).map (fun j ↦ t j)) := by
      rw [List.flatMap_map]
    rw [hmap, flatMap_tupleCoord_getD, List.getElem?_map, List.getElem?_eq_getElem hm2]
    simp only [Option.map_some, Option.getD_some]
    exact Nat.min_eq_left (by have := (ts[m] i).2; omega)
  · have h0 : nv = 0 := by omega
    have hpos' : ¬ 0 < nthUnaryToken bs 0 := by rw [hV]; omega
    simp only [hpos', ↓reduceDIte]
    subst h0
    congr 1
    cases ts with
    | nil => rfl
    | cons t _ => exact Fin.elim0 (t ⟨0, hr⟩)

private lemma computableInPolyTime_encodeCoordList {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {r : ℕ} (t : Fin r → α → ℕ)
    (hcoord : ∀ i : Fin r, ComputableInPolyTime ea unaryUnit (t i)) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ (List.finRange r).flatMap fun i ↦ encodeUnaryNat (t i x)) := by
  have hrec : ∀ is : List (Fin r), ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ is.flatMap fun i ↦ encodeUnaryNat (t i x)) := by
    intro is
    induction is with
    | nil => exact computableInPolyTime_const ea (id : List Bool → List Bool) []
    | cons i is' ih =>
      have hhead := (hcoord i).comp computableInPolyTime_encodeUnaryNat
      exact (hhead.prodMk ih).comp computableInPolyTime_list_append
  exact hrec (List.finRange r)

/-- `decodeFinRelInstance r` is computable in polynomial time. -/
theorem computableInPolyTime_decodeFinRelInstance (r : ℕ) :
    ComputableInPolyTime (id : List Bool → List Bool) (encodeFinRelInstance r)
      (decodeFinRelInstance r) := by
  let eid := (id : List Bool → List Bool)
  have hid := computableInPolyTime_id eid
  have hV : ComputableInPolyTime eid unaryUnit (fun bs ↦ nthUnaryToken bs 0) :=
    (hid.prodMk (computableInPolyTime_const eid unaryUnit 0)).comp
      computableInPolyTime_nthUnaryToken
  have hfb : ComputableInPolyTime eid unaryUnit (fun bs ↦ falseBefore bs bs.length) :=
    (hid.prodMk (computableInPolyTime_length eid)).comp computableInPolyTime_falseBefore
  have hE : ComputableInPolyTime eid unaryUnit
      (fun bs ↦ (falseBefore bs bs.length - 1) / r) :=
    (((hfb.prodMk (computableInPolyTime_const eid unaryUnit 1)).comp
      computableInPolyTime_sub_unary).prodMk
      (computableInPolyTime_const eid unaryUnit r)).comp computableInPolyTime_div_unary
  have hp1 := computableInPolyTime_fst eid unaryUnit
  have hp2 := computableInPolyTime_snd eid unaryUnit
  have hrow := computableInPolyTime_encodeCoordList
    (ea := encodeProdList eid unaryUnit) (r := r)
    (fun i p ↦ min (nthUnaryToken p.1 (1 + p.2 * r + i.1)) (nthUnaryToken p.1 0 - 1))
    fun i ↦ by
      have hmul := (hp2.prodMk (computableInPolyTime_const _ unaryUnit r)).comp
        computableInPolyTime_mul_unary
      have hidx1 := ((computableInPolyTime_const _ unaryUnit 1).prodMk hmul).comp
        computableInPolyTime_add_unary
      have hidx := (hidx1.prodMk (computableInPolyTime_const _ unaryUnit i.1)).comp
        computableInPolyTime_add_unary
      have htok := (hp1.prodMk hidx).comp computableInPolyTime_nthUnaryToken
      have hv1 := ((hp1.comp hV).prodMk (computableInPolyTime_const _ unaryUnit 1)).comp
        computableInPolyTime_sub_unary
      exact (ComputableInPolyTime.ite ((htok.prodMk hv1).comp computableInPolyTime_le_unary)
        htok hv1).of_eq fun p ↦ by
        dsimp only [Function.comp_apply]
        by_cases h : nthUnaryToken p.1 (1 + p.2 * r + i.1) ≤ nthUnaryToken p.1 0 - 1 <;>
          simp [h, Nat.min_def]
  have hpos_enc := ((hV.comp computableInPolyTime_encodeUnaryNat).prodMk
    (ComputableInPolyTime.build_flatMap_bool hE hrow)).comp computableInPolyTime_list_append
  have hzero_enc := computableInPolyTime_const eid eid (encodeUnaryNat 0)
  have hcond := ((computableInPolyTime_const eid unaryUnit 0).prodMk hV).comp
    computableInPolyTime_lt_unary
  refine (ComputableInPolyTime.ite hcond hpos_enc hzero_enc).of_encode_eq fun bs ↦ ?_
  dsimp only [decodeFinRelInstance, Function.comp_apply]
  by_cases h : 0 < nthUnaryToken bs 0
  · simp [h, encodeFinRelInstance_def, List.flatMap_map]
  · simp [h, encodeFinRelInstance_def]

end Computability
