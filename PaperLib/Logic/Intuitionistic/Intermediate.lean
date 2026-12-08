module

public import PaperLib.Logic.Intuitionistic.Kripke
public import PaperLib.Order.Category.FrameLimit
public import PaperLib.Order.Heyting.Subdirect
public import Mathlib.Order.Category.HeytAlg

/-!
# Intermediate Logics, Heyting Varieties, Birkhoff–Lindenbaum Duality, and Medvedev Frames

Algebraic validity in Heyting algebras (`HeytingValid`, `HeytingClassValid`), the complete lattice
of superintuitionistic / intermediate logics (`IntermediateLogic`, `ipcLogic`, `cpcLogic`,
`IntermediateLogic.closure`, `IntermediateLogic.IsConsistent`), the complete lattice of varieties
of Heyting algebras (`IsHeytingVariety`, `HeytingVariety`, `HeytingVariety.closure`), algebraic
completeness via `IntLindenbaum` and Birkhoff definability yielding the dual order isomorphism
`logicVarietyDualIso : IntermediateLogicᵒᵈ ≃o HeytingVariety`, the $\mathbb{HS}$ divisibility
quasiorder (`HeytingHSLe`), and concrete intermediate logics $\mathtt{ND}$, $\mathtt{KP}$, and
Medvedev's logic $\mathtt{ML}$ over finite Medvedev frames (`MedvedevFrame`) with strict separation
witnesses `ipcLogic < ndLogic < kpLogic ≤ mlLogic < cpcLogic < ⊤`.

## Main declarations

- `ULift.instHeytingAlgebra`: universe-lifted `HeytingAlgebra` on `ULift.{v} α`.
- `HeytingValid`, `HeytingClassValid`, `IntFormula.heytingValid_iff_map_idxOf`,
  `HeytingAlgebra.exists_surjective_hom_bool`, `heytingValid_bool_iff_classicIntProvable`.
- `IntermediateLogic`, `ipcLogic`, `cpcLogic`, `IntermediateLogic.IsConsistent`,
  `IntermediateLogic.closure`, `IntermediateLogic.gi`,
  `IntermediateLogic.mem_closure_iff_intProvable`, `HeytAlg.logic`, `HeytingClass.logic`,
  `IntermediateLogic.isConsistent_iff_le_cpcLogic`, `isCoatom_cpcLogic`.
- `IsHeytingVariety`, `HeytingVariety`, `HeytingVariety.closure`, `HeytingVariety.gi`,
  `IntermediateLogic.toVariety`, `HeytingVariety.toLogic`,
  `IntermediateLogic.mem_iff_heytingClassValid_toVariety`,
  `HeytingVariety.mem_iff_models_toLogic`, `logicVarietyDualIso`.
- `HeytingHSLe`, `HeytingHSLe.refl`, `HeytingHSLe.trans`, `HeytingHSLe.of_subalgebra_surjective`,
  `heytingHSLe_congr`: $\mathbb{HS}$ divisibility quasiorder (`SH ⊆ HS`).
- `MedvedevFrame`, `IntFormula.bigOr`, `ndAxiom`, `kpAxiom`, `ndLogic`, `kpLogic`, `mlLogic`,
  `ndLogic_le_kpLogic`, `kpLogic_le_mlLogic`, `mlLogic_le_cpcLogic`, `ipcLogic_lt_ndLogic`,
  `ndLogic_lt_kpLogic`, `mlLogic_lt_cpcLogic`.
-/

@[expose] public section

universe u v

/-! ### Universe-Lifted Heyting Algebras and Algebraic Validity -/

namespace ULift
/-- Universe-lifted `HeytingAlgebra` on `ULift.{v} α`. -/
instance instHeytingAlgebra {α : Type u} [HeytingAlgebra α] : HeytingAlgebra (ULift.{v} α) where
  le_himp_iff _ _ _ := le_himp_iff
  himp_bot x := congrArg ULift.up (himp_bot x.down)
end ULift

section AlgebraicValidity
/-- Evaluating a formula in an indexed product of Heyting algebras works coordinatewise. -/
@[simp, grind =] theorem IntFormula.eval_pi {P ι : Type*} {F : ι → Type*}
    [∀ i, HeytingAlgebra (F i)] (v : P → ∀ i, F i) (φ : IntFormula P) (i : ι) :
    φ.eval v i = φ.eval (fun p ↦ v p i) := by induction φ <;> simp [*]

/-- Algebraic validity of `φ : IntFormula P` in `H`: `φ.eval v = ⊤` for all `v : P → H`. -/
def HeytingValid (H : Type*) [HeytingAlgebra H] {P : Type*} (φ : IntFormula P) : Prop :=
  ∀ v : P → H, φ.eval v = ⊤

lemma heytingValid_def (H : Type*) [HeytingAlgebra H] {P : Type*} (φ : IntFormula P) :
    HeytingValid H φ = ∀ v : P → H, φ.eval v = ⊤ := rfl

@[simp, grind =] lemma heytingValid_iff {H : Type*} [HeytingAlgebra H] {P : Type*}
    {φ : IntFormula P} : HeytingValid H φ ↔ ∀ v : P → H, φ.eval v = ⊤ := Iff.rfl

namespace HeytingValid
variable {P Q H A B : Type*} [HeytingAlgebra H] [HeytingAlgebra A] [HeytingAlgebra B]
/-- Every formula is valid in a subsingleton (trivial) Heyting algebra. -/
theorem of_subsingleton [Subsingleton H] (φ : IntFormula P) : HeytingValid H φ :=
  fun _ ↦ Subsingleton.elim _ _

/-- Every intuitionistically provable formula is valid in every Heyting algebra. -/
theorem of_intProvable {φ : IntFormula P} (h : IntProvable (∅ : Set (IntFormula P)) φ) :
    HeytingValid H φ := fun v ↦ h.eval_eq_top (IntFormula.modelsTheory_empty v)

/-- Every classically provable formula is valid in every Boolean algebra. -/
theorem of_classicIntProvable {C : Type*} [BooleanAlgebra C] {φ : IntFormula P}
    (h : ClassicIntProvable (∅ : Set (IntFormula P)) φ) : HeytingValid C φ :=
  fun v ↦ h.eval_eq_top (IntFormula.modelsTheory_empty v)

/-- `IntFormula.top` is valid in every Heyting algebra. -/
theorem top : HeytingValid H (IntFormula.top : IntFormula P) :=
  fun v ↦ IntFormula.eval_top v

/-- Algebraic validity is closed under modus ponens. -/
theorem mp {φ ψ : IntFormula P} (h₁ : HeytingValid H (φ.imp ψ)) (h₂ : HeytingValid H φ) :
    HeytingValid H ψ := fun v ↦ by have hi := h₁ v; rwa [IntFormula.eval_imp, h₂ v, top_himp] at hi

/-- Algebraic validity is closed under uniform substitution `IntFormula.bind`. -/
theorem bind {φ : IntFormula P} (h : HeytingValid H φ) (σ : P → IntFormula Q) :
    HeytingValid H (φ.bind σ) := fun v ↦ by rw [IntFormula.eval_bind]; exact h _

/-- Algebraic validity is closed under variable renaming `IntFormula.map`. -/
theorem map {φ : IntFormula P} (h : HeytingValid H φ) (f : P → Q) :
    HeytingValid H (φ.map f) := fun v ↦ by rw [IntFormula.eval_map]; exact h (v ∘ f)

/-- Validity is reflected along injective Heyting homomorphisms. -/
theorem of_injective {f : HeytingHom A B} (hf : Function.Injective f) {φ : IntFormula P}
    (h : HeytingValid B φ) : HeytingValid A φ := fun v ↦ hf <| by
  rw [HeytingHomClass.map_intFormula_eval, map_top]; exact h (f ∘ v)

/-- Validity in `H` is inherited by every `HeytingSubalgebra H`. -/
theorem subalgebra (S : HeytingSubalgebra H) {φ : IntFormula P} (h : HeytingValid H φ) :
    HeytingValid S φ := h.of_injective S.subtype_injective

/-- Validity is preserved along surjective Heyting homomorphisms. -/
theorem of_surjective {f : HeytingHom A B} (hf : Function.Surjective f) {φ : IntFormula P}
    (h : HeytingValid A φ) : HeytingValid B φ := fun v ↦ by
  let u : P → A := fun p ↦ Classical.choose (hf (v p))
  have hfu : f ∘ u = v := funext fun p ↦ Classical.choose_spec (hf (v p))
  rw [← hfu, ← HeytingHomClass.map_intFormula_eval, h u, map_top]
end HeytingValid

/-- Algebraic validity is invariant under order isomorphisms between Heyting algebras. -/
theorem OrderIso.heytingValid_iff {A B P : Type*} [HeytingAlgebra A] [HeytingAlgebra B]
    (e : A ≃o B) (φ : IntFormula P) : HeytingValid A φ ↔ HeytingValid B φ :=
  ⟨HeytingValid.of_surjective (f := (e : HeytingHom A B)) e.surjective,
    HeytingValid.of_surjective (f := (e.symm : HeytingHom B A)) e.symm.surjective⟩

/-- Validity in an indexed product of Heyting algebras holds iff it holds in every factor. -/
theorem heytingValid_pi_iff {P ι : Type*} {F : ι → Type*} [∀ i, HeytingAlgebra (F i)]
    (φ : IntFormula P) : HeytingValid (∀ i, F i) φ ↔ ∀ i, HeytingValid (F i) φ := by
  classical
  refine ⟨fun h i w ↦ ?_, fun h v ↦ funext fun i ↦ by rw [IntFormula.eval_pi]; exact h i _⟩
  let v : P → ∀ j, F j := fun p j ↦ if hj : j = i then hj ▸ w p else ⊥
  have hi := congrFun (h v) i
  rwa [IntFormula.eval_pi, show (fun p ↦ v p i) = w from funext fun _ ↦ by simp [v]] at hi

/-- Validity is invariant under universe lifting `ULift.{v} H`. -/
theorem heytingValid_ulift_iff {H : Type u} [HeytingAlgebra H] {P : Type*} (φ : IntFormula P) :
    HeytingValid (ULift.{v} H) φ ↔ HeytingValid H φ :=
  OrderIso.heytingValid_iff ⟨Equiv.ulift, Iff.rfl⟩ φ

/-- Algebraic validity in `OrderDual (UpperSet W)` coincides with `IntFormula.KripkeValidOn W`. -/
theorem heytingValid_dual_upperSet_iff_kripkeValidOn {W P : Type*} [Preorder W]
    (φ : IntFormula P) :
    HeytingValid (OrderDual (UpperSet W)) φ ↔ IntFormula.KripkeValidOn W φ :=
  ⟨fun h V ↦ (IntFormula.validInKripke_iff_eval_eq_top V φ).mpr (h _), fun h v ↦
    (IntFormula.validInKripke_iff_eval_eq_top (fun p ↦ OrderDual.ofDual (v p)) φ).mp (h _)⟩

/-- Validity of `φ : IntFormula P` in `H` coincides with validity of the `ℕ`-variable formula
obtained by indexing variables along `φ.varList`. -/
theorem IntFormula.heytingValid_iff_map_idxOf {P H : Type*} [DecidableEq P] [HeytingAlgebra H]
    (φ : IntFormula P) :
    HeytingValid H φ ↔ HeytingValid H (φ.map fun p ↦ φ.varList.idxOf p) := by
  set l := φ.varList
  refine ⟨fun h ↦ h.map _, fun h v ↦ ?_⟩
  let w : ℕ → H := fun n ↦ if hn : n < l.length then v l[n] else ⊥
  have hw := h w; rw [IntFormula.eval_map] at hw
  refine (IntFormula.eval_congr fun p hp ↦ ?_).symm.trans hw
  have hlt : l.idxOf p < l.length := List.idxOf_lt_length_of_mem (IntFormula.mem_varList_iff.mpr hp)
  simp [w, hlt]

/-- Algebraic validity of `φ : IntFormula P` across a class `C : Set HeytAlg.{0}`. -/
def HeytingClassValid (C : Set HeytAlg.{0}) {P : Type*} (φ : IntFormula P) : Prop :=
  ∀ H ∈ C, HeytingValid H φ

lemma heytingClassValid_def (C : Set HeytAlg.{0}) {P : Type*} (φ : IntFormula P) :
    HeytingClassValid C φ = ∀ H ∈ C, HeytingValid H φ := rfl

@[simp, grind =] lemma heytingClassValid_iff {C : Set HeytAlg.{0}} {P : Type*} {φ : IntFormula P} :
    HeytingClassValid C φ ↔ ∀ H ∈ C, HeytingValid H φ := Iff.rfl

/-- `HeytingClassValid` is antitone in the algebra class `C`. -/
theorem HeytingClassValid.mono {C D : Set HeytAlg.{0}} (hCD : C ⊆ D) {P : Type*}
    {φ : IntFormula P} (h : HeytingClassValid D φ) : HeytingClassValid C φ :=
  fun H hH ↦ h H (hCD hH)

private theorem exists_hom_bool_of_maximal_notMem_bot {H : Type*} [HeytingAlgebra H]
    (F : Order.PFilter H) (hmax : Maximal (fun G : Order.PFilter H ↦ (⊥ : H) ∉ G) F) :
    ∃ f : HeytingHom H Bool, ∀ a : H, f a = true ↔ a ∈ F := by
  classical
  have hbot : (⊥ : H) ∉ F := hmax.prop
  have hcompl : ∀ a : H, a ∉ F → aᶜ ∈ F := fun a ha ↦ by
    have hm : (⊥ : H) ∈ F ⊔ Order.PFilter.principal a := by
      by_contra hnot
      exact ha ((hmax.le_of_ge hnot le_sup_left)
        ((le_sup_right : Order.PFilter.principal a ≤ F ⊔ Order.PFilter.principal a) le_rfl))
    simpa [himp_bot] using Order.PFilter.mem_sup_principal.mp hm
  have hsup : ∀ a b : H, a ⊔ b ∈ F ↔ a ∈ F ∨ b ∈ F := fun a b ↦
    ⟨fun hab ↦ by
      by_contra hn; rw [not_or] at hn
      have hb : (a ⊔ b) ⊓ (a ⊔ b)ᶜ ∈ F :=
        F.inf_mem hab (by rw [compl_sup]; exact F.inf_mem (hcompl a hn.1) (hcompl b hn.2))
      rw [inf_compl_eq_bot] at hb; exact hbot hb,
      fun h ↦ h.elim (F.mem_of_le le_sup_left) (F.mem_of_le le_sup_right)⟩
  have hhimp : ∀ a b : H, a ⇨ b ∈ F ↔ (a ∈ F → b ∈ F) := fun a b ↦
    ⟨fun hab ha ↦ F.mp_mem ha hab, fun h ↦ by
      by_cases ha : a ∈ F
      · exact F.mem_of_le le_himp (h ha)
      · exact F.mem_of_le (himp_bot a ▸ himp_le_himp_left bot_le) (hcompl a ha)⟩
  refine ⟨{ toFun := fun a ↦ decide (a ∈ F)
            map_sup' := fun _ _ ↦ Bool.eq_iff_iff.mpr (by simp [hsup])
            map_inf' := fun _ _ ↦ Bool.eq_iff_iff.mpr (by simp [Order.PFilter.inf_mem_iff])
            map_bot' := by simp [hbot]
            map_himp' := fun a b ↦ Bool.eq_iff_iff.mpr <| by
              rw [decide_eq_true_eq, hhimp]
              by_cases ha : a ∈ F <;> by_cases hb : b ∈ F <;>
                simp only [ha, hb, decide_true, decide_false, true_implies, false_implies,
                  implies_true] <;> decide },
    fun _ ↦ decide_eq_true_iff⟩

/-- Every nontrivial Heyting algebra admits a surjective `HeytingHom` onto `Bool`. -/
theorem HeytingAlgebra.exists_surjective_hom_bool (H : Type*) [HeytingAlgebra H] [Nontrivial H] :
    ∃ f : HeytingHom H Bool, Function.Surjective f := by
  obtain ⟨F, _, hmax⟩ := Order.PFilter.exists_le_maximal_notMem
    (show (⊥ : H) ∉ (⊥ : Order.PFilter H) by simp [bot_ne_top])
  obtain ⟨f, _⟩ := exists_hom_bool_of_maximal_notMem_bot F hmax
  exact ⟨f, fun b ↦ by cases b; exacts [⟨⊥, map_bot f⟩, ⟨⊤, map_top f⟩]⟩

/-- In any Boolean algebra `B`, every `b ≠ ⊤` is sent to `false` by some `HeytingHom B Bool`. -/
theorem BooleanAlgebra.exists_hom_bool_eq_false {B : Type*} [BooleanAlgebra B] {b : B}
    (hb : b ≠ ⊤) : ∃ f : HeytingHom B Bool, f b = false := by
  obtain ⟨F, hle, hmax⟩ := Order.PFilter.exists_le_maximal_notMem
    (show (⊥ : B) ∉ Order.PFilter.principal bᶜ from fun h ↦ hb (compl_eq_bot.mp (le_bot_iff.mp h)))
  obtain ⟨f, hf⟩ := exists_hom_bool_of_maximal_notMem_bot F hmax
  have hbnot : b ∉ F := fun hbF ↦ by
    have hinf : b ⊓ bᶜ ∈ F := F.inf_mem hbF (hle (le_rfl : bᶜ ∈ Order.PFilter.principal bᶜ))
    rw [inf_compl_eq_bot] at hinf; exact hmax.prop hinf
  refine ⟨f, ?_⟩; cases hfb : f b; exacts [rfl, (hbnot ((hf b).mp hfb)).elim]

/-- Classical provability from `∅` coincides with algebraic validity in `Bool`. -/
theorem heytingValid_bool_iff_classicIntProvable {P : Type*} (φ : IntFormula P) :
    HeytingValid Bool φ ↔ ClassicIntProvable (∅ : Set (IntFormula P)) φ := by
  refine ⟨fun h ↦ ?_, HeytingValid.of_classicIntProvable⟩
  by_contra hnot
  obtain ⟨f, hf⟩ := BooleanAlgebra.exists_hom_bool_eq_false
    (mt ClassicLindenbaum.mk_eq_top_iff.mp hnot)
  have htop : φ.eval (fun p ↦ f (ClassicLindenbaum.mk ∅ (.var p))) = true := h _
  have heval : φ.eval (fun p ↦ f (ClassicLindenbaum.mk ∅ (.var p))) =
      f (ClassicLindenbaum.mk ∅ φ) := by
    rw [← ClassicLindenbaum.eval_mk_var φ, HeytingHomClass.map_intFormula_eval]; rfl
  rw [heval, hf] at htop; exact Bool.false_ne_true htop

/-- Non-vacuity witness: excluded middle `p₀ ∨ ¬p₀` is valid in `Bool`. -/
theorem heytingValid_bool_em :
    HeytingValid Bool ((IntFormula.var (0 : ℕ)).or (IntFormula.var 0).neg) :=
  (heytingValid_bool_iff_classicIntProvable _).mpr (ClassicIntProvable.em (.var 0))

/-- Non-tautology witness: excluded middle `p₀ ∨ ¬p₀` fails in `Fin 3`. -/
theorem not_heytingValid_fin_three_em :
    ¬ HeytingValid (Fin 3) ((IntFormula.var (0 : ℕ)).or (IntFormula.var 0).neg) := fun h ↦
  (by decide : ((1 : Fin 3) ⊔ (1 : Fin 3)ᶜ) ≠ ⊤) (by simpa using h (fun _ ↦ (1 : Fin 3)))
end AlgebraicValidity

/-! ### Superintuitionistic / Intermediate Logics (`IntermediateLogic`) -/

/-- A superintuitionistic (intermediate) logic over `IntFormula ℕ`: contains `IntProvable ∅` and
is closed under modus ponens and uniform substitution (includes `⊤ = Set.univ` so
`IntermediateLogic` is a complete lattice dually isomorphic to `HeytingVariety`). -/
structure IntermediateLogic where
  /-- Underlying set of theorems of the logic. -/
  carrier : Set (IntFormula ℕ)
  /-- Contains every intuitionistically provable formula. -/
  intProvable_mem' : ∀ ⦃φ : IntFormula ℕ⦄, IntProvable ∅ φ → φ ∈ carrier
  /-- Closed under modus ponens. -/
  mp_mem' : ∀ ⦃φ ψ : IntFormula ℕ⦄, φ.imp ψ ∈ carrier → φ ∈ carrier → ψ ∈ carrier
  /-- Closed under uniform simultaneous substitution. -/
  bind_mem' : ∀ ⦃φ : IntFormula ℕ⦄, φ ∈ carrier → ∀ σ : ℕ → IntFormula ℕ, φ.bind σ ∈ carrier

namespace IntermediateLogic
/-- `SetLike` instance on `IntermediateLogic`. -/
instance instSetLike : SetLike IntermediateLogic (IntFormula ℕ) where
  coe L := L.carrier
  coe_injective L₁ L₂ h := by cases L₁; cases L₂; congr

/-- Partial order on `IntermediateLogic` by inclusion. -/
instance instPartialOrder : PartialOrder IntermediateLogic := .ofSetLike IntermediateLogic
variable {L L₁ L₂ : IntermediateLogic} {φ ψ : IntFormula ℕ} {S T : Set (IntFormula ℕ)}
@[ext] lemma ext (h : ∀ χ, χ ∈ L₁ ↔ χ ∈ L₂) : L₁ = L₂ := SetLike.ext h

lemma coe_inj : (L₁ : Set (IntFormula ℕ)) = L₂ ↔ L₁ = L₂ := SetLike.coe_set_eq

lemma intProvable_mem (L : IntermediateLogic) (h : IntProvable ∅ φ) : φ ∈ L := L.intProvable_mem' h

lemma mp_mem (L : IntermediateLogic) (h₁ : φ.imp ψ ∈ L) (h₂ : φ ∈ L) : ψ ∈ L := L.mp_mem' h₁ h₂

lemma bind_mem (L : IntermediateLogic) (h : φ ∈ L) (σ : ℕ → IntFormula ℕ) : φ.bind σ ∈ L :=
  L.bind_mem' h σ

lemma map_mem (L : IntermediateLogic) (h : φ ∈ L) (f : ℕ → ℕ) : φ.map f ∈ L :=
  IntFormula.map_eq_bind f φ ▸ L.bind_mem h (IntFormula.var ∘ f)

@[simp] lemma top_mem (L : IntermediateLogic) : (IntFormula.top : IntFormula ℕ) ∈ L :=
  L.intProvable_mem IntProvable.top

/-- Intuitionistic provability from an intermediate logic `L` coincides with membership in `L`. -/
@[simp, grind =] theorem intProvable_iff_mem (L : IntermediateLogic) :
    IntProvable (L : Set (IntFormula ℕ)) φ ↔ φ ∈ L := by
  refine ⟨fun h ↦ ?_, IntProvable.hyp⟩
  induction h with
  | hyp hm => exact hm
  | mp _ _ ih₁ ih₂ => exact L.mp_mem ih₁ ih₂
  | axI1 a b => exact L.intProvable_mem (.axI1 a b)
  | axI2 a b c => exact L.intProvable_mem (.axI2 a b c)
  | axC1 a b => exact L.intProvable_mem (.axC1 a b)
  | axC2 a b => exact L.intProvable_mem (.axC2 a b)
  | axC3 a b => exact L.intProvable_mem (.axC3 a b)
  | axD1 a b => exact L.intProvable_mem (.axD1 a b)
  | axD2 a b => exact L.intProvable_mem (.axD2 a b)
  | axD3 a b c => exact L.intProvable_mem (.axD3 a b c)
  | axEFQ a => exact L.intProvable_mem (.axEFQ a)
end IntermediateLogic

/-- Intuitionistic propositional logic $\mathrm{IPC}$ as an `IntermediateLogic`. -/
def ipcLogic : IntermediateLogic :=
  ⟨{φ : IntFormula ℕ | IntProvable ∅ φ}, fun _ h ↦ h, fun _ _ h₁ h₂ ↦ .mp h₁ h₂,
    fun _ h σ ↦ by simpa using h.bind σ⟩

lemma ipcLogic_def : (ipcLogic : Set (IntFormula ℕ)) = {φ | IntProvable ∅ φ} := rfl

@[simp, grind =] lemma mem_ipcLogic_iff {φ : IntFormula ℕ} :
    φ ∈ ipcLogic ↔ IntProvable ∅ φ := Iff.rfl

/-- Classical propositional logic $\mathrm{CPC}$ as an `IntermediateLogic`. -/
def cpcLogic : IntermediateLogic :=
  ⟨{φ : IntFormula ℕ | ClassicIntProvable ∅ φ}, fun _ h ↦ h.toClassic,
    fun _ _ h₁ h₂ ↦ .mp h₁ h₂, fun _ h σ ↦ by simpa using h.bind σ⟩

lemma cpcLogic_def : (cpcLogic : Set (IntFormula ℕ)) = {φ | ClassicIntProvable ∅ φ} := rfl

@[simp, grind =] lemma mem_cpcLogic_iff {φ : IntFormula ℕ} :
    φ ∈ cpcLogic ↔ ClassicIntProvable ∅ φ := Iff.rfl

/-- Membership in `cpcLogic` is equivalent to algebraic validity in `Bool`. -/
theorem mem_cpcLogic_iff_heytingValid_bool {φ : IntFormula ℕ} :
    φ ∈ cpcLogic ↔ HeytingValid Bool φ := (heytingValid_bool_iff_classicIntProvable φ).symm

namespace IntermediateLogic
/-- The inconsistent superintuitionistic logic `⊤ = Set.univ`. -/
instance instTop : Top IntermediateLogic :=
  ⟨⟨Set.univ, fun _ _ ↦ trivial, fun _ _ _ _ ↦ trivial, fun _ _ _ ↦ trivial⟩⟩

/-- The smallest intermediate logic `⊥ = ipcLogic`. -/
instance instBot : Bot IntermediateLogic := ⟨ipcLogic⟩

/-- Binary intersection of intermediate logics. -/
instance instInf : Min IntermediateLogic where
  min L₁ L₂ := ⟨(L₁ : Set (IntFormula ℕ)) ∩ L₂,
    fun _ h ↦ ⟨L₁.intProvable_mem h, L₂.intProvable_mem h⟩,
    fun _ _ h₁ h₂ ↦ ⟨L₁.mp_mem h₁.1 h₂.1, L₂.mp_mem h₁.2 h₂.2⟩,
    fun _ h σ ↦ ⟨L₁.bind_mem h.1 σ, L₂.bind_mem h.2 σ⟩⟩

/-- Arbitrary intersection of intermediate logics. -/
instance instInfSet : InfSet IntermediateLogic where
  sInf 𝒮 := ⟨⋂ L ∈ 𝒮, (L : Set (IntFormula ℕ)),
    fun _ h ↦ Set.mem_iInter₂.mpr fun L _ ↦ L.intProvable_mem h,
    fun _ _ h₁ h₂ ↦ Set.mem_iInter₂.mpr fun L hL ↦
      L.mp_mem (Set.mem_iInter₂.mp h₁ L hL) (Set.mem_iInter₂.mp h₂ L hL),
    fun _ h σ ↦ Set.mem_iInter₂.mpr fun L hL ↦ L.bind_mem (Set.mem_iInter₂.mp h L hL) σ⟩

/-- Inhabited instance on `IntermediateLogic` via `⊥ = ipcLogic`. -/
instance instInhabited : Inhabited IntermediateLogic := ⟨⊥⟩
section LatticeAPI
variable {L L₁ L₂ : IntermediateLogic} {𝒮 : Set IntermediateLogic} {φ : IntFormula ℕ}
@[simp, norm_cast] lemma coe_top : ((⊤ : IntermediateLogic) : Set (IntFormula ℕ)) = Set.univ := rfl

lemma bot_eq_ipcLogic : (⊥ : IntermediateLogic) = ipcLogic := rfl

@[simp, norm_cast] lemma coe_inf (L₁ L₂ : IntermediateLogic) :
    ((L₁ ⊓ L₂ : IntermediateLogic) : Set (IntFormula ℕ)) = (L₁ : Set (IntFormula ℕ)) ∩ L₂ := rfl

@[simp, norm_cast] lemma coe_sInf (𝒮 : Set IntermediateLogic) :
    ((sInf 𝒮 : IntermediateLogic) : Set (IntFormula ℕ)) = ⋂ L ∈ 𝒮, (L : Set (IntFormula ℕ)) := rfl

@[simp] lemma mem_top (φ : IntFormula ℕ) : φ ∈ (⊤ : IntermediateLogic) := trivial

@[simp] lemma mem_bot : φ ∈ (⊥ : IntermediateLogic) ↔ IntProvable ∅ φ := Iff.rfl

@[simp] lemma mem_inf : φ ∈ L₁ ⊓ L₂ ↔ φ ∈ L₁ ∧ φ ∈ L₂ := Iff.rfl

@[simp] lemma mem_sInf : φ ∈ sInf 𝒮 ↔ ∀ L ∈ 𝒮, φ ∈ L := by
  rw [← SetLike.mem_coe, coe_sInf, Set.mem_iInter₂]; rfl
end LatticeAPI
/-- Complete lattice structure on `IntermediateLogic`. -/
instance instCompleteLattice : CompleteLattice IntermediateLogic where
  bot := ⊥; bot_le L _ h := L.intProvable_mem h; top := ⊤; le_top _ _ _ := trivial
  inf := (· ⊓ ·); le_inf _ _ _ h₁ h₂ _ h := ⟨h₁ h, h₂ h⟩
  inf_le_left _ _ _ := And.left; inf_le_right _ _ _ := And.right
  __ := completeLatticeOfInf IntermediateLogic
      fun _ ↦ IsGLB.of_image SetLike.coe_subset_coe isGLB_biInf

/-- Consistency of an `IntermediateLogic`: falsum `IntFormula.bot` is not a theorem. -/
def IsConsistent (L : IntermediateLogic) : Prop := IntFormula.bot ∉ L

lemma isConsistent_def (L : IntermediateLogic) : L.IsConsistent = (IntFormula.bot ∉ L) := rfl

@[simp, grind =] lemma isConsistent_iff {L : IntermediateLogic} :
    L.IsConsistent ↔ IntFormula.bot ∉ L := Iff.rfl

/-- Explosion: if `IntFormula.bot ∈ L`, then `L = ⊤`. -/
theorem eq_top_of_bot_mem {L : IntermediateLogic} (h : IntFormula.bot ∈ L) : L = ⊤ :=
  ext fun φ ↦ ⟨fun _ ↦ trivial, fun _ ↦ L.mp_mem (L.intProvable_mem (.axEFQ φ)) h⟩

/-- An `IntermediateLogic` is consistent iff it is not `⊤`. -/
theorem isConsistent_iff_ne_top {L : IntermediateLogic} : L.IsConsistent ↔ L ≠ ⊤ :=
  ⟨fun h ht ↦ h (ht ▸ mem_top .bot), fun hne hbot ↦ hne (eq_top_of_bot_mem hbot)⟩

/-- `ipcLogic` is consistent. -/
theorem isConsistent_ipcLogic : ipcLogic.IsConsistent := IntProvable.not_intProvable_empty_bot

/-- `cpcLogic` is consistent. -/
theorem isConsistent_cpcLogic : cpcLogic.IsConsistent :=
  ClassicIntProvable.not_classicIntProvable_empty_bot

/-- The inconsistent logic `⊤` is not consistent. -/
theorem not_isConsistent_top : ¬ (⊤ : IntermediateLogic).IsConsistent := fun h ↦ h (mem_top .bot)

/-- The smallest `IntermediateLogic` containing `S : Set (IntFormula ℕ)`. -/
def closure (S : Set (IntFormula ℕ)) : IntermediateLogic := sInf {L : IntermediateLogic | S ⊆ L}
section ClosureAPI
variable {S T : Set (IntFormula ℕ)} {L : IntermediateLogic} {φ : IntFormula ℕ}
lemma closure_def (S : Set (IntFormula ℕ)) :
    closure S = sInf {L : IntermediateLogic | S ⊆ L} := rfl

lemma mem_closure : φ ∈ closure S ↔ ∀ ⦃L : IntermediateLogic⦄, S ⊆ L → φ ∈ L := mem_sInf

@[simp] lemma subset_closure (S : Set (IntFormula ℕ)) : S ⊆ closure S :=
  fun _ hφ ↦ mem_closure.mpr fun _ hL ↦ hL hφ

lemma mem_closure_of_mem (hφ : φ ∈ S) : φ ∈ closure S := subset_closure S hφ

@[simp] theorem closure_le : closure S ≤ L ↔ S ⊆ L := ⟨(subset_closure S).trans, fun h ↦ sInf_le h⟩

/-- `IntermediateLogic.closure` is monotone. -/
theorem closure_mono (hST : S ⊆ T) : closure S ≤ closure T :=
  closure_le.mpr (hST.trans (subset_closure T))

@[simp] theorem closure_coe (L : IntermediateLogic) : closure (L : Set (IntFormula ℕ)) = L :=
  le_antisymm (closure_le.mpr Set.Subset.rfl) (subset_closure L)
end ClosureAPI
/-- Galois insertion between `IntermediateLogic.closure` and coercion to `Set (IntFormula ℕ)`. -/
def gi : GaloisInsertion closure (↑) where
  choice s hs :=
    let heq : (closure s : Set (IntFormula ℕ)) = s := Set.Subset.antisymm hs (subset_closure s)
    ⟨s, heq ▸ (closure s).intProvable_mem', heq ▸ (closure s).mp_mem', heq ▸ (closure s).bind_mem'⟩
  gc _ _ := closure_le
  le_l_u L := subset_closure (L : Set (IntFormula ℕ))
  choice_eq s hs := SetLike.coe_injective (Set.Subset.antisymm hs (subset_closure s)).symm

/-- Hilbert characterization of `IntermediateLogic.closure S` via substitution instances of `S`. -/
theorem mem_closure_iff_intProvable (S : Set (IntFormula ℕ)) (χ : IntFormula ℕ) :
    χ ∈ closure S ↔
      IntProvable {ψ : IntFormula ℕ | ∃ φ ∈ S, ∃ σ : ℕ → IntFormula ℕ, ψ = φ.bind σ} χ := by
  let substS := {ψ : IntFormula ℕ | ∃ φ ∈ S, ∃ σ : ℕ → IntFormula ℕ, ψ = φ.bind σ}
  let L : IntermediateLogic :=
    ⟨{θ | IntProvable substS θ}, fun _ h ↦ h.mono (Set.empty_subset _),
      fun _ _ h₁ h₂ ↦ .mp h₁ h₂, fun _ h τ ↦ (h.bind τ).mono <| by
        rintro _ ⟨_, ⟨φ, hφ, σ, rfl⟩, rfl⟩
        exact ⟨φ, hφ, fun n ↦ (σ n).bind τ, IntFormula.bind_bind τ σ φ⟩⟩
  refine ⟨fun h ↦ (closure_le (L := L)).mpr
      (fun φ hφ ↦ IntProvable.hyp ⟨φ, hφ, IntFormula.var, (IntFormula.bind_pure φ).symm⟩) h,
    fun h ↦ (intProvable_iff_mem (closure S)).mp (h.mono ?_)⟩
  rintro _ ⟨φ, hφ, σ, rfl⟩; exact (closure S).bind_mem (mem_closure_of_mem hφ) σ
end IntermediateLogic

/-- The logic `{φ | HeytingValid H φ}` of a bundled Heyting algebra `H : HeytAlg.{u}`. -/
def HeytAlg.logic (H : HeytAlg.{u}) : IntermediateLogic :=
  ⟨{φ : IntFormula ℕ | HeytingValid H φ}, fun _ h ↦ HeytingValid.of_intProvable h,
    fun _ _ h₁ h₂ ↦ h₁.mp h₂, fun _ h σ ↦ h.bind σ⟩

lemma HeytAlg.logic_def (H : HeytAlg.{u}) :
    (H.logic : Set (IntFormula ℕ)) = {φ : IntFormula ℕ | HeytingValid H φ} := rfl

@[simp, grind =] lemma HeytAlg.mem_logic_iff {H : HeytAlg.{u}} {φ : IntFormula ℕ} :
    φ ∈ H.logic ↔ HeytingValid H φ := Iff.rfl

/-- The logic of `HeytAlg.of Bool` is `cpcLogic`. -/
@[simp] theorem HeytAlg.logic_bool : (HeytAlg.of Bool).logic = cpcLogic :=
  IntermediateLogic.ext fun φ ↦ heytingValid_bool_iff_classicIntProvable φ

namespace HeytingClass
/-- The logic `{φ | HeytingClassValid C φ}` of a class `C : Set HeytAlg.{0}`. -/
def logic (C : Set HeytAlg.{0}) : IntermediateLogic :=
  ⟨{φ : IntFormula ℕ | HeytingClassValid C φ}, fun _ h _ _ ↦ HeytingValid.of_intProvable h,
    fun _ _ h₁ h₂ H hH ↦ (h₁ H hH).mp (h₂ H hH), fun _ h σ H hH ↦ (h H hH).bind σ⟩

lemma logic_def (C : Set HeytAlg.{0}) :
    (logic C : Set (IntFormula ℕ)) = {φ : IntFormula ℕ | HeytingClassValid C φ} := rfl

@[simp, grind =] lemma mem_logic_iff {C : Set HeytAlg.{0}} {φ : IntFormula ℕ} :
    φ ∈ logic C ↔ HeytingClassValid C φ := Iff.rfl
end HeytingClass

/-- Every formula `φ ∈ L` is algebraically valid in `IntLindenbaum (L : Set (IntFormula ℕ))`. -/
theorem IntLindenbaum.heytingValid_of_mem (L : IntermediateLogic) {φ : IntFormula ℕ}
    (hφ : φ ∈ L) : HeytingValid (IntLindenbaum (L : Set (IntFormula ℕ))) φ := fun v ↦ by
  let Γ : Set (IntFormula ℕ) := L
  let σ : ℕ → IntFormula ℕ := fun n ↦ Classical.choose (IntLindenbaum.surjective_mk Γ (v n))
  have hv : v = fun n ↦ IntLindenbaum.mk Γ (σ n) :=
    funext fun n ↦ (Classical.choose_spec (IntLindenbaum.surjective_mk Γ (v n))).symm
  rw [hv, show φ.eval (fun n ↦ IntLindenbaum.mk Γ (σ n)) = IntLindenbaum.mk Γ (φ.bind σ) by
    rw [← IntLindenbaum.eval_mk_var (φ.bind σ), IntFormula.eval_bind]
    exact IntFormula.eval_congr fun n _ ↦ (IntLindenbaum.eval_mk_var (σ n)).symm,
    IntLindenbaum.mk_eq_top_iff, IntermediateLogic.intProvable_iff_mem]
  exact L.bind_mem hφ σ

/-- An intermediate logic `L` is consistent if and only if `L ≤ cpcLogic`. -/
theorem IntermediateLogic.isConsistent_iff_le_cpcLogic {L : IntermediateLogic} :
    L.IsConsistent ↔ L ≤ cpcLogic := by
  refine ⟨fun hcons φ hφ ↦ ?_, fun hle hbot ↦ isConsistent_cpcLogic (hle hbot)⟩
  have hnontriv : Nontrivial (IntLindenbaum (L : Set (IntFormula ℕ))) :=
    (IntLindenbaum.nontrivial_iff_not_intProvable_bot _).mpr <| by
      rwa [IntermediateLogic.intProvable_iff_mem]
  obtain ⟨_, hf⟩ := HeytingAlgebra.exists_surjective_hom_bool
    (IntLindenbaum (L : Set (IntFormula ℕ)))
  exact mem_cpcLogic_iff_heytingValid_bool.mpr
    ((IntLindenbaum.heytingValid_of_mem L hφ).of_surjective hf)

/-- `cpcLogic` is the unique coatom of the complete lattice `IntermediateLogic`. -/
theorem isCoatom_cpcLogic : IsCoatom cpcLogic :=
  ⟨IntermediateLogic.isConsistent_iff_ne_top.mp IntermediateLogic.isConsistent_cpcLogic,
    fun _ hlt ↦ by
      by_contra hne
      exact not_le_of_gt hlt (IntermediateLogic.isConsistent_iff_le_cpcLogic.mp
        (IntermediateLogic.isConsistent_iff_ne_top.mpr hne))⟩

/-! ### Varieties of Heyting Algebras and Birkhoff–Lindenbaum Duality -/

/-- A class `V : Set HeytAlg.{0}` is a Heyting variety if it is closed under order isomorphisms
(`I`), subalgebras via injective `HeytingHom` (`S`), homomorphic images via surjective `HeytingHom`
(`H`), and `Type 0`-indexed products (`P`). -/
def IsHeytingVariety (V : Set HeytAlg.{0}) : Prop :=
  (∀ ⦃A B : HeytAlg.{0}⦄, A ∈ V → Nonempty (A ≃o B) → B ∈ V) ∧
  (∀ ⦃A B : HeytAlg.{0}⦄ (f : HeytingHom A B), Function.Injective f → B ∈ V → A ∈ V) ∧
  (∀ ⦃A B : HeytAlg.{0}⦄ (f : HeytingHom A B), Function.Surjective f → A ∈ V → B ∈ V) ∧
  (∀ {ι : Type} (F : ι → HeytAlg.{0}), (∀ i, F i ∈ V) → HeytAlg.of (∀ i, F i) ∈ V)

lemma isHeytingVariety_def (V : Set HeytAlg.{0}) : IsHeytingVariety V =
    ((∀ ⦃A B : HeytAlg.{0}⦄, A ∈ V → Nonempty (A ≃o B) → B ∈ V) ∧
     (∀ ⦃A B : HeytAlg.{0}⦄ (f : HeytingHom A B), Function.Injective f → B ∈ V → A ∈ V) ∧
     (∀ ⦃A B : HeytAlg.{0}⦄ (f : HeytingHom A B), Function.Surjective f → A ∈ V → B ∈ V) ∧
     (∀ {ι : Type} (F : ι → HeytAlg.{0}), (∀ i, F i ∈ V) → HeytAlg.of (∀ i, F i) ∈ V)) := rfl

@[simp, grind =] lemma isHeytingVariety_iff {V : Set HeytAlg.{0}} : IsHeytingVariety V ↔
    (∀ ⦃A B : HeytAlg.{0}⦄, A ∈ V → Nonempty (A ≃o B) → B ∈ V) ∧
    (∀ ⦃A B : HeytAlg.{0}⦄ (f : HeytingHom A B), Function.Injective f → B ∈ V → A ∈ V) ∧
    (∀ ⦃A B : HeytAlg.{0}⦄ (f : HeytingHom A B), Function.Surjective f → A ∈ V → B ∈ V) ∧
    (∀ {ι : Type} (F : ι → HeytAlg.{0}), (∀ i, F i ∈ V) → HeytAlg.of (∀ i, F i) ∈ V) := Iff.rfl

/-- Non-vacuity witness: `Set.univ : Set HeytAlg.{0}` is a Heyting variety. -/
theorem isHeytingVariety_univ : IsHeytingVariety (Set.univ : Set HeytAlg.{0}) :=
  ⟨fun _ _ _ _ ↦ trivial, fun _ _ _ _ _ ↦ trivial, fun _ _ _ _ _ ↦ trivial, fun _ _ ↦ trivial⟩

/-- Non-tautology witness: `{HeytAlg.of Bool}` is not a Heyting variety (omits empty product). -/
theorem not_isHeytingVariety_singleton_bool :
    ¬ IsHeytingVariety ({HeytAlg.of Bool} : Set HeytAlg.{0}) := fun h ↦ by
  have hmem : HeytAlg.of (∀ _ : Empty, Bool) ∈ ({HeytAlg.of Bool} : Set HeytAlg.{0}) :=
    h.2.2.2 (fun _ : Empty ↦ HeytAlg.of Bool) (fun i ↦ Empty.elim i)
  have heq : (∀ _ : Empty, Bool) = Bool := congrArg HeytAlg.carrier (Set.mem_singleton_iff.mp hmem)
  exact Bool.false_ne_true
    ((heq ▸ (inferInstance : Subsingleton (∀ _ : Empty, Bool))).elim false true)

/-- A bundled variety of Heyting algebras in `Type 0` (closed under `I`, `S`, `H`, and `P`). -/
structure HeytingVariety where
  /-- Underlying class of Heyting algebras. -/
  carrier : Set HeytAlg.{0}
  /-- Closed under order isomorphisms. -/
  iso_mem' : ∀ ⦃A B : HeytAlg.{0}⦄, A ∈ carrier → Nonempty (A ≃o B) → B ∈ carrier
  /-- Closed under subalgebras (via injective `HeytingHom`). -/
  sub_mem' : ∀ ⦃A B : HeytAlg.{0}⦄ (f : HeytingHom A B),
    Function.Injective f → B ∈ carrier → A ∈ carrier
  /-- Closed under homomorphic images (via surjective `HeytingHom`). -/
  hom_mem' : ∀ ⦃A B : HeytAlg.{0}⦄ (f : HeytingHom A B),
    Function.Surjective f → A ∈ carrier → B ∈ carrier
  /-- Closed under `Type 0`-indexed direct products. -/
  pi_mem' : ∀ {ι : Type} (F : ι → HeytAlg.{0}),
    (∀ i, F i ∈ carrier) → HeytAlg.of (∀ i, F i) ∈ carrier

namespace HeytingVariety
/-- Construct a `HeytingVariety` from a class and an `IsHeytingVariety` proof. -/
def ofSet (s : Set HeytAlg.{0}) (hs : IsHeytingVariety s) : HeytingVariety :=
  ⟨s, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩

/-- `SetLike` instance on `HeytingVariety`. -/
instance instSetLike : SetLike HeytingVariety HeytAlg.{0} where
  coe V := V.carrier
  coe_injective V₁ V₂ h := by cases V₁; cases V₂; congr

/-- Partial order on `HeytingVariety` by class inclusion. -/
instance instPartialOrder : PartialOrder HeytingVariety := .ofSetLike HeytingVariety
section BasicAPI
variable {V V₁ V₂ : HeytingVariety} {A B H : HeytAlg.{0}} {s : Set HeytAlg.{0}}
@[ext] lemma ext (h : ∀ H, H ∈ V₁ ↔ H ∈ V₂) : V₁ = V₂ := SetLike.ext h

lemma coe_inj : (V₁ : Set HeytAlg.{0}) = V₂ ↔ V₁ = V₂ := SetLike.coe_set_eq

@[simp, norm_cast] lemma coe_ofSet (hs : IsHeytingVariety s) :
    (ofSet s hs : Set HeytAlg.{0}) = s := rfl

@[simp] lemma mem_ofSet (hs : IsHeytingVariety s) : H ∈ ofSet s hs ↔ H ∈ s := Iff.rfl

lemma isHeytingVariety (V : HeytingVariety) : IsHeytingVariety (V : Set HeytAlg.{0}) :=
  ⟨V.iso_mem', V.sub_mem', V.hom_mem', V.pi_mem'⟩

lemma iso_mem (V : HeytingVariety) (hA : A ∈ V) (e : A ≃o B) : B ∈ V := V.iso_mem' hA ⟨e⟩

lemma sub_mem (V : HeytingVariety) (f : HeytingHom A B) (hf : Function.Injective f) (hB : B ∈ V) :
    A ∈ V := V.sub_mem' f hf hB

lemma subalgebra_mem (V : HeytingVariety) (S : HeytingSubalgebra A) (hA : A ∈ V) :
    HeytAlg.of S ∈ V := V.sub_mem S.subtype S.subtype_injective hA

lemma hom_mem (V : HeytingVariety) (f : HeytingHom A B) (hf : Function.Surjective f) (hA : A ∈ V) :
    B ∈ V := V.hom_mem' f hf hA

lemma quotient_mem (V : HeytingVariety) (F : Order.PFilter A) (hA : A ∈ V) :
    HeytAlg.of F.HeytingQuotient ∈ V := V.hom_mem F.heytingMk F.heytingMk_surjective hA

lemma pi_mem (V : HeytingVariety) {ι : Type} (F : ι → HeytAlg.{0}) (hF : ∀ i, F i ∈ V) :
    HeytAlg.of (∀ i, F i) ∈ V := V.pi_mem' F hF
end BasicAPI
/-- Every `HeytingVariety` contains every subsingleton (trivial) Heyting algebra. -/
theorem subsingleton_mem (V : HeytingVariety) (A : HeytAlg.{0}) [Subsingleton A] : A ∈ V := by
  have hempty : HeytAlg.of (∀ i : Empty, (Empty.elim i : HeytAlg.{0})) ∈ V :=
    V.pi_mem (fun i : Empty ↦ Empty.elim i) (fun i ↦ Empty.elim i)
  exact V.iso_mem hempty
    { toFun := fun _ ↦ ⊤, invFun := fun _ i ↦ Empty.elim i,
      left_inv := fun _ ↦ Subsingleton.elim _ _, right_inv := fun _ ↦ Subsingleton.elim _ _,
      map_rel_iff' := fun {x y} ↦ by have : x = y := Subsingleton.elim x y; subst this; simp }

/-- The largest Heyting variety `⊤ = Set.univ` (all Heyting algebras). -/
instance instTop : Top HeytingVariety := ⟨ofSet Set.univ isHeytingVariety_univ⟩

/-- The trivial Heyting variety `⊥ = {A | Subsingleton A}`. -/
instance instBot : Bot HeytingVariety where
  bot :=
    { carrier := {A : HeytAlg.{0} | Subsingleton A}
      iso_mem' _ _ hA h := let ⟨e⟩ := h; let _ : Subsingleton _ := hA; e.symm.injective.subsingleton
      sub_mem' _ _ _ hf hB := let _ : Subsingleton _ := hB; hf.subsingleton
      hom_mem' _ _ _ hf hA := ⟨fun x y ↦ by
        obtain ⟨a, rfl⟩ := hf x; obtain ⟨b, rfl⟩ := hf y
        exact congrArg _ (@Subsingleton.elim _ hA a b)⟩
      pi_mem' {_} _ hF := ⟨fun x y ↦ funext fun i ↦ @Subsingleton.elim _ (hF i) (x i) (y i)⟩ }

/-- Binary intersection of Heyting varieties. -/
instance instInf : Min HeytingVariety where
  min V₁ V₂ := ⟨(V₁ : Set HeytAlg.{0}) ∩ V₂,
    fun _ _ h e ↦ ⟨V₁.iso_mem' h.1 e, V₂.iso_mem' h.2 e⟩,
    fun _ _ f hf h ↦ ⟨V₁.sub_mem' f hf h.1, V₂.sub_mem' f hf h.2⟩,
    fun _ _ f hf h ↦ ⟨V₁.hom_mem' f hf h.1, V₂.hom_mem' f hf h.2⟩,
    fun F hF ↦ ⟨V₁.pi_mem' F fun i ↦ (hF i).1, V₂.pi_mem' F fun i ↦ (hF i).2⟩⟩

/-- Arbitrary intersection of Heyting varieties. -/
instance instInfSet : InfSet HeytingVariety where
  sInf 𝒮 := ⟨⋂ V ∈ 𝒮, (V : Set HeytAlg.{0}),
    fun _ _ h e ↦ Set.mem_iInter₂.mpr fun V hV ↦ V.iso_mem' (Set.mem_iInter₂.mp h V hV) e,
    fun _ _ f hf h ↦ Set.mem_iInter₂.mpr fun V hV ↦ V.sub_mem' f hf (Set.mem_iInter₂.mp h V hV),
    fun _ _ f hf h ↦ Set.mem_iInter₂.mpr fun V hV ↦ V.hom_mem' f hf (Set.mem_iInter₂.mp h V hV),
    fun F hF ↦ Set.mem_iInter₂.mpr fun V hV ↦ V.pi_mem' F fun i ↦ Set.mem_iInter₂.mp (hF i) V hV⟩

/-- Inhabited instance on `HeytingVariety` via `⊥`. -/
instance instInhabited : Inhabited HeytingVariety := ⟨⊥⟩
section LatticeAPI
variable {V₁ V₂ : HeytingVariety} {𝒮 : Set HeytingVariety} {H : HeytAlg.{0}}
@[simp, norm_cast] lemma coe_top : ((⊤ : HeytingVariety) : Set HeytAlg.{0}) = Set.univ := rfl

@[simp, norm_cast] lemma coe_bot :
    ((⊥ : HeytingVariety) : Set HeytAlg.{0}) = {A : HeytAlg.{0} | Subsingleton A} := rfl

@[simp, norm_cast] lemma coe_inf (V₁ V₂ : HeytingVariety) :
    ((V₁ ⊓ V₂ : HeytingVariety) : Set HeytAlg.{0}) = (V₁ : Set HeytAlg.{0}) ∩ V₂ := rfl

@[simp, norm_cast] lemma coe_sInf (𝒮 : Set HeytingVariety) :
    ((sInf 𝒮 : HeytingVariety) : Set HeytAlg.{0}) = ⋂ V ∈ 𝒮, (V : Set HeytAlg.{0}) := rfl

@[simp] lemma mem_top (H : HeytAlg.{0}) : H ∈ (⊤ : HeytingVariety) := trivial

@[simp] lemma mem_bot : H ∈ (⊥ : HeytingVariety) ↔ Subsingleton H := Iff.rfl

@[simp] lemma mem_inf : H ∈ V₁ ⊓ V₂ ↔ H ∈ V₁ ∧ H ∈ V₂ := Iff.rfl

@[simp] lemma mem_sInf : H ∈ sInf 𝒮 ↔ ∀ V ∈ 𝒮, H ∈ V := by
  rw [← SetLike.mem_coe, coe_sInf, Set.mem_iInter₂]; rfl
end LatticeAPI
/-- Complete lattice structure on `HeytingVariety`. -/
instance instCompleteLattice : CompleteLattice HeytingVariety where
  bot := ⊥; bot_le V A hA := @subsingleton_mem V A hA; top := ⊤; le_top _ _ _ := trivial
  inf := (· ⊓ ·); le_inf _ _ _ h₁ h₂ _ h := ⟨h₁ h, h₂ h⟩
  inf_le_left _ _ _ := And.left; inf_le_right _ _ _ := And.right
  __ := completeLatticeOfInf HeytingVariety
      fun _ ↦ IsGLB.of_image SetLike.coe_subset_coe isGLB_biInf

/-- The smallest `HeytingVariety` containing a class `C : Set HeytAlg.{0}`. -/
def closure (C : Set HeytAlg.{0}) : HeytingVariety := sInf {V : HeytingVariety | C ⊆ V}
section ClosureAPI
variable {C D : Set HeytAlg.{0}} {V : HeytingVariety} {H : HeytAlg.{0}}
lemma closure_def (C : Set HeytAlg.{0}) : closure C = sInf {V : HeytingVariety | C ⊆ V} := rfl

lemma mem_closure : H ∈ closure C ↔ ∀ ⦃V : HeytingVariety⦄, C ⊆ V → H ∈ V := mem_sInf

@[simp] lemma subset_closure (C : Set HeytAlg.{0}) : C ⊆ closure C :=
  fun _ hH ↦ mem_closure.mpr fun _ hV ↦ hV hH

lemma mem_closure_of_mem (hH : H ∈ C) : H ∈ closure C := subset_closure C hH

@[simp] theorem closure_le : closure C ≤ V ↔ C ⊆ V := ⟨(subset_closure C).trans, fun h ↦ sInf_le h⟩

/-- `HeytingVariety.closure` is monotone. -/
theorem closure_mono (hCD : C ⊆ D) : closure C ≤ closure D :=
  closure_le.mpr (hCD.trans (subset_closure D))

@[simp] theorem closure_coe (V : HeytingVariety) : closure (V : Set HeytAlg.{0}) = V :=
  le_antisymm (closure_le.mpr Set.Subset.rfl) (subset_closure V)
end ClosureAPI
/-- Galois insertion between `HeytingVariety.closure` and coercion to `Set HeytAlg.{0}`. -/
def gi : GaloisInsertion closure (↑) where
  choice s hs :=
    let heq : (closure s : Set HeytAlg.{0}) = s := Set.Subset.antisymm hs (subset_closure s)
    ⟨s, heq ▸ (closure s).iso_mem', heq ▸ (closure s).sub_mem',
      heq ▸ (closure s).hom_mem', heq ▸ (closure s).pi_mem'⟩
  gc _ _ := closure_le
  le_l_u V := subset_closure (V : Set HeytAlg.{0})
  choice_eq s hs := SetLike.coe_injective (Set.Subset.antisymm hs (subset_closure s)).symm
end HeytingVariety

/-- The variety of Heyting algebras validating an intermediate logic `L`. -/
def IntermediateLogic.toVariety (L : IntermediateLogic) : HeytingVariety where
  carrier := {H : HeytAlg.{0} | ∀ φ ∈ L, HeytingValid H φ}
  iso_mem' _ _ hA h φ hφ := let ⟨e⟩ := h; (e.heytingValid_iff φ).mp (hA φ hφ)
  sub_mem' _ _ _ hf hB φ hφ := (hB φ hφ).of_injective hf
  hom_mem' _ _ _ hf hA φ hφ := (hA φ hφ).of_surjective hf
  pi_mem' {_} _ hF φ hφ := (heytingValid_pi_iff φ).mpr fun i ↦ hF i φ hφ

lemma IntermediateLogic.toVariety_def (L : IntermediateLogic) :
    (L.toVariety : Set HeytAlg.{0}) = {H : HeytAlg.{0} | ∀ φ ∈ L, HeytingValid H φ} := rfl

@[simp, grind =] lemma IntermediateLogic.mem_toVariety_iff {L : IntermediateLogic}
    {H : HeytAlg.{0}} : H ∈ L.toVariety ↔ ∀ φ ∈ L, HeytingValid H φ := Iff.rfl

/-- `IntermediateLogic.toVariety` is antitone. -/
theorem IntermediateLogic.toVariety_antitone : Antitone IntermediateLogic.toVariety :=
  fun _ _ hle _ hH φ hφ ↦ hH φ (hle hφ)

/-- The intermediate logic validated by a Heyting variety `V`. -/
def HeytingVariety.toLogic (V : HeytingVariety) : IntermediateLogic :=
  HeytingClass.logic (V : Set HeytAlg.{0})

lemma HeytingVariety.toLogic_def (V : HeytingVariety) :
    V.toLogic = HeytingClass.logic (V : Set HeytAlg.{0}) := rfl

@[simp, grind =] lemma HeytingVariety.mem_toLogic_iff {V : HeytingVariety} {φ : IntFormula ℕ} :
    φ ∈ V.toLogic ↔ HeytingClassValid V φ := Iff.rfl

/-- `HeytingVariety.toLogic` is antitone. -/
theorem HeytingVariety.toLogic_antitone : Antitone HeytingVariety.toLogic :=
  fun _ _ hle _ hφ H hH ↦ hφ H (hle hH)

/-- **Algebraic completeness**: `φ ∈ L` iff `φ` is valid across all algebras in `L.toVariety`. -/
theorem IntermediateLogic.mem_iff_heytingClassValid_toVariety (L : IntermediateLogic)
    (φ : IntFormula ℕ) : φ ∈ L ↔ HeytingClassValid L.toVariety φ := by
  refine ⟨fun hφ H hH ↦ hH φ hφ, fun hval ↦ ?_⟩
  let H : HeytAlg.{0} := HeytAlg.of (IntLindenbaum (L : Set (IntFormula ℕ)))
  have hHL : H ∈ L.toVariety := fun ψ hψ ↦ IntLindenbaum.heytingValid_of_mem L hψ
  have htop := hval H hHL (fun n ↦ IntLindenbaum.mk (L : Set (IntFormula ℕ)) (.var n))
  rwa [IntLindenbaum.eval_mk_var, IntLindenbaum.mk_eq_top_iff, intProvable_iff_mem] at htop

/-- Round-trip identity `L.toVariety.toLogic = L`. -/
@[simp] theorem IntermediateLogic.toLogic_toVariety (L : IntermediateLogic) :
    L.toVariety.toLogic = L :=
  IntermediateLogic.ext fun φ ↦ (L.mem_iff_heytingClassValid_toVariety φ).symm

/-- **Birkhoff Definability Theorem** for Heyting varieties: `H ∈ V` iff `H` models `V.toLogic`. -/
theorem HeytingVariety.mem_iff_models_toLogic (V : HeytingVariety) (H : HeytAlg.{0}) :
    H ∈ V ↔ ∀ φ ∈ V.toLogic, HeytingValid H φ := by
  classical
  refine ⟨fun hH φ hφ ↦ hφ H hH, fun hH ↦ ?_⟩
  let ι : Type := {χ : IntFormula H // ∃ K ∈ V, ∃ w : H → K, χ.eval w ≠ ⊤}
  let K : ι → HeytAlg.{0} := fun i ↦ Classical.choose i.2
  have hKV : ∀ i : ι, K i ∈ V := fun i ↦ (Classical.choose_spec i.2).1
  let w : (i : ι) → H → K i := fun i ↦ Classical.choose (Classical.choose_spec i.2).2
  have hw : ∀ i : ι, i.1.eval (w i) ≠ ⊤ := fun i ↦
    Classical.choose_spec (Classical.choose_spec i.2).2
  let P : HeytAlg.{0} := HeytAlg.of (∀ i : ι, K i)
  let g := (IntLindenbaum.freeHomEquiv P).symm (fun a i ↦ w i a)
  let hid := (IntLindenbaum.freeHomEquiv H).symm id
  have hker : g.ker ≤ hid.ker := fun q hq ↦ by
    induction q using Quotient.ind with
    | _ χ =>
      change χ.eval (fun a i ↦ w i a) = ⊤ at hq; change χ.eval id = ⊤
      have hvalidV : ∀ L ∈ V, HeytingValid L χ := fun L hLV u ↦ by
        by_contra hne
        exact hw ⟨χ, L, hLV, u, hne⟩ (by have := congrFun hq ⟨χ, L, hLV, u, hne⟩; simpa using this)
      have hnat : (χ.map fun a ↦ χ.varList.idxOf a) ∈ V.toLogic :=
        fun L hLV ↦ (IntFormula.heytingValid_iff_map_idxOf χ).mp (hvalidV L hLV)
      exact ((IntFormula.heytingValid_iff_map_idxOf χ).mpr (hH _ hnat)) id
  let π : HeytingHom g.range H :=
    (g.ker.heytingLift hid hker).comp
      (g.rangeKerEquiv.symm : HeytingHom g.range g.ker.HeytingQuotient)
  have hsurj : Function.Surjective π := fun a ↦ by
    refine ⟨g.rangeRestrict (IntLindenbaum.mk ∅ (.var a)), ?_⟩
    change g.ker.heytingLift hid hker (g.rangeKerEquiv.symm
      ⟨g (IntLindenbaum.mk ∅ (.var a)), HeytingHom.mem_range.mpr ⟨_, rfl⟩⟩) = a
    rw [HeytingHom.rangeKerEquiv_symm_apply, Order.PFilter.heytingLift_mk]; rfl
  exact V.hom_mem π hsurj (V.subalgebra_mem g.range (V.pi_mem K hKV))

/-- Round-trip identity `V.toLogic.toVariety = V`. -/
@[simp] theorem HeytingVariety.toVariety_toLogic (V : HeytingVariety) :
    V.toLogic.toVariety = V := HeytingVariety.ext fun H ↦ (V.mem_iff_models_toLogic H).symm

/-- **Birkhoff–Lindenbaum Duality**: `IntermediateLogicᵒᵈ ≃o HeytingVariety`. -/
def logicVarietyDualIso : IntermediateLogicᵒᵈ ≃o HeytingVariety where
  toFun L := (OrderDual.ofDual L).toVariety
  invFun V := OrderDual.toDual V.toLogic
  left_inv L := by
    change OrderDual.toDual (OrderDual.ofDual L).toVariety.toLogic = L
    rw [IntermediateLogic.toLogic_toVariety, OrderDual.toDual_ofDual]
  right_inv V := V.toVariety_toLogic
  map_rel_iff' {L₁ L₂} := by
    change (OrderDual.ofDual L₁).toVariety ≤ (OrderDual.ofDual L₂).toVariety ↔
      OrderDual.ofDual L₂ ≤ OrderDual.ofDual L₁
    refine ⟨fun h φ hφ ↦ ?_, fun h ↦ IntermediateLogic.toVariety_antitone h⟩
    rw [IntermediateLogic.mem_iff_heytingClassValid_toVariety] at hφ ⊢; exact hφ.mono h

@[simp] lemma logicVarietyDualIso_apply (L : IntermediateLogicᵒᵈ) :
    logicVarietyDualIso L = (OrderDual.ofDual L).toVariety := rfl

@[simp] lemma logicVarietyDualIso_symm_apply (V : HeytingVariety) :
    logicVarietyDualIso.symm V = OrderDual.toDual V.toLogic := rfl

/-- The variety corresponding to `ipcLogic` is `⊤` (all Heyting algebras). -/
@[simp] theorem toVariety_ipcLogic : ipcLogic.toVariety = ⊤ :=
  HeytingVariety.ext fun _ ↦ ⟨fun _ ↦ trivial, fun _ _ hφ ↦ HeytingValid.of_intProvable hφ⟩

/-- The variety corresponding to `⊤` is `⊥` (subsingleton algebras). -/
@[simp] theorem toVariety_top : (⊤ : IntermediateLogic).toVariety = ⊥ :=
  HeytingVariety.ext fun _ ↦
    ⟨fun hH ↦ subsingleton_of_bot_eq_top (hH .bot (IntermediateLogic.mem_top .bot) (fun _ ↦ ⊥)),
      fun hsub φ _ ↦ @HeytingValid.of_subsingleton _ _ _ hsub φ⟩

/-- The logic of `⊤ : HeytingVariety` is `ipcLogic`. -/
@[simp] theorem toLogic_top : (⊤ : HeytingVariety).toLogic = ipcLogic := by
  rw [← toVariety_ipcLogic, IntermediateLogic.toLogic_toVariety]

/-- The logic of `⊥ : HeytingVariety` is `⊤`. -/
@[simp] theorem toLogic_bot : (⊥ : HeytingVariety).toLogic = ⊤ := by
  rw [← toVariety_top, IntermediateLogic.toLogic_toVariety]

/-- A Heyting algebra belongs to `cpcLogic.toVariety` iff every element satisfies `aᶜᶜ = a`. -/
theorem mem_toVariety_cpcLogic_iff {H : HeytAlg.{0}} :
    H ∈ cpcLogic.toVariety ↔ ∀ a : H, aᶜᶜ = a := by
  refine ⟨fun hH a ↦ ?_, fun hba φ hφ ↦ ?_⟩
  · have hval := hH _ (ClassicIntProvable.axDNE (.var 0)) (fun _ ↦ a)
    simp only [IntFormula.eval_imp, IntFormula.eval_neg, IntFormula.eval_var,
      himp_eq_top_iff] at hval
    exact le_antisymm hval le_compl_compl
  · let inst : BooleanAlgebra H := BooleanAlgebra.ofRegular fun a ↦ hba (a ⊔ aᶜ)
    exact @HeytingValid.of_classicIntProvable _ H inst _ hφ

/-- The logic of `HeytingVariety.closure C` coincides with `HeytingClass.logic C`. -/
@[simp] theorem HeytingVariety.toLogic_closure (C : Set HeytAlg.{0}) :
    (HeytingVariety.closure C).toLogic = HeytingClass.logic C :=
  le_antisymm (fun _ hφ H hHC ↦ hφ H (HeytingVariety.subset_closure C hHC)) fun φ hφ _ hH ↦
    (HeytingVariety.closure_le.mpr fun K hKC _ hψ ↦ hψ K hKC :
      HeytingVariety.closure C ≤ (HeytingClass.logic C).toVariety) hH φ hφ

/-- Birkhoff's HSP theorem: `HeytingVariety.closure C = (HeytingClass.logic C).toVariety`. -/
theorem HeytingVariety.closure_eq_toVariety_logic (C : Set HeytAlg.{0}) :
    HeytingVariety.closure C = (HeytingClass.logic C).toVariety := by
  rw [← toLogic_closure C, toVariety_toLogic]

/-! ### $\mathbb{HS}$ Divisibility Quasiorder (`HeytingHSLe`) -/

/-- $\mathbb{HS}$ divisibility quasiorder: `HeytingHSLe A B` holds when `A` is a homomorphic
image of a Heyting subalgebra of `B` ($A \in \mathbb{HS}(B)$). -/
def HeytingHSLe (A B : Type*) [HeytingAlgebra A] [HeytingAlgebra B] : Prop :=
  ∃ (S : HeytingSubalgebra B) (f : HeytingHom S A), Function.Surjective f

lemma heytingHSLe_def (A B : Type*) [HeytingAlgebra A] [HeytingAlgebra B] :
    HeytingHSLe A B =
      ∃ (S : HeytingSubalgebra B) (f : HeytingHom S A), Function.Surjective f := rfl

@[simp, grind =] lemma heytingHSLe_iff {A B : Type*} [HeytingAlgebra A] [HeytingAlgebra B] :
    HeytingHSLe A B ↔ ∃ (S : HeytingSubalgebra B) (f : HeytingHom S A), Function.Surjective f :=
  Iff.rfl

namespace HeytingHSLe
/-- Reflexivity of `HeytingHSLe`. -/
theorem refl (A : Type*) [HeytingAlgebra A] : HeytingHSLe A A :=
  ⟨⊤, (⊤ : HeytingSubalgebra A).subtype, fun a ↦ ⟨⟨a, trivial⟩, rfl⟩⟩

section Ops
variable {A B C : Type*} [HeytingAlgebra A] [HeytingAlgebra B] [HeytingAlgebra C]
/-- Every homomorphic image lies below its source in `HeytingHSLe`. -/
theorem of_surjective {f : HeytingHom B A} (hf : Function.Surjective f) : HeytingHSLe A B :=
  ⟨⊤, f.comp (⊤ : HeytingSubalgebra B).subtype, fun a ↦ let ⟨b, hb⟩ := hf a; ⟨⟨b, trivial⟩, hb⟩⟩

/-- Every algebra admitting an injective `HeytingHom` into `B` lies below `B` in `HeytingHSLe`. -/
theorem of_injective {f : HeytingHom A B} (hf : Function.Injective f) : HeytingHSLe A B := by
  let e : A ≃o f.range :=
    { toEquiv := Equiv.ofBijective f.rangeRestrict
        ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩
      map_rel_iff' := fun {x y} ↦ by
        change f x ≤ f y ↔ x ≤ y
        rw [← himp_eq_top_iff, ← map_himp, ← map_top f, hf.eq_iff, himp_eq_top_iff] }
  exact ⟨f.range, (e.symm : HeytingHom f.range A), e.symm.surjective⟩

/-- Every `HeytingSubalgebra B` lies below `B` in `HeytingHSLe`. -/
theorem of_subalgebra (S : HeytingSubalgebra B) : HeytingHSLe S B :=
  of_injective S.subtype_injective

/-- Order-isomorphic Heyting algebras satisfy `HeytingHSLe`. -/
theorem of_orderIso (e : A ≃o B) : HeytingHSLe A B :=
  of_surjective (f := (e.symm : HeytingHom B A)) e.symm.surjective

/-- Closure under `S` on the left (`SH ⊆ HS`) via preimage subalgebra `T.comap g`. -/
theorem of_subalgebra_surjective {g : HeytingHom B C} (hg : Function.Surjective g)
    (T : HeytingSubalgebra C) : HeytingHSLe T B :=
  ⟨T.comap g,
    { toFun := fun x ↦ ⟨g x.1, x.2⟩, map_sup' := fun x y ↦ Subtype.ext (map_sup g x.1 y.1),
      map_inf' := fun x y ↦ Subtype.ext (map_inf g x.1 y.1), map_bot' := Subtype.ext (map_bot g),
      map_himp' := fun x y ↦ Subtype.ext (map_himp g x.1 y.1) },
    fun ⟨c, hc⟩ ↦ let ⟨b, hb⟩ := hg c; ⟨⟨b, by simpa [hb] using hc⟩, Subtype.ext hb⟩⟩

/-- Transitivity of `HeytingHSLe` (closure under both `H` and `S`). -/
theorem trans (h₁ : HeytingHSLe A B) (h₂ : HeytingHSLe B C) : HeytingHSLe A C := by
  rcases h₁ with ⟨S₁, f₁, hf₁⟩; rcases h₂ with ⟨S₂, f₂, hf₂⟩
  let S : HeytingSubalgebra C :=
    HeytingSubalgebra.ofSet {c : C | ∃ hc : c ∈ S₂, f₂ ⟨c, hc⟩ ∈ S₁}
      ⟨⟨S₂.top_mem, by change f₂ ⊤ ∈ S₁; simp⟩, ⟨S₂.bot_mem, by change f₂ ⊥ ∈ S₁; simp⟩,
        fun a b ⟨ha₂, ha₁⟩ ⟨hb₂, hb₁⟩ ↦ ⟨S₂.sup_mem ha₂ hb₂, by
          change f₂ ((⟨a, ha₂⟩ : S₂) ⊔ ⟨b, hb₂⟩) ∈ S₁; rw [map_sup]; exact S₁.sup_mem ha₁ hb₁⟩,
        fun a b ⟨ha₂, ha₁⟩ ⟨hb₂, hb₁⟩ ↦ ⟨S₂.inf_mem ha₂ hb₂, by
          change f₂ ((⟨a, ha₂⟩ : S₂) ⊓ ⟨b, hb₂⟩) ∈ S₁; rw [map_inf]; exact S₁.inf_mem ha₁ hb₁⟩,
        fun a b ⟨ha₂, ha₁⟩ ⟨hb₂, hb₁⟩ ↦ ⟨S₂.himp_mem ha₂ hb₂, by
          change f₂ ((⟨a, ha₂⟩ : S₂) ⇨ ⟨b, hb₂⟩) ∈ S₁; rw [map_himp]; exact S₁.himp_mem ha₁ hb₁⟩⟩
  let h : HeytingHom S S₁ :=
    { toFun := fun x ↦ ⟨f₂ ⟨x.1, x.2.1⟩, x.2.2⟩
      map_sup' := fun x y ↦ Subtype.ext (map_sup f₂ (⟨x.1, x.2.1⟩ : S₂) ⟨y.1, y.2.1⟩)
      map_inf' := fun x y ↦ Subtype.ext (map_inf f₂ (⟨x.1, x.2.1⟩ : S₂) ⟨y.1, y.2.1⟩)
      map_bot' := Subtype.ext (map_bot f₂)
      map_himp' := fun x y ↦ Subtype.ext (map_himp f₂ (⟨x.1, x.2.1⟩ : S₂) ⟨y.1, y.2.1⟩) }
  exact ⟨S, f₁.comp h, hf₁.comp fun ⟨b, hb⟩ ↦
    let ⟨x, hx⟩ := hf₂ b; ⟨⟨x.1, x.2, hx.symm ▸ hb⟩, Subtype.ext hx⟩⟩

/-- `HeytingHSLe` preserves algebraic validity downward. -/
theorem heytingValid (h : HeytingHSLe A B) {P : Type*} {φ : IntFormula P}
    (hv : HeytingValid B φ) : HeytingValid A φ :=
  let ⟨S, _, hf⟩ := h; (hv.subalgebra S).of_surjective hf

/-- `HeytingHSLe A B` reverses algebraic logics: `(HeytAlg.of B).logic ≤ (HeytAlg.of A).logic`. -/
theorem logic_le (h : HeytingHSLe A B) : (HeytAlg.of B).logic ≤ (HeytAlg.of A).logic :=
  fun _ hφ ↦ h.heytingValid hφ
end Ops
end HeytingHSLe

/-- Invariance of `HeytingHSLe` under order isomorphisms on both sides. -/
theorem heytingHSLe_congr {A₁ A₂ B₁ B₂ : Type*} [HeytingAlgebra A₁] [HeytingAlgebra A₂]
    [HeytingAlgebra B₁] [HeytingAlgebra B₂] (eA : A₁ ≃o A₂) (eB : B₁ ≃o B₂) :
    HeytingHSLe A₁ B₁ ↔ HeytingHSLe A₂ B₂ :=
  ⟨fun h ↦ ((HeytingHSLe.of_orderIso eA.symm).trans h).trans (HeytingHSLe.of_orderIso eB),
    fun h ↦ ((HeytingHSLe.of_orderIso eA).trans h).trans (HeytingHSLe.of_orderIso eB.symm)⟩

/-- Every `HeytingVariety` is downward closed under `HeytingHSLe`. -/
theorem HeytingVariety.mem_of_heytingHSLe {V : HeytingVariety} {A B : HeytAlg.{0}}
    (h : HeytingHSLe A B) (hB : B ∈ V) : A ∈ V :=
  let ⟨S, f, hf⟩ := h; V.hom_mem f hf (V.subalgebra_mem S hB)

/-- Non-vacuity witness: `Bool` embeds into `Fin 3`, hence `HeytingHSLe Bool (Fin 3)`. -/
theorem heytingHSLe_bool_fin_three : HeytingHSLe Bool (Fin 3) :=
  HeytingHSLe.of_injective (f :=
    { toFun := fun b ↦ if b then 2 else 0, map_sup' := by decide, map_inf' := by decide,
      map_bot' := rfl, map_himp' := by decide }) (by decide)

/-- Non-tautology witness: `¬ HeytingHSLe (Fin 3) Bool`. -/
theorem not_heytingHSLe_fin_three_bool : ¬ HeytingHSLe (Fin 3) Bool := fun h ↦
  not_heytingValid_fin_three_em (h.heytingValid heytingValid_bool_em)

/-! ### Finite Medvedev Frames, $\mathtt{ND}$, $\mathtt{KP}$, and $\mathtt{ML}$ -/

/-- The finite Medvedev frame $\mathfrak{M}_n$ of nonempty subsets of `Fin n`, ordered by reverse
inclusion (`s ≤ t ↔ t.1 ⊆ s.1`). Maximal worlds are singletons `{i}`, and for `n > 0` the least
world is `Finset.univ`. -/
def MedvedevFrame (n : ℕ) : Type := {s : Finset (Fin n) // s.Nonempty}

namespace MedvedevFrame
lemma medvedevFrame_def (n : ℕ) : MedvedevFrame n = {s : Finset (Fin n) // s.Nonempty} := rfl

/-- Decidable equality on `MedvedevFrame n`. -/
instance instDecidableEq (n : ℕ) : DecidableEq (MedvedevFrame n) :=
  inferInstanceAs (DecidableEq {s : Finset (Fin n) // s.Nonempty})

/-- `Fintype` instance on `MedvedevFrame n`. -/
instance instFintype (n : ℕ) : Fintype (MedvedevFrame n) :=
  inferInstanceAs (Fintype {s : Finset (Fin n) // s.Nonempty})

/-- Reverse-inclusion partial order on `MedvedevFrame n`: `s ≤ t ↔ t.1 ⊆ s.1`. -/
instance instPartialOrder (n : ℕ) : PartialOrder (MedvedevFrame n) where
  le s t := t.1 ⊆ s.1; lt s t := t.1 ⊂ s.1
  le_refl s := Finset.Subset.refl s.1
  le_trans _ _ _ h₁ h₂ := Finset.Subset.trans h₂ h₁
  le_antisymm _ _ h₁ h₂ := Subtype.ext (Finset.Subset.antisymm h₂ h₁)
  lt_iff_le_not_ge _ _ := Finset.ssubset_iff_subset_ne.trans
    ⟨fun ⟨h, hne⟩ ↦ ⟨h, fun hr ↦ hne (Finset.Subset.antisymm h hr)⟩,
      fun ⟨h, hnr⟩ ↦ ⟨h, fun he ↦ hnr (he ▸ Finset.Subset.refl _)⟩⟩
section Ops
variable {n : ℕ}
@[ext] lemma ext {s t : MedvedevFrame n} (h : s.1 = t.1) : s = t := Subtype.ext h

@[simp, grind =] lemma le_iff {s t : MedvedevFrame n} : s ≤ t ↔ t.1 ⊆ s.1 := Iff.rfl

@[simp, grind =] lemma lt_iff {s t : MedvedevFrame n} : s < t ↔ t.1 ⊂ s.1 := Iff.rfl

/-- Union of two worlds in `MedvedevFrame n`, forming their greatest lower bound (`s ⊓ t`). -/
def union (s t : MedvedevFrame n) : MedvedevFrame n :=
  ⟨s.1 ∪ t.1, s.2.mono Finset.subset_union_left⟩

@[simp] lemma union_val (s t : MedvedevFrame n) : (union s t).1 = s.1 ∪ t.1 := rfl

/-- Singleton world `{i}` in `MedvedevFrame n`. -/
def singleton (i : Fin n) : MedvedevFrame n := ⟨{i}, Finset.singleton_nonempty i⟩

@[simp] lemma singleton_val (i : Fin n) : (singleton i).1 = {i} := rfl

@[grind =] lemma le_singleton_iff (s : MedvedevFrame n) (i : Fin n) :
    s ≤ singleton i ↔ i ∈ s.1 := Finset.singleton_subset_iff

lemma isMax_singleton (i : Fin n) : IsMax (singleton i) := fun t ht ↦ by
  obtain ⟨j, hj⟩ := t.2; obtain rfl := Finset.mem_singleton.mp (ht hj)
  exact Finset.singleton_subset_iff.mpr hj

/-- The maximal worlds of `MedvedevFrame n` are precisely the singletons `{i}`. -/
theorem isMax_iff_exists_singleton {s : MedvedevFrame n} :
    IsMax s ↔ ∃ i : Fin n, s = singleton i := by
  refine ⟨fun hmax ↦ ?_, by rintro ⟨i, rfl⟩; exact isMax_singleton i⟩
  obtain ⟨i, hi⟩ := s.2
  exact ⟨i, le_antisymm ((le_singleton_iff s i).mpr hi) (hmax ((le_singleton_iff s i).mpr hi))⟩

/-- Root (least) world `Finset.univ` of `MedvedevFrame n` for `0 < n`. -/
def univ (hn : 0 < n) : MedvedevFrame n :=
  ⟨Finset.univ, Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)⟩

@[simp] lemma univ_val (hn : 0 < n) : (univ hn).1 = Finset.univ := rfl

lemma univ_le (hn : 0 < n) (s : MedvedevFrame n) : univ hn ≤ s := Finset.subset_univ s.1
end Ops
/-- Meet-semilattice instance on `MedvedevFrame n`, with `s ⊓ t = union s t`. -/
instance instSemilatticeInf (n : ℕ) : SemilatticeInf (MedvedevFrame n) where
  inf := union; inf_le_left _ _ := Finset.subset_union_left
  inf_le_right _ _ := Finset.subset_union_right; le_inf _ _ _ h₁ h₂ := Finset.union_subset h₁ h₂

/-- `OrderBot` instance on `MedvedevFrame n` whenever `[NeZero n]`. -/
instance instOrderBot (n : ℕ) [NeZero n] : OrderBot (MedvedevFrame n) where
  bot := univ (Nat.pos_of_ne_zero (NeZero.ne n)); bot_le := univ_le _

/-- Every Kreisel–Putnam formula instance `(¬φ → (ψ ∨ χ)) → ((¬φ → ψ) ∨ (¬φ → χ))` is Kripke-valid
on every finite Medvedev frame `MedvedevFrame n`. -/
theorem kripkeValidOn_kp {P : Type*} (n : ℕ) (φ ψ χ : IntFormula P) :
    IntFormula.KripkeValidOn (MedvedevFrame n)
      ((φ.neg.imp (ψ.or χ)).imp ((φ.neg.imp ψ).or (φ.neg.imp χ))) := by
  intro V w u _ hu
  classical
  by_contra hnot
  rw [IntFormula.forces_or, not_or] at hnot
  rcases hnot with ⟨h₁, h₂⟩; simp only [IntFormula.forces_imp] at h₁ h₂; push Not at h₁ h₂
  obtain ⟨s₁, hus₁, hs₁neg, hs₁nψ⟩ := h₁; obtain ⟨s₂, hus₂, hs₂neg, hs₂nχ⟩ := h₂
  have htneg : IntFormula.Forces V (union s₁ s₂) φ.neg := fun z htz hzφ ↦ by
    obtain ⟨i, hiz⟩ := z.2
    have hqφ := hzφ.mono ((le_singleton_iff z i).mpr hiz)
    rcases Finset.mem_union.mp (htz hiz) with hi | hi
    exacts [@hs₁neg (singleton i) ((le_singleton_iff s₁ i).mpr hi) hqφ,
      @hs₂neg (singleton i) ((le_singleton_iff s₂ i).mpr hi) hqφ]
  rcases hu (Finset.union_subset hus₁ hus₂) htneg with htψ | htχ
  exacts [hs₁nψ (htψ.mono Finset.subset_union_left), hs₂nχ (htχ.mono Finset.subset_union_right)]
end MedvedevFrame

/-- Left-associated finite disjunction $\bigvee_{i \le k} f(i)$ of intuitionistic formulas. -/
def IntFormula.bigOr {P : Type*} (f : ℕ → IntFormula P) : ℕ → IntFormula P
  | 0 => f 0 | k + 1 => (bigOr f k).or (f (k + 1))

@[simp] lemma IntFormula.bigOr_zero {P : Type*} (f : ℕ → IntFormula P) :
    IntFormula.bigOr f 0 = f 0 := rfl

@[simp] lemma IntFormula.bigOr_succ {P : Type*} (f : ℕ → IntFormula P) (k : ℕ) :
    IntFormula.bigOr f (k + 1) = (IntFormula.bigOr f k).or (f (k + 1)) := rfl

@[simp] theorem IntFormula.bind_bigOr {P Q : Type*} (σ : P → IntFormula Q)
    (f : ℕ → IntFormula P) (k : ℕ) :
    (IntFormula.bigOr f k).bind σ = IntFormula.bigOr (fun i ↦ (f i).bind σ) k := by
  induction k with | zero => rfl | succ k ih => simp [ih]

@[simp, grind =] theorem IntFormula.forces_bigOr_iff {P W : Type*} [Preorder W]
    (V : P → UpperSet W) (w : W) (f : ℕ → IntFormula P) (k : ℕ) :
    IntFormula.Forces V w (IntFormula.bigOr f k) ↔ ∃ i ≤ k, IntFormula.Forces V w (f i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [bigOr_succ, forces_or, ih]
    refine ⟨fun h ↦ h.elim (fun ⟨i, hik, hf⟩ ↦ ⟨i, hik.trans (Nat.le_succ k), hf⟩)
      (fun hf ↦ ⟨k + 1, le_rfl, hf⟩), fun ⟨i, hi, hf⟩ ↦ ?_⟩
    rcases Nat.lt_or_eq_of_le hi with hlt | rfl
    exacts [Or.inl ⟨i, Nat.lt_succ_iff.mp hlt, hf⟩, Or.inr hf]

/-- Negative-disjunction axiom scheme $\mathrm{nd}_k$:
$(\neg p_0 \to \bigvee_{i \le k} \neg p_{i+1}) \to
  \bigvee_{i \le k} (\neg p_0 \to \neg p_{i+1})$. -/
def ndAxiom (k : ℕ) : IntFormula ℕ :=
  ((IntFormula.var 0).neg.imp (IntFormula.bigOr (fun i ↦ (IntFormula.var (i + 1)).neg) k)).imp
    (IntFormula.bigOr (fun i ↦ (IntFormula.var 0).neg.imp (IntFormula.var (i + 1)).neg) k)

lemma ndAxiom_def (k : ℕ) : ndAxiom k =
    ((IntFormula.var 0).neg.imp (IntFormula.bigOr (fun i ↦ (IntFormula.var (i + 1)).neg) k)).imp
      (IntFormula.bigOr (fun i ↦ (IntFormula.var 0).neg.imp (IntFormula.var (i + 1)).neg) k) := rfl

/-- Kreisel–Putnam axiom $\mathrm{kp}$:
$(\neg p_0 \to (p_1 \lor p_2)) \to (\neg p_0 \to p_1) \lor (\neg p_0 \to p_2)$. -/
def kpAxiom : IntFormula ℕ :=
  ((IntFormula.var 0).neg.imp ((IntFormula.var 1).or (IntFormula.var 2))).imp
    (((IntFormula.var 0).neg.imp (IntFormula.var 1)).or
      ((IntFormula.var 0).neg.imp (IntFormula.var 2)))

lemma kpAxiom_def : kpAxiom =
    ((IntFormula.var 0).neg.imp ((IntFormula.var 1).or (IntFormula.var 2))).imp
      (((IntFormula.var 0).neg.imp (IntFormula.var 1)).or
        ((IntFormula.var 0).neg.imp (IntFormula.var 2))) := rfl

/-- The negative-disjunction intermediate logic $\mathtt{ND}$ generated by `{ndAxiom k | k ≥ 2}`. -/
def ndLogic : IntermediateLogic :=
  IntermediateLogic.closure {φ : IntFormula ℕ | ∃ k ≥ 2, φ = ndAxiom k}

lemma ndLogic_def :
    ndLogic = IntermediateLogic.closure {φ : IntFormula ℕ | ∃ k ≥ 2, φ = ndAxiom k} := rfl

/-- The Kreisel–Putnam intermediate logic $\mathtt{KP}$ generated by `{kpAxiom}`. -/
def kpLogic : IntermediateLogic := IntermediateLogic.closure {kpAxiom}

lemma kpLogic_def : kpLogic = IntermediateLogic.closure {kpAxiom} := rfl

/-- Medvedev's logic of finite problems $\mathtt{ML}$. -/
def mlLogic : IntermediateLogic :=
  ⟨{φ : IntFormula ℕ | ∀ n > 0, IntFormula.KripkeValidOn (MedvedevFrame n) φ},
    fun _ h _ _ ↦ h.kripkeValidOn, fun _ _ h₁ h₂ n hn V w ↦ h₁ n hn V w le_rfl (h₂ n hn V w),
    fun _ h σ n hn ↦ (h n hn).bind σ⟩

lemma mlLogic_def : (mlLogic : Set (IntFormula ℕ)) =
    {φ : IntFormula ℕ | ∀ n > 0, IntFormula.KripkeValidOn (MedvedevFrame n) φ} := rfl

@[simp, grind =] lemma mem_mlLogic_iff {φ : IntFormula ℕ} :
    φ ∈ mlLogic ↔ ∀ n > 0, IntFormula.KripkeValidOn (MedvedevFrame n) φ := Iff.rfl

/-- `ndAxiom 0` is an intuitionistic tautology. -/
theorem ndAxiom_zero_mem_ipcLogic : ndAxiom 0 ∈ ipcLogic := IntProvable.imp_refl _

private lemma eval_bigOr_v_congr {H : Type*} [HeytingAlgebra H] (f : ℕ → IntFormula ℕ)
    {v₁ v₂ : ℕ → H} : ∀ {k : ℕ}, (∀ i ≤ k, (f i).eval v₁ = (f i).eval v₂) →
    (IntFormula.bigOr f k).eval v₁ = (IntFormula.bigOr f k).eval v₂
  | 0, h => h 0 le_rfl
  | k + 1, h => by
    simp only [IntFormula.bigOr_succ, IntFormula.eval_or]
    rw [eval_bigOr_v_congr f fun i hi ↦ h i (hi.trans (Nat.le_succ k)), h (k + 1) le_rfl]

private lemma eval_bigOr_succ_dup {H : Type*} [HeytingAlgebra H] (f : ℕ → IntFormula ℕ)
    (v₁ v₂ : ℕ → H) (k : ℕ) (h1 : ∀ i ≤ k, (f i).eval v₁ = (f i).eval v₂)
    (h2 : (f (k + 1)).eval v₁ = (f k).eval v₂) :
    (IntFormula.bigOr f (k + 1)).eval v₁ = (IntFormula.bigOr f k).eval v₂ := by
  have hle : (f k).eval v₂ ≤ (IntFormula.bigOr f k).eval v₂ := by
    cases k with | zero => exact le_rfl | succ _ => exact le_sup_right
  rw [IntFormula.bigOr_succ, IntFormula.eval_or, eval_bigOr_v_congr f h1, h2]
  exact sup_eq_left.mpr hle

/-- Downward stability of `ndAxiom`: `ndAxiom (k + 1) ∈ L` implies `ndAxiom k ∈ L`. -/
theorem ndAxiom_mem_of_succ_mem {L : IntermediateLogic} {k : ℕ} (h : ndAxiom (k + 1) ∈ L) :
    ndAxiom k ∈ L := by
  rw [IntermediateLogic.mem_iff_heytingClassValid_toVariety] at h ⊢
  intro H hH v
  let v' : ℕ → H := fun n ↦ if n = k + 2 then v (k + 1) else v n
  have hv0 : v' 0 = v 0 := by simp [v']
  have hle : ∀ i ≤ k, v' (i + 1) = v (i + 1) := fun i hi ↦ ite_eq_right (fun _ ↦ by omega)
  have hlast : v' (k + 2) = v (k + 1) := by simp [v']
  have hval := h H hH v'
  simp only [ndAxiom_def, IntFormula.eval_imp, IntFormula.eval_neg, IntFormula.eval_var] at hval ⊢
  rwa [hv0,
    eval_bigOr_succ_dup (fun i ↦ (IntFormula.var (i + 1)).neg) v' v k
      (fun i hi ↦ by simp [hle i hi]) (by simp [hlast]),
    eval_bigOr_succ_dup (fun i ↦ (IntFormula.var 0).neg.imp (IntFormula.var (i + 1)).neg) v' v k
      (fun i hi ↦ by simp [hv0, hle i hi]) (by simp [hv0, hlast])] at hval

/-- Every `ndAxiom k` (`k : ℕ`, including `k = 0, 1`) belongs to `ndLogic`. -/
theorem ndAxiom_mem_ndLogic (k : ℕ) : ndAxiom k ∈ ndLogic := by
  by_cases hk : 2 ≤ k
  · exact IntermediateLogic.mem_closure_of_mem ⟨k, hk, rfl⟩
  · have h1 : ndAxiom 1 ∈ ndLogic :=
      ndAxiom_mem_of_succ_mem (IntermediateLogic.mem_closure_of_mem ⟨2, le_rfl, rfl⟩)
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    exacts [ndLogic.intProvable_mem (mem_ipcLogic_iff.mp ndAxiom_zero_mem_ipcLogic), h1]

/-- Any Heyting algebra validating `kpAxiom` validates `ndAxiom k` for all `k : ℕ`. -/
theorem kpAxiom_heytingValid_imp_ndAxiom {H : Type*} [HeytingAlgebra H]
    (hkp : HeytingValid H kpAxiom) (k : ℕ) : HeytingValid H (ndAxiom k) := by
  have hlaw : ∀ a b c : H, aᶜ ⇨ (b ⊔ c) ≤ (aᶜ ⇨ b) ⊔ (aᶜ ⇨ c) := fun a b c ↦ by
    simpa [kpAxiom_def, himp_eq_top_iff] using hkp (fun n ↦ match n with | 0 => a | 1 => b | _ => c)
  intro v
  rw [ndAxiom_def, IntFormula.eval_imp, IntFormula.eval_imp, IntFormula.eval_neg,
    IntFormula.eval_var, himp_eq_top_iff]
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [IntFormula.bigOr_succ, IntFormula.eval_or, IntFormula.eval_imp,
      IntFormula.eval_neg, IntFormula.eval_var]
    exact (hlaw (v 0) _ _).trans (sup_le_sup_right ih _)

/-- Unconditional inclusion $\mathtt{ND} \subseteq \mathtt{KP}$. -/
theorem ndLogic_le_kpLogic : ndLogic ≤ kpLogic := by
  rw [ndLogic_def, IntermediateLogic.closure_le]
  rintro _ ⟨k, _, rfl⟩; change ndAxiom k ∈ kpLogic
  rw [IntermediateLogic.mem_iff_heytingClassValid_toVariety]
  exact fun _ hH ↦ kpAxiom_heytingValid_imp_ndAxiom
    (hH kpAxiom (IntermediateLogic.mem_closure_of_mem rfl)) k

/-- `kpAxiom` belongs to Medvedev's logic `mlLogic`. -/
theorem kpAxiom_mem_mlLogic : kpAxiom ∈ mlLogic := fun n _ ↦
  MedvedevFrame.kripkeValidOn_kp n (.var 0) (.var 1) (.var 2)

/-- Unconditional inclusion $\mathtt{KP} \subseteq \mathtt{ML}$. -/
theorem kpLogic_le_mlLogic : kpLogic ≤ mlLogic := by
  rw [kpLogic_def, IntermediateLogic.closure_le, Set.singleton_subset_iff]
  exact kpAxiom_mem_mlLogic

/-- Medvedev's logic `mlLogic` is consistent (`MedvedevFrame 1` is nonempty). -/
theorem isConsistent_mlLogic : mlLogic.IsConsistent := fun hbot ↦
  hbot 1 Nat.one_pos (fun _ ↦ ⊤) (MedvedevFrame.singleton (0 : Fin 1))

/-- Medvedev's logic `mlLogic` is contained in `cpcLogic`. -/
theorem mlLogic_le_cpcLogic : mlLogic ≤ cpcLogic :=
  IntermediateLogic.isConsistent_iff_le_cpcLogic.mp isConsistent_mlLogic

/-- Excluded middle `p₀ ∨ ¬p₀` is refuted on `MedvedevFrame 2`, hence `∉ mlLogic`. -/
theorem em_not_mem_mlLogic :
    ((IntFormula.var (0 : ℕ)).or (IntFormula.var 0).neg) ∉ mlLogic := fun h ↦ by
  have hsym := IntFormula.symm_of_kripkeValidOn_em (0 : ℕ) (h 2 (by decide))
  have hrev := hsym.symm _ _ (MedvedevFrame.univ_le (n := 2) (by decide)
    (MedvedevFrame.singleton (0 : Fin 2)))
  exact (by decide : (1 : Fin 2) ≠ 0)
    (Finset.mem_singleton.mp (hrev (Finset.mem_univ (1 : Fin 2))))

/-- Strict separation $\mathtt{ML} \subsetneq \mathrm{CPC}$. -/
theorem mlLogic_lt_cpcLogic : mlLogic < cpcLogic :=
  lt_of_le_of_ne mlLogic_le_cpcLogic fun heq ↦
    em_not_mem_mlLogic (heq ▸ mem_cpcLogic_iff.mpr (ClassicIntProvable.em (.var 0)))

/-- Strict separation $\mathrm{IPC} \subsetneq \mathrm{CPC}$. -/
theorem ipcLogic_lt_cpcLogic : ipcLogic < cpcLogic :=
  lt_of_le_of_lt (bot_le : ipcLogic ≤ mlLogic) mlLogic_lt_cpcLogic

/-- Strict separation $\mathrm{CPC} \subsetneq \top$. -/
theorem cpcLogic_lt_top : cpcLogic < ⊤ :=
  lt_of_le_of_ne le_top
    (IntermediateLogic.isConsistent_iff_ne_top.mp IntermediateLogic.isConsistent_cpcLogic)

/-! ### Finite Poset Separations: `ipcLogic < ndLogic < kpLogic` -/

section Separations
private inductive Claw : Type | r | a | b | c deriving DecidableEq

private def clawLe : Claw → Claw → Bool
  | .r, _ | .a, .a | .b, .b | .c, .c => true | _, _ => false

private instance : PartialOrder Claw where
  le x y := clawLe x y = true; le_refl x := by cases x <;> rfl
  le_trans x y z h₁ h₂ := by cases x <;> cases y <;> cases z <;> simp_all [clawLe]
  le_antisymm x y h₁ h₂ := by cases x <;> cases y <;> simp_all [clawLe]

private lemma claw_le_iff {x y : Claw} : x ≤ y ↔ clawLe x y = true := Iff.rfl

/-- For every `k ≥ 1`, `ndAxiom k` fails on the 4-world claw poset, hence `∉ ipcLogic`. -/
theorem ndAxiom_not_mem_ipcLogic {k : ℕ} (hk : 1 ≤ k) : ndAxiom k ∉ ipcLogic := fun hprov ↦ by
  have hvalid := (mem_ipcLogic_iff.mp hprov).kripkeValidOn (W := Claw)
  let mkLeaf (t : Claw) (ht : ∀ y, clawLe t y = true → y = t) : UpperSet Claw :=
    ⟨{x | x = t}, fun _ y hxy hx ↦ by subst hx; exact ht y (claw_le_iff.mp hxy)⟩
  let V : ℕ → UpperSet Claw := fun n ↦ match n with
    | 0 => mkLeaf .c (fun y hy ↦ by cases y <;> simp_all [clawLe])
    | 1 => mkLeaf .a (fun y hy ↦ by cases y <;> simp_all [clawLe])
    | _ => mkLeaf .b (fun y hy ↦ by cases y <;> simp_all [clawLe])
  have hneg_a : IntFormula.Forces V .a (IntFormula.var 0).neg := fun z hz hf ↦ by
    rw [claw_le_iff] at hz; cases z <;> simp [clawLe] at hz; exact Claw.noConfusion hf
  have hneg_b : IntFormula.Forces V .b (IntFormula.var 0).neg := fun z hz hf ↦ by
    rw [claw_le_iff] at hz; cases z <;> simp [clawLe] at hz; exact Claw.noConfusion hf
  have hprem : IntFormula.Forces V .r
      ((IntFormula.var 0).neg.imp
        (IntFormula.bigOr (fun i ↦ (IntFormula.var (i + 1)).neg) k)) := fun u _ hu ↦ by
    rw [IntFormula.forces_bigOr_iff]; cases u with
    | r => exact (hu (show Claw.r ≤ .c from rfl) rfl).elim
    | c => exact (hu le_rfl rfl).elim
    | a => exact ⟨1, hk, fun z hz hf ↦ by
        rw [claw_le_iff] at hz; cases z <;> simp [clawLe] at hz; exact Claw.noConfusion hf⟩
    | b => exact ⟨0, Nat.zero_le k, fun z hz hf ↦ by
        rw [claw_le_iff] at hz; cases z <;> simp [clawLe] at hz; exact Claw.noConfusion hf⟩
  obtain ⟨i, _, hi⟩ := (IntFormula.forces_bigOr_iff V .r _ k).mp (hvalid V .r le_rfl hprem)
  cases i with
  | zero => exact hi (show Claw.r ≤ .a from rfl) hneg_a le_rfl rfl
  | succ _ => exact hi (show Claw.r ≤ .b from rfl) hneg_b le_rfl rfl

/-- Strict separation $\mathrm{IPC} \subsetneq \mathtt{ND}$. -/
theorem ipcLogic_lt_ndLogic : ipcLogic < ndLogic :=
  lt_of_le_of_ne bot_le fun heq ↦
    ndAxiom_not_mem_ipcLogic (k := 2) (by decide) (heq ▸ ndAxiom_mem_ndLogic 2)

/-- `kpAxiom` is not intuitionistically provable (`kpAxiom ∉ ipcLogic`). -/
theorem kpAxiom_not_mem_ipcLogic : kpAxiom ∉ ipcLogic := fun h ↦ by
  have hle : kpLogic ≤ ipcLogic := by
    rw [kpLogic_def, IntermediateLogic.closure_le, Set.singleton_subset_iff]; exact h
  exact ndAxiom_not_mem_ipcLogic (k := 2) (by decide)
    (hle (ndLogic_le_kpLogic (ndAxiom_mem_ndLogic 2)))

/-- Strict separation $\mathrm{IPC} \subsetneq \mathtt{KP}$. -/
theorem ipcLogic_lt_kpLogic : ipcLogic < kpLogic :=
  lt_of_lt_of_le ipcLogic_lt_ndLogic ndLogic_le_kpLogic

private inductive FiveWorld : Type | r | a | b | c | d deriving DecidableEq

private def fiveLe : FiveWorld → FiveWorld → Bool
  | .r, _ | .a, .a | .a, .c | .b, .b | .b, .c | .c, .c | .d, .d => true | _, _ => false

private instance : PartialOrder FiveWorld where
  le x y := fiveLe x y = true; le_refl x := by cases x <;> rfl
  le_trans x y z h₁ h₂ := by cases x <;> cases y <;> cases z <;> simp_all [fiveLe]
  le_antisymm x y h₁ h₂ := by cases x <;> cases y <;> simp_all [fiveLe]

private lemma fiveWorld_le_iff {x y : FiveWorld} : x ≤ y ↔ fiveLe x y = true := Iff.rfl

private lemma fiveWorld_neg_abc {V : ℕ → UpperSet FiveWorld} (φ : IntFormula ℕ) :
    (IntFormula.Forces V FiveWorld.a φ.neg ↔ ¬ IntFormula.Forces V FiveWorld.c φ) ∧
    (IntFormula.Forces V FiveWorld.b φ.neg ↔ ¬ IntFormula.Forces V FiveWorld.c φ) ∧
    (IntFormula.Forces V FiveWorld.c φ.neg ↔ ¬ IntFormula.Forces V FiveWorld.c φ) ∧
    (IntFormula.Forces V FiveWorld.d φ.neg ↔ ¬ IntFormula.Forces V FiveWorld.d φ) := by
  have hac : FiveWorld.a ≤ .c := rfl; have hbc : FiveWorld.b ≤ .c := rfl
  refine ⟨⟨fun h hc ↦ h hac hc, fun h u hu hf ↦ by
      rw [fiveWorld_le_iff] at hu; cases u <;> simp [fiveLe] at hu
      exacts [h (hf.mono hac), h hf]⟩,
    ⟨fun h hc ↦ h hbc hc, fun h u hu hf ↦ by
      rw [fiveWorld_le_iff] at hu; cases u <;> simp [fiveLe] at hu
      exacts [h (hf.mono hbc), h hf]⟩,
    ⟨fun h hc ↦ h le_rfl hc, fun h u hu hf ↦ by
      rw [fiveWorld_le_iff] at hu; cases u <;> simp [fiveLe] at hu; exact h hf⟩,
    ⟨fun h hd ↦ h le_rfl hd, fun h u hu hf ↦ by
      rw [fiveWorld_le_iff] at hu; cases u <;> simp [fiveLe] at hu; exact h hf⟩⟩

private lemma kripkeValidOn_fiveWorld_ndAxiom (k : ℕ) :
    IntFormula.KripkeValidOn FiveWorld (ndAxiom k) := by
  classical
  intro V _ u _ hu; rw [IntFormula.forces_bigOr_iff]
  by_cases hu0 : IntFormula.Forces V u (IntFormula.var 0).neg
  · obtain ⟨i, hik, hi⟩ := (IntFormula.forces_bigOr_iff V u _ k).mp (hu le_rfl hu0)
    exact ⟨i, hik, fun _ hz _ ↦ hi.mono hz⟩
  have h0 := @fiveWorld_neg_abc V (IntFormula.var 0)
  have hneg := fun i ↦ @fiveWorld_neg_abc V (IntFormula.var (i + 1))
  cases u with
  | r =>
    by_cases hc : IntFormula.Forces V .c (IntFormula.var 0)
    · by_cases hd : IntFormula.Forces V .d (IntFormula.var 0)
      · exact ⟨0, Nat.zero_le k, fun z _ hz0 ↦ by
          cases z
          exacts [(hu0 hz0).elim, (h0.1.mp hz0 hc).elim, (h0.2.1.mp hz0 hc).elim,
            (h0.2.2.1.mp hz0 hc).elim, (h0.2.2.2.mp hz0 hd).elim]⟩
      · obtain ⟨i, hik, hi⟩ := (IntFormula.forces_bigOr_iff V .d _ k).mp
          (hu (show FiveWorld.r ≤ .d from rfl) (h0.2.2.2.mpr hd))
        exact ⟨i, hik, fun z _ hz0 ↦ by
          cases z
          exacts [(hu0 hz0).elim, (h0.1.mp hz0 hc).elim, (h0.2.1.mp hz0 hc).elim,
            (h0.2.2.1.mp hz0 hc).elim, hi]⟩
    · have hd : IntFormula.Forces V .d (IntFormula.var 0) := by
        by_contra hnd; exact hu0 fun z _ hzf ↦ by
          cases z
          exacts [hc (hzf.mono (show FiveWorld.r ≤ .c from rfl)),
            hc (hzf.mono (show FiveWorld.a ≤ .c from rfl)),
            hc (hzf.mono (show FiveWorld.b ≤ .c from rfl)), hc hzf, hnd hzf]
      obtain ⟨i, hik, hi⟩ := (IntFormula.forces_bigOr_iff V .c _ k).mp
        (hu (show FiveWorld.r ≤ .c from rfl) (h0.2.2.1.mpr hc))
      have hnc : ¬ IntFormula.Forces V .c (IntFormula.var (i + 1)) := (hneg i).2.2.1.mp hi
      exact ⟨i, hik, fun z _ hz0 ↦ by
        cases z
        exacts [(hu0 hz0).elim, (hneg i).1.mpr hnc, (hneg i).2.1.mpr hnc,
          hi, (h0.2.2.2.mp hz0 hd).elim]⟩
  | a => exact ⟨0, Nat.zero_le k, fun z hz hz0 ↦ by
      rw [fiveWorld_le_iff] at hz; cases z <;> simp [fiveLe] at hz
      exacts [(hu0 hz0).elim, (hu0 (h0.1.mpr (h0.2.2.1.mp hz0))).elim]⟩
  | b => exact ⟨0, Nat.zero_le k, fun z hz hz0 ↦ by
      rw [fiveWorld_le_iff] at hz; cases z <;> simp [fiveLe] at hz
      exacts [(hu0 hz0).elim, (hu0 (h0.2.1.mpr (h0.2.2.1.mp hz0))).elim]⟩
  | c => exact ⟨0, Nat.zero_le k, fun z hz hz0 ↦ by
      rw [fiveWorld_le_iff] at hz; cases z <;> simp [fiveLe] at hz; exact (hu0 hz0).elim⟩
  | d => exact ⟨0, Nat.zero_le k, fun z hz hz0 ↦ by
      rw [fiveWorld_le_iff] at hz; cases z <;> simp [fiveLe] at hz; exact (hu0 hz0).elim⟩

private lemma not_kripkeValidOn_fiveWorld_kpAxiom :
    ¬ IntFormula.KripkeValidOn FiveWorld kpAxiom := fun hvalid ↦ by
  let V : ℕ → UpperSet FiveWorld := fun n ↦ match n with
    | 0 => ⟨{x | x = .d}, fun _ y hxy hx ↦ by
        subst hx; rw [fiveWorld_le_iff] at hxy; cases y <;> simp_all [fiveLe]⟩
    | 1 => ⟨{x | x = .a ∨ x = .c}, fun _ y hxy hx ↦ by
        rw [fiveWorld_le_iff] at hxy; rcases hx with rfl | rfl <;> cases y <;> simp_all [fiveLe]⟩
    | _ => ⟨{x | x = .b ∨ x = .c}, fun _ y hxy hx ↦ by
        rw [fiveWorld_le_iff] at hxy; rcases hx with rfl | rfl <;> cases y <;> simp_all [fiveLe]⟩
  have hneg_a : IntFormula.Forces V .a (IntFormula.var 0).neg := fun z hz h ↦ by
    rw [fiveWorld_le_iff] at hz; cases z <;> simp [fiveLe] at hz <;> simp [V] at h
  have hneg_b : IntFormula.Forces V .b (IntFormula.var 0).neg := fun z hz h ↦ by
    rw [fiveWorld_le_iff] at hz; cases z <;> simp [fiveLe] at hz <;> simp [V] at h
  have hprem : IntFormula.Forces V .r
      ((IntFormula.var 0).neg.imp ((IntFormula.var 1).or (IntFormula.var 2))) := fun z _ hz0 ↦ by
    cases z
    exacts [(hz0 (show FiveWorld.r ≤ .d from rfl) rfl).elim, Or.inl (Or.inl rfl),
      Or.inr (Or.inl rfl), Or.inl (Or.inr rfl), (hz0 le_rfl rfl).elim]
  rcases hvalid V .r le_rfl hprem with h1 | h2
  · rcases (h1 (show FiveWorld.r ≤ .b from rfl) hneg_b : FiveWorld.b = .a ∨ FiveWorld.b = .c)
      with h | h <;> cases h
  · rcases (h2 (show FiveWorld.r ≤ .a from rfl) hneg_a : FiveWorld.a = .b ∨ FiveWorld.a = .c)
      with h | h <;> cases h

/-- `kpAxiom` does not belong to `ndLogic` (witnessed by `FiveWorld`). -/
theorem kpAxiom_not_mem_ndLogic : kpAxiom ∉ ndLogic := fun hmem ↦ by
  have hsub : ndLogic ≤ (HeytAlg.of (OrderDual (UpperSet FiveWorld))).logic := by
    rw [ndLogic_def, IntermediateLogic.closure_le]
    rintro _ ⟨k, _, rfl⟩
    exact (heytingValid_dual_upperSet_iff_kripkeValidOn (ndAxiom k)).mpr
      (kripkeValidOn_fiveWorld_ndAxiom k)
  exact not_kripkeValidOn_fiveWorld_kpAxiom
    ((heytingValid_dual_upperSet_iff_kripkeValidOn kpAxiom).mp (hsub hmem))

/-- Strict separation $\mathtt{ND} \subsetneq \mathtt{KP}$. -/
theorem ndLogic_lt_kpLogic : ndLogic < kpLogic :=
  lt_of_le_of_ne ndLogic_le_kpLogic fun heq ↦
    kpAxiom_not_mem_ndLogic (heq ▸ IntermediateLogic.mem_closure_of_mem rfl)
end Separations
