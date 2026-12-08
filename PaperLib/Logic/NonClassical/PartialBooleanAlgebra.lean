module

public import PaperLib.Order.Lattice.OrthomodularPoset.Compatibility

/-!
# Partial Boolean Algebras

Following Kochen--Specker (1967) and Varadarajan (1985, *Geometry of Quantum Theory*,
pp.~126--127), a **partial Boolean algebra** is a nontrivial bounded poset `V` equipped with
an orthocomplementation `ᶜ` and a covering family `Π = components` of Boolean subalgebras closed
under binary intersections and containing every finite pairwise-compatible set.

## Main declarations

- `PartialBooleanAlgebra`: component-presented partial Boolean algebra typeclass satisfying
  (P1)--(P6), with `PartialBooleanAlgebra.ext`, `subalgebraOfSubset`, `le_iff_exists_component`,
  and smart constructors `ofComponents`, `ofOrderComponents`, `ofEquiv`, `ofOrderEquiv`.
- `PartialBooleanAlgebra.Compatible` (`≃ₚ`), `PartialBooleanAlgebra.Orthogonal` (`⊥ₚ`),
  `Compatible.inf`, `Compatible.sup`: compatibility, orthogonality, component-independence of
  local Boolean operations, `IsGLB`/`IsLUB`, De Morgan laws, `weak_orthomodular`, and
  `toOrthomodularPoset` matching Mackey compatibility (`toOrthomodularPoset_areCompatible_iff`).
- `PartialBooleanAlgebraIso`, `PartialBooleanAlgebra.TwoValuedHom`: component-preserving
  isomorphisms and dispersion-free `{false, true}` homomorphisms.
- `PartialBooleanAlgebra.ofBooleanAlgebra`: canonical realization of any nontrivial Boolean algebra
  as a partial Boolean algebra.
-/

public section

universe u v w

/-- A **partial Boolean algebra** (in the component presentation of Kochen--Specker and
Varadarajan) is a nontrivial bounded poset `V` equipped with an orthocomplementation `ᶜ` and a
covering family `components` of Boolean subalgebras closed under finite intersections and
amalgamating every finite pairwise-compatible subset. -/
class PartialBooleanAlgebra (V : Type u) extends
    PartialOrder V, BoundedOrder V, Compl V, Nontrivial V where
  /-- The covering family `Π` of Boolean components inside `V`. -/
  components : Set (Set V)
  /-- Each component `B ∈ components` carries a `BooleanAlgebra` structure. -/
  boolAlg (B : Set V) (hB : B ∈ components) : BooleanAlgebra B
  /-- **(P1)** Every element belongs to at least one Boolean component. -/
  mem_component (x : V) : ∃ B ∈ components, x ∈ B
  /-- **(P2a)** Every component contains `⊥`. -/
  bot_mem {B : Set V} (hB : B ∈ components) : (⊥ : V) ∈ B
  /-- **(P2b)** Every component contains `⊤`. -/
  top_mem {B : Set V} (hB : B ∈ components) : (⊤ : V) ∈ B
  /-- **(P2c)** The bottom element of `boolAlg B hB` coerces to `⊥ : V`. -/
  coe_bot {B : Set V} (hB : B ∈ components) :
    ((@Bot.bot B (boolAlg B hB).toBot : B) : V) = ⊥
  /-- **(P2d)** The top element of `boolAlg B hB` coerces to `⊤ : V`. -/
  coe_top {B : Set V} (hB : B ∈ components) :
    ((@Top.top B (boolAlg B hB).toTop : B) : V) = ⊤
  /-- **(P3a)** Binary intersections of components remain components. -/
  inter_mem {B₁ B₂ : Set V} : B₁ ∈ components → B₂ ∈ components → B₁ ∩ B₂ ∈ components
  /-- **(P3b)** The partial order of each component agrees with the ambient order on `V`. -/
  coe_le_coe {B : Set V} (hB : B ∈ components) {x y : B} :
    @LE.le B (boolAlg B hB).toLE x y ↔ (x : V) ≤ (y : V)
  /-- **(P3c)** Complementation in each component agrees with ambient complementation on `V`. -/
  coe_compl {B : Set V} (hB : B ∈ components) (x : B) :
    ((@Compl.compl B (boolAlg B hB).toCompl x : B) : V) = (x : V)ᶜ
  /-- **(P4)** Binary joins are coherent along component inclusions `B₁ ⊆ B₂`. -/
  coe_sup_of_subset {B₁ B₂ : Set V} (h₁ : B₁ ∈ components) (h₂ : B₂ ∈ components)
    (hsub : B₁ ⊆ B₂) (x y : B₁) :
    ((let _ := boolAlg B₁ h₁; x ⊔ y : B₁) : V) =
      ((let _ := boolAlg B₂ h₂; ⟨x.1, hsub x.2⟩ ⊔ ⟨y.1, hsub y.2⟩ : B₂) : V)
  /-- **(P5)** Every finite pairwise-compatible set lies inside a single component. -/
  exists_component_of_pairwise_compatible {s : Finset V}
    (hs : ∀ x ∈ s, ∀ y ∈ s, ∃ B ∈ components, x ∈ B ∧ y ∈ B) :
    ∃ B ∈ components, (s : Set V) ⊆ B
  /-- **(P6)** Comparable elements lie inside a common component. -/
  compatible_of_le {x y : V} : x ≤ y → ∃ B ∈ components, x ∈ B ∧ y ∈ B

namespace PartialBooleanAlgebra

/-! ### Component basics, subalgebra transfer, extensionality, and smart constructors -/

section ComponentsAndExt

/-- Every partial Boolean algebra satisfies `⊥ ≠ ⊤`. -/
theorem bot_ne_top (V : Type u) [PartialBooleanAlgebra V] : (⊥ : V) ≠ ⊤ := _root_.bot_ne_top

variable {V : Type u} [PartialBooleanAlgebra V]

/-- Every component `B ∈ components` is closed under complementation `ᶜ`. -/
theorem compl_mem {B : Set V} (hB : B ∈ components) {x : V} (hx : x ∈ B) : xᶜ ∈ B := by
  let _ := boolAlg B hB; rw [← coe_compl hB ⟨x, hx⟩]; exact ((⟨x, hx⟩ : B)ᶜ).2

/-- Strict order in a component `B ∈ components` agrees with strict order in `V`. -/
theorem coe_lt_coe {B : Set V} (hB : B ∈ components) {x y : B} :
    @LT.lt B (boolAlg B hB).toLT x y ↔ (x : V) < (y : V) := by
  let _ := boolAlg B hB
  rw [@lt_iff_le_not_ge B (boolAlg B hB).toPreorder, lt_iff_le_not_ge, coe_le_coe hB,
    coe_le_coe hB]

private lemma boolAlg_inf_eq {α : Type*} (B : BooleanAlgebra α) (x y : α) :
    @Min.min α B.toMin x y = @Compl.compl α B.toCompl (@Max.max α B.toMax
      (@Compl.compl α B.toCompl x) (@Compl.compl α B.toCompl y)) := by
  let _ := B; rw [_root_.compl_sup, _root_.compl_compl, _root_.compl_compl]

/-- Binary meets are coherent along component inclusions `B₁ ⊆ B₂`. -/
theorem coe_inf_of_subset {B₁ B₂ : Set V} (h₁ : B₁ ∈ components) (h₂ : B₂ ∈ components)
    (hsub : B₁ ⊆ B₂) (x y : B₁) :
    ((let _ := boolAlg B₁ h₁; x ⊓ y : B₁) : V) =
      ((let _ := boolAlg B₂ h₂; ⟨x.1, hsub x.2⟩ ⊓ ⟨y.1, hsub y.2⟩ : B₂) : V) := by
  let i₁ := boolAlg B₁ h₁; let i₂ := boolAlg B₂ h₂
  rw [congrArg Subtype.val (boolAlg_inf_eq i₁ x y),
    congrArg Subtype.val (boolAlg_inf_eq i₂ ⟨x.1, hsub x.2⟩ ⟨y.1, hsub y.2⟩),
    coe_compl h₁, coe_compl h₂]; congr 1; rw [coe_sup_of_subset h₁ h₂ hsub]
  have hc : ∀ z : B₁, (⟨((@Compl.compl B₁ i₁.toCompl z : B₁) : V),
      hsub (@Compl.compl B₁ i₁.toCompl z).2⟩ : B₂) =
        @Compl.compl B₂ i₂.toCompl ⟨z.1, hsub z.2⟩ :=
    fun z ↦ Subtype.ext (by rw [coe_compl h₁, coe_compl h₂])
  rw [hc x, hc y]

/-- Whenever `B₁ ⊆ B₂` are components, `B₁` defines a `BooleanSubalgebra B₂`. -/
def subalgebraOfSubset {B₁ B₂ : Set V} (h₁ : B₁ ∈ components) (h₂ : B₂ ∈ components)
    (hsub : B₁ ⊆ B₂) : let _ := boolAlg B₂ h₂; BooleanSubalgebra B₂ :=
  let _ := boolAlg B₂ h₂
  { carrier := {z : B₂ | (z : V) ∈ B₁}
    supClosed' := fun x hx y hy ↦ by
      change ((x ⊔ y : B₂) : V) ∈ B₁; rw [← coe_sup_of_subset h₁ h₂ hsub ⟨x.1, hx⟩ ⟨y.1, hy⟩]
      exact (let _ := boolAlg B₁ h₁; (⟨x.1, hx⟩ ⊔ ⟨y.1, hy⟩ : B₁)).2
    infClosed' := fun x hx y hy ↦ by
      change ((x ⊓ y : B₂) : V) ∈ B₁; rw [← coe_inf_of_subset h₁ h₂ hsub ⟨x.1, hx⟩ ⟨y.1, hy⟩]
      exact (let _ := boolAlg B₁ h₁; (⟨x.1, hx⟩ ⊓ ⟨y.1, hy⟩ : B₁)).2
    compl_mem' := fun {x} hx ↦ by
      change ((xᶜ : B₂) : V) ∈ B₁; rw [coe_compl h₂]; exact compl_mem h₁ hx
    bot_mem' := by change ((⊥ : B₂) : V) ∈ B₁; rw [coe_bot h₂]; exact bot_mem h₁ }

@[simp] theorem subalgebraOfSubset_mem {B₁ B₂ : Set V} (h₁ : B₁ ∈ components)
    (h₂ : B₂ ∈ components) (hsub : B₁ ⊆ B₂) (z : B₂) :
    let _ := boolAlg B₂ h₂; z ∈ subalgebraOfSubset h₁ h₂ hsub ↔ (z : V) ∈ B₁ := by
  exact Iff.rfl

/-- Canonical order isomorphism between `boolAlg B₁ h₁` and `subalgebraOfSubset h₁ h₂ hsub`. -/
def subalgebraOfSubsetOrderIso {B₁ B₂ : Set V} (h₁ : B₁ ∈ components) (h₂ : B₂ ∈ components)
    (hsub : B₁ ⊆ B₂) :
    let _ := boolAlg B₁ h₁; let _ := boolAlg B₂ h₂; B₁ ≃o subalgebraOfSubset h₁ h₂ hsub :=
  let _ := boolAlg B₁ h₁; let _ := boolAlg B₂ h₂
  { toFun := fun x ↦ ⟨⟨x.1, hsub x.2⟩, x.2⟩, invFun := fun y ↦ ⟨y.1.1, y.2⟩,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := fun {_ _} ↦ Iff.rfl }

@[simp, grind =] theorem coe_subalgebraOfSubsetOrderIso {B₁ B₂ : Set V} (h₁ : B₁ ∈ components)
    (h₂ : B₂ ∈ components) (hsub : B₁ ⊆ B₂) (x : B₁) :
    ((subalgebraOfSubsetOrderIso h₁ h₂ hsub x : B₂) : V) = x := by rfl

/-- Ambient order `x ≤ y` holds iff `x, y` lie in a common component `B` with `x ≤_B y`. -/
theorem le_iff_exists_component {x y : V} :
    x ≤ y ↔ ∃ (B : Set V) (hB : B ∈ components) (hx : x ∈ B) (hy : y ∈ B),
      @LE.le B (boolAlg B hB).toLE ⟨x, hx⟩ ⟨y, hy⟩ :=
  ⟨fun hxy ↦ let ⟨B, hB, hx, hy⟩ := compatible_of_le hxy
    ⟨B, hB, hx, hy, (coe_le_coe hB).mpr hxy⟩, fun ⟨_, _, _, _, hle⟩ ↦ (coe_le_coe ‹_›).mp hle⟩

end ComponentsAndExt

section Extensionality

private lemma distribLattice_eq_of_eq {α : Type*} (D₁ D₂ : DistribLattice α)
    (hpo : D₁.toPartialOrder = D₂.toPartialOrder)
    (hsup : D₁.sup = D₂.sup) (hinf : D₁.inf = D₂.inf) : D₁ = D₂ :=
  match D₁, D₂ with
  | { toLattice := L₁, .. }, { toLattice := L₂, .. } =>
    match L₁, L₂ with
    | { toSemilatticeSup := S₁, inf := i₁, .. },
      { toSemilatticeSup := S₂, inf := i₂, .. } =>
      match S₁, S₂ with
      | { toPartialOrder := p₁, sup := s₁, .. },
        { toPartialOrder := p₂, sup := s₂, .. } => by
        subst hpo hsup hinf; rfl

private lemma booleanAlgebra_eq_of_fields {α : Type*} (B₁ B₂ : BooleanAlgebra α)
    (hd : B₁.toDistribLattice = B₂.toDistribLattice)
    (hc : B₁.compl = B₂.compl) (hs : B₁.sdiff = B₂.sdiff) (hh : B₁.himp = B₂.himp)
    (ht : B₁.top = B₂.top) (hb : B₁.bot = B₂.bot) : B₁ = B₂ :=
  match B₁, B₂ with
  | { toDistribLattice := d₁, toCompl := ⟨c₁⟩, toSDiff := ⟨s₁⟩, toHImp := ⟨h₁⟩,
      toTop := ⟨t₁⟩, toBot := ⟨b₁⟩, .. },
    { toDistribLattice := d₂, toCompl := ⟨c₂⟩, toSDiff := ⟨s₂⟩, toHImp := ⟨h₂⟩,
      toTop := ⟨t₂⟩, toBot := ⟨b₂⟩, .. } => by
    dsimp only at hd hc hs hh ht hb; subst hd hc hs hh ht hb; rfl

private lemma booleanAlgebra_eq_of_le_iff {α : Type*} (B₁ B₂ : BooleanAlgebra α)
    (hle : ∀ x y : α, @LE.le α B₁.toLE x y ↔ @LE.le α B₂.toLE x y) : B₁ = B₂ := by
  have hsup : B₁.sup = B₂.sup := funext₂ fun a b ↦ @IsLUB.unique α B₁.toPartialOrder _ _ _
    (@isLUB_pair α B₁.toSemilatticeSup a b)
    ⟨fun x hx ↦ (hle _ _).mpr ((@isLUB_pair α B₂.toSemilatticeSup a b).1 hx),
     fun x hx ↦ (hle _ _).mpr ((@isLUB_pair α B₂.toSemilatticeSup a b).2 fun _ h ↦
       (hle _ _).mp (hx h))⟩
  have hinf : B₁.inf = B₂.inf := funext₂ fun a b ↦ @IsGLB.unique α B₁.toPartialOrder _ _ _
    (@isGLB_pair α B₁.toSemilatticeInf a b)
    ⟨fun x hx ↦ (hle _ _).mpr ((@isGLB_pair α B₂.toSemilatticeInf a b).1 hx),
     fun x hx ↦ (hle _ _).mpr ((@isGLB_pair α B₂.toSemilatticeInf a b).2 fun _ h ↦
       (hle _ _).mp (hx h))⟩
  have htop : B₁.top = B₂.top :=
    let _ := B₁; le_antisymm ((hle _ _).mpr (by let _ := B₂; exact le_top)) le_top
  have hbot : B₁.bot = B₂.bot :=
    let _ := B₁; le_antisymm bot_le ((hle _ _).mpr (by let _ := B₂; exact bot_le))
  have hcompl : B₁.compl = B₂.compl := funext fun a ↦ by
    have hd : B₁.inf a (B₂.compl a) = B₁.bot := by
      rw [hinf, hbot]; let _ := B₂; exact _root_.inf_compl_eq_bot
    have hc : B₁.sup a (B₂.compl a) = B₁.top := by
      rw [hsup, htop]; let _ := B₂; exact _root_.sup_compl_eq_top
    let _ := B₁
    exact (isCompl_compl (x := a)).right_unique ⟨disjoint_iff.mpr hd, codisjoint_iff.mpr hc⟩
  have hsdiff : B₁.sdiff = B₂.sdiff := funext₂ fun a b ↦
    (@BooleanAlgebra.sdiff_eq α B₁ a b).trans <| (congrArg (fun f ↦ f a (B₁.compl b)) hinf).trans
      <| (congrArg (B₂.inf a ·) (congrFun hcompl b)).trans
        (@BooleanAlgebra.sdiff_eq α B₂ a b).symm
  have hhimp : B₁.himp = B₂.himp := funext₂ fun a b ↦
    (@BooleanAlgebra.himp_eq α B₁ a b).trans <| (congrArg (fun f ↦ f b (B₁.compl a)) hsup).trans
      <| (congrArg (B₂.sup b ·) (congrFun hcompl a)).trans (@BooleanAlgebra.himp_eq α B₂ a b).symm
  exact booleanAlgebra_eq_of_fields B₁ B₂
    (distribLattice_eq_of_eq B₁.toDistribLattice B₂.toDistribLattice
      (PartialOrder.ext hle) hsup hinf)
    hcompl hsdiff hhimp htop hbot

/-- Extensionality for `PartialBooleanAlgebra`: two structures on `V` with the same `components`
and equivalent ambient partial orders are equal. -/
theorem ext {V : Type u} {P₁ P₂ : PartialBooleanAlgebra V} (hc : P₁.components = P₂.components)
    (hle : ∀ x y : V, @LE.le V P₁.toLE x y ↔ @LE.le V P₂.toLE x y) : P₁ = P₂ := by
  have hpo : P₁.toPartialOrder = P₂.toPartialOrder := PartialOrder.ext hle
  have hba : ∀ (B : Set V) (h₁ : B ∈ P₁.components) (h₂ : B ∈ P₂.components),
      P₁.boolAlg B h₁ = P₂.boolAlg B h₂ := fun B h₁ h₂ ↦
    booleanAlgebra_eq_of_le_iff _ _ fun a b ↦ by rw [P₁.coe_le_coe h₁, P₂.coe_le_coe h₂, hle]
  have hcf : P₁.compl = P₂.compl := funext fun x ↦ by
    obtain ⟨B, hB₁, hx⟩ := P₁.mem_component x
    rw [← P₁.coe_compl hB₁ ⟨x, hx⟩, ← P₂.coe_compl (hc ▸ hB₁) ⟨x, hx⟩, hba B hB₁ (hc ▸ hB₁)]
  have hcm : P₁.toCompl = P₂.toCompl := congrArg Compl.mk hcf
  cases P₁; cases P₂; simp only at hpo hcm hc; subst hpo hcm hc; congr
  · exact @Subsingleton.elim _ (@BoundedOrder.instSubsingleton V _) _ _
  · funext B hB; exact hba B hB hB

end Extensionality

section SmartConstructors

/-- Construct a `PartialBooleanAlgebra V` from explicit order, bounds, complementation, covering
components `components`, local `BooleanAlgebra` structures, and axioms (P1)--(P6). -/
@[expose, instance_reducible] def ofComponents {V : Type u} (components : Set (Set V))
    (boolAlg : ∀ B, B ∈ components → BooleanAlgebra B) (le : V → V → Prop)
    (le_refl : ∀ x, le x x) (le_trans : ∀ x y z, le x y → le y z → le x z)
    (le_antisymm : ∀ x y, le x y → le y x → x = y) (bot top : V)
    (bot_le : ∀ x, le bot x) (le_top : ∀ x, le x top) (compl : V → V) (bot_ne_top : bot ≠ top)
    (mem_component : ∀ x : V, ∃ B ∈ components, x ∈ B)
    (bot_mem : ∀ {B}, B ∈ components → bot ∈ B) (top_mem : ∀ {B}, B ∈ components → top ∈ B)
    (coe_bot : ∀ {B} (hB : B ∈ components), ((@Bot.bot B (boolAlg B hB).toBot : B) : V) = bot)
    (coe_top : ∀ {B} (hB : B ∈ components), ((@Top.top B (boolAlg B hB).toTop : B) : V) = top)
    (inter_mem : ∀ {B₁ B₂}, B₁ ∈ components → B₂ ∈ components → B₁ ∩ B₂ ∈ components)
    (coe_le_coe : ∀ {B} (hB : B ∈ components) {x y : B},
      @LE.le B (boolAlg B hB).toLE x y ↔ le x y)
    (coe_compl : ∀ {B} (hB : B ∈ components) (x : B),
      ((@Compl.compl B (boolAlg B hB).toCompl x : B) : V) = compl x)
    (coe_sup_of_subset : ∀ {B₁ B₂} (h₁ : B₁ ∈ components) (h₂ : B₂ ∈ components)
      (hsub : B₁ ⊆ B₂) (x y : B₁), ((let _ := boolAlg B₁ h₁; x ⊔ y : B₁) : V) =
        ((let _ := boolAlg B₂ h₂; ⟨x.1, hsub x.2⟩ ⊔ ⟨y.1, hsub y.2⟩ : B₂) : V))
    (exists_component_of_pairwise_compatible : ∀ {s : Finset V},
      (∀ x ∈ s, ∀ y ∈ s, ∃ B ∈ components, x ∈ B ∧ y ∈ B) → ∃ B ∈ components, (s : Set V) ⊆ B)
    (compatible_of_le : ∀ {x y : V}, le x y → ∃ B ∈ components, x ∈ B ∧ y ∈ B) :
    PartialBooleanAlgebra V :=
  { le, le_refl, le_trans, le_antisymm, bot, top, bot_le, le_top, compl,
    exists_pair_ne := ⟨bot, top, bot_ne_top⟩, components, boolAlg, mem_component, bot_mem,
    top_mem, coe_bot, coe_top, inter_mem, coe_le_coe, coe_compl, coe_sup_of_subset,
    exists_component_of_pairwise_compatible, compatible_of_le }

/-- Construct a `PartialBooleanAlgebra V` on a type already equipped with `PartialOrder V`,
`BoundedOrder V`, and `Nontrivial V`, preserving those order and bound instances. -/
@[expose, instance_reducible] def ofOrderComponents {V : Type u} [PartialOrder V] [BoundedOrder V]
    [Nontrivial V] (compl : V → V) (components : Set (Set V))
    (boolAlg : ∀ B, B ∈ components → BooleanAlgebra B)
    (mem_component : ∀ x : V, ∃ B ∈ components, x ∈ B)
    (bot_mem : ∀ {B}, B ∈ components → (⊥ : V) ∈ B)
    (top_mem : ∀ {B}, B ∈ components → (⊤ : V) ∈ B)
    (coe_bot : ∀ {B} (hB : B ∈ components), ((@Bot.bot B (boolAlg B hB).toBot : B) : V) = ⊥)
    (coe_top : ∀ {B} (hB : B ∈ components), ((@Top.top B (boolAlg B hB).toTop : B) : V) = ⊤)
    (inter_mem : ∀ {B₁ B₂}, B₁ ∈ components → B₂ ∈ components → B₁ ∩ B₂ ∈ components)
    (coe_le_coe : ∀ {B} (hB : B ∈ components) {x y : B},
      @LE.le B (boolAlg B hB).toLE x y ↔ (x : V) ≤ (y : V))
    (coe_compl : ∀ {B} (hB : B ∈ components) (x : B),
      ((@Compl.compl B (boolAlg B hB).toCompl x : B) : V) = compl x)
    (coe_sup_of_subset : ∀ {B₁ B₂} (h₁ : B₁ ∈ components) (h₂ : B₂ ∈ components)
      (hsub : B₁ ⊆ B₂) (x y : B₁), ((let _ := boolAlg B₁ h₁; x ⊔ y : B₁) : V) =
        ((let _ := boolAlg B₂ h₂; ⟨x.1, hsub x.2⟩ ⊔ ⟨y.1, hsub y.2⟩ : B₂) : V))
    (exists_component_of_pairwise_compatible : ∀ {s : Finset V},
      (∀ x ∈ s, ∀ y ∈ s, ∃ B ∈ components, x ∈ B ∧ y ∈ B) → ∃ B ∈ components, (s : Set V) ⊆ B)
    (compatible_of_le : ∀ {x y : V}, x ≤ y → ∃ B ∈ components, x ∈ B ∧ y ∈ B) :
    PartialBooleanAlgebra V :=
  { compl, components, boolAlg, mem_component, bot_mem, top_mem, coe_bot, coe_top, inter_mem,
    coe_le_coe, coe_compl, coe_sup_of_subset, exists_component_of_pairwise_compatible,
    compatible_of_le }

private def equivSetEquiv {V₁ : Type u} {V₂ : Type v} (e : V₁ ≃ V₂) (B₂ : Set V₂) :
    (e ⁻¹' B₂) ≃ B₂ where
  toFun x := ⟨e x.1, x.2⟩; invFun y := ⟨e.symm y.1, by simp [y.2]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)

/-- Transport a `PartialBooleanAlgebra V₁` structure across an equivalence `e : V₁ ≃ V₂`. -/
@[instance_reducible] noncomputable def ofEquiv {V₁ : Type u} {V₂ : Type v}
    [PartialBooleanAlgebra V₁] (e : V₁ ≃ V₂) : PartialBooleanAlgebra V₂ :=
  let comps : Set (Set V₂) := Set.image e '' components
  let hpre : ∀ {B₂ : Set V₂}, B₂ ∈ comps → (e ⁻¹' B₂) ∈ components := by
    rintro B₂ ⟨B₁, hB₁, rfl⟩; simpa [e.preimage_image B₁] using hB₁
  let ba : ∀ B₂, B₂ ∈ comps → BooleanAlgebra B₂ := fun B₂ hB₂ ↦
    let _ := boolAlg (e ⁻¹' B₂) (hpre hB₂); (equivSetEquiv e B₂).symm.booleanAlgebra
  ofComponents comps ba (fun x y ↦ e.symm x ≤ e.symm y) (fun _ ↦ le_rfl)
    (fun _ _ _ ↦ le_trans) (fun _ _ h₁ h₂ ↦ e.symm.injective (le_antisymm h₁ h₂))
    (e ⊥) (e ⊤) (fun _ ↦ by simp) (fun _ ↦ by simp) (fun x ↦ e (e.symm x)ᶜ)
    (fun h ↦ _root_.bot_ne_top (e.injective h))
    (fun x ↦ let ⟨B, hB, hx⟩ := mem_component (e.symm x)
      ⟨e '' B, ⟨B, hB, rfl⟩, e.symm x, hx, e.apply_symm_apply x⟩)
    (fun ⟨B₁, hB₁, hC⟩ ↦ hC ▸ ⟨⊥, bot_mem hB₁, rfl⟩)
    (fun ⟨B₁, hB₁, hC⟩ ↦ hC ▸ ⟨⊤, top_mem hB₁, rfl⟩)
    (fun hB₂ ↦ congrArg e (coe_bot (V := V₁) (hpre hB₂)))
    (fun hB₂ ↦ congrArg e (coe_top (V := V₁) (hpre hB₂)))
    (fun ⟨B₁, h₁, hC₁⟩ ⟨B₁', h₁', hC₂⟩ ↦
      hC₁ ▸ hC₂ ▸ ⟨B₁ ∩ B₁', inter_mem h₁ h₁', Set.image_inter e.injective⟩)
    (fun hB₂ ↦ coe_le_coe (V := V₁) (hpre hB₂))
    (fun hB₂ _ ↦ congrArg e (coe_compl (V := V₁) (hpre hB₂) _))
    (fun h₁ h₂ hsub _ _ ↦
      congrArg e (coe_sup_of_subset (V := V₁) (hpre h₁) (hpre h₂) (Set.preimage_mono hsub) _ _))
    (fun {s} hs ↦ by
      classical
      obtain ⟨B₁, hB₁, hsB⟩ := exists_component_of_pairwise_compatible (s := s.image e.symm)
        fun x₁ hx₁ y₁ hy₁ ↦ by
          rcases Finset.mem_image.mp hx₁ with ⟨x, hx, rfl⟩
          rcases Finset.mem_image.mp hy₁ with ⟨y, hy, rfl⟩
          obtain ⟨B₂, ⟨B₁, hB₁, rfl⟩, ⟨a, ha, hax⟩, ⟨b, hb, hby⟩⟩ := hs x hx y hy
          rw [← hax, e.symm_apply_apply, ← hby, e.symm_apply_apply]; exact ⟨B₁, hB₁, ha, hb⟩
      exact ⟨e '' B₁, ⟨B₁, hB₁, rfl⟩, fun x hx ↦
        ⟨e.symm x, hsB (Finset.mem_image_of_mem e.symm hx), e.apply_symm_apply x⟩⟩)
    (fun hxy ↦ let ⟨B₁, hB₁, hx, hy⟩ := compatible_of_le hxy
      ⟨e '' B₁, ⟨B₁, hB₁, rfl⟩,
        ⟨e.symm _, hx, e.apply_symm_apply _⟩, ⟨e.symm _, hy, e.apply_symm_apply _⟩⟩)

theorem ofEquiv_components {V₁ : Type u} {V₂ : Type v} [PartialBooleanAlgebra V₁] (e : V₁ ≃ V₂) :
    (ofEquiv e).components = Set.image e '' components := by rfl

theorem ofEquiv_le_iff {V₁ : Type u} {V₂ : Type v} [PartialBooleanAlgebra V₁] (e : V₁ ≃ V₂)
    (x y : V₂) : @LE.le V₂ (ofEquiv e).toLE x y ↔ e.symm x ≤ e.symm y := by exact Iff.rfl

theorem ofEquiv_bot {V₁ : Type u} {V₂ : Type v} [PartialBooleanAlgebra V₁] (e : V₁ ≃ V₂) :
    @Bot.bot V₂ (ofEquiv e).toBot = e ⊥ := by rfl

theorem ofEquiv_top {V₁ : Type u} {V₂ : Type v} [PartialBooleanAlgebra V₁] (e : V₁ ≃ V₂) :
    @Top.top V₂ (ofEquiv e).toTop = e ⊤ := by rfl

theorem ofEquiv_compl {V₁ : Type u} {V₂ : Type v} [PartialBooleanAlgebra V₁] (e : V₁ ≃ V₂)
    (x : V₂) : @Compl.compl V₂ (ofEquiv e).toCompl x = e (e.symm x)ᶜ := by rfl

/-- Transport a `PartialBooleanAlgebra V₁` structure along a complement-preserving order
isomorphism `e : V₁ ≃o V₂`, preserving existing order, bound, and complement instances on `V₂`. -/
@[instance_reducible] noncomputable def ofOrderEquiv {V₁ : Type u} {V₂ : Type v}
    [PartialBooleanAlgebra V₁] [PartialOrder V₂] [BoundedOrder V₂] [Compl V₂] [Nontrivial V₂]
    (e : V₁ ≃o V₂) (hcompl : ∀ x : V₁, e xᶜ = (e x)ᶜ) : PartialBooleanAlgebra V₂ :=
  let P0 := ofEquiv e.toEquiv
  have hle : ∀ x y : V₂, @LE.le V₂ P0.toLE x y ↔ x ≤ y := fun x y ↦ by
    change e.toEquiv.symm x ≤ e.toEquiv.symm y ↔ x ≤ y
    rw [← e.map_rel_iff, ← RelIso.coe_fn_toEquiv, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hbot : e ⊥ = ⊥ := OrderIso.map_bot e; have htop : e ⊤ = ⊤ := OrderIso.map_top e
  ofOrderComponents Compl.compl P0.components P0.boolAlg P0.mem_component
    (fun hB ↦ hbot ▸ P0.bot_mem hB) (fun hB ↦ htop ▸ P0.top_mem hB)
    (fun hB ↦ (P0.coe_bot hB).trans hbot) (fun hB ↦ (P0.coe_top hB).trans htop) P0.inter_mem
    (fun hB ↦ (P0.coe_le_coe hB).trans (hle _ _))
    (fun hB x ↦ by
      rw [P0.coe_compl hB x, ofEquiv_compl]; change e (e.toEquiv.symm x.1)ᶜ = x.1ᶜ
      rw [hcompl, ← RelIso.coe_fn_toEquiv, Equiv.apply_symm_apply])
    P0.coe_sup_of_subset P0.exists_component_of_pairwise_compatible
    (fun hxy ↦ P0.compatible_of_le ((hle _ _).mpr hxy))

theorem ofOrderEquiv_components {V₁ : Type u} {V₂ : Type v} [PartialBooleanAlgebra V₁]
    [PartialOrder V₂] [BoundedOrder V₂] [Compl V₂] [Nontrivial V₂]
    (e : V₁ ≃o V₂) (hc : ∀ x : V₁, e xᶜ = (e x)ᶜ) :
    (ofOrderEquiv e hc).components = Set.image e '' components := by rfl

end SmartConstructors

/-! ### Compatibility, local Boolean operations, orthogonality, and the OMP bridge -/

section CompatibilityAndLocalOps

variable {V : Type u} [PartialBooleanAlgebra V]

/-- Two elements `x, y : V` are **compatible** (`x ≃ₚ y`) if they belong to a common Boolean
component `B ∈ components`. -/
def Compatible (x y : V) : Prop := ∃ B ∈ components, x ∈ B ∧ y ∈ B

/-- Scoped notation `x ≃ₚ y` for compatibility in a partial Boolean algebra. -/
scoped[PartialBooleanAlgebra] infixl:50 " ≃ₚ " => PartialBooleanAlgebra.Compatible

lemma compatible_def (x y : V) : Compatible x y = ∃ B ∈ components, x ∈ B ∧ y ∈ B := by rfl

theorem compatible_iff {x y : V} : Compatible x y ↔ ∃ B ∈ components, x ∈ B ∧ y ∈ B := Iff.rfl

@[simp] theorem Compatible.refl (x : V) : Compatible x x :=
  let ⟨B, hB, hx⟩ := mem_component x; ⟨B, hB, hx, hx⟩

instance instReflCompatible : Std.Refl (Compatible (V := V)) := ⟨Compatible.refl⟩

theorem Compatible.symm {x y : V} (h : Compatible x y) : Compatible y x :=
  let ⟨B, hB, hx, hy⟩ := h; ⟨B, hB, hy, hx⟩

theorem compatible_comm (x y : V) : Compatible x y ↔ Compatible y x :=
  ⟨Compatible.symm, Compatible.symm⟩

instance instSymmCompatible : Std.Symm (Compatible (V := V)) := ⟨fun _ _ h ↦ h.symm⟩

@[simp] theorem compatible_bot_left (x : V) : Compatible ⊥ x :=
  let ⟨B, hB, hx⟩ := mem_component x; ⟨B, hB, bot_mem hB, hx⟩

@[simp] theorem compatible_bot_right (x : V) : Compatible x ⊥ := (compatible_bot_left x).symm

@[simp] theorem compatible_top_left (x : V) : Compatible ⊤ x :=
  let ⟨B, hB, hx⟩ := mem_component x; ⟨B, hB, top_mem hB, hx⟩

@[simp] theorem compatible_top_right (x : V) : Compatible x ⊤ := (compatible_top_left x).symm

/-- Double complement `xᶜᶜ = x` in a partial Boolean algebra. -/
@[simp, grind =] theorem compl_compl (x : V) : xᶜᶜ = x := by
  obtain ⟨B, hB, hx⟩ := mem_component x; let _ := boolAlg B hB
  have h1 := coe_compl hB ⟨x, hx⟩; have h2 := coe_compl hB (⟨x, hx⟩ᶜ : B)
  rw [h1] at h2; rw [← h2, show (((⟨x, hx⟩ : B)ᶜᶜ : B) : V) = x from by rw [_root_.compl_compl]]

@[simp, grind =] theorem compl_inj {x y : V} : xᶜ = yᶜ ↔ x = y :=
  ⟨fun h ↦ by simpa only [compl_compl] using congrArg Compl.compl h, congrArg Compl.compl⟩

@[simp, grind =] theorem compatible_compl_right_iff (x y : V) :
    Compatible x yᶜ ↔ Compatible x y :=
  ⟨fun ⟨B, hB, hx, hy⟩ ↦ ⟨B, hB, hx, compl_compl y ▸ compl_mem hB hy⟩,
   fun ⟨B, hB, hx, hy⟩ ↦ ⟨B, hB, hx, compl_mem hB hy⟩⟩

@[simp, grind =] theorem compatible_compl_left_iff (x y : V) :
    Compatible xᶜ y ↔ Compatible x y := by
  rw [compatible_comm, compatible_compl_right_iff, compatible_comm]

theorem Compatible.compl_right {x y : V} (h : Compatible x y) : Compatible x yᶜ :=
  (compatible_compl_right_iff x y).mpr h

theorem Compatible.compl_left {x y : V} (h : Compatible x y) : Compatible xᶜ y :=
  (compatible_compl_left_iff x y).mpr h

theorem compatible_compl_self (x : V) : Compatible x xᶜ := (Compatible.refl x).compl_right

theorem Compatible.of_le {x y : V} (h : x ≤ y) : Compatible x y := compatible_of_le h

/-- Three pairwise compatible elements lie in a single Boolean component. -/
theorem exists_component_of_triple {x y z : V}
    (hxy : Compatible x y) (hxz : Compatible x z) (hyz : Compatible y z) :
    ∃ B ∈ components, x ∈ B ∧ y ∈ B ∧ z ∈ B := by
  classical
  obtain ⟨B, hB, hsub⟩ := exists_component_of_pairwise_compatible (s := {x, y, z}) fun u hu v hv ↦
    by simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
       rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
         first | exact Compatible.refl _ | exact hxy | exact hxz | exact hyz |
           exact hxy.symm | exact hxz.symm | exact hyz.symm
  exact ⟨B, hB, hsub (by simp), hsub (by simp), hsub (by simp)⟩

/-- Local meet `x ⊓ y` of a compatible pair `h : Compatible x y`. -/
noncomputable def Compatible.inf {x y : V} (h : Compatible x y) : V :=
  let B := Classical.choose h; let hS := Classical.choose_spec h
  let _ := boolAlg B hS.1; ((⟨x, hS.2.1⟩ ⊓ ⟨y, hS.2.2⟩ : B) : V)

/-- Local join `x ⊔ y` of a compatible pair `h : Compatible x y`. -/
noncomputable def Compatible.sup {x y : V} (h : Compatible x y) : V :=
  let B := Classical.choose h; let hS := Classical.choose_spec h
  let _ := boolAlg B hS.1; ((⟨x, hS.2.1⟩ ⊔ ⟨y, hS.2.2⟩ : B) : V)

/-- Local joins are independent of the enclosing component `B ∈ components`. -/
theorem Compatible.sup_eq_component_sup {x y : V} (h : Compatible x y)
    {B : Set V} (hB : B ∈ components) (hx : x ∈ B) (hy : y ∈ B) :
    h.sup = ((let _ := boolAlg B hB; ⟨x, hx⟩ ⊔ ⟨y, hy⟩ : B) : V) :=
  let hS := Classical.choose_spec h; let hI := inter_mem hS.1 hB
  (coe_sup_of_subset hI hS.1 Set.inter_subset_left ⟨x, hS.2.1, hx⟩ ⟨y, hS.2.2, hy⟩).symm.trans
    (coe_sup_of_subset hI hB Set.inter_subset_right ⟨x, hS.2.1, hx⟩ ⟨y, hS.2.2, hy⟩)

/-- Local meets are independent of the enclosing component `B ∈ components`. -/
theorem Compatible.inf_eq_component_inf {x y : V} (h : Compatible x y)
    {B : Set V} (hB : B ∈ components) (hx : x ∈ B) (hy : y ∈ B) :
    h.inf = ((let _ := boolAlg B hB; ⟨x, hx⟩ ⊓ ⟨y, hy⟩ : B) : V) :=
  let hS := Classical.choose_spec h; let hI := inter_mem hS.1 hB
  (coe_inf_of_subset hI hS.1 Set.inter_subset_left ⟨x, hS.2.1, hx⟩ ⟨y, hS.2.2, hy⟩).symm.trans
    (coe_inf_of_subset hI hB Set.inter_subset_right ⟨x, hS.2.1, hx⟩ ⟨y, hS.2.2, hy⟩)

/-- Ambient complementation agrees with component complementation in any enclosing component. -/
theorem compl_eq_component_compl {x : V} {B : Set V} (hB : B ∈ components) (hx : x ∈ B) :
    xᶜ = ((let _ := boolAlg B hB; (⟨x, hx⟩ : B)ᶜ : B) : V) := (coe_compl hB ⟨x, hx⟩).symm

theorem Compatible.inf_mem {x y : V} (h : Compatible x y)
    {B : Set V} (hB : B ∈ components) (hx : x ∈ B) (hy : y ∈ B) : h.inf ∈ B := by
  rw [h.inf_eq_component_inf hB hx hy]; exact (let _ := boolAlg B hB; (⟨x, hx⟩ ⊓ ⟨y, hy⟩ : B)).2

theorem Compatible.sup_mem {x y : V} (h : Compatible x y)
    {B : Set V} (hB : B ∈ components) (hx : x ∈ B) (hy : y ∈ B) : h.sup ∈ B := by
  rw [h.sup_eq_component_sup hB hx hy]; exact (let _ := boolAlg B hB; (⟨x, hx⟩ ⊔ ⟨y, hy⟩ : B)).2

theorem Compatible.inf_eq_of_compatible {x y : V} (h₁ h₂ : Compatible x y) : h₁.inf = h₂.inf := by
  have ⟨B, hB, hx, hy⟩ := h₂; rw [h₁.inf_eq_component_inf hB hx hy]

theorem Compatible.sup_eq_of_compatible {x y : V} (h₁ h₂ : Compatible x y) : h₁.sup = h₂.sup := by
  have ⟨B, hB, hx, hy⟩ := h₂; rw [h₁.sup_eq_component_sup hB hx hy]

/-- For a compatible pair, `h.inf` is the greatest lower bound of `{x, y}` in `V`. -/
theorem Compatible.isGLB_inf {x y : V} (h : Compatible x y) : IsGLB {x, y} h.inf := by
  have ⟨B, hB, hx, hy⟩ := h; refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · rcases hw with rfl | rfl <;> rw [h.inf_eq_component_inf hB hx hy]
    · exact (coe_le_coe hB).mp (let _ := boolAlg B hB; inf_le_left)
    · exact (coe_le_coe hB).mp (let _ := boolAlg B hB; inf_le_right)
  · have hwx := hw (Set.mem_insert x _); have hwy := hw (Set.mem_insert_of_mem x rfl)
    obtain ⟨B', hB', hw', hx', hy'⟩ :=
      exists_component_of_triple (Compatible.of_le hwx) (Compatible.of_le hwy) h
    rw [h.inf_eq_component_inf hB' hx' hy']; change ((⟨w, hw'⟩ : B') : V) ≤ _
    exact (coe_le_coe hB').mp (let _ := boolAlg B' hB'; le_inf
      ((coe_le_coe hB' (x := ⟨w, hw'⟩) (y := ⟨x, hx'⟩)).mpr hwx)
      ((coe_le_coe hB' (x := ⟨w, hw'⟩) (y := ⟨y, hy'⟩)).mpr hwy))

/-- For a compatible pair, `h.sup` is the least upper bound of `{x, y}` in `V`. -/
theorem Compatible.isLUB_sup {x y : V} (h : Compatible x y) : IsLUB {x, y} h.sup := by
  have ⟨B, hB, hx, hy⟩ := h; refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · rcases hw with rfl | rfl <;> rw [h.sup_eq_component_sup hB hx hy]
    · change ((⟨w, hx⟩ : B) : V) ≤ _
      exact (coe_le_coe hB).mp (let _ := boolAlg B hB; le_sup_left)
    · change ((⟨w, hy⟩ : B) : V) ≤ _
      exact (coe_le_coe hB).mp (let _ := boolAlg B hB; le_sup_right)
  · have hxw := hw (Set.mem_insert x _); have hyw := hw (Set.mem_insert_of_mem x rfl)
    obtain ⟨B', hB', hx', hy', hw'⟩ :=
      exists_component_of_triple h (Compatible.of_le hxw) (Compatible.of_le hyw)
    rw [h.sup_eq_component_sup hB' hx' hy']; change _ ≤ ((⟨w, hw'⟩ : B') : V)
    exact (coe_le_coe hB').mp (let _ := boolAlg B' hB'; sup_le
      ((coe_le_coe hB' (x := ⟨x, hx'⟩) (y := ⟨w, hw'⟩)).mpr hxw)
      ((coe_le_coe hB' (x := ⟨y, hy'⟩) (y := ⟨w, hw'⟩)).mpr hyw))

theorem Compatible.inf_le_left {x y : V} (h : Compatible x y) : h.inf ≤ x :=
  h.isGLB_inf.1 (Set.mem_insert x _)

theorem Compatible.inf_le_right {x y : V} (h : Compatible x y) : h.inf ≤ y :=
  h.isGLB_inf.1 (Set.mem_insert_of_mem x rfl)

theorem Compatible.le_inf {x y w : V} (h : Compatible x y) (hx : w ≤ x) (hy : w ≤ y) :
    w ≤ h.inf := h.isGLB_inf.2 (by rintro z (rfl | rfl) <;> assumption)

theorem Compatible.le_sup_left {x y : V} (h : Compatible x y) : x ≤ h.sup :=
  h.isLUB_sup.1 (Set.mem_insert x _)

theorem Compatible.le_sup_right {x y : V} (h : Compatible x y) : y ≤ h.sup :=
  h.isLUB_sup.1 (Set.mem_insert_of_mem x rfl)

theorem Compatible.sup_le {x y w : V} (h : Compatible x y) (hx : x ≤ w) (hy : y ≤ w) :
    h.sup ≤ w := h.isLUB_sup.2 (by rintro z (rfl | rfl) <;> assumption)

theorem Compatible.inf_comm {x y : V} (h : Compatible x y) : h.inf = h.symm.inf :=
  h.isGLB_inf.unique (Set.pair_comm x y ▸ h.symm.isGLB_inf)

theorem Compatible.sup_comm {x y : V} (h : Compatible x y) : h.sup = h.symm.sup :=
  h.isLUB_sup.unique (Set.pair_comm x y ▸ h.symm.isLUB_sup)

theorem Compatible.inf_eq_left_of_le {x y : V} (h : x ≤ y) : (Compatible.of_le h).inf = x :=
  le_antisymm (Compatible.of_le h).inf_le_left ((Compatible.of_le h).le_inf le_rfl h)

theorem Compatible.sup_eq_right_of_le {x y : V} (h : x ≤ y) : (Compatible.of_le h).sup = y :=
  le_antisymm ((Compatible.of_le h).sup_le h le_rfl) (Compatible.of_le h).le_sup_right

@[simp, grind =] theorem Compatible.inf_compl_eq_bot (x : V) :
    (compatible_compl_self x).inf = ⊥ := by
  obtain ⟨B, hB, hx⟩ := mem_component x
  rw [(compatible_compl_self x).inf_eq_component_inf hB hx (compl_mem hB hx),
    show (⟨xᶜ, compl_mem hB hx⟩ : B) = (let _ := boolAlg B hB; (⟨x, hx⟩ : B)ᶜ) from
      Subtype.ext (coe_compl hB ⟨x, hx⟩).symm, ← coe_bot hB]
  let _ := boolAlg B hB; exact congrArg Subtype.val _root_.inf_compl_eq_bot

@[simp, grind =] theorem Compatible.sup_compl_eq_top (x : V) :
    (compatible_compl_self x).sup = ⊤ := by
  obtain ⟨B, hB, hx⟩ := mem_component x
  rw [(compatible_compl_self x).sup_eq_component_sup hB hx (compl_mem hB hx),
    show (⟨xᶜ, compl_mem hB hx⟩ : B) = (let _ := boolAlg B hB; (⟨x, hx⟩ : B)ᶜ) from
      Subtype.ext (coe_compl hB ⟨x, hx⟩).symm, ← coe_top hB]
  let _ := boolAlg B hB; exact congrArg Subtype.val _root_.sup_compl_eq_top

theorem compl_anti {x y : V} (h : x ≤ y) : yᶜ ≤ xᶜ := by
  obtain ⟨B, hB, hx, hy⟩ := compatible_of_le h
  rw [compl_eq_component_compl hB hx, compl_eq_component_compl hB hy, ← coe_le_coe hB]
  let _ := boolAlg B hB; exact _root_.compl_le_compl ((coe_le_coe hB).mpr h)

@[simp] theorem compl_le_compl_iff {x y : V} : xᶜ ≤ yᶜ ↔ y ≤ x :=
  ⟨fun h ↦ by simpa only [compl_compl] using compl_anti h, compl_anti⟩

theorem le_compl_iff_le_compl {x y : V} : x ≤ yᶜ ↔ y ≤ xᶜ := by
  rw [← compl_le_compl_iff, compl_compl]

theorem compl_le_iff_compl_le {x y : V} : xᶜ ≤ y ↔ yᶜ ≤ x := by
  rw [← compl_le_compl_iff, compl_compl]

@[simp, grind =] theorem compl_bot : (⊥ : V)ᶜ = ⊤ :=
  top_le_iff.mp (by simpa only [compl_compl] using compl_anti (bot_le : ⊥ ≤ (⊤ : V)ᶜ))

@[simp, grind =] theorem compl_top : (⊤ : V)ᶜ = ⊥ := by rw [← compl_bot, compl_compl]

@[simp] theorem compl_eq_top {x : V} : xᶜ = ⊤ ↔ x = ⊥ := by
  rw [← compl_inj, compl_top, compl_compl]

@[simp] theorem compl_eq_bot {x : V} : xᶜ = ⊥ ↔ x = ⊤ := by
  rw [← compl_inj, compl_bot, compl_compl]

/-- De Morgan law for local meets: `(x ⊓ y)ᶜ = xᶜ ⊔ yᶜ`. -/
theorem Compatible.compl_inf {x y : V} (h : Compatible x y) :
    h.infᶜ = h.compl_left.compl_right.sup := by
  have ⟨B, hB, hx, hy⟩ := h; have hxc := compl_mem hB hx; have hyc := compl_mem hB hy
  rw [h.inf_eq_component_inf hB hx hy, h.compl_left.compl_right.sup_eq_component_sup hB hxc hyc,
    ← coe_compl hB]
  let _ := boolAlg B hB
  rw [show (⟨xᶜ, hxc⟩ : B) = (⟨x, hx⟩ : B)ᶜ from Subtype.ext (coe_compl hB ⟨x, hx⟩).symm,
    show (⟨yᶜ, hyc⟩ : B) = (⟨y, hy⟩ : B)ᶜ from Subtype.ext (coe_compl hB ⟨y, hy⟩).symm,
    _root_.compl_inf]

/-- De Morgan law for local joins: `(x ⊔ y)ᶜ = xᶜ ⊓ yᶜ`. -/
theorem Compatible.compl_sup {x y : V} (h : Compatible x y) :
    h.supᶜ = h.compl_left.compl_right.inf :=
  compl_inj.mp (by rw [compl_compl, h.compl_left.compl_right.compl_inf]; simp only [compl_compl])

theorem isGLB_compl (x : V) : IsGLB {x, xᶜ} ⊥ := by
  simpa only [Compatible.inf_compl_eq_bot] using (compatible_compl_self x).isGLB_inf

theorem isLUB_compl (x : V) : IsLUB {x, xᶜ} ⊤ := by
  simpa only [Compatible.sup_compl_eq_top] using (compatible_compl_self x).isLUB_sup

theorem Compatible.compatible_inf_right {x y z : V} (hxy : Compatible x y)
    (hxz : Compatible x z) (hyz : Compatible y z) : Compatible x hyz.inf :=
  let ⟨B, hB, hx, hy, hz⟩ := exists_component_of_triple hxy hxz hyz
  ⟨B, hB, hx, hyz.inf_mem hB hy hz⟩

theorem Compatible.compatible_sup_right {x y z : V} (hxy : Compatible x y)
    (hxz : Compatible x z) (hyz : Compatible y z) : Compatible x hyz.sup :=
  let ⟨B, hB, hx, hy, hz⟩ := exists_component_of_triple hxy hxz hyz
  ⟨B, hB, hx, hyz.sup_mem hB hy hz⟩

theorem Compatible.compatible_inf_inf {x y z : V} (hxy : Compatible x y)
    (hxz : Compatible x z) (hyz : Compatible y z) : Compatible hxy.inf hxz.inf :=
  let ⟨B, hB, hx, hy, hz⟩ := exists_component_of_triple hxy hxz hyz
  ⟨B, hB, hxy.inf_mem hB hx hy, hxz.inf_mem hB hx hz⟩

/-- Distributivity of `⊓` over `⊔` for a pairwise compatible triple `{x, y, z}`. -/
theorem Compatible.inf_sup {x y z : V}
    (hxy : Compatible x y) (hxz : Compatible x z) (hyz : Compatible y z) :
    (hxy.compatible_sup_right hxz hyz).inf = (hxy.compatible_inf_inf hxz hyz).sup := by
  obtain ⟨B, hB, hx, hy, hz⟩ := exists_component_of_triple hxy hxz hyz
  rw [(hxy.compatible_sup_right hxz hyz).inf_eq_component_inf hB hx (hyz.sup_mem hB hy hz),
    (hxy.compatible_inf_inf hxz hyz).sup_eq_component_sup hB
      (hxy.inf_mem hB hx hy) (hxz.inf_mem hB hx hz),
    show (⟨hyz.sup, hyz.sup_mem hB hy hz⟩ : B) = (let _ := boolAlg B hB; ⟨y, hy⟩ ⊔ ⟨z, hz⟩) from
      Subtype.ext (hyz.sup_eq_component_sup hB hy hz),
    show (⟨hxy.inf, hxy.inf_mem hB hx hy⟩ : B) = (let _ := boolAlg B hB; ⟨x, hx⟩ ⊓ ⟨y, hy⟩) from
      Subtype.ext (hxy.inf_eq_component_inf hB hx hy),
    show (⟨hxz.inf, hxz.inf_mem hB hx hz⟩ : B) = (let _ := boolAlg B hB; ⟨x, hx⟩ ⊓ ⟨z, hz⟩) from
      Subtype.ext (hxz.inf_eq_component_inf hB hx hz)]
  let _ := boolAlg B hB
  exact congrArg Subtype.val (_root_.inf_sup_left (⟨x, hx⟩ : B) ⟨y, hy⟩ ⟨z, hz⟩)

/-- Two elements `x, y : V` are **orthogonal** (`x ⊥ₚ y`) if they are compatible and `x ≤ yᶜ`. -/
def Orthogonal (x y : V) : Prop := Compatible x y ∧ x ≤ yᶜ

/-- Scoped notation `x ⊥ₚ y` for orthogonality in a partial Boolean algebra. -/
scoped[PartialBooleanAlgebra] infixl:50 " ⊥ₚ " => PartialBooleanAlgebra.Orthogonal

lemma orthogonal_def (x y : V) : Orthogonal x y = (Compatible x y ∧ x ≤ yᶜ) := by rfl

theorem orthogonal_iff {x y : V} : Orthogonal x y ↔ x ≤ yᶜ :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨(compatible_compl_right_iff x y).mp (Compatible.of_le h), h⟩⟩

theorem le_compl_of_orthogonal {x y : V} (h : Orthogonal x y) : x ≤ yᶜ := h.2

theorem Orthogonal.symm {x y : V} (h : Orthogonal x y) : Orthogonal y x :=
  orthogonal_iff.mpr (le_compl_iff_le_compl.mp h.2)

theorem orthogonal_comm (x y : V) : Orthogonal x y ↔ Orthogonal y x :=
  ⟨Orthogonal.symm, Orthogonal.symm⟩

instance instSymmOrthogonal : Std.Symm (Orthogonal (V := V)) := ⟨fun _ _ h ↦ h.symm⟩

@[simp] theorem orthogonal_bot_left (x : V) : Orthogonal ⊥ x := orthogonal_iff.mpr bot_le

@[simp] theorem orthogonal_bot_right (x : V) : Orthogonal x ⊥ := (orthogonal_bot_left x).symm

@[simp] theorem orthogonal_compl_self (x : V) : Orthogonal xᶜ x := orthogonal_iff.mpr le_rfl

@[simp] theorem orthogonal_self_iff {x : V} : Orthogonal x x ↔ x = ⊥ := by
  rw [orthogonal_iff]; refine ⟨fun h ↦ le_bot_iff.mp ((isGLB_compl x).2 ?_), fun h ↦ h ▸ bot_le⟩
  rintro y (rfl | rfl) <;> [exact le_rfl; exact h]

theorem Orthogonal.compatible {x y : V} (h : Orthogonal x y) : Compatible x y := h.1

theorem Orthogonal.of_le_left {x x' y : V} (hxx' : x ≤ x') (h : Orthogonal x' y) :
    Orthogonal x y := orthogonal_iff.mpr (hxx'.trans h.2)

theorem Orthogonal.of_le_right {x y y' : V} (hyy' : y ≤ y') (h : Orthogonal x y') :
    Orthogonal x y := (h.symm.of_le_left hyy').symm

theorem Orthogonal.inf_eq_bot {x y : V} (h : Orthogonal x y) : h.compatible.inf = ⊥ :=
  le_bot_iff.mp <| (isGLB_compl y).2 <| by
    rintro z (rfl | rfl); exacts [h.compatible.inf_le_right, h.compatible.inf_le_left.trans h.2]

end CompatibilityAndLocalOps

section WeakOMLAndOMPBridge

section WeakOML

variable {V : Type u} [PartialBooleanAlgebra V]

theorem compatible_compl_left_of_le {a b : V} (h : a ≤ b) : Compatible aᶜ b :=
  (compatible_compl_left_iff a b).mpr (Compatible.of_le h)

theorem compatible_inf_compl_of_le {a b : V} (h : a ≤ b) :
    Compatible a (compatible_compl_left_of_le h).symm.inf :=
  (Compatible.of_le h).compatible_inf_right (compatible_compl_self a)
    (compatible_compl_left_of_le h).symm

theorem orthogonal_inf_compl_of_le {a b : V} (h : a ≤ b) :
    Orthogonal a (compatible_compl_left_of_le h).symm.inf :=
  orthogonal_iff.mpr (le_compl_iff_le_compl.mp (compatible_compl_left_of_le h).symm.inf_le_right)

/-- **Weak orthomodular law**: whenever `a ≤ b` in a partial Boolean algebra, `b` decomposes as
the local join `a ⊔ (b ⊓ aᶜ)` inside a common Boolean component. -/
theorem weak_orthomodular {a b : V} (h : a ≤ b) :
    ∃ (hbc : Compatible b aᶜ) (hjoin : Compatible a hbc.inf), hjoin.sup = b := by
  have hbc : Compatible b aᶜ := (compatible_compl_left_of_le h).symm
  have hjoin : Compatible a hbc.inf := compatible_inf_compl_of_le h
  refine ⟨hbc, hjoin, ?_⟩
  obtain ⟨B, hB, ha, hb, hac⟩ :=
    exists_component_of_triple (Compatible.of_le h) (compatible_compl_self a) hbc
  have hm := hbc.inf_mem hB hb hac; rw [hjoin.sup_eq_component_sup hB ha hm]
  rw [show (⟨hbc.inf, hm⟩ : B) = (let _ := boolAlg B hB; ⟨b, hb⟩ ⊓ (⟨a, ha⟩ : B)ᶜ) from by
    let _ := boolAlg B hB
    exact Subtype.ext <| (hbc.inf_eq_component_inf hB hb hac).trans <|
      congrArg Subtype.val (congrArg (⟨b, hb⟩ ⊓ ·) (Subtype.ext (coe_compl hB ⟨a, ha⟩).symm))]
  let _ := boolAlg B hB
  refine congrArg Subtype.val (show (⟨a, ha⟩ : B) ⊔ (⟨b, hb⟩ ⊓ (⟨a, ha⟩ : B)ᶜ) = ⟨b, hb⟩ from ?_)
  conv_lhs => lhs; rw [← inf_of_le_right (a := ⟨b, hb⟩) (b := ⟨a, ha⟩) ((coe_le_coe hB).mpr h)]
  rw [← inf_sup_left, _root_.sup_compl_eq_top, inf_top_eq]

end WeakOML

/-- Underlying `PaperLib.Orthoposet V` of a partial Boolean algebra (exposed as a `def`). -/
@[instance_reducible] def toOrthoposet (V : Type u) [PartialBooleanAlgebra V] :
    PaperLib.Orthoposet V where
  compl_compl := compl_compl; compl_anti := compl_anti
  isLUB_compl := isLUB_compl; isGLB_compl := isGLB_compl

/-- Underlying `PaperLib.OrthomodularPoset V` of a partial Boolean algebra (exposed as a `def`). -/
@[instance_reducible] noncomputable def toOrthomodularPoset (V : Type u)
    [PartialBooleanAlgebra V] : PaperLib.OrthomodularPoset V where
  toOrthoposet := toOrthoposet V
  exists_sup_of_le_compl hxy := let h := (orthogonal_iff.mpr hxy).compatible; ⟨h.sup, h.isLUB_sup⟩
  orthomodular {x y} hxy := by
    obtain ⟨hbc, hjoin, hsup⟩ := weak_orthomodular hxy
    exact ⟨hbc.inf, hbc.isGLB_inf, by convert hjoin.isLUB_sup; exact hsup.symm⟩

variable {V : Type u} [PartialBooleanAlgebra V]

theorem toOrthoposet_le_iff {x y : V} :
    @LE.le V (toOrthoposet V).toLE x y ↔ x ≤ y := by exact Iff.rfl

theorem toOrthoposet_compl (x : V) :
    @Compl.compl V (toOrthoposet V).toCompl x = xᶜ := by rfl

theorem toOrthomodularPoset_toOrthoposet :
    (toOrthomodularPoset V).toOrthoposet = toOrthoposet V := by rfl

/-- Orthogonality in `toOrthomodularPoset V` coincides with `PartialBooleanAlgebra.Orthogonal`. -/
theorem toOrthomodularPoset_orthogonal_iff {x y : V} :
    @PaperLib.Orthoposet.Orthogonal V (toOrthomodularPoset V).toOrthoposet x y ↔
      Orthogonal x y := by
  rw [toOrthomodularPoset_toOrthoposet]
  change @LE.le V (toOrthoposet V).toLE x (@Compl.compl V (toOrthoposet V).toCompl y) ↔
    Orthogonal x y
  rw [toOrthoposet_le_iff, toOrthoposet_compl]; exact orthogonal_iff.symm

/-- Orthogonal joins in `toOrthomodularPoset V` coincide with local compatible joins. -/
theorem toOrthomodularPoset_orthJoin_eq {x y : V}
    (h : @PaperLib.Orthoposet.Orthogonal V (toOrthomodularPoset V).toOrthoposet x y) :
    @PaperLib.OrthomodularPoset.orthJoin V (toOrthomodularPoset V) x y h =
      (toOrthomodularPoset_orthogonal_iff.mp h).compatible.sup :=
  let _ := toOrthomodularPoset V
  (PaperLib.OrthomodularPoset.eq_orthJoin_of_isLUB h
    (toOrthomodularPoset_orthogonal_iff.mp h).compatible.isLUB_sup).symm

private lemma boolAlg_triple_orth {α : Type*} (B : BooleanAlgebra α) (x y : α) :
    let _ := B
    (x ⊓ y ≤ (x ⊓ yᶜ)ᶜ ∧ x ⊓ y ≤ (xᶜ ⊓ y)ᶜ ∧ x ⊓ yᶜ ≤ (xᶜ ⊓ y)ᶜ) ∧
      (x ⊓ y) ⊔ (x ⊓ yᶜ) = x ∧ (x ⊓ y) ⊔ (xᶜ ⊓ y) = y := by
  let _ := B
  exact ⟨⟨inf_le_right.trans (by rw [_root_.compl_inf, _root_.compl_compl]; exact le_sup_right),
    inf_le_left.trans (by rw [_root_.compl_inf, _root_.compl_compl]; exact le_sup_left),
    inf_le_left.trans (by rw [_root_.compl_inf, _root_.compl_compl]; exact le_sup_left)⟩,
    by rw [← inf_sup_left, _root_.sup_compl_eq_top, inf_top_eq],
    by rw [← inf_sup_right, _root_.sup_compl_eq_top, top_inf_eq]⟩

/-- Mackey compatibility in `toOrthomodularPoset V` coincides with component compatibility in
`PartialBooleanAlgebra V`. -/
theorem toOrthomodularPoset_areCompatible_iff {x y : V} :
    @PaperLib.OrthomodularPoset.AreCompatible V (toOrthomodularPoset V) x y ↔ Compatible x y := by
  let _ := toOrthomodularPoset V
  rw [PaperLib.OrthomodularPoset.areCompatible_iff_exists_orth_triple]
  refine ⟨?_, fun ⟨B, hB, hx, hy⟩ ↦ ?_⟩
  · rintro ⟨u, v, w, huv, huw, hvw, hx, hy⟩
    have c1 := (toOrthomodularPoset_orthogonal_iff.mp huv).compatible
    have c2 := (toOrthomodularPoset_orthogonal_iff.mp huw).compatible
    have c3 := (toOrthomodularPoset_orthogonal_iff.mp hvw).compatible
    obtain ⟨B, hB, hu, hv, hw⟩ := exists_component_of_triple c1 c2 c3
    exact ⟨B, hB, hx.unique c1.isLUB_sup ▸ c1.sup_mem hB hu hv,
      hy.unique c2.isLUB_sup ▸ c2.sup_mem hB hu hw⟩
  · obtain ⟨⟨h₁, h₂, h₃⟩, hs₁, hs₂⟩ := boolAlg_triple_orth (boolAlg B hB) ⟨x, hx⟩ ⟨y, hy⟩
    let _ := boolAlg B hB
    let u : B := ⟨x, hx⟩ ⊓ ⟨y, hy⟩; let v : B := ⟨x, hx⟩ ⊓ ⟨y, hy⟩ᶜ
    let w : B := ⟨x, hx⟩ᶜ ⊓ ⟨y, hy⟩
    have hcl : ∀ {a b : B}, @LE.le B (boolAlg B hB).toLE a
        (@Compl.compl B (boolAlg B hB).toCompl b) →
        @PaperLib.Orthoposet.Orthogonal V (toOrthomodularPoset V).toOrthoposet a b :=
      fun {a b} hab ↦ by
      have h' := (coe_le_coe hB).mp hab; rw [coe_compl hB b] at h'
      exact toOrthomodularPoset_orthogonal_iff.mpr (orthogonal_iff.mpr h')
    have cuv : Compatible (u : V) v := ⟨B, hB, u.2, v.2⟩
    have cuw : Compatible (u : V) w := ⟨B, hB, u.2, w.2⟩
    refine ⟨u, v, w, hcl h₁, hcl h₂, hcl h₃, ?_, ?_⟩
    · exact ((cuv.sup_eq_component_sup hB u.2 v.2).trans
        (congrArg Subtype.val hs₁) : cuv.sup = x) ▸ cuv.isLUB_sup
    · exact ((cuw.sup_eq_component_sup hB u.2 w.2).trans
        (congrArg Subtype.val hs₂) : cuw.sup = y) ▸ cuw.isLUB_sup

end WeakOMLAndOMPBridge

end PartialBooleanAlgebra

/-! ### Isomorphisms and two-valued homomorphisms -/

/-- A bundled isomorphism of partial Boolean algebras: a bijection preserving and reflecting
Boolean components and acting as an order isomorphism on every component. -/
structure PartialBooleanAlgebraIso (V₁ : Type u) (V₂ : Type v)
    [PartialBooleanAlgebra V₁] [PartialBooleanAlgebra V₂] extends V₁ ≃ V₂ where
  /-- Component membership is preserved and reflected under forward image. -/
  image_mem_components_iff' : ∀ {B : Set V₁},
    (toFun '' B) ∈ PartialBooleanAlgebra.components ↔ B ∈ PartialBooleanAlgebra.components
  /-- The bijection preserves and reflects `≤` on every Boolean component. -/
  map_le_map_iff_of_mem' : ∀ {B : Set V₁},
    B ∈ PartialBooleanAlgebra.components → ∀ {x y : V₁}, x ∈ B → y ∈ B →
      (toFun x ≤ toFun y ↔ x ≤ y)

namespace PartialBooleanAlgebraIso

section Isomorphisms

variable {V₁ : Type u} {V₂ : Type v} {V₃ : Type w}
variable [PartialBooleanAlgebra V₁] [PartialBooleanAlgebra V₂] [PartialBooleanAlgebra V₃]

/-- `EquivLike` instance for `PartialBooleanAlgebraIso V₁ V₂`. -/
instance instEquivLike : EquivLike (PartialBooleanAlgebraIso V₁ V₂) V₁ V₂ where
  coe e := e.toEquiv; inv e := e.toEquiv.symm
  left_inv e := e.left_inv; right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    rcases e₁ with ⟨f₁, _, _⟩; rcases e₂ with ⟨f₂, _, _⟩
    have hf : f₁ = f₂ := Equiv.coe_fn_injective h₁; subst hf; rfl

@[ext] theorem ext {e₁ e₂ : PartialBooleanAlgebraIso V₁ V₂} (h : ∀ x : V₁, e₁ x = e₂ x) :
    e₁ = e₂ := DFunLike.ext e₁ e₂ h

@[simp, grind =] theorem toEquiv_apply (e : PartialBooleanAlgebraIso V₁ V₂) (x : V₁) :
    e.toEquiv x = e x := by rfl

theorem image_mem_components_iff (e : PartialBooleanAlgebraIso V₁ V₂) {B : Set V₁} :
    (e '' B) ∈ PartialBooleanAlgebra.components ↔ B ∈ PartialBooleanAlgebra.components :=
  e.image_mem_components_iff'

theorem preimage_mem_components_iff (e : PartialBooleanAlgebraIso V₁ V₂) {B₂ : Set V₂} :
    (e ⁻¹' B₂) ∈ PartialBooleanAlgebra.components ↔ B₂ ∈ PartialBooleanAlgebra.components := by
  rw [← e.image_mem_components_iff (B := e ⁻¹' B₂),
    Set.image_preimage_eq _ (EquivLike.surjective e)]

/-- Global preservation and reflection of `≤` under a `PartialBooleanAlgebraIso`. -/
@[simp, grind =] theorem map_le_map_iff (e : PartialBooleanAlgebraIso V₁ V₂) {x y : V₁} :
    e x ≤ e y ↔ x ≤ y := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨B₂, hB₂, hx₂, hy₂⟩ := PartialBooleanAlgebra.compatible_of_le h
    exact (e.map_le_map_iff_of_mem' (e.preimage_mem_components_iff.mpr hB₂) hx₂ hy₂).mp h
  · obtain ⟨B₁, hB₁, hx₁, hy₁⟩ := PartialBooleanAlgebra.compatible_of_le h
    exact (e.map_le_map_iff_of_mem' hB₁ hx₁ hy₁).mpr h

/-- Global order isomorphism `V₁ ≃o V₂` induced by `e : PartialBooleanAlgebraIso V₁ V₂`. -/
def toOrderIso (e : PartialBooleanAlgebraIso V₁ V₂) : V₁ ≃o V₂ where
  toEquiv := e.toEquiv; map_rel_iff' := e.map_le_map_iff

@[simp, grind =] theorem toOrderIso_apply (e : PartialBooleanAlgebraIso V₁ V₂) (x : V₁) :
    e.toOrderIso x = e x := by rfl

/-- Restricted order isomorphism between a component `B` and its image component `e '' B`. -/
def boolOrderIso (e : PartialBooleanAlgebraIso V₁ V₂) {B : Set V₁}
    (hB : B ∈ PartialBooleanAlgebra.components) :
    @OrderIso B (e '' B) (PartialBooleanAlgebra.boolAlg B hB).toLE
      (PartialBooleanAlgebra.boolAlg (e '' B) (e.image_mem_components_iff.mpr hB)).toLE where
  toFun x := ⟨e x.1, Set.mem_image_of_mem e x.2⟩
  invFun y := ⟨e.toEquiv.symm y.1, by
    obtain ⟨x, hx, hxy⟩ := y.2; rw [← hxy, ← e.toEquiv_apply, e.toEquiv.symm_apply_apply]
    exact hx⟩
  left_inv x := Subtype.ext (e.left_inv x.1); right_inv y := Subtype.ext (e.right_inv y.1)
  map_rel_iff' {x y} := by
    rw [PartialBooleanAlgebra.coe_le_coe (e.image_mem_components_iff.mpr hB),
      PartialBooleanAlgebra.coe_le_coe hB]
    exact e.map_le_map_iff

@[simp, grind =] theorem coe_boolOrderIso (e : PartialBooleanAlgebraIso V₁ V₂) {B : Set V₁}
    (hB : B ∈ PartialBooleanAlgebra.components) (x : B) :
    ((e.boolOrderIso hB x : (e '' B)) : V₂) = e x := by rfl

@[simp, grind =] theorem map_bot (e : PartialBooleanAlgebraIso V₁ V₂) : e ⊥ = ⊥ :=
  OrderIso.map_bot e.toOrderIso

@[simp, grind =] theorem map_top (e : PartialBooleanAlgebraIso V₁ V₂) : e ⊤ = ⊤ :=
  OrderIso.map_top e.toOrderIso

private lemma orderIso_map_compl {α β : Type*} (B₁ : BooleanAlgebra α) (B₂ : BooleanAlgebra β)
    (e : α ≃o β) (a : α) : e aᶜ = (e a)ᶜ := by
  let _ := B₁; let _ := B₂
  exact ((isCompl_compl (x := e a)).right_unique (e.isCompl isCompl_compl)).symm

/-- `e` commutes with complementation `ᶜ`. -/
@[simp, grind =] theorem map_compl (e : PartialBooleanAlgebraIso V₁ V₂) (x : V₁) :
    e xᶜ = (e x)ᶜ := by
  obtain ⟨B, hB, hx⟩ := PartialBooleanAlgebra.mem_component x
  have hB₂ := e.image_mem_components_iff.mpr hB
  let i₁ := PartialBooleanAlgebra.boolAlg B hB
  let i₂ := PartialBooleanAlgebra.boolAlg (e '' B) hB₂
  have hc := congrArg (Subtype.val : (e '' B) → V₂)
    (orderIso_map_compl i₁ i₂ (e.boolOrderIso hB) ⟨x, hx⟩)
  change ((e.boolOrderIso hB (@Compl.compl B i₁.toCompl ⟨x, hx⟩) : (e '' B)) : V₂) =
    ((@Compl.compl (e '' B) i₂.toCompl (e.boolOrderIso hB ⟨x, hx⟩) : (e '' B)) : V₂) at hc
  rwa [e.coe_boolOrderIso, PartialBooleanAlgebra.coe_compl hB,
    PartialBooleanAlgebra.coe_compl hB₂, e.coe_boolOrderIso] at hc

end Isomorphisms

/-- Identity isomorphism on `V₁`. -/
def refl (V₁ : Type u) [PartialBooleanAlgebra V₁] : PartialBooleanAlgebraIso V₁ V₁ where
  toEquiv := Equiv.refl V₁; image_mem_components_iff' := by simp
  map_le_map_iff_of_mem' _ _ _ _ _ := Iff.rfl

section Isomorphisms

variable {V₁ : Type u} {V₂ : Type v} {V₃ : Type w}
variable [PartialBooleanAlgebra V₁] [PartialBooleanAlgebra V₂] [PartialBooleanAlgebra V₃]

@[simp, grind =] theorem refl_apply (x : V₁) : refl V₁ x = x := by rfl

/-- Inverse of a partial Boolean algebra isomorphism. -/
def symm (e : PartialBooleanAlgebraIso V₁ V₂) : PartialBooleanAlgebraIso V₂ V₁ where
  toEquiv := e.toEquiv.symm
  image_mem_components_iff' {B₂} := by
    change (e.toEquiv.symm '' B₂) ∈ PartialBooleanAlgebra.components ↔ _
    rw [e.toEquiv.image_symm_eq_preimage B₂]; exact e.preimage_mem_components_iff
  map_le_map_iff_of_mem' _ _ _ _ _ := by
    change e.toEquiv.symm _ ≤ e.toEquiv.symm _ ↔ _
    rw [← e.map_le_map_iff, ← e.toEquiv_apply, ← e.toEquiv_apply,
      e.toEquiv.apply_symm_apply, e.toEquiv.apply_symm_apply]

@[simp, grind =] theorem symm_apply_apply (e : PartialBooleanAlgebraIso V₁ V₂) (x : V₁) :
    e.symm (e x) = x := e.left_inv x

@[simp, grind =] theorem apply_symm_apply (e : PartialBooleanAlgebraIso V₁ V₂) (y : V₂) :
    e (e.symm y) = y := e.right_inv y

@[simp, grind =] theorem symm_symm (e : PartialBooleanAlgebraIso V₁ V₂) : e.symm.symm = e :=
  ext fun _ ↦ rfl

/-- Composition of partial Boolean algebra isomorphisms. -/
def trans (e₁ : PartialBooleanAlgebraIso V₁ V₂) (e₂ : PartialBooleanAlgebraIso V₂ V₃) :
    PartialBooleanAlgebraIso V₁ V₃ where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  image_mem_components_iff' {B} := by
    change ((e₁.toEquiv.trans e₂.toEquiv) '' B) ∈ PartialBooleanAlgebra.components ↔ _
    rw [Equiv.coe_trans, Set.image_comp]
    exact e₂.image_mem_components_iff.trans e₁.image_mem_components_iff
  map_le_map_iff_of_mem' _ _ _ _ _ := by
    change e₂.toEquiv (e₁.toEquiv _) ≤ e₂.toEquiv (e₁.toEquiv _) ↔ _
    rw [e₁.toEquiv_apply, e₁.toEquiv_apply, e₂.toEquiv_apply, e₂.toEquiv_apply,
      e₂.map_le_map_iff, e₁.map_le_map_iff]

@[simp, grind =] theorem trans_apply (e₁ : PartialBooleanAlgebraIso V₁ V₂)
    (e₂ : PartialBooleanAlgebraIso V₂ V₃) (x : V₁) : (e₁.trans e₂) x = e₂ (e₁ x) := by rfl

/-- Construct a `PartialBooleanAlgebraIso` from an `OrderIso` preserving and reflecting
components. -/
def ofOrderIso (e : V₁ ≃o V₂)
    (hc : ∀ {B : Set V₁},
      (e '' B) ∈ PartialBooleanAlgebra.components ↔ B ∈ PartialBooleanAlgebra.components) :
    PartialBooleanAlgebraIso V₁ V₂ where
  toEquiv := e.toEquiv; image_mem_components_iff' := hc
  map_le_map_iff_of_mem' _ _ _ _ _ := e.map_rel_iff

@[simp, grind =] theorem ofOrderIso_apply (e : V₁ ≃o V₂)
    (hc : ∀ {B : Set V₁},
      (e '' B) ∈ PartialBooleanAlgebra.components ↔ B ∈ PartialBooleanAlgebra.components)
    (x : V₁) : ofOrderIso e hc x = e x := by rfl

@[simp, grind =] theorem map_compatible_iff (e : PartialBooleanAlgebraIso V₁ V₂) {x y : V₁} :
    PartialBooleanAlgebra.Compatible (e x) (e y) ↔ PartialBooleanAlgebra.Compatible x y :=
  ⟨fun ⟨B₂, hB₂, hx₂, hy₂⟩ ↦ ⟨e ⁻¹' B₂, e.preimage_mem_components_iff.mpr hB₂, hx₂, hy₂⟩,
   fun ⟨B₁, hB₁, hx₁, hy₁⟩ ↦ ⟨e '' B₁, e.image_mem_components_iff.mpr hB₁,
     Set.mem_image_of_mem e hx₁, Set.mem_image_of_mem e hy₁⟩⟩

@[simp, grind =] theorem map_orthogonal_iff (e : PartialBooleanAlgebraIso V₁ V₂) {x y : V₁} :
    PartialBooleanAlgebra.Orthogonal (e x) (e y) ↔ PartialBooleanAlgebra.Orthogonal x y := by
  rw [PartialBooleanAlgebra.orthogonal_iff, PartialBooleanAlgebra.orthogonal_iff,
    ← e.map_compl, e.map_le_map_iff]

theorem map_inf (e : PartialBooleanAlgebraIso V₁ V₂) {x y : V₁}
    (h : PartialBooleanAlgebra.Compatible x y) : e h.inf = (e.map_compatible_iff.mpr h).inf :=
  (by simpa [Set.image_pair] using e.toOrderIso.isGLB_image'.mpr h.isGLB_inf :
    IsGLB {e x, e y} (e h.inf)).unique (e.map_compatible_iff.mpr h).isGLB_inf

theorem map_sup (e : PartialBooleanAlgebraIso V₁ V₂) {x y : V₁}
    (h : PartialBooleanAlgebra.Compatible x y) : e h.sup = (e.map_compatible_iff.mpr h).sup :=
  (by simpa [Set.image_pair] using e.toOrderIso.isLUB_image'.mpr h.isLUB_sup :
    IsLUB {e x, e y} (e h.sup)).unique (e.map_compatible_iff.mpr h).isLUB_sup

@[simp, grind =] theorem map_isAtom_iff (e : PartialBooleanAlgebraIso V₁ V₂) {x : V₁} :
    IsAtom (e x) ↔ IsAtom x := e.toOrderIso.isAtom_iff x

/-- Induced `PaperLib.OrthoposetIso` between the underlying orthoposets of `V₁` and `V₂`. -/
def toOrthoposetIso (e : PartialBooleanAlgebraIso V₁ V₂) :
    @PaperLib.OrthoposetIso V₁ V₂ (PartialBooleanAlgebra.toOrthoposet V₁)
      (PartialBooleanAlgebra.toOrthoposet V₂) :=
  let _ := PartialBooleanAlgebra.toOrthoposet V₁; let _ := PartialBooleanAlgebra.toOrthoposet V₂
  PaperLib.OrthoposetIso.ofOrderIsoCompl e.toOrderIso e.map_compl

@[simp, grind =] theorem toOrthoposetIso_apply (e : PartialBooleanAlgebraIso V₁ V₂) (x : V₁) :
    e.toOrthoposetIso x = e x := by
  dsimp only [toOrthoposetIso]
  let _ := PartialBooleanAlgebra.toOrthoposet V₁
  let _ := PartialBooleanAlgebra.toOrthoposet V₂
  exact PaperLib.OrthoposetIso.ofOrderIsoCompl_apply e.toOrderIso e.map_compl x

end Isomorphisms

end PartialBooleanAlgebraIso

namespace PartialBooleanAlgebra

section TwoValuedHoms

/-- A **two-valued homomorphism** (dispersion-free Boolean valuation) on a partial Boolean
algebra `V` is a map `V → Bool` preserving `⊤`, `ᶜ`, and local joins of compatible pairs. -/
structure TwoValuedHom (V : Type u) [PartialBooleanAlgebra V] where
  /-- Underlying `{false, true}`-valued truth assignment. -/
  toFun : V → Bool
  /-- `⊤` evaluates to `true`. -/
  map_top' : toFun ⊤ = true
  /-- Complements negate truth values. -/
  map_compl' : ∀ x : V, toFun xᶜ = !(toFun x)
  /-- Compatible joins evaluate to Boolean disjunctions. -/
  map_sup' : ∀ {x y : V} (h : Compatible x y), toFun h.sup = (toFun x || toFun y)

namespace TwoValuedHom

variable {V : Type u} [PartialBooleanAlgebra V]

/-- `FunLike` coercion from `TwoValuedHom V` to `V → Bool`. -/
instance instFunLike : FunLike (TwoValuedHom V) V Bool where
  coe := toFun; coe_injective h₁ h₂ _ := by cases h₁; cases h₂; congr

@[ext] theorem ext {f g : TwoValuedHom V} (h : ∀ x : V, f x = g x) : f = g := DFunLike.ext f g h

@[simp, grind =] theorem map_top (f : TwoValuedHom V) : f ⊤ = true := f.map_top'

@[simp, grind =] theorem map_compl (f : TwoValuedHom V) (x : V) : f xᶜ = !(f x) := f.map_compl' x

@[simp, grind =] theorem map_bot (f : TwoValuedHom V) : f ⊥ = false := by
  rw [← compl_top, f.map_compl, f.map_top, Bool.not_true]

@[simp, grind =] theorem map_sup (f : TwoValuedHom V) {x y : V} (h : Compatible x y) :
    f h.sup = (f x || f y) := f.map_sup' h

@[simp, grind =] theorem map_inf (f : TwoValuedHom V) {x y : V} (h : Compatible x y) :
    f h.inf = (f x && f y) := by
  have heq : h.inf = h.compl_left.compl_right.supᶜ := by rw [← h.compl_inf, compl_compl]
  rw [heq, f.map_compl, f.map_sup, f.map_compl, f.map_compl, Bool.not_or,
    Bool.not_not, Bool.not_not]

theorem map_mono (f : TwoValuedHom V) {x y : V} (h : x ≤ y) : f x ≤ f y := by
  have hsup : f (Compatible.of_le h).sup = f y := by rw [Compatible.sup_eq_right_of_le h]
  rw [f.map_sup] at hsup; cases hx : f x <;> cases hy : f y <;> simp_all

theorem map_orthogonal (f : TwoValuedHom V) {x y : V} (h : Orthogonal x y) :
    (f x && f y) = false := by rw [← f.map_inf h.compatible, h.inf_eq_bot, f.map_bot]

/-- Restriction of a `TwoValuedHom` to any Boolean component `B` is a `BoundedLatticeHom`. -/
def componentHom (f : TwoValuedHom V) {B : Set V} (hB : B ∈ components) :
    let _ := boolAlg B hB; BoundedLatticeHom B Bool :=
  let _ := boolAlg B hB
  { toFun := fun x ↦ f x
    map_sup' := fun x y ↦ by
      have hc : Compatible (x : V) y := ⟨B, hB, x.2, y.2⟩
      change f ((x ⊔ y : B) : V) = (f x || f y)
      rw [← hc.sup_eq_component_sup hB x.2 y.2, f.map_sup]
    map_inf' := fun x y ↦ by
      have hc : Compatible (x : V) y := ⟨B, hB, x.2, y.2⟩
      change f ((x ⊓ y : B) : V) = (f x && f y)
      rw [← hc.inf_eq_component_inf hB x.2 y.2, f.map_inf]
    map_top' := by change f ((⊤ : B) : V) = true; rw [coe_top hB, f.map_top]
    map_bot' := by change f ((⊥ : B) : V) = false; rw [coe_bot hB, f.map_bot] }

@[simp, grind =] theorem componentHom_apply (f : TwoValuedHom V) {B : Set V}
    (hB : B ∈ components) (x : B) : f.componentHom hB x = f x := by rfl

/-- Construct a `TwoValuedHom` from a map `f : V → Bool` agreeing with a `BoundedLatticeHom` on
every Boolean component. -/
def ofComponentHom (f : V → Bool)
    (hf : ∀ (B : Set V) (hB : B ∈ components),
      ∃ g : (let _ := boolAlg B hB; BoundedLatticeHom B Bool), ∀ x : B, g x = f x) :
    TwoValuedHom V where
  toFun := f
  map_top' := by
    obtain ⟨B, hB, _⟩ := mem_component (⊤ : V); obtain ⟨g, hg⟩ := hf B hB
    let _ := boolAlg B hB; rw [← coe_top hB, ← hg ⊤]; exact TopHomClass.map_top g
  map_compl' x := by
    obtain ⟨B, hB, hx⟩ := mem_component x; obtain ⟨g, hg⟩ := hf B hB; let _ := boolAlg B hB
    have h1 := congrArg g (_root_.compl_inf_eq_bot (a := (⟨x, hx⟩ : B)))
    have h2 := congrArg g (_root_.compl_sup_eq_top (x := (⟨x, hx⟩ : B)))
    rw [InfHomClass.map_inf, BotHomClass.map_bot, hg, hg, coe_compl hB ⟨x, hx⟩] at h1
    rw [SupHomClass.map_sup, TopHomClass.map_top, hg, hg, coe_compl hB ⟨x, hx⟩] at h2
    cases hfx : f x <;> cases hfxc : f xᶜ <;> rw [hfx, hfxc] at h1 h2 <;>
      first | rfl | exact absurd h1 (by decide) | exact absurd h2 (by decide)
  map_sup' {x y} h := by
    have ⟨B, hB, hx, hy⟩ := h; obtain ⟨g, hg⟩ := hf B hB; let _ := boolAlg B hB
    rw [h.sup_eq_component_sup hB hx hy, ← hg (⟨x, hx⟩ ⊔ ⟨y, hy⟩),
      SupHomClass.map_sup, hg, hg]
    rfl

@[simp, grind =] theorem ofComponentHom_apply (f : V → Bool)
    (hf : ∀ (B : Set V) (hB : B ∈ components),
      ∃ g : (let _ := boolAlg B hB; BoundedLatticeHom B Bool), ∀ x : B, g x = f x)
    (x : V) : ofComponentHom f hf x = f x := by rfl

/-- View a `TwoValuedHom` as a `{0, 1}`-valued state on `toOrthoposet V`. -/
def toTwoValuedState (f : TwoValuedHom V) :
    @PaperLib.Orthoposet.TwoValuedState V (toOrthoposet V) :=
  let _ := toOrthoposet V
  { toFun := fun x ↦ if f x then 1 else 0
    apply_eq_zero_or_one' := fun x ↦ by cases f x <;> simp
    map_top' := by simp [f.map_top]
    monotone' := fun x y hxy ↦ by
      have h := f.map_mono hxy
      cases hx : f x <;> cases hy : f y <;> rw [hx, hy] at h
      · simp [hx, hy]
      · simp [hx, hy]
      · exact absurd h (by decide)
      · simp [hx, hy]
    map_orthogonal_isLUB' := fun {x y z} hxy hz ↦ by
      have horth := toOrthomodularPoset_orthogonal_iff.mp hxy
      have hdisj := f.map_orthogonal horth
      rw [hz.unique horth.compatible.isLUB_sup, f.map_sup horth.compatible]
      cases hfx : f x <;> cases hfy : f y <;> simp_all }

@[simp, grind =] theorem toTwoValuedState_apply (f : TwoValuedHom V) (x : V) :
    f.toTwoValuedState x = if f x then 1 else 0 := by rfl

/-- Pull back a two-valued homomorphism along a `PartialBooleanAlgebraIso`. -/
def comap {V₁ : Type u} {V₂ : Type v} [PartialBooleanAlgebra V₁] [PartialBooleanAlgebra V₂]
    (e : PartialBooleanAlgebraIso V₁ V₂) (f : TwoValuedHom V₂) : TwoValuedHom V₁ where
  toFun x := f (e x)
  map_top' := by rw [e.map_top, f.map_top]
  map_compl' x := by rw [e.map_compl, f.map_compl]
  map_sup' h := by rw [e.map_sup h, f.map_sup]

@[simp, grind =] theorem comap_apply {V₁ : Type u} {V₂ : Type v}
    [PartialBooleanAlgebra V₁] [PartialBooleanAlgebra V₂]
    (e : PartialBooleanAlgebraIso V₁ V₂) (f : TwoValuedHom V₂) (x : V₁) :
    f.comap e x = f (e x) := by rfl

end TwoValuedHom

end TwoValuedHoms

/-! ### Boolean algebras and finite-dimensional Hilbert subspace lattices -/

section BooleanAlgebraInstance

/-- Realize any nontrivial `BooleanAlgebra B` as a `PartialBooleanAlgebra B` whose components are
all `BooleanSubalgebra B` carriers (exposed as a `def` to avoid orphan instances). -/
@[instance_reducible] noncomputable def ofBooleanAlgebra (B : Type u) [BooleanAlgebra B]
    [Nontrivial B] : PartialBooleanAlgebra B :=
  let comps : Set (Set B) := {S : Set B | ∃ A : BooleanSubalgebra B, (A : Set B) = S}
  let ba : ∀ S, S ∈ comps → BooleanAlgebra S := fun S hS ↦
    (inferInstance :
      BooleanAlgebra ((Classical.choose hS).copy S (Classical.choose_spec hS).symm))
  ofOrderComponents Compl.compl comps ba
    (fun _ ↦ ⟨(⊤ : BooleanSubalgebra B), ⟨⊤, rfl⟩, BooleanSubalgebra.mem_top⟩)
    (fun {_} ⟨A, hA⟩ ↦ hA ▸ A.bot_mem) (fun {_} ⟨A, hA⟩ ↦ hA ▸ A.top_mem)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun ⟨A₁, h₁⟩ ⟨A₂, h₂⟩ ↦ ⟨A₁ ⊓ A₂, h₁ ▸ h₂ ▸ rfl⟩)
    (fun _ ↦ Iff.rfl) (fun _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl)
    (fun _ ↦ ⟨(⊤ : BooleanSubalgebra B), ⟨⊤, rfl⟩, fun _ _ ↦ BooleanSubalgebra.mem_top⟩)
    (fun _ ↦ ⟨(⊤ : BooleanSubalgebra B), ⟨⊤, rfl⟩,
      BooleanSubalgebra.mem_top, BooleanSubalgebra.mem_top⟩)

theorem ofBooleanAlgebra_components (B : Type u) [BooleanAlgebra B] [Nontrivial B] :
    (ofBooleanAlgebra B).components = {S : Set B | ∃ A : BooleanSubalgebra B, (A : Set B) = S} :=
  by rfl

theorem ofBooleanAlgebra_le_iff {B : Type u} [BooleanAlgebra B] [Nontrivial B] (x y : B) :
    @LE.le B (ofBooleanAlgebra B).toLE x y ↔ x ≤ y := by exact Iff.rfl

theorem ofBooleanAlgebra_bot (B : Type u) [BooleanAlgebra B] [Nontrivial B] :
    @Bot.bot B (ofBooleanAlgebra B).toBot = ⊥ := by rfl

theorem ofBooleanAlgebra_top (B : Type u) [BooleanAlgebra B] [Nontrivial B] :
    @Top.top B (ofBooleanAlgebra B).toTop = ⊤ := by rfl

theorem ofBooleanAlgebra_compl (B : Type u) [BooleanAlgebra B] [Nontrivial B] (x : B) :
    @Compl.compl B (ofBooleanAlgebra B).toCompl x = xᶜ := by rfl

theorem ofBooleanAlgebra_compatible {B : Type u} [BooleanAlgebra B] [Nontrivial B] (x y : B) :
    @Compatible B (ofBooleanAlgebra B) x y :=
  ⟨(⊤ : BooleanSubalgebra B), ⟨⊤, rfl⟩, BooleanSubalgebra.mem_top, BooleanSubalgebra.mem_top⟩

theorem ofBooleanAlgebra_orthogonal_iff {B : Type u} [BooleanAlgebra B] [Nontrivial B]
    (x y : B) : @Orthogonal B (ofBooleanAlgebra B) x y ↔ Disjoint x y := by
  let _ := ofBooleanAlgebra B; change Orthogonal x y ↔ Disjoint x y
  rw [orthogonal_iff, ofBooleanAlgebra_le_iff, ofBooleanAlgebra_compl,
    le_compl_iff_disjoint_right]

end BooleanAlgebraInstance

end PartialBooleanAlgebra
