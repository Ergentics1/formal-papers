module

public import PaperLib.Order.Domain.ChainComplete
public import PaperLib.Order.Lattice.MacNeilleCompletion
public import Mathlib.SetTheory.Cardinal.Cofinality.Basic
public import Mathlib.SetTheory.Cardinal.Regular

import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Chain-Below Approximation, Chain-Continuous Posets, and Cofinality Lemmas

This module develops chain-based approximation (`Order.ChainBelow`) on preorders and
directed-complete partial orders, chain-generated ideals (`Order.IsChainIdeal`), domain bases and
countable bases (`Order.IsDomainBasis`, `Order.HasCountableBasis`), chain-continuous and strongly
chain-continuous preorders (`Order.IsChainContinuous`, `Order.IsStronglyChainContinuous`), and
cofinality regularity and mismatch lemmas for posets admitting a cofinal chain.

## Main declarations

- `Order.ChainBelow`: the chain-below approximation relation, with `_def`, `_iff`, auxiliary
  properties, coincidence with `Order.WayBelow` on the diagonal of a dcpo
  (`Order.chainBelow_self_iff_wayBelow_self`), and coincidence with `Order.WayBelow` on countable
  preorders (`Order.chainBelow_iff_wayBelow_of_countable`).
- `Order.IsChainIdeal`, `Order.IsDomainBasis`, `Order.IsChainContinuous`,
  `Order.IsStronglyChainContinuous`, `Order.HasCountableBasis`: chain-generated ideals, domain
  bases, and chain-continuity classes with `_def` and `_iff` characterizations.
- `Order.cof_eq_cof_of_isCofinal_chain`,
  `Order.cof_eq_one_or_isRegular_of_exists_cofinal_chain`,
  `Order.bddAbove_of_cof_ne_of_exists_cofinal_chain`: cofinality equality, regularity, and mismatch
  lemmas for nonempty posets admitting a cofinal chain.
- `Order.isStronglyChainContinuous_bool`: `[Nontrivial]` witness that `Bool` is strongly
  chain-continuous.
-/

@[expose] public section

universe u

open Set Cardinal

namespace Order

/-! ### Chain-Below Relation and Basic Properties -/

section ChainBelowBasic

variable {P : Type*} [Preorder P]

/-- In a preorder `P`, `a` is *chain-below* `b` (`a ≪_C b`, existing-supremum convention, which
coincides with the cut-based convention on dcpos) if whenever `C` is a nonempty chain with least
upper bound `u` satisfying `b ≤ u`, there exists `c ∈ C` with `a ≤ c`. -/
def ChainBelow (a b : P) : Prop :=
  ∀ ⦃C : Set P⦄ (u : P), C.Nonempty → IsChain (· ≤ ·) C → IsLUB C u → b ≤ u → ∃ c ∈ C, a ≤ c

/-- Unfolding equation for `Order.ChainBelow`. -/
theorem chainBelow_def (a b : P) :
    ChainBelow a b =
      (∀ ⦃C : Set P⦄ (u : P),
        C.Nonempty → IsChain (· ≤ ·) C → IsLUB C u → b ≤ u → ∃ c ∈ C, a ≤ c) :=
  rfl

/-- Characterization of `Order.ChainBelow`. -/
@[grind =]
theorem chainBelow_iff {a b : P} :
    ChainBelow a b ↔
      ∀ ⦃C : Set P⦄ (u : P),
        C.Nonempty → IsChain (· ≤ ·) C → IsLUB C u → b ≤ u → ∃ c ∈ C, a ≤ c :=
  Iff.rfl

/-- `Order.WayBelow` implies `Order.ChainBelow`. -/
theorem WayBelow.chainBelow {a b : P} (h : WayBelow a b) : ChainBelow a b :=
  fun _ u hne hchain hlub hbu ↦ h u hne hchain.directedOn hlub hbu

/-- In any preorder `P`, `ChainBelow a b` implies `a ≤ b`. -/
theorem ChainBelow.le {a b : P} (h : ChainBelow a b) : a ≤ b := by
  obtain ⟨c, hc, hac⟩ := h b ⟨b, mem_singleton b⟩ Set.subsingleton_singleton.isChain
    isLUB_singleton le_rfl
  exact hac.trans (mem_singleton_iff.mp hc).le

/-- `ChainBelow` is antitone on the left and monotone on the right (the auxiliary property). -/
theorem ChainBelow.mono {a' a b b' : P} (ha : a' ≤ a) (hab : ChainBelow a b) (hb : b ≤ b') :
    ChainBelow a' b' :=
  fun _ u hne hchain hlub hb'u ↦
    let ⟨c, hcC, hac⟩ := hab u hne hchain hlub (hb.trans hb'u)
    ⟨c, hcC, ha.trans hac⟩

/-- `ChainBelow` is transitive. -/
theorem ChainBelow.trans {a b c : P} (hab : ChainBelow a b) (hbc : ChainBelow b c) :
    ChainBelow a c :=
  hbc.mono hab.le le_rfl

/-- The chain-below lower section `{x | ChainBelow x y}` is a lower set. -/
theorem isLowerSet_setOf_chainBelow (y : P) : IsLowerSet {x : P | ChainBelow x y} :=
  fun _ _ hle hx ↦ hx.mono hle le_rfl

end ChainBelowBasic

/-- On a directed-complete partial order, `a ≪_C a` if and only if `a ≪ a` (i.e., `a` is
compact). -/
theorem chainBelow_self_iff_wayBelow_self {P : Type*} [PartialOrder P] [IsDirectedComplete P]
    {a : P} : ChainBelow a a ↔ WayBelow a a := by
  refine ⟨fun h D u hne hdir hlub hau ↦ ?_, WayBelow.chainBelow⟩
  let F : Set P := (Set.Ici a)ᶜ
  have hFlow : IsLowerSet F := fun x y hxy hy hax ↦ hy (hax.trans hxy)
  have hFchain : ChainSupClosed F := by
    intro C hCF hCne hCchain w hw haw
    obtain ⟨c, hcC, hac⟩ := h w hCne hCchain hw haw
    exact hCF hcC hac
  have hFdir : DirSupClosed F := (dirSupClosed_iff_chainSupClosed hFlow).mpr hFchain
  by_contra hno
  push Not at hno
  have hDF : D ⊆ F := fun d hd hda ↦ hno d hd hda
  exact hFdir hDF hne hdir hlub hau

/-! ### Chain-Continuous and Countably Based Posets -/

section ChainContinuousDefs

variable {P : Type*} [Preorder P]

/-- A subset `I` of a preorder is a *chain-generated ideal* if `I = ↓C` for some nonempty chain
`C ⊆ P`. -/
def IsChainIdeal (I : Set P) : Prop :=
  ∃ C : Set P, C.Nonempty ∧ IsChain (· ≤ ·) C ∧ I = {x : P | ∃ c ∈ C, x ≤ c}

/-- Unfolding equation for `Order.IsChainIdeal`. -/
theorem isChainIdeal_def (I : Set P) :
    IsChainIdeal I =
      ∃ C : Set P, C.Nonempty ∧ IsChain (· ≤ ·) C ∧ I = {x : P | ∃ c ∈ C, x ≤ c} :=
  rfl

/-- Characterization of `Order.IsChainIdeal`. -/
@[grind =]
theorem isChainIdeal_iff {I : Set P} :
    IsChainIdeal I ↔
      ∃ C : Set P, C.Nonempty ∧ IsChain (· ≤ ·) C ∧ I = {x : P | ∃ c ∈ C, x ≤ c} :=
  Iff.rfl

/-- Every chain-generated ideal is nonempty, lower, and directed, and contains its generating chain
as a cofinal subset. -/
theorem IsChainIdeal.nonempty {I : Set P} (hI : IsChainIdeal I) : I.Nonempty := by
  obtain ⟨C, ⟨c, hc⟩, _, rfl⟩ := hI
  exact ⟨c, c, hc, le_rfl⟩

theorem IsChainIdeal.isLowerSet {I : Set P} (hI : IsChainIdeal I) : IsLowerSet I := by
  obtain ⟨C, _, _, rfl⟩ := hI
  exact fun _ _ hxy ⟨c, hc, hyc⟩ ↦ ⟨c, hc, hxy.trans hyc⟩

theorem IsChainIdeal.directedOn {I : Set P} (hI : IsChainIdeal I) : DirectedOn (· ≤ ·) I := by
  obtain ⟨C, _, hchain, rfl⟩ := hI
  rintro x ⟨c₁, hc₁, hxc₁⟩ y ⟨c₂, hc₂, hyc₂⟩
  rcases hchain.total hc₁ hc₂ with h12 | h21
  · exact ⟨c₂, ⟨c₂, hc₂, le_rfl⟩, hxc₁.trans h12, hyc₂⟩
  · exact ⟨c₁, ⟨c₁, hc₁, le_rfl⟩, hxc₁, hyc₂.trans h21⟩

/-- A subset `B` of a preorder `P` is a *basis* (in the domain-theoretic sense) if for every
`y : P`, the set `B ∩ {x | WayBelow x y}` is nonempty, directed, and has least upper bound `y`. -/
def IsDomainBasis (B : Set P) : Prop :=
  ∀ y : P, (B ∩ {x : P | WayBelow x y}).Nonempty ∧
    DirectedOn (· ≤ ·) (B ∩ {x : P | WayBelow x y}) ∧
    IsLUB (B ∩ {x : P | WayBelow x y}) y

/-- Unfolding equation for `Order.IsDomainBasis`. -/
theorem isDomainBasis_def (B : Set P) :
    IsDomainBasis B =
      (∀ y : P, (B ∩ {x : P | WayBelow x y}).Nonempty ∧
        DirectedOn (· ≤ ·) (B ∩ {x : P | WayBelow x y}) ∧
        IsLUB (B ∩ {x : P | WayBelow x y}) y) :=
  rfl

/-- Characterization of `Order.IsDomainBasis`. -/
@[grind =]
theorem isDomainBasis_iff {B : Set P} :
    IsDomainBasis B ↔
      ∀ y : P, (B ∩ {x : P | WayBelow x y}).Nonempty ∧
        DirectedOn (· ≤ ·) (B ∩ {x : P | WayBelow x y}) ∧
        IsLUB (B ∩ {x : P | WayBelow x y}) y :=
  Iff.rfl

end ChainContinuousDefs

/-- A preorder `P` is *chain-continuous* if for every `y : P`, the chain-below lower section
`{x | ChainBelow x y}` is a chain-generated ideal with least upper bound `y`. -/
class IsChainContinuous (P : Type*) [Preorder P] : Prop where
  /-- Every chain-below lower section is a chain-generated ideal. -/
  isChainIdeal_chainBelow : ∀ y : P, IsChainIdeal {x : P | ChainBelow x y}
  /-- Every element is the least upper bound of its chain-below lower section. -/
  isLUB_chainBelow : ∀ y : P, IsLUB {x : P | ChainBelow x y} y

/-- A preorder `P` is *strongly chain-continuous* if it is chain-continuous and its chain-below
relation interpolates. -/
class IsStronglyChainContinuous (P : Type*) [Preorder P] : Prop extends IsChainContinuous P where
  /-- `ChainBelow` interpolates. -/
  interpolates : ∀ ⦃x y : P⦄, ChainBelow x y → ∃ z : P, ChainBelow x z ∧ ChainBelow z y

/-- A preorder `P` is *countably based* if it admits a countable domain-theoretic basis. -/
class HasCountableBasis (P : Type*) [Preorder P] : Prop where
  /-- There exists a countable basis. -/
  exists_countable_basis : ∃ B : Set P, B.Countable ∧ IsDomainBasis B

section ChainContinuousAPI

variable {P : Type*} [Preorder P]

/-- Unfolding characterization of `Order.IsChainContinuous`. -/
@[simp, grind =]
theorem isChainContinuous_iff :
    IsChainContinuous P ↔
      (∀ y : P, IsChainIdeal {x : P | ChainBelow x y}) ∧
        (∀ y : P, IsLUB {x : P | ChainBelow x y} y) :=
  ⟨fun h ↦ ⟨h.isChainIdeal_chainBelow, h.isLUB_chainBelow⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Unfolding characterization of `Order.IsStronglyChainContinuous`. -/
@[simp, grind =]
theorem isStronglyChainContinuous_iff :
    IsStronglyChainContinuous P ↔
      IsChainContinuous P ∧
        ∀ ⦃x y : P⦄, ChainBelow x y → ∃ z : P, ChainBelow x z ∧ ChainBelow z y :=
  ⟨fun h ↦ ⟨h.toIsChainContinuous, h.interpolates⟩,
    fun ⟨h₁, h₂⟩ ↦ { toIsChainContinuous := h₁, interpolates := h₂ }⟩

/-- Unfolding characterization of `Order.HasCountableBasis`. -/
@[simp, grind =]
theorem hasCountableBasis_iff :
    HasCountableBasis P ↔ ∃ B : Set P, B.Countable ∧ IsDomainBasis B :=
  ⟨fun h ↦ h.exists_countable_basis, fun h ↦ ⟨h⟩⟩

end ChainContinuousAPI

/-! ### Cofinalities of Posets with a Cofinal Chain -/

section CofinalChain

/-- Every nonempty poset `I` containing a cofinal chain `C` has `Order.cof I = Order.cof C`. -/
theorem cof_eq_cof_of_isCofinal_chain {I : Type u} [PartialOrder I] {C : Set I}
    (hC : IsCofinal C) : Order.cof I = Order.cof C := by
  apply le_antisymm
  · rw [Order.le_cof_iff]
    intro s hs
    have hs' : IsCofinal (Subtype.val '' s) := hC.trans hs
    exact (Order.cof_le hs').trans Cardinal.mk_image_le
  · rw [Order.le_cof_iff]
    intro A hA
    have hch : ∀ a : A, ∃ c : C, (a : I) ≤ c := fun a ↦ by
      obtain ⟨c, hcC, hac⟩ := hC a.1
      exact ⟨⟨c, hcC⟩, hac⟩
    choose f hf using hch
    have hrange : IsCofinal (Set.range f) := by
      intro c
      obtain ⟨a, haA, hca⟩ := hA c.1
      exact ⟨f ⟨a, haA⟩, ⟨⟨a, haA⟩, rfl⟩, hca.trans (hf ⟨a, haA⟩)⟩
    exact (Order.cof_le hrange).trans Cardinal.mk_range_le

/-- **Cofinality Regularity Lemma**: let `I` be a nonempty poset with a cofinal chain. Then
`Order.cof I` is either `1` or an infinite regular cardinal; if `λ = Order.cof I > 1`, then `I`
has a strictly increasing cofinal chain `c : λ.ord.ToType → I` and every subset of `I` of
cardinality `< λ` has an upper bound in `I`. -/
theorem cof_eq_one_or_isRegular_of_exists_cofinal_chain {I : Type u} [PartialOrder I] [Nonempty I]
    {C : Set I} (hCchain : IsChain (· ≤ ·) C) (hCcof : IsCofinal C) :
    (Order.cof I = 1 ∨ (Order.cof I).IsRegular) ∧
      (1 < Order.cof I →
        (∃ c : (Order.cof I).ord.ToType → I, StrictMono c ∧ IsCofinal (Set.range c)) ∧
        ∀ A : Set I, #A < Order.cof I → BddAbove A) := by
  classical
  let : LinearOrder C :=
    { (inferInstance : PartialOrder C) with
      le_total := fun x y ↦ hCchain.total x.2 y.2
      toDecidableLE := Classical.decRel _ }
  have hcof_eq : Order.cof I = Order.cof C := cof_eq_cof_of_isCofinal_chain hCcof
  by_cases htop : ∃ m : C, IsTop m
  · have h1 : Order.cof I = 1 := hcof_eq.trans (Order.cof_eq_one_iff.mpr htop)
    exact ⟨Or.inl h1, fun hlt ↦ absurd h1 (ne_of_gt hlt)⟩
  · have : Nonempty C := hCcof.nonempty.to_subtype
    have : NoTopOrder C := ⟨fun x ↦ by by_contra h; push Not at h; exact htop ⟨x, h⟩⟩
    have : NoMaxOrder C := ⟨fun x ↦
      let ⟨y, hxy⟩ := NoTopOrder.exists_not_le x; ⟨y, lt_of_not_ge hxy⟩⟩
    let lam : Cardinal.{u} := Order.cof C
    have hlam_inf : ℵ₀ ≤ lam := Order.aleph0_le_cof
    obtain ⟨S, hScof, hScard⟩ := Order.exists_cof_eq C
    have hcard_ord : #lam.ord.ToType = #S := by
      rw [Cardinal.mk_toType, Cardinal.card_ord, hScard]
    obtain ⟨enum⟩ := Cardinal.eq.mp hcard_ord
    have hstrict_ub : ∀ A : Set C, #A < lam → ∃ y : C, ∀ a ∈ A, a < y := fun A hA ↦
      not_isCofinal_iff.mp fun hAcof ↦ (Order.cof_le hAcof).not_gt hA
    have hstep_card : ∀ (α : lam.ord.ToType) (f : Set.Iio α → C),
        #(insert (enum α).1 (Set.range f) : Set C) < lam := fun α f ↦
      calc #(insert (enum α).1 (Set.range f) : Set C)
          ≤ #(Set.range f) + 1 := Cardinal.mk_insert_le
        _ ≤ #(Set.Iio α) + 1 := add_le_add Cardinal.mk_range_le le_rfl
        _ < lam := Cardinal.add_lt_of_lt hlam_inf (Cardinal.card_Iio_ord_toType_lt α)
            (one_lt_aleph0.trans_le hlam_inf)
    let step : ∀ (α : lam.ord.ToType), (∀ β < α, C) → C := fun α f ↦
      (hstrict_ub _ (hstep_card α fun β ↦ f β.1 β.2)).choose
    let g : lam.ord.ToType → C := WellFounded.fix wellFounded_lt step
    have hg_spec : ∀ α : lam.ord.ToType,
        (enum α).1 < g α ∧ ∀ β < α, g β < g α := by
      intro α
      have hfix : g α = step α (fun β _ ↦ g β) := WellFounded.fix_eq _ _ α
      rw [hfix]
      have hsp := (hstrict_ub _ (hstep_card α fun β ↦ g β.1)).choose_spec
      exact ⟨hsp (enum α).1 (Set.mem_insert _ _), fun β hβα ↦
        hsp (g β) (Set.mem_insert_of_mem _ ⟨⟨β, hβα⟩, rfl⟩)⟩
    have hg_strict : StrictMono g := fun α β hαβ ↦ (hg_spec β).2 α hαβ
    have hg_cof : IsCofinal (Set.range g) := by
      intro x
      obtain ⟨s, hsS, hxs⟩ := hScof x
      let α := enum.symm ⟨s, hsS⟩
      have hs_eq : (enum α).1 = s := by simp [α]
      exact ⟨g α, ⟨α, rfl⟩, hxs.trans (hs_eq ▸ (hg_spec α).1.le)⟩
    have hlam_reg : lam.IsRegular := by
      refine ⟨hlam_inf, ?_⟩
      have hcongr : Order.cof lam.ord.ToType = Order.cof C :=
        Order.cof_congr_of_strictMono hg_strict hg_cof
      rw [Ordinal.cof_toType] at hcongr
      exact hcongr.ge
    have hord_eq : (Order.cof I).ord = lam.ord := congrArg Cardinal.ord hcof_eq
    let toLam : (Order.cof I).ord.ToType → lam.ord.ToType := fun α ↦
      Ordinal.ToType.mk ⟨(Ordinal.ToType.mk.symm α).1, hord_eq ▸ (Ordinal.ToType.mk.symm α).2⟩
    let ofLam : lam.ord.ToType → (Order.cof I).ord.ToType := fun α ↦
      Ordinal.ToType.mk ⟨(Ordinal.ToType.mk.symm α).1,
        hord_eq.symm ▸ (Ordinal.ToType.mk.symm α).2⟩
    have htoLam_strict : StrictMono toLam := fun α β hαβ ↦
      Ordinal.ToType.mk.strictMono (Subtype.mk_lt_mk.mpr (Ordinal.ToType.mk.symm.strictMono hαβ))
    have hto_of : ∀ α : lam.ord.ToType, toLam (ofLam α) = α := fun α ↦ by
      apply Ordinal.ToType.mk.symm.injective; ext; simp [toLam, ofLam]
    let c : (Order.cof I).ord.ToType → I := fun α ↦ (g (toLam α)).1
    have hc_strict : StrictMono c := fun α β hαβ ↦ hg_strict (htoLam_strict hαβ)
    have hc_cof : IsCofinal (Set.range c) := by
      intro x
      obtain ⟨y, hyC, hxy⟩ := hCcof x
      obtain ⟨_, ⟨α, rfl⟩, hyα⟩ := hg_cof ⟨y, hyC⟩
      refine ⟨c (ofLam α), ⟨ofLam α, rfl⟩, hxy.trans (hyα.trans ?_)⟩
      change (g α).1 ≤ (g (toLam (ofLam α))).1
      rw [hto_of]
    have hbdd : ∀ A : Set I, #A < Order.cof I → BddAbove A := by
      intro A hA
      have hch : ∀ a : A, ∃ α : (Order.cof I).ord.ToType, (a : I) ≤ c α := fun a ↦ by
        obtain ⟨_, ⟨α, rfl⟩, haα⟩ := hc_cof a.1; exact ⟨α, haα⟩
      choose idx hidx using hch
      have hidx_card : #(Set.range idx) < Order.cof (Order.cof I).ord.ToType := by
        have hcof_I_reg : (Order.cof I).IsRegular := hcof_eq ▸ hlam_reg
        rw [Ordinal.cof_toType, hcof_I_reg.cof_ord]
        exact Cardinal.mk_range_le.trans_lt hA
      obtain ⟨β, hβ⟩ := not_isCofinal_iff.mp fun h ↦ (Order.cof_le h).not_gt hidx_card
      exact ⟨c β, fun a haA ↦
        (hidx ⟨a, haA⟩).trans (hc_strict (hβ (idx ⟨a, haA⟩) ⟨⟨a, haA⟩, rfl⟩)).le⟩
    exact ⟨Or.inr (hcof_eq ▸ hlam_reg), fun _ ↦ ⟨⟨c, hc_strict, hc_cof⟩, hbdd⟩⟩

/-- **Cofinality Mismatch Lemma**: if `I` is a nonempty poset with a cofinal chain and infinite
cofinality `μ = Order.cof I`, and `C ⊆ I` is a nonempty chain with `Order.cof C ≠ μ`, then `C` has
an upper bound in `I`. -/
theorem bddAbove_of_cof_ne_of_exists_cofinal_chain {I : Type u} [PartialOrder I] [Nonempty I]
    {K : Set I} (hKchain : IsChain (· ≤ ·) K) (hKcof : IsCofinal K)
    (hinf : ℵ₀ ≤ Order.cof I) {C : Set I} (hCne : C.Nonempty) (hCchain : IsChain (· ≤ ·) C)
    (hne : Order.cof C ≠ Order.cof I) : BddAbove C := by
  classical
  have : Nonempty C := hCne.to_subtype
  have hI_gt : 1 < Order.cof I := one_lt_aleph0.trans_le hinf
  obtain ⟨_, hIprop⟩ := cof_eq_one_or_isRegular_of_exists_cofinal_chain hKchain hKcof
  obtain ⟨⟨d, _, hd_cof⟩, hIbdd⟩ := hIprop hI_gt
  have hCcof_self : IsCofinal (Set.univ : Set C) := IsCofinal.univ
  have hCchain_sub : IsChain (· ≤ ·) (Set.univ : Set C) := fun x _ y _ _ ↦ hCchain.total x.2 y.2
  obtain ⟨hCreg, hCprop⟩ := cof_eq_one_or_isRegular_of_exists_cofinal_chain hCchain_sub hCcof_self
  by_cases hC1 : Order.cof C = 1
  · obtain ⟨m, hm⟩ := Order.cof_eq_one_iff.mp hC1
    exact ⟨m.1, fun x hx ↦ hm ⟨x, hx⟩⟩
  · have hCgt : 1 < Order.cof C := by
      rcases hCreg with h1 | hreg
      · exact absurd h1 hC1
      · exact one_lt_aleph0.trans_le hreg.aleph0_le
    obtain ⟨⟨c, _, hc_cof⟩, hCbdd⟩ := hCprop hCgt
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hcard : #(Set.range fun ξ ↦ (c ξ).1) < Order.cof I := by
        calc #(Set.range fun ξ ↦ (c ξ).1) ≤ #(Order.cof C).ord.ToType := Cardinal.mk_range_le
          _ = Order.cof C := by rw [Cardinal.mk_toType, Cardinal.card_ord]
          _ < Order.cof I := hlt
      obtain ⟨u, hu⟩ := hIbdd _ hcard
      refine ⟨u, fun x hxC ↦ ?_⟩
      obtain ⟨_, ⟨ξ, rfl⟩, hxξ⟩ := hc_cof ⟨x, hxC⟩
      have hx_le : x ≤ (c ξ).1 := hxξ
      exact hx_le.trans (hu ⟨ξ, rfl⟩)
    · by_contra hunb
      have hch : ∀ η : (Order.cof I).ord.ToType, ∃ ξ : (Order.cof C).ord.ToType,
          ¬ ((c ξ).1 ≤ d η) := by
        intro η
        by_contra hall
        push Not at hall
        refine hunb ⟨d η, fun x hxC ↦ ?_⟩
        obtain ⟨_, ⟨ξ, rfl⟩, hxξ⟩ := hc_cof ⟨x, hxC⟩
        have h1 : x ≤ (c ξ).1 := hxξ
        exact h1.trans (hall ξ)
      choose ξ hξ using hch
      have hcard : #(Set.range fun η ↦ c (ξ η)) < Order.cof C := by
        calc #(Set.range fun η ↦ c (ξ η)) ≤ #(Order.cof I).ord.ToType := Cardinal.mk_range_le
          _ = Order.cof I := by rw [Cardinal.mk_toType, Cardinal.card_ord]
          _ < Order.cof C := hgt
      obtain ⟨u, hu⟩ := hCbdd _ hcard
      obtain ⟨_, ⟨η₀, rfl⟩, huη₀⟩ := hd_cof u.1
      have hcu : (c (ξ η₀)).1 ≤ u.1 := hu ⟨η₀, rfl⟩
      exact hξ η₀ (hcu.trans huη₀)

end CofinalChain

section PrecontinuityAPI

variable {P : Type*} [Preorder P]

/-- On any countable preorder `P`, `ChainBelow` and `WayBelow` (existing-supremum convention)
coincide. -/
theorem chainBelow_iff_wayBelow_of_countable [Countable P] {x y : P} :
    ChainBelow x y ↔ WayBelow x y := by
  refine ⟨fun h D u hDne hDdir hDlub hyu ↦ ?_, WayBelow.chainBelow⟩
  obtain ⟨c, hmono, hcD, hccof⟩ :=
    exists_monotone_cofinal_of_countable_directedOn hDne hDdir (Set.to_countable D)
  have hClub : IsLUB (Set.range c) u := by
    refine ⟨by rintro _ ⟨n, rfl⟩; exact hDlub.1 (hcD n), fun b hb ↦ hDlub.2 fun d hdD ↦ ?_⟩
    obtain ⟨n, hdn⟩ := hccof d hdD
    exact hdn.trans (hb ⟨n, rfl⟩)
  have hneC : (Set.range c).Nonempty := ⟨c 0, 0, rfl⟩
  obtain ⟨_, ⟨n, rfl⟩, hxn⟩ := h u hneC hmono.isChain_range hClub hyu
  exact ⟨c n, hcD n, hxn⟩

end PrecontinuityAPI

/-! ### `[Nontrivial]` Witnesses for Chain Continuity -/

section Witnesses

private theorem bool_chainBelow_iff_le (a b : Bool) : ChainBelow a b ↔ a ≤ b := by
  refine ⟨ChainBelow.le, fun hab C u hCne _ hClub hbu ↦ ?_⟩
  cases a <;> cases b
  · obtain ⟨c, hc⟩ := hCne; exact ⟨c, hc, Bool.false_le c⟩
  · obtain ⟨c, hc⟩ := hCne; exact ⟨c, hc, Bool.false_le c⟩
  · exact absurd hab (by decide)
  · by_contra hno
    push Not at hno
    have hsub : ∀ c ∈ C, c ≤ false := fun c hc ↦ by
      cases c with
      | false => exact le_rfl
      | true => exact False.elim ((lt_irrefl true) (hno true hc))
    exact absurd (hbu.trans (hClub.2 hsub)) (by decide)

/-- Positive `[Nontrivial]` witness: `Bool` is strongly chain-continuous (hence
chain-continuous). -/
theorem isStronglyChainContinuous_bool : IsStronglyChainContinuous Bool := by
  have hcc : IsChainContinuous Bool := by
    refine ⟨fun y ↦ ⟨{y}, ⟨y, rfl⟩, Set.subsingleton_singleton.isChain, ?_⟩, fun y ↦ ?_⟩
    · ext x; simp [bool_chainBelow_iff_le]
    · have hset : {x : Bool | ChainBelow x y} = Set.Iic y := by
        ext x; exact bool_chainBelow_iff_le x y
      rw [hset]; exact isLUB_Iic
  exact ⟨fun a b hab ↦ ⟨a, (bool_chainBelow_iff_le a a).mpr le_rfl, hab⟩⟩

end Witnesses

end Order
