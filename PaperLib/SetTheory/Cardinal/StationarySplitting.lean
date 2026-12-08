module

public import Mathlib.SetTheory.Cardinal.Cofinality.Club
public import Mathlib.SetTheory.Cardinal.Regular

import PaperLib.SetTheory.Cardinal.ClubFilter

/-!
# Stationary Splitting for Countable Cofinality

This module proves stationary splitting for stationary subsets of countable cofinality, and
consequently constructs `κ` pairwise disjoint stationary subsets of any regular uncountable
cardinal `κ` (and more generally for well-founded regular cardinal orders of uncountable
cofinality):

1. **The set of elements of countable cofinality (`Order.cofOmegaSet`, `Cardinal.cofOmegaSet`)**:
   We define `Order.cofOmegaSet α` as the set of elements `a : α` that are the least upper bound of
   some strictly increasing sequence `f : ℕ → α`, and specialize to `Cardinal.cofOmegaSet κ` on
   `κ.ord.ToType`. Every member is a limit element (`Order.IsSuccLimit`), membership is invariant
   under order isomorphisms, and whenever `ℵ₀ < Order.cof α` on a well-founded linear order `α`,
   `Order.cofOmegaSet α` is stationary (`Order.isStationary_cofOmegaSet`,
   `Cardinal.isStationary_cofOmegaSet`).
2. **Splitting stationary subsets of countable cofinality**:
   Using the boundedness argument for countable families of clubs and Fodor's pressing-down lemma
   (`exists_isStationary_preimage_singleton`), we prove that every stationary subset
   `S ⊆ Order.cofOmegaSet α` splits into `#α` pairwise disjoint stationary subsets
   (`Order.exists_pairwise_disjoint_isStationary_subset_cofOmegaSet`,
   `Cardinal.exists_pairwise_disjoint_isStationary_subset_cofOmegaSet`).
3. **Splitting regular uncountable cardinals into stationary sets**:
   For any regular uncountable cardinal `κ` (`ℵ₁ ≤ κ` and `κ.IsRegular`), there exists a family
   `S : κ.ord.ToType → Set κ.ord.ToType` of pairwise disjoint stationary subsets such that every
   `δ ∈ S ε` is a limit element strictly above `ε`
   (`Order.exists_pairwise_disjoint_isStationary`,
   `Cardinal.exists_pairwise_disjoint_isStationary`).
4. **Positive and negative witnesses**:
   We instantiate stationary splitting and stationarity of `Cardinal.cofOmegaSet` on `ℵ₁`, verify
   that `Cardinal.cofOmegaSet ℵ₁` is a proper subset of `(ℵ₁).ord.ToType`, verify that `∅` is not
   stationary on `(ℵ₁).ord.ToType`, and establish sharpness of the uncountability hypothesis via
   `Order.cofOmegaSet ℕ = ∅` and `Cardinal.cofOmegaSet ℵ₀ = ∅`.

## Main declarations

- `Order.cofOmegaSet`, `Order.cofOmegaSet_def`, `Order.mem_cofOmegaSet_iff`,
  `Order.isSuccLimit_of_mem_cofOmegaSet`, `Order.not_mem_cofOmegaSet_of_isMin`,
  `OrderIso.mem_cofOmegaSet_iff`
- `Order.isStationary_cofOmegaSet`, `Order.exists_forall_isStationary_le_of_isLUB`,
  `Order.exists_pairwise_disjoint_isStationary_subset_cofOmegaSet`,
  `Order.exists_pairwise_disjoint_isStationary`
- `Cardinal.cofOmegaSet`, `Cardinal.cofOmegaSet_def`, `Cardinal.mem_cofOmegaSet_iff`,
  `Cardinal.isSuccLimit_of_mem_cofOmegaSet`, `Cardinal.isStationary_cofOmegaSet`,
  `Cardinal.exists_pairwise_disjoint_isStationary_subset_cofOmegaSet`,
  `Cardinal.exists_pairwise_disjoint_isStationary`
- `Order.cofOmegaSet_nat_eq_empty`, `Order.not_isStationary_cofOmegaSet_nat`,
  `Cardinal.isStationary_cofOmegaSet_aleph_one`,
  `Cardinal.exists_pairwise_disjoint_isStationary_aleph_one`,
  `Cardinal.exists_not_mem_cofOmegaSet_aleph_one`,
  `Cardinal.not_isStationary_empty_aleph_one`,
  `Cardinal.cofOmegaSet_aleph0_eq_empty`,
  `Cardinal.not_isStationary_cofOmegaSet_aleph0`
-/

@[expose] public section

open Cardinal Function Order Ordinal Set

universe u

namespace Order

section CofOmegaSet

variable {α β : Type*} [LinearOrder α]

variable (α) in
/-- The set of elements of a linear order `α` of cofinality `ω`, namely those `a : α` that arise
as the least upper bound of some strictly increasing sequence `f : ℕ → α`. -/
def cofOmegaSet : Set α :=
  {a : α | ∃ f : ℕ → α, StrictMono f ∧ IsLUB (Set.range f) a}

variable (α) in
/-- Unfolding equation for `Order.cofOmegaSet`. -/
theorem cofOmegaSet_def :
    cofOmegaSet α = {a : α | ∃ f : ℕ → α, StrictMono f ∧ IsLUB (Set.range f) a} := rfl

/-- Membership characterization of `Order.cofOmegaSet`. -/
@[simp, grind =]
theorem mem_cofOmegaSet_iff {a : α} :
    a ∈ cofOmegaSet α ↔ ∃ f : ℕ → α, StrictMono f ∧ IsLUB (Set.range f) a := Iff.rfl

/-- Every element of `Order.cofOmegaSet α` is a successor-limit element (`Order.IsSuccLimit`). -/
theorem isSuccLimit_of_mem_cofOmegaSet {a : α} (ha : a ∈ cofOmegaSet α) : IsSuccLimit a := by
  obtain ⟨f, hf, hflub⟩ := ha
  refine isLimitElement_iff_isSuccLimit.mp ⟨⟨f 0, (hf Nat.zero_lt_one).trans_le
    (hflub.1 ⟨1, rfl⟩)⟩, fun x hx ↦ ?_⟩
  obtain ⟨_, ⟨n, rfl⟩, hxn, _⟩ := hflub.exists_between hx
  exact ⟨f n, hxn, (hf (Nat.lt_succ_self n)).trans_le (hflub.1 ⟨n + 1, rfl⟩)⟩

/-- No minimal element belongs to `Order.cofOmegaSet α`. -/
theorem not_mem_cofOmegaSet_of_isMin {a : α} (ha : IsMin a) : a ∉ cofOmegaSet α :=
  fun h ↦ (isSuccLimit_of_mem_cofOmegaSet h).not_isMin ha

private lemma orderIso_mem_cofOmegaSet [LinearOrder β] (e : α ≃o β) {a : α}
    (ha : a ∈ cofOmegaSet α) : e a ∈ cofOmegaSet β := by
  obtain ⟨f, hf, hflub⟩ := ha
  refine ⟨e ∘ f, e.strictMono.comp hf, ⟨?_, fun y hy ↦ ?_⟩⟩
  · rintro _ ⟨n, rfl⟩
    exact e.monotone (hflub.1 ⟨n, rfl⟩)
  · rw [← e.le_symm_apply]
    exact hflub.2 fun _ ⟨n, hn⟩ ↦ hn ▸ e.le_symm_apply.mpr (hy ⟨n, rfl⟩)

/-- Order-isomorphism invariance of membership in `Order.cofOmegaSet`. -/
theorem _root_.OrderIso.mem_cofOmegaSet_iff [LinearOrder β] (e : α ≃o β) {a : α} :
    e a ∈ cofOmegaSet β ↔ a ∈ cofOmegaSet α :=
  ⟨fun h ↦ by simpa only [e.symm_apply_apply] using orderIso_mem_cofOmegaSet e.symm h,
    orderIso_mem_cofOmegaSet e⟩

end CofOmegaSet

section LinearOrderHelpers

variable {α : Type u} [LinearOrder α]

private lemma nonempty_of_aleph0_lt_cof (hα : ℵ₀ < Order.cof α) : Nonempty α :=
  cof_ne_zero_iff.mp (aleph0_pos.trans hα).ne'

private lemma noMaxOrder_of_aleph0_lt_cof (hα : ℵ₀ < Order.cof α) : NoMaxOrder α := by
  have : Nonempty α := nonempty_of_aleph0_lt_cof hα
  exact (noTopOrder_iff_noMaxOrder α).mp (one_lt_cof_iff.mp (one_lt_aleph0.trans hα))

private lemma not_isCofinal_range_nat (hα : ℵ₀ < Order.cof α) (f : ℕ → α) :
    ¬ IsCofinal (Set.range f) := by
  intro hcof
  refine (Order.cof_le hcof).not_gt (hα.trans_le' ?_)
  simpa using Cardinal.mk_range_le_lift (f := f)

private lemma isClub_Ioi_of_noMaxOrder [NoMaxOrder α] (a : α) : IsClub (Set.Ioi a) :=
  ⟨DirSupClosed.Ioi a, IsCofinal.Ioi a⟩

end LinearOrderHelpers

section WellFoundedSplitting

variable {α : Type u} [LinearOrder α] [WellFoundedLT α]

private lemma isStationary_inter_isClub (hα : Order.cof α ≠ ℵ₀) {s c : Set α}
    (hs : IsStationary s) (hc : IsClub c) : IsStationary (s ∩ c) := by
  intro t ht
  obtain ⟨x, hxs, hxc, hxt⟩ := hs (hc.inter hα ht)
  exact ⟨x, ⟨hxs, hxc⟩, hxt⟩

/-- In any well-founded linear order `α` of uncountable cofinality (`ℵ₀ < Order.cof α`),
`Order.cofOmegaSet α` is stationary. -/
theorem isStationary_cofOmegaSet (hα : ℵ₀ < Order.cof α) : IsStationary (cofOmegaSet α) := by
  have : Nonempty α := nonempty_of_aleph0_lt_cof hα
  have : NoMaxOrder α := noMaxOrder_of_aleph0_lt_cof hα
  let := WellFoundedLT.toOrderBot α
  let := WellFoundedLT.conditionallyCompleteLinearOrderBot α
  intro C hC
  have hstep : ∀ x : α, ∃ y ∈ C, x < y := fun x ↦ by
    obtain ⟨x', hxx'⟩ := exists_gt x
    obtain ⟨y, hyC, hx'y⟩ := hC.isCofinal x'
    exact ⟨y, hyC, hxx'.trans_le hx'y⟩
  choose g hgC hg_gt using hstep
  obtain ⟨c₀, hc₀⟩ := hC.nonempty
  let f : ℕ → α := fun n ↦ g^[n] c₀
  have hf_strict : StrictMono f := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    dsimp only [f]
    rw [Function.iterate_succ_apply']
    exact hg_gt _
  have hf_mem : Set.range f ⊆ C := by
    rintro _ ⟨n, rfl⟩
    cases n with
    | zero => exact hc₀
    | succ m =>
      dsimp only [f]
      rw [Function.iterate_succ_apply']
      exact hgC _
  have hf_bdd : BddAbove (Set.range f) :=
    BddAbove.of_not_isCofinal (not_isCofinal_range_nat hα f)
  have hflub : IsLUB (Set.range f) (sSup (Set.range f)) :=
    isLUB_csSup (Set.range_nonempty f) hf_bdd
  exact ⟨sSup (Set.range f), ⟨f, hf_strict, hflub⟩,
    hC.isLUB_mem hf_mem (Set.range_nonempty f) hflub⟩

/-- Key boundedness lemma for splitting stationary subsets of countable cofinality: if `S` is
stationary in a well-founded linear order `α` with `ℵ₀ < Order.cof α` and every `x ∈ S` is
witnessed as the least upper bound of a strictly increasing sequence `a x : ℕ → α`, then there
exists an index `n : ℕ` such that `{x ∈ S | y ≤ a x n}` is stationary for every `y : α`. -/
theorem exists_forall_isStationary_le_of_isLUB (hα : ℵ₀ < Order.cof α) {S : Set α}
    (hS : IsStationary S) {a : α → ℕ → α}
    (ha : ∀ x ∈ S, StrictMono (a x) ∧ IsLUB (Set.range (a x)) x) :
    ∃ n : ℕ, ∀ y : α, IsStationary {x ∈ S | y ≤ a x n} := by
  have : NoMaxOrder α := noMaxOrder_of_aleph0_lt_cof hα
  by_contra! hcontra
  simp_rw [not_isStationary_iff] at hcontra
  choose y C hC hdisj using hcontra
  have hCinter : IsClub (⋂ n : ℕ, C n) := IsClub.iInter_of_countable hα.ne' hC
  obtain ⟨z, hz⟩ := not_isCofinal_iff.mp (not_isCofinal_range_nat hα y)
  have hclub : IsClub ((⋂ n : ℕ, C n) ∩ Set.Ioi z) :=
    hCinter.inter hα.ne' (isClub_Ioi_of_noMaxOrder z)
  obtain ⟨x, hxS, hxC, hzx⟩ := hS hclub
  have hxle : x ≤ z := by
    refine (ha x hxS).2.2 ?_
    rintro _ ⟨n, rfl⟩
    have hnotle : ¬ y n ≤ a x n := fun hle ↦
      Set.disjoint_left.mp (hdisj n) ⟨hxS, hle⟩ (Set.mem_iInter.mp hxC n)
    exact ((lt_of_not_ge hnotle).trans (hz (y n) ⟨n, rfl⟩)).le
  exact hzx.not_ge hxle

/-- Splitting lemma for stationary subsets of `Order.cofOmegaSet α`: on a well-founded regular
cardinal order `α` with `ℵ₀ < Order.cof α`, every stationary subset `S ⊆ Order.cofOmegaSet α`
contains a family of `#α` pairwise disjoint stationary subsets. -/
theorem exists_pairwise_disjoint_isStationary_subset_cofOmegaSet [IsRegularCardinalOrder α]
    (hα : ℵ₀ < Order.cof α) {S : Set α} (hSsub : S ⊆ cofOmegaSet α) (hS : IsStationary S) :
    ∃ F : α → Set α, Pairwise (Disjoint on F) ∧ ∀ i, F i ⊆ S ∧ IsStationary (F i) := by
  classical
  have : Nonempty α := nonempty_of_aleph0_lt_cof hα
  let d : α := Classical.arbitrary α
  let a : α → ℕ → α := fun x ↦ if hx : x ∈ S then (hSsub hx).choose else fun _ ↦ d
  have ha : ∀ x ∈ S, StrictMono (a x) ∧ IsLUB (Set.range (a x)) x := fun x hx ↦ by
    simpa only [a, hx, ↓reduceDIte] using (hSsub hx).choose_spec
  obtain ⟨n, hn⟩ := exists_forall_isStationary_le_of_isLUB hα hS ha
  let Γ : Set α := {g : α | IsStationary {x ∈ S | a x n = g}}
  have hΓ : IsCofinal Γ := by
    intro y
    have hSy : IsStationary {x ∈ S | y ≤ a x n} := hn y
    have hreg : ∀ x ∈ {x ∈ S | y ≤ a x n}, a x n < x := fun x ⟨hxS, _⟩ ↦
      ((ha x hxS).1 (Nat.lt_succ_self n)).trans_le ((ha x hxS).2.1 ⟨n + 1, rfl⟩)
    obtain ⟨g, hg⟩ := exists_isStationary_preimage_singleton hα.ne' hSy hreg
    obtain ⟨x₀, ⟨_, hyx₀⟩, hax₀⟩ := hg.nonempty
    have hyg : y ≤ g := by
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hax₀
      exact hax₀ ▸ hyx₀
    have hgΓ : g ∈ Γ := hg.mono fun x ⟨⟨hxS, _⟩, hax⟩ ↦ ⟨hxS, hax⟩
    exact ⟨g, hgΓ, hyg⟩
  let e : α ≃o Γ := Order.enum Γ hΓ
  refine ⟨fun i ↦ {x ∈ S | a x n = (e i).1}, ?_, fun i ↦ ⟨fun _ hx ↦ hx.1, (e i).2⟩⟩
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  rintro x ⟨_, hxi⟩ ⟨_, hxj⟩
  exact hij (e.injective (Subtype.ext (hxi.symm.trans hxj)))

/-- Stationary splitting of a well-founded regular cardinal order `α` with `ℵ₀ < Order.cof α`:
there exists a pairwise disjoint family `S : α → Set α` of stationary subsets such that every
`x ∈ S i` is a limit element strictly greater than `i`. -/
theorem exists_pairwise_disjoint_isStationary [IsRegularCardinalOrder α]
    (hα : ℵ₀ < Order.cof α) :
    ∃ S : α → Set α, Pairwise (Disjoint on S) ∧ (∀ i, IsStationary (S i)) ∧
      (∀ i x, x ∈ S i → i < x ∧ IsSuccLimit x) := by
  have : NoMaxOrder α := noMaxOrder_of_aleph0_lt_cof hα
  obtain ⟨F, hFdisj, hF⟩ := exists_pairwise_disjoint_isStationary_subset_cofOmegaSet hα
    Set.Subset.rfl (isStationary_cofOmegaSet hα)
  refine ⟨fun i ↦ F i ∩ Set.Ioi i, ?_, ?_, ?_⟩
  · intro i j hij
    exact (hFdisj hij).mono Set.inter_subset_left Set.inter_subset_left
  · intro i
    exact isStationary_inter_isClub hα.ne' (hF i).2 (isClub_Ioi_of_noMaxOrder i)
  · intro i x ⟨hxF, hxi⟩
    exact ⟨hxi, isSuccLimit_of_mem_cofOmegaSet ((hF i).1 hxF)⟩

private lemma cofOmegaSet_eq_empty_of_mk_eq_aleph0 [IsRegularCardinalOrder α] (hα : #α = ℵ₀) :
    cofOmegaSet α = ∅ := by
  ext a
  simp only [mem_cofOmegaSet_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨f, hf, hflub⟩
  have hsub : Set.range f ⊆ Set.Iio a := by
    rintro _ ⟨n, rfl⟩
    exact (hf (Nat.lt_succ_self n)).trans_le (hflub.1 ⟨n + 1, rfl⟩)
  have hrange : Cardinal.lift.{u, 0} #ℕ = #(Set.range f) := by
    simpa only [Cardinal.lift_id'] using
      Cardinal.lift_mk_eq'.mpr ⟨Equiv.ofInjective f hf.injective⟩
  have hle : (ℵ₀ : Cardinal.{u}) ≤ #(Set.Iio a) := by
    calc
      (ℵ₀ : Cardinal.{u}) = Cardinal.lift.{u, 0} #ℕ := by simp
      _ = #(Set.range f) := hrange
      _ ≤ #(Set.Iio a) := Cardinal.mk_le_mk_of_subset hsub
  have hlt : #(Set.Iio a) < ℵ₀ := hα ▸ Cardinal.mk_Iio_lt a (Cardinal.ord_cardinalMk (α := α))
  exact hlt.not_ge hle

/-- Negative witness: `Order.cofOmegaSet ℕ` is empty because every initial segment of `ℕ` is
finite. -/
theorem cofOmegaSet_nat_eq_empty : cofOmegaSet ℕ = ∅ :=
  cofOmegaSet_eq_empty_of_mk_eq_aleph0 (by simp)

/-- Negative witness: `Order.cofOmegaSet ℕ` is not stationary in `ℕ`. -/
theorem not_isStationary_cofOmegaSet_nat : ¬ IsStationary (cofOmegaSet ℕ) := by
  rw [cofOmegaSet_nat_eq_empty]
  exact not_isStationary_empty

end WellFoundedSplitting

end Order

namespace Cardinal

section CofOmegaAndSplitting

private lemma isRegularCardinalOrder_ord_toType {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    IsRegularCardinalOrder κ.ord.ToType :=
  ⟨by rw [Ordinal.type_toType, Ordinal.cof_toType, hκ.cof_ord]⟩

private lemma aleph0_lt_cof_ord_toType {κ : Cardinal.{u}} (hκ₁ : ℵ₁ ≤ κ) (hκ : κ.IsRegular) :
    ℵ₀ < Order.cof κ.ord.ToType := by
  rw [Ordinal.cof_toType, hκ.cof_ord]
  exact aleph_one_le_iff.mp hκ₁

/-- The subset of `κ.ord.ToType` consisting of elements of cofinality `ω`, i.e. least upper bounds
of strictly increasing sequences `ℕ → κ.ord.ToType`. -/
noncomputable def cofOmegaSet (κ : Cardinal.{u}) : Set κ.ord.ToType :=
  Order.cofOmegaSet κ.ord.ToType

/-- Unfolding equation for `Cardinal.cofOmegaSet`. -/
theorem cofOmegaSet_def (κ : Cardinal.{u}) :
    cofOmegaSet κ =
      {α : κ.ord.ToType | ∃ f : ℕ → κ.ord.ToType, StrictMono f ∧ IsLUB (Set.range f) α} := rfl

/-- Membership characterization of `Cardinal.cofOmegaSet`. -/
@[simp, grind =]
theorem mem_cofOmegaSet_iff {κ : Cardinal.{u}} {α : κ.ord.ToType} :
    α ∈ cofOmegaSet κ ↔ ∃ f : ℕ → κ.ord.ToType, StrictMono f ∧ IsLUB (Set.range f) α := Iff.rfl

/-- Every element of `Cardinal.cofOmegaSet κ` is a successor-limit element. -/
theorem isSuccLimit_of_mem_cofOmegaSet {κ : Cardinal.{u}} {α : κ.ord.ToType}
    (hα : α ∈ cofOmegaSet κ) : Order.IsSuccLimit α :=
  Order.isSuccLimit_of_mem_cofOmegaSet hα

/-- For any regular uncountable cardinal `κ`, `Cardinal.cofOmegaSet κ` is stationary in
`κ.ord.ToType`. -/
theorem isStationary_cofOmegaSet {κ : Cardinal.{u}} (hκ₁ : ℵ₁ ≤ κ) (hκ : κ.IsRegular) :
    IsStationary (cofOmegaSet κ) :=
  Order.isStationary_cofOmegaSet (aleph0_lt_cof_ord_toType hκ₁ hκ)

/-- Every stationary subset `S ⊆ Cardinal.cofOmegaSet κ` for a regular uncountable cardinal `κ`
splits into `κ` pairwise disjoint stationary subsets. -/
theorem exists_pairwise_disjoint_isStationary_subset_cofOmegaSet {κ : Cardinal.{u}}
    (hκ₁ : ℵ₁ ≤ κ) (hκ : κ.IsRegular) {S : Set κ.ord.ToType} (hSsub : S ⊆ cofOmegaSet κ)
    (hS : IsStationary S) :
    ∃ F : κ.ord.ToType → Set κ.ord.ToType,
      Pairwise (Disjoint on F) ∧ ∀ ε, F ε ⊆ S ∧ IsStationary (F ε) := by
  have : IsRegularCardinalOrder κ.ord.ToType := isRegularCardinalOrder_ord_toType hκ
  exact Order.exists_pairwise_disjoint_isStationary_subset_cofOmegaSet
    (aleph0_lt_cof_ord_toType hκ₁ hκ) hSsub hS

/-- For every regular uncountable cardinal `κ`, there exists a pairwise disjoint family
`S : κ.ord.ToType → Set κ.ord.ToType` of stationary sets such that every `δ ∈ S ε` satisfies
`ε < δ` and `Order.IsSuccLimit δ`. -/
theorem exists_pairwise_disjoint_isStationary {κ : Cardinal.{u}} (hκ₁ : ℵ₁ ≤ κ)
    (hκ : κ.IsRegular) :
    ∃ S : κ.ord.ToType → Set κ.ord.ToType,
      Pairwise (Disjoint on S) ∧ (∀ ε, IsStationary (S ε)) ∧
        (∀ ε δ, δ ∈ S ε → ε < δ ∧ Order.IsSuccLimit δ) := by
  have : IsRegularCardinalOrder κ.ord.ToType := isRegularCardinalOrder_ord_toType hκ
  exact Order.exists_pairwise_disjoint_isStationary (aleph0_lt_cof_ord_toType hκ₁ hκ)

end CofOmegaAndSplitting

section Witnesses

/-- Positive witness: `Cardinal.cofOmegaSet ℵ₁` is stationary in `(ℵ₁).ord.ToType`. -/
theorem isStationary_cofOmegaSet_aleph_one :
    IsStationary (cofOmegaSet (ℵ₁ : Cardinal.{u})) :=
  isStationary_cofOmegaSet le_rfl isRegular_aleph_one

/-- Positive witness: `(ℵ₁ : Cardinal.{u}).ord.ToType` admits a family of `ℵ₁` pairwise disjoint
stationary subsets of limit elements. -/
theorem exists_pairwise_disjoint_isStationary_aleph_one :
    ∃ S : (ℵ₁ : Cardinal.{u}).ord.ToType → Set (ℵ₁ : Cardinal.{u}).ord.ToType,
      Pairwise (Disjoint on S) ∧ (∀ ε, IsStationary (S ε)) ∧
        (∀ ε δ, δ ∈ S ε → ε < δ ∧ Order.IsSuccLimit δ) :=
  exists_pairwise_disjoint_isStationary le_rfl isRegular_aleph_one

/-- Negative membership witness: `Cardinal.cofOmegaSet ℵ₁` is a proper subset of
`(ℵ₁ : Cardinal.{u}).ord.ToType` (its least element does not belong to it). -/
theorem exists_not_mem_cofOmegaSet_aleph_one :
    ∃ α : (ℵ₁ : Cardinal.{u}).ord.ToType, α ∉ cofOmegaSet (ℵ₁ : Cardinal.{u}) := by
  have : Nonempty (ℵ₁ : Cardinal.{u}).ord.ToType :=
    Cardinal.mk_ne_zero_iff.mp
      ((mk_ord_toType (ℵ₁ : Cardinal.{u})).symm ▸ (aleph0_pos.trans aleph0_lt_aleph_one).ne')
  let := WellFoundedLT.toOrderBot (ℵ₁ : Cardinal.{u}).ord.ToType
  exact ⟨⊥, Order.not_mem_cofOmegaSet_of_isMin isMin_bot⟩

/-- Negative witness: `∅` is not stationary in `(ℵ₁ : Cardinal.{u}).ord.ToType`. -/
theorem not_isStationary_empty_aleph_one :
    ¬ IsStationary (∅ : Set (ℵ₁ : Cardinal.{u}).ord.ToType) :=
  not_isStationary_empty

/-- Sharpness witness for the uncountability hypothesis: `Cardinal.cofOmegaSet ℵ₀` is empty. -/
theorem cofOmegaSet_aleph0_eq_empty :
    cofOmegaSet (ℵ₀ : Cardinal.{u}) = ∅ := by
  have : IsRegularCardinalOrder (ℵ₀ : Cardinal.{u}).ord.ToType :=
    isRegularCardinalOrder_ord_toType isRegular_aleph0
  exact Order.cofOmegaSet_eq_empty_of_mk_eq_aleph0 (mk_ord_toType ℵ₀)

/-- Sharpness witness: `Cardinal.cofOmegaSet ℵ₀` is not stationary in
`(ℵ₀ : Cardinal.{u}).ord.ToType`. -/
theorem not_isStationary_cofOmegaSet_aleph0 :
    ¬ IsStationary (cofOmegaSet (ℵ₀ : Cardinal.{u})) := by
  rw [cofOmegaSet_aleph0_eq_empty]
  exact not_isStationary_empty

end Witnesses

end Cardinal
