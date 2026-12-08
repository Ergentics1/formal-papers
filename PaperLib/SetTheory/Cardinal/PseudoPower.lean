module

public import PaperLib.Order.Filter.Tukey.CountablyDirected
public import Mathlib.Order.Ideal
public import Mathlib.SetTheory.Cardinal.Regular

import PaperLib.Order.Filter.Tukey.Prod
import Mathlib.Data.Finset.Preimage

/-!
# Shelah's Ideal Orders, Pseudo-Power, and Unconditional Cofinality Reductions

This module introduces the foundational PCF-theoretic definitions (Shelah's ideal orders
`<_[J]` / `≤_[J]`, true cofinality `Cardinal.IsTrueCofinality`, the pseudo-power cardinal
function `Cardinal.pseudoPower`, and Shelah's Strong Hypothesis `Cardinal.ShelahStrongHypothesis`)
and proves unconditional ZFC results (under standard Lean axioms) on the cofinality of the
countable-subset poset `PaperLib.Order.CountableSubsetPoset` and the countable power
`ℕ → Finset`:

1. **Shelah's ideal orders (`Order.Ideal.IdealLe`, `Order.Ideal.IdealLt`)**:
   preorder, strict-order, properness, and maximal-ideal trichotomy laws for comparing functions
   modulo a set ideal `J : Order.Ideal (Set ι)`.
2. **True cofinality and pseudo-power (`Cardinal.IsTrueCofinality`, `Cardinal.pseudoPower`,
   `Cardinal.ShelahStrongHypothesis`)**:
   uniqueness of true cofinality, König-type lower bound `Order.succ lam ≤ pseudoPower lam` and
   upper bound `pseudoPower lam ≤ lam ^ lam.ord.cof` for every singular cardinal `lam`, existence
   via maximal ideals, vanishing off singular cardinals, and `GCH → SSH`
   (`Cardinal.shelahStrongHypothesis_of_gch`).
3. **Unconditional ZFC cofinality theorems for `PaperLib.Order.CountableSubsetPoset`**:
   - base cases `Cardinal.cof_countableSubsetPoset_aleph0` (`= 1`) and
     `Cardinal.cof_countableSubsetPoset_aleph_one` (`= ℵ₁`);
   - universal lower bound `Cardinal.card_le_cof_countableSubsetPoset` (`τ ≤ Order.cof ...` for
     `ℵ₀ < τ`);
   - successor reduction (`Cardinal.cof_countableSubsetPoset_succ_of_le`) and uncountable-cofinality
     limit reduction (`Cardinal.cof_countableSubsetPoset_eq_of_aleph0_lt_cof_ord`);
   - ZFC diagonalization sharpness (`Cardinal.lt_cof_countableSubsetPoset_of_cof_ord_eq_aleph0`,
     `Cardinal.succ_le_cof_countableSubsetPoset_of_cof_ord_eq_aleph0`): whenever `ℵ₀ < τ` and
     `τ.ord.cof = ℵ₀`, diagonalizing along an `ω`-cofinal sequence yields `τ < Order.cof ...`.
4. **ZFC product cofinality reduction**:
   `Cardinal.cof_fun_nat_finset_eq_max` proving
   `Order.cof (ℕ → Finset τ.ord.ToType) = max (Cardinal.lift.{u} (Order.cof (ℕ → ℕ)))
   (Order.cof (PaperLib.Order.CountableSubsetPoset τ.ord.ToType))` for all `ℵ₀ ≤ τ`.

## Main declarations

- `Order.Ideal.IdealLe`, `Order.Ideal.IdealLt`, `Order.Ideal.IsMaximal.idealLe_or_idealLt`
- `Cardinal.IsTrueCofinality`, `Cardinal.IsTrueCofinality.eq`, `Cardinal.pseudoPower`,
  `Cardinal.ShelahStrongHypothesis`, `Cardinal.shelahStrongHypothesis_def`,
  `Cardinal.shelahStrongHypothesis_iff`, `Cardinal.shelahStrongHypothesis_of_gch`
- `Cardinal.cof_countableSubsetPoset_aleph0`, `Cardinal.cof_countableSubsetPoset_aleph_one`,
  `Cardinal.card_le_cof_countableSubsetPoset`, `Cardinal.cof_countableSubsetPoset_succ_of_le`,
  `Cardinal.cof_countableSubsetPoset_eq_of_aleph0_lt_cof_ord`
- `Cardinal.lt_cof_countableSubsetPoset_of_cof_ord_eq_aleph0`,
  `Cardinal.succ_le_cof_countableSubsetPoset_of_cof_ord_eq_aleph0`
- `Order.cof_fun_nat_finset_eq_max`, `Cardinal.cof_fun_nat_finset_eq_max`
-/

@[expose] public section

open Function Set
open scoped Cardinal Ordinal

universe u v w

/-! ### Shelah's ideal orders on dependent products -/

namespace Order.Ideal

section IdealOrder

variable {ι : Type*} {α : ι → Type*}

/-- Shelah's weak ideal order $f \le_J g$ on $\prod_{i \in \iota} \alpha_i$: the set of
coordinates where $f(i) \le g(i)$ fails belongs to $J$. -/
def IdealLe [∀ i, LE (α i)] (J : Order.Ideal (Set ι)) (f g : ∀ i, α i) : Prop :=
  {i : ι | ¬ f i ≤ g i} ∈ J

/-- Definitional unfolding of `Order.Ideal.IdealLe`. -/
theorem idealLe_def [∀ i, LE (α i)] (J : Order.Ideal (Set ι)) (f g : ∀ i, α i) :
    J.IdealLe f g = ({i : ι | ¬ f i ≤ g i} ∈ J) :=
  rfl

/-- Membership characterization of `Order.Ideal.IdealLe`. -/
@[simp, grind =]
theorem idealLe_iff [∀ i, LE (α i)] {J : Order.Ideal (Set ι)} {f g : ∀ i, α i} :
    J.IdealLe f g ↔ {i : ι | ¬ f i ≤ g i} ∈ J :=
  Iff.rfl

/-- Shelah's strict ideal order $f <_J g$ on $\prod_{i \in \iota} \alpha_i$: the set of
coordinates where $f(i) < g(i)$ fails belongs to $J$. -/
def IdealLt [∀ i, LT (α i)] (J : Order.Ideal (Set ι)) (f g : ∀ i, α i) : Prop :=
  {i : ι | ¬ f i < g i} ∈ J

/-- Definitional unfolding of `Order.Ideal.IdealLt`. -/
theorem idealLt_def [∀ i, LT (α i)] (J : Order.Ideal (Set ι)) (f g : ∀ i, α i) :
    J.IdealLt f g = ({i : ι | ¬ f i < g i} ∈ J) :=
  rfl

/-- Membership characterization of `Order.Ideal.IdealLt`. -/
@[simp, grind =]
theorem idealLt_iff [∀ i, LT (α i)] {J : Order.Ideal (Set ι)} {f g : ∀ i, α i} :
    J.IdealLt f g ↔ {i : ι | ¬ f i < g i} ∈ J :=
  Iff.rfl

/-- Monotonicity of `IdealLe` under ideal inclusion. -/
theorem IdealLe.mono [∀ i, LE (α i)] {J K : Order.Ideal (Set ι)} (hJK : J ≤ K)
    {f g : ∀ i, α i} (h : J.IdealLe f g) : K.IdealLe f g :=
  hJK h

/-- Monotonicity of `IdealLt` under ideal inclusion. -/
theorem IdealLt.mono [∀ i, LT (α i)] {J K : Order.Ideal (Set ι)} (hJK : J ≤ K)
    {f g : ∀ i, α i} (h : J.IdealLt f g) : K.IdealLt f g :=
  hJK h

/-- Pointwise $\le$ implies $\le_J$ for every ideal $J$. -/
theorem idealLe_of_le [∀ i, LE (α i)] (J : Order.Ideal (Set ι)) {f g : ∀ i, α i}
    (h : ∀ i, f i ≤ g i) : J.IdealLe f g := by
  have hempty : {i : ι | ¬ f i ≤ g i} = ∅ :=
    Set.eq_empty_of_forall_notMem fun i hi ↦ hi (h i)
  rw [idealLe_iff, hempty]
  exact J.bot_mem

/-- Pointwise $<$ implies $<_J$ for every ideal $J$. -/
theorem idealLt_of_lt [∀ i, LT (α i)] (J : Order.Ideal (Set ι)) {f g : ∀ i, α i}
    (h : ∀ i, f i < g i) : J.IdealLt f g := by
  have hempty : {i : ι | ¬ f i < g i} = ∅ :=
    Set.eq_empty_of_forall_notMem fun i hi ↦ hi (h i)
  rw [idealLt_iff, hempty]
  exact J.bot_mem

section Preorder

variable [∀ i, Preorder (α i)]

/-- Reflexivity of `IdealLe` on products of preorders. -/
theorem idealLe_refl (J : Order.Ideal (Set ι)) (f : ∀ i, α i) : J.IdealLe f f :=
  J.idealLe_of_le fun _ ↦ le_rfl

/-- Transitivity of `IdealLe` on products of preorders. -/
theorem IdealLe.trans {J : Order.Ideal (Set ι)} {f g h : ∀ i, α i}
    (hfg : J.IdealLe f g) (hgh : J.IdealLe g h) : J.IdealLe f h := by
  have hsub : {i : ι | ¬ f i ≤ h i} ⊆ {i : ι | ¬ f i ≤ g i} ∪ {i : ι | ¬ g i ≤ h i} := by
    intro i hi
    by_cases h1 : f i ≤ g i
    · exact Or.inr fun h2 ↦ hi (h1.trans h2)
    · exact Or.inl h1
  exact J.lower hsub (J.sup_mem hfg hgh)

/-- Transitivity of `IdealLt` on products of preorders. -/
theorem IdealLt.trans {J : Order.Ideal (Set ι)} {f g h : ∀ i, α i}
    (hfg : J.IdealLt f g) (hgh : J.IdealLt g h) : J.IdealLt f h := by
  have hsub : {i : ι | ¬ f i < h i} ⊆ {i : ι | ¬ f i < g i} ∪ {i : ι | ¬ g i < h i} := by
    intro i hi
    by_cases h1 : f i < g i
    · exact Or.inr fun h2 ↦ hi (h1.trans h2)
    · exact Or.inl h1
  exact J.lower hsub (J.sup_mem hfg hgh)

/-- Weakening from `IdealLt` to `IdealLe`. -/
theorem IdealLt.idealLe {J : Order.Ideal (Set ι)} {f g : ∀ i, α i}
    (h : J.IdealLt f g) : J.IdealLe f g := by
  have hsub : {i : ι | ¬ f i ≤ g i} ⊆ {i : ι | ¬ f i < g i} := fun _ hi hlt ↦ hi hlt.le
  exact J.lower hsub h

/-- Mixed transitivity: `J.IdealLt f g` and `J.IdealLe g h` yield `J.IdealLt f h`. -/
theorem IdealLt.trans_idealLe {J : Order.Ideal (Set ι)} {f g h : ∀ i, α i}
    (hfg : J.IdealLt f g) (hgh : J.IdealLe g h) : J.IdealLt f h := by
  have hsub : {i : ι | ¬ f i < h i} ⊆ {i : ι | ¬ f i < g i} ∪ {i : ι | ¬ g i ≤ h i} := by
    intro i hi
    by_cases h1 : f i < g i
    · exact Or.inr fun h2 ↦ hi (h1.trans_le h2)
    · exact Or.inl h1
  exact J.lower hsub (J.sup_mem hfg hgh)

/-- Mixed transitivity: `J.IdealLe f g` and `J.IdealLt g h` yield `J.IdealLt f h`. -/
theorem IdealLe.trans_idealLt {J : Order.Ideal (Set ι)} {f g h : ∀ i, α i}
    (hfg : J.IdealLe f g) (hgh : J.IdealLt g h) : J.IdealLt f h := by
  have hsub : {i : ι | ¬ f i < h i} ⊆ {i : ι | ¬ f i ≤ g i} ∪ {i : ι | ¬ g i < h i} := by
    intro i hi
    by_cases h1 : f i ≤ g i
    · exact Or.inr fun h2 ↦ hi (h1.trans_lt h2)
    · exact Or.inl h1
  exact J.lower hsub (J.sup_mem hfg hgh)

/-- Irreflexivity of `IdealLt` modulo any proper ideal. -/
theorem IdealLt.irrefl {J : Order.Ideal (Set ι)} (hJ : J.IsProper) (f : ∀ i, α i) :
    ¬ J.IdealLt f f := by
  intro h
  have huniv : {i : ι | ¬ f i < f i} = Set.univ :=
    Set.eq_univ_of_forall fun i ↦ lt_irrefl (f i)
  rw [idealLt_iff, huniv] at h
  exact hJ.top_notMem h

/-- Asymmetry of `IdealLt` modulo any proper ideal. -/
theorem IdealLt.asymm {J : Order.Ideal (Set ι)} (hJ : J.IsProper) {f g : ∀ i, α i}
    (h : J.IdealLt f g) : ¬ J.IdealLt g f :=
  fun h' ↦ IdealLt.irrefl hJ f (h.trans h')

/-- Modulo a proper ideal, `J.IdealLt f g` excludes `J.IdealLe g f`. -/
theorem IdealLt.not_idealLe {J : Order.Ideal (Set ι)} (hJ : J.IsProper) {f g : ∀ i, α i}
    (h : J.IdealLt f g) : ¬ J.IdealLe g f :=
  fun h' ↦ IdealLt.irrefl hJ f (h.trans_idealLe h')

/-- Modulo a proper ideal, `J.IdealLt f g` implies `f ≠ g`. -/
theorem IdealLt.ne {J : Order.Ideal (Set ι)} (hJ : J.IsProper) {f g : ∀ i, α i}
    (h : J.IdealLt f g) : f ≠ g :=
  fun heq ↦ IdealLt.irrefl hJ f (heq ▸ h)

end Preorder

/-- Every maximal ideal on `Set ι` contains either `s` or `sᶜ`. -/
private theorem IsMaximal.mem_or_compl_mem {J : Order.Ideal (Set ι)} (hJ : J.IsMaximal)
    (s : Set ι) : s ∈ J ∨ sᶜ ∈ J := by
  by_cases hs : s ∈ J
  · exact Or.inl hs
  · refine Or.inr ?_
    have htop : ((J ⊔ Order.Ideal.principal s : Order.Ideal (Set ι)) : Set (Set ι)) = Set.univ :=
      hJ.maximal_proper (Order.Ideal.lt_sup_principal_of_notMem hs)
    have huniv : (Set.univ : Set ι) ∈ J ⊔ Order.Ideal.principal s := by
      rw [← SetLike.mem_coe, htop]
      exact Set.mem_univ _
    rcases Order.Ideal.mem_sup.mp huniv with ⟨a, ha, b, hb, hsub⟩
    rw [Order.Ideal.mem_principal] at hb
    refine J.lower (fun i hi ↦ ?_) ha
    rcases hsub (Set.mem_univ i) with hia | hib
    · exact hia
    · exact False.elim (hi (hb hib))

/-- Modulo a maximal ideal on `Set ι`, every pair of functions into linear orders satisfies
`f ≤_J g` or `g <_J f`. -/
theorem IsMaximal.idealLe_or_idealLt [∀ i, LinearOrder (α i)] {J : Order.Ideal (Set ι)}
    (hJ : J.IsMaximal) (f g : ∀ i, α i) : J.IdealLe f g ∨ J.IdealLt g f := by
  rcases hJ.mem_or_compl_mem {i : ι | ¬ f i ≤ g i} with hmem | hcompl
  · exact Or.inl hmem
  · refine Or.inr (J.lower (fun i hi ↦ ?_) hcompl)
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not]
    exact not_lt.mp hi

end IdealOrder

end Order.Ideal

/-! ### True cofinality, pseudo-power, and Shelah's Strong Hypothesis -/

namespace Cardinal

section TrueCofinality

/-- A regular cardinal $\kappa$ is a *true cofinality* of $(\prod_{i \in \iota} \alpha_i, <_J)$,
written `Cardinal.IsTrueCofinality J α κ`, if $J$ is a proper ideal on $\iota$ and there exists a
strictly $<_J$-increasing cofinal sequence $f : \kappa.\mathrm{ord}.\mathrm{ToType} \to
\prod_{i \in \iota} \alpha_i$. -/
def IsTrueCofinality {ι : Type*} (J : Order.Ideal (Set ι))
    (α : ι → Type*) [∀ i, Preorder (α i)] (κ : Cardinal.{u}) : Prop :=
  J.IsProper ∧ κ.IsRegular ∧
  ∃ f : κ.ord.ToType → ∀ i, α i,
    (∀ ⦃x y : κ.ord.ToType⦄, x < y → J.IdealLt (f x) (f y)) ∧
    ∀ g : ∀ i, α i, ∃ x : κ.ord.ToType, J.IdealLt g (f x)

/-- Definitional unfolding of `Cardinal.IsTrueCofinality`. -/
theorem isTrueCofinality_def {ι : Type*} (J : Order.Ideal (Set ι))
    (α : ι → Type*) [∀ i, Preorder (α i)] (κ : Cardinal.{u}) :
    IsTrueCofinality J α κ =
      (J.IsProper ∧ κ.IsRegular ∧
        ∃ f : κ.ord.ToType → ∀ i, α i,
          (∀ ⦃x y : κ.ord.ToType⦄, x < y → J.IdealLt (f x) (f y)) ∧
          ∀ g : ∀ i, α i, ∃ x : κ.ord.ToType, J.IdealLt g (f x)) :=
  rfl

/-- Characterization of `Cardinal.IsTrueCofinality`. -/
@[grind =]
theorem isTrueCofinality_iff {ι : Type*} {J : Order.Ideal (Set ι)}
    {α : ι → Type*} [∀ i, Preorder (α i)] {κ : Cardinal.{u}} :
    IsTrueCofinality J α κ ↔
      J.IsProper ∧ κ.IsRegular ∧
      ∃ f : κ.ord.ToType → ∀ i, α i,
        (∀ ⦃x y : κ.ord.ToType⦄, x < y → J.IdealLt (f x) (f y)) ∧
        ∀ g : ∀ i, α i, ∃ x : κ.ord.ToType, J.IdealLt g (f x) :=
  Iff.rfl

/-- Any true cofinality witnesses properness of the ambient ideal. -/
theorem IsTrueCofinality.isProper {ι : Type*} {J : Order.Ideal (Set ι)}
    {α : ι → Type*} [∀ i, Preorder (α i)] {κ : Cardinal.{u}}
    (h : IsTrueCofinality J α κ) : J.IsProper :=
  h.1

/-- Any true cofinality is a regular infinite cardinal. -/
theorem IsTrueCofinality.isRegular {ι : Type*} {J : Order.Ideal (Set ι)}
    {α : ι → Type*} [∀ i, Preorder (α i)] {κ : Cardinal.{u}}
    (h : IsTrueCofinality J α κ) : κ.IsRegular :=
  h.2.1

/-- Cofinality with respect to $<_J$ and cofinality with respect to $\le_J$ coincide for strictly
$<_J$-increasing sequences of regular length. -/
theorem isTrueCofinality_iff_idealLe {ι : Type*} {J : Order.Ideal (Set ι)}
    {α : ι → Type*} [∀ i, Preorder (α i)] {κ : Cardinal.{u}} :
    IsTrueCofinality J α κ ↔
      J.IsProper ∧ κ.IsRegular ∧
      ∃ f : κ.ord.ToType → ∀ i, α i,
        (∀ ⦃x y : κ.ord.ToType⦄, x < y → J.IdealLt (f x) (f y)) ∧
        ∀ g : ∀ i, α i, ∃ x : κ.ord.ToType, J.IdealLe g (f x) := by
  refine ⟨fun ⟨hJ, hκ, f, hinc, hcof⟩ ↦ ⟨hJ, hκ, f, hinc, fun g ↦ ?_⟩,
    fun ⟨hJ, hκ, f, hinc, hcof⟩ ↦ ⟨hJ, hκ, f, hinc, fun g ↦ ?_⟩⟩
  · obtain ⟨x, hx⟩ := hcof g
    exact ⟨x, hx.idealLe⟩
  · obtain ⟨x, hx⟩ := hcof g
    have hnomax : NoMaxOrder κ.ord.ToType := by
      rw [← Ordinal.isSuccPrelimit_type_lt_iff, Ordinal.type_toType]
      exact (isSuccLimit_ord hκ.aleph0_le).isSuccPrelimit
    obtain ⟨y, hxy⟩ := exists_gt x
    exact ⟨y, Order.Ideal.IdealLe.trans_idealLt hx (hinc hxy)⟩

private lemma trueCofinality_le_of_isTrueCofinality {ι : Type*} {J : Order.Ideal (Set ι)}
    {α : ι → Type*} [∀ i, Preorder (α i)] {κ₁ : Cardinal.{u}} {κ₂ : Cardinal.{v}}
    (h₁ : IsTrueCofinality J α κ₁) (h₂ : IsTrueCofinality J α κ₂) :
    Cardinal.lift.{v} κ₁ ≤ Cardinal.lift.{u} κ₂ := by
  by_contra! hlt
  obtain ⟨hJ, hκ₁, f, hf_inc, hf_cof⟩ := h₁
  obtain ⟨_, _, g, _, hg_cof⟩ := h₂
  choose x hx using fun y : κ₂.ord.ToType ↦ hf_cof (g y)
  have hnotcof : ¬ IsCofinal (Set.range x) := by
    intro hcof
    have hle : Cardinal.lift.{v} (Order.cof κ₁.ord.ToType) ≤
        Cardinal.lift.{v} #(Set.range x) :=
      Cardinal.lift_le.mpr (Order.cof_le hcof)
    rw [Ordinal.cof_toType, hκ₁.cof_ord] at hle
    have hrng : Cardinal.lift.{v} #(Set.range x) ≤ Cardinal.lift.{u} κ₂ := by
      simpa only [mk_ord_toType] using Cardinal.mk_range_le_lift (f := x)
    exact (hle.trans hrng).not_gt hlt
  rw [IsCofinal, not_forall] at hnotcof
  obtain ⟨x₀, hx₀⟩ := hnotcof
  have hbound : ∀ y : κ₂.ord.ToType, x y < x₀ := fun y ↦
    lt_of_not_ge fun hle ↦ hx₀ ⟨x y, Set.mem_range_self y, hle⟩
  obtain ⟨y₀, hy₀⟩ := hg_cof (f x₀)
  have hlt_self : J.IdealLt (g y₀) (g y₀) :=
    (hx y₀).trans ((hf_inc (hbound y₀)).trans hy₀)
  exact hlt_self.irrefl hJ (g y₀)

/-- **Uniqueness of true cofinality** across arbitrary cardinal universes. -/
theorem IsTrueCofinality.lift_eq {ι : Type*} {J : Order.Ideal (Set ι)}
    {α : ι → Type*} [∀ i, Preorder (α i)] {κ₁ : Cardinal.{u}} {κ₂ : Cardinal.{v}}
    (h₁ : IsTrueCofinality J α κ₁) (h₂ : IsTrueCofinality J α κ₂) :
    Cardinal.lift.{v} κ₁ = Cardinal.lift.{u} κ₂ :=
  le_antisymm (trueCofinality_le_of_isTrueCofinality h₁ h₂)
    (trueCofinality_le_of_isTrueCofinality h₂ h₁)

/-- **Uniqueness of true cofinality**: $(\prod_{i \in \iota} \alpha_i, <_J)$ admits at most one
true cofinality. -/
theorem IsTrueCofinality.eq {ι : Type*} {J : Order.Ideal (Set ι)}
    {α : ι → Type*} [∀ i, Preorder (α i)] {κ₁ κ₂ : Cardinal.{u}}
    (h₁ : IsTrueCofinality J α κ₁) (h₂ : IsTrueCofinality J α κ₂) : κ₁ = κ₂ := by
  simpa only [Cardinal.lift_id] using h₁.lift_eq h₂

/-- Every true cofinality $\kappa$ of $(\prod_{i \in \iota} \alpha_i, <_J)$ satisfies
$\kappa \le \#(\prod_{i \in \iota} \alpha_i)$. -/
theorem IsTrueCofinality.le_cardinal_pi {ι : Type v} {J : Order.Ideal (Set ι)}
    {α : ι → Type w} [∀ i, Preorder (α i)] {κ : Cardinal.{u}}
    (h : IsTrueCofinality J α κ) :
    Cardinal.lift.{max v w} κ ≤ Cardinal.lift.{u} #(∀ i, α i) := by
  obtain ⟨hJ, _, f, hf_inc, _⟩ := h
  have hinj : Injective f := by
    intro x y hxy
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · exact False.elim ((hf_inc hlt).ne hJ hxy)
    · rfl
    · exact False.elim ((hf_inc hgt).ne hJ hxy.symm)
  simpa only [mk_ord_toType, Cardinal.lift_umax] using
    (Cardinal.lift_mk_le.{0, u, max v w}.mpr ⟨⟨f, hinj⟩⟩)

/-- Positive witness for `IsTrueCofinality`: over the trivial ideal on `Unit`, every regular
cardinal $\kappa$ is the true cofinality of $\kappa.\mathrm{ord}.\mathrm{ToType}$. -/
theorem isTrueCofinality_bot_unit {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    IsTrueCofinality (⊥ : Order.Ideal (Set Unit)) (fun _ : Unit ↦ κ.ord.ToType) κ := by
  refine ⟨Order.Ideal.isProper_iff_top_notMem.mpr fun htop ↦ ?_, hκ,
    fun x _ ↦ x, fun x y hxy ↦ ?_, fun g ↦ ?_⟩
  · have huniv : (Set.univ : Set Unit) = ∅ :=
      Set.subset_empty_iff.mp (Order.Ideal.mem_principal.mp htop)
    exact Set.univ_nonempty.ne_empty huniv
  · exact Order.Ideal.idealLt_of_lt _ fun _ ↦ hxy
  · have hnomax : NoMaxOrder κ.ord.ToType := by
      rw [← Ordinal.isSuccPrelimit_type_lt_iff, Ordinal.type_toType]
      exact (isSuccLimit_ord hκ.aleph0_le).isSuccPrelimit
    obtain ⟨y, hy⟩ := exists_gt (g ())
    exact ⟨y, Order.Ideal.idealLt_of_lt _ fun _ ↦ hy⟩

/-- Negative witness for `IsTrueCofinality`: $(\mathbb{N} \to \mathbb{N}, <_\bot)$ admits no true
cofinality for any cardinal $\kappa$. -/
theorem not_isTrueCofinality_bot_nat (κ : Cardinal.{u}) :
    ¬ IsTrueCofinality (⊥ : Order.Ideal (Set ℕ)) (fun _ : ℕ ↦ ℕ) κ := by
  rintro ⟨_, hκ, f, hf_inc, hf_cof⟩
  have hf0 : StrictMono fun x ↦ f x 0 := by
    intro x y hxy
    have h0 := hf_inc hxy
    rw [Order.Ideal.idealLt_iff, ← Order.Ideal.principal_bot, Order.Ideal.mem_principal] at h0
    by_contra hnot
    exact h0 hnot
  have hle0 : Cardinal.lift.{0} κ ≤ Cardinal.lift.{u} #ℕ := by
    simpa only [mk_ord_toType] using Cardinal.lift_mk_le.{0, u, 0}.mpr ⟨⟨_, hf0.injective⟩⟩
  have hle_aleph0 : κ ≤ ℵ₀ := by
    simpa only [mk_nat, Cardinal.lift_aleph0, Cardinal.lift_id'] using hle0
  have heq : κ = ℵ₀ := le_antisymm hle_aleph0 hκ.aleph0_le
  have hmk : #(ULift.{u} ℕ) = #κ.ord.ToType := by
    rw [Cardinal.mk_uLift, mk_nat, mk_ord_toType, heq, Cardinal.lift_aleph0]
  obtain ⟨e⟩ := Cardinal.eq.mp hmk
  let g : ℕ → ℕ := fun n ↦ f (e ⟨n⟩) n + 1
  obtain ⟨x, hx⟩ := hf_cof g
  rw [Order.Ideal.idealLt_iff, ← Order.Ideal.principal_bot, Order.Ideal.mem_principal] at hx
  have hlt : g (e.symm x).down < f x (e.symm x).down := by
    by_contra hnot
    exact hx hnot
  have heq' : (⟨(e.symm x).down⟩ : ULift.{u} ℕ) = e.symm x := rfl
  simp only [g, heq', Equiv.apply_symm_apply] at hlt
  omega

end TrueCofinality

section PseudoPowerAndSSH

/-- **Shelah's pseudo-power** $\mathrm{pp}(\lambda)$ for a cardinal $\lambda$: the supremum of all
true cofinalities $\mathrm{tcf}(\prod_{i \in \iota} a_i / J)$ where $\#\iota \le
\mathrm{cf}(\lambda)$, $\#\iota < \lambda$, each $a_i < \lambda$ is regular, and $\lim_J a_i =
\lambda$ (i.e. $\{i \mid a_i \le \mu\} \in J$ for every $\mu < \lambda$). -/
noncomputable def pseudoPower (lam : Cardinal.{u}) : Cardinal.{u} :=
  sSup {κ : Cardinal.{u} |
    ∃ (ι : Type u) (a : ι → Cardinal.{u}) (J : Order.Ideal (Set ι)),
      #ι ≤ lam.ord.cof ∧ #ι < lam ∧
      (∀ i, (a i).IsRegular ∧ a i < lam) ∧
      (∀ μ < lam, {i : ι | a i ≤ μ} ∈ J) ∧
      IsTrueCofinality J (fun i ↦ (a i).ord.ToType) κ}

/-- Definitional unfolding of `Cardinal.pseudoPower`. -/
theorem pseudoPower_def (lam : Cardinal.{u}) :
    pseudoPower lam = sSup {κ : Cardinal.{u} |
      ∃ (ι : Type u) (a : ι → Cardinal.{u}) (J : Order.Ideal (Set ι)),
        #ι ≤ lam.ord.cof ∧ #ι < lam ∧
        (∀ i, (a i).IsRegular ∧ a i < lam) ∧
        (∀ μ < lam, {i : ι | a i ≤ μ} ∈ J) ∧
        IsTrueCofinality J (fun i ↦ (a i).ord.ToType) κ} :=
  rfl

/-- Off singular cardinals, the pseudo-power set is empty and `pseudoPower lam = 0`. -/
theorem pseudoPower_eq_zero_of_not_isSingular {lam : Cardinal.{u}} (h : ¬ lam.IsSingular) :
    pseudoPower lam = 0 := by
  rw [pseudoPower_def]
  have hempty : {κ : Cardinal.{u} |
      ∃ (ι : Type u) (a : ι → Cardinal.{u}) (J : Order.Ideal (Set ι)),
        #ι ≤ lam.ord.cof ∧ #ι < lam ∧
        (∀ i, (a i).IsRegular ∧ a i < lam) ∧
        (∀ μ < lam, {i : ι | a i ≤ μ} ∈ J) ∧
        IsTrueCofinality J (fun i ↦ (a i).ord.ToType) κ} = ∅ := by
    ext κ
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨ι, a, J, _, hι_lt, ha, hlim, htcf⟩
    rcases lt_or_ge lam ℵ₀ with hfin | hinf
    · by_cases hιne : Nonempty ι
      · obtain ⟨i⟩ := hιne
        exact (ha i).1.aleph0_le.not_gt ((ha i).2.trans hfin)
      · rw [not_nonempty_iff] at hιne
        have hbot : (⊥ : Set ι) = ⊤ := (Set.eq_empty_of_isEmpty _).symm
        exact htcf.isProper.top_notMem (hbot ▸ J.bot_mem)
    · have hreg : lam.IsRegular := IsRegular.of_not_isSingular hinf h
      let μ : Cardinal.{u} := ⨆ i : ι, a i
      have hμ_lt : μ < lam := by
        refine iSup_lt_of_lt_cof_ord ?_ fun i ↦ (ha i).2
        rw [hreg.cof_ord]
        exact hι_lt
      have huniv : {i : ι | a i ≤ μ} = Set.univ :=
        Set.eq_univ_of_forall fun i ↦ le_ciSup Cardinal.bddAbove_of_small i
      have hmem := hlim μ hμ_lt
      rw [huniv] at hmem
      exact htcf.isProper.top_notMem hmem
  rw [hempty, csSup_empty]
  rfl

private lemma lt_of_isTrueCofinality_witness {lam κ : Cardinal.{u}} (hlam : lam.IsSingular)
    {ι : Type u} {a : ι → Cardinal.{u}} {J : Order.Ideal (Set ι)}
    (ha : ∀ i, (a i).IsRegular ∧ a i < lam)
    (hlim : ∀ μ < lam, {i : ι | a i ≤ μ} ∈ J)
    (htcf : IsTrueCofinality J (fun i ↦ (a i).ord.ToType) κ) :
    lam < κ := by
  by_contra! hκ_le
  have hκ_lt : κ < lam := hκ_le.lt_of_ne fun heq ↦ hlam.not_isRegular (heq ▸ htcf.isRegular)
  obtain ⟨hJ, _, f, _, hf_cof⟩ := htcf
  let bound : ∀ (i : ι), κ < a i →
      {u : (a i).ord.ToType // ∀ x : κ.ord.ToType, f x i < u} := fun i hlt ↦
    let s : Set (a i).ord.ToType := Set.range (fun x : κ.ord.ToType ↦ f x i)
    have hnc : ¬ IsCofinal s := by
      intro hcof
      have hle := Order.cof_le hcof
      rw [Ordinal.cof_toType, (ha i).1.cof_ord] at hle
      exact hlt.not_ge (hle.trans (Cardinal.mk_range_le.trans_eq (mk_ord_toType κ)))
    have hex : ∃ u : (a i).ord.ToType, ∀ y ∈ s, y < u := by
      rw [IsCofinal, not_forall] at hnc
      obtain ⟨u, hu⟩ := hnc
      exact ⟨u, fun y hy ↦ lt_of_not_ge fun hle ↦ hu ⟨y, hy, hle⟩⟩
    ⟨Classical.choose hex, fun x ↦ Classical.choose_spec hex (f x i) (Set.mem_range_self x)⟩
  let g : ∀ i, (a i).ord.ToType := fun i ↦
    if h : κ < a i then (bound i h).1 else Ordinal.ToType.mk ⟨0, (ha i).1.ord_pos⟩
  have hlt_g : ∀ x : κ.ord.ToType, J.IdealLt (f x) g := fun x ↦ by
    refine J.lower (fun i hi ↦ ?_) (hlim κ hκ_lt)
    by_contra hκ_le_i
    have hκ_gt : κ < a i := lt_of_not_ge hκ_le_i
    have hgi : g i = (bound i hκ_gt).1 := by simp only [g, hκ_gt, ↓reduceDIte]
    exact hi (hgi ▸ (bound i hκ_gt).2 x)
  obtain ⟨x₀, hx₀⟩ := hf_cof g
  exact (hlt_g x₀).asymm hJ hx₀

private lemma isTrueCofinality_witness_le_power_cof_ord {lam κ : Cardinal.{u}}
    (hlam : lam.IsSingular) {ι : Type u} {a : ι → Cardinal.{u}} {J : Order.Ideal (Set ι)}
    (hι : #ι ≤ lam.ord.cof) (ha : ∀ i, (a i).IsRegular ∧ a i < lam)
    (htcf : IsTrueCofinality J (fun i ↦ (a i).ord.ToType) κ) :
    κ ≤ lam ^ lam.ord.cof := by
  have h1 : κ ≤ #(∀ i : ι, (a i).ord.ToType) := by
    simpa only [Cardinal.lift_id] using htcf.le_cardinal_pi
  have hprod : #(∀ i : ι, (a i).ord.ToType) = Cardinal.prod a := by
    rw [Cardinal.mk_pi]
    simp only [mk_ord_toType]
  have hle_pow : Cardinal.prod a ≤ lam ^ #ι := by
    calc Cardinal.prod a ≤ Cardinal.prod (fun _ : ι ↦ lam) :=
        Cardinal.prod_le_prod a (fun _ ↦ lam) fun i ↦ (ha i).2.le
      _ = lam ^ #ι := by simp only [Cardinal.prod_const, Cardinal.lift_id]
  exact h1.trans (hprod.trans_le (hle_pow.trans (Cardinal.power_le_power_left hlam.pos.ne' hι)))

private noncomputable def maxIdealQuotRel {ι : Type u} {α : ι → Type u} [∀ i, LinearOrder (α i)]
    (J : Order.Ideal (Set ι)) : Setoid (∀ i, α i) where
  r f g := J.IdealLe f g ∧ J.IdealLe g f
  iseqv :=
    ⟨fun f ↦ ⟨J.idealLe_refl f, J.idealLe_refl f⟩,
     fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩,
     fun ⟨h1, h2⟩ ⟨h3, h4⟩ ↦ ⟨h1.trans h3, h4.trans h2⟩⟩

private def MaxIdealQuot {ι : Type u} {α : ι → Type u} [∀ i, LinearOrder (α i)]
    (J : Order.Ideal (Set ι)) : Type u :=
  Quotient (maxIdealQuotRel (α := α) J)

private lemma exists_strictMono_cofinal_regular_of_linearOrder {Q : Type u}
    [LinearOrder Q] [Nonempty Q] [NoMaxOrder Q] :
    ∃ (κ : Cardinal.{u}) (q : κ.ord.ToType → Q),
      κ.IsRegular ∧ StrictMono q ∧ IsCofinal (Set.range q) := by
  let κ := Order.cof Q
  obtain ⟨S, hScof, hScard⟩ := Order.exists_cof_eq Q
  have hmk : #κ.ord.ToType = #S := by rw [mk_ord_toType, hScard]
  obtain ⟨e⟩ := Cardinal.eq.mp hmk
  let step : ∀ x : κ.ord.ToType, (∀ y < x, Q) → Q := fun x ih ↦
    let A : Set Q := Set.range (fun y : Set.Iio x ↦ ih y.1 y.2)
    have hA_lt : #A < Order.cof Q := by
      calc #A ≤ #(Set.Iio x) := Cardinal.mk_range_le
        _ < #κ.ord.ToType := Cardinal.mk_Iio_lt x (by rw [mk_ord_toType, Ordinal.type_toType])
        _ = Order.cof Q := mk_ord_toType κ
    have hex : ∃ u : Q, ∀ z ∈ A, z < u := by
      have hnc : ¬ IsCofinal A := fun hc ↦ hA_lt.not_ge (Order.cof_le hc)
      rw [IsCofinal, not_forall] at hnc
      obtain ⟨u, hu⟩ := hnc
      exact ⟨u, fun z hz ↦ lt_of_not_ge fun hle ↦ hu ⟨z, hz, hle⟩⟩
    Classical.choose (exists_gt (max (Classical.choose hex) (e x).1))
  let q : κ.ord.ToType → Q := WellFounded.fix wellFounded_lt step
  have hq_spec : ∀ x : κ.ord.ToType,
      (∀ y < x, q y < q x) ∧ (e x).1 < q x := by
    intro x
    have hfix : q x = step x (fun y _ ↦ q y) := WellFounded.fix_eq wellFounded_lt step x
    set A : Set Q := Set.range (fun y : Set.Iio x ↦ q y.1)
    have hA_lt : #A < Order.cof Q := by
      calc #A ≤ #(Set.Iio x) := Cardinal.mk_range_le
        _ < #κ.ord.ToType := Cardinal.mk_Iio_lt x (by rw [mk_ord_toType, Ordinal.type_toType])
        _ = Order.cof Q := mk_ord_toType κ
    have hex : ∃ u : Q, ∀ z ∈ A, z < u := by
      have hnc : ¬ IsCofinal A := fun hc ↦ hA_lt.not_ge (Order.cof_le hc)
      rw [IsCofinal, not_forall] at hnc
      obtain ⟨u, hu⟩ := hnc
      exact ⟨u, fun z hz ↦ lt_of_not_ge fun hle ↦ hu ⟨z, hz, hle⟩⟩
    have hgt := Classical.choose_spec (exists_gt (max (Classical.choose hex) (e x).1))
    have hstep : step x (fun y _ ↦ q y) =
        Classical.choose (exists_gt (max (Classical.choose hex) (e x).1)) := rfl
    rw [← hstep, ← hfix] at hgt
    exact ⟨fun y hyx ↦ ((Classical.choose_spec hex) (q y) ⟨⟨y, hyx⟩, rfl⟩).trans
      ((le_max_left _ _).trans_lt hgt), (le_max_right _ _).trans_lt hgt⟩
  have hq_mono : StrictMono q := fun _ _ h ↦ (hq_spec _).1 _ h
  have hq_cof : IsCofinal (Set.range q) := fun z ↦ by
    obtain ⟨s, hs, hzs⟩ := hScof z
    let x := e.symm ⟨s, hs⟩
    have hxs : (e x).1 = s := by simp [x]
    exact ⟨q x, Set.mem_range_self x, hzs.trans (hxs ▸ (hq_spec x).2.le)⟩
  have hκ_reg : κ.IsRegular := by
    refine ⟨Order.aleph0_le_cof, ?_⟩
    have hc := Order.cof_congr_of_strictMono hq_mono hq_cof
    rw [Ordinal.cof_toType] at hc
    exact hc.ge
  exact ⟨κ, q, hκ_reg, hq_mono, hq_cof⟩

private lemma exists_isTrueCofinality_of_isMaximal {ι : Type u} {α : ι → Type u}
    [∀ i, LinearOrder (α i)] [∀ i, NoMaxOrder (α i)] [∀ i, Nonempty (α i)]
    {J : Order.Ideal (Set ι)} (hJ : J.IsMaximal) :
    ∃ κ : Cardinal.{u}, IsTrueCofinality J α κ := by
  classical
  let rel := maxIdealQuotRel (α := α) J
  let Q := MaxIdealQuot (α := α) J
  let leQ : Q → Q → Prop := Quotient.lift₂ (fun x y ↦ J.IdealLe x y)
    fun _ _ _ _ ⟨h1, h2⟩ ⟨h3, h4⟩ ↦ propext ⟨fun h ↦ h2.trans (h.trans h3),
      fun h ↦ h1.trans (h.trans h4)⟩
  let poQ : PartialOrder Q :=
    { le := leQ
      le_refl := fun q ↦ Quotient.inductionOn q fun f ↦ J.idealLe_refl f
      le_trans := fun q₁ q₂ q₃ ↦ Quotient.inductionOn₃ q₁ q₂ q₃ fun _ _ _ h1 h2 ↦ h1.trans h2
      le_antisymm := fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun _ _ h1 h2 ↦
        Quotient.sound ⟨h1, h2⟩ }
  let linQ : LinearOrder Q :=
    { poQ with
      le_total := fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun f g ↦ by
        rcases hJ.idealLe_or_idealLt f g with h | h
        · exact Or.inl h
        · exact Or.inr h.idealLe
      toDecidableLE := Classical.decRel _ }
  let hneQ : Nonempty Q := ⟨Quotient.mk rel (fun i ↦ Classical.arbitrary (α i))⟩
  let hnomaxQ : NoMaxOrder Q :=
    ⟨fun q ↦ Quotient.inductionOn q fun f ↦ by
      choose g hg using fun i ↦ exists_gt (f i)
      refine ⟨Quotient.mk rel g, ?_⟩
      change leQ (Quotient.mk rel f) (Quotient.mk rel g) ∧
        ¬ leQ (Quotient.mk rel g) (Quotient.mk rel f)
      have hlt : J.IdealLt f g := J.idealLt_of_lt hg
      exact ⟨hlt.idealLe, hlt.not_idealLe hJ.toIsProper⟩⟩
  obtain ⟨κ, q, hκ_reg, hq_mono, hq_cof⟩ :=
    @exists_strictMono_cofinal_regular_of_linearOrder Q linQ hneQ hnomaxQ
  let f : κ.ord.ToType → ∀ i, α i := fun x ↦ Quotient.out (q x)
  have hf_inc : ∀ ⦃x y : κ.ord.ToType⦄, x < y → J.IdealLt (f x) (f y) := by
    intro x y hxy
    have hqxy : @LT.lt Q linQ.toLT (q x) (q y) := hq_mono hxy
    have hnot : ¬ @LE.le Q linQ.toLE (q y) (q x) := not_le_of_gt hqxy
    have hnot' : ¬ J.IdealLe (f y) (f x) := by
      intro hle
      apply hnot
      change leQ (q y) (q x)
      rw [← Quotient.out_eq (q y), ← Quotient.out_eq (q x)]
      exact hle
    exact (hJ.idealLe_or_idealLt (f y) (f x)).resolve_left hnot'
  have hf_cof : ∀ g : ∀ i, α i, ∃ x : κ.ord.ToType, J.IdealLt g (f x) := by
    intro g
    obtain ⟨z, ⟨x, rfl⟩, hzx⟩ := hq_cof (Quotient.mk rel g)
    have hnomaxκ : NoMaxOrder κ.ord.ToType := by
      rw [← Ordinal.isSuccPrelimit_type_lt_iff, Ordinal.type_toType]
      exact (isSuccLimit_ord hκ_reg.aleph0_le).isSuccPrelimit
    obtain ⟨y, hxy⟩ := exists_gt x
    have hqy : @LT.lt Q linQ.toLT (Quotient.mk rel g) (q y) :=
      @lt_of_le_of_lt Q linQ.toPreorder _ _ _ hzx (hq_mono hxy)
    have hnot : ¬ J.IdealLe (f y) g := by
      intro hle
      apply @not_le_of_gt Q linQ.toPreorder _ _ hqy
      change leQ (q y) (Quotient.mk rel g)
      rw [← Quotient.out_eq (q y)]
      exact hle
    exact ⟨y, (hJ.idealLe_or_idealLt (f y) g).resolve_left hnot⟩
  exact ⟨κ, hJ.toIsProper, hκ_reg, f, hf_inc, hf_cof⟩

/-- Every singular cardinal $\lambda$ admits a true-cofinality witness below $\lambda$. -/
theorem IsSingular.exists_isTrueCofinality {lam : Cardinal.{u}} (hlam : lam.IsSingular) :
    ∃ (ι : Type u) (a : ι → Cardinal.{u}) (J : Order.Ideal (Set ι)) (κ : Cardinal.{u}),
      #ι ≤ lam.ord.cof ∧ #ι < lam ∧
      (∀ i, (a i).IsRegular ∧ a i < lam) ∧
      (∀ μ < lam, {i : ι | a i ≤ μ} ∈ J) ∧
      IsTrueCofinality J (fun i ↦ (a i).ord.ToType) κ := by
  let θ := lam.ord.cof
  have hθ_lt : θ < lam := hlam.cof_ord_lt
  obtain ⟨C, hCcof, hCcard⟩ := Order.exists_cof_eq lam.ord.ToType
  have hCmk : #C = θ := by rw [hCcard, Ordinal.cof_toType]
  let ι := C
  let a : ι → Cardinal.{u} := fun c ↦ Order.succ (max ℵ₀ #(Set.Iio c.1))
  have ha : ∀ i : ι, (a i).IsRegular ∧ a i < lam := by
    intro i
    have hinf : ℵ₀ ≤ max ℵ₀ #(Set.Iio i.1) := le_max_left _ _
    have hlt_lam : max ℵ₀ #(Set.Iio i.1) < lam := max_lt
      (hlam.aleph0_le.lt_of_ne fun h ↦ not_isSingular_aleph0 (h ▸ hlam))
      ((Cardinal.mk_Iio_lt i.1 (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
        (mk_ord_toType lam))
    exact ⟨isRegular_succ hinf, hlam.isSuccLimit.succ_lt hlt_lam⟩
  have hunb : ∀ μ < lam, ∃ i : ι, μ < a i := by
    intro μ hμ
    have hμord : μ.ord < Ordinal.type (· < · : lam.ord.ToType → lam.ord.ToType → Prop) := by
      rw [Ordinal.type_toType]
      exact ord_lt_ord.mpr hμ
    obtain ⟨x, hx⟩ := Ordinal.typein_surj (· < · : lam.ord.ToType → lam.ord.ToType → Prop) hμord
    obtain ⟨c, hcC, hxc⟩ := hCcof x
    refine ⟨⟨c, hcC⟩, ?_⟩
    have hμ_le : μ ≤ #(Set.Iio c) := by
      have hcard : #(Set.Iio x) = μ := by
        rw [← card_ord μ, ← hx, Ordinal.card_typein]
        rfl
      rw [← hcard]
      exact Cardinal.mk_le_mk_of_subset fun z hz ↦ hz.trans_le hxc
    exact (hμ_le.trans (le_max_right _ _)).trans_lt (Order.lt_succ _)
  let J₀ : Order.Ideal (Set ι) :=
    { carrier := {s : Set ι | ∃ μ < lam, ∀ i ∈ s, a i ≤ μ}
      lower' := fun s t hst ⟨μ, hμ, hbd⟩ ↦ ⟨μ, hμ, fun i hi ↦ hbd i (hst hi)⟩
      nonempty' := ⟨∅, 0, hlam.pos, fun _ h ↦ False.elim h⟩
      directed' := fun s ⟨μ₁, hμ₁, hs⟩ t ⟨μ₂, hμ₂, ht⟩ ↦
        ⟨s ∪ t, ⟨max μ₁ μ₂, max_lt hμ₁ hμ₂, fun i hi ↦
          hi.elim (fun his ↦ (hs i his).trans (le_max_left _ _))
            (fun hit ↦ (ht i hit).trans (le_max_right _ _))⟩,
          Set.subset_union_left, Set.subset_union_right⟩ }
  have hJ₀_proper : J₀.IsProper := by
    rw [Order.Ideal.isProper_iff_top_notMem]
    rintro ⟨μ, hμ, hbd⟩
    obtain ⟨i, hi⟩ := hunb μ hμ
    exact hi.not_ge (hbd i (Set.mem_univ i))
  obtain ⟨J, hJ₀J, hJmax⟩ := hJ₀_proper.exists_le_maximal
  have hlim : ∀ μ < lam, {i : ι | a i ≤ μ} ∈ J := fun μ hμ ↦
    hJ₀J ⟨μ, hμ, fun _ hi ↦ hi⟩
  have hnomax : ∀ i : ι, NoMaxOrder (a i).ord.ToType := fun i ↦ by
    rw [← Ordinal.isSuccPrelimit_type_lt_iff, Ordinal.type_toType]
    exact (isSuccLimit_ord (ha i).1.aleph0_le).isSuccPrelimit
  have hne : ∀ i : ι, Nonempty (a i).ord.ToType := fun i ↦
    Cardinal.mk_ne_zero_iff.mp ((mk_ord_toType (a i)).symm ▸ (ha i).1.ne_zero)
  obtain ⟨κ, htcf⟩ := exists_isTrueCofinality_of_isMaximal (α := fun i ↦ (a i).ord.ToType) hJmax
  exact ⟨ι, a, J, κ, hCmk.le, hCmk.trans_lt hθ_lt, ha, hlim, htcf⟩

/-- For every singular cardinal $\lambda$, $\lambda^+ \le \mathrm{pp}(\lambda)$. -/
theorem IsSingular.succ_le_pseudoPower {lam : Cardinal.{u}} (hlam : lam.IsSingular) :
    Order.succ lam ≤ pseudoPower lam := by
  obtain ⟨ι, a, J, κ, hι, hι_lt, ha, hlim, htcf⟩ := hlam.exists_isTrueCofinality
  have hle_succ : Order.succ lam ≤ κ :=
    Order.succ_le_of_lt (lt_of_isTrueCofinality_witness hlam ha hlim htcf)
  have hbdd : BddAbove {κ' : Cardinal.{u} |
      ∃ (ι' : Type u) (a' : ι' → Cardinal.{u}) (J' : Order.Ideal (Set ι')),
        #ι' ≤ lam.ord.cof ∧ #ι' < lam ∧
        (∀ i, (a' i).IsRegular ∧ a' i < lam) ∧
        (∀ μ < lam, {i : ι' | a' i ≤ μ} ∈ J') ∧
        IsTrueCofinality J' (fun i ↦ (a' i).ord.ToType) κ'} :=
    ⟨lam ^ lam.ord.cof, fun _ ⟨_, _, _, hι', _, ha', _, htcf'⟩ ↦
      isTrueCofinality_witness_le_power_cof_ord hlam hι' ha' htcf'⟩
  exact hle_succ.trans (le_csSup hbdd ⟨ι, a, J, hι, hι_lt, ha, hlim, htcf⟩)

/-- For every singular cardinal $\lambda$,
$\mathrm{pp}(\lambda) \le \lambda^{\mathrm{cf}(\lambda)}$. -/
theorem IsSingular.pseudoPower_le_power_cof_ord {lam : Cardinal.{u}} (hlam : lam.IsSingular) :
    pseudoPower lam ≤ lam ^ lam.ord.cof := by
  rw [pseudoPower_def]
  refine csSup_le' ?_
  rintro κ ⟨ι, a, J, hι, _, ha, _, htcf⟩
  exact isTrueCofinality_witness_le_power_cof_ord hlam hι ha htcf

/-- For every cardinal $\lambda$, $\mathrm{pp}(\lambda) \le 2^\lambda$. -/
theorem pseudoPower_le_two_power (lam : Cardinal.{u}) :
    pseudoPower lam ≤ (2 : Cardinal.{u}) ^ lam := by
  by_cases hlam : lam.IsSingular
  · calc pseudoPower lam ≤ lam ^ lam.ord.cof := hlam.pseudoPower_le_power_cof_ord
      _ ≤ lam ^ lam := Cardinal.power_le_power_left hlam.pos.ne' (Ordinal.cof_ord_le lam)
      _ = (2 : Cardinal.{u}) ^ lam := Cardinal.power_self_eq hlam.aleph0_le
  · rw [pseudoPower_eq_zero_of_not_isSingular hlam]
    exact zero_le

/-- **Shelah's Strong Hypothesis** ($\mathrm{SSH}$) in universe `u`: every singular cardinal
$\lambda$ satisfies $\mathrm{pp}(\lambda) = \lambda^+$. -/
def ShelahStrongHypothesis : Prop :=
  ∀ lam : Cardinal.{u}, lam.IsSingular → pseudoPower lam = Order.succ lam

/-- Definitional unfolding of `Cardinal.ShelahStrongHypothesis`. -/
theorem shelahStrongHypothesis_def :
    ShelahStrongHypothesis.{u} =
      (∀ lam : Cardinal.{u}, lam.IsSingular → pseudoPower lam = Order.succ lam) :=
  rfl

/-- Characterization of `Cardinal.ShelahStrongHypothesis`. -/
@[simp, grind =]
theorem shelahStrongHypothesis_iff :
    ShelahStrongHypothesis.{u} ↔
      ∀ lam : Cardinal.{u}, lam.IsSingular → pseudoPower lam = Order.succ lam :=
  Iff.rfl

/-- Under `Cardinal.ShelahStrongHypothesis`, every singular cardinal satisfies
$\mathrm{pp}(\lambda) = \lambda^+$. -/
theorem ShelahStrongHypothesis.pseudoPower_eq (hssh : ShelahStrongHypothesis.{u})
    {lam : Cardinal.{u}} (hlam : lam.IsSingular) :
    pseudoPower lam = Order.succ lam :=
  hssh lam hlam

/-- The Generalized Continuum Hypothesis ($\forall \nu \ge \aleph_0,\; 2^\nu = \nu^+$) implies
Shelah's Strong Hypothesis (`Cardinal.ShelahStrongHypothesis`). -/
theorem shelahStrongHypothesis_of_gch
    (hgch : ∀ ν : Cardinal.{u}, ℵ₀ ≤ ν → (2 : Cardinal.{u}) ^ ν = Order.succ ν) :
    ShelahStrongHypothesis.{u} := by
  intro lam hlam
  refine le_antisymm ?_ hlam.succ_le_pseudoPower
  calc pseudoPower lam ≤ (2 : Cardinal.{u}) ^ lam := pseudoPower_le_two_power lam
    _ = Order.succ lam := hgch lam hlam.aleph0_le

end PseudoPowerAndSSH

/-! ### Unconditional ZFC cofinality theorems for `PaperLib.Order.CountableSubsetPoset` -/

section CountableSubsetCofinality

/-- For any countable type $X$, the countable-subset poset $[X]^{\le \omega}$ has top element
`Set.univ` and hence cofinality $1$. -/
theorem cof_countableSubsetPoset_of_countable (X : Type u) [Countable X] :
    Order.cof (PaperLib.Order.CountableSubsetPoset X) = 1 :=
  Order.cof_eq_one_iff.mpr
    ⟨PaperLib.Order.CountableSubsetPoset.ofCountable Set.univ Set.countable_univ,
      fun _ _ _ ↦ Set.mem_univ _⟩

/-- Base case $\tau = \aleph_0$: $\mathrm{cof}([\aleph_0]^{\le \omega}) = 1$. -/
theorem cof_countableSubsetPoset_aleph0 :
    Order.cof (PaperLib.Order.CountableSubsetPoset (ℵ₀ : Cardinal.{u}).ord.ToType) = 1 := by
  have : Countable (ℵ₀ : Cardinal.{u}).ord.ToType :=
    Cardinal.mk_le_aleph0_iff.mp (by rw [mk_ord_toType])
  exact cof_countableSubsetPoset_of_countable _

/-- For every uncountable type $X$ ($\aleph_0 < \#X$), $\#X \le \mathrm{cof}([X]^{\le \omega})$. -/
theorem card_le_cof_countableSubsetPoset_of_aleph0_lt {X : Type u} (hX : ℵ₀ < #X) :
    #X ≤ Order.cof (PaperLib.Order.CountableSubsetPoset X) := by
  rw [Order.le_cof_iff]
  intro ℱ hℱ
  by_contra! hlt
  have huniv : (Set.univ : Set X) = ⋃ C : ℱ, (C.1 : Set X) := by
    ext x
    simp only [Set.mem_univ, Set.mem_iUnion, SetLike.mem_coe, Subtype.exists, true_iff]
    obtain ⟨C, hCmem, hxC⟩ :=
      hℱ (PaperLib.Order.CountableSubsetPoset.ofCountable {x} (Set.countable_singleton x))
    exact ⟨C, hCmem, hxC rfl⟩
  have hle : #X ≤ #ℱ * ℵ₀ := by
    calc #X = #(Set.univ : Set X) := mk_univ.symm
      _ = #(⋃ C : ℱ, (C.1 : Set X)) := by rw [huniv]
      _ ≤ Cardinal.sum (fun C : ℱ ↦ #(C.1 : Set X)) := Cardinal.mk_iUnion_le_sum_mk
      _ ≤ #ℱ * ⨆ C : ℱ, #(C.1 : Set X) := Cardinal.sum_le_mk_mul_iSup _
      _ ≤ #ℱ * ℵ₀ := mul_le_mul_of_nonneg_left
          (ciSup_le' fun C ↦ Cardinal.mk_le_aleph0_iff.mpr C.1.2.to_subtype) zero_le
  exact (hle.trans_lt (Cardinal.mul_lt_of_lt hX.le hlt hX)).false

/-- Universal lower bound: for every uncountable cardinal $\tau > \aleph_0$,
$\tau \le \mathrm{cof}([\tau]^{\le \omega})$. -/
theorem card_le_cof_countableSubsetPoset {τ : Cardinal.{u}} (hτ : ℵ₀ < τ) :
    τ ≤ Order.cof (PaperLib.Order.CountableSubsetPoset τ.ord.ToType) := by
  simpa only [mk_ord_toType] using
    card_le_cof_countableSubsetPoset_of_aleph0_lt
      (X := τ.ord.ToType) (by rw [mk_ord_toType]; exact hτ)

private lemma cof_countableSubsetPoset_le_of_forall_Iio_le {τ : Cardinal.{u}}
    (hcof : ℵ₀ < τ.ord.cof)
    (hIio : ∀ x : τ.ord.ToType,
      Order.cof (PaperLib.Order.CountableSubsetPoset (Set.Iio x)) ≤ τ) :
    Order.cof (PaperLib.Order.CountableSubsetPoset τ.ord.ToType) ≤ τ := by
  have hτ : ℵ₀ < τ := hcof.trans_le (Ordinal.cof_ord_le τ)
  choose ℱx hℱx_cof hℱx_card using fun x : τ.ord.ToType ↦
    Order.exists_cof_eq (PaperLib.Order.CountableSubsetPoset (Set.Iio x))
  let 𝔓 : Set (PaperLib.Order.CountableSubsetPoset τ.ord.ToType) :=
    ⋃ x : τ.ord.ToType, (PaperLib.Order.CountableSubsetPoset.map Subtype.val) '' (ℱx x)
  have h𝔓_card : #𝔓 ≤ τ := by
    calc #𝔓 ≤ Cardinal.sum (fun x : τ.ord.ToType ↦
            #((PaperLib.Order.CountableSubsetPoset.map Subtype.val) '' (ℱx x))) :=
          Cardinal.mk_iUnion_le_sum_mk
      _ ≤ #τ.ord.ToType * ⨆ x : τ.ord.ToType,
            #((PaperLib.Order.CountableSubsetPoset.map Subtype.val) '' (ℱx x)) :=
          Cardinal.sum_le_mk_mul_iSup _
      _ ≤ τ * τ := mul_le_mul' (mk_ord_toType τ).le
          (ciSup_le' fun x ↦ Cardinal.mk_image_le.trans ((hℱx_card x).le.trans (hIio x)))
      _ = τ := Cardinal.mul_eq_self hτ.le
  have h𝔓_cof : IsCofinal 𝔓 := by
    intro C
    have hlt : #(C : Set τ.ord.ToType) < Order.cof τ.ord.ToType := by
      rw [Ordinal.cof_toType]
      exact (Cardinal.mk_le_aleph0_iff.mpr C.2.to_subtype).trans_lt hcof
    have hnc : ¬ IsCofinal (C : Set τ.ord.ToType) := fun hc ↦ hlt.not_ge (Order.cof_le hc)
    rw [IsCofinal, not_forall] at hnc
    obtain ⟨x, hx⟩ := hnc
    have hsub : (C : Set τ.ord.ToType) ⊆ Set.Iio x := fun a ha ↦
      lt_of_not_ge fun hxa ↦ hx ⟨a, ha, hxa⟩
    let C' : PaperLib.Order.CountableSubsetPoset (Set.Iio x) :=
      PaperLib.Order.CountableSubsetPoset.ofCountable (Subtype.val ⁻¹' (C : Set τ.ord.ToType))
        (C.2.preimage Subtype.val_injective)
    obtain ⟨D, hDmem, hCD⟩ := hℱx_cof x C'
    refine ⟨PaperLib.Order.CountableSubsetPoset.map Subtype.val D,
      Set.mem_iUnion.mpr ⟨x, D, hDmem, rfl⟩, fun a ha ↦ ?_⟩
    exact PaperLib.Order.CountableSubsetPoset.mem_map.mpr ⟨⟨a, hsub ha⟩, hCD ha, rfl⟩
  exact (Order.cof_le h𝔓_cof).trans h𝔓_card

/-- Base case $\tau = \aleph_1$: $\mathrm{cof}([\aleph_1]^{\le \omega}) = \aleph_1$ unconditionally
in $\mathrm{ZFC}$. -/
theorem cof_countableSubsetPoset_aleph_one :
    Order.cof (PaperLib.Order.CountableSubsetPoset (ℵ₁ : Cardinal.{u}).ord.ToType) = ℵ₁ := by
  have h1 : (ℵ₀ : Cardinal.{u}) < ℵ₁ := Cardinal.aleph0_lt_aleph.mpr zero_lt_one
  refine le_antisymm ?_ (card_le_cof_countableSubsetPoset h1)
  refine cof_countableSubsetPoset_le_of_forall_Iio_le ?_ fun x ↦ ?_
  · rwa [isRegular_aleph_one.cof_ord]
  · have hlt : #(Set.Iio x) < Order.succ (ℵ₀ : Cardinal.{u}) := by
      rw [Cardinal.succ_aleph0]
      exact (Cardinal.mk_Iio_lt x (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
        (mk_ord_toType ℵ₁)
    have hle : #(Set.Iio x) ≤ ℵ₀ := Order.le_of_lt_succ hlt
    have : Countable (Set.Iio x) := Cardinal.mk_le_aleph0_iff.mp hle
    rw [cof_countableSubsetPoset_of_countable (Set.Iio x)]
    exact one_le_aleph0.trans h1.le

/-- **Uncountable-cofinality limit reduction**: if $\aleph_0 < \mathrm{cf}(\tau)$ and every
$\mu < \tau$ satisfies $\mathrm{cof}([\mu]^{\le \omega}) \le \mu^+$, then
$\mathrm{cof}([\tau]^{\le \omega}) = \tau$. -/
theorem cof_countableSubsetPoset_eq_of_aleph0_lt_cof_ord {τ : Cardinal.{u}}
    (hcof : ℵ₀ < τ.ord.cof)
    (hrec : ∀ μ < τ,
      Order.cof (PaperLib.Order.CountableSubsetPoset μ.ord.ToType) ≤ Order.succ μ) :
    Order.cof (PaperLib.Order.CountableSubsetPoset τ.ord.ToType) = τ := by
  have hτ : ℵ₀ < τ := hcof.trans_le (Ordinal.cof_ord_le τ)
  refine le_antisymm (cof_countableSubsetPoset_le_of_forall_Iio_le hcof fun x ↦ ?_)
    (card_le_cof_countableSubsetPoset hτ)
  let μ := #(Set.Iio x)
  have hμ_lt : μ < τ :=
    (Cardinal.mk_Iio_lt x (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq (mk_ord_toType τ)
  have hmk : #(Set.Iio x) = #μ.ord.ToType := by rw [mk_ord_toType]
  obtain ⟨e⟩ := Cardinal.eq.mp hmk
  have heq : Order.cof (PaperLib.Order.CountableSubsetPoset (Set.Iio x)) =
      Order.cof (PaperLib.Order.CountableSubsetPoset μ.ord.ToType) :=
    (PaperLib.Order.CountableSubsetPoset.tukeyEquiv_of_equiv e).cof_congr
  rw [heq]
  exact (hrec μ hμ_lt).trans (Order.succ_le_of_lt hμ_lt)

/-- **Successor reduction**: if $\aleph_0 \le \mu$ and
$\mathrm{cof}([\mu]^{\le \omega}) \le \mu^+$, then
$\mathrm{cof}([\mu^+]^{\le \omega}) = \mu^+$. -/
theorem cof_countableSubsetPoset_succ_of_le {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ)
    (hrec : Order.cof (PaperLib.Order.CountableSubsetPoset μ.ord.ToType) ≤ Order.succ μ) :
    Order.cof (PaperLib.Order.CountableSubsetPoset (Order.succ μ).ord.ToType) =
      Order.succ μ := by
  have hreg : (Order.succ μ).IsRegular := isRegular_succ hμ
  have hlt : ℵ₀ < Order.succ μ := hμ.trans_lt (Order.lt_succ μ)
  refine le_antisymm (cof_countableSubsetPoset_le_of_forall_Iio_le ?_ fun x ↦ ?_)
    (card_le_cof_countableSubsetPoset hlt)
  · rw [hreg.cof_ord]
    exact hlt
  · have hx_lt : #(Set.Iio x) < Order.succ μ :=
      (Cardinal.mk_Iio_lt x (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
        (mk_ord_toType (Order.succ μ))
    have hx_le : #(Set.Iio x) ≤ #μ.ord.ToType := by
      rw [mk_ord_toType]
      exact Order.le_of_lt_succ hx_lt
    by_cases hne : Nonempty (Set.Iio x)
    · obtain ⟨e⟩ := (Cardinal.le_def (Set.Iio x) μ.ord.ToType).mp hx_le
      have hsurj : Surjective (Function.invFun e) := Function.invFun_surjective e.injective
      have hcof_le := (PaperLib.Order.CountableSubsetPoset.tukeyGe_of_surjective hsurj).cof_le
      exact hcof_le.trans hrec
    · rw [not_nonempty_iff] at hne
      have : Countable (Set.Iio x) := inferInstance
      rw [cof_countableSubsetPoset_of_countable (Set.Iio x)]
      exact one_le_aleph0.trans hlt.le

/-- Any uncountable cardinal $\tau$ of countable cofinality ($\mathrm{cf}(\tau) = \aleph_0$)
admits an $\omega$-cofinal monotone sequence $\mu_n \uparrow \tau$ with $\mu_n < \tau$ and
$\sup_{n \in \mathbb{N}} \mu_n = \tau$ realized by initial segments `Set.Iic (x n)`. -/
theorem exists_cofinal_card_lt_nat_of_cof_ord_eq_aleph0 {τ : Cardinal.{u}}
    (hτ : ℵ₀ < τ) (hcof : τ.ord.cof = ℵ₀) :
    ∃ (x : ℕ → τ.ord.ToType) (μ : ℕ → Cardinal.{u}),
      Monotone x ∧ IsCofinal (Set.range x) ∧ Monotone μ ∧
      (∀ n, μ n = #(Set.Iic (x n))) ∧ (∀ n, μ n < τ) ∧ ⨆ n, μ n = τ := by
  obtain ⟨S, hScof, hScard⟩ := Order.exists_cof_eq τ.ord.ToType
  have hScnt : S.Countable :=
    Cardinal.mk_le_aleph0_iff.mp (by rw [hScard, Ordinal.cof_toType, hcof])
  have hne : Nonempty τ.ord.ToType :=
    Cardinal.mk_ne_zero_iff.mp ((mk_ord_toType τ).symm ▸ (aleph0_pos.trans hτ).ne')
  obtain ⟨a₀⟩ := hne
  obtain ⟨s₀, hs₀, _⟩ := hScof a₀
  obtain ⟨y, hy⟩ := hScnt.exists_eq_range ⟨s₀, hs₀⟩
  let x : ℕ → τ.ord.ToType := Nat.rec (y 0) fun n prev ↦ max prev (y (n + 1))
  have hx_mono : Monotone x := monotone_nat_of_le_succ fun n ↦ le_max_left _ _
  have hy_le_x : ∀ n, y n ≤ x n := fun n ↦ by
    cases n with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  have hx_cof : IsCofinal (Set.range x) := fun a ↦ by
    obtain ⟨s, hs, has⟩ := hScof a
    have hsmem : s ∈ Set.range y := hy.symm ▸ hs
    obtain ⟨n, rfl⟩ := hsmem
    exact ⟨x n, Set.mem_range_self n, has.trans (hy_le_x n)⟩
  let μ : ℕ → Cardinal.{u} := fun n ↦ #(Set.Iic (x n))
  have hμ_mono : Monotone μ := fun _ _ hnm ↦
    Cardinal.mk_le_mk_of_subset fun _ hz ↦ hz.trans (hx_mono hnm)
  have hμ_lt : ∀ n, μ n < τ := fun n ↦ by
    have hsub : Set.Iic (x n) = insert (x n) (Set.Iio (x n)) := by
      ext z
      simp [le_iff_eq_or_lt]
    have hle1 : μ n ≤ #(Set.Iio (x n)) + 1 := by
      dsimp only [μ]
      rw [hsub]
      exact Cardinal.mk_insert_le
    have hlt_iio : #(Set.Iio (x n)) < τ :=
      (Cardinal.mk_Iio_lt (x n) (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
        (mk_ord_toType τ)
    exact hle1.trans_lt (Cardinal.add_lt_of_lt hτ.le hlt_iio (one_lt_aleph0.trans hτ))
  have hμ_sup : ⨆ n, μ n = τ := by
    refine le_antisymm (ciSup_le' fun n ↦ (hμ_lt n).le) ?_
    by_contra! hsup_lt
    have huniv : (Set.univ : Set τ.ord.ToType) = ⋃ n : ℕ, Set.Iic (x n) := by
      ext a
      simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_Iic, true_iff]
      obtain ⟨_, ⟨n, rfl⟩, han⟩ := hx_cof a
      exact ⟨n, han⟩
    have hle : τ ≤ ℵ₀ * ⨆ n, μ n := by
      have hU := Cardinal.mk_iUnion_le_lift (fun n : ℕ ↦ Set.Iic (x n))
      simp only [Cardinal.lift_id', mk_nat, Cardinal.lift_aleph0] at hU
      calc τ = #(Set.univ : Set τ.ord.ToType) := by rw [mk_univ, mk_ord_toType]
        _ = #(⋃ n : ℕ, Set.Iic (x n)) := by rw [huniv]
        _ ≤ ℵ₀ * ⨆ n, μ n := hU
    exact (hle.trans_lt (Cardinal.mul_lt_of_lt hτ.le hτ hsup_lt)).false
  exact ⟨x, μ, hx_mono, hx_cof, hμ_mono, fun _ ↦ rfl, hμ_lt, hμ_sup⟩

/-- **ZFC diagonalization sharpness theorem**: if $\aleph_0 < \tau$ and $\mathrm{cf}(\tau) =
\aleph_0$, then $\tau < \mathrm{cof}([\tau]^{\le \omega})$, proved by diagonalizing over an
$\omega$-cofinal sequence $\mu_n \uparrow \tau$. -/
theorem lt_cof_countableSubsetPoset_of_cof_ord_eq_aleph0 {τ : Cardinal.{u}}
    (hτ : ℵ₀ < τ) (hcof : τ.ord.cof = ℵ₀) :
    τ < Order.cof (PaperLib.Order.CountableSubsetPoset τ.ord.ToType) := by
  refine (card_le_cof_countableSubsetPoset hτ).lt_of_ne fun heq ↦ ?_
  obtain ⟨x, μ, _, hx_cof, _, hμ_eq, hμ_lt, _⟩ :=
    exists_cofinal_card_lt_nat_of_cof_ord_eq_aleph0 hτ hcof
  obtain ⟨ℱ, hℱ_cof, hℱ_card⟩ :=
    Order.exists_cof_eq (PaperLib.Order.CountableSubsetPoset τ.ord.ToType)
  have hle_emb : #ℱ ≤ #τ.ord.ToType := by rw [hℱ_card, ← heq, mk_ord_toType]
  obtain ⟨e⟩ := (Cardinal.le_def ℱ τ.ord.ToType).mp hle_emb
  let ℱn : ℕ → Set ℱ := fun n ↦ {C : ℱ | e C ≤ x n}
  have hℱn_card : ∀ n, #(ℱn n) ≤ μ n := fun n ↦ by
    rw [hμ_eq n]
    refine Cardinal.mk_le_of_injective (f := fun C : ℱn n ↦ (⟨e C.1, C.2⟩ : Set.Iic (x n))) ?_
    intro a b hab
    exact Subtype.ext (e.injective (Subtype.ext_iff.mp hab))
  let U : ℕ → Set τ.ord.ToType := fun n ↦ ⋃ C : ℱn n, (C.1.1 : Set τ.ord.ToType)
  have hU_lt : ∀ n, #(U n) < τ := fun n ↦ by
    have hle : #(U n) ≤ #(ℱn n) * ℵ₀ := by
      calc #(U n) ≤ Cardinal.sum (fun C : ℱn n ↦ #(C.1.1 : Set τ.ord.ToType)) :=
            Cardinal.mk_iUnion_le_sum_mk
        _ ≤ #(ℱn n) * ⨆ C : ℱn n, #(C.1.1 : Set τ.ord.ToType) := Cardinal.sum_le_mk_mul_iSup _
        _ ≤ #(ℱn n) * ℵ₀ := mul_le_mul_of_nonneg_left
            (ciSup_le' fun C ↦ Cardinal.mk_le_aleph0_iff.mpr C.1.1.2.to_subtype) zero_le
    exact hle.trans_lt (Cardinal.mul_lt_of_lt hτ.le ((hℱn_card n).trans_lt (hμ_lt n)) hτ)
  have hmiss : ∀ n, ∃ y : τ.ord.ToType, y ∉ U n := fun n ↦ by
    by_contra! hall
    have huniv : U n = Set.univ := Set.eq_univ_of_forall hall
    have hcard : #(U n) = τ := by rw [huniv, mk_univ, mk_ord_toType]
    exact (hU_lt n).ne hcard
  choose d hd using hmiss
  let D : PaperLib.Order.CountableSubsetPoset τ.ord.ToType :=
    PaperLib.Order.CountableSubsetPoset.ofCountable (Set.range d) (Set.countable_range d)
  obtain ⟨C, hCmem, hDC⟩ := hℱ_cof D
  obtain ⟨_, ⟨n, rfl⟩, hen⟩ := hx_cof (e ⟨C, hCmem⟩)
  have hC_in : (⟨C, hCmem⟩ : ℱ) ∈ ℱn n := hen
  have hdn_mem : d n ∈ U n :=
    Set.mem_iUnion.mpr ⟨⟨⟨C, hCmem⟩, hC_in⟩, hDC ⟨n, rfl⟩⟩
  exact hd n hdn_mem

/-- **ZFC diagonalization sharpness theorem (successor bound)**: if $\aleph_0 < \tau$ and
$\mathrm{cf}(\tau) = \aleph_0$, then $\tau^+ \le \mathrm{cof}([\tau]^{\le \omega})$. -/
theorem succ_le_cof_countableSubsetPoset_of_cof_ord_eq_aleph0 {τ : Cardinal.{u}}
    (hτ : ℵ₀ < τ) (hcof : τ.ord.cof = ℵ₀) :
    Order.succ τ ≤ Order.cof (PaperLib.Order.CountableSubsetPoset τ.ord.ToType) :=
  Order.succ_le_of_lt (lt_cof_countableSubsetPoset_of_cof_ord_eq_aleph0 hτ hcof)

end CountableSubsetCofinality

end Cardinal

/-! ### ZFC product cofinality reduction for `ℕ → Finset` -/

namespace Order

section ProductCofinalityReduction

/-- For any type $X$, the countable power $(\mathbb{N} \to \mathrm{Finset}\; X)$ Tukey dominates
`PaperLib.Order.CountableSubsetPoset X` via the countable union map $f \mapsto \bigcup_{n \in
\mathbb{N}} f(n)$. -/
theorem tukeyGe_fun_nat_finset_countableSubsetPoset (X : Type*) :
    PaperLib.Order.TukeyGe (ℕ → Finset X) (PaperLib.Order.CountableSubsetPoset X) := by
  let φ : (ℕ → Finset X) → PaperLib.Order.CountableSubsetPoset X := fun f ↦
    PaperLib.Order.CountableSubsetPoset.ofCountable (⋃ n : ℕ, (f n : Set X))
      (Set.countable_iUnion fun n ↦ (f n).countable_toSet)
  refine PaperLib.Order.tukeyGe_iff_exists_isTukeyQuotient.mpr
    ⟨φ, PaperLib.Order.isTukeyQuotient_iff_forall_exists_le.mpr fun C ↦ ?_⟩
  by_cases hne : (C : Set X).Nonempty
  · obtain ⟨s, hs⟩ := C.2.exists_eq_range hne
    refine ⟨fun n ↦ {s n}, fun f hf x hx ↦ ?_⟩
    have hmem : x ∈ Set.range s := hs.symm ▸ hx
    obtain ⟨n, rfl⟩ := hmem
    have hsn : s n ∈ f n := hf n (Finset.mem_singleton_self _)
    exact Set.mem_iUnion.mpr ⟨n, hsn⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨fun _ ↦ ∅, fun f _ x hx ↦ ?_⟩
    have hx' : x ∈ (∅ : Set X) := hne ▸ hx
    exact False.elim hx'

/-- For any infinite type $X$, the countable power $(\mathbb{N} \to \mathrm{Finset}\; X)$ Tukey
dominates $(\mathbb{N} \to \mathbb{N})$. -/
theorem tukeyGe_fun_nat_finset_fun_nat (X : Type*) [Infinite X] :
    PaperLib.Order.TukeyGe (ℕ → Finset X) (ℕ → ℕ) := by
  classical
  let ι : ℕ ↪ X := Infinite.natEmbedding X
  let ψ : Finset X → Finset ℕ := fun F ↦ F.preimage ι ι.injective.injOn
  have hψ : PaperLib.Order.IsTukeyQuotient ψ := by
    rw [PaperLib.Order.isTukeyQuotient_iff_forall_exists_le]
    intro G
    refine ⟨G.image ι, fun F hF n hn ↦ ?_⟩
    exact Finset.mem_preimage.mpr (hF (Finset.mem_image_of_mem ι hn))
  have hfin : PaperLib.Order.TukeyGe (Finset X) ℕ :=
    (PaperLib.Order.tukeyGe_iff_exists_isTukeyQuotient.mpr ⟨ψ, hψ⟩).trans
      (PaperLib.Order.tukeyEquiv_iff_tukeyGe.mp PaperLib.Order.tukeyEquiv_finset_nat_nat).1
  exact PaperLib.Order.TukeyGe.pi fun _ : ℕ ↦ hfin

private lemma aleph0_le_cof_fun_nat : ℵ₀ ≤ Order.cof (ℕ → ℕ) := by
  have hq : PaperLib.Order.IsTukeyQuotient (fun f : ℕ → ℕ ↦ f 0) :=
    PaperLib.Order.isTukeyQuotient_iff_forall_exists_le.mpr fun n ↦
      ⟨fun _ ↦ n, fun _ hf ↦ hf 0⟩
  simpa only [Order.cof_nat, Cardinal.lift_id] using hq.cof_le_lift

/-- **ZFC product cofinality reduction**: for any infinite type $X : \mathrm{Type}\; u$
($\aleph_0 \le \#X$),
$\mathrm{cof}(\mathbb{N} \to \mathrm{Finset}\; X) =
\max(\mathrm{lift}(\mathrm{cof}(\mathbb{N} \to \mathbb{N})),\; \mathrm{cof}([X]^{\le \omega}))$.
-/
theorem cof_fun_nat_finset_eq_max {X : Type u} (hX : ℵ₀ ≤ #X) :
    Order.cof (ℕ → Finset X) =
      max (Cardinal.lift.{u} (Order.cof (ℕ → ℕ)))
        (Order.cof (PaperLib.Order.CountableSubsetPoset X)) := by
  classical
  have hinf : Infinite X := Cardinal.infinite_iff.mpr hX
  have hlow1 : Cardinal.lift.{u} (Order.cof (ℕ → ℕ)) ≤ Order.cof (ℕ → Finset X) := by
    simpa only [Cardinal.lift_id'] using (tukeyGe_fun_nat_finset_fun_nat X).cof_le_lift
  have hlow2 : Order.cof (PaperLib.Order.CountableSubsetPoset X) ≤ Order.cof (ℕ → Finset X) :=
    (tukeyGe_fun_nat_finset_countableSubsetPoset X).cof_le
  refine le_antisymm ?_ (max_le hlow1 hlow2)
  obtain ⟨ℱ, hℱ_cof, hℱ_card⟩ := Order.exists_cof_eq (PaperLib.Order.CountableSubsetPoset X)
  obtain ⟨𝒟, h𝒟_cof, h𝒟_card⟩ := Order.exists_cof_eq (ℕ → ℕ)
  have he_spec : ∀ C : ℱ, ∃ e : ℕ → X, (C.1 : Set X).Nonempty → Set.range e = (C.1 : Set X) := by
    intro C
    by_cases hne : (C.1 : Set X).Nonempty
    · obtain ⟨e, he⟩ := C.1.2.exists_eq_range hne
      exact ⟨e, fun _ ↦ he.symm⟩
    · exact ⟨fun _ ↦ Classical.arbitrary X, fun h ↦ False.elim (hne h)⟩
  choose e he using he_spec
  let F : ℱ × ULift.{u} 𝒟 → (ℕ → Finset X) := fun p n ↦
    if (p.1.1 : Set X).Nonempty then (Finset.range (p.2.down.1 n)).image (e p.1) else ∅
  have hF_cof : IsCofinal (Set.range F) := by
    intro g
    let A : PaperLib.Order.CountableSubsetPoset X :=
      PaperLib.Order.CountableSubsetPoset.ofCountable (⋃ n : ℕ, (g n : Set X))
        (Set.countable_iUnion fun n ↦ (g n).countable_toSet)
    obtain ⟨C, hCmem, hAC⟩ := hℱ_cof A
    by_cases hne : (C : Set X).Nonempty
    · have hrng : Set.range (e ⟨C, hCmem⟩) = (C : Set X) := he ⟨C, hCmem⟩ hne
      let f_sup : X → ℕ := fun x ↦
        if hx : x ∈ Set.range (e ⟨C, hCmem⟩) then Nat.find hx + 1 else 0
      let h : ℕ → ℕ := fun n ↦ (g n).sup f_sup
      obtain ⟨d, hdmem, hhd⟩ := h𝒟_cof h
      refine ⟨F (⟨C, hCmem⟩, ULift.up ⟨d, hdmem⟩), Set.mem_range_self _, fun n x hxg ↦ ?_⟩
      have hxC : x ∈ (C : Set X) := hAC (Set.mem_iUnion.mpr ⟨n, hxg⟩)
      have hx_rng : x ∈ Set.range (e ⟨C, hCmem⟩) := hrng ▸ hxC
      have hk_lt : Nat.find hx_rng < d n := by
        have hval : f_sup x = Nat.find hx_rng + 1 := by simp only [f_sup, hx_rng, ↓reduceDIte]
        have hk1 : Nat.find hx_rng + 1 ≤ h n := hval ▸ Finset.le_sup hxg
        exact Nat.lt_of_succ_le (hk1.trans (hhd n))
      have hmem_range : Nat.find hx_rng ∈ Finset.range (d n) := Finset.mem_range.mpr hk_lt
      simp only [F, hne, ↓reduceIte, Finset.mem_image]
      exact ⟨Nat.find hx_rng, hmem_range, Nat.find_spec hx_rng⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      obtain ⟨d, hdmem, _⟩ := h𝒟_cof (fun _ ↦ 0)
      refine ⟨F (⟨C, hCmem⟩, ULift.up ⟨d, hdmem⟩), Set.mem_range_self _, fun n x hxg ↦ ?_⟩
      have hxC : x ∈ (C : Set X) := hAC (Set.mem_iUnion.mpr ⟨n, hxg⟩)
      rw [hne] at hxC
      exact False.elim hxC
  have hmul : #ℱ * Cardinal.lift.{u} #𝒟 =
      max (Cardinal.lift.{u} (Order.cof (ℕ → ℕ)))
        (Order.cof (PaperLib.Order.CountableSubsetPoset X)) := by
    rw [hℱ_card, h𝒟_card, mul_comm, Cardinal.mul_eq_max_of_aleph0_le_left]
    · exact Cardinal.lift_aleph0 ▸ Cardinal.lift_le.mpr aleph0_le_cof_fun_nat
    · exact Order.cof_ne_zero
  calc Order.cof (ℕ → Finset X)
    _ ≤ #(Set.range F) := Order.cof_le hF_cof
    _ ≤ #(ℱ × ULift.{u} 𝒟) := Cardinal.mk_range_le
    _ = #ℱ * Cardinal.lift.{u} #𝒟 := by
        simp only [Cardinal.mk_prod, Cardinal.mk_uLift, Cardinal.lift_id]
    _ = max (Cardinal.lift.{u} (Order.cof (ℕ → ℕ)))
          (Order.cof (PaperLib.Order.CountableSubsetPoset X)) := hmul

end ProductCofinalityReduction

end Order

namespace Cardinal

/-- **ZFC product cofinality reduction**: for every infinite cardinal $\tau \ge \aleph_0$,
$\mathrm{cof}(\mathbb{N} \to \mathrm{Finset}\; \tau)$ equals
$\max(\mathrm{lift}(\mathrm{cof}(\mathbb{N} \to \mathbb{N})),\;
\mathrm{cof}([\tau]^{\le \omega}))$. -/
theorem cof_fun_nat_finset_eq_max {τ : Cardinal.{u}} (hτ : ℵ₀ ≤ τ) :
    Order.cof (ℕ → Finset τ.ord.ToType) =
      max (Cardinal.lift.{u} (Order.cof (ℕ → ℕ)))
        (Order.cof (PaperLib.Order.CountableSubsetPoset τ.ord.ToType)) :=
  Order.cof_fun_nat_finset_eq_max (by rw [mk_ord_toType]; exact hτ)

end Cardinal
