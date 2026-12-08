module

public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.CardinalInter
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.SetTheory.Cardinal.Cofinality.Club

import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Directed Supremum Closure, Normal Filters, the Club Filter, and Guessing Principles

This module develops the directed supremum closure `Order.dirSupClosure` on linear orders, diagonal
intersections `Set.diagInter`, regressive functions `Set.IsRegressiveOn`, normal and fine normal
filters (`Filter.IsNormal`, `Filter.IsFineNormal`), Fodor's pressing-down characterization of
normal ultrafilters, the club filter `Order.clubFilter` and stationary duality, and the guessing
principles $\Diamond_\alpha$ (`Order.HasDiamond`), $\Phi_\alpha$ (`Order.HasWeakDiamond`),
$\Psi_\alpha$ (`Order.HasVeryWeakDiamond`), and $\clubsuit_\alpha$ (`Order.HasClubPrinciple`) with
the Devlin–Shelah continuum jump.

Existence of `[Nontrivial]` linear orders satisfying `Order.HasDiamond`, `Order.HasWeakDiamond`,
`Order.HasVeryWeakDiamond`, or `Order.HasClubPrinciple` on $\omega_1$ is independent of ZFC:
$\Psi_\alpha$ forces $2^\theta < 2^{\#\alpha}$ for every $\theta < \#\alpha$
(`Order.HasVeryWeakDiamond.two_power_lt_two_power_of_lt`), failing on $\omega_1$ under
$2^{\aleph_0} = 2^{\aleph_1}$ (`Order.not_hasVeryWeakDiamond_aleph_one_of_two_power_eq`), while
$\clubsuit_\alpha$ follows from $\Diamond_\alpha$ on well-founded linear orders of uncountable
cofinality (`Order.HasDiamond.hasClubPrinciple`) and requires uncountable cofinality
(`Order.HasClubPrinciple.aleph0_lt_cof`), failing on `[OrderTop α]`, `ℕ`, `Bool ×ₗ ℕ`, and
`WithTop ℕ`.

## Main declarations

- `Order.dirSupClosure`: directed supremum closure of $A \subseteq \alpha$.
- `Set.diagInter`, `Set.IsRegressiveOn`: diagonal intersections and regressive maps.
- `Filter.IsNormal`, `Filter.IsFineNormal`: normal and fine normal filters, with
  `Filter.IsFineNormal.cardinalInterFilter` and `Ultrafilter.isNormal_iff`.
- `Order.clubFilter`: the club filter on a well-founded linear order with
  $\mathrm{cof}(\alpha) \ne \aleph_0$, with `Order.cardinalInterFilter_clubFilter`,
  `Order.isStationary_iff_compl_notMem_clubFilter`, and `Order.isFineNormal_clubFilter`.
- `Order.resIio`, `Order.IsLimitElement`, `Order.HasDiamond`, `Order.HasWeakDiamond`,
  `Order.HasVeryWeakDiamond`, `Order.HasClubPrinciple`: guessing principles and continuum jump.
-/

@[expose] public section

open Cardinal Ordinal

namespace Order

section DirSupClosure

variable {α : Type*} [LinearOrder α]

/-- The directed supremum closure of `A ⊆ α` in a linearly ordered type `α`, consisting of all
elements `x : α` that are the least upper bound of some nonempty subset `s ⊆ A`. -/
def dirSupClosure (A : Set α) : Set α := {x : α | ∃ s ⊆ A, s.Nonempty ∧ IsLUB s x}

/-- Unfolding equation for `Order.dirSupClosure`. -/
theorem dirSupClosure_def (A : Set α) :
    dirSupClosure A = {x : α | ∃ s ⊆ A, s.Nonempty ∧ IsLUB s x} := rfl

/-- Membership characterization of `Order.dirSupClosure`. -/
@[simp, grind =]
theorem mem_dirSupClosure_iff {A : Set α} {x : α} :
    x ∈ dirSupClosure A ↔ ∃ s ⊆ A, s.Nonempty ∧ IsLUB s x := Iff.rfl

/-- Every subset `A ⊆ α` is contained in `Order.dirSupClosure A`. -/
theorem subset_dirSupClosure (A : Set α) : A ⊆ dirSupClosure A :=
  fun x hx ↦ ⟨{x}, Set.singleton_subset_iff.mpr hx, Set.singleton_nonempty x, isLUB_singleton⟩

/-- The directed supremum closure of the empty set is empty. -/
@[simp, grind =]
theorem dirSupClosure_empty : dirSupClosure (∅ : Set α) = ∅ := by
  ext x
  simp only [mem_dirSupClosure_iff, Set.subset_empty_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, rfl, hsne, _⟩
  exact Set.not_nonempty_empty hsne

/-- The directed supremum closure of `Set.univ` is `Set.univ`. -/
@[simp, grind =]
theorem dirSupClosure_univ : dirSupClosure (Set.univ : Set α) = Set.univ :=
  Set.univ_subset_iff.mp (subset_dirSupClosure Set.univ)

/-- The directed supremum closure of any singleton `{a}` is `{a}`. -/
@[simp, grind =]
theorem dirSupClosure_singleton (a : α) : dirSupClosure ({a} : Set α) = {a} := by
  refine Set.Subset.antisymm ?_ (subset_dirSupClosure {a})
  rintro x ⟨s, hs, ⟨y, hys⟩, hslub⟩
  have hya : y = a := hs hys
  subst hya
  exact Set.mem_singleton_iff.mpr (le_antisymm (hslub.2 fun z hz ↦ (hs hz).le) (hslub.1 hys))

/-- Monotonicity of `Order.dirSupClosure`. -/
@[gcongr]
theorem dirSupClosure_mono {A B : Set α} (hAB : A ⊆ B) : dirSupClosure A ⊆ dirSupClosure B :=
  fun _ ⟨s, hsA, hsne, hslub⟩ ↦ ⟨s, hsA.trans hAB, hsne, hslub⟩

/-- `Order.dirSupClosure A` is closed under directed suprema. -/
theorem dirSupClosed_dirSupClosure (A : Set α) : DirSupClosed (dirSupClosure A) := by
  rw [dirSupClosed_iff_of_linearOrder]
  intro t ht htne x hxlub
  let S : Set α := {a : α | a ∈ A ∧ ∃ y ∈ t, a ≤ y}
  have hSne : S.Nonempty := by
    obtain ⟨y₀, hy₀⟩ := htne
    obtain ⟨s₀, hs₀A, ⟨a₀, ha₀⟩, hs₀lub⟩ := ht hy₀
    exact ⟨a₀, hs₀A ha₀, y₀, hy₀, hs₀lub.1 ha₀⟩
  refine ⟨S, fun _ ha ↦ ha.1, hSne,
    ⟨fun a ⟨_, y, hyt, hay⟩ ↦ hay.trans (hxlub.1 hyt), fun u hu ↦ hxlub.2 fun y hyt ↦ ?_⟩⟩
  obtain ⟨sy, hsyA, _, hsylub⟩ := ht hyt
  exact hsylub.2 fun a ha ↦ hu ⟨hsyA ha, y, hyt, hsylub.1 ha⟩

/-- Minimality of `Order.dirSupClosure` among subsets closed under directed suprema. -/
theorem dirSupClosure_subset_of_dirSupClosed {A C : Set α} (hAC : A ⊆ C) (hC : DirSupClosed C) :
    dirSupClosure A ⊆ C :=
  fun _ ⟨s, hsA, hsne, hslub⟩ ↦ hC (hsA.trans hAC) hsne (.of_linearOrder s) hslub

/-- A subset `C ⊆ α` closed under directed suprema equals its directed supremum closure. -/
theorem _root_.DirSupClosed.dirSupClosure_eq {C : Set α} (hC : DirSupClosed C) :
    dirSupClosure C = C :=
  Set.Subset.antisymm (dirSupClosure_subset_of_dirSupClosed Set.Subset.rfl hC)
    (subset_dirSupClosure C)

/-- `Order.dirSupClosure C = C` if and only if `C` is closed under directed suprema. -/
theorem dirSupClosure_eq_self_iff {C : Set α} : dirSupClosure C = C ↔ DirSupClosed C :=
  ⟨fun h ↦ h ▸ dirSupClosed_dirSupClosure C, DirSupClosed.dirSupClosure_eq⟩

/-- Idempotence of `Order.dirSupClosure`. -/
@[simp, grind =]
theorem dirSupClosure_idem (A : Set α) : dirSupClosure (dirSupClosure A) = dirSupClosure A :=
  (dirSupClosed_dirSupClosure A).dirSupClosure_eq

/-- If `A ⊆ α` is cofinal in `α`, then `Order.dirSupClosure A` is a club subset of `α`. -/
theorem _root_.IsCofinal.isClub_dirSupClosure {A : Set α} (hA : IsCofinal A) :
    IsClub (dirSupClosure A) :=
  ⟨dirSupClosed_dirSupClosure A, hA.mono (subset_dirSupClosure A)⟩

/-- Every club subset `C` containing `A` contains `Order.dirSupClosure A`. -/
theorem dirSupClosure_subset_of_isClub {A C : Set α} (hAC : A ⊆ C) (hC : IsClub C) :
    dirSupClosure A ⊆ C :=
  dirSupClosure_subset_of_dirSupClosed hAC hC.dirSupClosed

/-- For cofinal `A ⊆ α`, `Order.dirSupClosure A` is the smallest club subset containing `A`. -/
theorem _root_.IsCofinal.isLeast_isClub_dirSupClosure {A : Set α} (hA : IsCofinal A) :
    IsLeast {C : Set α | A ⊆ C ∧ IsClub C} (dirSupClosure A) :=
  ⟨⟨subset_dirSupClosure A, hA.isClub_dirSupClosure⟩,
    fun _ ⟨hAC, hC⟩ ↦ dirSupClosure_subset_of_isClub hAC hC⟩

end DirSupClosure

end Order

namespace Set

section DiagInterLT

variable {α : Type*} [LT α]

/-- Diagonal intersection $\triangle_{b < a} f(b) = \{a \in \alpha \mid \forall b < a,\;
a \in f(b)\}$ on a type equipped with `<`. -/
def diagInter (f : α → Set α) : Set α := {a : α | ∀ b < a, a ∈ f b}

/-- Unfolding equation for `Set.diagInter`. -/
theorem diagInter_def (f : α → Set α) : diagInter f = {a : α | ∀ b < a, a ∈ f b} := rfl

/-- Membership characterization of `Set.diagInter`. -/
@[simp, grind =]
theorem mem_diagInter_iff {f : α → Set α} {a : α} : a ∈ diagInter f ↔ ∀ b < a, a ∈ f b := Iff.rfl

/-- Pointwise monotonicity of `Set.diagInter`. -/
@[gcongr]
theorem diagInter_mono {f g : α → Set α} (h : ∀ b, f b ⊆ g b) : diagInter f ⊆ diagInter g :=
  fun _ ha b hba ↦ h b (ha b hba)

/-- The diagonal intersection of the constant `Set.univ` family is `Set.univ`. -/
@[simp, grind =]
theorem diagInter_univ : diagInter (fun _ : α ↦ (Set.univ : Set α)) = Set.univ :=
  eq_univ_of_forall fun _ _ _ ↦ trivial

/-- The indexed intersection `⋂ b, f b` is contained in `Set.diagInter f`. -/
theorem iInter_subset_diagInter (f : α → Set α) : (⋂ b, f b) ⊆ diagInter f :=
  fun _ ha b _ ↦ mem_iInter.mp ha b

/-- Diagonal intersection commutes with pointwise binary intersections. -/
theorem diagInter_inter (f g : α → Set α) :
    diagInter (fun b ↦ f b ∩ g b) = diagInter f ∩ diagInter g := by
  ext a
  simp only [mem_diagInter_iff, mem_inter_iff, forall_and]

/-- A map `g : α → α` is regressive on `S ⊆ α` if `g x < x` for every `x ∈ S`. -/
def IsRegressiveOn (g : α → α) (S : Set α) : Prop := ∀ x ∈ S, g x < x

/-- Unfolding equation for `Set.IsRegressiveOn`. -/
theorem isRegressiveOn_def (g : α → α) (S : Set α) :
    IsRegressiveOn g S = (∀ x ∈ S, g x < x) := rfl

/-- Characterization of `Set.IsRegressiveOn`. -/
@[simp, grind =]
theorem isRegressiveOn_iff {g : α → α} {S : Set α} :
    IsRegressiveOn g S ↔ ∀ x ∈ S, g x < x := Iff.rfl

/-- Anti-monotonicity of `Set.IsRegressiveOn` in the domain subset. -/
theorem IsRegressiveOn.mono {g : α → α} {S₁ S₂ : Set α} (hg : IsRegressiveOn g S₂)
    (hS : S₁ ⊆ S₂) : IsRegressiveOn g S₁ :=
  fun x hx ↦ hg x (hS hx)

end DiagInterLT

/-- Concrete `[Nontrivial]` positive witness: `Nat.pred` is regressive on `Set.Ioi (0 : ℕ)`. -/
theorem isRegressiveOn_pred_Ioi_zero : IsRegressiveOn Nat.pred (Set.Ioi (0 : ℕ)) :=
  fun _ hn ↦ Nat.pred_lt (Nat.ne_of_gt hn)

/-- Concrete `[Nontrivial]` negative witness: `id` is not regressive on `Set.univ` in `ℕ`. -/
theorem not_isRegressiveOn_id_univ_nat : ¬ IsRegressiveOn id (Set.univ : Set ℕ) :=
  fun h ↦ lt_irrefl 0 (h 0 (mem_univ 0))

end Set

namespace Filter

section NormalLT

variable {α : Type*} [LT α]

/-- A filter `F` on `(α, <)` is normal if `F` is proper (`F.NeBot`) and closed under diagonal
intersections (`Set.diagInter f ∈ F` whenever `f b ∈ F` for all `b : α`). -/
def IsNormal (F : Filter α) : Prop :=
  F.NeBot ∧ ∀ f : α → Set α, (∀ b, f b ∈ F) → Set.diagInter f ∈ F

/-- Unfolding equation for `Filter.IsNormal`. -/
theorem isNormal_def (F : Filter α) :
    F.IsNormal = (F.NeBot ∧ ∀ f : α → Set α, (∀ b, f b ∈ F) → Set.diagInter f ∈ F) := rfl

/-- Characterization of `Filter.IsNormal`. -/
@[simp, grind =]
theorem isNormal_iff {F : Filter α} :
    F.IsNormal ↔ F.NeBot ∧ ∀ f : α → Set α, (∀ b, f b ∈ F) → Set.diagInter f ∈ F := Iff.rfl

/-- Every normal filter on `(α, <)` is proper (`Filter.NeBot`). -/
theorem IsNormal.neBot {F : Filter α} (hF : F.IsNormal) : F.NeBot := hF.1

/-- Every normal filter is closed under diagonal intersections `Set.diagInter`. -/
theorem IsNormal.diagInter_mem {F : Filter α} (hF : F.IsNormal) {f : α → Set α}
    (hf : ∀ b, f b ∈ F) : Set.diagInter f ∈ F := hF.2 f hf

/-- Forward direction of Fodor's pressing-down theorem for ultrafilters. -/
theorem _root_.Ultrafilter.exists_mem_of_isNormal {U : Ultrafilter α}
    (hU : Filter.IsNormal (U : Filter α)) {S : Set α} (hS : S ∈ U) {g : α → α}
    (hg : Set.IsRegressiveOn g S) : ∃ y : α, {x ∈ S | g x = y} ∈ U := by
  by_contra! hall
  have hinter : S ∩ Set.diagInter (fun y ↦ {x ∈ S | g x = y}ᶜ) ∈ (U : Filter α) :=
    inter_mem hS (hU.diagInter_mem fun y ↦ Ultrafilter.compl_mem_iff_notMem.mpr (hall y))
  obtain ⟨x, hxS, hxdiag⟩ := U.nonempty_of_mem hinter
  exact hxdiag (g x) (hg x hxS) ⟨hxS, rfl⟩

/-- Fodor's pressing-down characterization of normal ultrafilters on `(α, <)`. -/
theorem _root_.Ultrafilter.isNormal_iff (U : Ultrafilter α) :
    Filter.IsNormal (U : Filter α) ↔
      ∀ S ∈ U, ∀ g : α → α, Set.IsRegressiveOn g S → ∃ y : α, {x ∈ S | g x = y} ∈ U := by
  refine ⟨fun hU _ hS _ hg ↦ U.exists_mem_of_isNormal hU hS hg, fun hreg ↦ ⟨U.neBot, fun f hf ↦ ?_⟩⟩
  by_contra hnot
  have hS : (Set.diagInter f)ᶜ ∈ U := Ultrafilter.compl_mem_iff_notMem.mpr hnot
  have hex : ∀ x ∈ (Set.diagInter f)ᶜ, ∃ y, y < x ∧ x ∉ f y := fun x hx ↦ by
    rw [Set.mem_compl_iff, Set.mem_diagInter_iff] at hx; push Not at hx; exact hx
  classical
  let g : α → α := fun x ↦ if hx : x ∈ (Set.diagInter f)ᶜ then (hex x hx).choose else x
  have hg : Set.IsRegressiveOn g (Set.diagInter f)ᶜ := fun x hx ↦ by
    simpa only [g, hx, ↓reduceDIte] using (hex x hx).choose_spec.1
  obtain ⟨y, hy_mem⟩ := hreg (Set.diagInter f)ᶜ hS g hg
  obtain ⟨x, ⟨hxS, rfl⟩, hxfy⟩ := U.nonempty_of_mem (inter_mem hy_mem (hf y))
  exact (by simpa only [g, hxS, ↓reduceDIte] using (hex x hxS).choose_spec.2 : x ∉ f (g x)) hxfy

/-- Every principal ultrafilter `pure a` on `(α, <)` is normal. -/
theorem isNormal_pure (a : α) : (pure a : Filter α).IsNormal :=
  ⟨pure_neBot, fun _ hf _ _ ↦ hf _⟩

end NormalLT

/-- Concrete `[Nontrivial]` negative witness: `Filter.atTop` on `ℕ` is not normal. -/
theorem not_isNormal_atTop_nat : ¬ (Filter.atTop : Filter ℕ).IsNormal := by
  intro h
  obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.mp
    (h.diagInter_mem fun b : ℕ ↦ Filter.mem_atTop (b + 2))
  have hbad : N + 2 ≤ N + 1 :=
    Set.mem_diagInter_iff.mp (hN (N + 1) (Nat.le_succ N)) N (Nat.lt_succ_self N)
  omega

section FineNormalPreorder

variable {α β : Type*} [Preorder α] [Preorder β]

private lemma map_symm_map_orderIso (e : α ≃o β) (F : Filter α) :
    Filter.map e.symm (Filter.map e F) = F := by
  have hcomp : (e.symm : β → α) ∘ e = id := funext e.symm_apply_apply
  rw [Filter.map_map, hcomp, Filter.map_id]

/-- Pushforward of a normal filter along an order isomorphism `e : α ≃o β` is normal. -/
theorem IsNormal.map_orderIso {F : Filter α} (hF : F.IsNormal) (e : α ≃o β) :
    (Filter.map e F).IsNormal := by
  have : F.NeBot := hF.neBot
  refine ⟨Filter.map_neBot, fun g hg ↦ Filter.mem_map.mpr (Filter.mem_of_superset
    (hF.diagInter_mem fun a ↦ Filter.mem_map.mp (hg (e a))) fun x hx b hb ↦ ?_)⟩
  have hbx : e.symm b < x := by rwa [← e.lt_iff_lt, e.apply_symm_apply]
  simpa only [Set.mem_preimage, e.apply_symm_apply] using Set.mem_diagInter_iff.mp hx (e.symm b) hbx

/-- Order-isomorphism invariance of `Filter.IsNormal` under `Filter.map`. -/
theorem _root_.OrderIso.isNormal_map_iff (e : α ≃o β) {F : Filter α} :
    (Filter.map e F).IsNormal ↔ F.IsNormal :=
  ⟨fun h ↦ map_symm_map_orderIso e F ▸ h.map_orderIso e.symm, fun h ↦ h.map_orderIso e⟩

/-- In a preorder, a normal filter containing `Set.Ioi z` is closed under `⋂ b < z, f b`. -/
theorem IsNormal.biInter_Iio_mem {F : Filter α} (hF : F.IsNormal) {z : α} (hz : Set.Ioi z ∈ F)
    {f : α → Set α} (hf : ∀ b < z, f b ∈ F) : (⋂ b < z, f b) ∈ F := by
  classical
  let g : α → Set α := fun b ↦ if b < z then f b else Set.univ
  have hg : ∀ b, g b ∈ F := fun b ↦ by
    dsimp only [g]; split_ifs with hbz; exacts [hf b hbz, univ_mem]
  refine mem_of_superset (inter_mem hz (hF.diagInter_mem hg)) fun x ⟨hxz, hxdiag⟩ ↦
    Set.mem_iInter₂.mpr fun b hbz ↦ ?_
  simpa only [g, hbz, ↓reduceIte] using hxdiag b (hbz.trans hxz)

/-- A filter `F` on a preorder `α` is a fine normal filter if `F` is normal and contains every
terminal ray `Set.Ici a = {x : α | a ≤ x}`. -/
def IsFineNormal (F : Filter α) : Prop := F.IsNormal ∧ ∀ a : α, Set.Ici a ∈ F

/-- Unfolding equation for `Filter.IsFineNormal`. -/
theorem isFineNormal_def (F : Filter α) :
    F.IsFineNormal = (F.IsNormal ∧ ∀ a : α, Set.Ici a ∈ F) := rfl

/-- Characterization of `Filter.IsFineNormal`. -/
@[simp, grind =]
theorem isFineNormal_iff {F : Filter α} :
    F.IsFineNormal ↔ F.IsNormal ∧ ∀ a : α, Set.Ici a ∈ F := Iff.rfl

/-- Every fine normal filter on a preorder is normal. -/
theorem IsFineNormal.isNormal {F : Filter α} (hF : F.IsFineNormal) : F.IsNormal := hF.1

/-- Every fine normal filter on a preorder is proper (`Filter.NeBot`). -/
theorem IsFineNormal.neBot {F : Filter α} (hF : F.IsFineNormal) : F.NeBot := hF.1.neBot

/-- Every fine normal filter on a preorder contains every terminal ray `Set.Ici a`. -/
theorem IsFineNormal.Ici_mem {F : Filter α} (hF : F.IsFineNormal) (a : α) : Set.Ici a ∈ F := hF.2 a

/-- Every fine normal filter on a preorder is closed under diagonal intersections. -/
theorem IsFineNormal.diagInter_mem {F : Filter α} (hF : F.IsFineNormal) {f : α → Set α}
    (hf : ∀ b, f b ∈ F) : Set.diagInter f ∈ F := hF.1.diagInter_mem hf

/-- Pushforward of a fine normal filter along an order isomorphism `e : α ≃o β` is fine normal. -/
theorem IsFineNormal.map_orderIso {F : Filter α} (hF : F.IsFineNormal) (e : α ≃o β) :
    (Filter.map e F).IsFineNormal := by
  refine ⟨hF.isNormal.map_orderIso e, fun b ↦
    Filter.mem_map.mpr (Filter.mem_of_superset (hF.Ici_mem (e.symm b)) fun x hx ↦ ?_)⟩
  simpa only [Set.mem_preimage, Set.mem_Ici, ← e.le_iff_le, e.apply_symm_apply] using hx

/-- Order-isomorphism invariance of `Filter.IsFineNormal` under `Filter.map`. -/
theorem _root_.OrderIso.isFineNormal_map_iff (e : α ≃o β) {F : Filter α} :
    (Filter.map e F).IsFineNormal ↔ F.IsFineNormal :=
  ⟨fun h ↦ map_symm_map_orderIso e F ▸ h.map_orderIso e.symm, fun h ↦ h.map_orderIso e⟩

/-- On any preorder with a top element `⊤`, `pure ⊤` is a fine normal filter. -/
theorem isFineNormal_pure_top [OrderTop α] : (pure (⊤ : α) : Filter α).IsFineNormal :=
  ⟨isNormal_pure ⊤, fun _ ↦ le_top⟩

end FineNormalPreorder

section FineNormalLinearOrder

/-- On a linear order `α`, any normal filter containing every strict upper ray `Set.Ioi z` satisfies
`CardinalInterFilter F (Order.cof α)`. -/
theorem IsNormal.cardinalInterFilter_of_forall_Ioi_mem {α : Type*} [LinearOrder α] {F : Filter α}
    (hF : F.IsNormal) (hIoi : ∀ z : α, Set.Ioi z ∈ F) :
    CardinalInterFilter F (Order.cof α) where
  cardinal_sInter_mem 𝒮 h𝒮 hs := by
    obtain ⟨⟨g, hg_inj⟩⟩ :=
      (Cardinal.le_def 𝒮 α).mp (h𝒮.le.trans (Order.cof_le_cardinalMk α))
    obtain ⟨z, hz⟩ := not_isCofinal_iff.mp
      (fun hcof ↦ (Order.cof_le hcof).not_gt (mk_range_le.trans_lt h𝒮) : ¬ IsCofinal (Set.range g))
    classical
    let f : α → Set α := fun b ↦ if h : ∃ s : 𝒮, g s = b then (h.choose : Set α) else Set.univ
    have hf : ∀ b < z, f b ∈ F := fun b _ ↦ by
      dsimp only [f]; split_ifs with h; exacts [hs h.choose.1 h.choose.2, univ_mem]
    refine mem_of_superset (hF.biInter_Iio_mem (hIoi z) hf) fun x hx ↦
      Set.mem_sInter.mpr fun s hs𝒮 ↦ ?_
    let s₀ : 𝒮 := ⟨s, hs𝒮⟩
    have hxf : x ∈ f (g s₀) := Set.mem_iInter₂.mp hx (g s₀) (hz (g s₀) (Set.mem_range_self s₀))
    have hex : ∃ s' : 𝒮, g s' = g s₀ := ⟨s₀, rfl⟩
    simp only [f, hex, ↓reduceDIte] at hxf
    rwa [congr_arg Subtype.val (hg_inj hex.choose_spec)] at hxf

/-- On any linear order `α`, every fine normal filter `F` is `Order.cof α`-complete
(`CardinalInterFilter F (Order.cof α)`). -/
theorem IsFineNormal.cardinalInterFilter {α : Type*} [LinearOrder α] {F : Filter α}
    (hF : F.IsFineNormal) : CardinalInterFilter F (Order.cof α) := by
  by_cases htop : ∃ m : α, IsTop m
  · obtain ⟨m, hm⟩ := htop
    refine ⟨fun 𝒮 _ hs ↦ mem_of_superset (hF.Ici_mem m) fun x hx s hs𝒮 ↦ ?_⟩
    have hxm : x = m := le_antisymm (hm x) hx
    subst hxm
    by_contra hms
    have hempty : s ∩ Set.Ici x = ∅ := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun hys hyx ↦ hms (le_antisymm (hm y) hyx ▸ hys)
    exact hF.neBot.ne (empty_mem_iff_bot.mp (hempty ▸ inter_mem (hs s hs𝒮) (hF.Ici_mem x)))
  · refine hF.isNormal.cardinalInterFilter_of_forall_Ioi_mem fun z ↦ ?_
    push Not at htop
    have hz : ¬ IsTop z := htop z
    rw [IsTop] at hz; push Not at hz
    obtain ⟨w, hw⟩ := hz
    exact mem_of_superset (hF.Ici_mem w) fun x hx ↦ hw.trans_le hx

/-- Every fine normal filter on a linear order `α` is closed under intersections of `< Order.cof α`
sets. -/
theorem IsFineNormal.sInter_mem {α : Type*} [LinearOrder α] {F : Filter α} (hF : F.IsFineNormal)
    {𝒮 : Set (Set α)} (h𝒮 : #𝒮 < Order.cof α) (hmem : ∀ A ∈ 𝒮, A ∈ F) : ⋂₀ 𝒮 ∈ F :=
  hF.cardinalInterFilter.cardinal_sInter_mem 𝒮 h𝒮 hmem

/-- Every fine normal filter on a linear order `α` is closed under indexed intersections over index
types of cardinality `< Order.cof α`. -/
theorem IsFineNormal.iInter_mem.{u, v} {α : Type u} [LinearOrder α] {F : Filter α}
    (hF : F.IsFineNormal) {ι : Type v}
    (hι : Cardinal.lift.{u, v} #ι < Cardinal.lift.{v, u} (Order.cof α))
    {f : ι → Set α} (hf : ∀ i, f i ∈ F) : (⋂ i, f i) ∈ F := by
  rw [← Set.sInter_range]
  refine hF.sInter_mem (Cardinal.lift_lt.mp (mk_range_le_lift.trans_lt hι)) ?_
  rintro _ ⟨i, rfl⟩
  exact hf i

/-- Concrete `[Nontrivial]` positive witness: `pure ⊤` on `WithTop ℕ` is a fine normal filter. -/
theorem isFineNormal_pure_top_withTop_nat :
    (pure (⊤ : WithTop ℕ) : Filter (WithTop ℕ)).IsFineNormal :=
  isFineNormal_pure_top

/-- Concrete `[Nontrivial]` negative witness: `pure 0` on `ℕ` is not a fine normal filter. -/
theorem not_isFineNormal_pure_zero_nat : ¬ (pure (0 : ℕ) : Filter ℕ).IsFineNormal :=
  fun h ↦ Nat.not_succ_le_zero 0 (h.Ici_mem 1)

end FineNormalLinearOrder

end Filter

namespace Order

private lemma isClub_Ici_of_linearOrder {α : Type*} [LinearOrder α] (a : α) :
    IsClub (Set.Ici a) := ⟨DirSupClosed.Ici a, IsCofinal.Ici a⟩

section ClubFilter

variable {α : Type*} [LinearOrder α] [WellFoundedLT α]

variable (α) in
/-- The club filter on a well-founded linear order `α` with `Order.cof α ≠ ℵ₀`, consisting of all
subsets `S ⊆ α` containing a club subset `C ⊆ S`. -/
def clubFilter (hα : Order.cof α ≠ ℵ₀) : Filter α where
  sets := {S : Set α | ∃ C ⊆ S, IsClub C}
  univ_sets := ⟨Set.univ, Set.Subset.rfl, IsClub.univ⟩
  sets_of_superset := fun ⟨C, hCS, hC⟩ hST ↦ ⟨C, hCS.trans hST, hC⟩
  inter_sets := fun ⟨C₁, hC₁S, hC₁⟩ ⟨C₂, hC₂T, hC₂⟩ ↦
    ⟨C₁ ∩ C₂, Set.inter_subset_inter hC₁S hC₂T, hC₁.inter hα hC₂⟩

/-- Underlying set family of `Order.clubFilter α hα`. -/
theorem clubFilter_sets (hα : Order.cof α ≠ ℵ₀) :
    (clubFilter α hα).sets = {S : Set α | ∃ C ⊆ S, IsClub C} := rfl

/-- Membership characterization of `Order.clubFilter α hα`. -/
@[simp, grind =]
theorem mem_clubFilter_iff {hα : Order.cof α ≠ ℵ₀} {S : Set α} :
    S ∈ clubFilter α hα ↔ ∃ C ⊆ S, IsClub C := Iff.rfl

/-- Every club subset `C ⊆ α` belongs to `Order.clubFilter α hα`. -/
theorem _root_.IsClub.mem_clubFilter {hα : Order.cof α ≠ ℵ₀} {C : Set α} (hC : IsClub C) :
    C ∈ clubFilter α hα := ⟨C, Set.Subset.rfl, hC⟩

/-- Every terminal ray `Set.Ici a = [a, ∞)` belongs to `Order.clubFilter α hα`. -/
theorem Ici_mem_clubFilter (hα : Order.cof α ≠ ℵ₀) (a : α) : Set.Ici a ∈ clubFilter α hα :=
  (isClub_Ici_of_linearOrder a).mem_clubFilter

/-- `Order.clubFilter α hα` equals the filter generated by the club subsets of `α`. -/
theorem clubFilter_eq_generate (hα : Order.cof α ≠ ℵ₀) :
    clubFilter α hα = Filter.generate {C : Set α | IsClub C} := by
  refine le_antisymm (fun S hS ↦ ?_)
    (fun _ ⟨_, hCS, hC⟩ ↦ Filter.mem_of_superset (Filter.mem_generate_of_mem hC) hCS)
  induction hS with
  | basic h => exact h.mem_clubFilter
  | univ => exact Filter.univ_mem
  | superset _ hST ih => exact Filter.mem_of_superset ih hST
  | inter _ _ ih₁ ih₂ => exact Filter.inter_mem ih₁ ih₂

/-- On a nonempty well-founded linear order `α` with `Order.cof α ≠ ℵ₀`, `Order.clubFilter α hα` is
proper (`Filter.NeBot`). -/
theorem clubFilter_neBot [Nonempty α] (hα : Order.cof α ≠ ℵ₀) : (clubFilter α hα).NeBot := by
  refine ⟨fun hbot ↦ ?_⟩
  obtain ⟨C, hCempty, hC⟩ := Filter.empty_mem_iff_bot.mpr hbot
  exact Set.not_nonempty_empty (hC.nonempty.mono hCempty)

/-- `Order.clubFilter α hα` is closed under intersections of families of size `< Order.cof α`. -/
theorem sInter_mem_clubFilter (hα : Order.cof α ≠ ℵ₀) {𝒮 : Set (Set α)} (h𝒮 : #𝒮 < Order.cof α)
    (hmem : ∀ A ∈ 𝒮, A ∈ clubFilter α hα) : ⋂₀ 𝒮 ∈ clubFilter α hα := by
  choose f hf_sub hf_club using fun A (hA : A ∈ 𝒮) ↦ hmem A hA
  let t : Set (Set α) := Set.range fun p : 𝒮 ↦ f p.1 p.2
  have ht_club : ∀ C ∈ t, IsClub C := by rintro _ ⟨⟨A, hA⟩, rfl⟩; exact hf_club A hA
  exact ⟨⋂₀ t, fun x hx A hA ↦ hf_sub A hA (hx (f A hA) ⟨⟨A, hA⟩, rfl⟩),
    IsClub.sInter hα (mk_range_le.trans_lt h𝒮) ht_club⟩

/-- `Order.clubFilter α hα` satisfies `CardinalInterFilter` for `Order.cof α`. -/
theorem cardinalInterFilter_clubFilter (hα : Order.cof α ≠ ℵ₀) :
    CardinalInterFilter (clubFilter α hα) (Order.cof α) :=
  ⟨fun _ h𝒮 hmem ↦ sInter_mem_clubFilter hα h𝒮 hmem⟩

/-- Stationary duality: `S ⊆ α` is stationary in `α` iff `Sᶜ ∉ Order.clubFilter α hα`. -/
theorem isStationary_iff_compl_notMem_clubFilter (hα : Order.cof α ≠ ℵ₀) {S : Set α} :
    IsStationary S ↔ Sᶜ ∉ clubFilter α hα := by
  rw [IsStationary, mem_clubFilter_iff]; push Not
  refine forall_congr' fun C ↦ ?_
  rw [Set.subset_compl_iff_disjoint_left, Set.disjoint_iff_inter_eq_empty]
  exact ⟨fun h hSC hC ↦ Set.nonempty_iff_ne_empty.mp (h hC) hSC,
    fun h hC ↦ Set.nonempty_iff_ne_empty.mpr fun hSC ↦ h hSC hC⟩

/-- On a well-founded regular cardinal order with `Order.cof α ≠ ℵ₀`, clubs are closed under
`Set.diagInter`. -/
theorem _root_.IsClub.diagInter [IsRegularCardinalOrder α] (hα : Order.cof α ≠ ℵ₀)
    {f : α → Set α} (hf : ∀ b, IsClub (f b)) : IsClub (Set.diagInter f) :=
  IsClub.diag hα hf

/-- On a well-founded regular cardinal order with `Order.cof α ≠ ℵ₀`, `Order.clubFilter α hα` is
closed under `Set.diagInter`. -/
theorem diagInter_mem_clubFilter [IsRegularCardinalOrder α] (hα : Order.cof α ≠ ℵ₀)
    {f : α → Set α} (hf : ∀ b, f b ∈ clubFilter α hα) : Set.diagInter f ∈ clubFilter α hα := by
  choose C hCf hC using hf
  exact ⟨Set.diagInter C, Set.diagInter_mono hCf, IsClub.diagInter hα hC⟩

/-- On a nonempty well-founded regular cardinal order with `Order.cof α ≠ ℵ₀`,
`Order.clubFilter α hα` is a normal filter. -/
theorem isNormal_clubFilter [Nonempty α] [IsRegularCardinalOrder α] (hα : Order.cof α ≠ ℵ₀) :
    (clubFilter α hα).IsNormal :=
  ⟨clubFilter_neBot hα, fun _ hf ↦ diagInter_mem_clubFilter hα hf⟩

/-- On a nonempty well-founded regular cardinal order with `Order.cof α ≠ ℵ₀`,
`Order.clubFilter α hα` is a fine normal filter. -/
theorem isFineNormal_clubFilter [Nonempty α] [IsRegularCardinalOrder α] (hα : Order.cof α ≠ ℵ₀) :
    (clubFilter α hα).IsFineNormal :=
  ⟨isNormal_clubFilter hα, Ici_mem_clubFilter hα⟩

end ClubFilter

private lemma isRegularCardinalOrder_aleph_one_ord_toType.{u} :
    IsRegularCardinalOrder (ℵ₁ : Cardinal.{u}).ord.ToType :=
  ⟨by rw [Ordinal.type_toType, ← Ordinal.cof_type (ℵ₁ : Cardinal.{u}).ord.ToType,
    Ordinal.type_toType, isRegular_aleph_one.cof_ord]⟩

/-- The cofinality of `(ℵ₁ : Cardinal.{u}).ord.ToType` is distinct from `ℵ₀`. -/
theorem cof_aleph_one_ord_toType_ne_aleph0.{u} :
    Order.cof (ℵ₁ : Cardinal.{u}).ord.ToType ≠ ℵ₀ := by
  have := isRegularCardinalOrder_aleph_one_ord_toType.{u}
  rw [Order.cof_eq_cardinalMk, mk_ord_toType]
  exact aleph0_lt_aleph_one.ne'

/-- Concrete uncountable regular cardinal witness: `Order.clubFilter` on
`(ℵ₁ : Cardinal.{u}).ord.ToType` is a fine normal filter. -/
theorem isFineNormal_clubFilter_aleph_one.{u} :
    (clubFilter (ℵ₁ : Cardinal.{u}).ord.ToType
      cof_aleph_one_ord_toType_ne_aleph0).IsFineNormal := by
  have := isRegularCardinalOrder_aleph_one_ord_toType.{u}
  have : Nonempty (ℵ₁ : Cardinal.{u}).ord.ToType :=
    Cardinal.mk_ne_zero_iff.mp
      ((mk_ord_toType (ℵ₁ : Cardinal.{u})).symm ▸ (aleph0_pos.trans aleph0_lt_aleph_one).ne')
  exact isFineNormal_clubFilter cof_aleph_one_ord_toType_ne_aleph0

section ResIioAndLimitPreorder

variable {α β : Type*} [Preorder α]

/-- Restriction of `f : α → β` to the strict initial segment `Set.Iio a = {x : α | x < a}`. -/
def resIio (f : α → β) (a : α) : Set.Iio a → β := fun x ↦ f x.1

/-- Unfolding equation for `Order.resIio`. -/
theorem resIio_def (f : α → β) (a : α) : resIio f a = fun x ↦ f x.1 := rfl

/-- Evaluation of `Order.resIio` on an element `x : Set.Iio a`. -/
@[simp, grind =]
theorem resIio_apply (f : α → β) (a : α) (x : Set.Iio a) : resIio f a x = f x.1 := rfl

/-- An element `a` of a preorder `α` is a limit element if `Set.Iio a` is nonempty and has no
greatest element (`∀ x < a, ∃ y, x < y ∧ y < a`). -/
def IsLimitElement (a : α) : Prop := (∃ x, x < a) ∧ ∀ x < a, ∃ y, x < y ∧ y < a

/-- Unfolding equation for `Order.IsLimitElement`. -/
theorem isLimitElement_def (a : α) :
    IsLimitElement a = ((∃ x, x < a) ∧ ∀ x < a, ∃ y, x < y ∧ y < a) := rfl

/-- Characterization of `Order.IsLimitElement`. -/
@[simp, grind =]
theorem isLimitElement_iff {a : α} :
    IsLimitElement a ↔ (∃ x, x < a) ∧ ∀ x < a, ∃ y, x < y ∧ y < a := Iff.rfl

private lemma _root_.OrderIso.isLimitElement_apply [Preorder β] (e : α ≃o β) {a : α}
    (ha : IsLimitElement a) : IsLimitElement (e a) := by
  obtain ⟨⟨x₀, hx₀⟩, hdens⟩ := ha
  refine ⟨⟨e x₀, e.lt_iff_lt.mpr hx₀⟩, fun b hb ↦ ?_⟩
  have hba : e.symm b < a := by rwa [← e.lt_iff_lt, e.apply_symm_apply]
  obtain ⟨y, hby, hya⟩ := hdens (e.symm b) hba
  exact ⟨e y, by rwa [← e.apply_symm_apply b, e.lt_iff_lt], e.lt_iff_lt.mpr hya⟩

/-- Order-isomorphism invariance of `Order.IsLimitElement`. -/
theorem _root_.OrderIso.isLimitElement_iff [Preorder β] (e : α ≃o β) {a : α} :
    IsLimitElement (e a) ↔ IsLimitElement a :=
  ⟨fun h ↦ by simpa only [e.symm_apply_apply] using e.symm.isLimitElement_apply h,
    e.isLimitElement_apply⟩

end ResIioAndLimitPreorder

/-- Concrete `[Nontrivial]` positive witness: `⊤` in `WithTop ℕ` is a limit element. -/
theorem isLimitElement_top_withTop_nat : IsLimitElement (⊤ : WithTop ℕ) := by
  refine ⟨⟨((0 : ℕ) : WithTop ℕ), WithTop.coe_lt_top 0⟩, fun x hx ↦ ?_⟩
  obtain ⟨n, rfl⟩ := WithTop.ne_top_iff_exists.mp hx.ne
  exact ⟨((n + 1 : ℕ) : WithTop ℕ), WithTop.coe_lt_coe.mpr (Nat.lt_succ_self n),
    WithTop.coe_lt_top (n + 1)⟩

/-- Concrete `[Nontrivial]` negative witness: no natural number in `ℕ` is a limit element. -/
theorem not_isLimitElement_nat (n : ℕ) : ¬ IsLimitElement n := by
  rcases n with _ | m
  · rintro ⟨⟨x, hx⟩, _⟩; exact Nat.not_lt_zero x hx
  · rintro ⟨_, h⟩; obtain ⟨_, _, _⟩ := h m (Nat.lt_succ_self m); omega

section GuessingLinearOrder

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- On a linear order, `Order.IsLimitElement a` is equivalent to `Order.IsSuccLimit a`. -/
theorem isLimitElement_iff_isSuccLimit {a : α} : IsLimitElement a ↔ IsSuccLimit a := by
  refine ⟨fun ⟨⟨x₀, hx₀⟩, hdens⟩ ↦ ⟨fun hmin ↦ hx₀.not_ge (hmin hx₀.le), fun b hb ↦ ?_⟩,
    fun ha ↦ ⟨?_, fun x hx ↦ ?_⟩⟩
  · obtain ⟨y, hby, hya⟩ := hdens b hb.1; exact hb.2 hby hya
  · by_contra! hle; exact ha.not_isMin fun b _ ↦ hle b
  · by_contra! hcov; exact ha.isSuccPrelimit x ⟨hx, fun y hxy hya ↦ (hcov y hxy).not_gt hya⟩

variable (α) in
/-- Jensen's diamond principle $\Diamond_\alpha$ on a linear order `α`: there exists
`S : (a : α) → Set (Set.Iio a)` guessing `Subtype.val ⁻¹' A` stationarily often for all `A`. -/
def HasDiamond : Prop :=
  ∃ S : (a : α) → Set (Set.Iio a), ∀ A : Set α, IsStationary {a : α | Subtype.val ⁻¹' A = S a}

variable (α) in
/-- Unfolding equation for `Order.HasDiamond`. -/
theorem hasDiamond_def : HasDiamond α = (∃ S : (a : α) → Set (Set.Iio a),
    ∀ A : Set α, IsStationary {a : α | Subtype.val ⁻¹' A = S a}) := rfl

/-- Characterization of `Order.HasDiamond`. -/
@[simp, grind =]
theorem hasDiamond_iff : HasDiamond α ↔ ∃ S : (a : α) → Set (Set.Iio a),
    ∀ A : Set α, IsStationary {a : α | Subtype.val ⁻¹' A = S a} := Iff.rfl

variable (α) in
/-- Devlin–Shelah weak diamond $\Phi_\alpha$ on a linear order `α`: every local coloring family
`F` admits `g : α → Bool` guessing `F a (resIio f a)` stationarily often for all `f`. -/
def HasWeakDiamond : Prop :=
  ∀ F : (a : α) → (Set.Iio a → Bool) → Bool,
    ∃ g : α → Bool, ∀ f : α → Bool, IsStationary {a : α | F a (resIio f a) = g a}

variable (α) in
/-- Unfolding equation for `Order.HasWeakDiamond`. -/
theorem hasWeakDiamond_def : HasWeakDiamond α = (∀ F : (a : α) → (Set.Iio a → Bool) → Bool,
    ∃ g : α → Bool, ∀ f : α → Bool, IsStationary {a : α | F a (resIio f a) = g a}) := rfl

/-- Characterization of `Order.HasWeakDiamond`. -/
@[simp, grind =]
theorem hasWeakDiamond_iff : HasWeakDiamond α ↔ ∀ F : (a : α) → (Set.Iio a → Bool) → Bool,
    ∃ g : α → Bool, ∀ f : α → Bool, IsStationary {a : α | F a (resIio f a) = g a} := Iff.rfl

variable (α) in
/-- Very weak diamond $\Psi_\alpha$ on a linear order `α`: every local coloring family `F` admits
`g : α → Bool` guessing `F a (resIio f a)` cofinally often for all `f : α → Bool`. -/
def HasVeryWeakDiamond : Prop :=
  ∀ F : (a : α) → (Set.Iio a → Bool) → Bool,
    ∃ g : α → Bool, ∀ f : α → Bool, IsCofinal {a : α | F a (resIio f a) = g a}

variable (α) in
/-- Unfolding equation for `Order.HasVeryWeakDiamond`. -/
theorem hasVeryWeakDiamond_def : HasVeryWeakDiamond α = (∀ F : (a : α) → (Set.Iio a → Bool) → Bool,
    ∃ g : α → Bool, ∀ f : α → Bool, IsCofinal {a : α | F a (resIio f a) = g a}) := rfl

/-- Characterization of `Order.HasVeryWeakDiamond`. -/
@[simp, grind =]
theorem hasVeryWeakDiamond_iff : HasVeryWeakDiamond α ↔ ∀ F : (a : α) → (Set.Iio a → Bool) → Bool,
    ∃ g : α → Bool, ∀ f : α → Bool, IsCofinal {a : α | F a (resIio f a) = g a} := Iff.rfl

variable (α) in
/-- Ostaszewski's club principle $\clubsuit_\alpha$ on a linear order `α`: there exists
`S : (a : α) → Set (Set.Iio a)` cofinal at limit elements such that
`{a : α | IsLimitElement a ∧ ∀ x ∈ S a, (x : α) ∈ A}` is stationary for every cofinal `A ⊆ α`. -/
def HasClubPrinciple : Prop :=
  ∃ S : (a : α) → Set (Set.Iio a),
    (∀ a : α, IsLimitElement a → IsCofinal (S a)) ∧
      ∀ A : Set α, IsCofinal A →
        IsStationary {a : α | IsLimitElement a ∧ ∀ x ∈ S a, (x : α) ∈ A}

variable (α) in
/-- Unfolding equation for `Order.HasClubPrinciple`. -/
theorem hasClubPrinciple_def : HasClubPrinciple α = (∃ S : (a : α) → Set (Set.Iio a),
    (∀ a : α, IsLimitElement a → IsCofinal (S a)) ∧
      ∀ A : Set α, IsCofinal A →
        IsStationary {a : α | IsLimitElement a ∧ ∀ x ∈ S a, (x : α) ∈ A}) := rfl

/-- Characterization of `Order.HasClubPrinciple`. -/
@[simp, grind =]
theorem hasClubPrinciple_iff : HasClubPrinciple α ↔ ∃ S : (a : α) → Set (Set.Iio a),
    (∀ a : α, IsLimitElement a → IsCofinal (S a)) ∧
      ∀ A : Set α, IsCofinal A →
        IsStationary {a : α | IsLimitElement a ∧ ∀ x ∈ S a, (x : α) ∈ A} := Iff.rfl

private lemma isCofinal_of_isStationary {S : Set α} (hS : IsStationary S) : IsCofinal S :=
  fun a ↦ let ⟨c, hcS, hac⟩ := hS (isClub_Ici_of_linearOrder a); ⟨c, hcS, hac⟩

/-- Jensen's diamond $\Diamond_\alpha$ implies the Devlin–Shelah weak diamond $\Phi_\alpha$. -/
theorem HasDiamond.hasWeakDiamond (h : HasDiamond α) : HasWeakDiamond α := by
  classical
  obtain ⟨S, hS⟩ := h
  refine fun F ↦ ⟨fun a ↦ F a (fun x ↦ decide (x ∈ S a)), fun f ↦
    (hS {x : α | f x = true}).mono fun a ha ↦ ?_⟩
  dsimp only [Set.mem_ofPred_eq] at ha ⊢
  congr 1; ext x; rw [← ha]
  simp only [resIio_apply, Set.mem_preimage, Set.mem_ofPred_eq, Bool.decide_eq_true]

/-- The Devlin–Shelah weak diamond $\Phi_\alpha$ implies the very weak diamond $\Psi_\alpha$. -/
theorem HasWeakDiamond.hasVeryWeakDiamond (h : HasWeakDiamond α) : HasVeryWeakDiamond α :=
  fun F ↦ let ⟨g, hg⟩ := h F; ⟨g, fun f ↦ isCofinal_of_isStationary (hg f)⟩

/-- Jensen's diamond $\Diamond_\alpha$ implies the very weak diamond $\Psi_\alpha$. -/
theorem HasDiamond.hasVeryWeakDiamond (h : HasDiamond α) : HasVeryWeakDiamond α :=
  h.hasWeakDiamond.hasVeryWeakDiamond

private lemma isClub_limitPoints_of_isCofinal [WellFoundedLT α] (hα : ℵ₀ < Order.cof α)
    {A : Set α} (hA : IsCofinal A) :
    IsClub {a : α | IsLimitElement a ∧ IsCofinal (Subtype.val ⁻¹' A : Set (Set.Iio a))} := by
  refine ⟨dirSupClosed_iff_of_linearOrder.mpr fun s hs hsne b hb ↦ ?_, fun x₀ ↦ ?_⟩
  · by_cases hbs : b ∈ s
    · exact hs hbs
    · have hlt : ∀ a ∈ s, a < b := fun a ha ↦
        (hb.1 ha).lt_of_ne fun heq ↦ hbs (heq ▸ ha)
      obtain ⟨a₀, ha₀⟩ := hsne
      refine ⟨⟨⟨a₀, hlt a₀ ha₀⟩, fun x hx ↦ ?_⟩, fun ⟨x, hx⟩ ↦ ?_⟩
      · obtain ⟨a, has, hxa, _⟩ := hb.exists_between hx
        exact ⟨a, hxa, hlt a has⟩
      · obtain ⟨a, has, hxa, _⟩ := hb.exists_between hx
        obtain ⟨⟨y, hya⟩, hyA, hxy⟩ := (hs has).2 ⟨x, hxa⟩
        exact ⟨⟨y, hya.trans (hlt a has)⟩, hyA, hxy⟩
  · have : Nonempty α := ⟨x₀⟩
    let := WellFoundedLT.toOrderBot α
    let := WellFoundedLT.conditionallyCompleteLinearOrderBot α
    have : NoMaxOrder α :=
      (noTopOrder_iff_noMaxOrder α).mp (Order.one_lt_cof_iff.mp (Cardinal.one_lt_aleph0.trans hα))
    have hstep : ∀ x : α, ∃ a ∈ A, x < a := fun x ↦ by
      obtain ⟨y, hxy⟩ := exists_gt x
      obtain ⟨a, haA, hya⟩ := hA y
      exact ⟨a, haA, hxy.trans_le hya⟩
    classical
    let step : α → α := fun x ↦ (hstep x).choose
    let f : ℕ → α := fun n ↦ step^[n + 1] x₀
    have hfA : ∀ n, f n ∈ A := fun n ↦ by
      dsimp only [f]; rw [Function.iterate_succ_apply']; exact (hstep _).choose_spec.1
    have hflt : ∀ n, f n < f (n + 1) := fun n ↦ by
      change f n < step^[n + 1 + 1] x₀
      rw [Function.iterate_succ_apply']
      exact (hstep (f n)).choose_spec.2
    have hbdd : BddAbove (Set.range f) :=
      BddAbove.of_not_isCofinal fun hcof ↦ (Order.cof_le hcof).not_gt
        (hα.trans_le' (by simpa using mk_range_le_lift (f := f)))
    have hblub : IsLUB (Set.range f) (⨆ n, f n) := isLUB_ciSup hbdd
    have hf_lt_sup : ∀ n, f n < ⨆ m, f m := fun n ↦
      (hflt n).trans_le (hblub.1 ⟨n + 1, rfl⟩)
    refine ⟨⨆ n, f n, ⟨⟨⟨f 0, hf_lt_sup 0⟩, fun x hx ↦ ?_⟩, fun ⟨x, hx⟩ ↦ ?_⟩,
      (hstep x₀).choose_spec.2.le.trans (hblub.1 ⟨0, rfl⟩)⟩
    · obtain ⟨_, ⟨n, rfl⟩, hxn, _⟩ := hblub.exists_between hx
      exact ⟨f n, hxn, hf_lt_sup n⟩
    · obtain ⟨_, ⟨n, rfl⟩, hxn, _⟩ := hblub.exists_between hx
      exact ⟨⟨f n, hf_lt_sup n⟩, hfA n, hxn.le⟩

/-- On a well-founded linear order `α` of uncountable cofinality (`ℵ₀ < Order.cof α`),
Jensen's diamond $\Diamond_\alpha$ implies Ostaszewski's club principle $\clubsuit_\alpha$. -/
theorem HasDiamond.hasClubPrinciple [WellFoundedLT α] (hα : ℵ₀ < Order.cof α)
    (h : HasDiamond α) : HasClubPrinciple α := by
  classical
  obtain ⟨S, hS⟩ := h
  refine ⟨fun a ↦ if IsCofinal (S a) then S a else Set.univ, fun a _ ↦ ?_, fun A hA C hC ↦ ?_⟩
  · dsimp only
    split_ifs with hcof
    · exact hcof
    · exact IsCofinal.univ
  · have hclub : IsClub (C ∩ {a : α | IsLimitElement a ∧
        IsCofinal (Subtype.val ⁻¹' A : Set (Set.Iio a))}) :=
      hC.inter hα.ne' (isClub_limitPoints_of_isCofinal hα hA)
    obtain ⟨a, ha_eq, haC, ha_lim, ha_cof⟩ := hS A hclub
    have ha_eq' : Subtype.val ⁻¹' A = S a := ha_eq
    have hSa_cof : IsCofinal (S a) := ha_eq' ▸ ha_cof
    refine ⟨a, ⟨ha_lim, fun x hx ↦ ?_⟩, haC⟩
    dsimp only at hx
    simp only [hSa_cof, ↓reduceIte] at hx
    rw [← ha_eq'] at hx
    exact hx

/-- Ostaszewski's club principle $\clubsuit_\alpha$ implies that the set of limit elements is
stationary in `α`. -/
theorem HasClubPrinciple.isStationary_isLimitElement (h : HasClubPrinciple α) :
    IsStationary {a : α | IsLimitElement a} := by
  obtain ⟨_, _, hS_stat⟩ := h
  exact (hS_stat Set.univ IsCofinal.univ).mono fun _ ha ↦ ha.1

private def orderIsoIio (e : α ≃o β) (a : α) : Set.Iio a ≃o Set.Iio (e a) where
  toFun x := ⟨e x.1, Set.mem_Iio.mpr (e.lt_iff_lt.mpr x.2)⟩
  invFun y := ⟨e.symm y.1, Set.mem_Iio.mpr (by rw [← e.lt_iff_lt, e.apply_symm_apply]; exact y.2)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_rel_iff' := e.le_iff_le

private lemma _root_.OrderIso.isCofinal_preimage (e : α ≃o β) {S : Set β} (hS : IsCofinal S) :
    IsCofinal (e ⁻¹' S) := fun a ↦ by
  obtain ⟨b, hbS, hba⟩ := hS (e a)
  exact ⟨e.symm b, by simpa only [Set.mem_preimage, e.apply_symm_apply] using hbS,
    e.le_symm_apply.mpr hba⟩

private lemma _root_.OrderIso.isClub_preimage (e : α ≃o β) {C : Set β} (hC : IsClub C) :
    IsClub (e ⁻¹' C) := by
  refine ⟨dirSupClosed_iff_of_linearOrder.mpr fun d hd hd₀ a ha ↦ ?_, e.isCofinal_preimage hC.2⟩
  refine hC.isLUB_mem (Set.image_subset_iff.mpr hd) (hd₀.image e)
    ⟨by rintro _ ⟨x, hx, rfl⟩; exact e.monotone (ha.1 hx), fun b hb ↦ ?_⟩
  rw [← e.le_symm_apply]
  exact ha.2 fun x hx ↦ e.le_symm_apply.mpr (hb (Set.mem_image_of_mem e hx))

private lemma _root_.OrderIso.isStationary_preimage (e : α ≃o β) {S : Set β}
    (hS : IsStationary S) : IsStationary (e ⁻¹' S) := fun C hC ↦ by
  obtain ⟨b, hbS, hbC⟩ := hS (e.symm.isClub_preimage hC)
  exact ⟨e.symm b, by simpa only [Set.mem_preimage, e.apply_symm_apply] using hbS, hbC⟩

private lemma _root_.OrderIso.guessing_symm_eq (e : α ≃o β)
    (F : (a : α) → (Set.Iio a → Bool) → Bool) (f : α → Bool) (a : α) :
    F (e.symm (e a)) (fun x ↦ f (e.symm ((orderIsoIio e.symm (e a)).symm x).1)) =
      F a (resIio f a) := by
  have h1 : F (e.symm (e a)) (fun x ↦ f (e.symm ((orderIsoIio e.symm (e a)).symm x).1)) =
      F (e.symm (e a)) (resIio f (e.symm (e a))) :=
    congrArg (F (e.symm (e a))) (funext fun x ↦ congrArg f (e.symm_apply_apply x.1))
  exact h1.trans (congrArg (fun z ↦ F z (resIio f z)) (e.symm_apply_apply a))

private lemma _root_.OrderIso.hasDiamond_of_symm (e : α ≃o β) (hβ : HasDiamond β) :
    HasDiamond α := by
  obtain ⟨S, hS⟩ := hβ
  refine ⟨fun a ↦ orderIsoIio e a ⁻¹' S (e a), fun A ↦
    (e.isStationary_preimage (hS (e.symm ⁻¹' A))).mono fun a ha ↦ ?_⟩
  ext x
  exact (Iff.of_eq (congrArg (· ∈ A) (e.symm_apply_apply x.1))).symm.trans
    (Set.ext_iff.mp ha (orderIsoIio e a x))

/-- Order-isomorphism invariance of Jensen's diamond principle $\Diamond_\alpha$. -/
theorem _root_.OrderIso.hasDiamond_iff (e : α ≃o β) : HasDiamond α ↔ HasDiamond β :=
  ⟨e.symm.hasDiamond_of_symm, e.hasDiamond_of_symm⟩

private lemma _root_.OrderIso.hasWeakDiamond_of_symm (e : α ≃o β) (hβ : HasWeakDiamond β) :
    HasWeakDiamond α := fun F ↦ by
  obtain ⟨g, hg⟩ := hβ fun b h ↦ F (e.symm b) (h ∘ (orderIsoIio e.symm b).symm)
  exact ⟨fun a ↦ g (e a), fun f ↦ (e.isStationary_preimage (hg (f ∘ e.symm))).mono fun a ha ↦
    (e.guessing_symm_eq F f a).symm.trans ha⟩

/-- Order-isomorphism invariance of the Devlin–Shelah weak diamond principle $\Phi_\alpha$. -/
theorem _root_.OrderIso.hasWeakDiamond_iff (e : α ≃o β) : HasWeakDiamond α ↔ HasWeakDiamond β :=
  ⟨e.symm.hasWeakDiamond_of_symm, e.hasWeakDiamond_of_symm⟩

private lemma _root_.OrderIso.hasVeryWeakDiamond_of_symm (e : α ≃o β)
    (hβ : HasVeryWeakDiamond β) : HasVeryWeakDiamond α := fun F ↦ by
  obtain ⟨g, hg⟩ := hβ fun b h ↦ F (e.symm b) (h ∘ (orderIsoIio e.symm b).symm)
  exact ⟨fun a ↦ g (e a), fun f ↦ (e.isCofinal_preimage (hg (f ∘ e.symm))).mono fun a ha ↦
    (e.guessing_symm_eq F f a).symm.trans ha⟩

/-- Order-isomorphism invariance of the very weak diamond principle $\Psi_\alpha$. -/
theorem _root_.OrderIso.hasVeryWeakDiamond_iff (e : α ≃o β) :
    HasVeryWeakDiamond α ↔ HasVeryWeakDiamond β :=
  ⟨e.symm.hasVeryWeakDiamond_of_symm, e.hasVeryWeakDiamond_of_symm⟩

private lemma _root_.OrderIso.hasClubPrinciple_of_symm (e : α ≃o β) (hβ : HasClubPrinciple β) :
    HasClubPrinciple α := by
  obtain ⟨S, hS_cof, hS_stat⟩ := hβ
  refine ⟨fun a ↦ (orderIsoIio e a).symm '' S (e a),
    fun a ha ↦ (orderIsoIio e a).symm.map_isCofinal (hS_cof (e a) (e.isLimitElement_iff.mpr ha)),
    fun A hA ↦ (e.isStationary_preimage
      (hS_stat (e.symm ⁻¹' A) (e.symm.isCofinal_preimage hA))).mono fun a ⟨hlim, ha⟩ ↦
      ⟨e.isLimitElement_iff.mp hlim, by rintro _ ⟨y, hy, rfl⟩; exact ha y hy⟩⟩

/-- Order-isomorphism invariance of Ostaszewski's club principle $\clubsuit_\alpha$. -/
theorem _root_.OrderIso.hasClubPrinciple_iff (e : α ≃o β) :
    HasClubPrinciple α ↔ HasClubPrinciple β :=
  ⟨e.symm.hasClubPrinciple_of_symm, e.hasClubPrinciple_of_symm⟩

/-- On any nontrivial linear order `α` with a top element `⊤`, $\Psi_\alpha$ fails. -/
theorem not_hasVeryWeakDiamond_of_orderTop [OrderTop α] [Nontrivial α] :
    ¬ HasVeryWeakDiamond α := by
  intro h
  have hex : ∃ x₀ : α, x₀ < ⊤ := by
    obtain ⟨x, y, hxy⟩ := exists_pair_ne α
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · exact ⟨x, hlt.trans_le le_top⟩
    · exact (hxy rfl).elim
    · exact ⟨y, hgt.trans_le le_top⟩
  obtain ⟨x₀, hx₀⟩ := hex
  classical
  let F : (a : α) → (Set.Iio a → Bool) → Bool :=
    fun a k ↦ if ha : x₀ < a then k ⟨x₀, ha⟩ else false
  obtain ⟨g, hg⟩ := h F
  obtain ⟨c, hc_mem, hc_top⟩ := hg (fun _ ↦ !g ⊤) ⊤
  have hc_eq : c = ⊤ := top_unique hc_top
  subst hc_eq
  have hc_eq' : F ⊤ (resIio (fun _ ↦ !g ⊤) ⊤) = g ⊤ := hc_mem
  simp only [F, resIio, hx₀, ↓reduceDIte] at hc_eq'
  exact Bool.not_ne_self (g ⊤) hc_eq'

/-- On any nontrivial linear order `α` with a top element `⊤`, $\Phi_\alpha$ fails. -/
theorem not_hasWeakDiamond_of_orderTop [OrderTop α] [Nontrivial α] : ¬ HasWeakDiamond α :=
  fun h ↦ not_hasVeryWeakDiamond_of_orderTop h.hasVeryWeakDiamond

/-- On any nontrivial linear order `α` with a top element `⊤`, $\Diamond_\alpha$ fails. -/
theorem not_hasDiamond_of_orderTop [OrderTop α] [Nontrivial α] : ¬ HasDiamond α :=
  fun h ↦ not_hasWeakDiamond_of_orderTop h.hasWeakDiamond

/-- On any linear order `α` with a top element `⊤`, $\clubsuit_\alpha$ fails. -/
theorem not_hasClubPrinciple_of_orderTop [OrderTop α] : ¬ HasClubPrinciple α := by
  rintro ⟨S, hS_cof, hS_stat⟩
  have hA : IsCofinal ({(⊤ : α)} : Set α) := fun _ ↦ ⟨⊤, rfl, le_top⟩
  obtain ⟨c, ⟨hlim, hc_sub⟩, hc_top⟩ := hS_stat {⊤} hA (isClub_Ici_of_linearOrder ⊤)
  have hc_eq : c = ⊤ := top_unique hc_top
  subst hc_eq
  obtain ⟨x₀, hx₀⟩ := hlim.1
  obtain ⟨y₀, hy₀, _⟩ := hS_cof ⊤ hlim ⟨x₀, hx₀⟩
  exact y₀.2.ne (hc_sub y₀ hy₀)

end GuessingLinearOrder

section ContinuumJumpAndWitnesses

/-- Devlin–Shelah continuum jump for $\Psi_\alpha$: if `Order.HasVeryWeakDiamond α` holds on a
linear order `α`, then `(2 : Cardinal) ^ #(Set.Iio a₀) < (2 : Cardinal) ^ #α` for all `a₀ : α`. -/
theorem HasVeryWeakDiamond.two_power_mk_Iio_lt.{u} {α : Type u} [LinearOrder α]
    (h : HasVeryWeakDiamond α) (a₀ : α) :
    (2 : Cardinal.{u}) ^ #(Set.Iio a₀) < (2 : Cardinal.{u}) ^ #α := by
  refine lt_of_le_of_ne (power_le_power_left (by norm_num) (mk_set_le (Set.Iio a₀))) fun heq ↦ ?_
  have hmk : #(Set.Iio a₀ → ULift.{u} Bool) = #(α → ULift.{u} Bool) := by
    simpa only [mk_arrow, mk_uLift, mk_bool, Cardinal.lift_id, Cardinal.lift_ofNat] using heq
  obtain ⟨e⟩ := Cardinal.eq.mp hmk
  classical
  let F : (a : α) → (Set.Iio a → Bool) → Bool := fun a k ↦
    if ha : a₀ ≤ a then
      !(e (fun x : Set.Iio a₀ ↦
        ULift.up (k ⟨x.1, Set.mem_Iio.mpr ((Set.mem_Iio.mp x.2).trans_le ha)⟩)) a).down
    else false
  obtain ⟨g, hg⟩ := h F
  let k₀ : Set.Iio a₀ → ULift.{u} Bool := e.symm (fun a ↦ ULift.up (g a))
  let f : α → Bool := fun x ↦ if hx : x < a₀ then (k₀ ⟨x, Set.mem_Iio.mpr hx⟩).down else false
  obtain ⟨c, hc_mem, hc_ge⟩ := hg f a₀
  have hfk : (fun x : Set.Iio a₀ ↦ ULift.up (f x.1)) = k₀ := by
    funext ⟨x, hx⟩
    have hx' : x < a₀ := Set.mem_Iio.mp hx
    simp only [f, hx', ↓reduceDIte, ULift.up_down]
  have hfe : e (fun x : Set.Iio a₀ ↦ ULift.up (f x.1)) = fun a ↦ ULift.up (g a) :=
    hfk ▸ e.apply_symm_apply _
  have hc_eq : F c (resIio f c) = g c := hc_mem
  simp only [F, resIio, hc_ge, ↓reduceDIte, hfe] at hc_eq
  exact Bool.not_ne_self (g c) hc_eq

/-- Devlin–Shelah continuum jump on well-ordered types: `(2 : Cardinal) ^ θ < (2 : Cardinal) ^ #α`
for every `θ < #α` under `Order.HasVeryWeakDiamond α`. -/
theorem HasVeryWeakDiamond.two_power_lt_two_power_of_lt.{u} {α : Type u} [LinearOrder α]
    [WellFoundedLT α] (h : HasVeryWeakDiamond α) {θ : Cardinal.{u}} (hθ : θ < #α) :
    (2 : Cardinal.{u}) ^ θ < (2 : Cardinal.{u}) ^ #α := by
  have hord : θ.ord < Ordinal.type (· < · : α → α → Prop) :=
    (ord_lt_ord.mpr hθ).trans_le (ord_le.mpr (Ordinal.card_type (· < · : α → α → Prop)).ge)
  obtain ⟨a₀, ha₀⟩ := Ordinal.typein_surj (· < · : α → α → Prop) hord
  have hcard : #(Set.Iio a₀) = θ := by rw [← card_ord θ, ← ha₀, Ordinal.card_typein]; rfl
  exact hcard ▸ h.two_power_mk_Iio_lt a₀

/-- Under `(2 : Cardinal) ^ ℵ₀ = (2 : Cardinal) ^ ℵ₁`, $\Psi_{\omega_1}$ fails on
`(ℵ₁ : Cardinal.{u}).ord.ToType`. -/
theorem not_hasVeryWeakDiamond_aleph_one_of_two_power_eq.{u}
    (heq : (2 : Cardinal.{u}) ^ ℵ₀ = (2 : Cardinal.{u}) ^ ℵ₁) :
    ¬ HasVeryWeakDiamond (ℵ₁ : Cardinal.{u}).ord.ToType := by
  intro h
  have hlt := h.two_power_lt_two_power_of_lt
    ((mk_ord_toType (ℵ₁ : Cardinal.{u})).symm ▸ aleph0_lt_aleph_one)
  rw [mk_ord_toType] at hlt
  exact hlt.ne heq

/-- Under `2 ^ ℵ₀ = 2 ^ ℵ₁`, $\Phi_{\omega_1}$ fails on `(ℵ₁ : Cardinal.{u}).ord.ToType`. -/
theorem not_hasWeakDiamond_aleph_one_of_two_power_eq.{u}
    (heq : (2 : Cardinal.{u}) ^ ℵ₀ = (2 : Cardinal.{u}) ^ ℵ₁) :
    ¬ HasWeakDiamond (ℵ₁ : Cardinal.{u}).ord.ToType :=
  fun h ↦ not_hasVeryWeakDiamond_aleph_one_of_two_power_eq heq h.hasVeryWeakDiamond

/-- Under `2 ^ ℵ₀ = 2 ^ ℵ₁`, $\Diamond_{\omega_1}$ fails on `(ℵ₁ : Cardinal.{u}).ord.ToType`. -/
theorem not_hasDiamond_aleph_one_of_two_power_eq.{u}
    (heq : (2 : Cardinal.{u}) ^ ℵ₀ = (2 : Cardinal.{u}) ^ ℵ₁) :
    ¬ HasDiamond (ℵ₁ : Cardinal.{u}).ord.ToType :=
  fun h ↦ not_hasWeakDiamond_aleph_one_of_two_power_eq heq h.hasWeakDiamond

/-- On `(ℵ₁ : Cardinal.{u}).ord.ToType`, Jensen's diamond $\Diamond_{\omega_1}$ implies
Ostaszewski's club principle $\clubsuit_{\omega_1}$. -/
theorem HasDiamond.hasClubPrinciple_aleph_one.{u}
    (h : HasDiamond (ℵ₁ : Cardinal.{u}).ord.ToType) :
    HasClubPrinciple (ℵ₁ : Cardinal.{u}).ord.ToType := by
  have := isRegularCardinalOrder_aleph_one_ord_toType.{u}
  have hα : ℵ₀ < Order.cof (ℵ₁ : Cardinal.{u}).ord.ToType := by
    rw [Order.cof_eq_cardinalMk, mk_ord_toType]
    exact aleph0_lt_aleph_one
  exact h.hasClubPrinciple hα

/-- Ostaszewski's club principle $\clubsuit_\alpha$ requires uncountable cofinality:
`ℵ₀ < Order.cof α` on any linear order `α`. -/
theorem HasClubPrinciple.aleph0_lt_cof {α : Type*} [LinearOrder α]
    (h : HasClubPrinciple α) : ℵ₀ < Order.cof α := by
  by_contra! hcof
  have hne : Nonempty α := by
    obtain ⟨a, _⟩ := h.isStationary_isLimitElement.nonempty
    exact ⟨a⟩
  obtain ⟨S, hS_cof, hS_stat⟩ := h
  by_cases htop : ∃ m : α, IsTop m
  · obtain ⟨m, hm⟩ := htop
    let : OrderTop α := { top := m, le_top := hm }
    exact not_hasClubPrinciple_of_orderTop ⟨S, hS_cof, hS_stat⟩
  · have : NoMaxOrder α :=
      (noTopOrder_iff_noMaxOrder α).mp (noTopOrder_iff.mpr (by simpa using htop))
    obtain ⟨B, hB_cof, hB_mk⟩ := Order.exists_cof_eq α
    have hB_cnt : B.Countable := Cardinal.le_aleph0_iff_set_countable.mp (hB_mk.le.trans hcof)
    obtain ⟨g, hg⟩ := hB_cnt.exists_eq_range hB_cof.nonempty
    classical
    let f : ℕ → α := Nat.rec (g 0) fun n y ↦ (exists_gt (max y (g (n + 1)))).choose
    have hf_lt : ∀ n, f n < f (n + 1) := fun n ↦
      (le_max_left (f n) (g (n + 1))).trans_lt (exists_gt (max (f n) (g (n + 1)))).choose_spec
    have hf_mono : StrictMono f := strictMono_nat_of_lt_succ hf_lt
    have hgf : ∀ n, g n ≤ f n := fun n ↦ by
      cases n with
      | zero => exact le_rfl
      | succ n =>
        exact (le_max_right (f n) (g (n + 1))).trans
          (exists_gt (max (f n) (g (n + 1)))).choose_spec.le
    have hf_cof : IsCofinal (Set.range f) := fun x ↦ by
      obtain ⟨b, hbB, hxb⟩ := hB_cof x
      rw [hg] at hbB
      obtain ⟨n, rfl⟩ := hbB
      exact ⟨f n, ⟨n, rfl⟩, hxb.trans (hgf n)⟩
    obtain ⟨a, ha_lim, ha_sub⟩ := (hS_stat (Set.range f) hf_cof).nonempty
    obtain ⟨_, ⟨N, rfl⟩, haN⟩ := hf_cof a
    have hfin : (Subtype.val '' S a).Finite := by
      refine ((Set.finite_lt_nat N).image f).subset ?_
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨n, hn⟩ := ha_sub x hx
      exact ⟨n, hf_mono.lt_iff_lt.mp (hn.trans_lt (x.2.trans_le haN)), hn⟩
    obtain ⟨x₀, hx₀⟩ := ha_lim.1
    obtain ⟨y₀, hy₀, _⟩ := hS_cof a ha_lim ⟨x₀, hx₀⟩
    have hFne : hfin.toFinset.Nonempty := ⟨y₀.1, hfin.mem_toFinset.mpr ⟨y₀, hy₀, rfl⟩⟩
    let m := hfin.toFinset.max' hFne
    have hm_mem : m ∈ Subtype.val '' S a := hfin.mem_toFinset.mp (Finset.max'_mem _ hFne)
    obtain ⟨⟨m', hm'lt⟩, _, hm'_eq⟩ := hm_mem
    obtain ⟨z, hmz, hza⟩ := ha_lim.2 m' hm'lt
    obtain ⟨w, hwS, hzw⟩ := hS_cof a ha_lim ⟨z, hza⟩
    have hwm : w.1 ≤ m := Finset.le_max' _ w.1 (hfin.mem_toFinset.mpr ⟨w, hwS, rfl⟩)
    rw [← hm'_eq] at hwm
    exact (hmz.trans_le hzw).not_ge hwm

/-- On `ℕ`, the very weak diamond principle $\Psi_{\mathbb{N}}$ fails. -/
theorem not_hasVeryWeakDiamond_nat : ¬ HasVeryWeakDiamond ℕ := by
  intro h
  let F : (n : ℕ) → (Set.Iio n → Bool) → Bool := fun n k ↦ match n with
    | 0 => false
    | m + 1 => k ⟨m, Nat.lt_succ_self m⟩
  obtain ⟨g, hg⟩ := h F
  obtain ⟨c, hc_mem, hc_le⟩ := hg (fun m ↦ !g (m + 1)) 1
  rcases c with _ | m
  · omega
  · dsimp only [F, resIio, Set.mem_ofPred_eq] at hc_mem
    exact Bool.not_ne_self (g (m + 1)) hc_mem

/-- On `ℕ`, the Devlin–Shelah weak diamond principle $\Phi_{\mathbb{N}}$ fails. -/
theorem not_hasWeakDiamond_nat : ¬ HasWeakDiamond ℕ :=
  fun h ↦ not_hasVeryWeakDiamond_nat h.hasVeryWeakDiamond

/-- On `ℕ`, Jensen's diamond principle $\Diamond_{\mathbb{N}}$ fails. -/
theorem not_hasDiamond_nat : ¬ HasDiamond ℕ :=
  fun h ↦ not_hasWeakDiamond_nat h.hasWeakDiamond

/-- On `ℕ`, Ostaszewski's club principle $\clubsuit_{\mathbb{N}}$ fails. -/
theorem not_hasClubPrinciple_nat : ¬ HasClubPrinciple ℕ :=
  fun h ↦ h.aleph0_lt_cof.ne' Order.cof_nat

/-- On `Bool ×ₗ ℕ` (order type $\omega + \omega$), Ostaszewski's club principle fails. -/
theorem not_hasClubPrinciple_bool_lex_nat : ¬ HasClubPrinciple (Bool ×ₗ ℕ) := by
  have : NoMaxOrder (Bool ×ₗ ℕ) := ⟨fun x ↦
    ⟨toLex ((ofLex x).1, (ofLex x).2 + 1), Prod.Lex.right _ (Nat.lt_succ_self _)⟩⟩
  have : Countable (Bool ×ₗ ℕ) := (Equiv.countable_iff (ofLex (α := Bool × ℕ))).mpr inferInstance
  exact fun h ↦ h.aleph0_lt_cof.ne' Order.cof_eq_aleph0

/-- Concrete `[Nontrivial]` negative witness: on `WithTop ℕ` (order type $\omega + 1$),
Ostaszewski's club principle $\clubsuit_{\mathrm{WithTop}\;\mathbb{N}}$ fails. -/
theorem not_hasClubPrinciple_withTop_nat : ¬ HasClubPrinciple (WithTop ℕ) :=
  not_hasClubPrinciple_of_orderTop

end ContinuumJumpAndWitnesses

end Order
