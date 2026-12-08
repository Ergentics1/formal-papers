module

public import PaperLib.GroupTheory.OneRelator.MagnusRewrite

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.FreeGroup.Conjugacy.Basic
import TauCeti.GroupTheory.PresentedGroup

/-!
# Case 1 (Zero Exponent Sum) and Support Reduction for Magnus's Induction

This module under standard Lean axioms provides the generator-support reduction, base case $|w| =
1$, and
Case 1 (some generator $t$ has zero exponent sum in $w$) of Magnus's joint induction for
one-relator groups $G = \langle \mathrm{Fin}\,k \mid w^m \rangle$ ($m \ge 1$):

* **Support reduction**: splits off generators not occurring in $w$ via
  `PresentedGroup.equivCoprodFreeGroupOfSupport` and transfers `(F) ∧ (T) ∧ (C)`.
* **Base case $|w| = 1$**: identifies $G \simeq^* \mathrm{Multiplicative}(\mathbb{Z}/m\mathbb{Z})$
  (cyclic!), immediately yielding `(F) ∧ (T) ∧ (C)`.
* **Zero exponent sum (HNN decomposition)**: given a strong induction hypothesis for all words of
  length $< L$, whenever `t : Fin k` occurs in $w$, `expSum t w = 0`, and the rewritten word
  `w₁ = rsRewrite t w` has length $< L$, realizes
  $G \simeq^* \mathrm{HNNExtension}(H, A, B, \varphi)$
  with $A, B$ free (by IH Freiheitssatz on $H$), proving `(F) ∧ (T) ∧ (C)` for $G$.

## Main declarations

* `PresentedGroup.MagnusIndProp`: the joint inductive predicate `(F) ∧ (T) ∧ (C)`.
* `PresentedGroup.magnusIndProp_of_equiv`, `PresentedGroup.magnusIndProp_of_isConj`: invariance of
  `MagnusIndProp` under generator relabeling and relator conjugacy.
* `PresentedGroup.magnusIndProp_of_all_mem_support`: splitting off unused generators.
* `PresentedGroup.magnusIndProp_length_one`: base case $L = 1$.
* `PresentedGroup.magnusIndProp_zero_expSum`: Case 1 (zero exponent sum) via HNN extension.
-/

@[expose] public section

open scoped Monoid.Coprod

namespace PresentedGroup

/-- Predicate bundling the joint inductive properties `(F) ∧ (T) ∧ (C)` for a cyclically reduced,
non-proper-power word `w : FreeGroup (Fin k)` and exponent `m ≥ 1`. -/
def MagnusIndProp (k : ℕ) (w : FreeGroup (Fin k)) (m : ℕ) : Prop :=
  (∀ a ∈ w.toWord.map Prod.fst,
      Function.Injective (FreeGroup.lift fun x : {i : Fin k // i ≠ a} ↦
        (PresentedGroup.of x.1 : PresentedGroup ({w ^ m} : Set (FreeGroup (Fin k)))))) ∧
    (m = 1 → ∀ g : PresentedGroup ({w ^ m} : Set (FreeGroup (Fin k))),
      IsOfFinOrder g → g = 1) ∧
    (∀ g : PresentedGroup ({w ^ m} : Set (FreeGroup (Fin k))),
      g ≠ 1 → IsOfFinOrder g → IsCyclic (Subgroup.centralizer ({g} : Set _)))

/-- Transferring `(T)` and `(C)` along an arbitrary group isomorphism `e : G₁ ≃* G₂`. -/
theorem eq_one_of_isOfFinOrder_of_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂)
    (h1 : ∀ g : G₁, IsOfFinOrder g → g = 1) {g : G₂} (hg : IsOfFinOrder g) : g = 1 := by
  have h0 : e.symm g = 1 := h1 (e.symm g) (e.symm.toMonoidHom.isOfFinOrder hg)
  exact e.symm.injective (by simp [h0])

theorem isCyclic_centralizer_of_isOfFinOrder_of_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂)
    (h1 : ∀ g : G₁, g ≠ 1 → IsOfFinOrder g → IsCyclic (Subgroup.centralizer ({g} : Set G₁)))
    {g : G₂} (hg : g ≠ 1) (htors : IsOfFinOrder g) :
    IsCyclic (Subgroup.centralizer ({g} : Set G₂)) := by
  have hsg : e.symm g ≠ 1 := fun h0 ↦ hg (e.symm.injective (by simp [h0]))
  have hstors : IsOfFinOrder (e.symm g) := e.symm.toMonoidHom.isOfFinOrder htors
  have hcyc := h1 (e.symm g) hsg hstors
  let eC : Subgroup.centralizer ({g} : Set G₂) ≃*
      Subgroup.centralizer ({e.symm g} : Set G₁) :=
    { toFun := fun ⟨z, hz⟩ ↦ ⟨e.symm z, by
        rw [Subgroup.mem_centralizer_singleton_iff] at hz ⊢
        exact hz.map e.symm⟩
      invFun := fun ⟨z, hz⟩ ↦ ⟨e z, by
        rw [Subgroup.mem_centralizer_singleton_iff] at hz ⊢
        simpa using hz.map e⟩
      left_inv := fun ⟨z, _⟩ ↦ Subtype.ext (e.apply_symm_apply z)
      right_inv := fun ⟨z, _⟩ ↦ Subtype.ext (e.symm_apply_apply z)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _) }
  exact isCyclic_of_injective eC.toMonoidHom eC.injective

/-- Transferring `MagnusIndProp` along a generator bijection `e : Fin k₁ ≃ Fin k₂`. -/
theorem magnusIndProp_of_equiv {k₁ k₂ : ℕ} (e : Fin k₁ ≃ Fin k₂)
    {w₁ : FreeGroup (Fin k₁)} {w₂ : FreeGroup (Fin k₂)}
    (hw : FreeGroup.freeGroupCongr e w₁ = w₂) {m : ℕ}
    (h1 : MagnusIndProp k₁ w₁ m) : MagnusIndProp k₂ w₂ m := by
  let ψ : PresentedGroup ({w₁ ^ m} : Set (FreeGroup (Fin k₁))) ≃*
      PresentedGroup ({w₂ ^ m} : Set (FreeGroup (Fin k₂))) :=
    (equivPresentedGroup ({w₁ ^ m} : Set (FreeGroup (Fin k₁))) e).trans
      (equivOfNormalClosureEq (by
        have himg : FreeGroup.freeGroupCongr e '' ({w₁ ^ m} : Set (FreeGroup (Fin k₁))) =
            ({w₂ ^ m} : Set (FreeGroup (Fin k₂))) := by
          simp [Set.image_singleton, ← hw, map_pow]
        rw [himg]))
  have hψ_of : ∀ a : Fin k₁, ψ (PresentedGroup.of a) = PresentedGroup.of (e a) := fun a ↦ by
    change equivOfNormalClosureEq _ (equivPresentedGroup _ e (PresentedGroup.of a)) = _
    rw [equivPresentedGroup_apply_of]
    exact equivOfNormalClosureEq_mk _ (FreeGroup.of (e a))
  rcases h1 with ⟨hF, hT, hC⟩
  refine ⟨?_, fun hm g hg ↦ eq_one_of_isOfFinOrder_of_mulEquiv ψ (hT hm) hg,
    fun g hg htors ↦ isCyclic_centralizer_of_isOfFinOrder_of_mulEquiv ψ hC hg htors⟩
  intro a ha
  have ha' : e.symm a ∈ w₁.toWord.map Prod.fst := by
    rw [← hw] at ha
    obtain ⟨⟨b, sign⟩, hmem, rfl⟩ := List.mem_map.mp ha
    rw [FreeGroup.toWord_freeGroupCongr] at hmem
    obtain ⟨⟨c, sign'⟩, hc_mem, hce⟩ := List.mem_map.mp hmem
    have hfst : e c = b := congrArg Prod.fst hce
    rw [← hfst, e.symm_apply_apply]
    exact List.mem_map.mpr ⟨(c, sign'), hc_mem, rfl⟩
  let φe : {i : Fin k₂ // i ≠ a} ≃ {j : Fin k₁ // j ≠ e.symm a} :=
    { toFun := fun ⟨i, hi⟩ ↦ ⟨e.symm i, fun h ↦ hi (e.symm.injective h)⟩
      invFun := fun ⟨j, hj⟩ ↦ ⟨e j, fun h ↦ hj (by rw [← h, e.symm_apply_apply])⟩
      left_inv := fun ⟨i, _⟩ ↦ Subtype.ext (e.apply_symm_apply i)
      right_inv := fun ⟨j, _⟩ ↦ Subtype.ext (e.symm_apply_apply j) }
  have hcomp : FreeGroup.lift (fun x : {i : Fin k₂ // i ≠ a} ↦
      (PresentedGroup.of x.1 : PresentedGroup ({w₂ ^ m} : Set (FreeGroup (Fin k₂))))) =
      ψ.toMonoidHom.comp ((FreeGroup.lift fun x : {j : Fin k₁ // j ≠ e.symm a} ↦
        (PresentedGroup.of x.1 : PresentedGroup ({w₁ ^ m} : Set (FreeGroup (Fin k₁))))).comp
        (FreeGroup.freeGroupCongr φe).toMonoidHom) := by
    apply FreeGroup.ext_hom
    intro x
    simp [φe, hψ_of]
  rw [hcomp]
  exact ψ.injective.comp ((hF (e.symm a) ha').comp (FreeGroup.freeGroupCongr φe).injective)

/-- Transferring `MagnusIndProp` between conjugate cyclically reduced relators. -/
theorem magnusIndProp_of_isConj {k : ℕ} {w₁ w₂ : FreeGroup (Fin k)}
    (hconj : IsConj w₁ w₂)
    (hcr₁ : FreeGroup.IsCyclicallyReduced w₁.toWord)
    (hcr₂ : FreeGroup.IsCyclicallyReduced w₂.toWord)
    {m : ℕ} (h1 : MagnusIndProp k w₁ m) : MagnusIndProp k w₂ m := by
  let ψ : PresentedGroup ({w₁ ^ m} : Set (FreeGroup (Fin k))) ≃*
      PresentedGroup ({w₂ ^ m} : Set (FreeGroup (Fin k))) :=
    equivOfIsConjSingleton (hconj.pow m)
  rcases h1 with ⟨hF, hT, hC⟩
  refine ⟨?_, fun hm g hg ↦ eq_one_of_isOfFinOrder_of_mulEquiv ψ (hT hm) hg,
    fun g hg htors ↦ isCyclic_centralizer_of_isOfFinOrder_of_mulEquiv ψ hC hg htors⟩
  intro a ha
  have ha₁ : a ∈ w₁.toWord.map Prod.fst := by
    have hrot : w₁.toWord.IsRotated w₂.toWord := by
      have hc := FreeGroup.isConj_iff_isRotated_reduceCyclically.mp hconj
      rwa [FreeGroup.reduceCyclically_eq_self hcr₁, FreeGroup.reduceCyclically_eq_self hcr₂] at hc
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    exact List.mem_map.mpr ⟨p, hrot.mem_iff.mpr hp, rfl⟩
  have hcomp : FreeGroup.lift (fun x : {i : Fin k // i ≠ a} ↦
      (PresentedGroup.of x.1 : PresentedGroup ({w₂ ^ m} : Set (FreeGroup (Fin k))))) =
      ψ.toMonoidHom.comp (FreeGroup.lift fun x : {i : Fin k // i ≠ a} ↦
        (PresentedGroup.of x.1 : PresentedGroup ({w₁ ^ m} : Set (FreeGroup (Fin k))))) := by
    apply FreeGroup.ext_hom
    intro x
    simp [ψ]
  rw [hcomp]
  exact ψ.injective.comp (hF a ha₁)

/-- Lifting any word `w : FreeGroup α` into `FreeGroup {a : α // P a}` whenever every letter of
`w.toWord` satisfies `P`. -/
def liftWordToSubtype {α : Type*} (P : α → Prop) :
    ∀ L : List (α × Bool), (∀ p ∈ L, P p.1) → FreeGroup {a : α // P a}
  | [], _ => 1
  | (a, b) :: L, hL =>
      (if b then FreeGroup.of ⟨a, hL (a, b) (List.mem_cons_self ..)⟩
       else (FreeGroup.of ⟨a, hL (a, b) (List.mem_cons_self ..)⟩)⁻¹) *
        liftWordToSubtype P L (fun q hq ↦ hL q (List.mem_cons_of_mem _ hq))

@[simp]
theorem map_liftWordToSubtype {α : Type*} (P : α → Prop) (L : List (α × Bool))
    (hL : ∀ p ∈ L, P p.1) :
    FreeGroup.map Subtype.val (liftWordToSubtype P L hL) = FreeGroup.mk L := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rcases p with ⟨a, b⟩
    rw [liftWordToSubtype, map_mul, ih]
    cases b <;> rfl

/-- Lifting `w : FreeGroup α` into `FreeGroup {a : α // P a}` given `∀ p ∈ w.toWord, P p.1`. -/
def liftFreeGroupToSubtype {α : Type*} [DecidableEq α] (P : α → Prop)
    (w : FreeGroup α) (hw : ∀ p ∈ w.toWord, P p.1) : FreeGroup {a : α // P a} :=
  liftWordToSubtype P w.toWord hw

@[simp]
theorem map_liftFreeGroupToSubtype {α : Type*} [DecidableEq α] (P : α → Prop)
    (w : FreeGroup α) (hw : ∀ p ∈ w.toWord, P p.1) :
    FreeGroup.map Subtype.val (liftFreeGroupToSubtype P w hw) = w := by
  rw [liftFreeGroupToSubtype, map_liftWordToSubtype, FreeGroup.mk_toWord]

/-- Step 0 reduction: if `MagnusIndProp` holds whenever every generator in `Fin k` occurs in `w`,
then `MagnusIndProp` holds for all `k` with the same `w.toWord.length`. -/
theorem magnusIndProp_of_all_mem_support {L : ℕ}
    (hall : ∀ (k : ℕ) (w : FreeGroup (Fin k)) (m : ℕ),
      (∀ i : Fin k, i ∈ w.toWord.map Prod.fst) →
      FreeGroup.IsCyclicallyReduced w.toWord → w.toWord.length = L →
      w ≠ 1 → ¬ Group.IsProperPower w → 1 ≤ m → MagnusIndProp k w m)
    {k : ℕ} {w : FreeGroup (Fin k)} {m : ℕ}
    (hcr : FreeGroup.IsCyclicallyReduced w.toWord) (hlen : w.toWord.length = L)
    (hne : w ≠ 1) (hnp : ¬ Group.IsProperPower w) (hm : 1 ≤ m) :
    MagnusIndProp k w m := by
  let P : Fin k → Prop := fun i ↦ i ∈ w.toWord.map Prod.fst
  have hwP : ∀ p ∈ w.toWord, P p.1 := fun p hp ↦ List.mem_map.mpr ⟨p, hp, rfl⟩
  let w₀ : FreeGroup {i : Fin k // P i} := liftFreeGroupToSubtype P w hwP
  have hw₀ : FreeGroup.map Subtype.val w₀ = w := map_liftFreeGroupToSubtype P w hwP
  let e : {i : Fin k // P i} ≃ Fin (Fintype.card {i : Fin k // P i}) := Fintype.equivFin _
  let k' := Fintype.card {i : Fin k // P i}
  let w' : FreeGroup (Fin k') := FreeGroup.freeGroupCongr e w₀
  have htw₀ : w.toWord = w₀.toWord.map (Prod.map Subtype.val id) := by
    rw [← hw₀]; exact FreeGroup.toWord_map_of_injective Subtype.val_injective w₀
  have htw' : w'.toWord = w₀.toWord.map (Prod.map e id) :=
    FreeGroup.toWord_freeGroupCongr e w₀
  have hcr₀ : FreeGroup.IsCyclicallyReduced w₀.toWord := by
    refine ⟨FreeGroup.isReduced_toWord, ?_⟩
    intro u hu v hv hfst
    have hu' : Prod.map Subtype.val id u ∈ w.toWord.getLast? := by
      rw [htw₀]
      cases hL : w₀.toWord with
      | nil => rw [hL] at hu; simp at hu
      | cons hd tl =>
        rw [hL, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.mem_some_iff] at hu
        have hne_m : (hd :: tl).map (Prod.map Subtype.val id) ≠ [] := by simp
        rw [List.getLast?_eq_some_getLast hne_m, Option.mem_some_iff, List.getLast_map hne_m, hu]
    have hv' : Prod.map Subtype.val id v ∈ w.toWord.head? := by
      rw [htw₀]
      cases hL : w₀.toWord with
      | nil => rw [hL] at hv; simp at hv
      | cons hd tl =>
        rw [hL] at hv
        simp only [List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at hv ⊢
        rw [hv]
    exact hcr.2 _ hu' _ hv' (congrArg Subtype.val hfst)
  have hcr' : FreeGroup.IsCyclicallyReduced w'.toWord := by
    rw [htw']; exact FreeGroup.isCyclicallyReduced_map_prod_id e.injective hcr₀
  have hlen' : w'.toWord.length = L := by
    rw [htw', List.length_map, ← List.length_map (Prod.map Subtype.val id), ← htw₀, hlen]
  have hne' : w' ≠ 1 := by
    intro h0
    apply hne
    have h0' : w₀ = 1 := (FreeGroup.freeGroupCongr e).injective (by simpa [w'] using h0)
    rw [← hw₀, h0', map_one]
  have hnp' : ¬ Group.IsProperPower w' := by
    intro hpp
    apply hnp
    rw [← hw₀]
    have hpp0 : Group.IsProperPower w₀ := by
      rw [← (FreeGroup.freeGroupCongr e).symm_apply_apply w₀]
      exact hpp.map (FreeGroup.freeGroupCongr e).symm.toMonoidHom
    exact hpp0.map (FreeGroup.map Subtype.val)
  have hall' : ∀ j : Fin k', j ∈ w'.toWord.map Prod.fst := by
    intro j
    have hjP : (e.symm j).1 ∈ (w₀.toWord.map (Prod.map Subtype.val id)).map Prod.fst :=
      htw₀ ▸ (e.symm j).2
    obtain ⟨p, hp, hpf⟩ := List.mem_map.mp hjP
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    have hqeq : q.1 = e.symm j := Subtype.ext hpf
    rw [htw']
    refine List.mem_map.mpr ⟨Prod.map e id q, List.mem_map.mpr ⟨q, hq, rfl⟩, ?_⟩
    simp [hqeq]
  have hind' : MagnusIndProp k' w' m := hall k' w' m hall' hcr' hlen' hne' hnp' hm
  let ψ₀ : PresentedGroup ({w₀ ^ m} : Set (FreeGroup {i : Fin k // P i})) ≃*
      PresentedGroup ({w' ^ m} : Set (FreeGroup (Fin k'))) :=
    (equivPresentedGroup ({w₀ ^ m} : Set (FreeGroup {i : Fin k // P i})) e).trans
      (equivOfNormalClosureEq (by
        have himg : FreeGroup.freeGroupCongr e '' ({w₀ ^ m} : Set _) = ({w' ^ m} : Set _) := by
          simp [Set.image_singleton, w', map_pow]
        rw [himg]))
  have hψ₀_of : ∀ x : {i : Fin k // P i}, ψ₀ (PresentedGroup.of x) = PresentedGroup.of (e x) :=
    fun x ↦ by
      change equivOfNormalClosureEq _ (equivPresentedGroup _ e (PresentedGroup.of x)) = _
      rw [equivPresentedGroup_apply_of]
      exact equivOfNormalClosureEq_mk _ (FreeGroup.of (e x))
  let ψsplit : PresentedGroup ({w ^ m} : Set (FreeGroup (Fin k))) ≃*
      (PresentedGroup ({w₀ ^ m} : Set (FreeGroup {i : Fin k // P i})) ∗
        FreeGroup {i : Fin k // ¬ P i}) :=
    equivCoprodFreeGroupOfSupport P (by rw [map_pow, hw₀])
  rcases hind' with ⟨hF', hT', hC'⟩
  have hT₀ : m = 1 → ∀ g : PresentedGroup ({w₀ ^ m} : Set _), IsOfFinOrder g → g = 1 :=
    fun hm1 g hg ↦ eq_one_of_isOfFinOrder_of_mulEquiv ψ₀.symm (hT' hm1) hg
  have hC₀ : ∀ g : PresentedGroup ({w₀ ^ m} : Set _), g ≠ 1 → IsOfFinOrder g →
      IsCyclic (Subgroup.centralizer ({g} : Set _)) :=
    fun g hg ht ↦ isCyclic_centralizer_of_isOfFinOrder_of_mulEquiv ψ₀.symm hC' hg ht
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    let A₁ := FreeGroup {x : {i : Fin k // P i} // x ≠ ⟨a, ha⟩}
    let B₁ := FreeGroup {i : Fin k // ¬ P i}
    let eFree : FreeGroup {i : Fin k // i ≠ a} ≃* (A₁ ∗ B₁) := by
      let toF : FreeGroup {i : Fin k // i ≠ a} →* (A₁ ∗ B₁) :=
        FreeGroup.lift fun x ↦
          if hx : P x.1 then
            Monoid.Coprod.inl (FreeGroup.of ⟨⟨x.1, hx⟩, fun h ↦ x.2 (congrArg Subtype.val h)⟩)
          else
            Monoid.Coprod.inr (FreeGroup.of ⟨x.1, hx⟩)
      let invL : A₁ →* FreeGroup {i : Fin k // i ≠ a} :=
        FreeGroup.lift fun x ↦ FreeGroup.of ⟨x.1.1, fun h ↦ x.2 (Subtype.ext h)⟩
      let invR : B₁ →* FreeGroup {i : Fin k // i ≠ a} :=
        FreeGroup.lift fun x ↦ FreeGroup.of ⟨x.1, fun h ↦ x.2 (h ▸ ha)⟩
      refine MonoidHom.toMulEquiv toF (Monoid.Coprod.lift invL invR) ?_ ?_
      · apply FreeGroup.ext_hom; intro x
        change Monoid.Coprod.lift invL invR (toF (FreeGroup.of x)) = FreeGroup.of x
        dsimp only [toF]
        rw [FreeGroup.lift_apply_of]
        split_ifs with hx
        · rw [Monoid.Coprod.lift_apply_inl]
          dsimp only [invL]
          rw [FreeGroup.lift_apply_of]
        · rw [Monoid.Coprod.lift_apply_inr]
          dsimp only [invR]
          rw [FreeGroup.lift_apply_of]
      · apply Monoid.Coprod.hom_ext
        · apply FreeGroup.ext_hom; intro x
          change toF (Monoid.Coprod.lift invL invR (Monoid.Coprod.inl (FreeGroup.of x))) =
            Monoid.Coprod.inl (FreeGroup.of x)
          rw [Monoid.Coprod.lift_apply_inl]
          dsimp only [invL, toF]
          rw [FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
          simp [x.1.2]
        · apply FreeGroup.ext_hom; intro x
          change toF (Monoid.Coprod.lift invL invR (Monoid.Coprod.inr (FreeGroup.of x))) =
            Monoid.Coprod.inr (FreeGroup.of x)
          rw [Monoid.Coprod.lift_apply_inr]
          dsimp only [invR, toF]
          rw [FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
          simp [x.2]
    let fL : A₁ →* PresentedGroup ({w₀ ^ m} : Set (FreeGroup {i : Fin k // P i})) :=
      FreeGroup.lift fun x ↦ PresentedGroup.of x.1
    have hfL_inj : Function.Injective fL := by
      let φa : {x : {i : Fin k // P i} // x ≠ ⟨a, ha⟩} ≃ {j : Fin k' // j ≠ e ⟨a, ha⟩} :=
        { toFun := fun ⟨x, hx⟩ ↦ ⟨e x, fun h ↦ hx (e.injective h)⟩
          invFun := fun ⟨j, hj⟩ ↦ ⟨e.symm j, fun h ↦ hj (by rw [← h, e.apply_symm_apply])⟩
          left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (e.symm_apply_apply x)
          right_inv := fun ⟨j, _⟩ ↦ Subtype.ext (e.apply_symm_apply j) }
      have hcomp : ψ₀.toMonoidHom.comp fL =
          (FreeGroup.lift fun y : {j : Fin k' // j ≠ e ⟨a, ha⟩} ↦
            (PresentedGroup.of y.1 : PresentedGroup ({w' ^ m} : Set (FreeGroup (Fin k'))))).comp
            (FreeGroup.freeGroupCongr φa).toMonoidHom := by
        apply FreeGroup.ext_hom; intro x
        simp [fL, φa, hψ₀_of]
      have hinj_comp : Function.Injective (ψ₀ ∘ fL) := by
        change Function.Injective (ψ₀.toMonoidHom.comp fL)
        rw [hcomp]
        exact (hF' (e ⟨a, ha⟩) (hall' _)).comp (FreeGroup.freeGroupCongr φa).injective
      exact Function.Injective.of_comp hinj_comp
    have hdiag : ψsplit.toMonoidHom.comp (FreeGroup.lift fun x : {i : Fin k // i ≠ a} ↦
        (PresentedGroup.of x.1 : PresentedGroup ({w ^ m} : Set (FreeGroup (Fin k))))) =
        (Monoid.Coprod.map fL (MonoidHom.id B₁)).comp eFree.toMonoidHom := by
      apply FreeGroup.ext_hom; intro x
      change ψsplit (FreeGroup.lift _ (FreeGroup.of x)) =
        Monoid.Coprod.map fL (MonoidHom.id B₁) (eFree (FreeGroup.of x))
      rw [FreeGroup.lift_apply_of]
      by_cases hx : P x.1
      · simp only [ψsplit, equivCoprodFreeGroupOfSupport_of_pos _ _ hx, eFree,
          MonoidHom.toMulEquiv_apply, FreeGroup.lift_apply_of, hx, ↓reduceDIte,
          Monoid.Coprod.map_apply_inl]
        dsimp only [fL]
        rw [FreeGroup.lift_apply_of]
      · simp [ψsplit, equivCoprodFreeGroupOfSupport_of_neg _ _ hx, eFree, hx]
    have hinj : Function.Injective (ψsplit ∘
        (FreeGroup.lift fun x : {i : Fin k // i ≠ a} ↦
          (PresentedGroup.of x.1 : PresentedGroup ({w ^ m} : Set (FreeGroup (Fin k)))))) := by
      change Function.Injective (ψsplit.toMonoidHom.comp _)
      rw [hdiag]
      exact (Monoid.Coprod.map_injective hfL_inj Function.injective_id).comp eFree.injective
    exact Function.Injective.of_comp hinj
  · intro hm1 g hg
    exact eq_one_of_isOfFinOrder_of_mulEquiv ψsplit.symm
      (fun x hx ↦ Monoid.Coprod.eq_one_of_isOfFinOrder (hT₀ hm1)
        (fun b hb ↦ FreeGroup.eq_one_of_isOfFinOrder hb) hx) hg
  · intro g hg htors
    exact isCyclic_centralizer_of_isOfFinOrder_of_mulEquiv ψsplit.symm
      (fun x hx ht ↦ Monoid.Coprod.isCyclic_centralizer_of_isOfFinOrder hC₀
        (fun b hb ↦ FreeGroup.eq_one_of_isOfFinOrder hb) hx ht) hg htors

/-- Base case `L = 1`: when `w.toWord.length = 1` and every generator of `Fin k` occurs in `w`,
`k = 1` and `PresentedGroup {w ^ m}` is cyclic (isomorphic to `Multiplicative (ZMod m)`). -/
theorem magnusIndProp_length_one {k : ℕ} {w : FreeGroup (Fin k)} {m : ℕ}
    (hall : ∀ i : Fin k, i ∈ w.toWord.map Prod.fst)
    (hlen : w.toWord.length = 1) :
    MagnusIndProp k w m := by
  cases htw : w.toWord with
  | nil => rw [htw] at hlen; simp at hlen
  | cons p tl =>
    cases tl with
    | cons _ _ => rw [htw] at hlen; simp at hlen
    | nil =>
      rcases p with ⟨a₀, b₀⟩
      have huniq : ∀ i : Fin k, i = a₀ := fun i ↦ by
        have hi := hall i
        rw [htw] at hi
        simpa using hi
      have hw_eq : w = if b₀ then FreeGroup.of a₀ else (FreeGroup.of a₀)⁻¹ := by
        rw [← FreeGroup.mk_toWord (x := w), htw]
        cases b₀ <;> rfl
      have hmk_zpow : ∀ u : FreeGroup (Fin k),
          ∃ n : ℤ, (PresentedGroup.of a₀ :
            PresentedGroup ({w ^ m} : Set (FreeGroup (Fin k)))) ^ n =
            PresentedGroup.mk ({w ^ m} : Set (FreeGroup (Fin k))) u := by
        intro u
        induction u using FreeGroup.induction_on with
        | one => exact ⟨0, by simp⟩
        | of x =>
          rw [huniq x]
          exact ⟨1, by simp [PresentedGroup.of]⟩
        | inv_of x =>
          rw [huniq x]
          exact ⟨-1, by simp [PresentedGroup.of]⟩
        | mul u₁ u₂ ih₁ ih₂ =>
          obtain ⟨n₁, hn₁⟩ := ih₁
          obtain ⟨n₂, hn₂⟩ := ih₂
          exact ⟨n₁ + n₂, by rw [zpow_add, hn₁, hn₂, ← map_mul]⟩
      have hG_cyc : IsCyclic (PresentedGroup ({w ^ m} : Set (FreeGroup (Fin k)))) := by
        refine ⟨⟨PresentedGroup.of a₀, fun g ↦ ?_⟩⟩
        obtain ⟨u, rfl⟩ := PresentedGroup.mk_surjective _ g
        exact hmk_zpow u
      refine ⟨?_, ?_, ?_⟩
      · intro a _
        have hemp : IsEmpty {i : Fin k // i ≠ a} :=
          ⟨fun ⟨i, hi⟩ ↦ hi ((huniq i).trans (huniq a).symm)⟩
        have hsub : Subsingleton (FreeGroup {i : Fin k // i ≠ a}) := by
          refine ⟨fun u v ↦ ?_⟩
          have hu1 : ∀ x : FreeGroup {i : Fin k // i ≠ a}, x = 1 := by
            intro x
            induction x using FreeGroup.induction_on with
            | one => rfl
            | of y => exact (hemp.false y).elim
            | inv_of y => exact (hemp.false y).elim
            | mul x₁ x₂ ih₁ ih₂ => rw [ih₁, ih₂, mul_one]
          rw [hu1 u, hu1 v]
        exact Function.injective_of_subsingleton _
      · intro hm1 g _
        have hof1 : (PresentedGroup.of a₀ :
            PresentedGroup ({w ^ m} : Set (FreeGroup (Fin k)))) = 1 := by
          have hw1 : PresentedGroup.mk ({w ^ m} : Set (FreeGroup (Fin k))) w = 1 := by
            have := PresentedGroup.one_of_mem (rels := ({w ^ m} : Set (FreeGroup (Fin k)))) rfl
            simpa [hm1] using this
          cases hb₀ : b₀
          · have hw' : w = (FreeGroup.of a₀)⁻¹ := by simp [hw_eq, hb₀]
            have hw1' : (PresentedGroup.of a₀ :
                PresentedGroup ({w ^ m} : Set (FreeGroup (Fin k))))⁻¹ = 1 := by
              change PresentedGroup.mk _ (FreeGroup.of a₀)⁻¹ = 1
              rwa [← hw']
            exact inv_eq_one.mp hw1'
          · have hw' : w = FreeGroup.of a₀ := by simp [hw_eq, hb₀]
            change PresentedGroup.mk _ (FreeGroup.of a₀) = 1
            rwa [← hw']
        obtain ⟨u, rfl⟩ := PresentedGroup.mk_surjective _ g
        obtain ⟨n, hn⟩ := hmk_zpow u
        rw [← hn, hof1, one_zpow]
      · intro g _ _
        exact isCyclic_of_injective (Subgroup.subtype _) Subtype.val_injective

/-- For a word `w` with `L = w.toWord.length ≥ 2`, cyclically reduced, not a proper power, and
every generator of `Fin k` occurring in `w`, there must be at least two distinct generators
(`2 ≤ k`), i.e., for any `t : Fin k` there exists `x : Fin k` with `x ≠ t`. -/
theorem exists_ne_of_two_le_length {k : ℕ} {w : FreeGroup (Fin k)}
    (hcr : FreeGroup.IsCyclicallyReduced w.toWord) (hL : 2 ≤ w.toWord.length)
    (hnp : ¬ Group.IsProperPower w) (t : Fin k) :
    ∃ x : Fin k, x ≠ t := by
  by_contra hno
  push Not at hno
  cases htw : w.toWord with
  | nil => rw [htw] at hL; simp at hL
  | cons p tl =>
    rcases p with ⟨a, b⟩
    have hat : a = t := hno a
    subst hat
    have hall_eq : ∀ q ∈ tl, q = (a, b) := by
      have hred : FreeGroup.IsReduced ((a, b) :: tl) := htw ▸ hcr.1
      clear htw hL hnp hcr
      induction tl generalizing b with
      | nil => intro q hq; simp at hq
      | cons q tl' ih =>
        rcases q with ⟨qa, qb⟩
        have hqa : qa = a := hno qa
        subst hqa
        rw [FreeGroup.IsReduced, List.isChain_cons_cons] at hred
        have hqb : qb = b := (hred.1 rfl).symm
        subst hqb
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr'
        · rfl
        · exact ih qb hred.2 r hr'
    have hrep : (a, b) :: tl = List.replicate ((a, b) :: tl).length (a, b) := by
      apply List.ext_getElem (by simp)
      intro i hi _
      rw [List.getElem_replicate]
      cases i with
      | zero => rfl
      | succ j => exact hall_eq _ (List.getElem_mem _)
    have hw_pow : w = (if b then FreeGroup.of a else (FreeGroup.of a)⁻¹) ^ w.toWord.length := by
      have haux : ∀ n : ℕ, FreeGroup.mk (List.replicate n (a, b)) =
          (if b then FreeGroup.of a else (FreeGroup.of a)⁻¹) ^ n := by
        intro n
        induction n with
        | zero => rfl
        | succ n ihn =>
          rw [List.replicate_succ, pow_succ']
          have hc : FreeGroup.mk ((a, b) :: List.replicate n (a, b)) =
              (if b then FreeGroup.of a else (FreeGroup.of a)⁻¹) *
                FreeGroup.mk (List.replicate n (a, b)) := by cases b <;> rfl
          rw [hc, ihn]
      conv_lhs => rw [← FreeGroup.mk_toWord (x := w)]
      rw [htw]
      conv_lhs => rw [hrep]
      rw [haux]
    exact hnp (Group.isProperPower_iff.mpr ⟨_, w.toWord.length, hL, hw_pow⟩)

/-- Lifting a list of indexed letters `K : List (({x // x ≠ t} × ℤ) × Bool)` into `FreeGroup Z`
given integer interval bounds `lo, hi`. -/
private def liftIndexedList {α : Type*} {t : α} (lo hi : {x : α // x ≠ t} → ℤ) :
    ∀ K : List (({x : α // x ≠ t} × ℤ) × Bool),
      (∀ p ∈ K, lo p.1.1 ≤ p.1.2 ∧ p.1.2 ≤ hi p.1.1) →
      FreeGroup (Σ x : {x : α // x ≠ t}, {i : ℤ // lo x ≤ i ∧ i ≤ hi x})
  | [], _ => 1
  | ((x, i), b) :: K, hK =>
      let z : Σ x : {x : α // x ≠ t}, {i : ℤ // lo x ≤ i ∧ i ≤ hi x} :=
        ⟨x, ⟨i, hK ((x, i), b) (List.mem_cons_self ..)⟩⟩
      (if b then FreeGroup.of z else (FreeGroup.of z)⁻¹) *
        liftIndexedList lo hi K (fun q hq ↦ hK q (List.mem_cons_of_mem _ hq))

private lemma map_liftIndexedList {α : Type*} {t : α} (lo hi : {x : α // x ≠ t} → ℤ)
    (K : List (({x : α // x ≠ t} × ℤ) × Bool))
    (hK : ∀ p ∈ K, lo p.1.1 ≤ p.1.2 ∧ p.1.2 ≤ hi p.1.1) :
    FreeGroup.map (fun z : Σ x : {x : α // x ≠ t}, {i : ℤ // lo x ≤ i ∧ i ≤ hi x} ↦
      (z.1, z.2.1)) (liftIndexedList lo hi K hK) = FreeGroup.mk K := by
  induction K with
  | nil => rfl
  | cons p K ih =>
    rcases p with ⟨⟨x, i⟩, b⟩
    rw [liftIndexedList, map_mul, ih]
    cases b <;> rfl

/-- Lifting a list of indexed letters avoiding `z₀` into `FreeGroup {z : Z // z ≠ z₀}`. -/
private def liftIndexedListNe {α : Type*} {t : α} (lo hi : {x : α // x ≠ t} → ℤ)
    (z₀ : Σ x : {x : α // x ≠ t}, {i : ℤ // lo x ≤ i ∧ i ≤ hi x}) :
    ∀ K : List (({x : α // x ≠ t} × ℤ) × Bool),
      (∀ p ∈ K, p.1.1 ≠ z₀.1) →
      (∀ p ∈ K, lo p.1.1 ≤ p.1.2 ∧ p.1.2 ≤ hi p.1.1) →
      FreeGroup {z : Σ x : {x : α // x ≠ t}, {i : ℤ // lo x ≤ i ∧ i ≤ hi x} // z ≠ z₀}
  | [], _, _ => 1
  | ((x, i), b) :: K, hne, hK =>
      let z : Σ x : {x : α // x ≠ t}, {i : ℤ // lo x ≤ i ∧ i ≤ hi x} :=
        ⟨x, ⟨i, hK ((x, i), b) (List.mem_cons_self ..)⟩⟩
      let hz : z ≠ z₀ := fun h ↦
        hne ((x, i), b) (List.mem_cons_self ..) (congrArg Sigma.fst h)
      (if b then FreeGroup.of ⟨z, hz⟩ else (FreeGroup.of ⟨z, hz⟩)⁻¹) *
        liftIndexedListNe lo hi z₀ K
          (fun q hq ↦ hne q (List.mem_cons_of_mem _ hq))
          (fun q hq ↦ hK q (List.mem_cons_of_mem _ hq))

private lemma map_liftIndexedListNe {α : Type*} {t : α} (lo hi : {x : α // x ≠ t} → ℤ)
    (z₀ : Σ x : {x : α // x ≠ t}, {i : ℤ // lo x ≤ i ∧ i ≤ hi x})
    (K : List (({x : α // x ≠ t} × ℤ) × Bool))
    (hne : ∀ p ∈ K, p.1.1 ≠ z₀.1)
    (hK : ∀ p ∈ K, lo p.1.1 ≤ p.1.2 ∧ p.1.2 ≤ hi p.1.1) :
    FreeGroup.map
      (fun z : {z : Σ x : {x : α // x ≠ t}, {i : ℤ // lo x ≤ i ∧ i ≤ hi x} // z ≠ z₀} ↦
        (z.1.1, z.1.2.1))
      (liftIndexedListNe lo hi z₀ K hne hK) = FreeGroup.mk K := by
  induction K with
  | nil => rfl
  | cons p K ih =>
    rcases p with ⟨⟨x, i⟩, b⟩
    rw [liftIndexedListNe, map_mul, ih]
    cases b <;> rfl

/-- **Case 1 (Zero Exponent Sum)**: Given the strong induction hypothesis for all words of length
`< L`, if `w : FreeGroup (Fin k)` is cyclically reduced, not a proper power, `t : Fin k` occurs in
`w`, `expSum t w = 0`, and `(rsRewrite t w).toWord.length < L`, then `MagnusIndProp k w m` holds.

Notice that we do not require `w.toWord.length = L` — we only require
`(rsRewrite t w).toWord.length < L`, so that Case 2 can also invoke this lemma directly on the
cyclically reduced image of `magnusSubst' x y α β w`. -/
theorem magnusIndProp_zero_expSum {L : ℕ}
    (ih : ∀ L' < L, ∀ (k : ℕ) (w : FreeGroup (Fin k)) (m : ℕ),
      FreeGroup.IsCyclicallyReduced w.toWord → w.toWord.length = L' →
      w ≠ 1 → ¬ Group.IsProperPower w → 1 ≤ m → MagnusIndProp k w m)
    {k : ℕ} {w : FreeGroup (Fin k)} {m : ℕ} {t : Fin k}
    (hcr : FreeGroup.IsCyclicallyReduced w.toWord)
    (ht : t ∈ w.toWord.map Prod.fst)
    (hnon_t : ∃ x ∈ w.toWord.map Prod.fst, x ≠ t)
    (hw0 : FreeGroup.expSum t w = 0)
    (hnp : ¬ Group.IsProperPower w) (hm : 1 ≤ m)
    (hshort : (FreeGroup.rsRewrite t w).toWord.length < L) :
    MagnusIndProp k w m := by
  set w₁ := FreeGroup.rsRewrite t w
  have hw₁_tw : w₁.toWord = FreeGroup.rsRewriteList t 0 w.toWord :=
    FreeGroup.toWord_rsRewrite_of_isCyclicallyReduced t hcr hw0
  have hcr₁ : FreeGroup.IsCyclicallyReduced w₁.toWord := by
    rw [hw₁_tw]; exact FreeGroup.isCyclicallyReduced_rsRewriteList t hcr hw0
  have hnp₁ : ¬ Group.IsProperPower w₁ := FreeGroup.not_isProperPower_rsRewrite t hw0 hnp
  have hne₁ : w₁ ≠ 1 := Group.ne_one_of_not_isProperPower hnp₁
  -- General HNN realization lemma for any `x₀ ≠ t` occurring in `w₁` and bounds `lo, hi`:
  have hHNN : ∀ (x₀ : {x : Fin k // x ≠ t}) (lo hi : {x : Fin k // x ≠ t} → ℤ),
      (∀ x, lo x ≤ hi x) →
      (∀ p ∈ w₁.toWord, lo p.1.1 ≤ p.1.2 ∧ p.1.2 ≤ hi p.1.1) →
      ((x₀, lo x₀) ∈ w₁.toWord.map Prod.fst) →
      ((x₀, hi x₀) ∈ w₁.toWord.map Prod.fst) →
      let Z := Σ x : {x : Fin k // x ≠ t}, {i : ℤ // lo x ≤ i ∧ i ≤ hi x}
      ∃ (wZ : FreeGroup Z),
        (FreeGroup.map (fun z : Z ↦ (z.1, z.2.1)) wZ = w₁) ∧
        (∃ (A B : Subgroup (PresentedGroup ({wZ ^ m} : Set (FreeGroup Z)))) (φ : A ≃* B)
           (eG : PresentedGroup ({w ^ m} : Set (FreeGroup (Fin k))) ≃*
             HNNExtension (PresentedGroup ({wZ ^ m} : Set (FreeGroup Z))) A B φ),
          (∀ z : Z, eG.symm (HNNExtension.of (PresentedGroup.of z)) =
            PresentedGroup.of t ^ z.2.1 * PresentedGroup.of z.1.1 *
              (PresentedGroup.of t ^ z.2.1)⁻¹) ∧
          (eG.symm HNNExtension.t = PresentedGroup.of t) ∧
          (∀ a ∈ A, IsOfFinOrder a → a = 1) ∧
          (∀ b ∈ B, IsOfFinOrder b → b = 1) ∧
          (∀ z₀ ∈ wZ.toWord.map Prod.fst,
            Function.Injective (FreeGroup.lift fun z : {z : Z // z ≠ z₀} ↦
              (PresentedGroup.of z.1 : PresentedGroup ({wZ ^ m} : Set (FreeGroup Z))))) ∧
          (m = 1 → ∀ h : PresentedGroup ({wZ ^ m} : Set (FreeGroup Z)),
            IsOfFinOrder h → h = 1) ∧
          (∀ h : PresentedGroup ({wZ ^ m} : Set (FreeGroup Z)),
            h ≠ 1 → IsOfFinOrder h → IsCyclic (Subgroup.centralizer ({h} : Set _)))) := by
    intro x₀ lo hi hle hbounds hmem_lo hmem_hi
    let Z := Σ x : {x : Fin k // x ≠ t}, {i : ℤ // lo x ≤ i ∧ i ≤ hi x}
    let emb : Z → {x : Fin k // x ≠ t} × ℤ := fun z ↦ (z.1, z.2.1)
    have hemb_inj : Function.Injective emb := by
      rintro ⟨x₁, ⟨i₁, _⟩⟩ ⟨x₂, ⟨i₂, _⟩⟩ h
      have hx : x₁ = x₂ := congrArg Prod.fst h
      have hi' : i₁ = i₂ := congrArg Prod.snd h
      subst hx; subst hi'; rfl
    let wZ : FreeGroup Z := liftIndexedList lo hi w₁.toWord hbounds
    have hwZ_map : FreeGroup.map emb wZ = w₁ := by
      rw [map_liftIndexedList, FreeGroup.mk_toWord]
    have htwZ : w₁.toWord = wZ.toWord.map (Prod.map emb id) := by
      rw [← hwZ_map]; exact FreeGroup.toWord_map_of_injective hemb_inj wZ
    have hcrZ : FreeGroup.IsCyclicallyReduced wZ.toWord := by
      refine ⟨FreeGroup.isReduced_toWord, ?_⟩
      intro u hu v hv hfst
      have hu' : Prod.map emb id u ∈ w₁.toWord.getLast? := by
        rw [htwZ]
        cases hL : wZ.toWord with
        | nil => rw [hL] at hu; simp at hu
        | cons hd tl =>
          rw [hL, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.mem_some_iff] at hu
          have hne_m : (hd :: tl).map (Prod.map emb id) ≠ [] := by simp
          rw [List.getLast?_eq_some_getLast hne_m, Option.mem_some_iff, List.getLast_map hne_m, hu]
      have hv' : Prod.map emb id v ∈ w₁.toWord.head? := by
        rw [htwZ]
        cases hL : wZ.toWord with
        | nil => rw [hL] at hv; simp at hv
        | cons hd tl =>
          rw [hL] at hv
          simp only [List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at hv ⊢
          rw [hv]
      exact hcr₁.2 _ hu' _ hv' (congrArg emb hfst)
    have hlenZ : wZ.toWord.length < L := by
      have : wZ.toWord.length = w₁.toWord.length := by rw [htwZ, List.length_map]
      omega
    have hneZ : wZ ≠ 1 := by
      intro h0; apply hne₁; rw [← hwZ_map, h0, map_one]
    have hnpZ : ¬ Group.IsProperPower wZ := fun hpp ↦
      hnp₁ (hwZ_map ▸ hpp.map (FreeGroup.map emb))
    let instFintypeIcc : ∀ x : {x : Fin k // x ≠ t}, Fintype {i : ℤ // lo x ≤ i ∧ i ≤ hi x} :=
      fun x ↦
        have hlo_hi : lo x ≤ hi x := hle x
        let eqv : Fin ((hi x - lo x).toNat + 1) ≃ {i : ℤ // lo x ≤ i ∧ i ≤ hi x} :=
          { toFun := fun ⟨j, hj⟩ ↦ ⟨lo x + (j : ℤ), by omega, by omega⟩
            invFun := fun ⟨i, h1, h2⟩ ↦ ⟨(i - lo x).toNat, by omega⟩
            left_inv := fun ⟨j, hj⟩ ↦ by apply Fin.ext; dsimp; omega
            right_inv := fun ⟨i, h1, h2⟩ ↦ by apply Subtype.ext; dsimp; omega }
        Fintype.ofEquiv (Fin ((hi x - lo x).toNat + 1)) eqv
    let instFintypeZ : Fintype Z := @Sigma.instFintype _ _ instFintypeIcc inferInstance
    let eZ : Z ≃ Fin (@Fintype.card Z instFintypeZ) := @Fintype.equivFin Z instFintypeZ
    let kZ := @Fintype.card Z instFintypeZ
    let wZ' : FreeGroup (Fin kZ) := FreeGroup.freeGroupCongr eZ wZ
    have htwZ' : wZ'.toWord = wZ.toWord.map (Prod.map eZ id) :=
      FreeGroup.toWord_freeGroupCongr eZ wZ
    have hcrZ' : FreeGroup.IsCyclicallyReduced wZ'.toWord := by
      rw [htwZ']; exact FreeGroup.isCyclicallyReduced_map_prod_id eZ.injective hcrZ
    have hlenZ' : wZ'.toWord.length < L := by
      rw [htwZ', List.length_map]; exact hlenZ
    have hneZ' : wZ' ≠ 1 := fun h0 ↦
      hneZ ((FreeGroup.freeGroupCongr eZ).injective (by simpa [wZ'] using h0))
    have hnpZ' : ¬ Group.IsProperPower wZ' := fun hpp ↦ hnpZ <| by
      rw [← (FreeGroup.freeGroupCongr eZ).symm_apply_apply wZ]
      exact hpp.map (FreeGroup.freeGroupCongr eZ).symm.toMonoidHom
    have hindZ' : MagnusIndProp kZ wZ' m :=
      ih wZ'.toWord.length hlenZ' kZ wZ' m hcrZ' rfl hneZ' hnpZ' hm
    let H := PresentedGroup ({wZ ^ m} : Set (FreeGroup Z))
    let ψZ : H ≃* PresentedGroup ({wZ' ^ m} : Set (FreeGroup (Fin kZ))) :=
      (equivPresentedGroup ({wZ ^ m} : Set (FreeGroup Z)) eZ).trans
        (equivOfNormalClosureEq (by
          have himg : FreeGroup.freeGroupCongr eZ '' ({wZ ^ m} : Set _) = ({wZ' ^ m} : Set _) := by
            simp [Set.image_singleton, wZ', map_pow]
          rw [himg]))
    have hψZ_of : ∀ z : Z, ψZ (PresentedGroup.of z) = PresentedGroup.of (eZ z) := fun z ↦ by
      change equivOfNormalClosureEq _ (equivPresentedGroup _ eZ (PresentedGroup.of z)) = _
      rw [equivPresentedGroup_apply_of]
      exact equivOfNormalClosureEq_mk _ (FreeGroup.of (eZ z))
    rcases hindZ' with ⟨hFZ', hTZ', hCZ'⟩
    have hFZ : ∀ z₀ ∈ wZ.toWord.map Prod.fst,
        Function.Injective (FreeGroup.lift fun z : {z : Z // z ≠ z₀} ↦
          (PresentedGroup.of z.1 : H)) := by
      intro z₀ hz₀
      have hz₀' : eZ z₀ ∈ wZ'.toWord.map Prod.fst := by
        rw [htwZ']
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz₀
        exact List.mem_map.mpr ⟨Prod.map eZ id p, List.mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩
      let φz : {z : Z // z ≠ z₀} ≃ {j : Fin kZ // j ≠ eZ z₀} :=
        { toFun := fun ⟨z, hz⟩ ↦ ⟨eZ z, fun h ↦ hz (eZ.injective h)⟩
          invFun := fun ⟨j, hj⟩ ↦ ⟨eZ.symm j, fun h ↦ hj (by rw [← h, eZ.apply_symm_apply])⟩
          left_inv := fun ⟨z, _⟩ ↦ Subtype.ext (eZ.symm_apply_apply z)
          right_inv := fun ⟨j, _⟩ ↦ Subtype.ext (eZ.apply_symm_apply j) }
      have hcomp : ψZ.toMonoidHom.comp (FreeGroup.lift fun z : {z : Z // z ≠ z₀} ↦
          (PresentedGroup.of z.1 : H)) =
          (FreeGroup.lift fun j : {j : Fin kZ // j ≠ eZ z₀} ↦
            (PresentedGroup.of j.1 : PresentedGroup ({wZ' ^ m} : Set _))).comp
            (FreeGroup.freeGroupCongr φz).toMonoidHom := by
        apply FreeGroup.ext_hom; intro z
        simp [φz, hψZ_of]
      have hinj_comp : Function.Injective
          (ψZ ∘ FreeGroup.lift fun z : {z : Z // z ≠ z₀} ↦ (PresentedGroup.of z.1 : H)) := by
        change Function.Injective (ψZ.toMonoidHom.comp _)
        rw [hcomp]
        exact (hFZ' (eZ z₀) hz₀').comp (FreeGroup.freeGroupCongr φz).injective
      exact Function.Injective.of_comp hinj_comp
    have hTZ : m = 1 → ∀ h : H, IsOfFinOrder h → h = 1 :=
      fun hm1 h hh ↦ eq_one_of_isOfFinOrder_of_mulEquiv ψZ.symm (hTZ' hm1) hh
    have hCZ : ∀ h : H, h ≠ 1 → IsOfFinOrder h → IsCyclic (Subgroup.centralizer ({h} : Set H)) :=
      fun h hh ht ↦ isCyclic_centralizer_of_isOfFinOrder_of_mulEquiv ψZ.symm hCZ' hh ht
    let z_lo : Z := ⟨x₀, ⟨lo x₀, le_refl _, hle x₀⟩⟩
    let z_hi : Z := ⟨x₀, ⟨hi x₀, hle x₀, le_refl _⟩⟩
    have hz_lo_mem : z_lo ∈ wZ.toWord.map Prod.fst := by
      have hmem' : (x₀, lo x₀) ∈ (wZ.toWord.map (Prod.map emb id)).map Prod.fst :=
        htwZ ▸ hmem_lo
      obtain ⟨p, hp, hpf⟩ := List.mem_map.mp hmem'
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact List.mem_map.mpr ⟨q, hq, hemb_inj hpf⟩
    have hz_hi_mem : z_hi ∈ wZ.toWord.map Prod.fst := by
      have hmem' : (x₀, hi x₀) ∈ (wZ.toWord.map (Prod.map emb id)).map Prod.fst :=
        htwZ ▸ hmem_hi
      obtain ⟨p, hp, hpf⟩ := List.mem_map.mp hmem'
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact List.mem_map.mpr ⟨q, hq, hemb_inj hpf⟩
    let Z_A := {z : Z // z.2.1 < hi z.1}
    let Z_B := {z : Z // lo z.1 < z.2.1}
    let fA : FreeGroup Z_A →* H := FreeGroup.lift fun z ↦ PresentedGroup.of z.1
    let fB : FreeGroup Z_B →* H := FreeGroup.lift fun z ↦ PresentedGroup.of z.1
    have hfA_inj : Function.Injective fA := by
      let inclA : Z_A → {z : Z // z ≠ z_hi} := fun z ↦
        ⟨z.1, fun h ↦ by
          have : z.1.2.1 = hi z.1.1 := by rw [h]
          exact ne_of_lt z.2 this⟩
      have hinclA : Function.Injective inclA := fun z₁ z₂ h ↦
        Subtype.ext (congrArg (fun u : {z : Z // z ≠ z_hi} ↦ u.1) h)
      have hcomp : fA = (FreeGroup.lift fun z : {z : Z // z ≠ z_hi} ↦
          (PresentedGroup.of z.1 : H)).comp (FreeGroup.map inclA) := by
        apply FreeGroup.ext_hom; intro z; simp [fA, inclA]
      rw [hcomp]
      exact (hFZ z_hi hz_hi_mem).comp (FreeGroup.map_injective hinclA)
    have hfB_inj : Function.Injective fB := by
      let inclB : Z_B → {z : Z // z ≠ z_lo} := fun z ↦
        ⟨z.1, fun h ↦ by
          have : z.1.2.1 = lo z.1.1 := by rw [h]
          exact ne_of_gt z.2 this⟩
      have hinclB : Function.Injective inclB := fun z₁ z₂ h ↦
        Subtype.ext (congrArg (fun u : {z : Z // z ≠ z_lo} ↦ u.1) h)
      have hcomp : fB = (FreeGroup.lift fun z : {z : Z // z ≠ z_lo} ↦
          (PresentedGroup.of z.1 : H)).comp (FreeGroup.map inclB) := by
        apply FreeGroup.ext_hom; intro z; simp [fB, inclB]
      rw [hcomp]
      exact (hFZ z_lo hz_lo_mem).comp (FreeGroup.map_injective hinclB)
    let A : Subgroup H := fA.range
    let B : Subgroup H := fB.range
    let eA : FreeGroup Z_A ≃* A := MonoidHom.ofInjective hfA_inj
    let eB : FreeGroup Z_B ≃* B := MonoidHom.ofInjective hfB_inj
    let σ : Z_A ≃ Z_B :=
      { toFun := fun ⟨⟨x, ⟨i, h1, h2⟩⟩, hlt⟩ ↦
          have hlt' : i < hi x := hlt
          ⟨⟨x, ⟨i + 1, by omega, by omega⟩⟩, by dsimp; omega⟩
        invFun := fun ⟨⟨x, ⟨i, h1, h2⟩⟩, hgt⟩ ↦
          have hgt' : lo x < i := hgt
          ⟨⟨x, ⟨i - 1, by omega, by omega⟩⟩, by dsimp; omega⟩
        left_inv := fun ⟨⟨x, ⟨i, _, _⟩⟩, _⟩ ↦ by ext <;> simp
        right_inv := fun ⟨⟨x, ⟨i, _, _⟩⟩, _⟩ ↦ by ext <;> simp }
    let φ : A ≃* B := (eA.symm.trans (FreeGroup.freeGroupCongr σ)).trans eB
    have heA_of : ∀ zA : Z_A, (eA (FreeGroup.of zA) : H) = PresentedGroup.of zA.1 := fun zA ↦ by
      change fA (FreeGroup.of zA) = PresentedGroup.of zA.1
      exact FreeGroup.lift_apply_of
    have heB_of : ∀ zB : Z_B, (eB (FreeGroup.of zB) : H) = PresentedGroup.of zB.1 := fun zB ↦ by
      change fB (FreeGroup.of zB) = PresentedGroup.of zB.1
      exact FreeGroup.lift_apply_of
    have hφ_of : ∀ (x : {x : Fin k // x ≠ t}) (i : ℤ) (h1 : lo x ≤ i) (hlt : i < hi x),
        (φ ⟨PresentedGroup.of ⟨x, ⟨i, h1, le_of_lt hlt⟩⟩,
          ⟨FreeGroup.of ⟨⟨x, ⟨i, h1, le_of_lt hlt⟩⟩, hlt⟩, by simp [fA]⟩⟩ : H) =
          PresentedGroup.of ⟨x, ⟨i + 1, by omega, by omega⟩⟩ := by
      intro x i h1 hlt
      let zA : Z_A := ⟨⟨x, ⟨i, h1, le_of_lt hlt⟩⟩, hlt⟩
      change (eB (FreeGroup.freeGroupCongr σ (eA.symm (eA (FreeGroup.of zA)))) : H) = _
      rw [eA.symm_apply_apply, FreeGroup.freeGroupCongr_apply, FreeGroup.map.of, heB_of]
      rfl
    have hA_tf : ∀ a ∈ A, IsOfFinOrder a → a = 1 := by
      intro a ha hfin
      have hfin' : IsOfFinOrder (⟨a, ha⟩ : A) := by
        rw [isOfFinOrder_iff_pow_eq_one] at hfin ⊢
        obtain ⟨n, hn, hpow⟩ := hfin
        exact ⟨n, hn, Subtype.ext (by simpa using hpow)⟩
      have h0 : eA.symm ⟨a, ha⟩ = 1 :=
        FreeGroup.eq_one_of_isOfFinOrder (eA.symm.toMonoidHom.isOfFinOrder hfin')
      have h1' : (⟨a, ha⟩ : A) = 1 := eA.symm.injective (by simp [h0])
      exact congrArg Subtype.val h1'
    have hB_tf : ∀ b ∈ B, IsOfFinOrder b → b = 1 := by
      intro b hb hfin
      have hfin' : IsOfFinOrder (⟨b, hb⟩ : B) := by
        rw [isOfFinOrder_iff_pow_eq_one] at hfin ⊢
        obtain ⟨n, hn, hpow⟩ := hfin
        exact ⟨n, hn, Subtype.ext (by simpa using hpow)⟩
      have h0 : eB.symm ⟨b, hb⟩ = 1 :=
        FreeGroup.eq_one_of_isOfFinOrder (eB.symm.toMonoidHom.isOfFinOrder hfin')
      have h1' : (⟨b, hb⟩ : B) = 1 := eB.symm.injective (by simp [h0])
      exact congrArg Subtype.val h1'
    let G := PresentedGroup ({w ^ m} : Set (FreeGroup (Fin k)))
    let fG : Fin k → HNNExtension H A B φ := fun a ↦
      if h : a = t then HNNExtension.t
      else HNNExtension.t ^ (-(lo ⟨a, h⟩)) *
        HNNExtension.of (PresentedGroup.of ⟨⟨a, h⟩, ⟨lo ⟨a, h⟩, le_refl _, hle ⟨a, h⟩⟩⟩) *
        HNNExtension.t ^ (lo ⟨a, h⟩)
    have hconj_HNN : ∀ z : Z,
        HNNExtension.t ^ z.2.1 * fG z.1.1 * (HNNExtension.t ^ z.2.1)⁻¹ =
          HNNExtension.of (PresentedGroup.of z) := by
      rintro ⟨x, ⟨i, h1, h2⟩⟩
      have hd_eq : i = lo x + ((i - lo x).toNat : ℤ) := by omega
      have hstep : ∀ (d : ℕ) (hd : lo x + (d : ℤ) ≤ hi x),
          HNNExtension.t ^ (lo x + (d : ℤ)) * fG x.1 * (HNNExtension.t ^ (lo x + (d : ℤ)))⁻¹ =
            HNNExtension.of (PresentedGroup.of ⟨x, ⟨lo x + d, by omega, hd⟩⟩) := by
        intro d
        induction d with
        | zero =>
          intro _
          simp only [Nat.cast_zero, add_zero, fG, x.2, ↓reduceDIte]
          group
        | succ d ihd =>
          intro hd
          have hd' : lo x + (d : ℤ) < hi x := by omega
          have hprev := ihd (le_of_lt hd')
          have hrel := HNNExtension.equiv_eq_conj (φ := φ)
            ⟨PresentedGroup.of ⟨x, ⟨lo x + d, by omega, le_of_lt hd'⟩⟩,
              ⟨FreeGroup.of ⟨⟨x, ⟨lo x + d, by omega, le_of_lt hd'⟩⟩, hd'⟩, by simp [fA]⟩⟩
          have hφ_eq := hφ_of x (lo x + d) (by omega) hd'
          have hcast : lo x + ((d + 1 : ℕ) : ℤ) = 1 + (lo x + (d : ℤ)) := by push_cast; ring
          have hcast' : lo x + (d : ℤ) + 1 = lo x + ((d + 1 : ℕ) : ℤ) := by push_cast; ring
          calc
            HNNExtension.t ^ (lo x + ((d + 1 : ℕ) : ℤ)) * fG x.1 *
                (HNNExtension.t ^ (lo x + ((d + 1 : ℕ) : ℤ)))⁻¹
                = HNNExtension.t *
                    (HNNExtension.t ^ (lo x + (d : ℤ)) * fG x.1 *
                      (HNNExtension.t ^ (lo x + (d : ℤ)))⁻¹) *
                    HNNExtension.t⁻¹ := by
                  rw [hcast, zpow_add, zpow_one]; group
            _ = HNNExtension.t *
                  HNNExtension.of (PresentedGroup.of ⟨x, ⟨lo x + d, by omega, le_of_lt hd'⟩⟩) *
                  HNNExtension.t⁻¹ := by rw [hprev]
            _ = HNNExtension.of (φ ⟨PresentedGroup.of ⟨x, ⟨lo x + d, by omega, le_of_lt hd'⟩⟩,
                  ⟨FreeGroup.of ⟨⟨x, ⟨lo x + d, by omega, le_of_lt hd'⟩⟩, hd'⟩,
                    by simp [fA]⟩⟩ : H) :=
                  hrel.symm
            _ = HNNExtension.of (PresentedGroup.of ⟨x, ⟨lo x + d + 1, by omega, by omega⟩⟩) := by
                  rw [hφ_eq]
            _ = HNNExtension.of
                  (PresentedGroup.of ⟨x, ⟨lo x + ((d + 1 : ℕ) : ℤ), by omega, hd⟩⟩) := by
                  congr 3; exact Subtype.ext hcast'
      have hres := hstep (i - lo x).toNat (by omega)
      convert hres using 2
      · rw [← hd_eq]
      · rw [← hd_eq]
      · congr 2; exact Subtype.ext hd_eq
    have hfG_w : FreeGroup.lift fG w =
        HNNExtension.of (PresentedGroup.mk ({wZ ^ m} : Set (FreeGroup Z)) wZ) := by
      have hcomp : (FreeGroup.lift fG).comp ((FreeGroup.rsEval t).comp (FreeGroup.map emb)) =
          HNNExtension.of.comp (PresentedGroup.mk ({wZ ^ m} : Set (FreeGroup Z))) := by
        apply FreeGroup.ext_hom
        intro z
        change FreeGroup.lift fG (FreeGroup.rsEval t (FreeGroup.map emb (FreeGroup.of z))) =
          HNNExtension.of (PresentedGroup.of z)
        rw [FreeGroup.map.of]
        dsimp only [emb]
        rw [FreeGroup.rsEval_of, map_mul, map_mul, map_inv, map_zpow, FreeGroup.lift_apply_of,
          FreeGroup.lift_apply_of]
        have hft : fG t = HNNExtension.t := by simp [fG]
        rw [hft]
        exact hconj_HNN z
      have hw_eq : FreeGroup.rsEval t (FreeGroup.map emb wZ) = w := by
        rw [hwZ_map, FreeGroup.rsEval_rsRewrite_of_expSum_eq_zero t hw0]
      rw [← hw_eq, ← MonoidHom.comp_apply (FreeGroup.rsEval t),
        ← MonoidHom.comp_apply (FreeGroup.lift fG), hcomp, MonoidHom.comp_apply]
    have hfG_rel : ∀ r ∈ ({w ^ m} : Set (FreeGroup (Fin k))), FreeGroup.lift fG r = 1 := by
      rintro _ rfl
      rw [map_pow, hfG_w, ← map_pow, ← map_pow, PresentedGroup.one_of_mem rfl, map_one]
    let toHNN : G →* HNNExtension H A B φ := PresentedGroup.toGroup hfG_rel
    let fH : Z → G := fun z ↦
      PresentedGroup.of t ^ z.2.1 * PresentedGroup.of z.1.1 * (PresentedGroup.of t ^ z.2.1)⁻¹
    have hfH_comp : FreeGroup.lift fH =
        (PresentedGroup.mk ({w ^ m} : Set (FreeGroup (Fin k)))).comp
          ((FreeGroup.rsEval t).comp (FreeGroup.map emb)) := by
      apply FreeGroup.ext_hom
      intro z
      simp [fH, emb, PresentedGroup.of]
    have hfH_rel : ∀ r ∈ ({wZ ^ m} : Set (FreeGroup Z)), FreeGroup.lift fH r = 1 := by
      rintro _ rfl
      rw [map_pow, hfH_comp, MonoidHom.comp_apply, MonoidHom.comp_apply, hwZ_map,
        FreeGroup.rsEval_rsRewrite_of_expSum_eq_zero t hw0, ← map_pow,
        PresentedGroup.one_of_mem rfl]
    let fromH : H →* G := PresentedGroup.toGroup hfH_rel
    have hHNN_rel : ∀ a : A, PresentedGroup.of t * fromH a.1 * (PresentedGroup.of t)⁻¹ =
        fromH (φ a).1 := by
      intro a
      obtain ⟨u, rfl⟩ := eA.surjective a
      induction u using FreeGroup.induction_on with
      | one => simp
      | of zA =>
        rcases zA with ⟨⟨x, ⟨i, h1, h2⟩⟩, hlt⟩
        have hlt' : i < hi x := hlt
        have heA_val : (eA (FreeGroup.of ⟨⟨x, ⟨i, h1, h2⟩⟩, hlt⟩) : H) =
            PresentedGroup.of ⟨x, ⟨i, h1, h2⟩⟩ := heA_of _
        have hφ_val : (φ (eA (FreeGroup.of ⟨⟨x, ⟨i, h1, h2⟩⟩, hlt⟩)) : H) =
            PresentedGroup.of ⟨x, ⟨i + 1, by omega, by omega⟩⟩ := by
          change (eB (FreeGroup.freeGroupCongr σ (eA.symm (eA (FreeGroup.of _)))) : H) = _
          rw [eA.symm_apply_apply, FreeGroup.freeGroupCongr_apply, FreeGroup.map.of, heB_of]
          rfl
        rw [heA_val, hφ_val]
        change PresentedGroup.of t * PresentedGroup.toGroup hfH_rel (PresentedGroup.of _) *
          (PresentedGroup.of t)⁻¹ = PresentedGroup.toGroup hfH_rel (PresentedGroup.of _)
        rw [PresentedGroup.toGroup.of, PresentedGroup.toGroup.of]
        dsimp only [fH]
        have hadd : (PresentedGroup.of t : G) ^ (i + 1) =
            PresentedGroup.of t * PresentedGroup.of t ^ i := by
          rw [add_comm, zpow_add, zpow_one]
        rw [hadd]; group
      | inv_of zA =>
        rcases zA with ⟨⟨x, ⟨i, h1, h2⟩⟩, hlt⟩
        have hlt' : i < hi x := hlt
        have heA_val : (eA (FreeGroup.of ⟨⟨x, ⟨i, h1, h2⟩⟩, hlt⟩)⁻¹ : H) =
            (PresentedGroup.of ⟨x, ⟨i, h1, h2⟩⟩)⁻¹ := by
          rw [map_inv, Subgroup.coe_inv, heA_of]
        have hφ_val : (φ (eA (FreeGroup.of ⟨⟨x, ⟨i, h1, h2⟩⟩, hlt⟩)⁻¹) : H) =
            (PresentedGroup.of ⟨x, ⟨i + 1, by omega, by omega⟩⟩)⁻¹ := by
          rw [map_inv, map_inv, Subgroup.coe_inv]
          congr 1
          change (eB (FreeGroup.freeGroupCongr σ (eA.symm (eA (FreeGroup.of _)))) : H) = _
          rw [eA.symm_apply_apply, FreeGroup.freeGroupCongr_apply, FreeGroup.map.of, heB_of]
          rfl
        rw [heA_val, hφ_val, map_inv, map_inv]
        change PresentedGroup.of t * (PresentedGroup.toGroup hfH_rel (PresentedGroup.of _))⁻¹ *
          (PresentedGroup.of t)⁻¹ = (PresentedGroup.toGroup hfH_rel (PresentedGroup.of _))⁻¹
        rw [PresentedGroup.toGroup.of, PresentedGroup.toGroup.of]
        dsimp only [fH]
        have hadd : (PresentedGroup.of t : G) ^ (i + 1) =
            PresentedGroup.of t * PresentedGroup.of t ^ i := by
          rw [add_comm, zpow_add, zpow_one]
        rw [hadd]; group
      | mul u₁ u₂ ih₁ ih₂ =>
        simp only [map_mul, Subgroup.coe_mul] at ih₁ ih₂ ⊢
        calc
          PresentedGroup.of t * (fromH (eA u₁).1 * fromH (eA u₂).1) * (PresentedGroup.of t)⁻¹
              = (PresentedGroup.of t * fromH (eA u₁).1 * (PresentedGroup.of t)⁻¹) *
                  (PresentedGroup.of t * fromH (eA u₂).1 * (PresentedGroup.of t)⁻¹) := by group
          _ = fromH (φ (eA u₁)).1 * fromH (φ (eA u₂)).1 := by rw [ih₁, ih₂]
    let fromHNN : HNNExtension H A B φ →* G :=
      HNNExtension.lift fromH (PresentedGroup.of t) (fun a ↦ by
        rw [← hHNN_rel a]; group)
    let eG : G ≃* HNNExtension H A B φ :=
      MonoidHom.toMulEquiv toHNN fromHNN
        (by
          apply PresentedGroup.ext
          intro a
          change fromHNN (PresentedGroup.toGroup hfG_rel (PresentedGroup.of a)) =
            PresentedGroup.of a
          rw [PresentedGroup.toGroup.of]
          by_cases h : a = t
          · subst h; simp [fG, fromHNN]
          · simp only [fG, h, ↓reduceDIte, map_mul, map_zpow, fromHNN, HNNExtension.lift_t,
              HNNExtension.lift_of]
            change PresentedGroup.of t ^ (-lo ⟨a, h⟩) *
              PresentedGroup.toGroup hfH_rel (PresentedGroup.of _) *
              PresentedGroup.of t ^ lo ⟨a, h⟩ = PresentedGroup.of a
            rw [PresentedGroup.toGroup.of]
            dsimp only [fH]
            group)
        (by
          apply HNNExtension.hom_ext
          · apply PresentedGroup.ext
            intro z
            change toHNN (fromHNN (HNNExtension.of (PresentedGroup.of z))) =
              HNNExtension.of (PresentedGroup.of z)
            rw [HNNExtension.lift_of]
            change toHNN (PresentedGroup.toGroup hfH_rel (PresentedGroup.of z)) = _
            rw [PresentedGroup.toGroup.of]
            simp only [fH, map_mul, map_inv, map_zpow]
            have h1 : toHNN (PresentedGroup.of t) = HNNExtension.t := by
              change PresentedGroup.toGroup hfG_rel (PresentedGroup.of t) = _
              rw [PresentedGroup.toGroup.of]
              simp [fG]
            have h2 : toHNN (PresentedGroup.of z.1.1) = fG z.1.1 := by
              change PresentedGroup.toGroup hfG_rel (PresentedGroup.of z.1.1) = _
              rw [PresentedGroup.toGroup.of]
            rw [h1, h2]
            exact hconj_HNN z
          · change toHNN (fromHNN HNNExtension.t) = HNNExtension.t
            rw [HNNExtension.lift_t]
            change PresentedGroup.toGroup hfG_rel (PresentedGroup.of t) = _
            rw [PresentedGroup.toGroup.of]
            simp [fG])
    exact ⟨wZ, hwZ_map, A, B, φ, eG,
      fun z ↦ by
        change fromHNN (HNNExtension.of (PresentedGroup.of z)) = _
        rw [HNNExtension.lift_of]
        exact PresentedGroup.toGroup.of hfH_rel,
      by
        change fromHNN HNNExtension.t = _
        exact HNNExtension.lift_t _ _ _,
      hA_tf, hB_tf, hFZ, hTZ, hCZ⟩
  let indicesOf (x : {x : Fin k // x ≠ t}) : List ℤ :=
    (w₁.toWord.filter fun p ↦ decide (p.1.1 = x)).map fun p ↦ p.1.2
  have hmem_indices : ∀ {x : {x : Fin k // x ≠ t}} {i : ℤ},
      i ∈ indicesOf x ↔ (x, i) ∈ w₁.toWord.map Prod.fst := by
    intro x i
    constructor
    · intro hi
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hi
      obtain ⟨hpw, hpx⟩ := List.mem_filter.mp hp
      have hx : p.1.1 = x := of_decide_eq_true hpx
      exact List.mem_map.mpr ⟨p, hpw, by rw [← hx]⟩
    · intro hi
      obtain ⟨p, hpw, hpeq⟩ := List.mem_map.mp hi
      refine List.mem_map.mpr
        ⟨p, List.mem_filter.mpr ⟨hpw, decide_eq_true (congrArg Prod.fst hpeq)⟩,
          congrArg Prod.snd hpeq⟩
  let minList : List ℤ → ℤ
    | [] => 0
    | a :: l => l.foldl min a
  let maxList : List ℤ → ℤ
    | [] => 0
    | a :: l => l.foldl max a
  have hmin_le : ∀ (L' : List ℤ) (a : ℤ), a ∈ L' → minList L' ≤ a := by
    intro L'
    cases L' with
    | nil => intro a ha; simp at ha
    | cons hd tl =>
      have hfold : ∀ (l : List ℤ) (acc : ℤ),
          l.foldl min acc ≤ acc ∧ ∀ x ∈ l, l.foldl min acc ≤ x := by
        intro l
        induction l with
        | nil => intro acc; exact ⟨le_refl _, fun _ h ↦ by simp at h⟩
        | cons y l ihl =>
          intro acc
          obtain ⟨h1, h2⟩ := ihl (min acc y)
          refine ⟨h1.trans (min_le_left _ _), fun x hx ↦ ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact h1.trans (min_le_right _ _)
          · exact h2 x hx'
      intro a ha
      obtain ⟨h1, h2⟩ := hfold tl hd
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact h1
      · exact h2 a ha'
  have hle_max : ∀ (L' : List ℤ) (a : ℤ), a ∈ L' → a ≤ maxList L' := by
    intro L'
    cases L' with
    | nil => intro a ha; simp at ha
    | cons hd tl =>
      have hfold : ∀ (l : List ℤ) (acc : ℤ),
          acc ≤ l.foldl max acc ∧ ∀ x ∈ l, x ≤ l.foldl max acc := by
        intro l
        induction l with
        | nil => intro acc; exact ⟨le_refl _, fun _ h ↦ by simp at h⟩
        | cons y l ihl =>
          intro acc
          obtain ⟨h1, h2⟩ := ihl (max acc y)
          refine ⟨(le_max_left _ _).trans h1, fun x hx ↦ ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact (le_max_right _ _).trans h1
          · exact h2 x hx'
      intro a ha
      obtain ⟨h1, h2⟩ := hfold tl hd
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact h1
      · exact h2 a ha'
  have hmin_mem : ∀ (L' : List ℤ), L' ≠ [] → minList L' ∈ L' := by
    intro L'
    cases L' with
    | nil => intro h; exact (h rfl).elim
    | cons hd tl =>
      intro _
      have hfold : ∀ (l : List ℤ) (acc : ℤ), l.foldl min acc = acc ∨ l.foldl min acc ∈ l := by
        intro l
        induction l with
        | nil => intro acc; exact Or.inl rfl
        | cons y l ihl =>
          intro acc
          simp only [List.foldl_cons]
          rcases ihl (min acc y) with h | h
          · rw [h]
            rcases min_cases acc y with ⟨hm', _⟩ | ⟨hm', _⟩
            · exact Or.inl hm'
            · exact Or.inr (by rw [hm']; exact List.mem_cons_self ..)
          · exact Or.inr (List.mem_cons_of_mem _ h)
      change tl.foldl min hd ∈ hd :: tl
      rcases hfold tl hd with h | h
      · rw [h]; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ h
  have hmax_mem : ∀ (L' : List ℤ), L' ≠ [] → maxList L' ∈ L' := by
    intro L'
    cases L' with
    | nil => intro h; exact (h rfl).elim
    | cons hd tl =>
      intro _
      have hfold : ∀ (l : List ℤ) (acc : ℤ), l.foldl max acc = acc ∨ l.foldl max acc ∈ l := by
        intro l
        induction l with
        | nil => intro acc; exact Or.inl rfl
        | cons y l ihl =>
          intro acc
          simp only [List.foldl_cons]
          rcases ihl (max acc y) with h | h
          · rw [h]
            rcases max_cases acc y with ⟨hm', _⟩ | ⟨hm', _⟩
            · exact Or.inl hm'
            · exact Or.inr (by rw [hm']; exact List.mem_cons_self ..)
          · exact Or.inr (List.mem_cons_of_mem _ h)
      change tl.foldl max hd ∈ hd :: tl
      rcases hfold tl hd with h | h
      · rw [h]; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ h
  let mIdx (x : {x : Fin k // x ≠ t}) : ℤ := minList (indicesOf x)
  let MIdx (x : {x : Fin k // x ≠ t}) : ℤ := maxList (indicesOf x)
  have hmM_le : ∀ x : {x : Fin k // x ≠ t}, mIdx x ≤ MIdx x := by
    intro x
    cases hL : indicesOf x with
    | nil => simp [mIdx, MIdx, hL, minList, maxList]
    | cons a l =>
      have ha : a ∈ indicesOf x := hL ▸ List.mem_cons_self ..
      exact (hmin_le _ _ ha).trans (hle_max _ _ ha)
  have hmM_bounds : ∀ p ∈ w₁.toWord, mIdx p.1.1 ≤ p.1.2 ∧ p.1.2 ≤ MIdx p.1.1 := by
    intro p hp
    have hmem : p.1.2 ∈ indicesOf p.1.1 :=
      hmem_indices.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)
    exact ⟨hmin_le _ _ hmem, hle_max _ _ hmem⟩
  have hne_indices_of_mem : ∀ {a : Fin k} (ha : a ∈ w.toWord.map Prod.fst) (hat : a ≠ t),
      indicesOf ⟨a, hat⟩ ≠ [] := by
    intro a ha hat h0
    obtain ⟨i, b, hib⟩ := FreeGroup.exists_mem_rsRewriteList_of_mem_map_fst t 0 w.toWord ha hat
    rw [← hw₁_tw] at hib
    have hi : i ∈ indicesOf ⟨a, hat⟩ := hmem_indices.mpr (List.mem_map.mpr ⟨_, hib, rfl⟩)
    rw [h0] at hi; simp at hi
  obtain ⟨a₀, ha₀_mem, ha₀_ne⟩ := hnon_t
  let x₀ : {x : Fin k // x ≠ t} := ⟨a₀, ha₀_ne⟩
  have hx₀_ne : indicesOf x₀ ≠ [] := hne_indices_of_mem ha₀_mem ha₀_ne
  obtain ⟨wZ₀, _, A₀, B₀, φ₀, eG₀, _, _, hA₀, hB₀, _, hTZ₀, hCZ₀⟩ :=
    hHNN x₀ mIdx MIdx hmM_le hmM_bounds
      (hmem_indices.mp (hmin_mem _ hx₀_ne))
      (hmem_indices.mp (hmax_mem _ hx₀_ne))
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    by_cases hat : a = t
    · subst hat
      let c₀ : ℤ := MIdx x₀
      let lo : {x : Fin k // x ≠ a} → ℤ := fun x ↦ min c₀ (mIdx x)
      let hi : {x : Fin k // x ≠ a} → ℤ := fun x ↦ max c₀ (MIdx x)
      have hle_lh : ∀ x, lo x ≤ hi x := fun x ↦ (min_le_left _ _).trans (le_max_left _ _)
      have hbounds_w : ∀ p ∈ w₁.toWord, lo p.1.1 ≤ p.1.2 ∧ p.1.2 ≤ hi p.1.1 := fun p hp ↦
        ⟨(min_le_right _ _).trans (hmM_bounds p hp).1,
          (hmM_bounds p hp).2.trans (le_max_right _ _)⟩
      have hlo_x₀ : lo x₀ = mIdx x₀ := min_eq_right (hmM_le x₀)
      have hhi_x₀ : hi x₀ = MIdx x₀ := max_eq_right (le_refl _)
      have hlo_mem : (x₀, lo x₀) ∈ w₁.toWord.map Prod.fst := by
        rw [hlo_x₀]; exact hmem_indices.mp (hmin_mem _ hx₀_ne)
      have hhi_mem : (x₀, hi x₀) ∈ w₁.toWord.map Prod.fst := by
        rw [hhi_x₀]; exact hmem_indices.mp (hmax_mem _ hx₀_ne)
      obtain ⟨wZ, hwZ_map, A, B, φ, eG, heG_of, _, _, _, hFZ, _, _⟩ :=
        hHNN x₀ lo hi hle_lh hbounds_w hlo_mem hhi_mem
      let Z := Σ x : {x : Fin k // x ≠ a}, {i : ℤ // lo x ≤ i ∧ i ≤ hi x}
      have hex_ne_c₀ : ∃ p ∈ w₁.toWord, p.1.2 ≠ c₀ := by
        by_contra hall_c₀
        push Not at hall_c₀
        let proj : ({x : Fin k // x ≠ a} × ℤ) → {x : Fin k // x ≠ a} := Prod.fst
        let u₀ : FreeGroup {x : Fin k // x ≠ a} := FreeGroup.map proj w₁
        have hw_conj_u : w = FreeGroup.of a ^ c₀ *
            FreeGroup.map Subtype.val u₀ * (FreeGroup.of a ^ c₀)⁻¹ := by
          have haux : ∀ L' : List (({x : Fin k // x ≠ a} × ℤ) × Bool),
              (∀ p ∈ L', p.1.2 = c₀) →
              FreeGroup.rsEval a (FreeGroup.mk L') =
                FreeGroup.of a ^ c₀ *
                  FreeGroup.map Subtype.val (FreeGroup.map proj (FreeGroup.mk L')) *
                  (FreeGroup.of a ^ c₀)⁻¹ := by
            intro L'
            induction L' with
            | nil =>
              intro _
              change FreeGroup.rsEval a 1 =
                FreeGroup.of a ^ c₀ * FreeGroup.map Subtype.val (FreeGroup.map proj 1) *
                  (FreeGroup.of a ^ c₀)⁻¹
              simp
            | cons p L' ihL =>
              rcases p with ⟨⟨x, i⟩, b⟩
              intro hL'
              have hi_eq : i = c₀ := hL' _ (List.mem_cons_self ..)
              rw [hi_eq]
              have hcons : FreeGroup.mk (((x, c₀), b) :: L') =
                  (if b then FreeGroup.of (x, c₀) else (FreeGroup.of (x, c₀))⁻¹) *
                    FreeGroup.mk L' := by cases b <;> rfl
              rw [hcons, map_mul, map_mul, map_mul,
                ihL (fun q hq ↦ hL' q (List.mem_cons_of_mem _ hq))]
              cases b <;>
              · simp only [proj, ↓reduceIte, Bool.false_eq_true, FreeGroup.rsEval_of,
                  FreeGroup.map.of, map_inv]
                group
          rw [← FreeGroup.rsEval_rsRewrite_of_expSum_eq_zero a hw0]
          change FreeGroup.rsEval a w₁ = _
          conv_lhs => rw [← FreeGroup.mk_toWord (x := w₁)]
          have hrhs : u₀ = FreeGroup.map proj (FreeGroup.mk w₁.toWord) := by
            dsimp only [u₀]
            rw [FreeGroup.mk_toWord]
          rw [hrhs]
          exact haux w₁.toWord hall_c₀
        have hconj_u : IsConj w (FreeGroup.map Subtype.val u₀) :=
          isConj_iff.mpr ⟨(FreeGroup.of a ^ c₀)⁻¹, by rw [hw_conj_u]; group⟩
        have hrot := FreeGroup.isConj_iff_isRotated_reduceCyclically.mp hconj_u
        rw [FreeGroup.reduceCyclically_eq_self hcr] at hrot
        obtain ⟨b, hb_mem, hba⟩ := List.mem_map.mp ha
        have hb' : b ∈ FreeGroup.reduceCyclically (FreeGroup.map Subtype.val u₀).toWord :=
          hrot.mem_iff.mp hb_mem
        have hsub : ∀ L' : List (Fin k × Bool),
            ∀ q ∈ FreeGroup.reduceCyclically L', q ∈ L' := by
          intro L'
          induction L' using List.bidirectionalRec with
          | nil => intro q hq; simp at hq
          | singleton x => intro q hq; simpa using hq
          | cons_append x l y ihl =>
            intro q hq
            rw [FreeGroup.reduceCyclically.cons_append] at hq
            split_ifs at hq
            · exact List.mem_cons_of_mem _ (List.mem_append_left _ (ihl q hq))
            · exact hq
        have hb_tw : b ∈ (FreeGroup.map Subtype.val u₀).toWord := hsub _ b hb'
        rw [FreeGroup.toWord_map_of_injective Subtype.val_injective] at hb_tw
        obtain ⟨q, _, hqb⟩ := List.mem_map.mp hb_tw
        have hq1 : q.1.1 = b.1 := congrArg Prod.fst hqb
        exact q.1.2 (hq1.trans hba)
      obtain ⟨p₁, hp₁_mem, hp₁_ne⟩ := hex_ne_c₀
      have hemb_inj : Function.Injective (fun z : Z ↦ (z.1, z.2.1)) := by
        rintro ⟨x₁, ⟨i₁, _⟩⟩ ⟨x₂, ⟨i₂, _⟩⟩ h
        have hx := congrArg Prod.fst h; have hi' := congrArg Prod.snd h
        subst hx; subst hi'; rfl
      have htwZ : w₁.toWord = wZ.toWord.map (Prod.map (fun z : Z ↦ (z.1, z.2.1)) id) := by
        rw [← hwZ_map]; exact FreeGroup.toWord_map_of_injective hemb_inj wZ
      have hp₁_Z : ∃ z₁ ∈ wZ.toWord.map Prod.fst, z₁.2.1 ≠ c₀ := by
        have hp₁' : p₁ ∈ wZ.toWord.map (Prod.map (fun z : Z ↦ (z.1, z.2.1)) id) :=
          htwZ ▸ hp₁_mem
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp₁'
        exact ⟨q.1, List.mem_map.mpr ⟨q, hq, rfl⟩, hp₁_ne⟩
      obtain ⟨z₁, hz₁_mem, hz₁_ne⟩ := hp₁_Z
      let embC : {x : Fin k // x ≠ a} → {z : Z // z ≠ z₁} := fun x ↦
        ⟨⟨x, ⟨c₀, min_le_left _ _, le_max_left _ _⟩⟩,
          fun h ↦ hz₁_ne (congrArg (fun z : Z ↦ z.2.1) h).symm⟩
      have hembC_inj : Function.Injective embC := fun x₁ x₂ h ↦
        congrArg (fun z : {z : Z // z ≠ z₁} ↦ z.1.1) h
      let fBase : FreeGroup {x : Fin k // x ≠ a} →*
          PresentedGroup ({w ^ m} : Set (FreeGroup (Fin k))) :=
        FreeGroup.lift fun x ↦ PresentedGroup.of x.1
      have hcomp_HNN : (MulAut.conj (PresentedGroup.of a ^ c₀)).toMonoidHom.comp fBase =
          eG.symm.toMonoidHom.comp
            (HNNExtension.of.comp
              ((FreeGroup.lift fun z : {z : Z // z ≠ z₁} ↦
                  (PresentedGroup.of z.1 : PresentedGroup ({wZ ^ m} : Set (FreeGroup Z)))).comp
                (FreeGroup.map embC))) := by
        apply FreeGroup.ext_hom; intro x
        simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, fBase,
          FreeGroup.lift_apply_of, FreeGroup.map.of]
        exact (heG_of (embC x).1).symm
      have hinj_conj : Function.Injective
          ((MulAut.conj (PresentedGroup.of a ^ c₀)) ∘ fBase) := by
        change Function.Injective
          ((MulAut.conj (PresentedGroup.of a ^ c₀)).toMonoidHom.comp fBase)
        rw [hcomp_HNN]
        exact eG.symm.injective.comp
          ((HNNExtension.of_injective (φ := φ)).comp
            ((hFZ z₁ hz₁_mem).comp (FreeGroup.map_injective hembC_inj)))
      exact Function.Injective.of_comp hinj_conj
    · rw [injective_iff_map_eq_one]
      intro u hu
      have hu_map : PresentedGroup.mk ({w ^ m} : Set (FreeGroup (Fin k)))
          (FreeGroup.map Subtype.val u) = 1 := by
        have hcomp : FreeGroup.lift (fun x : {i : Fin k // i ≠ a} ↦
            (PresentedGroup.of x.1 : PresentedGroup ({w ^ m} : Set (FreeGroup (Fin k))))) =
            (PresentedGroup.mk ({w ^ m} : Set (FreeGroup (Fin k)))).comp
              (FreeGroup.map Subtype.val) := by
          apply FreeGroup.ext_hom; intro x; simp [PresentedGroup.of]
        rw [← MonoidHom.comp_apply, ← hcomp]; exact hu
      have hu_exp0 : FreeGroup.expSum t (FreeGroup.map Subtype.val u) = 0 := by
        have hexp_rel : ∀ r ∈ ({w ^ m} : Set (FreeGroup (Fin k))),
            FreeGroup.expSumHom t r = 1 := by
          rintro _ rfl
          rw [map_pow]
          have hw1 : FreeGroup.expSumHom t w = 1 := (FreeGroup.expSumHom_eq_one_iff t w).mpr hw0
          rw [hw1, one_pow]
        let ψexp : PresentedGroup ({w ^ m} : Set (FreeGroup (Fin k))) →* Multiplicative ℤ :=
          PresentedGroup.toGroup (f := fun i ↦ if i = t then Multiplicative.ofAdd (1 : ℤ) else 1)
            hexp_rel
        have hψ_mk : ψexp (PresentedGroup.mk ({w ^ m} : Set _) (FreeGroup.map Subtype.val u)) =
            FreeGroup.expSumHom t (FreeGroup.map Subtype.val u) := rfl
        rw [hu_map, map_one] at hψ_mk
        exact (FreeGroup.expSumHom_eq_one_iff t _).mp hψ_mk.symm
      set u_val := FreeGroup.map (Subtype.val : {i : Fin k // i ≠ a} → Fin k) u
      set u₁ := FreeGroup.rsRewrite t u_val
      have hu₁_no_a : ∀ p ∈ u₁.toWord, p.1.1 ≠ ⟨a, hat⟩ := by
        intro p hp heq
        have hp_rw : p ∈ FreeGroup.rsRewriteList t 0 u_val.toWord := by
          have htw_u₁ : u₁.toWord =
              FreeGroup.reduce (FreeGroup.rsRewriteList t 0 u_val.toWord) := by
            change (FreeGroup.rsRewrite t u_val).toWord = _
            rw [FreeGroup.rsRewrite_eq_mk_rsRewriteList, FreeGroup.toWord_mk]
          rw [htw_u₁] at hp
          exact (FreeGroup.Red.sublist FreeGroup.reduce.red).subset hp
        have ha_mem_u : a ∈ u_val.toWord.map Prod.fst := by
          have := FreeGroup.mem_map_fst_of_mem_rsRewriteList t 0 u_val.toWord hp_rw
          rwa [heq] at this
        rw [FreeGroup.toWord_map_of_injective Subtype.val_injective] at ha_mem_u
        obtain ⟨q, hq, hqa⟩ := List.mem_map.mp ha_mem_u
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hq
        exact r.1.2 hqa
      let K : ℤ := (u₁.toWord.map fun p ↦ |p.1.2|).foldl max 0
      have hK_bound : ∀ p ∈ u₁.toWord, -K ≤ p.1.2 ∧ p.1.2 ≤ K := by
        intro p hp
        have hfold : ∀ (l : List ℤ) (acc : ℤ) (x : ℤ), x ∈ l → x ≤ l.foldl max acc := by
          intro l
          induction l with
          | nil => intro _ _ hx; simp at hx
          | cons y l ihl =>
            intro acc x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · have hle' : ∀ (l' : List ℤ) (acc' : ℤ), acc' ≤ l'.foldl max acc' := by
                intro l'
                induction l' with
                | nil => intro _; exact le_refl _
                | cons _ _ ih' => intro a'; exact (le_max_left _ _).trans (ih' _)
              exact (le_max_right _ _).trans (hle' l _)
            · exact ihl (max acc y) x hx'
        have habs : |p.1.2| ≤ K := hfold _ 0 _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
        exact abs_le.mp habs
      let xa : {x : Fin k // x ≠ t} := ⟨a, hat⟩
      let lo : {x : Fin k // x ≠ t} → ℤ := fun x ↦ if x = xa then mIdx xa else min (mIdx x) (-K)
      let hi : {x : Fin k // x ≠ t} → ℤ := fun x ↦ if x = xa then MIdx xa else max (MIdx x) K
      have hle_lh : ∀ x, lo x ≤ hi x := by
        intro x
        dsimp only [lo, hi]
        split_ifs
        · exact hmM_le xa
        · exact (min_le_left _ _).trans ((hmM_le x).trans (le_max_left _ _))
      have hbounds_w : ∀ p ∈ w₁.toWord, lo p.1.1 ≤ p.1.2 ∧ p.1.2 ≤ hi p.1.1 := by
        intro p hp
        obtain ⟨h1, h2⟩ := hmM_bounds p hp
        dsimp only [lo, hi]
        split_ifs with hx
        · rw [← hx]; exact ⟨h1, h2⟩
        · exact ⟨(min_le_left _ _).trans h1, h2.trans (le_max_left _ _)⟩
      have hxa_ne : indicesOf xa ≠ [] := hne_indices_of_mem ha hat
      have hlo_mem : (xa, lo xa) ∈ w₁.toWord.map Prod.fst := by
        simp only [lo, ↓reduceIte]; exact hmem_indices.mp (hmin_mem _ hxa_ne)
      have hhi_mem : (xa, hi xa) ∈ w₁.toWord.map Prod.fst := by
        simp only [hi, ↓reduceIte]; exact hmem_indices.mp (hmax_mem _ hxa_ne)
      obtain ⟨wZ, hwZ_map, A, B, φ, eG, heG_of, _, _, _, hFZ, _, _⟩ :=
        hHNN xa lo hi hle_lh hbounds_w hlo_mem hhi_mem
      let Z := Σ x : {x : Fin k // x ≠ t}, {i : ℤ // lo x ≤ i ∧ i ≤ hi x}
      let z_hi : Z := ⟨xa, ⟨hi xa, hle_lh xa, le_refl _⟩⟩
      have hz_hi_mem : z_hi ∈ wZ.toWord.map Prod.fst := by
        have hemb_inj : Function.Injective (fun z : Z ↦ (z.1, z.2.1)) := by
          rintro ⟨x₁, ⟨i₁, _⟩⟩ ⟨x₂, ⟨i₂, _⟩⟩ h
          have hx := congrArg Prod.fst h; have hi' := congrArg Prod.snd h
          subst hx; subst hi'; rfl
        have htwZ : w₁.toWord = wZ.toWord.map (Prod.map (fun z : Z ↦ (z.1, z.2.1)) id) := by
          rw [← hwZ_map]; exact FreeGroup.toWord_map_of_injective hemb_inj wZ
        have hhi_mem' : (xa, hi xa) ∈
            (wZ.toWord.map (Prod.map (fun z : Z ↦ (z.1, z.2.1)) id)).map Prod.fst :=
          htwZ ▸ hhi_mem
        obtain ⟨p, hp, hpf⟩ := List.mem_map.mp hhi_mem'
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        exact List.mem_map.mpr ⟨q, hq, hemb_inj hpf⟩
      have hu₁_bounds : ∀ p ∈ u₁.toWord, lo p.1.1 ≤ p.1.2 ∧ p.1.2 ≤ hi p.1.1 := by
        intro p hp
        have hne_xa : p.1.1 ≠ xa := hu₁_no_a p hp
        obtain ⟨h1, h2⟩ := hK_bound p hp
        simp only [lo, hi, hne_xa, ↓reduceIte]
        exact ⟨(min_le_right _ _).trans h1, h2.trans (le_max_right _ _)⟩
      let uZ : FreeGroup {z : Z // z ≠ z_hi} :=
        liftIndexedListNe lo hi z_hi u₁.toWord hu₁_no_a hu₁_bounds
      have huZ_map : FreeGroup.map (fun z : {z : Z // z ≠ z_hi} ↦ (z.1.1, z.1.2.1)) uZ = u₁ := by
        rw [map_liftIndexedListNe, FreeGroup.mk_toWord]
      let fSub : FreeGroup {z : Z // z ≠ z_hi} →*
          PresentedGroup ({wZ ^ m} : Set (FreeGroup Z)) :=
        FreeGroup.lift fun z ↦ PresentedGroup.of z.1
      have hG_eval : eG.symm (HNNExtension.of (fSub uZ)) =
          PresentedGroup.mk ({w ^ m} : Set (FreeGroup (Fin k))) u_val := by
        have hcomp : eG.symm.toMonoidHom.comp (HNNExtension.of.comp fSub) =
            (PresentedGroup.mk ({w ^ m} : Set (FreeGroup (Fin k)))).comp
              ((FreeGroup.rsEval t).comp
                (FreeGroup.map (fun z : {z : Z // z ≠ z_hi} ↦ (z.1.1, z.1.2.1)))) := by
          apply FreeGroup.ext_hom; intro z
          simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, fSub,
            FreeGroup.lift_apply_of, FreeGroup.map.of, FreeGroup.rsEval_of, map_mul, map_inv,
            map_zpow]
          rw [heG_of z.1]
          rfl
        change (eG.symm.toMonoidHom.comp (HNNExtension.of.comp fSub)) uZ = _
        rw [hcomp, MonoidHom.comp_apply, MonoidHom.comp_apply, huZ_map,
          FreeGroup.rsEval_rsRewrite_of_expSum_eq_zero t hu_exp0]
      have hfSub_one : fSub uZ = 1 := by
        apply HNNExtension.of_injective (φ := φ)
        apply eG.symm.injective
        rw [hG_eval, hu_map, map_one, map_one]
      have huZ_one : uZ = 1 :=
        (injective_iff_map_eq_one fSub).mp (hFZ z_hi hz_hi_mem) uZ hfSub_one
      have hu₁_one : u₁ = 1 := by rw [← huZ_map, huZ_one, map_one]
      have hu_val_one : u_val = 1 := by
        rw [← FreeGroup.rsEval_rsRewrite_of_expSum_eq_zero t hu_exp0]
        change FreeGroup.rsEval t u₁ = 1
        rw [hu₁_one, map_one]
      exact (injective_iff_map_eq_one (FreeGroup.map Subtype.val)).mp
        (FreeGroup.map_injective Subtype.val_injective) u hu_val_one
  · intro hm1 g hg
    exact eq_one_of_isOfFinOrder_of_mulEquiv eG₀.symm
      (fun x hx ↦ HNNExtension.eq_one_of_isOfFinOrder (hTZ₀ hm1) hx) hg
  · intro g hg htors
    exact isCyclic_centralizer_of_isOfFinOrder_of_mulEquiv eG₀.symm
      (fun x hx ht ↦ HNNExtension.isCyclic_centralizer_of_isOfFinOrder hA₀ hB₀ hCZ₀ hx ht)
      hg htors

end PresentedGroup

end
