module

public import PaperLib.GroupTheory.OneRelator.Defs
public import PaperLib.GroupTheory.Presentation.Basic
public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup

import PaperLib.GroupTheory.Presentation.FinitelyPresented.Basic
import PaperLib.GroupTheory.Presentation.FinitelyPresented.Extension
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import TauCeti.GroupTheory.PresentedGroup

/-!
# Group Coherence, Baumslag's Conjecture, and Grunewald's Non-Coherence of $F_2 \times F_2$

This module introduces the coherence predicate for groups (`Group.IsCoherent`), states
Baumslag's open one-relator coherence conjecture (`Group.OneRelatorCoherenceConjecture`), proves its
universe-polymorphic equivalence with coherence of all one-relator groups, establishes unconditional
coherence for free, finite, and cyclic groups, and proves Grunewald's counterexample showing that
the finitely presented torsion-free group $F_2 \times F_2$ is not coherent (all proved under
standard Lean axioms).

## Main declarations

* `Group.IsCoherent`, `Group.isCoherent_iff`, `Group.IsCoherent.of_mulEquiv`,
  `Group.isCoherent_congr`, `Group.IsCoherent.of_injective`, `Group.IsCoherent.subgroup`:
  group coherence (every finitely generated subgroup is finitely presented) and its invariance and
  hereditary closure properties.
* `Group.OneRelatorCoherenceConjecture`, `Group.oneRelatorCoherenceConjecture_def`,
  `Group.oneRelatorCoherenceConjecture_iff_forall`: Baumslag's open conjecture (1974) that every
  one-relator group is coherent, and its universe-polymorphic equivalence between finite-alphabet
  presentations $\langle \mathrm{Fin}\, n \mid \{r\} \rangle$ and arbitrary
  `[Group.IsOneRelatorGroup G]`.
* `Group.isCoherent_of_isFreeGroup`, `Group.isCoherent_freeGroup`,
  `Group.isCoherent_of_finite`, `Group.isCoherent_of_isCyclic`: unconditional coherence of free
  groups (via Nielsen–Schreier), finite groups, and cyclic groups.
* `Group.grunewaldSubgroup`, `Group.grunewaldSubgroup_def`, `Group.mem_grunewaldSubgroup_iff`,
  `Group.grunewaldSubgroup_eq_closure`, `Group.fg_grunewaldSubgroup`,
  `Group.not_isFinitelyPresented_grunewaldSubgroup`, `Group.not_isCoherent_freeGroup_bool_prod`,
  `Group.isFinitelyPresented_freeGroup_bool_prod`, `Group.exists_isCoherent_and_not_isCoherent`,
  `Group.freeGroupBoolProdRelators`, `Group.freeGroupBoolProdRelators_def`,
  `Group.mem_freeGroupBoolProdRelators_iff`, `Group.freeGroupBoolProdEquivPresentedGroup`,
  `Group.freeGroupBoolProdEquivPresentedGroup_symm_of_inl`,
  `Group.freeGroupBoolProdEquivPresentedGroup_symm_of_inr`,
  `Group.freeGroupBoolProdEquivPresentedGroup_of_left`,
  `Group.freeGroupBoolProdEquivPresentedGroup_of_right`: Grunewald's $3$-generated
  non-finitely-presented fiber-product subgroup of $F_2 \times F_2$, non-coherence and finite
  presentability of $F_2 \times F_2$, `[Nontrivial]` witnesses, and the explicit $4$-generator,
  $4$-commutator-relator presentation.
-/

public section

open scoped commutatorElement

universe u v

/-! ### 1. Group coherence and invariance properties -/

namespace Group

/-- A group `G` is **coherent** if every finitely generated subgroup `H : Subgroup G` is finitely
presented as a group. -/
class IsCoherent (G : Type u) [Group G] : Prop where
  /-- Every finitely generated subgroup of `G` is finitely presented. -/
  isFinitelyPresented_of_fg : ∀ H : Subgroup G, H.FG → Group.IsFinitelyPresented H

/-- Characterization of `Group.IsCoherent`. -/
theorem isCoherent_iff {G : Type u} [Group G] :
    IsCoherent G ↔ ∀ H : Subgroup G, H.FG → Group.IsFinitelyPresented H :=
  ⟨fun h ↦ h.isFinitelyPresented_of_fg, fun h ↦ ⟨h⟩⟩

/-- Coherence passes backwards along injective group homomorphisms (in particular, to subgroups). -/
theorem IsCoherent.of_injective {G : Type u} {H : Type v} [Group G] [Group H]
    [hH : IsCoherent H] (f : G →* H) (hf : Function.Injective f) : IsCoherent G := by
  refine ⟨fun K hK ↦ ?_⟩
  have hFG_K : Group.FG K := (Group.fg_iff_subgroup_fg K).mpr hK
  let e : K ≃* K.map f := Subgroup.equivMapOfInjective K f hf
  have hmap_fg : (K.map f).FG :=
    (Group.fg_iff_subgroup_fg (K.map f)).mp
      (Group.fg_of_surjective (f := e.toMonoidHom) e.surjective)
  have hfp : Group.IsFinitelyPresented (K.map f) := hH.isFinitelyPresented_of_fg (K.map f) hmap_fg
  exact Group.IsFinitelyPresented.equiv e.symm

/-- Coherence is invariant under group isomorphisms (across arbitrary universes). -/
theorem IsCoherent.of_mulEquiv {G : Type u} {H : Type v} [Group G] [Group H]
    [IsCoherent G] (e : G ≃* H) : IsCoherent H :=
  IsCoherent.of_injective e.symm.toMonoidHom e.symm.injective

/-- Universe-polymorphic isomorphism invariance of `Group.IsCoherent`. -/
theorem isCoherent_congr {G : Type u} {H : Type v} [Group G] [Group H] (e : G ≃* H) :
    IsCoherent G ↔ IsCoherent H :=
  ⟨fun _ ↦ IsCoherent.of_mulEquiv e, fun _ ↦ IsCoherent.of_mulEquiv e.symm⟩

/-- Every subgroup of a coherent group is coherent. -/
theorem IsCoherent.subgroup {G : Type u} [Group G] [IsCoherent G] (K : Subgroup G) :
    IsCoherent K :=
  IsCoherent.of_injective K.subtype Subtype.val_injective

end Group

/-! ### 2. Baumslag's one-relator coherence conjecture -/

section OneRelatorCoherenceHelpers

private def liftWordToFinset {α : Type u} [DecidableEq α] (T : Finset α)
    (w : FreeGroup α) (hw : ∀ p ∈ w.toWord, p.1 ∈ T) : FreeGroup T :=
  let rec go : ∀ L : List (α × Bool), (∀ p ∈ L, p.1 ∈ T) → FreeGroup T
    | [], _ => 1
    | (a, b) :: L, hL =>
      (if b then FreeGroup.of ⟨a, hL (a, b) List.mem_cons_self⟩
       else (FreeGroup.of ⟨a, hL (a, b) List.mem_cons_self⟩)⁻¹) *
        go L (fun q hq ↦ hL q (List.mem_cons_of_mem _ hq))
  go w.toWord hw

private lemma map_liftWordToFinset {α : Type u} [DecidableEq α] (T : Finset α)
    (w : FreeGroup α) (hw : ∀ p ∈ w.toWord, p.1 ∈ T) :
    FreeGroup.map Subtype.val (liftWordToFinset T w hw) = w := by
  have hgo : ∀ (L : List (α × Bool)) (hL : ∀ p ∈ L, p.1 ∈ T),
      FreeGroup.map Subtype.val (liftWordToFinset.go T L hL) = FreeGroup.mk L := by
    intro L; induction L with
    | nil => intro _; rfl
    | cons p L ih =>
      rcases p with ⟨a, b⟩; intro hL; rw [liftWordToFinset.go, map_mul, ih]; cases b <;> rfl
  rw [liftWordToFinset, hgo, FreeGroup.mk_toWord]

private lemma lift_retract_liftWordToFinset {α : Type u} [DecidableEq α] (T : Finset α)
    {G : Type*} [Group G] (g : T → G) (w : FreeGroup α) (hw : ∀ p ∈ w.toWord, p.1 ∈ T) :
    FreeGroup.lift (fun a : α ↦ if h : a ∈ T then g ⟨a, h⟩ else 1) w =
      FreeGroup.lift g (liftWordToFinset T w hw) := by
  conv_lhs => rw [← map_liftWordToFinset T w hw]
  have hcomp : (FreeGroup.lift (fun a : α ↦ if h : a ∈ T then g ⟨a, h⟩ else 1)).comp
      (FreeGroup.map Subtype.val) = FreeGroup.lift g :=
    FreeGroup.ext_hom _ _ fun x ↦ by simp [x.2]
  exact DFunLike.congr_fun hcomp (liftWordToFinset T w hw)

end OneRelatorCoherenceHelpers

namespace Group

/-- **Baumslag's One-Relator Coherence Conjecture** (1974): for every `n : ℕ` and every relator
`r : FreeGroup (Fin n)`, the one-relator group `PresentedGroup {r}` is coherent. -/
def OneRelatorCoherenceConjecture : Prop :=
  ∀ (n : ℕ) (r : FreeGroup (Fin n)),
    Group.IsCoherent (PresentedGroup ({r} : Set (FreeGroup (Fin n))))

/-- Unfolding lemma for `Group.OneRelatorCoherenceConjecture`. -/
theorem oneRelatorCoherenceConjecture_def :
    OneRelatorCoherenceConjecture ↔
      ∀ (n : ℕ) (r : FreeGroup (Fin n)),
        Group.IsCoherent (PresentedGroup ({r} : Set (FreeGroup (Fin n)))) :=
  Iff.rfl

/-- Universe-polymorphic equivalence: Baumslag's one-relator coherence conjecture on finite
alphabets `Fin n` is equivalent to the assertion that every one-relator group in `Type u` is
coherent. -/
theorem oneRelatorCoherenceConjecture_iff_forall :
    OneRelatorCoherenceConjecture ↔
      ∀ (G : Type u) [Group G] [Group.IsOneRelatorGroup G], Group.IsCoherent G := by
  constructor
  · intro hConj G _ hOne
    classical
    obtain ⟨α, r, ⟨eG⟩⟩ := hOne.exists_equiv_presentedGroup
    rw [isCoherent_congr eG]
    refine ⟨fun H hH ↦ ?_⟩
    obtain ⟨S, hScl, hSfin⟩ := (Subgroup.fg_iff H).mp hH
    let SF : Finset (PresentedGroup ({r} : Set (FreeGroup α))) := hSfin.toFinset
    choose liftW hliftW using
      fun x : SF ↦ PresentedGroup.mk_surjective ({r} : Set (FreeGroup α)) x.1
    let suppWord : FreeGroup α → Finset α := fun w ↦ (w.toWord.map Prod.fst).toFinset
    let T : Finset α := suppWord r ∪ SF.attach.biUnion fun x ↦ suppWord (liftW x)
    have hrT : ∀ p ∈ r.toWord, p.1 ∈ T := fun p hp ↦
      Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩))
    let rT : FreeGroup T := liftWordToFinset T r hrT
    let ι : PresentedGroup ({rT} : Set (FreeGroup T)) →*
        PresentedGroup ({r} : Set (FreeGroup α)) :=
      PresentedGroup.map (FreeGroup.map Subtype.val) fun w hw ↦ by
        rcases Set.mem_singleton_iff.mp hw with rfl
        exact Set.mem_singleton_iff.mpr (map_liftWordToFinset T r hrT)
    let retFun : α → PresentedGroup ({rT} : Set (FreeGroup T)) :=
      fun a ↦ if h : a ∈ T then PresentedGroup.of ⟨a, h⟩ else 1
    have hretRel : ∀ w ∈ ({r} : Set (FreeGroup α)), FreeGroup.lift retFun w = 1 := by
      intro w hw
      rcases Set.mem_singleton_iff.mp hw with rfl
      rw [lift_retract_liftWordToFinset T (fun x : T ↦ PresentedGroup.of (rels := {rT}) x) w hrT,
        PresentedGroup.lift_of_eq_mk]
      exact PresentedGroup.one_of_mem rfl
    let ρ : PresentedGroup ({r} : Set (FreeGroup α)) →*
        PresentedGroup ({rT} : Set (FreeGroup T)) :=
      PresentedGroup.toGroup hretRel
    have hcomp : ρ.comp ι = MonoidHom.id _ := PresentedGroup.ext fun x ↦ by
      change ρ (PresentedGroup.of x.1) = PresentedGroup.of x
      rw [PresentedGroup.toGroup.of]; simp [retFun, x.2]
    have hι_inj : Function.Injective ι :=
      Function.LeftInverse.injective (g := ρ) fun z ↦ DFunLike.congr_fun hcomp z
    have hH_le : H ≤ ι.range := by
      rw [← hScl, Subgroup.closure_le]
      intro y hy
      have hySF : y ∈ SF := hSfin.mem_toFinset.mpr hy
      have hwT : ∀ p ∈ (liftW ⟨y, hySF⟩).toWord, p.1 ∈ T := fun p hp ↦
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨y, hySF⟩, Finset.mem_attach _ _,
          List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)⟩)
      refine ⟨PresentedGroup.mk {rT} (liftWordToFinset T (liftW ⟨y, hySF⟩) hwT), ?_⟩
      change PresentedGroup.mk {r}
        (FreeGroup.map Subtype.val (liftWordToFinset T (liftW ⟨y, hySF⟩) hwT)) = y
      rw [map_liftWordToFinset, hliftW ⟨y, hySF⟩]
    let eT : T ≃ Fin T.card := T.equivFin
    let rFin : FreeGroup (Fin T.card) := FreeGroup.freeGroupCongr eT rT
    have hnorm :
        Subgroup.normalClosure (FreeGroup.freeGroupCongr eT '' ({rT} : Set (FreeGroup T))) =
          Subgroup.normalClosure ({rFin} : Set (FreeGroup (Fin T.card))) := by
      rw [Set.image_singleton]
    let ePres : PresentedGroup ({rT} : Set (FreeGroup T)) ≃*
        PresentedGroup ({rFin} : Set (FreeGroup (Fin T.card))) :=
      (PresentedGroup.equivPresentedGroup ({rT} : Set (FreeGroup T)) eT).trans
        (PresentedGroup.equivOfNormalClosureEq hnorm)
    have hCohT : Group.IsCoherent (PresentedGroup ({rT} : Set (FreeGroup T))) := by
      have : Group.IsCoherent (PresentedGroup ({rFin} : Set (FreeGroup (Fin T.card)))) :=
        hConj T.card rFin
      exact IsCoherent.of_mulEquiv ePres.symm
    have hCohRange : Group.IsCoherent ι.range :=
      IsCoherent.of_mulEquiv (MonoidHom.ofInjective hι_inj)
    let eSub : H ≃* H.subgroupOf ι.range := (Subgroup.subgroupOfEquivOfLe hH_le).symm
    have hH_fg' : (H.subgroupOf ι.range).FG := (Group.fg_iff_subgroup_fg _).mp <|
      have := (Group.fg_iff_subgroup_fg H).mpr hH
      Group.fg_of_surjective (f := eSub.toMonoidHom) eSub.surjective
    have _ : Group.IsFinitelyPresented (H.subgroupOf ι.range) :=
      hCohRange.isFinitelyPresented_of_fg (H.subgroupOf ι.range) hH_fg'
    exact Group.IsFinitelyPresented.equiv eSub.symm
  · intro hAll n r
    let eULift : PresentedGroup ({r} : Set (FreeGroup (Fin n))) ≃*
        ULift.{u} (PresentedGroup ({r} : Set (FreeGroup (Fin n)))) := MulEquiv.ulift.symm
    have : IsOneRelatorGroup (PresentedGroup ({r} : Set (FreeGroup (Fin n)))) :=
      isOneRelatorGroup_presentedGroup_singleton r
    have : IsOneRelatorGroup (ULift.{u} (PresentedGroup ({r} : Set (FreeGroup (Fin n))))) :=
      IsOneRelatorGroup.of_mulEquiv eULift
    have : IsCoherent (ULift.{u} (PresentedGroup ({r} : Set (FreeGroup (Fin n))))) := hAll _
    exact IsCoherent.of_mulEquiv eULift.symm

end Group

/-! ### 3. Unconditional coherent classes: free, finite, and cyclic groups -/

section ElementaryCoherence

private lemma finite_generators_of_fg_freeGroup {J : Type u} (hfg : Group.FG (FreeGroup J)) :
    Finite J := by
  classical
  obtain ⟨S, hScl, hSfin⟩ := Group.fg_iff.mp hfg
  let SF : Finset (FreeGroup J) := hSfin.toFinset
  let supp : Finset J := SF.biUnion fun w ↦ (w.toWord.map Prod.fst).toFinset
  have hcov : ∀ j : J, j ∈ supp := by
    intro j
    by_contra hj
    let f : J → Multiplicative (ZMod 2) := fun x ↦ if x = j then Multiplicative.ofAdd 1 else 1
    let φ : FreeGroup J →* Multiplicative (ZMod 2) := FreeGroup.lift f
    have hvanish : ∀ w ∈ S, φ w = 1 := by
      intro w hw
      have hwj : ∀ p ∈ w.toWord, f p.1 = 1 := by
        intro p hp
        have hpS : p.1 ∈ supp := Finset.mem_biUnion.mpr
          ⟨w, hSfin.mem_toFinset.mpr hw, List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)⟩
        have hne : p.1 ≠ j := fun h ↦ hj (h ▸ hpS)
        simp [f, hne]
      rw [← FreeGroup.mk_toWord (x := w)]
      have hgo : ∀ L : List (J × Bool), (∀ p ∈ L, f p.1 = 1) → φ (FreeGroup.mk L) = 1 := by
        intro L; induction L with
        | nil => intro _; exact map_one _
        | cons p t ih =>
          intro hL
          have hp : f p.1 = 1 := hL p List.mem_cons_self
          have ht : φ (FreeGroup.mk t) = 1 := ih fun q hq ↦ hL q (List.mem_cons_of_mem _ hq)
          have hcons : FreeGroup.mk (p :: t) =
              (cond p.2 (FreeGroup.of p.1) (FreeGroup.of p.1)⁻¹) * FreeGroup.mk t := by
            rcases p with ⟨a, b⟩; cases b <;> rfl
          rw [hcons, map_mul, ht, mul_one]; cases p.2 <;> simp [φ, hp]
      exact hgo w.toWord hwj
    have hker : ⊤ ≤ φ.ker := by rw [← hScl, Subgroup.closure_le]; exact hvanish
    have hj1 : φ (FreeGroup.of j) = 1 := MonoidHom.mem_ker.mp (hker (Subgroup.mem_top _))
    rw [FreeGroup.lift_apply_of] at hj1; simp only [f, ↓reduceIte] at hj1
    exact (by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1) hj1
  exact Finite.of_injective (fun j : J ↦ (⟨j, hcov j⟩ : supp)) fun _ _ h ↦ congrArg Subtype.val h

end ElementaryCoherence

namespace Group

/-- Every free group `G` (`[IsFreeGroup G]`) is coherent: by the Nielsen–Schreier theorem, any
finitely generated subgroup is free, and a finitely generated free group has a finite basis and is
therefore finitely presented. -/
theorem isCoherent_of_isFreeGroup (G : Type u) [Group G] [IsFreeGroup G] :
    Group.IsCoherent G := by
  refine ⟨fun H hH ↦ ?_⟩
  have hFree : IsFreeGroup H := Subgroup.isFreeGroupOfIsFreeGroup H
  let e : H ≃* FreeGroup (IsFreeGroup.Generators H) := IsFreeGroup.toFreeGroup H
  have hFG_H : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr hH
  have hFG_F : Group.FG (FreeGroup (IsFreeGroup.Generators H)) :=
    Group.fg_of_surjective (f := e.toMonoidHom) e.surjective
  have : Finite (IsFreeGroup.Generators H) := finite_generators_of_fg_freeGroup hFG_F
  exact Group.IsFinitelyPresented.equiv e.symm

/-- Every `FreeGroup α` is coherent. -/
theorem isCoherent_freeGroup (α : Type u) : Group.IsCoherent (FreeGroup α) :=
  isCoherent_of_isFreeGroup (FreeGroup α)

/-- Every finite group is coherent (every subgroup is finite and hence finitely presented). -/
theorem isCoherent_of_finite {G : Type u} [Group G] [Finite G] : Group.IsCoherent G :=
  ⟨fun _ _ ↦ inferInstance⟩

/-- Every cyclic group is coherent (every subgroup is cyclic, hence isomorphic to a quotient of
`Multiplicative ℤ` by a cyclic normal subgroup, and therefore finitely presented). -/
theorem isCoherent_of_isCyclic {G : Type u} [Group G] [IsCyclic G] : Group.IsCoherent G := by
  refine ⟨fun H _ ↦ ?_⟩
  have hcycH : IsCyclic H := isCyclic_of_injective H.subtype Subtype.val_injective
  obtain ⟨g, hg⟩ := hcycH.exists_generator
  let φ : Multiplicative ℤ →* H :=
    { toFun := fun n ↦ g ^ n.toAdd
      map_one' := by simp
      map_mul' := fun x y ↦ by rw [toAdd_mul, zpow_add] }
  have hsurj : Function.Surjective φ := fun x ↦ by
    obtain ⟨k, hk⟩ := hg x
    exact ⟨Multiplicative.ofAdd k, by simpa [φ] using hk⟩
  have hker_cyc : IsCyclic φ.ker :=
    isCyclic_of_injective φ.ker.subtype Subtype.val_injective
  have hker_fg : Group.FG φ.ker := by
    obtain ⟨k, hk⟩ := hker_cyc.exists_generator
    refine Group.fg_iff.mpr ⟨{k}, eq_top_iff.mpr fun x _ ↦ ?_, Set.finite_singleton k⟩
    obtain ⟨m, rfl⟩ := hk x
    exact Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_singleton k)) m
  have hker_fng : φ.ker.IsFinitelyNormallyGenerated :=
    Subgroup.IsFinitelyNormallyGenerated.of_FG φ.ker
  exact Group.IsFinitelyPresented.of_surjective φ hsurj hker_fng

end Group

/-! ### 4. Grunewald's non-coherence of $F_2 \times F_2$ -/

section GrunewaldConstruction

namespace Group

/-- **Grunewald's fiber-product subgroup** of $F_2 \times F_2 = \mathrm{FreeGroup}\;\mathrm{Bool}
\times \mathrm{FreeGroup}\;\mathrm{Bool}$: the subgroup of pairs `(u, v)` whose `true`-generator
exponent sums coincide. -/
def grunewaldSubgroup : Subgroup (FreeGroup Bool × FreeGroup Bool) where
  carrier :=
    {p | FreeGroup.lift (fun b ↦ if b then Multiplicative.ofAdd (1 : ℤ) else 1) p.1 =
      FreeGroup.lift (fun b ↦ if b then Multiplicative.ofAdd (1 : ℤ) else 1) p.2}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change FreeGroup.lift _ (a.1 * b.1) = FreeGroup.lift _ (a.2 * b.2)
    rw [map_mul, map_mul, ha, hb]
  inv_mem' := by
    intro a ha
    change FreeGroup.lift _ a.1⁻¹ = FreeGroup.lift _ a.2⁻¹
    rw [map_inv, map_inv, ha]

/-- Unfolding lemma for `Group.grunewaldSubgroup`. -/
theorem grunewaldSubgroup_def :
    grunewaldSubgroup.carrier =
      {p : FreeGroup Bool × FreeGroup Bool |
        FreeGroup.lift (fun b ↦ if b then Multiplicative.ofAdd (1 : ℤ) else 1) p.1 =
          FreeGroup.lift (fun b ↦ if b then Multiplicative.ofAdd (1 : ℤ) else 1) p.2} := by
  rw [grunewaldSubgroup]

/-- Membership characterization for `Group.grunewaldSubgroup`. -/
@[simp, grind =]
theorem mem_grunewaldSubgroup_iff {p : FreeGroup Bool × FreeGroup Bool} :
    p ∈ grunewaldSubgroup ↔
      FreeGroup.lift (fun b ↦ if b then Multiplicative.ofAdd (1 : ℤ) else 1) p.1 =
        FreeGroup.lift (fun b ↦ if b then Multiplicative.ofAdd (1 : ℤ) else 1) p.2 := by
  change p ∈ grunewaldSubgroup.carrier ↔ _
  rw [grunewaldSubgroup_def]
  exact Iff.rfl

end Group

/-- Exponent sum of the generator `true` in `FreeGroup Bool`. -/
private abbrev boolTrueExp : FreeGroup Bool →* Multiplicative ℤ :=
  FreeGroup.lift fun b ↦ if b then Multiplicative.ofAdd (1 : ℤ) else 1

private lemma freeGroup_bool_mem_closure_ker_side (isRight : Bool) (u : FreeGroup Bool) :
    (let p := u * (FreeGroup.of true) ^ (-(boolTrueExp u).toAdd)
     if isRight then ((1 : FreeGroup Bool), p) else (p, (1 : FreeGroup Bool))) ∈
      Subgroup.closure
        ({(FreeGroup.of true, FreeGroup.of true), (FreeGroup.of false, 1),
          (1, FreeGroup.of false)} : Set (FreeGroup Bool × FreeGroup Bool)) := by
  set S : Set (FreeGroup Bool × FreeGroup Bool) :=
    {(FreeGroup.of true, FreeGroup.of true), (FreeGroup.of false, 1), (1, FreeGroup.of false)}
  have h1 : (FreeGroup.of true, FreeGroup.of true) ∈ Subgroup.closure S :=
    Subgroup.subset_closure (Or.inl rfl)
  have hgen : (if isRight then ((1 : FreeGroup Bool), FreeGroup.of false)
      else (FreeGroup.of false, (1 : FreeGroup Bool))) ∈ Subgroup.closure S := by
    cases isRight
    · exact Subgroup.subset_closure (Or.inr (Or.inl rfl))
    · exact Subgroup.subset_closure (Or.inr (Or.inr rfl))
  have honeMem : ∀ v : FreeGroup Bool, v * (FreeGroup.of true) ^ (-(boolTrueExp v).toAdd) = 1 →
      (let p := v * (FreeGroup.of true) ^ (-(boolTrueExp v).toAdd)
       if isRight then ((1 : FreeGroup Bool), p) else (p, (1 : FreeGroup Bool))) ∈
        Subgroup.closure S := fun v hv ↦ by
    cases isRight <;> simpa only [hv, ↓reduceIte, Bool.false_eq_true, ← Prod.one_eq_mk] using
      one_mem (Subgroup.closure S)
  induction u using FreeGroup.induction_on with
  | one => exact honeMem 1 (by simp)
  | of b =>
    cases b with
    | false => simpa [boolTrueExp] using hgen
    | true => exact honeMem (FreeGroup.of true) (by simp [boolTrueExp])
  | inv_of b _ =>
    cases b with
    | false =>
      have hval : (FreeGroup.of false)⁻¹ *
          (FreeGroup.of true) ^ (-(boolTrueExp (FreeGroup.of false)⁻¹).toAdd) =
          (FreeGroup.of false)⁻¹ := by simp [boolTrueExp]
      cases isRight <;> simpa [hval] using inv_mem hgen
    | true => exact honeMem (FreeGroup.of true)⁻¹ (by simp [boolTrueExp])
  | mul x y ihx ihy =>
    set ex : ℤ := (boolTrueExp x).toAdd; set ey : ℤ := (boolTrueExp y).toAdd
    have hconj : x * (FreeGroup.of true) ^ (-ex) *
        ((FreeGroup.of true) ^ ex * (y * (FreeGroup.of true) ^ (-ey)) *
          (FreeGroup.of true) ^ (-ex)) =
        x * y * (FreeGroup.of true) ^ (-(boolTrueExp (x * y)).toAdd) := by
      simp only [map_mul, toAdd_mul, neg_add, ex, ey]; rw [zpow_add]; group
    have hmul : (if isRight then ((1 : FreeGroup Bool), x * (FreeGroup.of true) ^ (-ex))
        else (x * (FreeGroup.of true) ^ (-ex), (1 : FreeGroup Bool))) *
        ((FreeGroup.of true, FreeGroup.of true) ^ ex *
          (if isRight then ((1 : FreeGroup Bool), y * (FreeGroup.of true) ^ (-ey))
           else (y * (FreeGroup.of true) ^ (-ey), (1 : FreeGroup Bool))) *
          (FreeGroup.of true, FreeGroup.of true) ^ (-ex)) =
        (if isRight then ((1 : FreeGroup Bool),
          x * y * (FreeGroup.of true) ^ (-(boolTrueExp (x * y)).toAdd))
        else (x * y * (FreeGroup.of true) ^ (-(boolTrueExp (x * y)).toAdd),
          (1 : FreeGroup Bool))) := by
      cases isRight <;> ext <;>
        [exact hconj; simp; simp; exact hconj]
    rw [← hmul]
    exact mul_mem ihx (mul_mem (mul_mem (zpow_mem h1 ex) ihy) (zpow_mem h1 (-ex)))

namespace Group

/-- `Group.grunewaldSubgroup` is generated by the three elements `(of true, of true)`,
`(of false, 1)`, and `(1, of false)`. -/
theorem grunewaldSubgroup_eq_closure :
    grunewaldSubgroup =
      Subgroup.closure
        ({(FreeGroup.of true, FreeGroup.of true), (FreeGroup.of false, 1),
          (1, FreeGroup.of false)} : Set (FreeGroup Bool × FreeGroup Bool)) := by
  set S : Set (FreeGroup Bool × FreeGroup Bool) :=
    {(FreeGroup.of true, FreeGroup.of true), (FreeGroup.of false, 1), (1, FreeGroup.of false)}
  apply le_antisymm
  · rintro ⟨u, v⟩ huv
    have h1 : (FreeGroup.of true, FreeGroup.of true) ∈ Subgroup.closure S :=
      Subgroup.subset_closure (Or.inl rfl)
    have hL := freeGroup_bool_mem_closure_ker_side false u
    have hR := freeGroup_bool_mem_closure_ker_side true v
    have heq_exp : (boolTrueExp u).toAdd = (boolTrueExp v).toAdd :=
      congrArg Multiplicative.toAdd (mem_grunewaldSubgroup_iff.mp huv)
    have hprod :
        (u * (FreeGroup.of true) ^ (-(boolTrueExp u).toAdd), (1 : FreeGroup Bool)) *
          (1, v * (FreeGroup.of true) ^ (-(boolTrueExp v).toAdd)) *
          (FreeGroup.of true, FreeGroup.of true) ^ (boolTrueExp u).toAdd = (u, v) := by
      ext <;> simp [heq_exp, mul_assoc]
    rw [← hprod]; exact mul_mem (mul_mem hL hR) (zpow_mem h1 _)
  · rw [Subgroup.closure_le]
    rintro p (rfl | rfl | rfl) <;> simp [mem_grunewaldSubgroup_iff]

/-- Grunewald's subgroup `Group.grunewaldSubgroup` is finitely generated (in fact $3$-generated). -/
theorem fg_grunewaldSubgroup : grunewaldSubgroup.FG :=
  (Subgroup.fg_iff grunewaldSubgroup).mpr
    ⟨{(FreeGroup.of true, FreeGroup.of true), (FreeGroup.of false, 1), (1, FreeGroup.of false)},
      grunewaldSubgroup_eq_closure.symm,
      (Set.finite_singleton _).union ((Set.finite_singleton _).union (Set.finite_singleton _))⟩

end Group

end GrunewaldConstruction

/-! #### Finite group $\Gamma_n = V \times V \times V \times \mathbb{Z}/n\mathbb{Z}$ for
non-finite-presentability of Grunewald's subgroup -/

section GrunewaldGamma

private abbrev GrunewaldVec (n : ℕ) := ZMod n → ZMod 2

private def shiftZMod {n : ℕ} (s : ZMod n) (f : GrunewaldVec n) : GrunewaldVec n :=
  fun i ↦ f (i - s)

private lemma shiftZMod_zero {n : ℕ} (f : GrunewaldVec n) : shiftZMod 0 f = f := by
  funext i; simp [shiftZMod]

private lemma shiftZMod_add {n : ℕ} (s₁ s₂ : ZMod n) (f : GrunewaldVec n) :
    shiftZMod (s₁ + s₂) f = shiftZMod s₁ (shiftZMod s₂ f) := by
  funext i; simp [shiftZMod, sub_add_eq_sub_sub]

private lemma shiftZMod_vec_add {n : ℕ} (s : ZMod n) (f g : GrunewaldVec n) :
    shiftZMod s (f + g) = shiftZMod s f + shiftZMod s g := by funext i; simp [shiftZMod]

private lemma shiftZMod_vec_zero {n : ℕ} (s : ZMod n) : shiftZMod s (0 : GrunewaldVec n) = 0 := by
  funext i; simp [shiftZMod]

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> decide

private lemma grunewaldVec_add_self {n : ℕ} (f : GrunewaldVec n) : f + f = 0 := by
  funext i; exact zmod2_add_self (f i)

private def grunewaldOmega {n : ℕ} [NeZero n] (f g : GrunewaldVec n) : GrunewaldVec n :=
  fun k ↦ ∑ i : ZMod n, f (i + k) * g i

private lemma grunewaldOmega_zero_left {n : ℕ} [NeZero n] (g : GrunewaldVec n) :
    grunewaldOmega 0 g = 0 := by funext k; simp [grunewaldOmega]

private lemma grunewaldOmega_zero_right {n : ℕ} [NeZero n] (f : GrunewaldVec n) :
    grunewaldOmega f 0 = 0 := by funext k; simp [grunewaldOmega]

private lemma grunewaldOmega_add_left {n : ℕ} [NeZero n] (f₁ f₂ g : GrunewaldVec n) :
    grunewaldOmega (f₁ + f₂) g = grunewaldOmega f₁ g + grunewaldOmega f₂ g := by
  funext k; simp only [grunewaldOmega, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma grunewaldOmega_add_right {n : ℕ} [NeZero n] (f g₁ g₂ : GrunewaldVec n) :
    grunewaldOmega f (g₁ + g₂) = grunewaldOmega f g₁ + grunewaldOmega f g₂ := by
  funext k; simp only [grunewaldOmega, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma grunewaldOmega_shift {n : ℕ} [NeZero n] (s : ZMod n) (f g : GrunewaldVec n) :
    grunewaldOmega (shiftZMod s f) (shiftZMod s g) = grunewaldOmega f g := by
  funext k; simp only [grunewaldOmega, shiftZMod]
  refine Fintype.sum_equiv (Equiv.subRight s) _ _ fun i ↦ ?_
  have hsub : i + k - s = i - s + k := by ring
  rw [hsub]; rfl

@[ext]
private structure GrunewaldGamma (n : ℕ) where
  f : GrunewaldVec n
  g : GrunewaldVec n
  h : GrunewaldVec n
  s : ZMod n

private instance instGroupGrunewaldGamma (n : ℕ) [NeZero n] : Group (GrunewaldGamma n) where
  mul x y :=
    ⟨x.f + shiftZMod x.s y.f, x.g + shiftZMod x.s y.g,
      x.h + y.h + grunewaldOmega x.f (shiftZMod x.s y.g), x.s + y.s⟩
  one := ⟨0, 0, 0, 0⟩
  inv x := ⟨shiftZMod (-x.s) x.f, shiftZMod (-x.s) x.g, x.h + grunewaldOmega x.f x.g, -x.s⟩
  mul_assoc x y z := GrunewaldGamma.ext
    (by change (x.f + shiftZMod x.s y.f) + shiftZMod (x.s + y.s) z.f =
          x.f + shiftZMod x.s (y.f + shiftZMod y.s z.f)
        simp only [shiftZMod_vec_add, shiftZMod_add, add_assoc])
    (by change (x.g + shiftZMod x.s y.g) + shiftZMod (x.s + y.s) z.g =
          x.g + shiftZMod x.s (y.g + shiftZMod y.s z.g)
        simp only [shiftZMod_vec_add, shiftZMod_add, add_assoc])
    (by change (x.h + y.h + grunewaldOmega x.f (shiftZMod x.s y.g)) + z.h +
          grunewaldOmega (x.f + shiftZMod x.s y.f) (shiftZMod (x.s + y.s) z.g) =
        x.h + (y.h + z.h + grunewaldOmega y.f (shiftZMod y.s z.g)) +
          grunewaldOmega x.f (shiftZMod x.s (y.g + shiftZMod y.s z.g))
        simp only [shiftZMod_vec_add, shiftZMod_add, grunewaldOmega_add_left,
          grunewaldOmega_add_right, grunewaldOmega_shift]; abel)
    (add_assoc x.s y.s z.s)
  one_mul x := GrunewaldGamma.ext
    (by change 0 + shiftZMod 0 x.f = x.f; simp [shiftZMod_zero])
    (by change 0 + shiftZMod 0 x.g = x.g; simp [shiftZMod_zero])
    (by change 0 + x.h + grunewaldOmega 0 (shiftZMod 0 x.g) = x.h; simp [grunewaldOmega_zero_left])
    (zero_add x.s)
  mul_one x := GrunewaldGamma.ext
    (by change x.f + shiftZMod x.s 0 = x.f; simp [shiftZMod_vec_zero])
    (by change x.g + shiftZMod x.s 0 = x.g; simp [shiftZMod_vec_zero])
    (by change x.h + 0 + grunewaldOmega x.f (shiftZMod x.s 0) = x.h
        simp [shiftZMod_vec_zero, grunewaldOmega_zero_right])
    (add_zero x.s)
  inv_mul_cancel x := by
    refine GrunewaldGamma.ext
      (by change shiftZMod (-x.s) x.f + shiftZMod (-x.s) x.f = 0; exact grunewaldVec_add_self _)
      (by change shiftZMod (-x.s) x.g + shiftZMod (-x.s) x.g = 0; exact grunewaldVec_add_self _)
      ?_ (neg_add_cancel x.s)
    change (x.h + grunewaldOmega x.f x.g) + x.h +
        grunewaldOmega (shiftZMod (-x.s) x.f) (shiftZMod (-x.s) x.g) = 0
    rw [grunewaldOmega_shift]
    calc x.h + grunewaldOmega x.f x.g + x.h + grunewaldOmega x.f x.g
        = (x.h + x.h) + (grunewaldOmega x.f x.g + grunewaldOmega x.f x.g) := by abel
      _ = 0 := by rw [grunewaldVec_add_self, grunewaldVec_add_self, add_zero]

@[simp] private lemma gamma_mul_f {n : ℕ} [NeZero n] (x y : GrunewaldGamma n) :
    (x * y).f = x.f + shiftZMod x.s y.f := rfl

@[simp] private lemma gamma_mul_g {n : ℕ} [NeZero n] (x y : GrunewaldGamma n) :
    (x * y).g = x.g + shiftZMod x.s y.g := rfl

@[simp] private lemma gamma_mul_h {n : ℕ} [NeZero n] (x y : GrunewaldGamma n) :
    (x * y).h = x.h + y.h + grunewaldOmega x.f (shiftZMod x.s y.g) := rfl

@[simp] private lemma gamma_mul_s {n : ℕ} [NeZero n] (x y : GrunewaldGamma n) :
    (x * y).s = x.s + y.s := rfl

@[simp] private lemma gamma_inv_f {n : ℕ} [NeZero n] (x : GrunewaldGamma n) :
    x⁻¹.f = shiftZMod (-x.s) x.f := rfl

@[simp] private lemma gamma_inv_g {n : ℕ} [NeZero n] (x : GrunewaldGamma n) :
    x⁻¹.g = shiftZMod (-x.s) x.g := rfl

@[simp] private lemma gamma_inv_h {n : ℕ} [NeZero n] (x : GrunewaldGamma n) :
    x⁻¹.h = x.h + grunewaldOmega x.f x.g := rfl

@[simp] private lemma gamma_inv_s {n : ℕ} [NeZero n] (x : GrunewaldGamma n) : x⁻¹.s = -x.s := rfl

@[ext] private structure GrunewaldWreath (n : ℕ) where (v : GrunewaldVec n) (s : ZMod n)

private instance instGroupGrunewaldWreath (n : ℕ) : Group (GrunewaldWreath n) where
  mul x y := ⟨x.v + shiftZMod x.s y.v, x.s + y.s⟩
  one := ⟨0, 0⟩
  inv x := ⟨shiftZMod (-x.s) x.v, -x.s⟩
  mul_assoc x y z := GrunewaldWreath.ext
    (by change (x.v + shiftZMod x.s y.v) + shiftZMod (x.s + y.s) z.v =
          x.v + shiftZMod x.s (y.v + shiftZMod y.s z.v)
        simp [shiftZMod_vec_add, shiftZMod_add, add_assoc]) (add_assoc _ _ _)
  one_mul x := GrunewaldWreath.ext
    (by change 0 + shiftZMod 0 x.v = x.v; simp [shiftZMod_zero]) (zero_add _)
  mul_one x := GrunewaldWreath.ext
    (by change x.v + shiftZMod x.s 0 = x.v; simp [shiftZMod_vec_zero]) (add_zero _)
  inv_mul_cancel x := GrunewaldWreath.ext
    (by change shiftZMod (-x.s) x.v + shiftZMod (-x.s) x.v = 0; exact grunewaldVec_add_self _)
    (neg_add_cancel _)

private def grunewaldDelta {n : ℕ} (k : ZMod n) : GrunewaldVec n := fun i ↦ if i = k then 1 else 0

private lemma shiftZMod_grunewaldDelta {n : ℕ} (s k : ZMod n) :
    shiftZMod s (grunewaldDelta k) = grunewaldDelta (k + s) := by
  funext i; simp only [shiftZMod, grunewaldDelta]; congr 1; exact propext sub_eq_iff_eq_add

private lemma grunewaldOmega_delta {n : ℕ} [NeZero n] (a b : ZMod n) :
    grunewaldOmega (grunewaldDelta a) (grunewaldDelta b) = grunewaldDelta (a - b) := by
  funext k; simp only [grunewaldOmega, grunewaldDelta]; rw [Finset.sum_eq_single b]
  · simp only [↓reduceIte, mul_one]; congr 1; exact propext eq_sub_iff_add_eq'.symm
  · intro i _ hib; simp [hib]
  · intro hb; exact False.elim (hb (Finset.mem_univ b))

private def gammaProj1 {n : ℕ} [NeZero n] : GrunewaldGamma n →* GrunewaldWreath n :=
  { toFun := fun x ↦ ⟨x.f, x.s⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }

private def gammaProj2 {n : ℕ} [NeZero n] : GrunewaldGamma n →* GrunewaldWreath n :=
  { toFun := fun x ↦ ⟨x.g, x.s⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }

private def freeBoolToWreath {n : ℕ} : FreeGroup Bool →* GrunewaldWreath n :=
  FreeGroup.lift fun b ↦ if b then ⟨0, 1⟩ else ⟨grunewaldDelta 0, 0⟩

private def gammaCentralEmbed {n : ℕ} [NeZero n] :
    Multiplicative (GrunewaldVec n) →* GrunewaldGamma n where
  toFun v := ⟨0, 0, Multiplicative.toAdd v, 0⟩
  map_one' := rfl
  map_mul' _ _ := GrunewaldGamma.ext (by simp [shiftZMod_zero]) (by simp [shiftZMod_zero])
    (by simp [grunewaldOmega_zero_left]) (by simp)

private lemma gammaCentralEmbed_comm {n : ℕ} [NeZero n] (v : Multiplicative (GrunewaldVec n))
    (x : GrunewaldGamma n) :
    x * gammaCentralEmbed v * x⁻¹ = gammaCentralEmbed v := by
  refine GrunewaldGamma.ext
    (by simp [gammaCentralEmbed, shiftZMod_vec_zero, ← shiftZMod_add, shiftZMod_zero,
      grunewaldVec_add_self])
    (by simp [gammaCentralEmbed, shiftZMod_vec_zero, ← shiftZMod_add, shiftZMod_zero,
      grunewaldVec_add_self]) ?_ (by simp [gammaCentralEmbed])
  simp only [gamma_mul_h, gamma_mul_f, gamma_mul_s, gamma_inv_h, gamma_inv_g, gammaCentralEmbed,
    MonoidHom.coe_mk, OneHom.coe_mk, shiftZMod_vec_zero, grunewaldOmega_zero_right, add_zero,
    ← shiftZMod_add, add_neg_cancel, shiftZMod_zero]
  calc x.h + Multiplicative.toAdd v + (x.h + grunewaldOmega x.f x.g) + grunewaldOmega x.f x.g
      = Multiplicative.toAdd v + (x.h + x.h) +
          (grunewaldOmega x.f x.g + grunewaldOmega x.f x.g) := by abel
    _ = Multiplicative.toAdd v := by
        rw [grunewaldVec_add_self, grunewaldVec_add_self, add_zero, add_zero]

private lemma gamma_pow_shift {n : ℕ} [NeZero n] (k : ℕ) :
    (⟨0, 0, 0, (1 : ZMod n)⟩ : GrunewaldGamma n) ^ k = ⟨0, 0, 0, (k : ZMod n)⟩ := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact GrunewaldGamma.ext rfl rfl rfl (by change (0 : ZMod n) = ((0 : ℕ) : ZMod n); simp)
  | succ _ ih =>
    rw [pow_succ, ih]
    exact GrunewaldGamma.ext (by simp [shiftZMod_vec_zero]) (by simp [shiftZMod_vec_zero])
      (by simp [grunewaldOmega_zero_left]) (by push_cast; rfl)

private lemma gamma_conj_delta_left {n : ℕ} [NeZero n] (k : ℕ) :
    (⟨0, 0, 0, (1 : ZMod n)⟩ : GrunewaldGamma n) ^ k * ⟨grunewaldDelta 0, 0, 0, 0⟩ *
      ((⟨0, 0, 0, (1 : ZMod n)⟩ : GrunewaldGamma n) ^ k)⁻¹ =
      ⟨grunewaldDelta (k : ZMod n), 0, 0, 0⟩ := by
  rw [gamma_pow_shift]
  exact GrunewaldGamma.ext (by simp [shiftZMod_grunewaldDelta, shiftZMod_vec_zero])
    (by simp [shiftZMod_vec_zero]) (by simp [shiftZMod_vec_zero, grunewaldOmega_zero_right])
    (by simp)

private lemma gamma_commutator_delta {n : ℕ} [NeZero n] (k : ZMod n) :
    ⁅(⟨grunewaldDelta k, 0, 0, 0⟩ : GrunewaldGamma n), ⟨0, grunewaldDelta 0, 0, 0⟩⁆ =
      gammaCentralEmbed (Multiplicative.ofAdd (grunewaldDelta k)) := by
  rw [commutatorElement_def]
  have h1 : (⟨grunewaldDelta k, 0, 0, 0⟩ : GrunewaldGamma n) * ⟨0, grunewaldDelta 0, 0, 0⟩ =
      ⟨grunewaldDelta k, grunewaldDelta 0, grunewaldDelta k, 0⟩ := GrunewaldGamma.ext
    (by simp [shiftZMod_zero]) (by simp [shiftZMod_zero])
    (by simp [shiftZMod_zero, grunewaldOmega_delta]) (add_zero 0)
  have hinv1 : (⟨grunewaldDelta k, 0, 0, 0⟩ : GrunewaldGamma n)⁻¹ =
      ⟨grunewaldDelta k, 0, 0, 0⟩ := GrunewaldGamma.ext (by simp [shiftZMod_zero])
    (by simp [shiftZMod_zero]) (by simp [grunewaldOmega_zero_right]) (by simp)
  have hinv2 : (⟨0, grunewaldDelta 0, 0, 0⟩ : GrunewaldGamma n)⁻¹ =
      ⟨0, grunewaldDelta 0, 0, 0⟩ := GrunewaldGamma.ext (by simp [shiftZMod_zero])
    (by simp [shiftZMod_zero]) (by simp [grunewaldOmega_zero_left]) (by simp)
  rw [h1, hinv1, hinv2]
  have h2 : (⟨grunewaldDelta k, grunewaldDelta 0, grunewaldDelta k, 0⟩ : GrunewaldGamma n) *
      ⟨grunewaldDelta k, 0, 0, 0⟩ = ⟨0, grunewaldDelta 0, grunewaldDelta k, 0⟩ := GrunewaldGamma.ext
    (by simp [shiftZMod_zero, grunewaldVec_add_self]) (by simp [shiftZMod_zero])
    (by simp [shiftZMod_zero, grunewaldOmega_zero_right]) (add_zero 0)
  rw [h2]
  exact GrunewaldGamma.ext (by simp [gammaCentralEmbed, shiftZMod_zero])
    (by simp [gammaCentralEmbed, shiftZMod_zero, grunewaldVec_add_self])
    (by simp [gammaCentralEmbed, shiftZMod_zero, grunewaldOmega_zero_left]) (add_zero 0)

private lemma zmod2_val_add_nsmul {α : Type*} [AddCommMonoid α] (h2 : ∀ x : α, x + x = 0)
    (a b : ZMod 2) (x : α) : (a + b).val • x = a.val • x + b.val • x := by
  fin_cases a <;> fin_cases b
  · change (0 : ℕ) • x = (0 : ℕ) • x + (0 : ℕ) • x; simp
  · change (1 : ℕ) • x = (0 : ℕ) • x + (1 : ℕ) • x; simp
  · change (1 : ℕ) • x = (1 : ℕ) • x + (0 : ℕ) • x; simp
  · change (0 : ℕ) • x = (1 : ℕ) • x + (1 : ℕ) • x; simp [h2 x]

private lemma card_closure_le_two_pow_of_zmod2 {n : ℕ} [NeZero n]
    (T : Finset (GrunewaldVec n)) :
    Nat.card (AddSubgroup.closure (T : Set (GrunewaldVec n))) ≤ 2 ^ T.card := by
  classical
  let φ : (T → ZMod 2) → GrunewaldVec n := fun c ↦ ∑ t ∈ T.attach, (c t).val • t.1
  have hsurj : ∀ v ∈ AddSubgroup.closure (T : Set (GrunewaldVec n)), ∃ c : T → ZMod 2, φ c = v := by
    intro v hv
    refine AddSubgroup.closure_induction ?_ ⟨0, by simp [φ]⟩ ?_ ?_ hv
    · intro x hx
      refine ⟨fun t ↦ if t.1 = x then 1 else 0, ?_⟩
      change ∑ t ∈ T.attach, (if t.1 = x then (1 : ZMod 2) else 0).val • t.1 = x
      rw [Finset.sum_eq_single ⟨x, hx⟩]
      · simp only [↓reduceIte]; have h1 : (1 : ZMod 2).val = 1 := rfl; rw [h1, one_nsmul]
      · intro t _ hne; have hval : t.1 ≠ x := fun h ↦ hne (Subtype.ext h); simp [hval]
      · intro h; exact False.elim (h (Finset.mem_attach _ _))
    · intro x y _ _ ⟨cx, hcx⟩ ⟨cy, hcy⟩
      refine ⟨cx + cy, ?_⟩
      rw [← hcx, ← hcy]
      change ∑ t ∈ T.attach, (cx t + cy t).val • t.1 =
        (∑ t ∈ T.attach, (cx t).val • t.1) + ∑ t ∈ T.attach, (cy t).val • t.1
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ ↦
        zmod2_val_add_nsmul grunewaldVec_add_self (cx t) (cy t) t.1
    · intro x _ ⟨cx, hcx⟩
      exact ⟨cx, hcx.trans (neg_eq_iff_add_eq_zero.mpr (grunewaldVec_add_self x)).symm⟩
  let ψ : (T → ZMod 2) → AddSubgroup.closure (T : Set (GrunewaldVec n)) :=
    fun c ↦ ⟨φ c, sum_mem fun t _ ↦ nsmul_mem (AddSubgroup.subset_closure t.2) _⟩
  have hle : Nat.card (AddSubgroup.closure (T : Set (GrunewaldVec n))) ≤ Nat.card (T → ZMod 2) :=
    Nat.card_le_card_of_surjective ψ fun ⟨v, hv⟩ ↦ by
      obtain ⟨c, hc⟩ := hsurj v hv; exact ⟨c, Subtype.ext hc⟩
  simpa [Nat.card_eq_fintype_card, Fintype.card_pi, Fintype.card_coe] using hle

private lemma grunewald_ker_h_mem_closure {n : ℕ} [NeZero n]
    (piHom : FreeGroup (Fin 3) →* Group.grunewaldSubgroup)
    (Θ : FreeGroup (Fin 3) →* GrunewaldGamma n)
    (hker_central : ∀ w ∈ piHom.ker, Θ w = gammaCentralEmbed (Multiplicative.ofAdd (Θ w).h))
    {R₀ : Set (FreeGroup (Fin 3))} (hR₀fin : R₀.Finite)
    (hR₀eq : Subgroup.normalClosure R₀ = piHom.ker) :
    ∀ w ∈ piHom.ker,
      (Θ w).h ∈ AddSubgroup.closure ((hR₀fin.toFinset.image fun r ↦ (Θ r).h : Finset _) :
        Set (GrunewaldVec n)) := by
  classical
  set T : Finset (GrunewaldVec n) := hR₀fin.toFinset.image fun r ↦ (Θ r).h
  intro w hw; rw [← hR₀eq] at hw
  let K : Subgroup (FreeGroup (Fin 3)) :=
    { carrier := {u | u ∈ piHom.ker ∧ (Θ u).h ∈ AddSubgroup.closure (T : Set (GrunewaldVec n))}
      one_mem' := ⟨one_mem _, by rw [map_one]; exact zero_mem _⟩
      mul_mem' := fun {u v} ⟨hu, huT⟩ ⟨hv, hvT⟩ ↦ ⟨mul_mem hu hv, by
        have hmul : Θ (u * v) = gammaCentralEmbed (Multiplicative.ofAdd ((Θ u).h + (Θ v).h)) := by
          calc Θ (u * v) = Θ u * Θ v := map_mul Θ u v
            _ = gammaCentralEmbed (Multiplicative.ofAdd (Θ u).h) *
                  gammaCentralEmbed (Multiplicative.ofAdd (Θ v).h) := by
                rw [← hker_central u hu, ← hker_central v hv]
            _ = gammaCentralEmbed (Multiplicative.ofAdd ((Θ u).h + (Θ v).h)) := by
                rw [← map_mul, ← ofAdd_add]
        rw [congrArg GrunewaldGamma.h hmul]; exact add_mem huT hvT⟩
      inv_mem' := fun {u} ⟨hu, huT⟩ ↦ ⟨inv_mem hu, by
        have hinv : Θ u⁻¹ = gammaCentralEmbed (Multiplicative.ofAdd (-(Θ u).h)) := by
          calc Θ u⁻¹ = (Θ u)⁻¹ := map_inv Θ u
            _ = (gammaCentralEmbed (Multiplicative.ofAdd (Θ u).h))⁻¹ := by
                rw [← hker_central u hu]
            _ = gammaCentralEmbed (Multiplicative.ofAdd (-(Θ u).h)) := by
                rw [← map_inv, ← ofAdd_neg]
        rw [congrArg GrunewaldGamma.h hinv]; exact neg_mem huT⟩ }
  have hKnorm : K.Normal := ⟨fun u ⟨hu, huT⟩ x ↦ ⟨piHom.normal_ker.conj_mem u hu x, by
    have hconj : Θ (x * u * x⁻¹) = gammaCentralEmbed (Multiplicative.ofAdd (Θ u).h) := by
      calc Θ (x * u * x⁻¹) = Θ x * Θ u * (Θ x)⁻¹ := by simp [map_mul, map_inv]
        _ = Θ x * gammaCentralEmbed (Multiplicative.ofAdd (Θ u).h) * (Θ x)⁻¹ := by
            rw [← hker_central u hu]
        _ = gammaCentralEmbed (Multiplicative.ofAdd (Θ u).h) := gammaCentralEmbed_comm _ _
    rw [congrArg GrunewaldGamma.h hconj]; exact huT⟩⟩
  have hR₀K : R₀ ⊆ K := fun r hr ↦
    ⟨hR₀eq ▸ Subgroup.subset_normalClosure hr, AddSubgroup.subset_closure
      (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨r, hR₀fin.mem_toFinset.mpr hr, rfl⟩))⟩
  exact (Subgroup.normalClosure_le_normal hR₀K hw).2

end GrunewaldGamma

namespace Group

/-- **Grunewald's non-finite-presentability theorem**: the $3$-generated subgroup
`Group.grunewaldSubgroup` of $F_2 \times F_2$ is not finitely presented. -/
theorem not_isFinitelyPresented_grunewaldSubgroup :
    ¬ Group.IsFinitelyPresented grunewaldSubgroup := by
  classical
  intro hFP
  let g₀ : grunewaldSubgroup := ⟨(FreeGroup.of true, FreeGroup.of true), by simp⟩
  let g₁ : grunewaldSubgroup := ⟨(FreeGroup.of false, 1), by simp⟩
  let g₂ : grunewaldSubgroup := ⟨(1, FreeGroup.of false), by simp⟩
  let piHom : FreeGroup (Fin 3) →* grunewaldSubgroup := FreeGroup.lift ![g₀, g₁, g₂]
  have hpi_surj : Function.Surjective piHom := fun x ↦ by
    have hle : grunewaldSubgroup ≤ (grunewaldSubgroup.subtype.comp piHom).range := by
      intro y hy
      rw [grunewaldSubgroup_eq_closure] at hy
      refine Subgroup.closure_induction ?_ (one_mem _) (fun _ _ _ _ ↦ mul_mem)
        (fun _ _ ↦ inv_mem) hy
      rintro p (rfl | rfl | rfl)
      · exact ⟨FreeGroup.of 0, by simp [piHom, g₀]⟩
      · exact ⟨FreeGroup.of 1, by simp [piHom, g₁]⟩
      · exact ⟨FreeGroup.of 2, by simp [piHom, g₂]⟩
    obtain ⟨w, hw⟩ := hle x.2
    exact ⟨w, Subtype.ext hw⟩
  obtain ⟨R₀, hR₀fin, hR₀eq⟩ :=
    Group.IsFinitelyPresented.isFinitelyNormallyGenerated_ker hpi_surj
  let R₀F : Finset (FreeGroup (Fin 3)) := hR₀fin.toFinset
  let n : ℕ := R₀F.card + 1
  have : NeZero n := ⟨Nat.succ_ne_zero _⟩
  let Θ : FreeGroup (Fin 3) →* GrunewaldGamma n :=
    FreeGroup.lift ![⟨0, 0, 0, 1⟩, ⟨grunewaldDelta 0, 0, 0, 0⟩, ⟨0, grunewaldDelta 0, 0, 0⟩]
  have hproj1 : gammaProj1.comp Θ =
      freeBoolToWreath.comp ((MonoidHom.fst _ _).comp (grunewaldSubgroup.subtype.comp piHom)) := by
    refine FreeGroup.ext_hom _ _ fun i ↦ ?_
    fin_cases i
    · simp [Θ, piHom, g₀, gammaProj1, freeBoolToWreath]
    · simp [Θ, piHom, g₁, gammaProj1, freeBoolToWreath]
    · exact GrunewaldWreath.ext rfl rfl
  have hproj2 : gammaProj2.comp Θ =
      freeBoolToWreath.comp ((MonoidHom.snd _ _).comp (grunewaldSubgroup.subtype.comp piHom)) := by
    refine FreeGroup.ext_hom _ _ fun i ↦ ?_
    fin_cases i
    · simp [Θ, piHom, g₀, gammaProj2, freeBoolToWreath]
    · exact GrunewaldWreath.ext rfl rfl
    · simp [Θ, piHom, g₂, gammaProj2, freeBoolToWreath]
  have hker_central : ∀ w ∈ piHom.ker, Θ w = gammaCentralEmbed (Multiplicative.ofAdd (Θ w).h) := by
    intro w hw
    have hpiw : piHom w = 1 := MonoidHom.mem_ker.mp hw
    have hp1 : gammaProj1 (Θ w) = 1 := by
      calc gammaProj1 (Θ w) = (gammaProj1.comp Θ) w := rfl
        _ = freeBoolToWreath ((piHom w).1.1) := DFunLike.congr_fun hproj1 w
        _ = 1 := by rw [hpiw]; exact map_one _
    have hp2 : gammaProj2 (Θ w) = 1 := by
      calc gammaProj2 (Θ w) = (gammaProj2.comp Θ) w := rfl
        _ = freeBoolToWreath ((piHom w).1.2) := DFunLike.congr_fun hproj2 w
        _ = 1 := by rw [hpiw]; exact map_one _
    exact GrunewaldGamma.ext (congrArg GrunewaldWreath.v hp1)
      (congrArg GrunewaldWreath.v hp2) rfl (congrArg GrunewaldWreath.s hp1)
  let T : Finset (GrunewaldVec n) := R₀F.image fun r ↦ (Θ r).h
  have hker_sub_T : ∀ w ∈ piHom.ker, (Θ w).h ∈ AddSubgroup.closure (T : Set (GrunewaldVec n)) :=
    grunewald_ker_h_mem_closure piHom Θ hker_central hR₀fin hR₀eq
  have hdelta_mem : ∀ k : ℕ, grunewaldDelta (k : ZMod n) ∈
      AddSubgroup.closure (T : Set (GrunewaldVec n)) := fun k ↦ by
    let x0 : FreeGroup (Fin 3) := FreeGroup.of (0 : Fin 3)
    let x1 : FreeGroup (Fin 3) := FreeGroup.of (1 : Fin 3)
    let x2 : FreeGroup (Fin 3) := FreeGroup.of (2 : Fin 3)
    let rk : FreeGroup (Fin 3) := ⁅x0 ^ k * x1 * (x0 ^ k)⁻¹, x2⁆
    have hrk_ker : rk ∈ piHom.ker := by
      rw [MonoidHom.mem_ker]; apply Subtype.ext
      have h1 : (piHom (x0 ^ k * x1 * (x0 ^ k)⁻¹)).1 =
          (FreeGroup.of true ^ k * FreeGroup.of false * (FreeGroup.of true ^ k)⁻¹, 1) := by
        ext <;> simp [piHom, g₀, g₁, x0, x1]
      have h2 : (piHom x2).1 = (1, FreeGroup.of false) := by simp [piHom, g₂, x2]
      have hcomm : Commute (piHom (x0 ^ k * x1 * (x0 ^ k)⁻¹)).1 (piHom x2).1 := by
        rw [h1, h2]; exact Prod.ext (by simp) (by simp)
      have hval : (piHom rk).1 = ⁅(piHom (x0 ^ k * x1 * (x0 ^ k)⁻¹)).1, (piHom x2).1⁆ := by
        simp [rk, commutatorElement_def]
      rw [hval, commutatorElement_eq_one_iff_commute.mpr hcomm]; rfl
    have hΘrk : Θ rk = gammaCentralEmbed (Multiplicative.ofAdd (grunewaldDelta (k : ZMod n))) := by
      have h0 : Θ x0 = ⟨0, 0, 0, 1⟩ := by simp [Θ, x0]
      have h1 : Θ x1 = ⟨grunewaldDelta 0, 0, 0, 0⟩ := by simp [Θ, x1]
      have h2 : Θ x2 = ⟨0, grunewaldDelta 0, 0, 0⟩ := by simp [Θ, x2]
      rw [show Θ rk = ⁅Θ x0 ^ k * Θ x1 * (Θ x0 ^ k)⁻¹, Θ x2⁆ by
        simp [rk, map_commutatorElement], h0, h1, h2, gamma_conj_delta_left, gamma_commutator_delta]
    simpa [hΘrk, gammaCentralEmbed] using hker_sub_T rk hrk_ker
  have htop : AddSubgroup.closure (T : Set (GrunewaldVec n)) = ⊤ := by
    rw [eq_top_iff]; intro v _
    have hv : v = ∑ k : ZMod n, (v k).val • grunewaldDelta k := by
      funext i; rw [Finset.sum_apply, Finset.sum_eq_single i]
      · simp [grunewaldDelta, nsmul_eq_mul]
      · intro k _ hki; simp [grunewaldDelta, hki.symm]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    rw [hv]; refine sum_mem fun k _ ↦ nsmul_mem ?_ _
    have hk : ((k.val : ℕ) : ZMod n) = k := ZMod.natCast_zmod_val k
    rw [← hk]; exact hdelta_mem k.val
  have hcard_top : Nat.card (AddSubgroup.closure (T : Set (GrunewaldVec n))) = 2 ^ n := by
    rw [htop, Nat.card_congr AddSubgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card,
      Fintype.card_fun, ZMod.card 2, ZMod.card n]
  have hbound : 2 ^ n ≤ 2 ^ T.card := hcard_top ▸ card_closure_le_two_pow_of_zmod2 T
  exact not_lt_of_ge (hbound.trans (Nat.pow_le_pow_right (by omega) Finset.card_image_le))
    (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self R₀F.card))

/-- **Grunewald's Non-Coherence Theorem**: the direct product of two rank-$2$ free groups
`FreeGroup Bool × FreeGroup Bool` ($F_2 \times F_2$) is not coherent. -/
theorem not_isCoherent_freeGroup_bool_prod :
    ¬ Group.IsCoherent (FreeGroup Bool × FreeGroup Bool) := fun hCoh ↦
  not_isFinitelyPresented_grunewaldSubgroup
    (hCoh.isFinitelyPresented_of_fg grunewaldSubgroup fg_grunewaldSubgroup)

/-- The direct product `FreeGroup Bool × FreeGroup Bool` ($F_2 \times F_2$) is finitely
presented. -/
theorem isFinitelyPresented_freeGroup_bool_prod :
    Group.IsFinitelyPresented (FreeGroup Bool × FreeGroup Bool) :=
  inferInstance

/-- Positive and negative `[Nontrivial]` coherence witnesses: `FreeGroup Bool` is a nontrivial
coherent group, whereas `FreeGroup Bool × FreeGroup Bool` is a nontrivial finitely presented
group that is not coherent. -/
theorem exists_isCoherent_and_not_isCoherent :
    (∃ (G : Type) (_ : Group G), Nontrivial G ∧ Group.IsCoherent G) ∧
      (∃ (G : Type) (_ : Group G), Nontrivial G ∧ Group.IsFinitelyPresented G ∧
        ¬ Group.IsCoherent G) :=
  ⟨⟨FreeGroup Bool, inferInstance, inferInstance, isCoherent_freeGroup Bool⟩,
    ⟨FreeGroup Bool × FreeGroup Bool, inferInstance, inferInstance,
      isFinitelyPresented_freeGroup_bool_prod, not_isCoherent_freeGroup_bool_prod⟩⟩

/-- The $4$-commutator relator set on `Bool ⊕ Bool` presenting $F_2 \times F_2$:
`{⁅of (inl a), of (inr b)⁆ | a, b : Bool}`. -/
def freeGroupBoolProdRelators : Set (FreeGroup (Bool ⊕ Bool)) :=
  PresentedGroup.prodRelators (∅ : Set (FreeGroup Bool)) (∅ : Set (FreeGroup Bool))

/-- Unfolding lemma for `Group.freeGroupBoolProdRelators`. -/
theorem freeGroupBoolProdRelators_def :
    freeGroupBoolProdRelators =
      PresentedGroup.prodRelators (∅ : Set (FreeGroup Bool)) (∅ : Set (FreeGroup Bool)) := by
  rw [freeGroupBoolProdRelators]

/-- Membership characterization for `Group.freeGroupBoolProdRelators`: the relators are precisely
the four cross-factor commutators `⁅FreeGroup.of (Sum.inl a), FreeGroup.of (Sum.inr b)⁆` for
`a, b : Bool`. -/
@[simp, grind =]
theorem mem_freeGroupBoolProdRelators_iff {r : FreeGroup (Bool ⊕ Bool)} :
    r ∈ freeGroupBoolProdRelators ↔
      ∃ (a b : Bool),
        ⁅FreeGroup.of (Sum.inl a : Bool ⊕ Bool), FreeGroup.of (Sum.inr b : Bool ⊕ Bool)⁆ = r := by
  simp [freeGroupBoolProdRelators_def]

/-- Explicit isomorphism between $F_2 \times F_2 = \mathrm{FreeGroup}\;\mathrm{Bool} \times
\mathrm{FreeGroup}\;\mathrm{Bool}$ and the $4$-generator, $4$-commutator-relator presented group
`PresentedGroup Group.freeGroupBoolProdRelators`. -/
def freeGroupBoolProdEquivPresentedGroup :
    (FreeGroup Bool × FreeGroup Bool) ≃* PresentedGroup freeGroupBoolProdRelators :=
  ((MulEquiv.prodCongr
      (PresentedGroup.emptyRelatorsEquiv Bool).symm
      (PresentedGroup.emptyRelatorsEquiv Bool).symm).trans
    (PresentedGroup.prodPresentations
      (∅ : Set (FreeGroup Bool)) (∅ : Set (FreeGroup Bool))).symm).trans
    (PresentedGroup.equivOfNormalClosureEq (congrArg Subgroup.normalClosure
      freeGroupBoolProdRelators_def.symm))

/-- Evaluation of `freeGroupBoolProdEquivPresentedGroup.symm` on left generators. -/
@[simp, grind =]
theorem freeGroupBoolProdEquivPresentedGroup_symm_of_inl (a : Bool) :
    freeGroupBoolProdEquivPresentedGroup.symm (PresentedGroup.of (Sum.inl a)) =
      (FreeGroup.of a, 1) := by
  have hmk : PresentedGroup.of (rels := freeGroupBoolProdRelators) (Sum.inl a) =
      PresentedGroup.mk freeGroupBoolProdRelators (FreeGroup.of (Sum.inl a)) := rfl
  rw [freeGroupBoolProdEquivPresentedGroup, MulEquiv.symm_trans_apply, MulEquiv.symm_trans_apply,
    MulEquiv.symm_symm, hmk, PresentedGroup.equivOfNormalClosureEq_symm_mk]
  change ((PresentedGroup.emptyRelatorsEquiv Bool).symm.prodCongr
      (PresentedGroup.emptyRelatorsEquiv Bool).symm).symm
      (PresentedGroup.prodPresentations ∅ ∅ (PresentedGroup.of (Sum.inl a))) = _
  rw [PresentedGroup.prodPresentations_of_inl]
  change (PresentedGroup.emptyRelatorsEquiv Bool (PresentedGroup.of a),
    PresentedGroup.emptyRelatorsEquiv Bool 1) = (FreeGroup.of a, 1); simp

/-- Evaluation of `freeGroupBoolProdEquivPresentedGroup.symm` on right generators. -/
@[simp, grind =]
theorem freeGroupBoolProdEquivPresentedGroup_symm_of_inr (b : Bool) :
    freeGroupBoolProdEquivPresentedGroup.symm (PresentedGroup.of (Sum.inr b)) =
      (1, FreeGroup.of b) := by
  have hmk : PresentedGroup.of (rels := freeGroupBoolProdRelators) (Sum.inr b) =
      PresentedGroup.mk freeGroupBoolProdRelators (FreeGroup.of (Sum.inr b)) := rfl
  rw [freeGroupBoolProdEquivPresentedGroup, MulEquiv.symm_trans_apply, MulEquiv.symm_trans_apply,
    MulEquiv.symm_symm, hmk, PresentedGroup.equivOfNormalClosureEq_symm_mk]
  change ((PresentedGroup.emptyRelatorsEquiv Bool).symm.prodCongr
      (PresentedGroup.emptyRelatorsEquiv Bool).symm).symm
      (PresentedGroup.prodPresentations ∅ ∅ (PresentedGroup.of (Sum.inr b))) = _
  rw [PresentedGroup.prodPresentations_of_inr]
  change (PresentedGroup.emptyRelatorsEquiv Bool 1,
    PresentedGroup.emptyRelatorsEquiv Bool (PresentedGroup.of b)) = (1, FreeGroup.of b); simp

/-- Evaluation of `freeGroupBoolProdEquivPresentedGroup` on left generators. -/
@[simp, grind =]
theorem freeGroupBoolProdEquivPresentedGroup_of_left (a : Bool) :
    freeGroupBoolProdEquivPresentedGroup (FreeGroup.of a, 1) = PresentedGroup.of (Sum.inl a) := by
  apply freeGroupBoolProdEquivPresentedGroup.symm.injective; simp

/-- Evaluation of `freeGroupBoolProdEquivPresentedGroup` on right generators. -/
@[simp, grind =]
theorem freeGroupBoolProdEquivPresentedGroup_of_right (b : Bool) :
    freeGroupBoolProdEquivPresentedGroup (1, FreeGroup.of b) = PresentedGroup.of (Sum.inr b) := by
  apply freeGroupBoolProdEquivPresentedGroup.symm.injective; simp

end Group

end
