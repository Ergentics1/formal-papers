module

public import PaperLib.Computability.Automata.Recognisable
public import PaperLib.Computability.EffectiveAlgebra.Presentation
public import PaperLib.GroupTheory.Geometric.GraphProduct.Parabolic
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.Basic
public import PaperLib.Meta.Megatheorem

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Abelianization.Finite
import TauCeti.Computability.RE
import TauCeti.GroupTheory.Abelianization.Basic

/-!
# Equations with Recognisable Constraints over Graph Products of Finite Groups

This module provides the (under standard Lean axioms) structural foundations, the canonical
Diekert–Lohrey
decidability `megatheorem`, its `@[megatheorem_corollary]` consequences for graph products of
finite groups and right-angled Coxeter groups, and unconditional (under standard Lean axioms)
base-case and
hypothesis-sharpness witnesses:

1. **Abelianization and finite generation of graph products (under standard Lean axioms)**:
   - `PaperLib.SimpleGraph.GraphProduct.abelianizationEquivPi`: for a finite vertex type `V`, the
     abelianization of `Γ.GraphProduct G` is canonically isomorphic to `∀ v, Abelianization (G v)`.
   - `PaperLib.SimpleGraph.GraphProduct.finite_abelianization`, `instFiniteAbelianization`, and
     `isRecognisable_preimage_abelianization`: when `V` and every `G v` are finite,
     `Abelianization (Γ.GraphProduct G)` is finite, so every abelianization-saturated subset is
     recognisable.
   - `PaperLib.SimpleGraph.GraphProduct.generators`, `finGenerators`, `exists_finite_generators`,
     and `fg`: explicit vertex-union generating families and finite generation when `V` and every
     `G v` are finite.
   - `PaperLib.SimpleGraph.rightAngledCoxeterGroupEquivGraphProduct`: canonical isomorphism
     `Γ.RightAngledCoxeterGroup ≃* Γ.GraphProduct (fun _ ↦ Multiplicative (ZMod 2))`, yielding
     finite abelianization and finite generation of `Γ.RightAngledCoxeterGroup` for finite `V`.
2. **Canonical Diekert–Lohrey megatheorem and corollaries**:
   - `PaperLib.SimpleGraph.GraphProduct.diekertLohrey_computablePred_exists_solution_recognisable`:
     decidability (`ComputablePred`) of finite systems of equations with recognisable constraints
     over a graph product of finitely many finite groups (Diekert & Lohrey, IJAC 2008).
   - `@[megatheorem_corollary]` consequences for arbitrary finite constraint index types,
     unconstrained systems, and right-angled Coxeter groups.
3. **Unmarked (under standard Lean axioms) base-case and sharpness witnesses**:
   - Complete graph `Γ = ⊤`: `Γ.GraphProduct G` is finite, and satisfiability of finite systems
     of equations with arbitrary constraints is `ComputablePred` under standard Lean axioms.
   - Infinite vertex groups (`V = Fin 2`, `Γ = ⊥`, `G _ = Multiplicative ℤ`):
     `(⊥ : SimpleGraph (Fin 2)).GraphProduct (fun _ ↦ Multiplicative ℤ) ≃* FreeGroup (Fin 2)` has
     infinite abelianization, and neither `{1}` nor its commutator subgroup is recognisable.
   - Infinite graph (`V = ℕ`, `Γ = ⊥`, `G _ = Multiplicative (ZMod 2)`): the abelianization is
     infinite even though every vertex group is finite.

## Main declarations

* `PaperLib.SimpleGraph.GraphProduct.abelianizationEquivPi`,
  `PaperLib.SimpleGraph.GraphProduct.finite_abelianization`,
  `PaperLib.SimpleGraph.GraphProduct.instFiniteAbelianization`,
  `PaperLib.SimpleGraph.GraphProduct.isRecognisable_preimage_abelianization`.
* `PaperLib.SimpleGraph.GraphProduct.generators`,
  `PaperLib.SimpleGraph.GraphProduct.finGenerators`,
  `PaperLib.SimpleGraph.GraphProduct.exists_finite_generators`,
  `PaperLib.SimpleGraph.GraphProduct.fg`.
* `PaperLib.SimpleGraph.rightAngledCoxeterGroupEquivGraphProduct`,
  `PaperLib.SimpleGraph.RightAngledCoxeterGroup.finite_abelianization`,
  `PaperLib.SimpleGraph.RightAngledCoxeterGroup.instFiniteAbelianization`,
  `PaperLib.SimpleGraph.RightAngledCoxeterGroup.exists_finite_generators`.
* `PaperLib.SimpleGraph.GraphProduct.diekertLohrey_computablePred_exists_solution_recognisable`,
  `PaperLib.SimpleGraph.GraphProduct.computablePred_exists_solution_recognisable_of_finite`,
  `PaperLib.SimpleGraph.GraphProduct.computablePred_exists_solution`,
  `PaperLib.SimpleGraph.RightAngledCoxeterGroup.computablePred_exists_solution_recognisable`,
  `PaperLib.SimpleGraph.RightAngledCoxeterGroup.computablePred_exists_solution`.
* `PaperLib.SimpleGraph.GraphProduct.finite_top`,
  `PaperLib.SimpleGraph.GraphProduct.computablePred_exists_solution_of_finite`,
  `PaperLib.SimpleGraph.GraphProduct.computablePred_exists_solution_top`,
  `PaperLib.SimpleGraph.GraphProduct.botGraphProductIntEquivFreeGroup`,
  `PaperLib.SimpleGraph.GraphProduct.infinite_abelianization_bot_fin2_int`,
  `PaperLib.SimpleGraph.GraphProduct.not_finite_abelianization_bot_fin2_int`,
  `PaperLib.SimpleGraph.GraphProduct.not_isRecognisable_singleton_one_bot_fin2_int`,
  `PaperLib.SimpleGraph.GraphProduct.not_isRecognisable_commutator_bot_fin2_int`,
  `PaperLib.SimpleGraph.GraphProduct.infinite_abelianization_bot_nat_zmod2`,
  `PaperLib.SimpleGraph.GraphProduct.not_finite_abelianization_bot_nat_zmod2`.
-/

public section

open SimpleGraph SimpleGraph.GraphProduct

namespace PaperLib.SimpleGraph

/-! ### standard Lean axioms Abelianization and Finite Generators of Graph Products -/

namespace GraphProduct

section AbelianizationAndGenerators

variable {V : Type*} (Γ : SimpleGraph V) (G : V → Type*) [∀ v, Group (G v)]

/-- For a finite vertex type `V`, the abelianization of `Γ.GraphProduct G` is canonically
isomorphic to the direct product `∀ v, Abelianization (G v)` of the vertex abelianizations. -/
@[expose]
noncomputable def abelianizationEquivPi [Finite V] :
    Group.Abelianization (Γ.GraphProduct G) ≃* ∀ v, Group.Abelianization (G v) := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  let toPiGP : Γ.GraphProduct G →* ∀ v, Group.Abelianization (G v) :=
    lift (fun v ↦
      (MonoidHom.mulSingle (fun u ↦ Group.Abelianization (G u)) v).comp Group.Abelianization.of)
      fun _ _ _ _ _ ↦ Commute.all _ _
  let toPi : Group.Abelianization (Γ.GraphProduct G) →* ∀ v, Group.Abelianization (G v) :=
    Group.Abelianization.lift toPiGP
  let fromPi : (∀ v, Group.Abelianization (G v)) →* Group.Abelianization (Γ.GraphProduct G) :=
    { toFun := fun f ↦ ∏ v : V,
      Group.Abelianization.lift (Group.Abelianization.of.comp (of Γ G v)) (f v)
      map_one' := by simp
      map_mul' := fun f g ↦ by simp [Finset.prod_mul_distrib] }
  refine MonoidHom.toMulEquiv toPi fromPi ?_ ?_
  · apply Group.Abelianization.hom_ext
    apply hom_ext'
    intro v g
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, toPi, toPiGP, fromPi,
      MonoidHom.coe_mk, OneHom.coe_mk]
    rw [Finset.prod_eq_single v]
    · simp
    · intro u _ huv
      simp [Pi.mulSingle_eq_of_ne huv]
    · intro hv
      exact (hv (Finset.mem_univ v)).elim
  · refine MonoidHom.ext fun f ↦ funext fun v ↦ ?_
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, fromPi, MonoidHom.coe_mk, OneHom.coe_mk,
      map_prod, Finset.prod_apply]
    rw [Finset.prod_eq_single v]
    · obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (f v)
      rw [← hg]
      change toPi (Group.Abelianization.lift (Group.Abelianization.of.comp (of Γ G v))
        (Group.Abelianization.of g)) v = Group.Abelianization.of g
      simp [toPi, toPiGP]
    · intro u _ huv
      obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (f u)
      rw [← hg]
      change toPi (Group.Abelianization.lift (Group.Abelianization.of.comp (of Γ G u))
        (Group.Abelianization.of g)) v = 1
      simp [toPi, toPiGP, Pi.mulSingle_eq_of_ne huv.symm]
    · intro hv
      exact (hv (Finset.mem_univ v)).elim

/-- On vertex generators, `abelianizationEquivPi Γ G` projects onto the matching coordinate `v`. -/
@[simp, grind =]
theorem abelianizationEquivPi_of_same [Finite V] (v : V) (g : G v) :
    abelianizationEquivPi Γ G (Group.Abelianization.of (of Γ G v g)) v =
      Group.Abelianization.of g := by
  classical
  simp [abelianizationEquivPi]

/-- On vertex generators, `abelianizationEquivPi Γ G` vanishes on every other coordinate `u ≠ v`.
-/
@[simp, grind =]
theorem abelianizationEquivPi_of_ne [Finite V] {u v : V} (h : u ≠ v) (g : G v) :
    abelianizationEquivPi Γ G (Group.Abelianization.of (of Γ G v g)) u = 1 := by
  classical
  simp [abelianizationEquivPi, Pi.mulSingle_eq_of_ne h]

/-- Under standard Lean axioms, finiteness of the abelianization of a graph product of finitely
many finite groups. -/
theorem finite_abelianization [Finite V] [∀ v, Finite (G v)] :
    Finite (Group.Abelianization (Γ.GraphProduct G)) :=
  Finite.of_equiv (∀ v, Group.Abelianization (G v)) (abelianizationEquivPi Γ G).symm.toEquiv

/-- Instance form of `PaperLib.SimpleGraph.GraphProduct.finite_abelianization`. -/
instance instFiniteAbelianization [Finite V] [∀ v, Finite (G v)] :
    Finite (Group.Abelianization (Γ.GraphProduct G)) :=
  finite_abelianization Γ G

/-- For a graph product of finitely many finite groups, every abelianization-saturated subset
`Abelianization.of ⁻¹' S` is recognisable with respect to any generating family `P`. -/
theorem isRecognisable_preimage_abelianization [Finite V] [∀ v, Finite (G v)]
    {ι : Type*} (P : Group.Generators (Γ.GraphProduct G) ι)
    (S : Set (Group.Abelianization (Γ.GraphProduct G))) :
    P.IsRecognisable (Group.Abelianization.of ⁻¹' S) :=
  P.isRecognisable_preimage_abelianization S

/-- Canonical generating family for `Γ.GraphProduct G` indexed by the disjoint union `Σ v, G v` of
the vertex groups. -/
@[expose]
def generators : Group.Generators (Γ.GraphProduct G) (Σ v : V, G v) where
  val := fun p ↦ of Γ G p.1 p.2
  closure_eq_top := by
    have hrange : Set.range (fun p : Σ v : V, G v ↦ of Γ G p.1 p.2) =
        ⋃ v : V, Set.range (of Γ G v) := by
      ext x
      simp only [Set.mem_range, Set.mem_iUnion, Sigma.exists]
    rw [hrange]
    exact closure_iUnion_range_of

/-- Definitional generator evaluation of `PaperLib.SimpleGraph.GraphProduct.generators`. -/
@[simp, grind =]
theorem generators_val (p : Σ v : V, G v) :
    (generators Γ G).val p = of Γ G p.1 p.2 := rfl

/-- Explicit `Fin`-indexed finite generating family for `Γ.GraphProduct G` when `V` and every `G v`
are finite. -/
@[expose]
noncomputable def finGenerators [Finite V] [∀ v, Finite (G v)] :
    Group.Generators (Γ.GraphProduct G) (Fin (Nat.card (Σ v : V, G v))) := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : ∀ v, Fintype (G v) := fun v ↦ Fintype.ofFinite (G v)
  let e : (Σ v : V, G v) ≃ Fin (Nat.card (Σ v : V, G v)) :=
    Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card (α := Σ v : V, G v)).symm
  exact
    { val := fun i ↦ (generators Γ G).val (e.symm i)
      closure_eq_top := by
        rw [show Set.range (fun i ↦ (generators Γ G).val (e.symm i)) =
            Set.range (generators Γ G).val from by
          ext x
          exact ⟨fun ⟨i, hi⟩ ↦ ⟨e.symm i, hi⟩, fun ⟨p, hp⟩ ↦ ⟨e p, by simpa using hp⟩⟩]
        exact (generators Γ G).closure_eq_top }

/-- Every graph product of finitely many finite groups admits a finite `Fin`-indexed generating
family. -/
theorem exists_finite_generators [Finite V] [∀ v, Finite (G v)] :
    ∃ n : ℕ, Nonempty (Group.Generators (Γ.GraphProduct G) (Fin n)) :=
  ⟨Nat.card (Σ v : V, G v), ⟨finGenerators Γ G⟩⟩

/-- Every graph product of finitely many finite groups is finitely generated (`Group.FG`). -/
theorem fg [Finite V] [∀ v, Finite (G v)] : Group.FG (Γ.GraphProduct G) :=
  (generators Γ G).fg

end AbelianizationAndGenerators

end GraphProduct

/-! ### standard Lean axioms Bridge Between Right-Angled Coxeter Groups and Graph Products -/

section RACGBridge

variable {V : Type*} (Γ : SimpleGraph V)

private lemma zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Canonical group isomorphism identifying `Γ.RightAngledCoxeterGroup` with the graph product
`Γ.GraphProduct (fun _ ↦ Multiplicative (ZMod 2))`. -/
@[expose]
noncomputable def rightAngledCoxeterGroupEquivGraphProduct :
    Γ.RightAngledCoxeterGroup ≃* Γ.GraphProduct (fun _ ↦ Multiplicative (ZMod 2)) :=
  let toGP : Γ.RightAngledCoxeterGroup →* Γ.GraphProduct (fun _ ↦ Multiplicative (ZMod 2)) :=
    Γ.racgLift (fun v ↦ SimpleGraph.GraphProduct.of Γ _ v (Multiplicative.ofAdd (1 : ZMod 2)))
      (fun v ↦ by
        rw [← map_mul, ← ofAdd_add]
        have h2 : (1 : ZMod 2) + 1 = 0 := by decide
        rw [h2, ofAdd_zero, map_one])
      (fun hadj ↦ SimpleGraph.GraphProduct.commute_of_adj hadj _ _)
  let zmodHom (v : V) : Multiplicative (ZMod 2) →* Γ.RightAngledCoxeterGroup :=
    { toFun := fun a ↦ if Multiplicative.toAdd a = 0 then 1 else Γ.racgSimple v
      map_one' := by simp
      map_mul' := fun a b ↦ by
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        have h10 : (1 : ZMod 2) ≠ 0 := by decide
        rcases zmod_two_eq_zero_or_one (Multiplicative.toAdd a) with ha | ha <;>
          rcases zmod_two_eq_zero_or_one (Multiplicative.toAdd b) with hb | hb <;>
          simp [toAdd_mul, ha, hb, h11, h10] }
  let fromGP : Γ.GraphProduct (fun _ ↦ Multiplicative (ZMod 2)) →* Γ.RightAngledCoxeterGroup :=
    SimpleGraph.GraphProduct.lift zmodHom fun u v hadj a b ↦ by
      change Commute (if Multiplicative.toAdd a = 0 then 1 else Γ.racgSimple u)
        (if Multiplicative.toAdd b = 0 then 1 else Γ.racgSimple v)
      split_ifs
      · exact Commute.one_left _
      · exact Commute.one_left _
      · exact Commute.one_right _
      · exact Γ.commute_racgSimple_of_adj hadj
  MonoidHom.toMulEquiv toGP fromGP
    (Γ.racg_hom_ext fun v ↦ by
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      simp [toGP, fromGP, zmodHom, h10])
    (SimpleGraph.GraphProduct.hom_ext' fun v a ↦ by
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      rcases zmod_two_eq_zero_or_one (Multiplicative.toAdd a) with ha | ha
      · have ha' : a = 1 := Multiplicative.toAdd.injective ha
        subst ha'
        simp [toGP, fromGP, zmodHom]
      · have ha' : a = Multiplicative.ofAdd (1 : ZMod 2) := Multiplicative.toAdd.injective ha
        subst ha'
        simp [toGP, fromGP, zmodHom, h10])

/-- `rightAngledCoxeterGroupEquivGraphProduct` maps each simple reflection `Γ.racgSimple v` to the
nontrivial element of the `v`-th `Multiplicative (ZMod 2)` vertex group. -/
@[simp, grind =]
theorem rightAngledCoxeterGroupEquivGraphProduct_racgSimple (v : V) :
    rightAngledCoxeterGroupEquivGraphProduct Γ (Γ.racgSimple v) =
      SimpleGraph.GraphProduct.of Γ (fun _ ↦ Multiplicative (ZMod 2)) v
        (Multiplicative.ofAdd (1 : ZMod 2)) := by
  change (Γ.racgLift
    (fun u ↦ SimpleGraph.GraphProduct.of Γ _ u (Multiplicative.ofAdd (1 : ZMod 2)))
    (fun u ↦ by
      rw [← map_mul, ← ofAdd_add]
      have h2 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [h2, ofAdd_zero, map_one])
    (fun hadj ↦ SimpleGraph.GraphProduct.commute_of_adj hadj _ _)) (Γ.racgSimple v) = _
  rw [Γ.racgLift_racgSimple]

/-- The inverse of `rightAngledCoxeterGroupEquivGraphProduct` maps the generator of the `v`-th
`Multiplicative (ZMod 2)` vertex group back to `Γ.racgSimple v`. -/
@[simp, grind =]
theorem rightAngledCoxeterGroupEquivGraphProduct_symm_of (v : V) :
    (rightAngledCoxeterGroupEquivGraphProduct Γ).symm
        (SimpleGraph.GraphProduct.of Γ (fun _ ↦ Multiplicative (ZMod 2)) v
          (Multiplicative.ofAdd (1 : ZMod 2))) =
      Γ.racgSimple v := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp [rightAngledCoxeterGroupEquivGraphProduct, h10]

private lemma finite_multiplicative_zmod_two : Finite (Multiplicative (ZMod 2)) :=
  Finite.of_equiv (ZMod 2) Multiplicative.ofAdd

/-- Under standard Lean axioms, finiteness of the abelianization of a finite-graph Right-Angled
Coxeter Group. -/
theorem RightAngledCoxeterGroup.finite_abelianization [Finite V] :
    Finite (Group.Abelianization Γ.RightAngledCoxeterGroup) := by
  have _ : Finite (Multiplicative (ZMod 2)) := finite_multiplicative_zmod_two
  have _ : Finite (Group.Abelianization (Γ.GraphProduct (fun _ ↦ Multiplicative (ZMod 2)))) :=
    GraphProduct.finite_abelianization Γ (fun _ ↦ Multiplicative (ZMod 2))
  let eAb : Group.Abelianization Γ.RightAngledCoxeterGroup ≃*
      Group.Abelianization (Γ.GraphProduct (fun _ ↦ Multiplicative (ZMod 2))) :=
    MonoidHom.toMulEquiv
      (Group.Abelianization.map (rightAngledCoxeterGroupEquivGraphProduct Γ).toMonoidHom)
      (Group.Abelianization.map (rightAngledCoxeterGroupEquivGraphProduct Γ).symm.toMonoidHom)
      (by apply Group.Abelianization.hom_ext; ext x; simp)
      (by apply Group.Abelianization.hom_ext; ext x; simp)
  exact Finite.of_equiv _ eAb.symm.toEquiv

/-- Instance form of `PaperLib.SimpleGraph.RightAngledCoxeterGroup.finite_abelianization`. -/
instance RightAngledCoxeterGroup.instFiniteAbelianization [Finite V] :
    Finite (Group.Abelianization Γ.RightAngledCoxeterGroup) :=
  RightAngledCoxeterGroup.finite_abelianization Γ

/-- Every finite-graph Right-Angled Coxeter Group admits a finite `Fin`-indexed generating family.
-/
theorem RightAngledCoxeterGroup.exists_finite_generators [Finite V] :
    ∃ n : ℕ, Nonempty (Group.Generators Γ.RightAngledCoxeterGroup (Fin n)) := by
  have _ : Finite (Multiplicative (ZMod 2)) := finite_multiplicative_zmod_two
  obtain ⟨n, ⟨P⟩⟩ :=
    GraphProduct.exists_finite_generators Γ (fun _ ↦ Multiplicative (ZMod 2))
  let e := (rightAngledCoxeterGroupEquivGraphProduct Γ).symm
  refine ⟨n, ⟨{ val := fun i ↦ e (P.val i), closure_eq_top := ?_ }⟩⟩
  have hrange : Set.range (fun i ↦ e (P.val i)) = e.toMonoidHom '' Set.range P.val :=
    Set.range_comp e.toMonoidHom P.val
  rw [hrange, ← MonoidHom.map_closure e.toMonoidHom, P.closure_eq_top,
    Subgroup.map_top_of_surjective e.toMonoidHom e.surjective]

end RACGBridge

/-! ### standard Lean axioms Positive Base Case and Hypothesis-Sharpness Witnesses -/

namespace GraphProduct

section BaseCaseTop

private def wordVarBound {ι : Type*} [Primcodable ι] (w : FreeGroup (ι ⊕ ℕ)) : ℕ :=
  (w.primToWord.map fun p ↦ p.1.elim (fun _ ↦ 0) (fun n ↦ n + 1)).foldr max 0

private def sysVarBound {ι κ : Type*} [Primcodable ι]
    (c : List (FreeGroup (ι ⊕ ℕ)) × List (ℕ × κ)) : ℕ :=
  max ((c.1.map wordVarBound).foldr max 0) ((c.2.map fun p ↦ p.1 + 1).foldr max 0)

private lemma primrec_foldr_max : Primrec (fun L : List ℕ ↦ L.foldr max 0) :=
  (Primrec.list_foldr Primrec.id (Primrec.const 0)
    (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
    fun L ↦ by
      induction L with
      | nil => rfl
      | cons a l ih => simp [List.foldr_cons]

private lemma primrec_wordVarBound {ι : Type*} [Primcodable ι] :
    Primrec (wordVarBound (ι := ι)) := by
  have helim : Primrec fun p : (ι ⊕ ℕ) × Bool ↦ p.1.elim (fun _ ↦ 0) (fun n ↦ n + 1) :=
    (Primrec.sumCasesOn Primrec.fst (Primrec.const 0).to₂
      (Primrec.succ.comp Primrec.snd).to₂).of_eq fun p ↦ by
      cases p.1 <;> rfl
  exact primrec_foldr_max.comp
    (Primrec.list_map FreeGroup.primrec_primToWord (helim.comp Primrec.snd).to₂)

private lemma primrec_sysVarBound {ι κ : Type*} [Primcodable ι] [Primcodable κ] :
    Primrec (sysVarBound (ι := ι) (κ := κ)) := by
  have h1 : Primrec fun c : List (FreeGroup (ι ⊕ ℕ)) × List (ℕ × κ) ↦
      (c.1.map wordVarBound).foldr max 0 :=
    primrec_foldr_max.comp
      (Primrec.list_map Primrec.fst (primrec_wordVarBound.comp Primrec.snd).to₂)
  have h2 : Primrec fun c : List (FreeGroup (ι ⊕ ℕ)) × List (ℕ × κ) ↦
      (c.2.map fun p ↦ p.1 + 1).foldr max 0 :=
    primrec_foldr_max.comp
      (Primrec.list_map Primrec.snd
        (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)).to₂)
  exact Primrec.nat_max.comp h1 h2

private lemma le_foldr_max_of_mem {a : ℕ} {L : List ℕ} (ha : a ∈ L) : a ≤ L.foldr max 0 := by
  induction L with
  | nil => cases ha
  | cons b l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp ha with rfl | hl
    · exact le_max_left _ _
    · exact (ih hl).trans (le_max_right _ _)

private lemma lt_wordVarBound_of_mem {ι : Type*} [Primcodable ι] {w : FreeGroup (ι ⊕ ℕ)}
    {n : ℕ} {b : Bool} (hmem : (Sum.inr n, b) ∈ w.primToWord) : n < wordVarBound w := by
  have hle : n + 1 ≤ wordVarBound w :=
    le_foldr_max_of_mem (List.mem_map.mpr ⟨(Sum.inr n, b), hmem, rfl⟩)
  omega

private lemma lt_sysVarBound_of_eq {ι κ : Type*} [Primcodable ι]
    {c : List (FreeGroup (ι ⊕ ℕ)) × List (ℕ × κ)} {w : FreeGroup (ι ⊕ ℕ)}
    (hw : w ∈ c.1) {n : ℕ} {b : Bool} (hmem : (Sum.inr n, b) ∈ w.primToWord) :
    n < sysVarBound c := by
  have h1 : n < wordVarBound w := lt_wordVarBound_of_mem hmem
  have h2 : wordVarBound w ≤ (c.1.map wordVarBound).foldr max 0 :=
    le_foldr_max_of_mem (List.mem_map.mpr ⟨w, hw, rfl⟩)
  exact lt_of_lt_of_le (lt_of_lt_of_le h1 h2) (le_max_left _ _)

private lemma lt_sysVarBound_of_con {ι κ : Type*} [Primcodable ι]
    {c : List (FreeGroup (ι ⊕ ℕ)) × List (ℕ × κ)} {p : ℕ × κ} (hp : p ∈ c.2) :
    p.1 < sysVarBound c := by
  have h1 : p.1 + 1 ≤ (c.2.map fun q ↦ q.1 + 1).foldr max 0 :=
    le_foldr_max_of_mem (List.mem_map.mpr ⟨p, hp, rfl⟩)
  have h2 : p.1 + 1 ≤ sysVarBound c := h1.trans (le_max_right _ _)
  omega

private def allFinTuples (k : ℕ) : ℕ → List (List (Fin k))
  | 0 => [[]]
  | n + 1 =>
    (allFinTuples k n).flatMap fun t ↦ (List.finRange k).map fun x ↦ x :: t

private lemma primrec_allFinTuples (k : ℕ) : Primrec (allFinTuples k) := by
  have hstep : Primrec₂ fun (_ : ℕ) (acc : List (List (Fin k))) ↦
      acc.flatMap fun t ↦ (List.finRange k).map fun x ↦ x :: t := by
    refine Primrec₂.mk ?_
    exact Primrec.list_flatMap Primrec.snd <|
      Primrec₂.mk <|
        Primrec.list_map (Primrec.const (List.finRange k))
          (Primrec.list_cons.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂
  refine (Primrec.nat_rec' Primrec.id (Primrec.const [[]])
    (hstep.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
    fun n ↦ ?_
  change (Nat.rec [[]]
    (fun _ acc ↦ acc.flatMap fun t ↦ (List.finRange k).map fun x ↦ x :: t) n) = allFinTuples k n
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa [allFinTuples] using congrArg
      (fun acc : List (List (Fin k)) ↦ acc.flatMap fun t ↦ (List.finRange k).map fun x ↦ x :: t) ih

private lemma mem_allFinTuples_of_length {k n : ℕ} {t : List (Fin k)} (ht : t.length = n) :
    t ∈ allFinTuples k n := by
  induction n generalizing t with
  | zero =>
    cases t with
    | nil => simp [allFinTuples]
    | cons _ _ => simp at ht
  | succ n ih =>
    cases t with
    | nil => simp at ht
    | cons x tl =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at ht
      simp only [allFinTuples, List.mem_flatMap, List.mem_map]
      exact ⟨tl, ih ht, x, List.mem_finRange x, rfl⟩

private lemma freeGroup_lift_eq_of_agree_on_primToWord {α H : Type*} [Primcodable α] [Group H]
    {f g : α → H} {w : FreeGroup α} (h : ∀ p ∈ w.primToWord, f p.1 = g p.1) :
    FreeGroup.lift f w = FreeGroup.lift g w := by
  conv_lhs => rw [← FreeGroup.mk_primToWord w]
  conv_rhs => rw [← FreeGroup.mk_primToWord w]
  rw [FreeGroup.lift_mk, FreeGroup.lift_mk]
  congr 1
  refine List.map_congr_left fun p hp ↦ ?_
  rw [h p hp]

/-- Under standard Lean axioms, finiteness of a graph product of finitely many finite groups over
the complete graph
`⊤`. -/
theorem finite_top {V : Type*} [Finite V] {G : V → Type*} [∀ v, Group (G v)] [∀ v, Finite (G v)] :
    Finite ((⊤ : SimpleGraph V).GraphProduct G) :=
  Finite.of_equiv (∀ v, G v) (topEquivPi G).symm.toEquiv

/-- Under standard Lean axioms, decidability of finite systems of equations with arbitrary indexed
constraints over
any finite group `H`, proved by explicit finite exhaustive search over assignments to all occurring
variables. -/
theorem computablePred_exists_solution_of_finite {H : Type*} [Group H] [Finite H]
    {ι : Type*} [Finite ι] [Primcodable ι] (f : ι → H)
    {κ : Type*} [Finite κ] [Primcodable κ] (L : κ → Set H) :
    ComputablePred fun c : List (FreeGroup (ι ⊕ ℕ)) × List (ℕ × κ) ↦
      ∃ σ : ℕ → H,
        (∀ w ∈ c.1, FreeGroup.lift (Sum.elim f σ) w = 1) ∧
        (∀ p ∈ c.2, σ p.1 ∈ L p.2) := by
  let _ : Fintype H := Fintype.ofFinite H
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : Fintype κ := Fintype.ofFinite κ
  classical
  let k := Fintype.card H
  let e : H ≃ Fin k := Fintype.equivFin H
  let mulFin : Fin k → Fin k → Fin k := fun a b ↦ e (e.symm a * e.symm b)
  let invFin : Fin k → Fin k := fun a ↦ e (e.symm a)⁻¹
  let oneFin : Fin k := e 1
  let fFin : ι → Fin k := fun i ↦ e (f i)
  let memLFin : κ → Fin k → Bool := fun j a ↦ decide (e.symm a ∈ L j)
  have hmul : Primrec₂ mulFin :=
    Primrec₂.mk (Primrec.dom_finite fun p : Fin k × Fin k ↦ mulFin p.1 p.2)
  have hinv : Primrec invFin := Primrec.dom_finite invFin
  have hfFin : Primrec fFin := Primrec.dom_finite fFin
  have hmemL : Primrec₂ memLFin :=
    Primrec₂.mk (Primrec.dom_finite fun p : κ × Fin k ↦ memLFin p.1 p.2)
  let evalLetter (t : List (Fin k)) (p : (ι ⊕ ℕ) × Bool) : Fin k :=
    let base : Fin k := p.1.elim fFin (fun n ↦ t.getD n oneFin)
    cond p.2 base (invFin base)
  let evalWord (t : List (Fin k)) (w : FreeGroup (ι ⊕ ℕ)) : Fin k :=
    (w.primToWord.map (evalLetter t)).foldr mulFin oneFin
  have hevalLetter : Primrec₂ evalLetter := by
    refine Primrec₂.mk ?_
    have hbase : Primrec fun q : List (Fin k) × ((ι ⊕ ℕ) × Bool) ↦
        q.2.1.elim fFin (fun n ↦ q.1.getD n oneFin) :=
      (Primrec.sumCasesOn (Primrec.fst.comp Primrec.snd)
        (hfFin.comp Primrec.snd).to₂
        ((Primrec.list_getD (α := Fin k) oneFin).comp
          (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).of_eq fun q ↦ by
        cases q.2.1 <;> rfl
    exact Primrec.cond (Primrec.snd.comp Primrec.snd) hbase (hinv.comp hbase)
  have hevalWord : Primrec₂ evalWord := by
    refine Primrec₂.mk ?_
    have hmap : Primrec fun q : List (Fin k) × FreeGroup (ι ⊕ ℕ) ↦
        q.2.primToWord.map (evalLetter q.1) :=
      Primrec.list_map (FreeGroup.primrec_primToWord.comp Primrec.snd)
        (hevalLetter.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
    exact Primrec.list_foldr hmap (Primrec.const oneFin)
      (hmul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  have hevalWord_eq (t : List (Fin k)) (w : FreeGroup (ι ⊕ ℕ)) :
      e.symm (evalWord t w) =
        FreeGroup.lift (Sum.elim f (fun n ↦ e.symm (t.getD n oneFin))) w := by
    conv_rhs => rw [← FreeGroup.mk_primToWord w, FreeGroup.lift_mk]
    dsimp only [evalWord]
    induction w.primToWord with
    | nil => simp [oneFin]
    | cons p l ih =>
      simp only [List.map_cons, List.foldr_cons, List.prod_cons]
      have hmul_eq : e.symm (mulFin (evalLetter t p) ((l.map (evalLetter t)).foldr mulFin oneFin)) =
          e.symm (evalLetter t p) * e.symm ((l.map (evalLetter t)).foldr mulFin oneFin) := by
        simp [mulFin]
      rw [hmul_eq, ih]
      congr 1
      rcases p with ⟨i | n, b⟩ <;> cases b <;> simp [evalLetter, fFin, invFin]
  have hcheckEq : ComputablePred fun p : (List (FreeGroup (ι ⊕ ℕ)) × List (ℕ × κ)) × List (Fin k) ↦
      ∀ w ∈ p.1.1, evalWord p.2 w = oneFin :=
    ComputablePred.forall_mem_list
      (Computable.fst.comp Computable.fst)
      ((hevalWord.to_comp.comp (Computable.snd.comp Computable.fst)
        Computable.snd).computablePred_eq (Computable.const oneFin))
  have hcheckCon : ComputablePred fun p : (List (FreeGroup (ι ⊕ ℕ)) × List (ℕ × κ)) × List (Fin k) ↦
      ∀ q ∈ p.1.2, memLFin q.2 (p.2.getD q.1 oneFin) = true :=
    ComputablePred.forall_mem_list
      (Computable.snd.comp Computable.fst)
      ((hmemL.to_comp.comp (Computable.snd.comp Computable.snd)
        ((Primrec.list_getD (α := Fin k) oneFin).to_comp.comp
          (Computable.snd.comp Computable.fst)
          (Computable.fst.comp Computable.snd))).computablePred_eq
        (Computable.const true))
  have hsearch : ComputablePred fun c : List (FreeGroup (ι ⊕ ℕ)) × List (ℕ × κ) ↦
      ∃ t ∈ allFinTuples k (sysVarBound c),
        (∀ w ∈ c.1, evalWord t w = oneFin) ∧
        (∀ q ∈ c.2, memLFin q.2 (t.getD q.1 oneFin) = true) :=
    PaperLib.ComputablePred.exists_mem_list
      ((primrec_allFinTuples k).comp primrec_sysVarBound).to_comp
      (ComputablePred.and hcheckEq hcheckCon)
  refine hsearch.of_eq fun c ↦ ?_
  constructor
  · rintro ⟨t, _, heq, hcon⟩
    refine ⟨fun n ↦ e.symm (t.getD n oneFin), fun w hw ↦ ?_, fun q hq ↦ ?_⟩
    · rw [← hevalWord_eq t w, heq w hw]
      simp [oneFin]
    · have hmq := hcon q hq
      simpa [memLFin] using hmq
  · rintro ⟨σ, hσeq, hσcon⟩
    let t : List (Fin k) := List.ofFn fun i : Fin (sysVarBound c) ↦ e (σ i.1)
    have hget {n : ℕ} (hn : n < sysVarBound c) : e.symm (t.getD n oneFin) = σ n := by
      have hlen : n < t.length := by simpa [t] using hn
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
      simp [t]
    refine ⟨t, mem_allFinTuples_of_length (by simp [t]), fun w hw ↦ ?_, fun q hq ↦ ?_⟩
    · apply e.symm.injective
      rw [hevalWord_eq t w]
      have hagree : ∀ p ∈ w.primToWord,
          Sum.elim f (fun n ↦ e.symm (t.getD n oneFin)) p.1 = Sum.elim f σ p.1 := by
        rintro ⟨i | n, b⟩ hp
        · rfl
        · exact hget (lt_sysVarBound_of_eq hw hp)
      rw [freeGroup_lift_eq_of_agree_on_primToWord hagree, hσeq w hw]
      simp [oneFin]
    · have hqlt : q.1 < sysVarBound c := lt_sysVarBound_of_con hq
      change decide (e.symm (t.getD q.1 oneFin) ∈ L q.2) = true
      rw [hget hqlt, decide_eq_true_eq]
      exact hσcon q hq

/-- **Base Case (under standard Lean axioms) (`Γ = ⊤`)**: over the complete graph `⊤` on a finite
vertex type `V` with
finite vertex groups `G v`, satisfiability of finite systems of equations with arbitrary indexed
constraints in `(⊤ : SimpleGraph V).GraphProduct G` is `ComputablePred` without invoking any
megatheorem. -/
theorem computablePred_exists_solution_top {V : Type*} [Finite V]
    {G : V → Type*} [∀ v, Group (G v)] [∀ v, Finite (G v)]
    {ι : Type*} [Finite ι] [Primcodable ι]
    (P : Group.Generators ((⊤ : SimpleGraph V).GraphProduct G) ι)
    {m : ℕ} (L : Fin m → Set ((⊤ : SimpleGraph V).GraphProduct G)) :
    ComputablePred fun c : List (FreeGroup (ι ⊕ ℕ)) × List (ℕ × Fin m) ↦
      ∃ σ : ℕ → (⊤ : SimpleGraph V).GraphProduct G,
        (∀ w ∈ c.1, FreeGroup.lift (Sum.elim P.val σ) w = 1) ∧
        (∀ p ∈ c.2, σ p.1 ∈ L p.2) := by
  have _ : Finite ((⊤ : SimpleGraph V).GraphProduct G) := finite_top
  exact computablePred_exists_solution_of_finite P.val L

end BaseCaseTop

section SharpnessWitnesses

/-- On the edgeless graph `⊥`, the graph product of copies of `Multiplicative ℤ` is canonically
isomorphic to `FreeGroup V`. -/
@[expose]
def botGraphProductIntEquivFreeGroup (V : Type*) :
    (⊥ : SimpleGraph V).GraphProduct (fun _ ↦ Multiplicative ℤ) ≃* FreeGroup V := by
  let toFG : (⊥ : SimpleGraph V).GraphProduct (fun _ ↦ Multiplicative ℤ) →* FreeGroup V :=
    lift (fun v ↦ zpowersHom (FreeGroup V) (FreeGroup.of v))
      fun _ _ h ↦ ((SimpleGraph.bot_adj _ _).mp h).elim
  let fromFG : FreeGroup V →* (⊥ : SimpleGraph V).GraphProduct (fun _ ↦ Multiplicative ℤ) :=
    FreeGroup.lift fun v ↦ of ⊥ (fun _ ↦ Multiplicative ℤ) v (Multiplicative.ofAdd (1 : ℤ))
  refine MonoidHom.toMulEquiv toFG fromFG ?_ ?_
  · apply hom_ext'
    intro v g
    have hg : g = Multiplicative.ofAdd (1 : ℤ) ^ (Multiplicative.toAdd g) := by
      simp [← ofAdd_zsmul]
    conv_lhs => rw [hg]
    conv_rhs => rw [hg]
    simp [toFG, fromFG]
  · ext v
    simp [toFG, fromFG]

/-- **Sharpness (under standard Lean axioms) Witness 1 (dropping `[∀ v, Finite (G v)]`)**: the
abelianization of
`(⊥ : SimpleGraph (Fin 2)).GraphProduct (fun _ ↦ Multiplicative ℤ)` is infinite. -/
theorem infinite_abelianization_bot_fin2_int :
    Infinite (Group.Abelianization
      ((⊥ : SimpleGraph (Fin 2)).GraphProduct (fun _ ↦ Multiplicative ℤ))) := by
  let e : Group.Abelianization
      ((⊥ : SimpleGraph (Fin 2)).GraphProduct (fun _ ↦ Multiplicative ℤ)) ≃*
      (Fin 2 → Group.Abelianization (Multiplicative ℤ)) :=
    abelianizationEquivPi (⊥ : SimpleGraph (Fin 2)) (fun _ ↦ Multiplicative ℤ)
  let proj : (Fin 2 → Group.Abelianization (Multiplicative ℤ)) → ℤ :=
    fun f ↦ Multiplicative.toAdd (Group.Abelianization.lift (MonoidHom.id (Multiplicative ℤ)) (f 0))
  have hsurj : Function.Surjective (proj ∘ e) := fun z ↦ by
    refine ⟨Group.Abelianization.of (of (⊥ : SimpleGraph (Fin 2)) (fun _ ↦ Multiplicative ℤ) 0
      (Multiplicative.ofAdd z)), ?_⟩
    simp [proj, e]
  exact Infinite.of_surjective (proj ∘ e) hsurj

/-- Negated form of `infinite_abelianization_bot_fin2_int`: finite abelianization fails once
`[∀ v, Finite (G v)]` is dropped. -/
theorem not_finite_abelianization_bot_fin2_int :
    ¬ Finite (Group.Abelianization
      ((⊥ : SimpleGraph (Fin 2)).GraphProduct (fun _ ↦ Multiplicative ℤ))) := fun h ↦ by
  have _ : Infinite (Group.Abelianization
      ((⊥ : SimpleGraph (Fin 2)).GraphProduct (fun _ ↦ Multiplicative ℤ))) :=
    infinite_abelianization_bot_fin2_int
  exact not_finite (Group.Abelianization
    ((⊥ : SimpleGraph (Fin 2)).GraphProduct (fun _ ↦ Multiplicative ℤ)))

/-- **Sharpness (under standard Lean axioms) Witness 2 (non-recognisable singleton)**: in
`(⊥ : SimpleGraph (Fin 2)).GraphProduct (fun _ ↦ Multiplicative ℤ)`, the singleton `{1}` is not
recognisable with respect to any generating family `P`. -/
theorem not_isRecognisable_singleton_one_bot_fin2_int {ι : Type*}
    (P : Group.Generators
      ((⊥ : SimpleGraph (Fin 2)).GraphProduct (fun _ ↦ Multiplicative ℤ)) ι) :
    ¬ P.IsRecognisable ({1} : Set _) := by
  have _ : Infinite (Group.Abelianization
      ((⊥ : SimpleGraph (Fin 2)).GraphProduct (fun _ ↦ Multiplicative ℤ))) :=
    infinite_abelianization_bot_fin2_int
  have _ : Infinite ((⊥ : SimpleGraph (Fin 2)).GraphProduct (fun _ ↦ Multiplicative ℤ)) :=
    Infinite.of_surjective Group.Abelianization.of QuotientGroup.mk_surjective
  exact P.not_isRecognisable_of_infinite_of_finite_of_nonempty
    (Set.finite_singleton 1) (Set.singleton_nonempty 1)

/-- **Sharpness (under standard Lean axioms) Witness 3 (non-recognisable commutator subgroup)**:
unlike a graph product
of finitely many finite groups (where `Abelianization.of ⁻¹' {1}` is always recognisable), the
commutator subgroup of `(⊥ : SimpleGraph (Fin 2)).GraphProduct (fun _ ↦ Multiplicative ℤ)` is not
recognisable. -/
theorem not_isRecognisable_commutator_bot_fin2_int {ι : Type*}
    (P : Group.Generators
      ((⊥ : SimpleGraph (Fin 2)).GraphProduct (fun _ ↦ Multiplicative ℤ)) ι) :
    ¬ P.IsRecognisable
      ((Group.Abelianization.of ⁻¹' ({1} : Set (Group.Abelianization _))) :
        Set ((⊥ : SimpleGraph (Fin 2)).GraphProduct (fun _ ↦ Multiplicative ℤ))) := by
  let H := (⊥ : SimpleGraph (Fin 2)).GraphProduct (fun _ ↦ Multiplicative ℤ)
  intro hrec
  rw [Group.Generators.isRecognisable_iff_exists_normal_finiteIndex] at hrec
  obtain ⟨N, _, hfi, hN⟩ := hrec
  have hle : N ≤ commutator H := by
    intro g hg
    have hmk : QuotientGroup.mk' N (1 : H) = QuotientGroup.mk' N g := by
      rw [map_one, eq_comm, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact hg
    have h1 : (1 : H) ∈ (Group.Abelianization.of ⁻¹' ({1} : Set (Group.Abelianization H))) := by
      simp
    have hg' := (hN 1 g hmk).mp h1
    simpa [Group.Abelianization.of_eq_one_iff] using hg'
  have _ : Finite (H ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  let q : H ⧸ N →* Group.Abelianization H :=
    QuotientGroup.lift N Group.Abelianization.of fun g hg ↦
      Group.Abelianization.of_eq_one_iff.mpr (hle hg)
  have hq : Function.Surjective q := fun y ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    exact ⟨QuotientGroup.mk g, rfl⟩
  have hfinAb : Finite (Group.Abelianization H) := Finite.of_surjective q hq
  exact not_finite_abelianization_bot_fin2_int hfinAb

/-- **Sharpness (under standard Lean axioms) Witness 4 (dropping `[Finite V]`)**: the abelianization
of the infinite
edgeless graph product `(⊥ : SimpleGraph ℕ).GraphProduct (fun _ ↦ Multiplicative (ZMod 2))` is
infinite even though every vertex group is finite of order `2`. -/
theorem infinite_abelianization_bot_nat_zmod2 :
    Infinite (Group.Abelianization
      ((⊥ : SimpleGraph ℕ).GraphProduct (fun _ ↦ Multiplicative (ZMod 2)))) := by
  let H := (⊥ : SimpleGraph ℕ).GraphProduct (fun _ ↦ Multiplicative (ZMod 2))
  let ψ : H →* (ℕ → Multiplicative (ZMod 2)) :=
    lift (fun n ↦ MonoidHom.mulSingle (fun _ ↦ Multiplicative (ZMod 2)) n)
      fun _ _ _ _ _ ↦ Commute.all _ _
  let φ : Group.Abelianization H →* (ℕ → Multiplicative (ZMod 2)) := Group.Abelianization.lift ψ
  let f : ℕ → Group.Abelianization H := fun n ↦
    Group.Abelianization.of
      (of (⊥ : SimpleGraph ℕ) (fun _ ↦ Multiplicative (ZMod 2)) n
        (Multiplicative.ofAdd (1 : ZMod 2)))
  have hinj : Function.Injective f := by
    intro m n hmn
    have heval := congrArg (fun x ↦ φ x m) hmn
    change (ψ (of (⊥ : SimpleGraph ℕ) _ m (Multiplicative.ofAdd (1 : ZMod 2)))) m =
      (ψ (of (⊥ : SimpleGraph ℕ) _ n (Multiplicative.ofAdd (1 : ZMod 2)))) m at heval
    by_contra hne
    have hL : (ψ (of (⊥ : SimpleGraph ℕ) _ m (Multiplicative.ofAdd (1 : ZMod 2)))) m =
        Multiplicative.ofAdd (1 : ZMod 2) := by
      dsimp only [ψ]
      rw [lift_of (Γ := (⊥ : SimpleGraph ℕ))]
      simp
    have hR : (ψ (of (⊥ : SimpleGraph ℕ) _ n (Multiplicative.ofAdd (1 : ZMod 2)))) m = 1 := by
      dsimp only [ψ]
      rw [lift_of (Γ := (⊥ : SimpleGraph ℕ))]
      simp [Pi.mulSingle_eq_of_ne hne]
    rw [hL, hR] at heval
    exact (show (1 : ZMod 2) ≠ 0 by decide) (Multiplicative.ofAdd.injective heval)
  exact Infinite.of_injective f hinj

/-- Negated form of `infinite_abelianization_bot_nat_zmod2`: finite abelianization fails once
`[Finite V]` is dropped. -/
theorem not_finite_abelianization_bot_nat_zmod2 :
    ¬ Finite (Group.Abelianization
      ((⊥ : SimpleGraph ℕ).GraphProduct (fun _ ↦ Multiplicative (ZMod 2)))) := fun h ↦ by
  have _ : Infinite (Group.Abelianization
      ((⊥ : SimpleGraph ℕ).GraphProduct (fun _ ↦ Multiplicative (ZMod 2)))) :=
    infinite_abelianization_bot_nat_zmod2
  exact not_finite (Group.Abelianization
    ((⊥ : SimpleGraph ℕ).GraphProduct (fun _ ↦ Multiplicative (ZMod 2))))

end SharpnessWitnesses

/-! ### Canonical Diekert–Lohrey Megatheorem and Corollaries -/

section DiekertLohreyMegatheorem

/-- **Diekert–Lohrey Decidability Theorem for Equations over Graph Products of Finite Groups**
(V. Diekert and M. Lohrey, *Word equations over graph products*, Internat. J. Algebra Comput. 18
(2008), no. 3, 493–533):
For any finite simple graph `Γ` on `V`, any family `G : V → Type v` of finite vertex groups, any
finite `Primcodable` generating family `P : Group.Generators (Γ.GraphProduct G) ι`, and any finite
collection `L : Fin m → Set (Γ.GraphProduct G)` of recognisable subsets
(`∀ j, P.IsRecognisable (L j)`), the satisfiability problem for finite systems of equations with
recognisable variable constraints in `Γ.GraphProduct G` is decidable (`ComputablePred`). -/
megatheorem diekertLohrey_computablePred_exists_solution_recognisable.{u, v, w}
    {V : Type u} [Finite V] (Γ : SimpleGraph V)
    {G : V → Type v} [∀ v, Group (G v)] [∀ v, Finite (G v)]
    {ι : Type w} [Finite ι] [Primcodable ι]
    (P : Group.Generators (Γ.GraphProduct G) ι)
    {m : ℕ} (L : Fin m → Set (Γ.GraphProduct G))
    (hL : ∀ j : Fin m, P.IsRecognisable (L j)) :
    ComputablePred fun c : List (FreeGroup (ι ⊕ ℕ)) × List (ℕ × Fin m) ↦
      ∃ σ : ℕ → Γ.GraphProduct G,
        (∀ w ∈ c.1, FreeGroup.lift (Sum.elim P.val σ) w = 1) ∧
        (∀ p ∈ c.2, σ p.1 ∈ L p.2)

/-- Diekert–Lohrey decidability parameterized by an arbitrary finite `Primcodable` constraint index
type `κ`. -/
@[megatheorem_corollary]
theorem computablePred_exists_solution_recognisable_of_finite
    {V : Type*} [Finite V] (Γ : SimpleGraph V)
    {G : V → Type*} [∀ v, Group (G v)] [∀ v, Finite (G v)]
    {ι : Type*} [Finite ι] [Primcodable ι]
    (P : Group.Generators (Γ.GraphProduct G) ι)
    {κ : Type*} [Finite κ] [Primcodable κ]
    (L : κ → Set (Γ.GraphProduct G))
    (hL : ∀ j : κ, P.IsRecognisable (L j)) :
    ComputablePred fun c : List (FreeGroup (ι ⊕ ℕ)) × List (ℕ × κ) ↦
      ∃ σ : ℕ → Γ.GraphProduct G,
        (∀ w ∈ c.1, FreeGroup.lift (Sum.elim P.val σ) w = 1) ∧
        (∀ p ∈ c.2, σ p.1 ∈ L p.2) := by
  let _ : Fintype κ := Fintype.ofFinite κ
  let e : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  have hmain := diekertLohrey_computablePred_exists_solution_recognisable Γ P
    (fun j ↦ L (e.symm j)) (fun j ↦ hL (e.symm j))
  let tr : List (FreeGroup (ι ⊕ ℕ)) × List (ℕ × κ) →
      List (FreeGroup (ι ⊕ ℕ)) × List (ℕ × Fin (Fintype.card κ)) :=
    fun c ↦ (c.1, c.2.map fun p ↦ (p.1, e p.2))
  have htr : Computable tr :=
    Computable.pair Computable.fst <|
      Computable.list_map Computable.snd
        (Computable.pair (Computable.fst.comp Computable.snd)
          ((Primrec.dom_finite e).to_comp.comp (Computable.snd.comp Computable.snd))).to₂
  have hpull : ComputablePred fun c : List (FreeGroup (ι ⊕ ℕ)) × List (ℕ × κ) ↦
      ∃ σ : ℕ → Γ.GraphProduct G,
        (∀ w ∈ (tr c).1, FreeGroup.lift (Sum.elim P.val σ) w = 1) ∧
        (∀ p ∈ (tr c).2, σ p.1 ∈ L (e.symm p.2)) :=
    ⟨fun c ↦ hmain.choose (tr c), hmain.choose_spec.comp htr⟩
  refine hpull.of_eq fun c ↦ ?_
  constructor
  · rintro ⟨σ, h1, h2⟩
    refine ⟨σ, h1, fun p hp ↦ ?_⟩
    have hmem := h2 (p.1, e p.2) (List.mem_map.mpr ⟨p, hp, rfl⟩)
    simpa using hmem
  · rintro ⟨σ, h1, h2⟩
    refine ⟨σ, h1, fun q hq ↦ ?_⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    simpa using h2 p hp

/-- Unconstrained Diophantine satisfiability (finite systems of equations with constants over a
finite generating family `P`) is decidable in every graph product of finitely many finite groups.
-/
@[megatheorem_corollary]
theorem computablePred_exists_solution
    {V : Type*} [Finite V] (Γ : SimpleGraph V)
    {G : V → Type*} [∀ v, Group (G v)] [∀ v, Finite (G v)]
    {ι : Type*} [Finite ι] [Primcodable ι]
    (P : Group.Generators (Γ.GraphProduct G) ι) :
    ComputablePred fun eqs : List (FreeGroup (ι ⊕ ℕ)) ↦
      ∃ σ : ℕ → Γ.GraphProduct G,
        ∀ w ∈ eqs, FreeGroup.lift (Sum.elim P.val σ) w = 1 := by
  have hmain := diekertLohrey_computablePred_exists_solution_recognisable Γ P
    (m := 0) (fun j ↦ j.elim0) (fun j ↦ j.elim0)
  let tr : List (FreeGroup (ι ⊕ ℕ)) → List (FreeGroup (ι ⊕ ℕ)) × List (ℕ × Fin 0) :=
    fun eqs ↦ (eqs, [])
  have htr : Computable tr := Computable.pair Computable.id (Computable.const [])
  have hpull : ComputablePred fun eqs : List (FreeGroup (ι ⊕ ℕ)) ↦
      ∃ σ : ℕ → Γ.GraphProduct G,
        (∀ w ∈ (tr eqs).1, FreeGroup.lift (Sum.elim P.val σ) w = 1) ∧
        (∀ p ∈ (tr eqs).2, σ p.1 ∈ p.2.elim0) :=
    ⟨fun eqs ↦ hmain.choose (tr eqs), hmain.choose_spec.comp htr⟩
  refine hpull.of_eq fun eqs ↦ ?_
  simp [tr]

end DiekertLohreyMegatheorem

end GraphProduct

/-! ### Corollaries for Right-Angled Coxeter Groups -/

namespace RightAngledCoxeterGroup

section Decidability

/-- **Decidability of Equations with Recognisable Constraints in Right-Angled Coxeter Groups**:
for any finite simple graph `Γ`, finite `Primcodable` generating family `P` of
`Γ.RightAngledCoxeterGroup`, and finite family `L : Fin m → Set Γ.RightAngledCoxeterGroup` of
recognisable subsets, satisfiability of finite systems of equations with `L`-constraints is
`ComputablePred`. -/
@[megatheorem_corollary]
theorem computablePred_exists_solution_recognisable
    {V : Type*} [Finite V] (Γ : SimpleGraph V)
    {ι : Type*} [Finite ι] [Primcodable ι]
    (P : Group.Generators Γ.RightAngledCoxeterGroup ι)
    {m : ℕ} (L : Fin m → Set Γ.RightAngledCoxeterGroup)
    (hL : ∀ j : Fin m, P.IsRecognisable (L j)) :
    ComputablePred fun c : List (FreeGroup (ι ⊕ ℕ)) × List (ℕ × Fin m) ↦
      ∃ σ : ℕ → Γ.RightAngledCoxeterGroup,
        (∀ w ∈ c.1, FreeGroup.lift (Sum.elim P.val σ) w = 1) ∧
        (∀ p ∈ c.2, σ p.1 ∈ L p.2) := by
  have _ : Finite (Multiplicative (ZMod 2)) := finite_multiplicative_zmod_two
  let e := rightAngledCoxeterGroupEquivGraphProduct Γ
  let P' : Group.Generators (Γ.GraphProduct (fun _ ↦ Multiplicative (ZMod 2))) ι :=
    { val := fun i ↦ e (P.val i)
      closure_eq_top := by
        have hrange : Set.range (fun i ↦ e (P.val i)) = e.toMonoidHom '' Set.range P.val :=
          Set.range_comp e.toMonoidHom P.val
        rw [hrange, ← MonoidHom.map_closure e.toMonoidHom, P.closure_eq_top,
          Subgroup.map_top_of_surjective e.toMonoidHom e.surjective] }
  have hL' : ∀ j : Fin m, P'.IsRecognisable (e.symm ⁻¹' L j) := fun j ↦
    Group.Generators.isRecognisable_preimage P' P e.symm.toMonoidHom (hL j)
  have hmain := GraphProduct.diekertLohrey_computablePred_exists_solution_recognisable Γ P'
    (fun j ↦ e.symm ⁻¹' L j) hL'
  refine hmain.of_eq fun c ↦ ?_
  constructor
  · rintro ⟨τ, h1, h2⟩
    refine ⟨fun n ↦ e.symm (τ n), fun w hw ↦ ?_, fun p hp ↦ h2 p hp⟩
    have hcomp : FreeGroup.lift (Sum.elim P.val (fun n ↦ e.symm (τ n))) =
        e.symm.toMonoidHom.comp (FreeGroup.lift (Sum.elim P'.val τ)) := by
      ext x
      cases x with
      | inl i => simp [P']
      | inr n => simp
    rw [hcomp, MonoidHom.comp_apply, h1 w hw, map_one]
  · rintro ⟨σ, h1, h2⟩
    refine ⟨fun n ↦ e (σ n), fun w hw ↦ ?_, fun p hp ↦ by simpa using h2 p hp⟩
    have hcomp : FreeGroup.lift (Sum.elim P'.val (fun n ↦ e (σ n))) =
        e.toMonoidHom.comp (FreeGroup.lift (Sum.elim P.val σ)) := by
      ext x
      cases x with
      | inl i => simp [P']
      | inr n => simp
    rw [hcomp, MonoidHom.comp_apply, h1 w hw, map_one]

/-- Unconstrained Diophantine satisfiability is decidable in every finite-graph Right-Angled
Coxeter Group. -/
@[megatheorem_corollary]
theorem computablePred_exists_solution
    {V : Type*} [Finite V] (Γ : SimpleGraph V)
    {ι : Type*} [Finite ι] [Primcodable ι]
    (P : Group.Generators Γ.RightAngledCoxeterGroup ι) :
    ComputablePred fun eqs : List (FreeGroup (ι ⊕ ℕ)) ↦
      ∃ σ : ℕ → Γ.RightAngledCoxeterGroup,
        ∀ w ∈ eqs, FreeGroup.lift (Sum.elim P.val σ) w = 1 := by
  have hmain := computablePred_exists_solution_recognisable Γ P
    (m := 0) (fun j ↦ j.elim0) (fun j ↦ j.elim0)
  let tr : List (FreeGroup (ι ⊕ ℕ)) → List (FreeGroup (ι ⊕ ℕ)) × List (ℕ × Fin 0) :=
    fun eqs ↦ (eqs, [])
  have htr : Computable tr := Computable.pair Computable.id (Computable.const [])
  have hpull : ComputablePred fun eqs : List (FreeGroup (ι ⊕ ℕ)) ↦
      ∃ σ : ℕ → Γ.RightAngledCoxeterGroup,
        (∀ w ∈ (tr eqs).1, FreeGroup.lift (Sum.elim P.val σ) w = 1) ∧
        (∀ p ∈ (tr eqs).2, σ p.1 ∈ p.2.elim0) :=
    ⟨fun eqs ↦ hmain.choose (tr eqs), hmain.choose_spec.comp htr⟩
  refine hpull.of_eq fun eqs ↦ ?_
  simp [tr]

end Decidability

end RightAngledCoxeterGroup

end PaperLib.SimpleGraph
