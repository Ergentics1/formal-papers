module

public import PaperLib.Algebra.Group.OmegaGroup.PolyadditiveMap
public import PaperLib.ModelTheory.UniversalAlgebra.Product
public import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# Higgins $\Omega$-Groups, Distributive $\Omega$-Groups, Homomorphisms, and $\Omega$-Subgroups

This module formalizes purely algebraic signatures
(`PaperLib.FirstOrder.Language.ofAlgebraicSignature`), Higgins (1956) $\Omega$-groups
(`PaperLib.IsOmegaGroup`) and distributive $\Omega$-groups (`PaperLib.IsDistributiveOmegaGroup`)
over a first-order language $\mathcal{L}$, coordinate operation laws, non-Abelian subgroup
difference closure, the Abelian telescoping difference identity, $\Omega$-group homomorphisms
(`PaperLib.IsOmegaGroupHom`, `PaperLib.OmegaGroupHom`) and isomorphisms
(`PaperLib.IsOmegaGroupEquiv`, `PaperLib.OmegaGroupEquiv`), $\Omega$-subgroups
(`PaperLib.IsOmegaSubgroup`, `PaperLib.OmegaSubgroup`) with their complete lattice structure,
homomorphic images (`PaperLib.OmegaGroupHom.range`, `PaperLib.OmegaGroupHom.rangeEquiv`),
canonical structures over `FirstOrder.Language.empty`, `PaperLib.mulLanguage`, and direct
products, and separation witnesses on $\mathbb{Z}$ and $\mathbb{Z} \times \mathbb{Z}$ (including
a zero-symmetric left near-ring separating Higgins $\Omega$-groups from distributive
$\Omega$-groups).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.FirstOrder.Language.ofAlgebraicSignature`: purely algebraic language on operation
  symbols `F`.
- `PaperLib.IsOmegaGroup`: Higgins's zero-preservation axiom $\omega^G(0, \dots, 0) = 0$ for all
  arities $n \in \mathbb{N}$ (including $0$-ary constants) on an additive group $G$.
- `PaperLib.IsDistributiveOmegaGroup`: distributive (polyadditive) Higgins $\Omega$-group predicate
  requiring `IsOmegaGroup` together with coordinatewise additivity of all function symbols of
  $\mathcal{L}$ on $G$.
- `PaperLib.IsOmegaGroupHom`, `PaperLib.OmegaGroupHom`: $\mathcal{L}$-compatible additive monoid
  homomorphisms.
- `PaperLib.IsOmegaGroupEquiv`, `PaperLib.OmegaGroupEquiv`: $\mathcal{L}$-compatible additive
  isomorphisms.
- `PaperLib.IsOmegaSubgroup`, `PaperLib.OmegaSubgroup`: $\mathcal{L}$-closed additive subgroups,
  subtype structure, and complete lattice structure.
- `PaperLib.OmegaGroupHom.range`, `PaperLib.OmegaGroupHom.rangeEquiv`: homomorphic image
  $\Omega$-subgroup and injective range isomorphism over algebraic languages.
- `PaperLib.MulLanguageFunc`, `PaperLib.mulLanguage`, `PaperLib.mulLanguageOp`: binary
  multiplication language and its canonical structure.

## Main results

- `PaperLib.IsOmegaGroup.funMap_zero`, `PaperLib.IsOmegaGroup.funMap_const_zero`,
  `PaperLib.IsOmegaGroup.funMap_eq_zero_of_forall_eq_zero`: zero-preservation laws for Higgins
  $\Omega$-groups across all arities (including $0$-ary constant symbols).
- `PaperLib.IsDistributiveOmegaGroup.funMap_update_zero`,
  `PaperLib.IsDistributiveOmegaGroup.funMap_eq_zero_of_eq_zero`,
  `PaperLib.IsDistributiveOmegaGroup.funMap_update_neg`,
  `PaperLib.IsDistributiveOmegaGroup.funMap_update_sub`,
  `PaperLib.IsDistributiveOmegaGroup.funMap_update_nsmul`,
  `PaperLib.IsDistributiveOmegaGroup.funMap_update_zsmul`: coordinate operation laws for
  distributive $\Omega$-group operators.
- `PaperLib.IsDistributiveOmegaGroup.funMap_hybridTuple_eq_sub`,
  `PaperLib.IsDistributiveOmegaGroup.funMap_sub_mem_of_hybridTuple_mem`,
  `PaperLib.IsDistributiveOmegaGroup.funMap_sub_eq_sum_hybridTuple`: non-Abelian subgroup
  difference closure and Abelian telescoping difference identity.
- `PaperLib.OmegaSubgroup.instCompleteLattice`,
  `PaperLib.OmegaSubgroup.coe_bot_eq_singleton_zero_iff`,
  `PaperLib.OmegaSubgroup.isOmegaSubgroup_bot`, `PaperLib.OmegaSubgroup.bot_eq`,
  `PaperLib.OmegaSubgroup.coe_bot`, `PaperLib.OmegaSubgroup.mem_bot_iff_eq_zero`,
  `PaperLib.OmegaSubgroup.isOmegaGroup`, `PaperLib.OmegaSubgroup.isDistributiveOmegaGroup`:
  complete lattice of $\Omega$-subgroups, unconditional bottom characterization, and inheritance.
- `PaperLib.isOmegaGroup_empty`, `PaperLib.isDistributiveOmegaGroup_empty`,
  `PaperLib.isOmegaGroup_mulLanguage`, `PaperLib.isDistributiveOmegaGroup_mulLanguage`,
  `PaperLib.IsOmegaGroup.pi`, `PaperLib.IsOmegaGroup.prod`,
  `PaperLib.IsDistributiveOmegaGroup.pi`, `PaperLib.IsDistributiveOmegaGroup.prod`: canonical
  instances and direct products.
- `PaperLib.exists_isOmegaGroup_nontrivial`,
  `PaperLib.exists_isDistributiveOmegaGroup_nontrivial`,
  `PaperLib.exists_isOmegaGroup_not_isDistributiveOmegaGroup`, `PaperLib.exists_not_isOmegaGroup`,
  `PaperLib.exists_isOmegaGroupHom_nontrivial`, `PaperLib.exists_not_isOmegaGroupHom`,
  `PaperLib.exists_isOmegaGroupEquiv_nontrivial`, `PaperLib.exists_not_isOmegaGroupEquiv`,
  `PaperLib.exists_isOmegaSubgroup_nontrivial`, `PaperLib.exists_not_isOmegaSubgroup`: separation
  witnesses on $\mathbb{Z}$ and $\mathbb{Z} \times \mathbb{Z}$.

## References

- P. J. Higgins, *Groups with multiple operators*, Proceedings of the London Mathematical
  Society (3) **6** (1956), 366--416, `doi:10.1112/plms/s3-6.3.366`.
- Stanley Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, Graduate Texts in
  Mathematics, Springer-Verlag, New York, 1981, `doi:10.1007/978-1-4613-8130-3`.

## Tags

omega-group, distributive omega-group, algebraic signature, homomorphism, isomorphism,
omega-subgroup, complete lattice
-/

public section

namespace PaperLib

namespace FirstOrder.Language

section AlgebraicSignature
universe u

/-- The purely algebraic first-order language associated to an arity-indexed family of operation
symbols `F`, with `(ofAlgebraicSignature F).Functions = F` and empty relations in every arity. -/
@[expose] def ofAlgebraicSignature (F : ℕ → Type u) : _root_.FirstOrder.Language.{u, 0} :=
  ⟨F, fun _ ↦ Empty⟩

/-- Definitional equality for `FirstOrder.Language.ofAlgebraicSignature`. -/
lemma ofAlgebraicSignature_def (F : ℕ → Type u) :
    ofAlgebraicSignature F = ⟨F, fun _ ↦ Empty⟩ := rfl

/-- Function symbols of `FirstOrder.Language.ofAlgebraicSignature F` in arity `n`. -/
@[simp] lemma functions_ofAlgebraicSignature (F : ℕ → Type u) (n : ℕ) :
    (ofAlgebraicSignature F).Functions n = F n := rfl

/-- Relation symbols of `FirstOrder.Language.ofAlgebraicSignature F` in arity `n` are `Empty`. -/
@[simp] lemma relations_ofAlgebraicSignature (F : ℕ → Type u) (n : ℕ) :
    (ofAlgebraicSignature F).Relations n = Empty := rfl

/-- Every language built by `FirstOrder.Language.ofAlgebraicSignature` is purely algebraic. -/
instance instIsAlgebraicOfAlgebraicSignature (F : ℕ → Type u) :
    (ofAlgebraicSignature F).IsAlgebraic := fun _ ↦ inferInstanceAs (IsEmpty Empty)

end AlgebraicSignature

end FirstOrder.Language

section OmegaGroupBasic
open _root_.FirstOrder
universe u v w₁
variable {L : Language.{u, v}} {G : Type w₁} [AddGroup G] [L.Structure G]

variable (L G) in
/-- A *Higgins $\Omega$-group* (`IsOmegaGroup L G`) over a first-order language $\mathcal{L}$ is a
(not necessarily Abelian) additive group $G$ with an $\mathcal{L}$-structure satisfying Higgins's
zero-preservation axiom $\omega^G(0, \dots, 0) = 0$ for every arity $n \in \mathbb{N}$ and every
function symbol $\omega \in \mathcal{L}_{\mathrm{func}}(n)$ (in particular, every $0$-ary constant
symbol evaluates to $0 \in G$). -/
@[expose] def IsOmegaGroup : Prop :=
  ∀ ⦃n : ℕ⦄ (ω : L.Functions n), Language.Structure.funMap ω (fun _ ↦ (0 : G)) = 0

variable (L G) in
/-- Definitional equality for `IsOmegaGroup`. -/
lemma isOmegaGroup_def :
    IsOmegaGroup L G =
      ∀ ⦃n : ℕ⦄ (ω : L.Functions n), Language.Structure.funMap ω (fun _ ↦ (0 : G)) = 0 := rfl

/-- Logical characterization of `IsOmegaGroup`. -/
@[grind =] lemma isOmegaGroup_iff :
    IsOmegaGroup L G ↔
      ∀ ⦃n : ℕ⦄ (ω : L.Functions n), Language.Structure.funMap ω (fun _ ↦ (0 : G)) = 0 := Iff.rfl

namespace IsOmegaGroup

/-- Every function symbol $\omega$ of a Higgins $\Omega$-group sends the all-zero tuple to $0$. -/
lemma funMap_zero (hG : IsOmegaGroup L G) {n : ℕ} (ω : L.Functions n) :
    Language.Structure.funMap ω (fun _ ↦ (0 : G)) = 0 := hG ω

/-- Every $0$-ary constant symbol $\omega$ of a Higgins $\Omega$-group evaluates to $0$. -/
lemma funMap_const_zero (hG : IsOmegaGroup L G) (ω : L.Functions 0) (a : Fin 0 → G) :
    Language.Structure.funMap ω a = 0 := by
  have ha : a = fun _ ↦ (0 : G) := funext fun i ↦ Fin.elim0 i
  rw [ha]; exact hG ω

/-- If every entry of a tuple $a \in G^n$ is $0$, then $\omega^G(a) = 0$ in a Higgins
$\Omega$-group. -/
lemma funMap_eq_zero_of_forall_eq_zero (hG : IsOmegaGroup L G) {n : ℕ} (ω : L.Functions n)
    {a : Fin n → G} (ha : ∀ i, a i = 0) : Language.Structure.funMap ω a = 0 := by
  have h : a = fun _ ↦ (0 : G) := funext ha
  rw [h]; exact hG ω

end IsOmegaGroup

variable (L G) in
/-- A *distributive $\Omega$-group* (`IsDistributiveOmegaGroup L G`) over a first-order language
$\mathcal{L}$ is a Higgins $\Omega$-group (`IsOmegaGroup L G`) whose function symbols act
polyadditively on $G$ (an *Abelian distributive $\Omega$-group* when $G$ is Abelian). -/
@[expose] def IsDistributiveOmegaGroup : Prop :=
  IsOmegaGroup L G ∧
    ∀ ⦃n : ℕ⦄ (ω : L.Functions n) (i : Fin n) (a : Fin n → G) (x y : G),
      Language.Structure.funMap ω (Function.update a i (x + y)) =
        Language.Structure.funMap ω (Function.update a i x) +
          Language.Structure.funMap ω (Function.update a i y)

variable (L G) in
/-- Definitional equality for `IsDistributiveOmegaGroup`. -/
lemma isDistributiveOmegaGroup_def :
    IsDistributiveOmegaGroup L G =
      (IsOmegaGroup L G ∧
        ∀ ⦃n : ℕ⦄ (ω : L.Functions n) (i : Fin n) (a : Fin n → G) (x y : G),
          Language.Structure.funMap ω (Function.update a i (x + y)) =
            Language.Structure.funMap ω (Function.update a i x) +
              Language.Structure.funMap ω (Function.update a i y)) := rfl

/-- Logical characterization of `IsDistributiveOmegaGroup`. -/
@[grind =] lemma isDistributiveOmegaGroup_iff :
    IsDistributiveOmegaGroup L G ↔
      IsOmegaGroup L G ∧
        ∀ ⦃n : ℕ⦄ (ω : L.Functions n) (i : Fin n) (a : Fin n → G) (x y : G),
          Language.Structure.funMap ω (Function.update a i (x + y)) =
            Language.Structure.funMap ω (Function.update a i x) +
              Language.Structure.funMap ω (Function.update a i y) := Iff.rfl

/-- Characterization of `IsDistributiveOmegaGroup` as $0$-ary zero preservation together with
polyadditivity of every function symbol. -/
lemma isDistributiveOmegaGroup_iff_forall_isPolyadditiveMap :
    IsDistributiveOmegaGroup L G ↔
      (∀ (ω : L.Functions 0) (a : Fin 0 → G), Language.Structure.funMap ω a = 0) ∧
      ∀ ⦃n : ℕ⦄ (ω : L.Functions n),
        IsPolyadditiveMap (Language.Structure.funMap ω : (Fin n → G) → G) := by
  refine ⟨fun h ↦ ⟨fun ω a ↦ h.1.funMap_const_zero ω a,
    fun {_} ω ↦ isPolyadditiveMap_iff.mpr (h.2 ω)⟩,
    fun ⟨h0, hpoly⟩ ↦ ⟨fun {n} ω ↦ ?_, fun {_} ω ↦ isPolyadditiveMap_iff.mp (hpoly ω)⟩⟩
  cases n with
  | zero => exact h0 ω _
  | succ n => exact (hpoly ω).map_eq_zero_of_eq_zero 0 rfl

namespace IsDistributiveOmegaGroup

/-- Every distributive $\Omega$-group is in particular a Higgins $\Omega$-group. -/
lemma isOmegaGroup (hG : IsDistributiveOmegaGroup L G) : IsOmegaGroup L G := hG.1

/-- Every function symbol $\omega$ of a distributive $\Omega$-group fixes the all-zero tuple. -/
lemma funMap_zero (hG : IsDistributiveOmegaGroup L G) {n : ℕ} (ω : L.Functions n) :
    Language.Structure.funMap ω (fun _ ↦ (0 : G)) = 0 := hG.1 ω

/-- Every $0$-ary constant symbol $\omega$ of a distributive $\Omega$-group evaluates to $0$. -/
lemma funMap_const_zero (hG : IsDistributiveOmegaGroup L G) (ω : L.Functions 0)
    (a : Fin 0 → G) : Language.Structure.funMap ω a = 0 := hG.1.funMap_const_zero ω a

/-- Every function symbol $\omega$ of a distributive $\Omega$-group acts as a polyadditive map. -/
lemma isPolyadditiveMap_funMap (hG : IsDistributiveOmegaGroup L G) {n : ℕ} (ω : L.Functions n) :
    IsPolyadditiveMap (Language.Structure.funMap ω : (Fin n → G) → G) :=
  isPolyadditiveMap_iff.mpr (hG.2 ω)

/-- Distributivity of $\omega$ over addition in coordinate $i$. -/
lemma funMap_update_add (hG : IsDistributiveOmegaGroup L G) {n : ℕ} (ω : L.Functions n)
    (i : Fin n) (a : Fin n → G) (x y : G) :
    Language.Structure.funMap ω (Function.update a i (x + y)) =
      Language.Structure.funMap ω (Function.update a i x) +
        Language.Structure.funMap ω (Function.update a i y) := hG.2 ω i a x y

/-- Updating coordinate $i$ with $0$ in a distributive $\Omega$-group operation yields $0$. -/
lemma funMap_update_zero (hG : IsDistributiveOmegaGroup L G) {n : ℕ} (ω : L.Functions n)
    (i : Fin n) (a : Fin n → G) : Language.Structure.funMap ω (Function.update a i 0) = 0 :=
  (hG.isPolyadditiveMap_funMap ω).map_update_zero i a

/-- If any coordinate $a_i$ of a tuple $a$ is $0$, then $\omega^G(a) = 0$ in a distributive
$\Omega$-group. -/
lemma funMap_eq_zero_of_eq_zero (hG : IsDistributiveOmegaGroup L G) {n : ℕ} (ω : L.Functions n)
    {a : Fin n → G} (i : Fin n) (hi : a i = 0) : Language.Structure.funMap ω a = 0 :=
  (hG.isPolyadditiveMap_funMap ω).map_eq_zero_of_eq_zero i hi

/-- Updating coordinate $i$ with $-x$ in a distributive $\Omega$-group operation negates the
result. -/
lemma funMap_update_neg (hG : IsDistributiveOmegaGroup L G) {n : ℕ} (ω : L.Functions n)
    (i : Fin n) (a : Fin n → G) (x : G) :
    Language.Structure.funMap ω (Function.update a i (-x)) =
      -Language.Structure.funMap ω (Function.update a i x) :=
  (hG.isPolyadditiveMap_funMap ω).map_update_neg i a x

/-- Updating coordinate $i$ with $x - y$ in a distributive $\Omega$-group operation subtracts the
results. -/
lemma funMap_update_sub (hG : IsDistributiveOmegaGroup L G) {n : ℕ} (ω : L.Functions n)
    (i : Fin n) (a : Fin n → G) (x y : G) :
    Language.Structure.funMap ω (Function.update a i (x - y)) =
      Language.Structure.funMap ω (Function.update a i x) -
        Language.Structure.funMap ω (Function.update a i y) :=
  (hG.isPolyadditiveMap_funMap ω).map_update_sub i a x y

/-- Updating coordinate $i$ with $m \bullet x$ ($m \in \mathbb{N}$) scales the result by $m$. -/
lemma funMap_update_nsmul (hG : IsDistributiveOmegaGroup L G) {n : ℕ} (ω : L.Functions n)
    (i : Fin n) (a : Fin n → G) (m : ℕ) (x : G) :
    Language.Structure.funMap ω (Function.update a i (m • x)) =
      m • Language.Structure.funMap ω (Function.update a i x) :=
  (hG.isPolyadditiveMap_funMap ω).map_update_nsmul i a m x

/-- Updating coordinate $i$ with $k \bullet x$ ($k \in \mathbb{Z}$) scales the result by $k$. -/
lemma funMap_update_zsmul (hG : IsDistributiveOmegaGroup L G) {n : ℕ} (ω : L.Functions n)
    (i : Fin n) (a : Fin n → G) (k : ℤ) (x : G) :
    Language.Structure.funMap ω (Function.update a i (k • x)) =
      k • Language.Structure.funMap ω (Function.update a i x) :=
  (hG.isPolyadditiveMap_funMap ω).map_update_zsmul i a k x

/-- Evaluating a distributive $\Omega$-group operation at `hybridTuple a c i` yields the
consecutive stage difference $\omega^G(P(a, c, i)) - \omega^G(P(a, c, i + 1))$. -/
lemma funMap_hybridTuple_eq_sub (hG : IsDistributiveOmegaGroup L G) {n : ℕ} (ω : L.Functions n)
    (a c : Fin n → G) (i : Fin n) :
    Language.Structure.funMap ω (hybridTuple a c i) =
      Language.Structure.funMap ω (partialHybridTuple a c i) -
        Language.Structure.funMap ω (partialHybridTuple a c ((i : ℕ) + 1)) :=
  (hG.isPolyadditiveMap_funMap ω).map_hybridTuple_eq_sub a c i

/-- **Non-Abelian subgroup difference closure for distributive $\Omega$-group operations**: on a
(not necessarily Abelian) distributive $\Omega$-group $G$, if $H$ is an additive subgroup of $G$
containing $\omega^G(\mathrm{hybridTuple}\;a\;c\;i)$ for every coordinate $i$, then
$\omega^G(c) - \omega^G(a) \in H$. -/
theorem funMap_sub_mem_of_hybridTuple_mem (hG : IsDistributiveOmegaGroup L G) {n : ℕ}
    (ω : L.Functions n) {S : Type*} [SetLike S G] [AddSubgroupClass S G] (H : S)
    {a c : Fin n → G} (hmem : ∀ i : Fin n, Language.Structure.funMap ω (hybridTuple a c i) ∈ H) :
    Language.Structure.funMap ω c - Language.Structure.funMap ω a ∈ H :=
  (hG.isPolyadditiveMap_funMap ω).map_sub_mem_of_hybridTuple_mem H hmem

end IsDistributiveOmegaGroup

end OmegaGroupBasic

section AbelianOmegaGroupTelescoping
open _root_.FirstOrder
universe u v w₁
variable {L : Language.{u, v}} {G : Type w₁} [AddCommGroup G] [L.Structure G]

namespace IsDistributiveOmegaGroup

/-- **Telescoping difference identity for distributive $\Omega$-group operations**: on an Abelian
distributive $\Omega$-group $G$, $\omega^G(c) - \omega^G(a) =
\sum_{i \in \mathrm{Fin}\;n} \omega^G(\mathrm{hybridTuple}\;a\;c\;i)$. -/
theorem funMap_sub_eq_sum_hybridTuple (hG : IsDistributiveOmegaGroup L G) {n : ℕ}
    (ω : L.Functions n) (a c : Fin n → G) :
    Language.Structure.funMap ω c - Language.Structure.funMap ω a =
      ∑ i : Fin n, Language.Structure.funMap ω (hybridTuple a c i) :=
  (hG.isPolyadditiveMap_funMap ω).map_sub_eq_sum_hybridTuple a c

end IsDistributiveOmegaGroup

end AbelianOmegaGroupTelescoping

section OmegaGroupHoms
open _root_.FirstOrder
universe u v w₁ w₂ w₃ w₄
variable {L : Language.{u, v}} {G : Type w₁} {H : Type w₂}
  [AddZeroClass G] [AddZeroClass H] [L.Structure G] [L.Structure H]

variable (L) in
/-- Predicate (`IsOmegaGroupHom L f`) stating that $f \colon G \to+ H$ between additive
$\mathcal{L}$-structures with zero preserves all function and relation symbols of $\mathcal{L}$. -/
@[expose] def IsOmegaGroupHom (f : G →+ H) : Prop :=
  (∀ ⦃n : ℕ⦄ (ω : L.Functions n) (a : Fin n → G),
    f (Language.Structure.funMap ω a) = Language.Structure.funMap ω (f ∘ a)) ∧
  ∀ ⦃n : ℕ⦄ (r : L.Relations n) (a : Fin n → G),
    Language.Structure.RelMap r a → Language.Structure.RelMap r (f ∘ a)

variable (L) in
/-- Definitional equality for `IsOmegaGroupHom`. -/
lemma isOmegaGroupHom_def (f : G →+ H) :
    IsOmegaGroupHom L f =
      ((∀ ⦃n : ℕ⦄ (ω : L.Functions n) (a : Fin n → G),
        f (Language.Structure.funMap ω a) = Language.Structure.funMap ω (f ∘ a)) ∧
      ∀ ⦃n : ℕ⦄ (r : L.Relations n) (a : Fin n → G),
        Language.Structure.RelMap r a → Language.Structure.RelMap r (f ∘ a)) := rfl

/-- Logical characterization of `IsOmegaGroupHom`. -/
@[grind =] lemma isOmegaGroupHom_iff {f : G →+ H} :
    IsOmegaGroupHom L f ↔
      (∀ ⦃n : ℕ⦄ (ω : L.Functions n) (a : Fin n → G),
        f (Language.Structure.funMap ω a) = Language.Structure.funMap ω (f ∘ a)) ∧
      ∀ ⦃n : ℕ⦄ (r : L.Relations n) (a : Fin n → G),
        Language.Structure.RelMap r a → Language.Structure.RelMap r (f ∘ a) := Iff.rfl

/-- Function-symbol compatibility projection of `IsOmegaGroupHom`. -/
lemma IsOmegaGroupHom.map_funMap {f : G →+ H} (hf : IsOmegaGroupHom L f) {n : ℕ}
    (ω : L.Functions n) (a : Fin n → G) :
    f (Language.Structure.funMap ω a) = Language.Structure.funMap ω (f ∘ a) := hf.1 ω a

/-- Relation-symbol compatibility projection of `IsOmegaGroupHom`. -/
lemma IsOmegaGroupHom.map_relMap {f : G →+ H} (hf : IsOmegaGroupHom L f) {n : ℕ}
    (r : L.Relations n) (a : Fin n → G) (ha : Language.Structure.RelMap r a) :
    Language.Structure.RelMap r (f ∘ a) := hf.2 r a ha

variable (L G H) in
/-- Bundled *$\Omega$-group homomorphisms* (`OmegaGroupHom L G H`), defined as the subtype of
additive monoid homomorphisms $f \colon G \to+ H$ satisfying `IsOmegaGroupHom`. -/
@[expose] def OmegaGroupHom : Type (max w₁ w₂) := {f : G →+ H // IsOmegaGroupHom L f}

namespace OmegaGroupHom

/-- `FunLike` instance for $\Omega$-group homomorphisms. -/
instance instFunLike : FunLike (OmegaGroupHom L G H) G H where
  coe f := f.1; coe_injective _ _ h := Subtype.ext (DFunLike.coe_injective h)

/-- `AddMonoidHomClass` instance for $\Omega$-group homomorphisms. -/
instance instAddMonoidHomClass : AddMonoidHomClass (OmegaGroupHom L G H) G H where
  map_add f := f.1.map_add'; map_zero f := f.1.map_zero'

/-- `FirstOrder.Language.HomClass` instance for $\Omega$-group homomorphisms. -/
instance instHomClass : Language.HomClass L (OmegaGroupHom L G H) G H where
  map_fun f {_} ω a := f.2.map_funMap ω a; map_rel f {_} r a ha := f.2.map_relMap r a ha

/-- Pointwise extensionality for $\Omega$-group homomorphisms. -/
@[ext] lemma ext {f g : OmegaGroupHom L G H} (h : ∀ a, f a = g a) : f = g := DFunLike.ext f g h

/-- Construct a bundled $\Omega$-group homomorphism from `f : G →+ H` and `IsOmegaGroupHom L f`. -/
@[expose] def mk (f : G →+ H) (hf : IsOmegaGroupHom L f) : OmegaGroupHom L G H := ⟨f, hf⟩

/-- Definitional equality for `OmegaGroupHom.mk`. -/
lemma mk_def (f : G →+ H) (hf : IsOmegaGroupHom L f) : mk f hf = ⟨f, hf⟩ := rfl

/-- Applying `OmegaGroupHom.mk f hf` evaluates `f`. -/
@[simp, grind =] lemma mk_apply (f : G →+ H) (hf : IsOmegaGroupHom L f) (a : G) :
    mk f hf a = f a := rfl

/-- View an $\Omega$-group homomorphism as an additive monoid homomorphism. -/
@[expose] def toAddMonoidHom (f : OmegaGroupHom L G H) : G →+ H := f.1

/-- Definitional equality for `OmegaGroupHom.toAddMonoidHom`. -/
lemma toAddMonoidHom_def (f : OmegaGroupHom L G H) : f.toAddMonoidHom = f.1 := rfl

/-- The underlying function of `f.toAddMonoidHom` coincides with that of `f`. -/
@[simp, grind =] lemma coe_toAddMonoidHom (f : OmegaGroupHom L G H) :
    ⇑f.toAddMonoidHom = ⇑f := rfl

/-- Evaluating `f.toAddMonoidHom` at `a` equals `f a`. -/
lemma toAddMonoidHom_apply (f : OmegaGroupHom L G H) (a : G) : f.toAddMonoidHom a = f a := rfl

/-- View an $\Omega$-group homomorphism as a first-order $\mathcal{L}$-homomorphism. -/
@[expose] def toLanguageHom (f : OmegaGroupHom L G H) : G →[L] H := Language.HomClass.toHom f

/-- Definitional equality for `OmegaGroupHom.toLanguageHom`. -/
lemma toLanguageHom_def (f : OmegaGroupHom L G H) :
    f.toLanguageHom = Language.HomClass.toHom f := rfl

/-- The underlying function of `f.toLanguageHom` coincides with that of `f`. -/
@[simp, grind =] lemma coe_toLanguageHom (f : OmegaGroupHom L G H) : ⇑f.toLanguageHom = ⇑f := rfl

/-- Evaluating `f.toLanguageHom` at `a` equals `f a`. -/
lemma toLanguageHom_apply (f : OmegaGroupHom L G H) (a : G) : f.toLanguageHom a = f a := rfl

/-- Compatibility of an $\Omega$-group homomorphism with any function symbol $\omega$. -/
lemma map_funMap (f : OmegaGroupHom L G H) {n : ℕ} (ω : L.Functions n) (a : Fin n → G) :
    f (Language.Structure.funMap ω a) = Language.Structure.funMap ω (f ∘ a) := f.2.map_funMap ω a

variable (L G) in
/-- The identity $\Omega$-group homomorphism on $G$. -/
@[expose] def id : OmegaGroupHom L G G :=
  ⟨AddMonoidHom.id G, fun {_} _ _ ↦ rfl, fun {_} _ _ h ↦ h⟩

/-- Definitional equality for `OmegaGroupHom.id`. -/
lemma id_def : OmegaGroupHom.id L G = ⟨AddMonoidHom.id G, fun {_} _ _ ↦ rfl, fun {_} _ _ h ↦ h⟩ :=
  rfl

/-- Applying the identity $\Omega$-group homomorphism fixes every element. -/
@[simp, grind =] lemma id_apply (a : G) : OmegaGroupHom.id L G a = a := rfl

/-- Composition of $\Omega$-group homomorphisms. -/
@[expose] def comp {K : Type w₃} [AddZeroClass K] [L.Structure K]
    (g : OmegaGroupHom L H K) (f : OmegaGroupHom L G H) : OmegaGroupHom L G K :=
  ⟨g.1.comp f.1,
    fun {_} ω a ↦ (congrArg g.1 (f.2.map_funMap ω a)).trans (g.2.map_funMap ω (f.1 ∘ a)),
    fun {_} r a ha ↦ g.2.map_relMap r (f.1 ∘ a) (f.2.map_relMap r a ha)⟩

/-- Definitional equality for `OmegaGroupHom.comp`. -/
lemma comp_def {K : Type w₃} [AddZeroClass K] [L.Structure K]
    (g : OmegaGroupHom L H K) (f : OmegaGroupHom L G H) :
    g.comp f = ⟨g.1.comp f.1,
      fun {_} ω a ↦ (congrArg g.1 (f.2.map_funMap ω a)).trans (g.2.map_funMap ω (f.1 ∘ a)),
      fun {_} r a ha ↦ g.2.map_relMap r (f.1 ∘ a) (f.2.map_relMap r a ha)⟩ := rfl

/-- Evaluating the composite `g.comp f` at `a` equals `g (f a)`. -/
@[simp, grind =] lemma comp_apply {K : Type w₃} [AddZeroClass K] [L.Structure K]
    (g : OmegaGroupHom L H K) (f : OmegaGroupHom L G H) (a : G) : g.comp f a = g (f a) := rfl

/-- Right-unit law for composition of $\Omega$-group homomorphisms. -/
@[simp, grind =] lemma comp_id (f : OmegaGroupHom L G H) :
    f.comp (OmegaGroupHom.id L G) = f := by ext; rfl

/-- Left-unit law for composition of $\Omega$-group homomorphisms. -/
@[simp, grind =] lemma id_comp (f : OmegaGroupHom L G H) :
    (OmegaGroupHom.id L H).comp f = f := by ext; rfl

/-- Associativity of composition of $\Omega$-group homomorphisms. -/
lemma comp_assoc {K : Type w₃} {M : Type w₄} [AddZeroClass K] [AddZeroClass M]
    [L.Structure K] [L.Structure M] (h : OmegaGroupHom L K M)
    (g : OmegaGroupHom L H K) (f : OmegaGroupHom L G H) :
    (h.comp g).comp f = h.comp (g.comp f) := by ext; rfl

end OmegaGroupHom

end OmegaGroupHoms

section OmegaGroupEquivs
open _root_.FirstOrder
universe u v w₁ w₂ w₃
variable {L : Language.{u, v}} {G : Type w₁} {H : Type w₂}
  [AddZeroClass G] [AddZeroClass H] [L.Structure G] [L.Structure H]

variable (L) in
/-- Predicate (`IsOmegaGroupEquiv L e`) stating that $e \colon G \simeq+ H$ between additive
$\mathcal{L}$-structures with zero is simultaneously an $\mathcal{L}$-isomorphism. -/
@[expose] def IsOmegaGroupEquiv (e : G ≃+ H) : Prop :=
  (∀ ⦃n : ℕ⦄ (ω : L.Functions n) (a : Fin n → G),
    e (Language.Structure.funMap ω a) = Language.Structure.funMap ω (e ∘ a)) ∧
  ∀ ⦃n : ℕ⦄ (r : L.Relations n) (a : Fin n → G),
    Language.Structure.RelMap r (e ∘ a) ↔ Language.Structure.RelMap r a

variable (L) in
/-- Definitional equality for `IsOmegaGroupEquiv`. -/
lemma isOmegaGroupEquiv_def (e : G ≃+ H) :
    IsOmegaGroupEquiv L e =
      ((∀ ⦃n : ℕ⦄ (ω : L.Functions n) (a : Fin n → G),
        e (Language.Structure.funMap ω a) = Language.Structure.funMap ω (e ∘ a)) ∧
      ∀ ⦃n : ℕ⦄ (r : L.Relations n) (a : Fin n → G),
        Language.Structure.RelMap r (e ∘ a) ↔ Language.Structure.RelMap r a) := rfl

/-- Logical characterization of `IsOmegaGroupEquiv`. -/
@[grind =] lemma isOmegaGroupEquiv_iff {e : G ≃+ H} :
    IsOmegaGroupEquiv L e ↔
      (∀ ⦃n : ℕ⦄ (ω : L.Functions n) (a : Fin n → G),
        e (Language.Structure.funMap ω a) = Language.Structure.funMap ω (e ∘ a)) ∧
      ∀ ⦃n : ℕ⦄ (r : L.Relations n) (a : Fin n → G),
        Language.Structure.RelMap r (e ∘ a) ↔ Language.Structure.RelMap r a := Iff.rfl

variable (L G H) in
/-- Bundled *$\Omega$-group isomorphisms* (`OmegaGroupEquiv L G H`), defined as the subtype of
additive equivalences $e \colon G \simeq+ H$ satisfying `IsOmegaGroupEquiv`. -/
@[expose] def OmegaGroupEquiv : Type (max w₁ w₂) := {e : G ≃+ H // IsOmegaGroupEquiv L e}

namespace OmegaGroupEquiv

/-- `EquivLike` instance for $\Omega$-group isomorphisms. -/
instance instEquivLike : EquivLike (OmegaGroupEquiv L G H) G H where
  coe e := e.1; inv e := e.1.symm; left_inv e := e.1.left_inv; right_inv e := e.1.right_inv
  coe_injective' _ _ h _ := Subtype.ext (DFunLike.coe_injective h)

/-- `AddEquivClass` instance for $\Omega$-group isomorphisms. -/
instance instAddEquivClass : AddEquivClass (OmegaGroupEquiv L G H) G H where
  map_add e := e.1.map_add'

/-- `FirstOrder.Language.StrongHomClass` instance for $\Omega$-group isomorphisms. -/
instance instStrongHomClass : Language.StrongHomClass L (OmegaGroupEquiv L G H) G H where
  map_fun e {_} ω a := e.2.1 ω a; map_rel e {_} r a := e.2.2 r a

/-- Pointwise extensionality for $\Omega$-group isomorphisms. -/
@[ext] lemma ext {e₁ e₂ : OmegaGroupEquiv L G H} (h : ∀ a, e₁ a = e₂ a) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Construct a bundled $\Omega$-group isomorphism from `e : G ≃+ H` and `IsOmegaGroupEquiv L e`. -/
@[expose] def mk (e : G ≃+ H) (he : IsOmegaGroupEquiv L e) : OmegaGroupEquiv L G H := ⟨e, he⟩

/-- Definitional equality for `OmegaGroupEquiv.mk`. -/
lemma mk_def (e : G ≃+ H) (he : IsOmegaGroupEquiv L e) : mk e he = ⟨e, he⟩ := rfl

/-- Applying `OmegaGroupEquiv.mk e he` evaluates `e`. -/
@[simp, grind =] lemma mk_apply (e : G ≃+ H) (he : IsOmegaGroupEquiv L e) (a : G) :
    mk e he a = e a := rfl

/-- View an $\Omega$-group isomorphism as an additive equivalence. -/
@[expose] def toAddEquiv (e : OmegaGroupEquiv L G H) : G ≃+ H := e.1

/-- Definitional equality for `OmegaGroupEquiv.toAddEquiv`. -/
lemma toAddEquiv_def (e : OmegaGroupEquiv L G H) : e.toAddEquiv = e.1 := rfl

/-- The underlying function of `e.toAddEquiv` coincides with that of `e`. -/
@[simp, grind =] lemma coe_toAddEquiv (e : OmegaGroupEquiv L G H) : ⇑e.toAddEquiv = ⇑e := rfl

/-- Evaluating `e.toAddEquiv` at `a` equals `e a`. -/
lemma toAddEquiv_apply (e : OmegaGroupEquiv L G H) (a : G) : e.toAddEquiv a = e a := rfl

/-- View an $\Omega$-group isomorphism as a first-order $\mathcal{L}$-isomorphism. -/
@[expose] def toLanguageEquiv (e : OmegaGroupEquiv L G H) : G ≃[L] H where
  toEquiv := e.1.toEquiv; map_fun' {_} ω a := e.2.1 ω a; map_rel' {_} r a := e.2.2 r a

/-- The underlying equivalence of `e.toLanguageEquiv` coincides with `e.1.toEquiv`. -/
lemma toLanguageEquiv_def (e : OmegaGroupEquiv L G H) :
    e.toLanguageEquiv.toEquiv = e.1.toEquiv := rfl

/-- The underlying function of `e.toLanguageEquiv` coincides with that of `e`. -/
@[simp, grind =] lemma coe_toLanguageEquiv (e : OmegaGroupEquiv L G H) :
    ⇑e.toLanguageEquiv = ⇑e := rfl

/-- Evaluating `e.toLanguageEquiv` at `a` equals `e a`. -/
lemma toLanguageEquiv_apply (e : OmegaGroupEquiv L G H) (a : G) : e.toLanguageEquiv a = e a := rfl

/-- View an $\Omega$-group isomorphism as an $\Omega$-group homomorphism. -/
@[expose] def toOmegaGroupHom (e : OmegaGroupEquiv L G H) : OmegaGroupHom L G H :=
  ⟨e.1.toAddMonoidHom, e.2.1, fun {_} r a ha ↦ (e.2.2 r a).mpr ha⟩

/-- Definitional equality for `OmegaGroupEquiv.toOmegaGroupHom`. -/
lemma toOmegaGroupHom_def (e : OmegaGroupEquiv L G H) :
    e.toOmegaGroupHom = ⟨e.1.toAddMonoidHom, e.2.1, fun {_} r a ha ↦ (e.2.2 r a).mpr ha⟩ := rfl

/-- The underlying function of `e.toOmegaGroupHom` coincides with that of `e`. -/
@[simp, grind =] lemma coe_toOmegaGroupHom (e : OmegaGroupEquiv L G H) :
    ⇑e.toOmegaGroupHom = ⇑e := rfl

/-- Evaluating `e.toOmegaGroupHom` at `a` equals `e a`. -/
lemma toOmegaGroupHom_apply (e : OmegaGroupEquiv L G H) (a : G) : e.toOmegaGroupHom a = e a := rfl

variable (L G) in
/-- The identity $\Omega$-group isomorphism on $G$. -/
@[expose] def refl : OmegaGroupEquiv L G G :=
  ⟨AddEquiv.refl G, fun {_} _ _ ↦ rfl, fun {_} _ _ ↦ Iff.rfl⟩

/-- Definitional equality for `OmegaGroupEquiv.refl`. -/
lemma refl_def : refl L G = ⟨AddEquiv.refl G, fun {_} _ _ ↦ rfl, fun {_} _ _ ↦ Iff.rfl⟩ := rfl

/-- Applying `OmegaGroupEquiv.refl L G` fixes every element. -/
@[simp, grind =] lemma refl_apply (a : G) : refl L G a = a := rfl

/-- The inverse of an $\Omega$-group isomorphism. -/
@[expose] def symm (e : OmegaGroupEquiv L G H) : OmegaGroupEquiv L H G :=
  ⟨e.1.symm,
    fun {_} ω b ↦ e.1.injective (by
      have hcomp : e.1 ∘ (e.1.symm ∘ b) = b := funext fun i ↦ e.1.apply_symm_apply (b i)
      rw [e.1.apply_symm_apply, e.2.1 ω (e.1.symm ∘ b), hcomp]),
    fun {_} r b ↦ by
      have hcomp : e.1 ∘ (e.1.symm ∘ b) = b := funext fun i ↦ e.1.apply_symm_apply (b i)
      simpa only [hcomp] using (e.2.2 r (e.1.symm ∘ b)).symm⟩

/-- The underlying additive equivalence of `e.symm` is `e.1.symm`. -/
lemma symm_def (e : OmegaGroupEquiv L G H) : e.symm.1 = e.1.symm := rfl

/-- Left inverse cancellation: `e.symm (e a) = a`. -/
@[simp, grind =] lemma symm_apply_apply (e : OmegaGroupEquiv L G H) (a : G) :
    e.symm (e a) = a := e.1.symm_apply_apply a

/-- Right inverse cancellation: `e (e.symm b) = b`. -/
@[simp, grind =] lemma apply_symm_apply (e : OmegaGroupEquiv L G H) (b : H) :
    e (e.symm b) = b := e.1.apply_symm_apply b

/-- Taking the inverse of an $\Omega$-group isomorphism twice recovers the original isomorphism. -/
@[simp, grind =] lemma symm_symm (e : OmegaGroupEquiv L G H) : e.symm.symm = e := by ext; rfl

/-- The inverse of the identity $\Omega$-group isomorphism is itself. -/
@[simp, grind =] lemma symm_refl : (refl L G).symm = refl L G := by ext; rfl

/-- Composition of $\Omega$-group isomorphisms. -/
@[expose] def trans {K : Type w₃} [AddZeroClass K] [L.Structure K]
    (e₁ : OmegaGroupEquiv L G H) (e₂ : OmegaGroupEquiv L H K) : OmegaGroupEquiv L G K :=
  ⟨e₁.1.trans e₂.1,
    fun {_} ω a ↦ by
      simp only [AddEquiv.coe_trans, Function.comp_apply, e₁.2.1 ω a, e₂.2.1 ω (e₁.1 ∘ a)]; rfl,
    fun {_} r a ↦ by
      have hcomp : (e₁.1.trans e₂.1) ∘ a = e₂.1 ∘ (e₁.1 ∘ a) := rfl
      rw [hcomp, e₂.2.2 r (e₁.1 ∘ a), e₁.2.2 r a]⟩

/-- The underlying additive equivalence of `e₁.trans e₂` is `e₁.1.trans e₂.1`. -/
lemma trans_def {K : Type w₃} [AddZeroClass K] [L.Structure K]
    (e₁ : OmegaGroupEquiv L G H) (e₂ : OmegaGroupEquiv L H K) :
    (e₁.trans e₂).1 = e₁.1.trans e₂.1 := rfl

/-- Evaluating the composite isomorphism `e₁.trans e₂` at `a` equals `e₂ (e₁ a)`. -/
@[simp, grind =] lemma trans_apply {K : Type w₃} [AddZeroClass K] [L.Structure K]
    (e₁ : OmegaGroupEquiv L G H) (e₂ : OmegaGroupEquiv L H K) (a : G) :
    e₁.trans e₂ a = e₂ (e₁ a) := rfl

/-- Left-unit law for composition of $\Omega$-group isomorphisms. -/
@[simp, grind =] lemma refl_trans (e : OmegaGroupEquiv L G H) :
    (refl L G).trans e = e := by ext; rfl

/-- Right-unit law for composition of $\Omega$-group isomorphisms. -/
@[simp, grind =] lemma trans_refl (e : OmegaGroupEquiv L G H) :
    e.trans (refl L H) = e := by ext; rfl

/-- Associativity of composition of $\Omega$-group isomorphisms. -/
lemma trans_assoc {K : Type w₃} {M : Type*} [AddZeroClass K] [AddZeroClass M]
    [L.Structure K] [L.Structure M]
    (e₁ : OmegaGroupEquiv L G H) (e₂ : OmegaGroupEquiv L H K) (e₃ : OmegaGroupEquiv L K M) :
    (e₁.trans e₂).trans e₃ = e₁.trans (e₂.trans e₃) := by ext; rfl

/-- Composing `e.symm` followed by `e` yields the identity isomorphism on $H$. -/
@[simp, grind =] lemma symm_trans_self (e : OmegaGroupEquiv L G H) :
    e.symm.trans e = refl L H := by ext; exact e.apply_symm_apply _

/-- Composing `e` followed by `e.symm` yields the identity isomorphism on $G$. -/
@[simp, grind =] lemma self_trans_symm (e : OmegaGroupEquiv L G H) :
    e.trans e.symm = refl L G := by ext; exact e.symm_apply_apply _

end OmegaGroupEquiv

end OmegaGroupEquivs

section OmegaSubgroups
open _root_.FirstOrder
universe u v w₁
variable {L : Language.{u, v}} {G : Type w₁} [AddGroup G] [L.Structure G]

variable (L) in
/-- Predicate (`IsOmegaSubgroup L S`) stating that an additive subgroup $S \le G$ is closed under
every function symbol $\omega$ of $\mathcal{L}$. -/
@[expose] def IsOmegaSubgroup (S : AddSubgroup G) : Prop :=
  ∀ ⦃n : ℕ⦄ (ω : L.Functions n) ⦃a : Fin n → G⦄,
    (∀ i, a i ∈ S) → Language.Structure.funMap ω a ∈ S

variable (L) in
/-- Definitional equality for `IsOmegaSubgroup`. -/
lemma isOmegaSubgroup_def (S : AddSubgroup G) :
    IsOmegaSubgroup L S = ∀ ⦃n : ℕ⦄ (ω : L.Functions n) ⦃a : Fin n → G⦄,
      (∀ i, a i ∈ S) → Language.Structure.funMap ω a ∈ S := rfl

/-- Logical characterization of `IsOmegaSubgroup`. -/
@[grind =] lemma isOmegaSubgroup_iff {S : AddSubgroup G} :
    IsOmegaSubgroup L S ↔ ∀ ⦃n : ℕ⦄ (ω : L.Functions n) ⦃a : Fin n → G⦄,
      (∀ i, a i ∈ S) → Language.Structure.funMap ω a ∈ S := Iff.rfl

variable (L G) in
/-- Bundled *$\Omega$-subgroups* (`OmegaSubgroup L G`), defined as the subtype of additive
subgroups $S \le G$ satisfying `IsOmegaSubgroup`. -/
@[expose] def OmegaSubgroup : Type w₁ := {S : AddSubgroup G // IsOmegaSubgroup L S}

namespace OmegaSubgroup

/-- `SetLike` instance for $\Omega$-subgroups. -/
instance instSetLike : SetLike (OmegaSubgroup L G) G where
  coe S := S.1; coe_injective _ _ h := Subtype.ext (SetLike.coe_injective h)

/-- Pointwise extensionality for $\Omega$-subgroups. -/
@[ext] lemma ext {S₁ S₂ : OmegaSubgroup L G} (h : ∀ x, x ∈ S₁ ↔ x ∈ S₂) : S₁ = S₂ := SetLike.ext h

/-- Partial order on $\Omega$-subgroups by set inclusion. -/
instance instPartialOrder : PartialOrder (OmegaSubgroup L G) :=
  .ofSetLike (OmegaSubgroup L G)

/-- `AddSubgroupClass` instance for $\Omega$-subgroups. -/
instance instAddSubgroupClass : AddSubgroupClass (OmegaSubgroup L G) G where
  add_mem {S} := S.1.add_mem'; zero_mem {S} := S.1.zero_mem'; neg_mem {S} := S.1.neg_mem'

/-- Construct a bundled $\Omega$-subgroup from `S : AddSubgroup G` and `IsOmegaSubgroup L S`. -/
@[expose] def mk (S : AddSubgroup G) (hS : IsOmegaSubgroup L S) : OmegaSubgroup L G := ⟨S, hS⟩

/-- Definitional equality for `OmegaSubgroup.mk`. -/
lemma mk_def (S : AddSubgroup G) (hS : IsOmegaSubgroup L S) : mk S hS = ⟨S, hS⟩ := rfl

/-- Membership in `OmegaSubgroup.mk S hS` coincides with membership in `S`. -/
@[simp, grind =] lemma mem_mk (S : AddSubgroup G) (hS : IsOmegaSubgroup L S) (x : G) :
    x ∈ mk S hS ↔ x ∈ S := Iff.rfl

/-- View an $\Omega$-subgroup as its underlying additive subgroup. -/
@[expose] def toAddSubgroup (S : OmegaSubgroup L G) : AddSubgroup G := S.1

/-- Definitional equality for `OmegaSubgroup.toAddSubgroup`. -/
lemma toAddSubgroup_def (S : OmegaSubgroup L G) : S.toAddSubgroup = S.1 := rfl

/-- Membership in `S.toAddSubgroup` coincides with membership in `S`. -/
@[simp, grind =] lemma mem_toAddSubgroup (S : OmegaSubgroup L G) (x : G) :
    x ∈ S.toAddSubgroup ↔ x ∈ S := Iff.rfl

/-- The underlying set of `S.toAddSubgroup` coincides with that of `S`. -/
@[simp] lemma coe_toAddSubgroup (S : OmegaSubgroup L G) : (S.toAddSubgroup : Set G) = S := rfl

/-- Closure of an $\Omega$-subgroup under any function symbol $\omega$ of $\mathcal{L}$. -/
lemma funMap_mem (S : OmegaSubgroup L G) {n : ℕ} (ω : L.Functions n) {a : Fin n → G}
    (ha : ∀ i, a i ∈ S) : Language.Structure.funMap ω a ∈ S := S.2 ω ha

/-- View an $\Omega$-subgroup as a first-order $\mathcal{L}$-substructure of $G$. -/
@[expose] def toSubstructure (S : OmegaSubgroup L G) : L.Substructure G :=
  ⟨S, fun {_} ω _ ha ↦ S.funMap_mem ω ha⟩

/-- Definitional equality for `OmegaSubgroup.toSubstructure`. -/
lemma toSubstructure_def (S : OmegaSubgroup L G) :
    S.toSubstructure = ⟨S, fun {_} ω _ ha ↦ S.funMap_mem ω ha⟩ := rfl

/-- Membership in `S.toSubstructure` coincides with membership in `S`. -/
@[simp, grind =] lemma mem_toSubstructure (S : OmegaSubgroup L G) (x : G) :
    x ∈ S.toSubstructure ↔ x ∈ S := Iff.rfl

/-- The underlying set of `S.toSubstructure` coincides with that of `S`. -/
@[simp] lemma coe_toSubstructure (S : OmegaSubgroup L G) : (S.toSubstructure : Set G) = S := rfl

/-- The top $\Omega$-subgroup $\top = G$ of $G$. -/
instance instTop : Top (OmegaSubgroup L G) := ⟨⟨⊤, fun {_} _ {_} _ ↦ trivial⟩⟩

/-- Every element of $G$ belongs to $\top \le_\Omega G$. -/
@[simp] lemma mem_top (x : G) : x ∈ (⊤ : OmegaSubgroup L G) := trivial

/-- The underlying set of the top $\Omega$-subgroup $\top$ is `Set.univ`. -/
@[simp] lemma coe_top : ((⊤ : OmegaSubgroup L G) : Set G) = Set.univ := rfl

/-- `OmegaSubgroup L G` is inhabited by $\top$. -/
instance instInhabited : Inhabited (OmegaSubgroup L G) := ⟨⊤⟩

/-- Binary intersection $S_1 \sqcap S_2$ of two $\Omega$-subgroups. -/
instance instMin : Min (OmegaSubgroup L G) where
  min S₁ S₂ := ⟨S₁.1 ⊓ S₂.1, fun {_} ω {_} ha ↦
    ⟨S₁.funMap_mem ω fun i ↦ (ha i).1, S₂.funMap_mem ω fun i ↦ (ha i).2⟩⟩

/-- Membership in $S_1 \sqcap S_2$ is conjunction of memberships. -/
@[simp, grind =] lemma mem_inf {S₁ S₂ : OmegaSubgroup L G} {x : G} :
    x ∈ S₁ ⊓ S₂ ↔ x ∈ S₁ ∧ x ∈ S₂ := Iff.rfl

/-- The underlying set of $S_1 \sqcap S_2$ is the intersection of the underlying sets. -/
@[simp] lemma coe_inf (S₁ S₂ : OmegaSubgroup L G) :
    ((S₁ ⊓ S₂ : OmegaSubgroup L G) : Set G) = (S₁ : Set G) ∩ S₂ := rfl

/-- Arbitrary intersection $\bigsqcap \mathcal{B}$ of a set of $\Omega$-subgroups. -/
instance instInfSet : InfSet (OmegaSubgroup L G) where
  sInf ℬ :=
    ⟨{ carrier := ⋂ S ∈ ℬ, (S : Set G)
       zero_mem' := Set.mem_iInter₂.2 fun S _ ↦ zero_mem S
       add_mem' := fun ha hb ↦ Set.mem_iInter₂.2 fun S hS ↦
         add_mem (Set.mem_iInter₂.1 ha S hS) (Set.mem_iInter₂.1 hb S hS)
       neg_mem' := fun ha ↦ Set.mem_iInter₂.2 fun S hS ↦
         neg_mem (Set.mem_iInter₂.1 ha S hS) },
     fun {_} ω {_} ha ↦ Set.mem_iInter₂.2 fun S hS ↦
       S.funMap_mem ω fun i ↦ Set.mem_iInter₂.1 (ha i) S hS⟩

/-- Membership in $\mathrm{sInf}\;\mathcal{B}$ holds iff membership holds in all $S \in
\mathcal{B}$. -/
@[simp, grind =] lemma mem_sInf {ℬ : Set (OmegaSubgroup L G)} {x : G} :
    x ∈ sInf ℬ ↔ ∀ S ∈ ℬ, x ∈ S := Set.mem_iInter₂

/-- The underlying set of $\mathrm{sInf}\;\mathcal{B}$ is the intersection over $S \in
\mathcal{B}$. -/
@[simp] lemma coe_sInf (ℬ : Set (OmegaSubgroup L G)) :
    ((sInf ℬ : OmegaSubgroup L G) : Set G) = ⋂ S ∈ ℬ, (S : Set G) := rfl

/-- Membership in an indexed infimum $\bigsqcap_i S_i$ of $\Omega$-subgroups. -/
@[simp, grind =] lemma mem_iInf {ι : Sort*} {S : ι → OmegaSubgroup L G} {x : G} :
    x ∈ ⨅ i, S i ↔ ∀ i, x ∈ S i := by simp only [iInf, mem_sInf, Set.forall_mem_range]

/-- The underlying set of an indexed infimum $\bigsqcap_i S_i$ is the indexed intersection. -/
@[simp] lemma coe_iInf {ι : Sort*} (S : ι → OmegaSubgroup L G) :
    ((⨅ i, S i : OmegaSubgroup L G) : Set G) = ⋂ i, (S i : Set G) := by
  simp only [iInf, coe_sInf, Set.biInter_range]

/-- Ordered by inclusion, the $\Omega$-subgroups of $G$ form a complete lattice. -/
instance instCompleteLattice : CompleteLattice (OmegaSubgroup L G) :=
  { completeLatticeOfInf (OmegaSubgroup L G) fun _ ↦
      IsGLB.of_image SetLike.coe_subset_coe isGLB_biInf with
    le := (· ≤ ·), lt := (· < ·), top := ⊤, le_top := fun _ x _ ↦ mem_top x
    inf := (· ⊓ ·), sInf := InfSet.sInf
    le_inf := fun _ _ _ ha hb _ hx ↦ ⟨ha hx, hb hx⟩
    inf_le_left := fun _ _ _ hx ↦ hx.1, inf_le_right := fun _ _ _ hx ↦ hx.2 }

/-- For any additive group $G$ equipped with an $\mathcal{L}$-structure, the bottom
$\Omega$-subgroup $\bot$ has underlying set $\{0\}$ if and only if $G$ is a Higgins
$\Omega$-group. -/
theorem coe_bot_eq_singleton_zero_iff :
    ((⊥ : OmegaSubgroup L G) : Set G) = {0} ↔ IsOmegaGroup L G := by
  refine ⟨fun hbot {n} ω ↦ ?_, fun hG ↦ ?_⟩
  · have hmem : Language.Structure.funMap ω (fun _ : Fin n ↦ (0 : G)) ∈
        ((⊥ : OmegaSubgroup L G) : Set G) :=
      (⊥ : OmegaSubgroup L G).funMap_mem ω fun _ ↦ zero_mem _
    rwa [hbot, Set.mem_singleton_iff] at hmem
  · let Z : OmegaSubgroup L G := ⟨⊥, fun {_} ω {_} ha ↦
      AddSubgroup.mem_bot.mpr
        (hG.funMap_eq_zero_of_forall_eq_zero ω fun i ↦ AddSubgroup.mem_bot.mp (ha i))⟩
    refine Set.Subset.antisymm (fun x hx ↦ ?_) (Set.singleton_subset_iff.mpr (zero_mem _))
    exact AddSubgroup.mem_bot.mp (sInf_le (Set.mem_univ Z) hx)

/-- On any Higgins $\Omega$-group $G$, the trivial additive subgroup $\bot = \{0\}$ is an
$\Omega$-subgroup of $G$. -/
lemma isOmegaSubgroup_bot (hG : IsOmegaGroup L G) : IsOmegaSubgroup L (⊥ : AddSubgroup G) :=
  fun {_} ω {_} ha ↦
    AddSubgroup.mem_bot.mpr
      (hG.funMap_eq_zero_of_forall_eq_zero ω fun i ↦ AddSubgroup.mem_bot.mp (ha i))

/-- On any Higgins $\Omega$-group $G$, the bottom $\Omega$-subgroup is the trivial subgroup
$\{0\}$. -/
lemma bot_eq (hG : IsOmegaGroup L G) :
    (⊥ : OmegaSubgroup L G) = ⟨⊥, isOmegaSubgroup_bot hG⟩ :=
  le_antisymm (sInf_le (Set.mem_univ _))
    (fun _ hx ↦ (AddSubgroup.mem_bot.mp hx).symm ▸ zero_mem _)

/-- On any Higgins $\Omega$-group $G$, the underlying set of $\bot \le_\Omega G$ is $\{0\}$. -/
lemma coe_bot (hG : IsOmegaGroup L G) : ((⊥ : OmegaSubgroup L G) : Set G) = {0} :=
  coe_bot_eq_singleton_zero_iff.mpr hG

/-- On any Higgins $\Omega$-group $G$, an element belongs to $\bot \le_\Omega G$ if and only if
it is $0$. -/
lemma mem_bot_iff_eq_zero (hG : IsOmegaGroup L G) {x : G} :
    x ∈ (⊥ : OmegaSubgroup L G) ↔ x = 0 := by
  rw [bot_eq hG]; exact AddSubgroup.mem_bot

/-- The induced $\mathcal{L}$-structure on the carrier subtype of an $\Omega$-subgroup. -/
instance instStructure (S : OmegaSubgroup L G) : L.Structure S where
  funMap ω a := ⟨Language.Structure.funMap ω (fun i ↦ (a i : G)), S.funMap_mem ω fun i ↦ (a i).2⟩
  RelMap r a := Language.Structure.RelMap r (fun i ↦ (a i : G))

/-- Function symbols on the carrier subtype of an $\Omega$-subgroup evaluate as in $G$. -/
@[simp, grind =] lemma coe_funMap (S : OmegaSubgroup L G) {n : ℕ} (ω : L.Functions n)
    (a : Fin n → S) :
    ((Language.Structure.funMap ω a : S) : G) =
      Language.Structure.funMap ω (fun i ↦ (a i : G)) := rfl

/-- The canonical inclusion $\Omega$-group homomorphism from an $\Omega$-subgroup $S$ into $G$. -/
@[expose] def subtypeHom (S : OmegaSubgroup L G) : OmegaGroupHom L S G :=
  ⟨S.1.subtype, fun {_} _ _ ↦ rfl, fun {_} _ _ h ↦ h⟩

/-- Definitional equality for `OmegaSubgroup.subtypeHom`. -/
lemma subtypeHom_def (S : OmegaSubgroup L G) :
    S.subtypeHom = ⟨S.1.subtype, fun {_} _ _ ↦ rfl, fun {_} _ _ h ↦ h⟩ := rfl

/-- Evaluating `S.subtypeHom` at `x : S` returns its coercion to `G`. -/
@[simp, grind =] lemma subtypeHom_apply (S : OmegaSubgroup L G) (x : S) :
    S.subtypeHom x = (x : G) := rfl

/-- The subtype inclusion homomorphism `OmegaSubgroup.subtypeHom` is injective. -/
lemma subtypeHom_injective (S : OmegaSubgroup L G) : Function.Injective S.subtypeHom :=
  Subtype.val_injective

/-- The carrier subtype of an $\Omega$-subgroup of a Higgins $\Omega$-group is itself a Higgins
$\Omega$-group. -/
lemma isOmegaGroup (hG : IsOmegaGroup L G) (S : OmegaSubgroup L G) : IsOmegaGroup L S := by
  intro n ω; ext
  simp only [coe_funMap, ZeroMemClass.coe_zero]
  exact hG ω

/-- The carrier subtype of an $\Omega$-subgroup of a distributive $\Omega$-group is itself a
distributive $\Omega$-group. -/
lemma isDistributiveOmegaGroup (hG : IsDistributiveOmegaGroup L G) (S : OmegaSubgroup L G) :
    IsDistributiveOmegaGroup L S := by
  refine ⟨S.isOmegaGroup hG.isOmegaGroup, fun {n} ω i a x y ↦ ?_⟩
  ext
  simp only [coe_funMap, AddMemClass.coe_add]
  have hup : ∀ z : S, (fun j ↦ ((Function.update a i z j : S) : G)) =
      Function.update (fun j ↦ (a j : G)) i (z : G) :=
    fun z ↦ Function.comp_update (fun s : S ↦ (s : G)) a i z
  rw [hup (x + y), hup x, hup y, AddMemClass.coe_add]
  exact hG.funMap_update_add ω i (fun j ↦ (a j : G)) (x : G) (y : G)

end OmegaSubgroup

end OmegaSubgroups

section OmegaHomRanges
open _root_.FirstOrder
universe u v w₁ w₂
variable {L : Language.{u, v}} {G : Type w₁} {H : Type w₂}
  [AddGroup G] [AddGroup H] [L.Structure G] [L.Structure H]

namespace OmegaGroupHom

/-- The image of $f \colon G \to H$ as an $\Omega$-subgroup of $H$. -/
@[expose] def range (f : OmegaGroupHom L G H) : OmegaSubgroup L H :=
  ⟨f.1.range, fun {_} ω {b} hb ↦ by
    choose a ha using hb
    exact ⟨Language.Structure.funMap ω a,
      (f.map_funMap ω a).trans (congrArg (Language.Structure.funMap ω) (funext ha))⟩⟩

/-- The underlying additive subgroup of `f.range` is `f.1.range`. -/
lemma range_def (f : OmegaGroupHom L G H) : f.range.1 = f.1.range := rfl

/-- Membership in `f.range` holds iff there is a preimage under `f`. -/
@[simp, grind =] lemma mem_range {f : OmegaGroupHom L G H} {b : H} :
    b ∈ f.range ↔ ∃ a : G, f a = b := Iff.rfl

/-- The underlying set of `f.range` is `Set.range f`. -/
@[simp, grind =] lemma coe_range (f : OmegaGroupHom L G H) :
    (f.range : Set H) = Set.range f := rfl

/-- Canonical $\Omega$-group isomorphism from $G$ onto `OmegaGroupHom.range` ($f(G)$) for an
injective homomorphism $f$ over an algebraic language $\mathcal{L}$. -/
@[expose] noncomputable def rangeEquiv [L.IsAlgebraic] {f : OmegaGroupHom L G H}
    (hf : Function.Injective f) : OmegaGroupEquiv L G f.range :=
  ⟨{ toEquiv := Equiv.ofInjective f hf, map_add' := fun x y ↦ Subtype.ext (map_add f x y) },
    fun {_} ω a ↦ Subtype.ext (f.map_funMap ω a), fun {_} r ↦ IsEmpty.elim' inferInstance r⟩

/-- The underlying equivalence of `f.rangeEquiv hf` is `Equiv.ofInjective f hf`. -/
lemma rangeEquiv_def [L.IsAlgebraic] {f : OmegaGroupHom L G H} (hf : Function.Injective f) :
    (f.rangeEquiv hf).1.toEquiv = Equiv.ofInjective f hf := rfl

/-- Evaluating `f.rangeEquiv hf` at `a` yields `⟨f a, ⟨a, rfl⟩⟩`. -/
@[simp, grind =] lemma rangeEquiv_apply [L.IsAlgebraic] {f : OmegaGroupHom L G H}
    (hf : Function.Injective f) (a : G) : f.rangeEquiv hf a = ⟨f a, ⟨a, rfl⟩⟩ := rfl

/-- The inverse of `f.rangeEquiv hf` sends `⟨f a, ha⟩` back to `a`. -/
@[simp, grind =] lemma rangeEquiv_symm_apply [L.IsAlgebraic] {f : OmegaGroupHom L G H}
    (hf : Function.Injective f) (a : G) (ha : f a ∈ f.range := ⟨a, rfl⟩) :
    (f.rangeEquiv hf).symm ⟨f a, ha⟩ = a := (f.rangeEquiv hf).symm_apply_apply a

end OmegaGroupHom

end OmegaHomRanges

section CanonicalOmegaGroups
open _root_.FirstOrder
universe u v w₁ w₂

/-- Every additive group $G$ equipped with an $\mathcal{L}_\emptyset$-structure is a Higgins
$\Omega$-group over `FirstOrder.Language.empty`. -/
lemma isOmegaGroup_empty (G : Type w₁) [AddGroup G] [Language.empty.Structure G] :
    IsOmegaGroup Language.empty G := fun {_} ω ↦ Empty.elim ω

/-- Every additive group $G$ equipped with an $\mathcal{L}_\emptyset$-structure is a distributive
$\Omega$-group over `FirstOrder.Language.empty`. -/
lemma isDistributiveOmegaGroup_empty (G : Type w₁) [AddGroup G] [Language.empty.Structure G] :
    IsDistributiveOmegaGroup Language.empty G :=
  ⟨isOmegaGroup_empty G, fun {_} ω ↦ Empty.elim ω⟩

/-- The arity-indexed operation-symbol family of `mulLanguage`, containing a single binary
multiplication symbol `MulLanguageFunc.mul` in arity `2`. -/
inductive MulLanguageFunc : ℕ → Type
  /-- The unique binary multiplication symbol in arity `2`. -/
  | mul : MulLanguageFunc 2
  deriving DecidableEq

/-- The algebraic first-order language $\mathcal{L}_{\mathrm{mul}}$ with a single binary
multiplication symbol `MulLanguageFunc.mul` and no relation symbols. -/
@[expose] def mulLanguage : Language := FirstOrder.Language.ofAlgebraicSignature MulLanguageFunc

/-- Definitional equality for `mulLanguage`. -/
lemma mulLanguage_def : mulLanguage = FirstOrder.Language.ofAlgebraicSignature MulLanguageFunc :=
  rfl

/-- Relation symbols of `mulLanguage` are empty at every arity (`mulLanguage.IsAlgebraic`). -/
instance instIsEmptyMulLanguageRelations (n : ℕ) : IsEmpty (mulLanguage.Relations n) :=
  inferInstanceAs (IsEmpty Empty)

/-- Any type $R$ with multiplication (`Mul R`) carries a canonical `mulLanguage`-structure
interpreting the unique binary symbol as `(a 0) * (a 1)`. -/
instance (priority := low) instStructureMulLanguage (R : Type w₁) [Mul R] :
    mulLanguage.Structure R where
  funMap {n} ω a := match n, ω with | _, .mul => a 0 * a 1
  RelMap {_} r _ := Empty.elim r

/-- The unique binary function symbol of `mulLanguage`. -/
@[expose] def mulLanguageOp : mulLanguage.Functions 2 := MulLanguageFunc.mul

/-- Definitional equality for `mulLanguageOp`. -/
lemma mulLanguageOp_def : mulLanguageOp = MulLanguageFunc.mul := rfl

/-- Binary function symbols of `mulLanguage` evaluate to multiplication `(a 0) * (a 1)`. -/
@[simp, grind =] lemma mulLanguage_funMap_two {R : Type w₁} [Mul R]
    (ω : mulLanguage.Functions 2) (a : Fin 2 → R) :
    Language.Structure.funMap (L := mulLanguage) ω a = a 0 * a 1 := by cases ω; rfl

/-- Every non-unital, non-associative ring $R$ is a distributive $\Omega$-group over
`mulLanguage`. -/
lemma isDistributiveOmegaGroup_mulLanguage (R : Type w₁) [NonUnitalNonAssocRing R] :
    IsDistributiveOmegaGroup mulLanguage R :=
  ⟨fun {n} ω ↦ match n, ω with | _, .mul => zero_mul 0,
    fun {n} ω ↦ match n, ω with | _, .mul => isPolyadditiveMap_mul_pair⟩

/-- Every non-unital, non-associative ring $R$ is a Higgins $\Omega$-group over `mulLanguage`. -/
lemma isOmegaGroup_mulLanguage (R : Type w₁) [NonUnitalNonAssocRing R] :
    IsOmegaGroup mulLanguage R :=
  (isDistributiveOmegaGroup_mulLanguage R).isOmegaGroup

/-- An indexed direct product $\prod_{i : \iota} A_i$ of Higgins $\Omega$-groups is a Higgins
$\Omega$-group under coordinatewise operations. -/
lemma IsOmegaGroup.pi {L : Language.{u, v}} {ι : Type w₂} {A : ι → Type w₁}
    [∀ i, AddGroup (A i)] [∀ i, L.Structure (A i)] (hA : ∀ i, IsOmegaGroup L (A i)) :
    IsOmegaGroup L (∀ i, A i) := by
  intro n ω; ext i
  simp only [Language.pi_funMap_apply, Pi.zero_apply]
  exact hA i ω

/-- A binary direct product $A \times B$ of Higgins $\Omega$-groups is a Higgins $\Omega$-group
under componentwise operations. -/
lemma IsOmegaGroup.prod {L : Language.{u, v}} {A : Type w₁} {B : Type w₂}
    [AddGroup A] [AddGroup B] [L.Structure A] [L.Structure B]
    (hA : IsOmegaGroup L A) (hB : IsOmegaGroup L B) : IsOmegaGroup L (A × B) := by
  intro n ω; ext
  · simp only [Language.fst_funMap, Prod.fst_zero]
    exact hA ω
  · simp only [Language.snd_funMap, Prod.snd_zero]
    exact hB ω

/-- An indexed direct product $\prod_{i : \iota} A_i$ of distributive $\Omega$-groups is a
distributive $\Omega$-group under coordinatewise operations. -/
lemma IsDistributiveOmegaGroup.pi {L : Language.{u, v}} {ι : Type w₂} {A : ι → Type w₁}
    [∀ i, AddGroup (A i)] [∀ i, L.Structure (A i)]
    (hA : ∀ i, IsDistributiveOmegaGroup L (A i)) :
    IsDistributiveOmegaGroup L (∀ i, A i) := by
  refine ⟨IsOmegaGroup.pi fun i ↦ (hA i).isOmegaGroup, fun {n} ω j g f₁ f₂ ↦ ?_⟩
  ext i
  simp only [Language.pi_funMap_apply, Pi.add_apply]
  have hup : ∀ h : ∀ i, A i, (fun k ↦ Function.update g j h k i) =
      Function.update (fun k ↦ g k i) j (h i) :=
    fun h ↦ Function.comp_update (fun f : ∀ i, A i ↦ f i) g j h
  rw [hup (f₁ + f₂), hup f₁, hup f₂, Pi.add_apply]
  exact (hA i).funMap_update_add ω j (fun k ↦ g k i) (f₁ i) (f₂ i)

/-- A binary direct product $A \times B$ of distributive $\Omega$-groups is a distributive
$\Omega$-group under componentwise operations. -/
lemma IsDistributiveOmegaGroup.prod {L : Language.{u, v}} {A : Type w₁} {B : Type w₂}
    [AddGroup A] [AddGroup B] [L.Structure A] [L.Structure B]
    (hA : IsDistributiveOmegaGroup L A) (hB : IsDistributiveOmegaGroup L B) :
    IsDistributiveOmegaGroup L (A × B) := by
  refine ⟨hA.isOmegaGroup.prod hB.isOmegaGroup, fun {n} ω j g x y ↦ ?_⟩
  ext
  · simp only [Language.fst_funMap, Function.comp_update, Prod.fst_add]
    exact hA.funMap_update_add ω j (Prod.fst ∘ g) x.1 y.1
  · simp only [Language.snd_funMap, Function.comp_update, Prod.snd_add]
    exact hB.funMap_update_add ω j (Prod.snd ∘ g) x.2 y.2

/-- Concrete satisfiability witness for `IsOmegaGroup` on $\mathbb{Z}$ over `mulLanguage`. -/
lemma exists_isOmegaGroup_nontrivial :
    ∃ (G : Type) (_ : Nontrivial G) (_ : AddCommGroup G) (_ : mulLanguage.Structure G),
      IsOmegaGroup mulLanguage G :=
  ⟨ℤ, inferInstance, inferInstance, inferInstance, isOmegaGroup_mulLanguage ℤ⟩

/-- Concrete satisfiability witness for `IsDistributiveOmegaGroup` on $\mathbb{Z}$ over
`mulLanguage`. -/
lemma exists_isDistributiveOmegaGroup_nontrivial :
    ∃ (G : Type) (_ : Nontrivial G) (_ : AddCommGroup G) (_ : mulLanguage.Structure G),
      IsDistributiveOmegaGroup mulLanguage G :=
  ⟨ℤ, inferInstance, inferInstance, inferInstance, isDistributiveOmegaGroup_mulLanguage ℤ⟩

/-- A `mulLanguage`-structure on $\mathbb{Z}$ interpreting the binary operation as the associative,
left-distributive, zero-symmetric near-ring product
$(a_0, a_1) \mapsto \text{if } a_0 = 0 \text{ then } 0 \text{ else } a_1$. -/
@[expose, instance_reducible] def IsOmegaGroup.leftNearRingMulStructure :
    mulLanguage.Structure ℤ where
  funMap {n} ω a := match n, ω with | _, .mul => if a 0 = 0 then 0 else a 1
  RelMap {_} r _ := Empty.elim r

/-- Under `IsOmegaGroup.leftNearRingMulStructure`, every binary function symbol of `mulLanguage`
evaluates to `if a 0 = 0 then 0 else a 1`. -/
@[simp, grind =] lemma IsOmegaGroup.leftNearRingMulStructure_funMap_two
    (ω : mulLanguage.Functions 2) (a : Fin 2 → ℤ) :
    @Language.Structure.funMap mulLanguage ℤ IsOmegaGroup.leftNearRingMulStructure 2 ω a =
      if a 0 = 0 then 0 else a 1 := by
  cases ω; rfl

/-- Under `IsOmegaGroup.leftNearRingMulStructure`, $\mathbb{Z}$ is a Higgins $\Omega$-group over
`mulLanguage`. -/
lemma isOmegaGroup_leftNearRingMulStructure :
    @IsOmegaGroup mulLanguage ℤ _ IsOmegaGroup.leftNearRingMulStructure :=
  fun {n} ω ↦ match n, ω with | _, .mul => ite_self 0

/-- Under `IsOmegaGroup.leftNearRingMulStructure`, $\mathbb{Z}$ is not a distributive
$\Omega$-group over `mulLanguage` since $(1 + 1) \star 1 = 1 \ne 2 = (1 \star 1) + (1 \star 1)$. -/
lemma not_isDistributiveOmegaGroup_leftNearRingMulStructure :
    ¬ @IsDistributiveOmegaGroup mulLanguage ℤ _ IsOmegaGroup.leftNearRingMulStructure := by
  intro h
  have h1 := @h.2 2 mulLanguageOp 0 (fun _ ↦ 1) 1 1
  simp only [IsOmegaGroup.leftNearRingMulStructure_funMap_two, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)] at h1
  omega

/-- Concrete separation witness showing that Higgins $\Omega$-groups strictly generalize
distributive $\Omega$-groups (via the zero-symmetric left near-ring on $\mathbb{Z}$). -/
lemma exists_isOmegaGroup_not_isDistributiveOmegaGroup :
    ∃ (G : Type) (_ : Nontrivial G) (_ : AddCommGroup G) (S : mulLanguage.Structure G),
      @IsOmegaGroup mulLanguage G _ S ∧ ¬ @IsDistributiveOmegaGroup mulLanguage G _ S :=
  ⟨ℤ, inferInstance, inferInstance, IsOmegaGroup.leftNearRingMulStructure,
    isOmegaGroup_leftNearRingMulStructure, not_isDistributiveOmegaGroup_leftNearRingMulStructure⟩

/-- A `mulLanguage`-structure on $\mathbb{Z}$ interpreting the binary operation as $(a_0, a_1)
\mapsto 1$. -/
@[expose, instance_reducible] def IsOmegaGroup.constOneMulStructure : mulLanguage.Structure ℤ where
  funMap {n} ω _ := match n, ω with | _, .mul => 1
  RelMap {_} r _ := Empty.elim r

/-- Under `IsOmegaGroup.constOneMulStructure`, every binary function symbol of `mulLanguage`
evaluates to `1`. -/
@[simp, grind =] lemma IsOmegaGroup.constOneMulStructure_funMap_two
    (ω : mulLanguage.Functions 2) (a : Fin 2 → ℤ) :
    @Language.Structure.funMap mulLanguage ℤ IsOmegaGroup.constOneMulStructure 2 ω a = 1 := by
  cases ω; rfl

/-- Under `IsOmegaGroup.constOneMulStructure`, $\mathbb{Z}$ is not a Higgins $\Omega$-group over
`mulLanguage` since $1 \ne 0$. -/
lemma not_isOmegaGroup_constOneMulStructure :
    ¬ @IsOmegaGroup mulLanguage ℤ _ IsOmegaGroup.constOneMulStructure := by
  intro h; have h1 : (1 : ℤ) = 0 := @h 2 mulLanguageOp; omega

/-- Concrete non-tautology witness for `IsOmegaGroup` on $\mathbb{Z}$ over `mulLanguage`. -/
lemma exists_not_isOmegaGroup :
    ∃ (G : Type) (_ : Nontrivial G) (_ : AddCommGroup G) (S : mulLanguage.Structure G),
      ¬ @IsOmegaGroup mulLanguage G _ S :=
  ⟨ℤ, inferInstance, inferInstance, IsOmegaGroup.constOneMulStructure,
    not_isOmegaGroup_constOneMulStructure⟩

/-- Coordinate swap $(x, y) \mapsto (y, x)$ on $\mathbb{Z} \times \mathbb{Z}$ is an $\Omega$-group
isomorphism over `mulLanguage`. -/
lemma isOmegaGroupEquiv_prodComm_int :
    IsOmegaGroupEquiv mulLanguage (AddEquiv.prodComm : ℤ × ℤ ≃+ ℤ × ℤ) :=
  ⟨fun {n} ω _ ↦ match n, ω with | _, .mul => rfl, fun {_} r ↦ Empty.elim r⟩

/-- Coordinate swap on $\mathbb{Z} \times \mathbb{Z}$ satisfies `IsOmegaGroupHom` over
`mulLanguage`. -/
lemma isOmegaGroupHom_prodComm_int :
    IsOmegaGroupHom mulLanguage (AddEquiv.prodComm : ℤ × ℤ ≃+ ℤ × ℤ).toAddMonoidHom :=
  ⟨isOmegaGroupEquiv_prodComm_int.1, fun {_} r ↦ Empty.elim r⟩

/-- Coordinate swap on $\mathbb{Z} \times \mathbb{Z}$ is not the identity map. -/
lemma OmegaGroupHom.prodComm_int_ne_id :
    ((AddEquiv.prodComm : ℤ × ℤ ≃+ ℤ × ℤ) : ℤ × ℤ → ℤ × ℤ) ≠ _root_.id := by
  intro h; have h10 : (1 : ℤ) = 0 := congrArg Prod.fst (congr_fun h (0, 1)); omega

/-- Concrete satisfiability witness for `IsOmegaGroupHom` on $\mathbb{Z} \times \mathbb{Z}$. -/
lemma exists_isOmegaGroupHom_nontrivial :
    ∃ (G : Type) (_ : Nontrivial G) (_ : AddCommGroup G) (_ : mulLanguage.Structure G)
      (f : {f : G →+ G // (f : G → G) ≠ id}), IsOmegaGroupHom mulLanguage f.1 :=
  ⟨ℤ × ℤ, inferInstance, inferInstance, inferInstance,
    ⟨(AddEquiv.prodComm : ℤ × ℤ ≃+ ℤ × ℤ).toAddMonoidHom, OmegaGroupHom.prodComm_int_ne_id⟩,
    isOmegaGroupHom_prodComm_int⟩

/-- Concrete satisfiability witness for `IsOmegaGroupEquiv` on $\mathbb{Z} \times \mathbb{Z}$. -/
lemma exists_isOmegaGroupEquiv_nontrivial :
    ∃ (G : Type) (_ : Nontrivial G) (_ : AddCommGroup G) (_ : mulLanguage.Structure G)
      (e : {e : G ≃+ G // (e : G → G) ≠ id}), IsOmegaGroupEquiv mulLanguage e.1 :=
  ⟨ℤ × ℤ, inferInstance, inferInstance, inferInstance,
    ⟨AddEquiv.prodComm, OmegaGroupHom.prodComm_int_ne_id⟩, isOmegaGroupEquiv_prodComm_int⟩

/-- The doubling additive monoid endomorphism $x \mapsto x + x$ on $\mathbb{Z}$. -/
@[expose] def OmegaGroupHom.doubleIntAddMonoidHom : ℤ →+ ℤ :=
  AddMonoidHom.id ℤ + AddMonoidHom.id ℤ

/-- Definitional equality for `OmegaGroupHom.doubleIntAddMonoidHom`. -/
lemma OmegaGroupHom.doubleIntAddMonoidHom_def :
    OmegaGroupHom.doubleIntAddMonoidHom = AddMonoidHom.id ℤ + AddMonoidHom.id ℤ := rfl

/-- Evaluating `OmegaGroupHom.doubleIntAddMonoidHom` at `x` yields `x + x`. -/
@[simp, grind =] lemma OmegaGroupHom.doubleIntAddMonoidHom_apply (x : ℤ) :
    OmegaGroupHom.doubleIntAddMonoidHom x = x + x := rfl

/-- Doubling $x \mapsto x + x$ on $\mathbb{Z}$ is not an $\Omega$-group homomorphism over
`mulLanguage`. -/
lemma OmegaGroupHom.not_isOmegaGroupHom_doubleIntAddMonoidHom :
    ¬ IsOmegaGroupHom mulLanguage OmegaGroupHom.doubleIntAddMonoidHom := by
  intro h; have h1 := h.map_funMap mulLanguageOp (fun _ ↦ 1)
  simp only [mulLanguage_funMap_two, Function.comp_apply,
    OmegaGroupHom.doubleIntAddMonoidHom_apply] at h1; omega

/-- Concrete non-tautology witness for `IsOmegaGroupHom` on $\mathbb{Z}$ over `mulLanguage`. -/
lemma exists_not_isOmegaGroupHom :
    ∃ (G : Type) (_ : Nontrivial G) (_ : AddCommGroup G) (_ : mulLanguage.Structure G)
      (f : G →+ G), ¬ IsOmegaGroupHom mulLanguage f :=
  ⟨ℤ, inferInstance, inferInstance, inferInstance, OmegaGroupHom.doubleIntAddMonoidHom,
    OmegaGroupHom.not_isOmegaGroupHom_doubleIntAddMonoidHom⟩

/-- Negation $x \mapsto -x$ on $\mathbb{Z}$ fails `IsOmegaGroupEquiv` over `mulLanguage`. -/
lemma not_isOmegaGroupEquiv_neg_int : ¬ IsOmegaGroupEquiv mulLanguage (AddEquiv.neg ℤ) := by
  intro h; have h1 := @h.1 2 mulLanguageOp (fun _ ↦ 1)
  simp only [mulLanguage_funMap_two, Function.comp_apply, AddEquiv.neg_apply] at h1; omega

/-- Concrete non-tautology witness for `IsOmegaGroupEquiv` on $\mathbb{Z}$ over `mulLanguage`. -/
lemma exists_not_isOmegaGroupEquiv :
    ∃ (G : Type) (_ : Nontrivial G) (_ : AddCommGroup G) (_ : mulLanguage.Structure G)
      (e : G ≃+ G), ¬ IsOmegaGroupEquiv mulLanguage e :=
  ⟨ℤ, inferInstance, inferInstance, inferInstance, AddEquiv.neg ℤ, not_isOmegaGroupEquiv_neg_int⟩

/-- The proper nontrivial additive subgroup $2\mathbb{Z} \le \mathbb{Z}$ of even integers. -/
@[expose] def OmegaSubgroup.evenIntAddSubgroup : AddSubgroup ℤ where
  carrier := {x : ℤ | 2 ∣ x}; zero_mem' := dvd_zero 2
  add_mem' hx hy := Int.dvd_add hx hy; neg_mem' hx := Int.dvd_neg.mpr hx

/-- The underlying set of `OmegaSubgroup.evenIntAddSubgroup` is $\{x \in \mathbb{Z} \mid 2 \mid
x\}$. -/
lemma OmegaSubgroup.evenIntAddSubgroup_def :
    (OmegaSubgroup.evenIntAddSubgroup : Set ℤ) = {x : ℤ | 2 ∣ x} := rfl

/-- Membership in `OmegaSubgroup.evenIntAddSubgroup` holds iff `2 ∣ x`. -/
@[simp, grind =] lemma OmegaSubgroup.mem_evenIntAddSubgroup (x : ℤ) :
    x ∈ OmegaSubgroup.evenIntAddSubgroup ↔ 2 ∣ x := Iff.rfl

/-- The even-integer subgroup $2\mathbb{Z} \le \mathbb{Z}$ is nontrivial ($2 \in 2\mathbb{Z}$). -/
lemma OmegaSubgroup.evenIntAddSubgroup_ne_bot : OmegaSubgroup.evenIntAddSubgroup ≠ ⊥ := by
  intro h; have h2 : (2 : ℤ) ∈ (⊥ : AddSubgroup ℤ) :=
    h ▸ (dvd_refl 2 : (2 : ℤ) ∈ OmegaSubgroup.evenIntAddSubgroup)
  rw [AddSubgroup.mem_bot] at h2; omega

/-- The even-integer subgroup $2\mathbb{Z} \le \mathbb{Z}$ is proper ($1 \notin 2\mathbb{Z}$). -/
lemma OmegaSubgroup.evenIntAddSubgroup_ne_top : OmegaSubgroup.evenIntAddSubgroup ≠ ⊤ := by
  intro h; have h1 : (1 : ℤ) ∈ OmegaSubgroup.evenIntAddSubgroup := by rw [h]; trivial
  rw [OmegaSubgroup.mem_evenIntAddSubgroup] at h1; omega

/-- The additive subgroup $2\mathbb{Z} \le \mathbb{Z}$ is an $\Omega$-subgroup over
`mulLanguage`. -/
lemma isOmegaSubgroup_evenIntAddSubgroup :
    IsOmegaSubgroup mulLanguage OmegaSubgroup.evenIntAddSubgroup :=
  fun {n} ω {a} ha ↦ match n, ω with | _, .mul => dvd_mul_of_dvd_left (ha 0) (a 1)

/-- Concrete satisfiability witness for `IsOmegaSubgroup` on $\mathbb{Z}$ via $2\mathbb{Z}$. -/
lemma exists_isOmegaSubgroup_nontrivial :
    ∃ (G : Type) (_ : Nontrivial G) (_ : AddCommGroup G) (_ : mulLanguage.Structure G)
      (S : {S : AddSubgroup G // S ≠ ⊥ ∧ S ≠ ⊤}), IsOmegaSubgroup mulLanguage S.1 :=
  ⟨ℤ, inferInstance, inferInstance, inferInstance,
    ⟨OmegaSubgroup.evenIntAddSubgroup,
      OmegaSubgroup.evenIntAddSubgroup_ne_bot, OmegaSubgroup.evenIntAddSubgroup_ne_top⟩,
    isOmegaSubgroup_evenIntAddSubgroup⟩

/-- The additive subgroup $D = \{(x, y) \in \mathbb{Z} \times \mathbb{Z} \mid y = 2x\}$. -/
@[expose] def OmegaSubgroup.diagDoubleAddSubgroup : AddSubgroup (ℤ × ℤ) where
  carrier := {p : ℤ × ℤ | p.2 = 2 * p.1}
  zero_mem' := rfl
  add_mem' {p q} (hp : p.2 = 2 * p.1) (hq : q.2 = 2 * q.1) :=
    (by omega : p.2 + q.2 = 2 * (p.1 + q.1))
  neg_mem' {p} (hp : p.2 = 2 * p.1) := (by omega : -p.2 = 2 * -p.1)

/-- The underlying set of `OmegaSubgroup.diagDoubleAddSubgroup` is
$\{(x, y) \in \mathbb{Z} \times \mathbb{Z} \mid y = 2x\}$. -/
lemma OmegaSubgroup.diagDoubleAddSubgroup_def :
    (OmegaSubgroup.diagDoubleAddSubgroup : Set (ℤ × ℤ)) = {p : ℤ × ℤ | p.2 = 2 * p.1} := rfl

/-- Membership in `OmegaSubgroup.diagDoubleAddSubgroup` holds iff `p.2 = 2 * p.1`. -/
@[simp, grind =] lemma OmegaSubgroup.mem_diagDoubleAddSubgroup (p : ℤ × ℤ) :
    p ∈ OmegaSubgroup.diagDoubleAddSubgroup ↔ p.2 = 2 * p.1 := Iff.rfl

/-- `OmegaSubgroup.diagDoubleAddSubgroup` is not an $\Omega$-subgroup of $\mathbb{Z} \times
\mathbb{Z}$ over `mulLanguage` since $(1, 2) \in D$ but $(1, 2) \cdot (1, 2) = (1, 4) \notin D$. -/
lemma not_isOmegaSubgroup_diagDoubleAddSubgroup :
    ¬ IsOmegaSubgroup mulLanguage OmegaSubgroup.diagDoubleAddSubgroup := by
  intro h; have hsq := @h 2 mulLanguageOp (fun _ ↦ (1, 2)) (fun _ ↦ by simp)
  rw [OmegaSubgroup.mem_diagDoubleAddSubgroup, Language.fst_funMap, Language.snd_funMap,
    mulLanguage_funMap_two, mulLanguage_funMap_two] at hsq
  simp only [Function.comp_apply] at hsq; omega

/-- Concrete non-tautology witness for `IsOmegaSubgroup` on $\mathbb{Z} \times \mathbb{Z}$. -/
lemma exists_not_isOmegaSubgroup :
    ∃ (G : Type) (_ : Nontrivial G) (_ : AddCommGroup G) (_ : mulLanguage.Structure G)
      (S : AddSubgroup G), ¬ IsOmegaSubgroup mulLanguage S :=
  ⟨ℤ × ℤ, inferInstance, inferInstance, inferInstance, OmegaSubgroup.diagDoubleAddSubgroup,
    not_isOmegaSubgroup_diagDoubleAddSubgroup⟩

end CanonicalOmegaGroups

end PaperLib
