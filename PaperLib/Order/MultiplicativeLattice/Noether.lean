module

public import PaperLib.Order.MultiplicativeLattice.Basic
public import PaperLib.RingTheory.Ideal.Colon
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Irreducible
public import Mathlib.Order.ModularLattice
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Ideal.IsPrimary
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Noetherian.Basic

import Mathlib.Data.Nat.Prime.Int
import Mathlib.Order.OrderIsoNat
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Principal Elements, Noether Lattices, Restricted Cancellation, and the Ideal Lattice Bridge

This module develops Dilworth's theory of principal elements, primary decomposition, Nakayama's
lemma, and Krull's intersection theorem in Noether lattices, together with Wells's restricted
cancellation law and the canonical bridge equipping the lattice `Ideal R` of ideals of any
commutative ring with its multiplicative-lattice and Noether-lattice instances.

## Main declarations

- `MultiplicativeLattice.IsMeetPrincipal`, `MultiplicativeLattice.IsJoinPrincipal`,
  `MultiplicativeLattice.IsPrincipalElement`: Dilworth's meet-principal, join-principal, and
  principal elements, with closure under `⊥`, `⊤`, binary multiplication, and powers
  (`MultiplicativeLattice.isPrincipalElement_bot`, `MultiplicativeLattice.isPrincipalElement_top`,
  `MultiplicativeLattice.IsMeetPrincipal.mul`, `MultiplicativeLattice.IsJoinPrincipal.mul`,
  `MultiplicativeLattice.IsPrincipalElement.mul`, `MultiplicativeLattice.IsPrincipalElement.pow`).
- `MultiplicativeLattice.IsPrincipallyGenerated`, `MultiplicativeLattice.IsNoetherLattice`:
  principally generated multiplicative lattices and Dilworth Noether lattices (modular,
  principally generated, ascending chain condition), with the canonical compactly generated
  multiplicative instance `MultiplicativeLattice.instIsCompactlyGeneratedMulOfIsNoetherLattice`
  and finite principal generation `MultiplicativeLattice.exists_finset_isPrincipalElement_sup_eq`.
- `MultiplicativeLattice.IsQuasiLocal`, `MultiplicativeLattice.IsQuasiLocalWith`,
  `MultiplicativeLattice.IsLocalNoetherLattice`, `MultiplicativeLattice.IsMaximalPrime`:
  quasi-local and local Noether lattices, unique-maximal-element characterizations, and equivalence
  of maximal primes with maximal elements (`MultiplicativeLattice.isMaximalPrime_iff_isMaximal`).
- `MultiplicativeLattice.IsRestrictedCancellative`,
  `MultiplicativeLattice.le_of_mul_le_of_isRestrictedCancellative`,
  `MultiplicativeLattice.le_self_of_mul_le_sq_of_isRestrictedCancellative`: Wells's restricted
  cancellation law and order-cancellation lemmas.
- `MultiplicativeLattice.IsPrimaryElement`,
  `MultiplicativeLattice.IsPrimaryElement.of_infIrred`,
  `MultiplicativeLattice.exists_finset_isPrimaryElement_inf_eq`,
  `MultiplicativeLattice.residual_sup_eq_top_of_le_sup_mul`,
  `MultiplicativeLattice.ann_sup_eq_top_of_le_mul`,
  `MultiplicativeLattice.le_of_le_jacobsonRadical_of_le_sup_mul`,
  `MultiplicativeLattice.eq_bot_of_le_jacobsonRadical_of_le_mul`,
  `MultiplicativeLattice.sup_mul_iInf_sup_pow_eq`,
  `MultiplicativeLattice.mul_iInf_pow_eq_iInf_pow`,
  `MultiplicativeLattice.iInf_pow_eq_bot_of_le_jacobsonRadical`,
  `MultiplicativeLattice.iInf_pow_eq_bot_of_isLocalNoetherLattice`,
  `MultiplicativeLattice.iInf_pow_eq_bot_of_isDomain`: primary decomposition, Nakayama's lemma, and
  Dilworth's Krull intersection theorem in Noether lattices.
- `Ideal.instIsIntegral`, `Ideal.instIsCompactlyGeneratedMul`,
  `Ideal.residual_eq_colon`, `Ideal.ann_eq_annihilator`,
  `Ideal.multiplicativeLatticeRadical_eq_radical`, `Ideal.isPrincipalElement_span_singleton`,
  `Ideal.instIsPrincipallyGenerated`, `Ideal.instIsNoetherLattice`: canonical
  multiplicative-lattice and Noether-lattice structures on `Ideal R` for any commutative ring `R`,
  with concrete witnesses on `ZMod n` and `Localization.AtPrime (Ideal.span {(2 : ℤ)})`.
-/

@[expose] public section

namespace MultiplicativeLattice

/-! ### Principal Elements and Noether Lattices -/

section PrincipalDefs

variable {L : Type*} [CommMonoid L] [CompleteLattice L]

/-- An element `e` of a multiplicative lattice is *meet-principal* if
`a ⊓ (b * e) = (residual a e ⊓ b) * e` for all `a, b : L`. -/
def IsMeetPrincipal (e : L) : Prop :=
  ∀ a b : L, a ⊓ (b * e) = (residual a e ⊓ b) * e

/-- Unfolding equation for `MultiplicativeLattice.IsMeetPrincipal`. -/
lemma isMeetPrincipal_def (e : L) :
    IsMeetPrincipal e = (∀ a b : L, a ⊓ (b * e) = (residual a e ⊓ b) * e) := rfl

@[simp, grind =]
lemma isMeetPrincipal_iff {e : L} :
    IsMeetPrincipal e ↔ ∀ a b : L, a ⊓ (b * e) = (residual a e ⊓ b) * e := Iff.rfl

/-- An element `e` of a multiplicative lattice is *join-principal* if
`residual (a * e ⊔ b) e = residual b e ⊔ a` for all `a, b : L`. -/
def IsJoinPrincipal (e : L) : Prop :=
  ∀ a b : L, residual (a * e ⊔ b) e = residual b e ⊔ a

/-- Unfolding equation for `MultiplicativeLattice.IsJoinPrincipal`. -/
lemma isJoinPrincipal_def (e : L) :
    IsJoinPrincipal e = (∀ a b : L, residual (a * e ⊔ b) e = residual b e ⊔ a) := rfl

@[simp, grind =]
lemma isJoinPrincipal_iff {e : L} :
    IsJoinPrincipal e ↔ ∀ a b : L, residual (a * e ⊔ b) e = residual b e ⊔ a := Iff.rfl

/-- An element `e` of a multiplicative lattice is *principal* (in the sense of Dilworth) if it is
both meet-principal and join-principal. -/
def IsPrincipalElement (e : L) : Prop :=
  IsMeetPrincipal e ∧ IsJoinPrincipal e

/-- Unfolding equation for `MultiplicativeLattice.IsPrincipalElement`. -/
lemma isPrincipalElement_def (e : L) :
    IsPrincipalElement e = (IsMeetPrincipal e ∧ IsJoinPrincipal e) := rfl

@[simp, grind =]
lemma isPrincipalElement_iff {e : L} :
    IsPrincipalElement e ↔ IsMeetPrincipal e ∧ IsJoinPrincipal e := Iff.rfl

/-- Specializing `IsJoinPrincipal` at `b = ⊥`: for join-principal `e`,
`residual (a * e) e = ann e ⊔ a`. -/
lemma IsJoinPrincipal.residual_mul_eq_ann_sup {e : L} (he : IsJoinPrincipal e) (a : L) :
    residual (a * e) e = ann e ⊔ a := by
  simpa [ann_eq_residual] using he a ⊥

/-- Specializing `IsMeetPrincipal` at `b = ⊤`: for meet-principal `e` in an integral lattice,
`a ⊓ e = residual a e * e`. -/
lemma IsMeetPrincipal.inf_eq_residual_mul [IsIntegral L] {e : L} (he : IsMeetPrincipal e) (a : L) :
    a ⊓ e = residual a e * e := by
  simpa [top_mul] using he a ⊤

/-- A multiplicative lattice is *principally generated* if every element is the supremum of the
principal elements below it. -/
class IsPrincipallyGenerated (M : Type*) [CommMonoid M] [CompleteLattice M] : Prop where
  /-- Every element equals the supremum of principal elements below it. -/
  eq_sSup_isPrincipalElement : ∀ a : M, a = sSup {e : M | IsPrincipalElement e ∧ e ≤ a}

/-- Unfolding characterization of `MultiplicativeLattice.IsPrincipallyGenerated`. -/
lemma isPrincipallyGenerated_iff (M : Type*) [CommMonoid M] [CompleteLattice M] :
    IsPrincipallyGenerated M ↔ ∀ a : M, a = sSup {e : M | IsPrincipalElement e ∧ e ≤ a} :=
  ⟨fun h ↦ h.eq_sSup_isPrincipalElement, fun h ↦ ⟨h⟩⟩

/-- In a principally generated multiplicative lattice, every element is the supremum of principal
elements below it. -/
lemma eq_sSup_isPrincipalElement [IsPrincipallyGenerated L] (a : L) :
    a = sSup {e : L | IsPrincipalElement e ∧ e ≤ a} :=
  IsPrincipallyGenerated.eq_sSup_isPrincipalElement a

/-- Order characterization via principal elements in a principally generated lattice. -/
lemma le_iff_forall_isPrincipalElement [IsPrincipallyGenerated L] {a b : L} :
    a ≤ b ↔ ∀ e : L, IsPrincipalElement e → e ≤ a → e ≤ b := by
  constructor
  · intro hab e _ hea
    exact hea.trans hab
  · intro h
    rw [eq_sSup_isPrincipalElement a]
    exact sSup_le fun e ⟨he, hea⟩ ↦ h e he hea

end PrincipalDefs

section PrincipalClosure

variable {L : Type*} [CommMonoid L] [CompleteLattice L] [IsQuantale L]

/-- Residual of any element by `⊥` is `⊤`. -/
@[simp, grind =]
lemma residual_bot_right (a : L) : residual a (⊥ : L) = ⊤ :=
  top_unique (le_residual_iff.mpr (by rw [Quantale.mul_bot]; exact bot_le))

/-- Residual of `⊤` by any element is `⊤`. -/
@[simp, grind =]
lemma residual_top_left (a : L) : residual (⊤ : L) a = ⊤ :=
  top_unique (le_residual_iff.mpr le_top)

/-- `⊥` is meet-principal in any commutative quantale. -/
lemma isMeetPrincipal_bot : IsMeetPrincipal (⊥ : L) := by
  intro a b
  simp [Quantale.mul_bot]

/-- `⊥` is join-principal in any commutative quantale. -/
lemma isJoinPrincipal_bot : IsJoinPrincipal (⊥ : L) := by
  intro a b
  simp

/-- `⊥` is a principal element in any commutative quantale. -/
lemma isPrincipalElement_bot : IsPrincipalElement (⊥ : L) :=
  ⟨isMeetPrincipal_bot, isJoinPrincipal_bot⟩

/-- Meet-principal elements are closed under binary multiplication. -/
lemma IsMeetPrincipal.mul {e f : L} (he : IsMeetPrincipal e) (hf : IsMeetPrincipal f) :
    IsMeetPrincipal (e * f) := by
  intro a b
  rw [← mul_assoc, hf a (b * e), he (residual a f) b, mul_assoc, residual_residual, mul_comm f e]

/-- Join-principal elements are closed under binary multiplication. -/
lemma IsJoinPrincipal.mul {e f : L} (he : IsJoinPrincipal e) (hf : IsJoinPrincipal f) :
    IsJoinPrincipal (e * f) := by
  intro a b
  calc residual (a * (e * f) ⊔ b) (e * f)
      = residual (residual ((a * e) * f ⊔ b) f) e := by
        rw [← mul_assoc a e f, residual_residual, mul_comm f e]
    _ = residual (residual b f ⊔ a * e) e := by rw [hf (a * e) b]
    _ = residual (a * e ⊔ residual b f) e := by rw [sup_comm]
    _ = residual (residual b f) e ⊔ a := he a (residual b f)
    _ = residual b (e * f) ⊔ a := by rw [residual_residual, mul_comm f e]

/-- Principal elements are closed under binary multiplication. -/
lemma IsPrincipalElement.mul {e f : L} (he : IsPrincipalElement e) (hf : IsPrincipalElement f) :
    IsPrincipalElement (e * f) :=
  ⟨he.1.mul hf.1, he.2.mul hf.2⟩

variable [IsIntegral L]

/-- Residual of any element `a` by `⊤` is `a`. -/
@[simp, grind =]
lemma residual_top_right (a : L) : residual a (⊤ : L) = a :=
  le_antisymm
    (by simpa [mul_top] using residual_mul_le a ⊤)
    (le_residual_iff.mpr (by rw [mul_top]))

/-- Residual of `a` by `b` is `⊤` iff `b ≤ a`. -/
@[simp, grind =]
lemma residual_eq_top_iff {a b : L} : residual a b = ⊤ ↔ b ≤ a := by
  constructor
  · intro h
    have hle : ⊤ * b ≤ a := le_residual_iff.mp h.symm.le
    rwa [top_mul] at hle
  · intro h
    exact top_unique (le_residual_iff.mpr (by rwa [top_mul]))

/-- Residual of any element by itself is `⊤`. -/
@[simp, grind =]
lemma residual_self (a : L) : residual a a = ⊤ :=
  residual_eq_top_iff.mpr le_rfl

/-- `⊤` is meet-principal in any integral multiplicative lattice. -/
lemma isMeetPrincipal_top : IsMeetPrincipal (⊤ : L) := by
  intro a b
  simp

/-- `⊤` is join-principal in any integral multiplicative lattice. -/
lemma isJoinPrincipal_top : IsJoinPrincipal (⊤ : L) := by
  intro a b
  simp [sup_comm]

/-- `⊤` is a principal element in any integral multiplicative lattice. -/
lemma isPrincipalElement_top : IsPrincipalElement (⊤ : L) :=
  ⟨isMeetPrincipal_top, isJoinPrincipal_top⟩

/-- `1` is a principal element in any integral multiplicative lattice. -/
lemma isPrincipalElement_one : IsPrincipalElement (1 : L) := by
  rw [one_eq_top]
  exact isPrincipalElement_top

/-- Meet-principal elements are closed under natural-number powers. -/
lemma IsMeetPrincipal.pow {e : L} (he : IsMeetPrincipal e) : ∀ n : ℕ, IsMeetPrincipal (e ^ n)
  | 0 => by rw [pow_zero, one_eq_top]; exact isMeetPrincipal_top
  | n + 1 => by rw [pow_succ]; exact (he.pow n).mul he

/-- Join-principal elements are closed under natural-number powers. -/
lemma IsJoinPrincipal.pow {e : L} (he : IsJoinPrincipal e) : ∀ n : ℕ, IsJoinPrincipal (e ^ n)
  | 0 => by rw [pow_zero, one_eq_top]; exact isJoinPrincipal_top
  | n + 1 => by rw [pow_succ]; exact (he.pow n).mul he

/-- Principal elements are closed under natural-number powers. -/
lemma IsPrincipalElement.pow {e : L} (he : IsPrincipalElement e) (n : ℕ) :
    IsPrincipalElement (e ^ n) :=
  ⟨he.1.pow n, he.2.pow n⟩

end PrincipalClosure

/-! ### Noether Lattices -/

/-- A *Noether lattice* (Dilworth 1962) is a modular, principally generated multiplicative lattice
satisfying the ascending chain condition (`WellFoundedGT`). -/
class IsNoetherLattice (L : Type*) [CommMonoid L] [CompleteLattice L] [IsQuantale L]
    [IsIntegral L] : Prop extends IsModularLattice L, IsPrincipallyGenerated L where
  /-- The ascending chain condition on `L`. -/
  wellFoundedGT : WellFoundedGT L

attribute [instance] IsNoetherLattice.wellFoundedGT

/-- Unfolding characterization of `MultiplicativeLattice.IsNoetherLattice`. -/
lemma isNoetherLattice_iff (L : Type*) [CommMonoid L] [CompleteLattice L] [IsQuantale L]
    [IsIntegral L] :
    IsNoetherLattice L ↔ IsModularLattice L ∧ IsPrincipallyGenerated L ∧ WellFoundedGT L :=
  ⟨fun h ↦ ⟨h.toIsModularLattice, h.toIsPrincipallyGenerated, h.wellFoundedGT⟩,
    fun ⟨h1, h2, h3⟩ ↦ @IsNoetherLattice.mk L _ _ _ _ h1 h2 h3⟩

section WellFoundedCompact

variable {L : Type*} [CommMonoid L] [CompleteLattice L]

/-- Every complete lattice with `WellFoundedGT` and binary multiplication is a compactly generated
multiplicative lattice, since every element is compact. -/
lemma isCompactlyGeneratedMul_of_wellFoundedGT [WellFoundedGT L] : IsCompactlyGeneratedMul L :=
  { __ := IsCompactlyGenerated.of_wellFoundedGT
    isCompactElement_top := IsCompactElement.of_wellFoundedGT ⊤
    isCompactElement_mul := fun _ _ _ _ ↦ IsCompactElement.of_wellFoundedGT _ }

/-- Every Noether lattice is a compactly generated multiplicative lattice. -/
instance instIsCompactlyGeneratedMulOfIsNoetherLattice [IsQuantale L] [IsIntegral L]
    [IsNoetherLattice L] : IsCompactlyGeneratedMul L :=
  isCompactlyGeneratedMul_of_wellFoundedGT

/-- In a principally generated lattice satisfying `WellFoundedGT` (in particular, in any Noether
lattice), every element is the supremum of a finite set of principal elements. -/
theorem exists_finset_isPrincipalElement_sup_eq [IsPrincipallyGenerated L] [WellFoundedGT L]
    (a : L) : ∃ s : Finset L, (∀ e ∈ s, IsPrincipalElement e) ∧ s.sup id = a := by
  have hc : IsCompactElement a := IsCompactElement.of_wellFoundedGT a
  have hle : a ≤ sSup {e : L | IsPrincipalElement e ∧ e ≤ a} :=
    (eq_sSup_isPrincipalElement a).le
  obtain ⟨s, hs, has⟩ :=
    (isCompactElement_iff_exists_le_sSup_of_le_sSup a).mp hc _ hle
  refine ⟨s, fun e he ↦ (hs he).1, le_antisymm ?_ has⟩
  exact Finset.sup_le fun e he ↦ (hs he).2

end WellFoundedCompact

/-! ### Quasi-Local and Local Lattices -/

section QuasiLocal

/-- A complete lattice `L` is *quasi-local* if it possesses a unique maximal element. -/
def IsQuasiLocal (L : Type*) [CompleteLattice L] : Prop :=
  ∃! m : L, IsMaximal m

/-- Unfolding equation for `MultiplicativeLattice.IsQuasiLocal`. -/
lemma isQuasiLocal_def (L : Type*) [CompleteLattice L] :
    IsQuasiLocal L = (∃! m : L, IsMaximal m) := rfl

@[simp, grind =]
lemma isQuasiLocal_iff {L : Type*} [CompleteLattice L] :
    IsQuasiLocal L ↔ ∃! m : L, IsMaximal m := Iff.rfl

/-- `IsQuasiLocalWith L m` asserts that `m` is the unique maximal element of `L` in the strong
sense that `m` is maximal and every proper element of `L` lies below `m`. -/
def IsQuasiLocalWith (L : Type*) [CompleteLattice L] (m : L) : Prop :=
  IsMaximal m ∧ ∀ x : L, IsProper x → x ≤ m

/-- Unfolding equation for `MultiplicativeLattice.IsQuasiLocalWith`. -/
lemma isQuasiLocalWith_def (L : Type*) [CompleteLattice L] (m : L) :
    IsQuasiLocalWith L m = (IsMaximal m ∧ ∀ x : L, IsProper x → x ≤ m) := rfl

@[simp, grind =]
lemma isQuasiLocalWith_iff {L : Type*} [CompleteLattice L] {m : L} :
    IsQuasiLocalWith L m ↔ IsMaximal m ∧ ∀ x : L, IsProper x → x ≤ m := Iff.rfl

/-- If `IsQuasiLocalWith L m`, then `m` is the unique maximal element of `L`. -/
lemma IsQuasiLocalWith.isQuasiLocal {L : Type*} [CompleteLattice L] {m : L}
    (hm : IsQuasiLocalWith L m) : IsQuasiLocal L :=
  ⟨m, hm.1, fun n hn ↦ hn.2 m (hm.2 n hn.1) hm.1.1⟩

/-- If `IsQuasiLocalWith L m`, then an element not below `m` must equal `⊤`. -/
lemma IsQuasiLocalWith.eq_top_of_not_le {L : Type*} [CompleteLattice L] {m x : L}
    (hm : IsQuasiLocalWith L m) (hx : ¬ x ≤ m) : x = ⊤ := by
  by_contra hne
  exact hx (hm.2 x (lt_top_iff_ne_top.mpr hne))

/-- If `IsQuasiLocalWith L m`, the Jacobson radical of `L` equals `m`. -/
lemma IsQuasiLocalWith.jacobsonRadical_eq {L : Type*} [CompleteLattice L] {m : L}
    (hm : IsQuasiLocalWith L m) : jacobsonRadical L = m := by
  apply le_antisymm
  · exact sInf_le hm.1
  · refine le_sInf fun n hn ↦ ?_
    have heq : n = m := hn.2 m (hm.2 n hn.1) hm.1.1
    exact heq.symm.le

/-- When `⊤` is compact, `L` has a unique maximal element `m` iff `IsQuasiLocalWith L m` holds for
some `m`. -/
lemma exists_isQuasiLocalWith_iff_isQuasiLocal {L : Type*} [CompleteLattice L]
    (htop : IsCompactElement (⊤ : L)) :
    (∃ m : L, IsQuasiLocalWith L m) ↔ IsQuasiLocal L := by
  constructor
  · rintro ⟨m, hm⟩
    exact hm.isQuasiLocal
  · rintro ⟨m, hm, huniq⟩
    refine ⟨m, hm, fun x hx ↦ ?_⟩
    obtain ⟨n, hn, hxn⟩ := exists_isMaximal_le htop hx
    rwa [huniq n hn] at hxn

/-- In a quasi-local lattice with compact `⊤`, every proper element lies below the Jacobson
radical. -/
lemma le_jacobsonRadical_of_isProper_of_isQuasiLocal {L : Type*} [CompleteLattice L]
    (htop : IsCompactElement (⊤ : L)) (hq : IsQuasiLocal L) {x : L} (hx : IsProper x) :
    x ≤ jacobsonRadical L := by
  obtain ⟨m, hm⟩ := (exists_isQuasiLocalWith_iff_isQuasiLocal htop).mpr hq
  rw [hm.jacobsonRadical_eq]
  exact hm.2 x hx

/-- A *local Noether lattice* is a Noether lattice that is quasi-local (has a unique maximal
element). -/
def IsLocalNoetherLattice (L : Type*) [CommMonoid L] [CompleteLattice L] [IsQuantale L]
    [IsIntegral L] : Prop :=
  IsNoetherLattice L ∧ IsQuasiLocal L

/-- Unfolding equation for `MultiplicativeLattice.IsLocalNoetherLattice`. -/
lemma isLocalNoetherLattice_def (L : Type*) [CommMonoid L] [CompleteLattice L] [IsQuantale L]
    [IsIntegral L] :
    IsLocalNoetherLattice L = (IsNoetherLattice L ∧ IsQuasiLocal L) := rfl

@[simp, grind =]
lemma isLocalNoetherLattice_iff {L : Type*} [CommMonoid L] [CompleteLattice L] [IsQuantale L]
    [IsIntegral L] :
    IsLocalNoetherLattice L ↔ IsNoetherLattice L ∧ IsQuasiLocal L := Iff.rfl

/-- An element `p` is a *maximal prime* if `p` is prime and no prime element lies strictly above
`p`. -/
def IsMaximalPrime {L : Type*} [CommMonoid L] [CompleteLattice L] (p : L) : Prop :=
  IsPrime p ∧ ∀ q : L, IsPrime q → p ≤ q → p = q

/-- Unfolding equation for `MultiplicativeLattice.IsMaximalPrime`. -/
lemma isMaximalPrime_def {L : Type*} [CommMonoid L] [CompleteLattice L] (p : L) :
    IsMaximalPrime p = (IsPrime p ∧ ∀ q : L, IsPrime q → p ≤ q → p = q) := rfl

@[simp, grind =]
lemma isMaximalPrime_iff {L : Type*} [CommMonoid L] [CompleteLattice L] {p : L} :
    IsMaximalPrime p ↔ IsPrime p ∧ ∀ q : L, IsPrime q → p ≤ q → p = q := Iff.rfl

/-- Whenever `⊤` is compact (in particular, in any compactly generated multiplicative lattice or
Noether lattice), maximal primes and maximal elements coincide. -/
theorem isMaximalPrime_iff_isMaximal {L : Type*} [CommMonoid L] [CompleteLattice L]
    [IsQuantale L] [IsIntegral L] (htop : IsCompactElement (⊤ : L)) {m : L} :
    IsMaximalPrime m ↔ IsMaximal m := by
  constructor
  · rintro ⟨hm_prime, hmax_prime⟩
    refine ⟨hm_prime.1, fun x hmx hxlt ↦ ?_⟩
    obtain ⟨n, hn, hxn⟩ := exists_isMaximal_le htop hxlt
    have hmn : m = n := hmax_prime n hn.isPrime (hmx.trans hxn)
    exact le_antisymm hmx (hmn ▸ hxn)
  · intro hm
    exact ⟨hm.isPrime, fun q hq hmq ↦ hm.2 q hmq hq.1⟩

end QuasiLocal

/-! ### Wells's Restricted Cancellation Law -/

section RestrictedCancellation

variable {L : Type*} [CommMonoid L] [CompleteLattice L]

/-- An element `a : L` is *restricted cancellative* (satisfies Wells's restricted cancellation law)
if whenever `a * b = a * c ≠ ⊥`, we have `b = c`. -/
def IsRestrictedCancellative (a : L) : Prop :=
  ∀ b c : L, a * b = a * c → a * b ≠ ⊥ → b = c

/-- Unfolding equation for `MultiplicativeLattice.IsRestrictedCancellative`. -/
lemma isRestrictedCancellative_def (a : L) :
    IsRestrictedCancellative a = (∀ b c : L, a * b = a * c → a * b ≠ ⊥ → b = c) := rfl

@[simp, grind =]
lemma isRestrictedCancellative_iff {a : L} :
    IsRestrictedCancellative a ↔ ∀ b c : L, a * b = a * c → a * b ≠ ⊥ → b = c := Iff.rfl

variable [IsQuantale L]

/-- Wells's order-cancellation lemma: if `a` is restricted cancellative, `a * x ≤ a * y`, and
`a * y ≠ ⊥`, then `x ≤ y`. -/
theorem le_of_mul_le_of_isRestrictedCancellative {a x y : L} (ha : IsRestrictedCancellative a)
    (hle : a * x ≤ a * y) (hne : a * y ≠ ⊥) : x ≤ y := by
  have hmul : a * (x ⊔ y) = a * y := by
    rw [Quantale.mul_sup_distrib, sup_eq_right]
    exact hle
  have heq : x ⊔ y = y := ha (x ⊔ y) y hmul (hmul.symm ▸ hne)
  exact le_sup_left.trans heq.le

/-- Right-multiplied form of Wells's order-cancellation lemma: if `a` is restricted cancellative,
`x * a ≤ y * a`, and `y * a ≠ ⊥`, then `x ≤ y`. -/
lemma le_of_mul_le_right_of_isRestrictedCancellative {a x y : L} (ha : IsRestrictedCancellative a)
    (hle : x * a ≤ y * a) (hne : y * a ≠ ⊥) : x ≤ y := by
  rw [mul_comm x a, mul_comm y a] at hle
  rw [mul_comm y a] at hne
  exact le_of_mul_le_of_isRestrictedCancellative ha hle hne

/-- Square-bound consequence of Wells's restricted cancellation law: if `p` is restricted
cancellative, `x * p ≤ p ^ 2`, and `p ^ 2 ≠ ⊥`, then `x ≤ p`. -/
theorem le_self_of_mul_le_sq_of_isRestrictedCancellative {p x : L}
    (hp : IsRestrictedCancellative p) (hle : x * p ≤ p ^ 2) (hne : p ^ 2 ≠ ⊥) : x ≤ p := by
  rw [sq] at hle hne
  rw [mul_comm x p] at hle
  exact le_of_mul_le_of_isRestrictedCancellative hp hle hne

end RestrictedCancellation

/-! ### Primary Decomposition, Nakayama's Lemma, and Krull's Intersection Theorem -/

section PrimaryDefs

variable {L : Type*} [CommMonoid L] [CompleteLattice L]

/-- An element `q` of a multiplicative lattice is *primary* if `q < ⊤` and whenever `x * y ≤ q`,
either `x ≤ q` or `y ≤ radical q`. -/
def IsPrimaryElement (q : L) : Prop :=
  IsProper q ∧ ∀ x y : L, x * y ≤ q → x ≤ q ∨ y ≤ radical q

/-- Unfolding equation for `MultiplicativeLattice.IsPrimaryElement`. -/
lemma isPrimaryElement_def (q : L) :
    IsPrimaryElement q = (IsProper q ∧ ∀ x y : L, x * y ≤ q → x ≤ q ∨ y ≤ radical q) := rfl

@[simp, grind =]
lemma isPrimaryElement_iff {q : L} :
    IsPrimaryElement q ↔ q < ⊤ ∧ ∀ x y : L, x * y ≤ q → x ≤ q ∨ y ≤ radical q := Iff.rfl

/-- Every prime element in a compactly generated multiplicative lattice is primary. -/
lemma IsPrime.isPrimaryElement [IsCompactlyGenerated L] {p : L} (hp : IsPrime p) :
    IsPrimaryElement p :=
  ⟨hp.1, fun x y hxy ↦ (hp.2 x y hxy).imp id fun hy ↦ hy.trans (le_radical p)⟩

/-- Indexing shift for power intersections in an integral multiplicative lattice:
`⨅ n : ℕ, a ^ (n + 1) = ⨅ n : ℕ, a ^ n`. -/
lemma iInf_pow_succ_eq_iInf_pow [IsIntegral L] (a : L) :
    (⨅ n : ℕ, a ^ (n + 1)) = ⨅ n : ℕ, a ^ n := by
  apply le_antisymm
  · refine le_iInf fun n ↦ ?_
    cases n with
    | zero => simp
    | succ k => exact iInf_le (fun m ↦ a ^ (m + 1)) k
  · exact le_iInf fun n ↦ iInf_le (fun m ↦ a ^ m) (n + 1)

end PrimaryDefs

section PrimaryAndKrull

variable {L : Type*} [CommMonoid L] [CompleteLattice L] [IsQuantale L] [IsIntegral L]

/-- For any two elements `a, b : L` and exponents `m, n : ℕ`,
`(a ⊔ b) ^ (m + n) ≤ a ^ m ⊔ b ^ n` in a commutative integral quantale. -/
lemma sup_pow_add_le_pow_sup_pow (a b : L) : ∀ m n : ℕ, (a ⊔ b) ^ (m + n) ≤ a ^ m ⊔ b ^ n := by
  intro m n
  induction hd : m + n generalizing m n with
  | zero =>
    obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp hd
    simp
  | succ k ih =>
    cases m with
    | zero =>
      simp
    | succ m' =>
      cases n with
      | zero =>
        simp
      | succ n' =>
        have hk1 : m' + (n' + 1) = k := by omega
        have hk2 : (m' + 1) + n' = k := by omega
        have ih1 : (a ⊔ b) ^ k ≤ a ^ m' ⊔ b ^ (n' + 1) := ih m' (n' + 1) hk1
        have ih2 : (a ⊔ b) ^ k ≤ a ^ (m' + 1) ⊔ b ^ n' := ih (m' + 1) n' hk2
        calc (a ⊔ b) ^ (k + 1)
            = (a ⊔ b) * (a ⊔ b) ^ k := pow_succ' (a ⊔ b) k
          _ = a * (a ⊔ b) ^ k ⊔ b * (a ⊔ b) ^ k := Quantale.sup_mul_distrib
          _ ≤ a * (a ^ m' ⊔ b ^ (n' + 1)) ⊔ b * (a ^ (m' + 1) ⊔ b ^ n') :=
            sup_le_sup (mul_le_mul_left' ih1 a) (mul_le_mul_left' ih2 b)
          _ = (a * a ^ m' ⊔ a * b ^ (n' + 1)) ⊔ (b * a ^ (m' + 1) ⊔ b * b ^ n') := by
            rw [Quantale.mul_sup_distrib, Quantale.mul_sup_distrib]
          _ = (a ^ (m' + 1) ⊔ a * b ^ (n' + 1)) ⊔ (b * a ^ (m' + 1) ⊔ b ^ (n' + 1)) := by
            rw [← pow_succ', ← pow_succ']
          _ ≤ (a ^ (m' + 1) ⊔ b ^ (n' + 1)) ⊔ (a ^ (m' + 1) ⊔ b ^ (n' + 1)) :=
            sup_le_sup (sup_le_sup le_rfl (mul_le_right _ _))
              (sup_le_sup (mul_le_right _ _) le_rfl)
          _ = a ^ (m' + 1) ⊔ b ^ (n' + 1) := sup_idem _

/-- If every element in a finite family `f : ι → L` over `s : Finset ι` has a positive power below
`q`, then the finite join `s.sup f` also has a positive power below `q`. -/
lemma exists_pow_finset_sup_le {ι : Type*} (s : Finset ι) {f : ι → L} {q : L}
    (h : ∀ i ∈ s, ∃ n : ℕ, 0 < n ∧ (f i) ^ n ≤ q) :
    ∃ N : ℕ, 0 < N ∧ (s.sup f) ^ N ≤ q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, Nat.one_pos, ?_⟩
    simp
  | insert i s hi ih =>
    obtain ⟨m, hm, hfi⟩ := h i (Finset.mem_insert_self i s)
    obtain ⟨n, hn, hfs⟩ := ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)
    refine ⟨m + n, Nat.add_pos_left hm n, ?_⟩
    rw [Finset.sup_insert]
    exact (sup_pow_add_le_pow_sup_pow (f i) (s.sup f) m n).trans (sup_le hfi hfs)

/-- For any compact element `c`, `c ≤ radical q` holds if and only if `c ^ n ≤ q` for some `n > 0`.
-/
theorem isCompactElement_le_radical_iff {c q : L} (hc : IsCompactElement c) :
    c ≤ radical q ↔ ∃ n : ℕ, 0 < n ∧ c ^ n ≤ q := by
  constructor
  · intro hcr
    rw [radical_def] at hcr
    obtain ⟨s, hs, hcs⟩ :=
      (isCompactElement_iff_exists_le_sSup_of_le_sSup c).mp hc _ hcr
    have hs' : ∀ x ∈ s, ∃ n : ℕ, 0 < n ∧ x ^ n ≤ q := fun x hx ↦ (hs hx).2
    obtain ⟨N, hN, hpow⟩ := exists_pow_finset_sup_le s hs'
    exact ⟨N, hN, (pow_mono hcs N).trans hpow⟩
  · rintro ⟨n, hn, hpow⟩
    exact le_sSup ⟨hc, n, hn, hpow⟩

/-- Under `WellFoundedGT L`, `y ≤ radical q` holds if and only if `y ^ n ≤ q` for some `n > 0`. -/
theorem le_radical_iff_exists_pow_le [WellFoundedGT L] {y q : L} :
    y ≤ radical q ↔ ∃ n : ℕ, 0 < n ∧ y ^ n ≤ q :=
  isCompactElement_le_radical_iff (IsCompactElement.of_wellFoundedGT y)

/-- Core Dilworth lemma: in a modular lattice with `WellFoundedGT`, if `q` is inf-irreducible,
`e` is meet-principal, `x * e ≤ q`, and `¬ x ≤ q`, then `e ^ N ≤ q` for some `N > 0`. -/
lemma exists_pow_le_of_infIrred_of_isMeetPrincipal [IsModularLattice L] [WellFoundedGT L]
    {q x e : L} (hq : InfIrred q) (he : IsMeetPrincipal e) (hxe : x * e ≤ q) (hnx : ¬ x ≤ q) :
    ∃ N : ℕ, 0 < N ∧ e ^ N ≤ q := by
  let seq : ℕ →o L :=
    ⟨fun k ↦ residual q (e ^ (k + 1)), fun k₁ k₂ hk ↦
      residual_mono_anti le_rfl (pow_anti e (Nat.add_le_add_right hk 1))⟩
  obtain ⟨k, hk⟩ := WellFoundedGT.monotone_chain_condition seq
  let N := k + 1
  have hN : 0 < N := Nat.succ_pos k
  let f := e ^ N
  have hf_mp : IsMeetPrincipal f := he.pow N
  have hstab : residual q (f * f) = residual q f := by
    have h2N : k ≤ k + N := Nat.le_add_right k N
    have heq : seq k = seq (k + N) := hk (k + N) h2N
    change residual q f = residual q (e ^ (k + N + 1)) at heq
    have hexp : k + N + 1 = N + N := by omega
    rw [hexp, pow_add] at heq
    exact heq.symm
  have hq_le_res : q ≤ residual q f := le_residual_iff.mpr (mul_le_left q f)
  have hx_le_res : x ≤ residual q f := by
    rw [le_residual_iff]
    have hfe : f ≤ e := pow_le_self e hN
    exact (mul_le_mul_left' hfe x).trans hxe
  have hinf : (q ⊔ f) ⊓ residual q f = q := by
    rw [sup_inf_assoc_of_le f hq_le_res, inf_comm f (residual q f),
      hf_mp.inf_eq_residual_mul (residual q f), residual_residual, hstab]
    exact sup_eq_left.mpr (residual_mul_le q f)
  rcases hq.2 hinf with hqf | hres
  · exact ⟨N, hN, le_sup_right.trans hqf.le⟩
  · exact absurd (hx_le_res.trans hres.le) hnx

/-- Dilworth's theorem on irreducible elements: in a Noether lattice, every inf-irreducible element
is primary. -/
theorem IsPrimaryElement.of_infIrred [IsNoetherLattice L] {q : L} (hq : InfIrred q) :
    IsPrimaryElement q := by
  have hproper : IsProper q := by
    rw [isProper_iff, lt_top_iff_ne_top]
    rintro rfl
    exact hq.not_isMax isMax_top
  refine ⟨hproper, fun x y hxy ↦ ?_⟩
  by_cases hx : x ≤ q
  · exact Or.inl hx
  · right
    rw [le_radical_iff_exists_pow_le]
    obtain ⟨s, hs_prin, hs_sup⟩ := exists_finset_isPrincipalElement_sup_eq y
    have hpow_each : ∀ e ∈ s, ∃ n : ℕ, 0 < n ∧ e ^ n ≤ q := by
      intro e he
      have hxe : x * e ≤ q := by
        have hey : e ≤ y := hs_sup ▸ Finset.le_sup (f := id) he
        exact (mul_le_mul_left' hey x).trans hxy
      exact exists_pow_le_of_infIrred_of_isMeetPrincipal hq (hs_prin e he).1 hxe hx
    obtain ⟨M, hM, hsup_pow⟩ := exists_pow_finset_sup_le s hpow_each
    exact ⟨M, hM, hs_sup ▸ hsup_pow⟩

/-- Primary decomposition theorem in a Noether lattice (Dilworth 1962): every element of a Noether
lattice is the infimum of a finite family of primary elements. -/
theorem exists_finset_isPrimaryElement_inf_eq [IsNoetherLattice L] (a : L) :
    ∃ s : Finset L, (∀ q ∈ s, IsPrimaryElement q) ∧ s.inf id = a := by
  obtain ⟨s, hs_inf, hs_irred⟩ := exists_infIrred_decomposition a
  exact ⟨s, fun q hq ↦ IsPrimaryElement.of_infIrred (hs_irred hq), hs_inf⟩

/-- Element-free determinant trick (Nakayama residual identity) in a principally generated lattice
with `WellFoundedGT`: if `d ≤ b ⊔ a * d`, then `residual b d ⊔ a = ⊤`. -/
theorem residual_sup_eq_top_of_le_sup_mul [IsPrincipallyGenerated L] [WellFoundedGT L]
    {a b d : L} (hd : d ≤ b ⊔ a * d) : residual b d ⊔ a = ⊤ := by
  classical
  obtain ⟨s, hs_prin, hs_sup⟩ := exists_finset_isPrincipalElement_sup_eq d
  suffices hstep : ∀ t : Finset L, (∀ e ∈ t, IsPrincipalElement e) → t.sup id ≤ d →
      ∀ u : L, a ⊔ u = ⊤ → u * d ≤ b ⊔ a * t.sup id → residual b d ⊔ a = ⊤ by
    exact hstep s hs_prin hs_sup.le ⊤ (by simp) (by simpa [top_mul, hs_sup] using hd)
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro _ _ u hu hud
    simp only [Finset.sup_empty, Quantale.mul_bot, sup_bot_eq] at hud
    have hle : u ≤ residual b d := le_residual_iff.mpr hud
    apply top_unique
    calc (⊤ : L) = a ⊔ u := hu.symm
      _ ≤ a ⊔ residual b d := sup_le_sup_left hle a
      _ = residual b d ⊔ a := sup_comm _ _
  | insert e t' het ih =>
    intro ht_prin htle u hu hud
    have he_jp : IsJoinPrincipal e := (ht_prin e (Finset.mem_insert_self e t')).2
    let d' := t'.sup id
    have htsup : (insert e t').sup id = e ⊔ d' := Finset.sup_insert
    have he_d : e ≤ d := (le_sup_left.trans_eq htsup.symm).trans htle
    have hd'_d : d' ≤ d := (le_sup_right.trans_eq htsup.symm).trans htle
    let r := residual (b ⊔ a * d') e
    have hue : u * e ≤ a * e ⊔ (b ⊔ a * d') := by
      calc u * e ≤ u * d := mul_le_mul_left' he_d u
        _ ≤ b ⊔ a * (e ⊔ d') := htsup ▸ hud
        _ = b ⊔ (a * e ⊔ a * d') := by rw [Quantale.mul_sup_distrib]
        _ = a * e ⊔ (b ⊔ a * d') := by ac_rfl
    have hu_le : u ≤ r ⊔ a := by
      have h1 : u ≤ residual (a * e ⊔ (b ⊔ a * d')) e := le_residual_iff.mpr hue
      rwa [he_jp a (b ⊔ a * d')] at h1
    have har : a ⊔ r = ⊤ := by
      apply top_unique
      calc (⊤ : L) = a ⊔ u := hu.symm
        _ ≤ a ⊔ (r ⊔ a) := sup_le_sup_left hu_le a
        _ = a ⊔ r := by ac_rfl
    have haur : a ⊔ u * r = ⊤ := sup_mul_eq_top hu har
    have hur_d : (u * r) * d ≤ b ⊔ a * d' := by
      calc (u * r) * d = r * (u * d) := by rw [mul_comm u r, mul_assoc]
        _ ≤ r * (b ⊔ a * (e ⊔ d')) := mul_le_mul_left' (htsup ▸ hud) r
        _ = r * b ⊔ r * (a * e ⊔ a * d') := by
          rw [Quantale.mul_sup_distrib, Quantale.mul_sup_distrib]
        _ = r * b ⊔ (a * (r * e) ⊔ r * (a * d')) := by
          rw [Quantale.mul_sup_distrib]
          congr 2
          rw [← mul_assoc, mul_comm r a, mul_assoc]
        _ ≤ b ⊔ (a * (b ⊔ a * d') ⊔ a * d') :=
          sup_le_sup (mul_le_right r b)
            (sup_le_sup (mul_le_mul_left' (residual_mul_le (b ⊔ a * d') e) a)
              (mul_le_right r (a * d')))
        _ = b ⊔ ((a * b ⊔ a * (a * d')) ⊔ a * d') := by rw [Quantale.mul_sup_distrib]
        _ ≤ b ⊔ ((b ⊔ a * d') ⊔ a * d') :=
          sup_le_sup_left (sup_le_sup_right (sup_le_sup (mul_le_right a b)
            (mul_le_right a (a * d'))) _) b
        _ = b ⊔ a * d' := by ac_rfl
    exact ih (fun x hx ↦ ht_prin x (Finset.mem_insert_of_mem hx)) hd'_d (u * r) haur hur_d

/-- Annihilator specialization of the Nakayama residual identity: if `d ≤ a * d` in a principally
generated lattice with `WellFoundedGT`, then `ann d ⊔ a = ⊤`. -/
theorem ann_sup_eq_top_of_le_mul [IsPrincipallyGenerated L] [WellFoundedGT L]
    {a d : L} (hd : d ≤ a * d) : ann d ⊔ a = ⊤ := by
  simpa [ann_eq_residual] using
    residual_sup_eq_top_of_le_sup_mul (b := ⊥) (by simpa using hd)

/-- Nakayama's lemma (relative form) in a principally generated lattice with `WellFoundedGT`:
if `a ≤ jacobsonRadical L` and `d ≤ b ⊔ a * d`, then `d ≤ b`. -/
theorem le_of_le_jacobsonRadical_of_le_sup_mul [IsPrincipallyGenerated L] [WellFoundedGT L]
    {a b d : L} (ha : a ≤ jacobsonRadical L) (hd : d ≤ b ⊔ a * d) : d ≤ b := by
  have htop_c : IsCompactElement (⊤ : L) := IsCompactElement.of_wellFoundedGT ⊤
  have hres : residual b d ⊔ a = ⊤ := residual_sup_eq_top_of_le_sup_mul hd
  rw [← residual_eq_top_iff]
  by_contra hne
  obtain ⟨m, hm, hrm⟩ := exists_isMaximal_le htop_c (lt_top_iff_ne_top.mpr hne)
  have ham : a ≤ m := ha.trans (sInf_le hm)
  have htop_le : (⊤ : L) ≤ m := hres.symm.le.trans (sup_le hrm ham)
  exact hm.1.not_ge htop_le

/-- Nakayama's lemma in a principally generated lattice with `WellFoundedGT`:
if `a ≤ jacobsonRadical L` and `d ≤ a * d`, then `d = ⊥`. -/
theorem eq_bot_of_le_jacobsonRadical_of_le_mul [IsPrincipallyGenerated L] [WellFoundedGT L]
    {a d : L} (ha : a ≤ jacobsonRadical L) (hd : d ≤ a * d) : d = ⊥ :=
  le_bot_iff.mp (le_of_le_jacobsonRadical_of_le_sup_mul ha (by simpa using hd))

/-- Relative Krull intersection fixed-point identity in a Noether lattice: for all `a, b : L`,
`b ⊔ a * (⨅ n : ℕ, (b ⊔ a ^ n)) = ⨅ n : ℕ, (b ⊔ a ^ n)`. -/
theorem sup_mul_iInf_sup_pow_eq [IsNoetherLattice L] (a b : L) :
    b ⊔ a * (⨅ n : ℕ, (b ⊔ a ^ n)) = ⨅ n : ℕ, (b ⊔ a ^ n) := by
  let d := ⨅ n : ℕ, (b ⊔ a ^ n)
  apply le_antisymm
  · refine le_iInf fun n ↦ ?_
    cases n with
    | zero => simp
    | succ k =>
      calc b ⊔ a * d ≤ b ⊔ a * (b ⊔ a ^ k) :=
          sup_le_sup_left (mul_le_mul_left' (iInf_le (fun m ↦ b ⊔ a ^ m) k) a) b
        _ = b ⊔ (a * b ⊔ a * a ^ k) := by rw [Quantale.mul_sup_distrib]
        _ ≤ b ⊔ (b ⊔ a ^ (k + 1)) :=
          sup_le_sup_left (sup_le_sup (mul_le_right a b) (by rw [pow_succ'])) b
        _ = b ⊔ a ^ (k + 1) := by ac_rfl
  · obtain ⟨s, hs_prim, hs_inf⟩ := exists_finset_isPrimaryElement_inf_eq (b ⊔ a * d)
    rw [← hs_inf]
    refine Finset.le_inf fun q hq ↦ ?_
    have hle_q : b ⊔ a * d ≤ q := hs_inf ▸ Finset.inf_le (f := id) hq
    have hb_q : b ≤ q := le_sup_left.trans hle_q
    have had_q : d * a ≤ q := by
      rw [mul_comm]
      exact le_sup_right.trans hle_q
    rcases (hs_prim q hq).2 d a had_q with hd_q | ha_rad
    · exact hd_q
    · obtain ⟨N, _, haN⟩ := le_radical_iff_exists_pow_le.mp ha_rad
      exact (iInf_le (fun m ↦ b ⊔ a ^ m) N).trans (sup_le hb_q haN)

/-- Krull intersection fixed-point identity in a Noether lattice: for every `a : L`,
`a * (⨅ n : ℕ, a ^ n) = ⨅ n : ℕ, a ^ n`. -/
theorem mul_iInf_pow_eq_iInf_pow [IsNoetherLattice L] (a : L) :
    a * (⨅ n : ℕ, a ^ n) = ⨅ n : ℕ, a ^ n := by
  simpa using sup_mul_iInf_sup_pow_eq a ⊥

/-- Relative Krull intersection theorem in a Noether lattice: if `a ≤ jacobsonRadical L`, then
`⨅ n : ℕ, (b ⊔ a ^ n) = b` for every `b : L`. -/
theorem iInf_sup_pow_eq_of_le_jacobsonRadical [IsNoetherLattice L] {a : L}
    (ha : a ≤ jacobsonRadical L) (b : L) :
    (⨅ n : ℕ, (b ⊔ a ^ n)) = b := by
  apply le_antisymm
  · exact le_of_le_jacobsonRadical_of_le_sup_mul ha (sup_mul_iInf_sup_pow_eq a b).symm.le
  · exact le_iInf fun _ ↦ le_sup_left

/-- Krull's intersection theorem for the Jacobson radical in a Noether lattice:
if `a ≤ jacobsonRadical L`, then `⨅ n : ℕ, a ^ n = ⊥`. -/
theorem iInf_pow_eq_bot_of_le_jacobsonRadical [IsNoetherLattice L] {a : L}
    (ha : a ≤ jacobsonRadical L) : (⨅ n : ℕ, a ^ n) = ⊥ := by
  simpa using iInf_sup_pow_eq_of_le_jacobsonRadical ha ⊥

/-- Positive-exponent form of Krull's intersection theorem for `a ≤ jacobsonRadical L`. -/
theorem iInf_pow_succ_eq_bot_of_le_jacobsonRadical [IsNoetherLattice L] {a : L}
    (ha : a ≤ jacobsonRadical L) : (⨅ n : ℕ, a ^ (n + 1)) = ⊥ := by
  rw [iInf_pow_succ_eq_iInf_pow]
  exact iInf_pow_eq_bot_of_le_jacobsonRadical ha

/-- Dilworth's Krull intersection theorem in a local Noether lattice:
for every proper element `a < ⊤` of a local Noether lattice `L`, `⨅ n : ℕ, a ^ n = ⊥`. -/
theorem iInf_pow_eq_bot_of_isLocalNoetherLattice (hL : IsLocalNoetherLattice L) {a : L}
    (ha : IsProper a) : (⨅ n : ℕ, a ^ n) = ⊥ := by
  have _ : IsNoetherLattice L := hL.1
  have htop : IsCompactElement (⊤ : L) := IsCompactElement.of_wellFoundedGT ⊤
  exact iInf_pow_eq_bot_of_le_jacobsonRadical
    (le_jacobsonRadical_of_isProper_of_isQuasiLocal htop hL.2 ha)

/-- Positive-exponent form of Krull's intersection theorem in a local Noether lattice. -/
theorem iInf_pow_succ_eq_bot_of_isLocalNoetherLattice (hL : IsLocalNoetherLattice L) {a : L}
    (ha : IsProper a) : (⨅ n : ℕ, a ^ (n + 1)) = ⊥ := by
  have _ : IsNoetherLattice L := hL.1
  rw [iInf_pow_succ_eq_iInf_pow]
  exact iInf_pow_eq_bot_of_isLocalNoetherLattice hL ha

/-- Krull's intersection theorem in a Noetherian domain lattice: in any Noether lattice `L` that is
a domain (`IsDomain L`), `⨅ n : ℕ, a ^ n = ⊥` holds for every proper element `a < ⊤`. -/
theorem iInf_pow_eq_bot_of_isDomain [IsNoetherLattice L] (hdom : IsDomain L) {a : L}
    (ha : IsProper a) : (⨅ n : ℕ, a ^ n) = ⊥ := by
  let d := ⨅ n : ℕ, a ^ n
  have hmul : d ≤ a * d := (mul_iInf_pow_eq_iInf_pow a).symm.le
  have htop : ann d ⊔ a = ⊤ := ann_sup_eq_top_of_le_mul hmul
  by_contra hne
  have hann : ann d = ⊥ := hdom.ann_eq_bot hne
  rw [hann, bot_sup_eq] at htop
  exact ha.ne htop

end PrimaryAndKrull

end MultiplicativeLattice

/-! ### Canonical Multiplicative-Lattice and Noether-Lattice Structure on `Ideal R` -/

namespace Ideal

section CommRingIdeals

variable {R : Type*} [CommRing R]

/-- The quantale `Ideal R` of ideals of a commutative ring is integral (`1 = ⊤`). -/
instance instIsIntegral : MultiplicativeLattice.IsIntegral (Ideal R) :=
  ⟨Ideal.one_eq_top⟩

/-- The lattice `Ideal R` of ideals of any commutative ring is a compactly generated multiplicative
lattice, with compact elements coinciding with finitely generated ideals. -/
instance instIsCompactlyGeneratedMul : MultiplicativeLattice.IsCompactlyGeneratedMul (Ideal R) where
  isCompactElement_top := Ideal.isCompactElement_top
  isCompactElement_mul a b ha hb := by
    have hfg : (a * b).FG :=
      Ideal.FG.mul ((Submodule.fg_iff_compact a).mpr ha) ((Submodule.fg_iff_compact b).mpr hb)
    exact (Submodule.fg_iff_compact (a * b)).mp hfg

/-- In `Ideal R`, the multiplicative-lattice residual `MultiplicativeLattice.residual I J` coincides
with the colon ideal `I.colon J`. -/
@[simp, grind =]
theorem residual_eq_colon (I J : Ideal R) :
    MultiplicativeLattice.residual I J = I.colon (J : Set R) := by
  apply le_antisymm
  · rw [MultiplicativeLattice.residual_def]
    refine sSup_le fun K hK x hx ↦ Submodule.mem_colon.mpr fun y hy ↦ ?_
    exact hK (Ideal.mul_mem_mul hx hy)
  · rw [MultiplicativeLattice.le_residual_iff, Ideal.mul_le]
    intro x hx y hy
    exact Submodule.mem_colon.mp hx y hy

/-- In `Ideal R`, the multiplicative-lattice annihilator `MultiplicativeLattice.ann I` coincides
with the submodule annihilator `I.annihilator`. -/
@[simp, grind =]
theorem ann_eq_annihilator (I : Ideal R) :
    MultiplicativeLattice.ann I = I.annihilator := by
  rw [MultiplicativeLattice.ann_eq_residual, residual_eq_colon, Submodule.bot_colon]

/-- In `Ideal R`, the multiplicative-lattice radical `MultiplicativeLattice.radical I` coincides
with the ring-theoretic ideal radical `I.radical`. -/
@[simp, grind =]
theorem multiplicativeLatticeRadical_eq_radical (I : Ideal R) :
    MultiplicativeLattice.radical I = I.radical := by
  apply le_antisymm
  · rw [MultiplicativeLattice.radical_def]
    refine sSup_le ?_
    rintro K ⟨_, n, _, hpow⟩ x hx
    exact ⟨n, hpow (Ideal.pow_mem_pow hx n)⟩
  · intro x hx
    obtain ⟨n, hxn⟩ := hx
    cases n with
    | zero =>
      rw [pow_zero] at hxn
      have htop : I = ⊤ := (Ideal.eq_top_iff_one I).mpr hxn
      rw [htop]
      have htop_rad : MultiplicativeLattice.radical (⊤ : Ideal R) = ⊤ :=
        top_unique (MultiplicativeLattice.le_radical ⊤)
      rw [htop_rad]
      exact Submodule.mem_top
    | succ k =>
      have hc : IsCompactElement (Ideal.span ({x} : Set R)) :=
        Submodule.singleton_span_isCompactElement x
      have hpow : Ideal.span ({x} : Set R) ^ (k + 1) ≤ I := by
        rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]
        exact hxn
      have hle : Ideal.span ({x} : Set R) ≤ MultiplicativeLattice.radical I :=
        le_sSup ⟨hc, k + 1, Nat.succ_pos k, hpow⟩
      exact hle (Ideal.mem_span_singleton_self x)

/-- Every principal ideal `Ideal.span {r}` in `Ideal R` is meet-principal. -/
theorem isMeetPrincipal_span_singleton (r : R) :
    MultiplicativeLattice.IsMeetPrincipal (Ideal.span ({r} : Set R)) := by
  intro I J
  rw [residual_eq_colon]
  apply le_antisymm
  · intro x ⟨hxI, hxJr⟩
    obtain ⟨j, hjJ, rfl⟩ := Ideal.mem_mul_span_singleton.mp hxJr
    have hj_col : j ∈ I.colon (Ideal.span ({r} : Set R) : Set R) := by
      rw [Ideal.colon_span, Submodule.mem_colon_singleton, smul_eq_mul]
      exact hxI
    exact Ideal.mul_mem_mul ⟨hj_col, hjJ⟩ (Ideal.mem_span_singleton_self r)
  · exact le_inf
      ((MultiplicativeLattice.mul_le_mul_right' inf_le_left _).trans
        (by rw [← residual_eq_colon]; exact MultiplicativeLattice.residual_mul_le I _))
      (MultiplicativeLattice.mul_le_mul_right' inf_le_right _)

/-- Every principal ideal `Ideal.span {r}` in `Ideal R` is join-principal. -/
theorem isJoinPrincipal_span_singleton (r : R) :
    MultiplicativeLattice.IsJoinPrincipal (Ideal.span ({r} : Set R)) := by
  intro I J
  rw [residual_eq_colon, residual_eq_colon]
  apply le_antisymm
  · intro x hx
    rw [Ideal.colon_span, Submodule.mem_colon_singleton, smul_eq_mul] at hx
    rw [Submodule.mem_sup] at hx
    obtain ⟨u, hu, j, hj, huj⟩ := hx
    obtain ⟨i, hi, rfl⟩ := Ideal.mem_mul_span_singleton.mp hu
    have hsub : x - i ∈ J.colon (Ideal.span ({r} : Set R) : Set R) := by
      rw [Ideal.colon_span, Submodule.mem_colon_singleton, smul_eq_mul, sub_mul]
      have heq : x * r - i * r = j := by
        rw [← huj]
        ring
      rwa [heq]
    have hsum : (x - i) + i = x := sub_add_cancel x i
    exact hsum ▸ Submodule.add_mem_sup hsub hi
  · rw [← residual_eq_colon, ← residual_eq_colon]
    refine sup_le (MultiplicativeLattice.residual_mono_anti le_sup_right le_rfl) ?_
    exact MultiplicativeLattice.le_residual_iff.mpr le_sup_left

/-- Every principal ideal `Ideal.span {r}` in `Ideal R` is a Dilworth principal element. -/
theorem isPrincipalElement_span_singleton (r : R) :
    MultiplicativeLattice.IsPrincipalElement (Ideal.span ({r} : Set R)) :=
  ⟨isMeetPrincipal_span_singleton r, isJoinPrincipal_span_singleton r⟩

/-- For any commutative ring `R`, the multiplicative lattice `Ideal R` is principally generated. -/
instance instIsPrincipallyGenerated :
    MultiplicativeLattice.IsPrincipallyGenerated (Ideal R) where
  eq_sSup_isPrincipalElement I := by
    apply le_antisymm
    · intro x hx
      have hmem : Ideal.span ({x} : Set R) ∈
          {K : Ideal R | MultiplicativeLattice.IsPrincipalElement K ∧ K ≤ I} :=
        ⟨isPrincipalElement_span_singleton x, (Ideal.span_singleton_le_iff_mem I).mpr hx⟩
      exact le_sSup hmem (Ideal.mem_span_singleton_self x)
    · exact sSup_le fun _ hK ↦ hK.2

/-- For any Noetherian commutative ring `R`, `Ideal R` is a Dilworth Noether lattice. -/
instance instIsNoetherLattice [IsNoetherianRing R] :
    MultiplicativeLattice.IsNoetherLattice (Ideal R) where
  wellFoundedGT := inferInstance

/-- In `Ideal R`, `MultiplicativeLattice.IsMaximal` agrees with `Ideal.IsMaximal`. -/
theorem multiplicativeLatticeIsMaximal_iff (I : Ideal R) :
    MultiplicativeLattice.IsMaximal I ↔ I.IsMaximal := by
  rw [MultiplicativeLattice.isMaximal_iff_isCoatom, Ideal.isMaximal_def]

/-- In `Ideal R`, `MultiplicativeLattice.IsPrime` agrees with `Ideal.IsPrime`. -/
theorem multiplicativeLatticeIsPrime_iff (P : Ideal R) :
    MultiplicativeLattice.IsPrime P ↔ P.IsPrime := by
  constructor
  · rintro ⟨hproper, hmul⟩
    refine ⟨hproper.ne, fun {x y} hxy ↦ ?_⟩
    have hle : Ideal.span ({x} : Set R) * Ideal.span ({y} : Set R) ≤ P := by
      rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem]
      exact hxy
    rcases hmul _ _ hle with hx | hy
    · exact Or.inl ((Ideal.span_singleton_le_iff_mem P).mp hx)
    · exact Or.inr ((Ideal.span_singleton_le_iff_mem P).mp hy)
  · intro hP
    refine ⟨lt_top_iff_ne_top.mpr hP.ne_top, fun I J hIJ ↦ ?_⟩
    by_contra hnot
    push Not at hnot
    obtain ⟨x, hxI, hxP⟩ : ∃ x ∈ I, x ∉ P := Set.not_subset.mp hnot.1
    obtain ⟨y, hyJ, hyP⟩ : ∃ y ∈ J, y ∉ P := Set.not_subset.mp hnot.2
    have hxy : x * y ∈ P := hIJ (Ideal.mul_mem_mul hxI hyJ)
    exact (hP.mem_or_mem hxy).elim hxP hyP

/-- In `Ideal R`, `MultiplicativeLattice.IsPrimaryElement` agrees with `Ideal.IsPrimary`. -/
theorem multiplicativeLatticeIsPrimaryElement_iff (Q : Ideal R) :
    MultiplicativeLattice.IsPrimaryElement Q ↔ Q.IsPrimary := by
  rw [MultiplicativeLattice.isPrimaryElement_iff, Ideal.isPrimary_iff, lt_top_iff_ne_top]
  refine and_congr_right fun _ ↦ ⟨fun h x y hxy ↦ ?_, fun h I J hIJ ↦ ?_⟩
  · have hle : Ideal.span ({x} : Set R) * Ideal.span ({y} : Set R) ≤ Q := by
      rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem]
      exact hxy
    rcases h _ _ hle with hx | hy
    · exact Or.inl ((Ideal.span_singleton_le_iff_mem Q).mp hx)
    · rw [multiplicativeLatticeRadical_eq_radical] at hy
      exact Or.inr ((Ideal.span_singleton_le_iff_mem Q.radical).mp hy)
  · rw [multiplicativeLatticeRadical_eq_radical]
    by_contra hnot
    push Not at hnot
    obtain ⟨x, hxI, hxQ⟩ : ∃ x ∈ I, x ∉ Q := Set.not_subset.mp hnot.1
    obtain ⟨y, hyJ, hyR⟩ : ∃ y ∈ J, y ∉ Q.radical := Set.not_subset.mp hnot.2
    exact (h (hIJ (Ideal.mul_mem_mul hxI hyJ))).elim hxQ hyR

/-- For any nontrivial commutative ring `R`, `R` is an integral domain iff `Ideal R` is a
multiplicative-lattice domain. -/
theorem isDomain_iff_multiplicativeLatticeIsDomain [Nontrivial R] :
    IsDomain R ↔ MultiplicativeLattice.IsDomain (Ideal R) := by
  rw [MultiplicativeLattice.isDomain_iff]
  constructor
  · intro hR I J hIJ
    by_contra hnot
    push Not at hnot
    obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnot.1
    obtain ⟨y, hyJ, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnot.2
    have hxy0 : x * y = 0 := by
      have hmem : x * y ∈ (⊥ : Ideal R) := hIJ ▸ Ideal.mul_mem_mul hxI hyJ
      simpa using hmem
    exact mul_ne_zero hx0 hy0 hxy0
  · intro hL
    have hno : NoZeroDivisors R :=
      ⟨fun {x y} hxy ↦ by
        have hmul : Ideal.span ({x} : Set R) * Ideal.span ({y} : Set R) = ⊥ := by
          rw [Ideal.span_singleton_mul_span_singleton, hxy, Ideal.span_singleton_eq_bot]
        rcases hL _ _ hmul with hx | hy
        · exact Or.inl (Ideal.span_singleton_eq_bot.mp hx)
        · exact Or.inr (Ideal.span_singleton_eq_bot.mp hy)⟩
    exact NoZeroDivisors.to_isDomain R

/-- For any local commutative ring `R`, `Ideal R` is quasi-local with unique maximal element
`IsLocalRing.maximalIdeal R`. -/
theorem isQuasiLocalWith_maximalIdeal [IsLocalRing R] :
    MultiplicativeLattice.IsQuasiLocalWith (Ideal R) (IsLocalRing.maximalIdeal R) := by
  refine ⟨(multiplicativeLatticeIsMaximal_iff _).mpr (IsLocalRing.maximalIdeal.isMaximal R), ?_⟩
  intro I hI
  exact IsLocalRing.le_maximalIdeal hI.ne

/-- For any local commutative ring `R`, `Ideal R` is quasi-local. -/
theorem isQuasiLocal_of_isLocalRing [IsLocalRing R] :
    MultiplicativeLattice.IsQuasiLocal (Ideal R) :=
  (isQuasiLocalWith_maximalIdeal (R := R)).isQuasiLocal

/-- For any local Noetherian commutative ring `R`, `Ideal R` is a local Noether lattice. -/
theorem isLocalNoetherLattice_of_isLocalRing [IsNoetherianRing R] [IsLocalRing R] :
    MultiplicativeLattice.IsLocalNoetherLattice (Ideal R) :=
  ⟨inferInstance, isQuasiLocal_of_isLocalRing⟩

end CommRingIdeals

/-! ### Concrete Non-Degenerate Benchmark Witnesses -/

section ConcreteWitnesses

/-- For every `n : ℕ`, `Ideal (ZMod n)` is a Noether lattice. -/
theorem isNoetherLattice_zmod (n : ℕ) :
    MultiplicativeLattice.IsNoetherLattice (Ideal (ZMod n)) := by
  have : IsNoetherianRing (ZMod n) :=
    isNoetherianRing_of_surjective ℤ (ZMod n) (Int.castRingHom (ZMod n)) ZMod.intCast_surjective
  infer_instance

/-- In `Ideal ℤ`, every nonzero principal ideal `Ideal.span {k}` (`k ≠ 0`) satisfies Wells's
restricted cancellation law. -/
lemma isRestrictedCancellative_span_singleton_int {k : ℤ} (hk : k ≠ 0) :
    MultiplicativeLattice.IsRestrictedCancellative (Ideal.span ({k} : Set ℤ)) := by
  intro I J hIJ _
  rw [mul_comm _ I, mul_comm _ J] at hIJ
  exact (Ideal.span_singleton_mul_left_inj hk).mp hIJ

/-- Prime witness `(2) ≤ ℤ` for localization at `(2)`. -/
lemma isPrime_span_two_int : (Ideal.span ({(2 : ℤ)} : Set ℤ)).IsPrime :=
  (Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr Int.prime_two

/-- `Ideal (Localization.AtPrime (Ideal.span {(2 : ℤ)}))` is a non-degenerate local Noetherian
domain multiplicative lattice whose unique maximal ideal is nonzero (hence non-field). -/
theorem isLocalNoetherLattice_localization_span_two :
    let P : Ideal ℤ := Ideal.span ({(2 : ℤ)} : Set ℤ)
    have : P.IsPrime := isPrime_span_two_int
    MultiplicativeLattice.IsLocalNoetherLattice (Ideal (Localization.AtPrime P)) ∧
      MultiplicativeLattice.IsDomain (Ideal (Localization.AtPrime P)) ∧
      IsLocalRing.maximalIdeal (Localization.AtPrime P) ≠ ⊥ := by
  intro P hP
  have hnoeth : IsNoetherianRing (Localization.AtPrime P) :=
    IsLocalization.isNoetherianRing P.primeCompl (Localization.AtPrime P) inferInstance
  have hdomR : IsDomain (Localization.AtPrime P) :=
    IsLocalization.isDomain_of_local_atPrime hP
  refine ⟨isLocalNoetherLattice_of_isLocalRing,
    (isDomain_iff_multiplicativeLatticeIsDomain (R := Localization.AtPrime P)).mp hdomR, ?_⟩
  intro hbot
  have hmem : algebraMap ℤ (Localization.AtPrime P) 2 ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime P) :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P) P 2).mpr
      (Ideal.mem_span_singleton_self 2)
  rw [hbot, Ideal.mem_bot] at hmem
  have hinj : Function.Injective (algebraMap ℤ (Localization.AtPrime P)) :=
    FaithfulSMul.algebraMap_injective ℤ (Localization.AtPrime P)
  exact absurd (hinj (by simpa using hmem :
    algebraMap ℤ (Localization.AtPrime P) 2 = algebraMap ℤ (Localization.AtPrime P) 0))
    (by decide)

end ConcreteWitnesses

end Ideal
