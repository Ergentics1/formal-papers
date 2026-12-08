module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Algebra.Ring.Opposite
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Algebra.Ring.Prod
public import Mathlib.Basic.Finite.Defs
public import Mathlib.RingTheory.Artinian.Defs

import Mathlib.RingTheory.Artinian.Module

/-!
# Strongly $\pi$-Regular Semirings and Rings, Dischinger's Theorem, and Azumaya's Equivalence

This module develops left, right, and two-sided strongly $\pi$-regular semirings and rings
(Kaplansky 1950, Azumaya 1954), together with Dischinger's theorem (1976) proving left-right
symmetry in arbitrary associative unital rings.

## Main declarations

- `IsLeftStronglyPiRegular`, `IsRightStronglyPiRegular`, `IsStronglyPiRegular`: `Prop`-valued
  typeclasses on `Semiring S`, with `_iff` characterizations and `CommSemiring` equivalences.
- `Finite.instIsStronglyPiRegular`, `DivisionRing.instIsStronglyPiRegular`,
  `IsArtinianRing.isLeftStronglyPiRegular`, `not_isLeftStronglyPiRegular_int`,
  `not_isRightStronglyPiRegular_int`, `not_isStronglyPiRegular_int`: instances and `ℤ` witnesses.
- `isLeftStronglyPiRegular_mulOpposite_iff`, `isRightStronglyPiRegular_mulOpposite_iff`,
  `isStronglyPiRegular_mulOpposite_iff`, `MulEquiv.isLeftStronglyPiRegular_iff`,
  `MulEquiv.isRightStronglyPiRegular_iff`, `MulEquiv.isStronglyPiRegular_iff`,
  `isLeftStronglyPiRegular_prod_iff`, `isRightStronglyPiRegular_prod_iff`,
  `isStronglyPiRegular_prod_iff`, `isLeftStronglyPiRegular_pi_iff`,
  `isRightStronglyPiRegular_pi_iff`, `isStronglyPiRegular_pi_iff`: duality, `MulEquiv` invariance,
  and binary/finite product closure.
- `isDedekindFiniteMonoid_of_forall_exists_pow_eq_pow_two_mul`,
  `IsRightStronglyPiRegular.toIsDedekindFiniteMonoid`,
  `IsLeftStronglyPiRegular.toIsDedekindFiniteMonoid`, `corner_unit_mul_eq_one`,
  `eq_mul_sq_of_isIdempotentElem_of_isDedekindFiniteMonoid`: Dedekind finiteness and corner units.
- `forall_exists_pow_eq_pow_two_mul_iff`: Dischinger's theorem (1976) for doubled exponents.
- `commute_pow_mul_pow_succ_of_pow_eq`,
  `isStronglyPiRegular_iff_isLeftStronglyPiRegular_and_isRightStronglyPiRegular`,
  `IsStronglyPiRegular.exists_isIdempotentElem_commute_pow_eq_mul`,
  `isStronglyPiRegular_iff_exists_isIdempotentElem_commute_pow_eq_mul`,
  `isLeftStronglyPiRegular_iff_isRightStronglyPiRegular`, `isStronglyPiRegular_tfae`,
  `IsArtinianRing.isStronglyPiRegular`: Azumaya's theorem (1954), commuting Fitting idempotents
  and corner inverses, ring `List.TFAE`, and two-sided strong $\pi$-regularity of left Artinian
  rings.
-/

public section

section Defs

/-- A semiring `S` is **left strongly $\pi$-regular** (`IsLeftStronglyPiRegular S`) if for every
`a : S` there exist `n ≥ 1` and `b : S` such that `a ^ n = b * a ^ (n + 1)`. -/
class IsLeftStronglyPiRegular (S : Type*) [Semiring S] : Prop where
  /-- Every element admits a positive power stabilizing under left multiplication. -/
  exists_pow_eq_mul_pow_succ : ∀ a : S, ∃ n ≥ 1, ∃ b : S, a ^ n = b * a ^ (n + 1)

/-- A semiring `S` is **right strongly $\pi$-regular** (`IsRightStronglyPiRegular S`) if for every
`a : S` there exist `n ≥ 1` and `b : S` such that `a ^ n = a ^ (n + 1) * b`. -/
class IsRightStronglyPiRegular (S : Type*) [Semiring S] : Prop where
  /-- Every element admits a positive power stabilizing under right multiplication. -/
  exists_pow_eq_pow_succ_mul : ∀ a : S, ∃ n ≥ 1, ∃ b : S, a ^ n = a ^ (n + 1) * b

/-- A semiring `S` is **strongly $\pi$-regular** (`IsStronglyPiRegular S`) if for every `a : S`
there exist `n ≥ 1` and `c : S` commuting with `a` such that `a ^ n = c * a ^ (n + 1)`. -/
class IsStronglyPiRegular (S : Type*) [Semiring S] : Prop where
  /-- Every element admits a positive power stabilizing via a commuting multiplier. -/
  exists_commute_pow_eq_mul_pow_succ :
    ∀ a : S, ∃ n ≥ 1, ∃ c : S, Commute a c ∧ a ^ n = c * a ^ (n + 1)

variable {S : Type*} [Semiring S]

/-- Characterization of `IsLeftStronglyPiRegular` via left power stabilization. -/
theorem isLeftStronglyPiRegular_iff :
    IsLeftStronglyPiRegular S ↔ ∀ a : S, ∃ n ≥ 1, ∃ b : S, a ^ n = b * a ^ (n + 1) :=
  ⟨fun h ↦ h.exists_pow_eq_mul_pow_succ, fun h ↦ ⟨h⟩⟩

/-- Characterization of `IsRightStronglyPiRegular` via right power stabilization. -/
theorem isRightStronglyPiRegular_iff :
    IsRightStronglyPiRegular S ↔ ∀ a : S, ∃ n ≥ 1, ∃ b : S, a ^ n = a ^ (n + 1) * b :=
  ⟨fun h ↦ h.exists_pow_eq_pow_succ_mul, fun h ↦ ⟨h⟩⟩

/-- Characterization of `IsStronglyPiRegular` via commuting power stabilization. -/
theorem isStronglyPiRegular_iff :
    IsStronglyPiRegular S ↔
      ∀ a : S, ∃ n ≥ 1, ∃ c : S, Commute a c ∧ a ^ n = c * a ^ (n + 1) :=
  ⟨fun h ↦ h.exists_commute_pow_eq_mul_pow_succ, fun h ↦ ⟨h⟩⟩

/-- In a strongly $\pi$-regular semiring `S`, every `a : S` admits `n ≥ 1` and `c : S` commuting
with `a` such that `a ^ n = a ^ (n + 1) * c`. -/
theorem IsStronglyPiRegular.exists_commute_pow_eq_pow_succ_mul [IsStronglyPiRegular S] (a : S) :
    ∃ n ≥ 1, ∃ c : S, Commute a c ∧ a ^ n = a ^ (n + 1) * c := by
  obtain ⟨n, hn, c, hac, ha⟩ := IsStronglyPiRegular.exists_commute_pow_eq_mul_pow_succ a
  exact ⟨n, hn, c, hac, ha.trans (hac.pow_left (n + 1)).eq.symm⟩

/-- Symmetric commuting characterization of `IsStronglyPiRegular` with right multiplier. -/
theorem isStronglyPiRegular_iff_exists_commute_pow_eq_pow_succ_mul :
    IsStronglyPiRegular S ↔
      ∀ a : S, ∃ n ≥ 1, ∃ c : S, Commute a c ∧ a ^ n = a ^ (n + 1) * c := by
  refine ⟨fun _ ↦ IsStronglyPiRegular.exists_commute_pow_eq_pow_succ_mul, fun h ↦ ⟨fun a ↦ ?_⟩⟩
  obtain ⟨n, hn, c, hac, ha⟩ := h a
  exact ⟨n, hn, c, hac, ha.trans (hac.pow_left (n + 1)).eq⟩

namespace IsStronglyPiRegular

/-- Every strongly $\pi$-regular semiring is left strongly $\pi$-regular. -/
instance (priority := 100) toIsLeftStronglyPiRegular
    [IsStronglyPiRegular S] : IsLeftStronglyPiRegular S where
  exists_pow_eq_mul_pow_succ a := by
    obtain ⟨n, hn, c, -, ha⟩ := IsStronglyPiRegular.exists_commute_pow_eq_mul_pow_succ a
    exact ⟨n, hn, c, ha⟩

/-- Every strongly $\pi$-regular semiring is right strongly $\pi$-regular. -/
instance (priority := 100) toIsRightStronglyPiRegular
    [IsStronglyPiRegular S] : IsRightStronglyPiRegular S where
  exists_pow_eq_pow_succ_mul a := by
    obtain ⟨n, hn, c, -, ha⟩ := IsStronglyPiRegular.exists_commute_pow_eq_pow_succ_mul a
    exact ⟨n, hn, c, ha⟩

end IsStronglyPiRegular

end Defs

section CommSemiring

/-- Over a commutative semiring, `IsStronglyPiRegular` and `IsLeftStronglyPiRegular` coincide. -/
theorem CommSemiring.isStronglyPiRegular_iff_isLeftStronglyPiRegular
    {S : Type*} [CommSemiring S] :
    IsStronglyPiRegular S ↔ IsLeftStronglyPiRegular S := by
  refine ⟨fun _ ↦ inferInstance, fun h ↦ ⟨fun a ↦ ?_⟩⟩
  obtain ⟨n, hn, b, hb⟩ := h.exists_pow_eq_mul_pow_succ a
  exact ⟨n, hn, b, Commute.all a b, hb⟩

/-- Over a commutative semiring, `IsStronglyPiRegular` and `IsRightStronglyPiRegular` coincide. -/
theorem CommSemiring.isStronglyPiRegular_iff_isRightStronglyPiRegular
    {S : Type*} [CommSemiring S] :
    IsStronglyPiRegular S ↔ IsRightStronglyPiRegular S := by
  rw [isStronglyPiRegular_iff_exists_commute_pow_eq_pow_succ_mul, isRightStronglyPiRegular_iff]
  exact ⟨fun h a ↦ by obtain ⟨n, hn, c, -, hc⟩ := h a; exact ⟨n, hn, c, hc⟩,
    fun h a ↦ by obtain ⟨n, hn, b, hb⟩ := h a; exact ⟨n, hn, b, Commute.all a b, hb⟩⟩

/-- Over a commutative semiring, left and right strong $\pi$-regularity coincide. -/
theorem CommSemiring.isLeftStronglyPiRegular_iff_isRightStronglyPiRegular
    {S : Type*} [CommSemiring S] :
    IsLeftStronglyPiRegular S ↔ IsRightStronglyPiRegular S :=
  CommSemiring.isStronglyPiRegular_iff_isLeftStronglyPiRegular.symm.trans
    CommSemiring.isStronglyPiRegular_iff_isRightStronglyPiRegular

end CommSemiring

section BasicInstances

namespace Subsingleton

/-- Every subsingleton semiring is strongly $\pi$-regular. -/
instance (priority := 100) instIsStronglyPiRegular
    {S : Type*} [Semiring S] [Subsingleton S] : IsStronglyPiRegular S where
  exists_commute_pow_eq_mul_pow_succ _ :=
    ⟨1, le_rfl, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

end Subsingleton

namespace Finite

/-- Every finite semiring is strongly $\pi$-regular by the pigeonhole principle on `a ^ (k + 1)`. -/
instance (priority := 100) instIsStronglyPiRegular
    {S : Type*} [Semiring S] [Finite S] : IsStronglyPiRegular S where
  exists_commute_pow_eq_mul_pow_succ a := by
    obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ ↦ a ^ (k + 1))
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm heq.symm (by omega)
    refine ⟨i + 1, by omega, a ^ (j - i - 1), (Commute.refl a).pow_right _, ?_⟩
    rw [← pow_add, show j - i - 1 + (i + 1 + 1) = j + 1 by omega]
    exact heq

end Finite

namespace DivisionRing

/-- Every division ring is strongly $\pi$-regular at exponent `1` via `0` or `a⁻¹`. -/
instance (priority := 100) instIsStronglyPiRegular
    {D : Type*} [DivisionRing D] : IsStronglyPiRegular D where
  exists_commute_pow_eq_mul_pow_succ a := by
    by_cases ha : a = 0
    · subst ha; exact ⟨1, le_rfl, 0, Commute.zero_right 0, by simp⟩
    · refine ⟨1, le_rfl, a⁻¹, (mul_inv_cancel₀ ha).trans (inv_mul_cancel₀ ha).symm, ?_⟩
      rw [pow_one, sq, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]

end DivisionRing

/-- Every left Artinian ring is left strongly $\pi$-regular by stabilization of the principal left
ideals `R ∙ a ^ (k + 1)`. -/
theorem IsArtinianRing.isLeftStronglyPiRegular {R : Type*} [Ring R] [IsArtinianRing R] :
    IsLeftStronglyPiRegular R where
  exists_pow_eq_mul_pow_succ a := by
    obtain ⟨I, ⟨k, rfl⟩, hmin⟩ := IsArtinian.set_has_minimal
      (Set.range fun k : ℕ ↦ Submodule.span R ({a ^ (k + 1)} : Set R)) ⟨_, 0, rfl⟩
    have hle : Submodule.span R ({a ^ (k + 2)} : Set R) ≤
        Submodule.span R ({a ^ (k + 1)} : Set R) := by
      rw [Submodule.span_singleton_le_iff_mem, show a ^ (k + 2) = a • a ^ (k + 1) by
        rw [smul_eq_mul, ← pow_succ']]
      exact Submodule.smul_mem _ a (Submodule.mem_span_singleton_self _)
    have heq := hle.eq_of_not_lt (hmin _ ⟨k + 1, rfl⟩)
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp
      (heq ▸ Submodule.mem_span_singleton_self (a ^ (k + 1)))
    exact ⟨k + 1, by omega, b, (smul_eq_mul b _ ▸ hb).symm⟩

/-- The ring of integers `ℤ` is not left strongly $\pi$-regular, witnessed at `(2 : ℤ)`. -/
theorem not_isLeftStronglyPiRegular_int : ¬ IsLeftStronglyPiRegular ℤ := by
  intro h
  obtain ⟨n, _, b, hb⟩ := h.exists_pow_eq_mul_pow_succ (2 : ℤ)
  have hpow : (2 : ℤ) ^ n ≠ 0 := pow_ne_zero n (by decide)
  have h1 : (1 : ℤ) = 2 * b := mul_left_cancel₀ hpow <| by
    rw [mul_one]; nth_rw 1 [hb]; rw [pow_succ, mul_left_comm, mul_comm b 2]
  omega

/-- The ring of integers `ℤ` is not right strongly $\pi$-regular, witnessed at `(2 : ℤ)`. -/
theorem not_isRightStronglyPiRegular_int : ¬ IsRightStronglyPiRegular ℤ :=
  fun h ↦ not_isLeftStronglyPiRegular_int
    (CommSemiring.isLeftStronglyPiRegular_iff_isRightStronglyPiRegular.mpr h)

/-- The ring of integers `ℤ` is not strongly $\pi$-regular, witnessed at `(2 : ℤ)`. -/
theorem not_isStronglyPiRegular_int : ¬ IsStronglyPiRegular ℤ :=
  fun _ ↦ not_isLeftStronglyPiRegular_int inferInstance

/-- Non-vacuity witness: there exists a nontrivial ring that is strongly $\pi$-regular. -/
theorem exists_isStronglyPiRegular :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R), IsStronglyPiRegular R :=
  ⟨ℚ, inferInstance, inferInstance, inferInstance⟩

/-- Non-tautology witness: there exists a nontrivial ring that is not left strongly
$\pi$-regular. -/
theorem exists_not_isLeftStronglyPiRegular :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R), ¬ IsLeftStronglyPiRegular R :=
  ⟨ℤ, inferInstance, inferInstance, not_isLeftStronglyPiRegular_int⟩

/-- Non-tautology witness: there exists a nontrivial ring that is not right strongly
$\pi$-regular. -/
theorem exists_not_isRightStronglyPiRegular :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R), ¬ IsRightStronglyPiRegular R :=
  ⟨ℤ, inferInstance, inferInstance, not_isRightStronglyPiRegular_int⟩

/-- Non-tautology witness: there exists a nontrivial ring that is not strongly $\pi$-regular. -/
theorem exists_not_isStronglyPiRegular :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R), ¬ IsStronglyPiRegular R :=
  ⟨ℤ, inferInstance, inferInstance, not_isStronglyPiRegular_int⟩

end BasicInstances

section OppositeEquivProducts

variable {S T : Type*} [Semiring S] [Semiring T]

namespace MulOpposite

/-- If `S` is right strongly $\pi$-regular, then `Sᵐᵒᵖ` is left strongly $\pi$-regular. -/
instance instIsLeftStronglyPiRegular [IsRightStronglyPiRegular S] :
    IsLeftStronglyPiRegular Sᵐᵒᵖ where
  exists_pow_eq_mul_pow_succ a := by
    obtain ⟨n, hn, b, hb⟩ :=
      IsRightStronglyPiRegular.exists_pow_eq_pow_succ_mul (MulOpposite.unop a)
    exact ⟨n, hn, MulOpposite.op b,
      MulOpposite.unop_injective (by simpa [MulOpposite.unop_pow] using hb)⟩

end MulOpposite

/-- If `Sᵐᵒᵖ` is left strongly $\pi$-regular, then `S` is right strongly $\pi$-regular. -/
theorem IsLeftStronglyPiRegular.of_mulOpposite (h : IsLeftStronglyPiRegular Sᵐᵒᵖ) :
    IsRightStronglyPiRegular S where
  exists_pow_eq_pow_succ_mul a := by
    obtain ⟨n, hn, b, hb⟩ := h.exists_pow_eq_mul_pow_succ (MulOpposite.op a)
    exact ⟨n, hn, MulOpposite.unop b,
      by simpa [MulOpposite.unop_pow] using congrArg MulOpposite.unop hb⟩

/-- `Sᵐᵒᵖ` is left strongly $\pi$-regular if and only if `S` is right strongly $\pi$-regular. -/
@[simp]
theorem isLeftStronglyPiRegular_mulOpposite_iff :
    IsLeftStronglyPiRegular Sᵐᵒᵖ ↔ IsRightStronglyPiRegular S :=
  ⟨IsLeftStronglyPiRegular.of_mulOpposite, fun _ ↦ inferInstance⟩

namespace MulOpposite

/-- If `S` is left strongly $\pi$-regular, then `Sᵐᵒᵖ` is right strongly $\pi$-regular. -/
instance instIsRightStronglyPiRegular [IsLeftStronglyPiRegular S] :
    IsRightStronglyPiRegular Sᵐᵒᵖ where
  exists_pow_eq_pow_succ_mul a := by
    obtain ⟨n, hn, b, hb⟩ :=
      IsLeftStronglyPiRegular.exists_pow_eq_mul_pow_succ (MulOpposite.unop a)
    exact ⟨n, hn, MulOpposite.op b,
      MulOpposite.unop_injective (by simpa [MulOpposite.unop_pow] using hb)⟩

end MulOpposite

/-- If `Sᵐᵒᵖ` is right strongly $\pi$-regular, then `S` is left strongly $\pi$-regular. -/
theorem IsRightStronglyPiRegular.of_mulOpposite (h : IsRightStronglyPiRegular Sᵐᵒᵖ) :
    IsLeftStronglyPiRegular S where
  exists_pow_eq_mul_pow_succ a := by
    obtain ⟨n, hn, b, hb⟩ := h.exists_pow_eq_pow_succ_mul (MulOpposite.op a)
    exact ⟨n, hn, MulOpposite.unop b,
      by simpa [MulOpposite.unop_pow] using congrArg MulOpposite.unop hb⟩

/-- `Sᵐᵒᵖ` is right strongly $\pi$-regular if and only if `S` is left strongly $\pi$-regular. -/
@[simp]
theorem isRightStronglyPiRegular_mulOpposite_iff :
    IsRightStronglyPiRegular Sᵐᵒᵖ ↔ IsLeftStronglyPiRegular S :=
  ⟨IsRightStronglyPiRegular.of_mulOpposite, fun _ ↦ inferInstance⟩

namespace MulOpposite

/-- If `S` is strongly $\pi$-regular, then `Sᵐᵒᵖ` is strongly $\pi$-regular. -/
instance instIsStronglyPiRegular [IsStronglyPiRegular S] :
    IsStronglyPiRegular Sᵐᵒᵖ where
  exists_commute_pow_eq_mul_pow_succ a := by
    obtain ⟨m, hm, c, hac, ha⟩ :=
      IsStronglyPiRegular.exists_commute_pow_eq_pow_succ_mul (MulOpposite.unop a)
    exact ⟨m, hm, MulOpposite.op c, MulOpposite.unop_injective hac.eq.symm,
      MulOpposite.unop_injective (by simpa [MulOpposite.unop_pow] using ha)⟩

end MulOpposite

/-- If `Sᵐᵒᵖ` is strongly $\pi$-regular, then `S` is strongly $\pi$-regular. -/
theorem IsStronglyPiRegular.of_mulOpposite (h : IsStronglyPiRegular Sᵐᵒᵖ) :
    IsStronglyPiRegular S := by
  rw [isStronglyPiRegular_iff_exists_commute_pow_eq_pow_succ_mul]
  intro a
  obtain ⟨m, hm, c, hac, ha⟩ := h.exists_commute_pow_eq_mul_pow_succ (MulOpposite.op a)
  exact ⟨m, hm, MulOpposite.unop c, (congrArg MulOpposite.unop hac.eq).symm,
    by simpa [MulOpposite.unop_pow] using congrArg MulOpposite.unop ha⟩

/-- `Sᵐᵒᵖ` is strongly $\pi$-regular if and only if `S` is strongly $\pi$-regular. -/
@[simp]
theorem isStronglyPiRegular_mulOpposite_iff :
    IsStronglyPiRegular Sᵐᵒᵖ ↔ IsStronglyPiRegular S :=
  ⟨IsStronglyPiRegular.of_mulOpposite, fun _ ↦ inferInstance⟩

private lemma MulEquiv.isLeftStronglyPiRegular_of_equiv {A B : Type*} [Semiring A] [Semiring B]
    (e : A ≃* B) (h : IsLeftStronglyPiRegular A) : IsLeftStronglyPiRegular B where
  exists_pow_eq_mul_pow_succ b := by
    obtain ⟨n, hn, c, hc⟩ := h.exists_pow_eq_mul_pow_succ (e.symm b)
    exact ⟨n, hn, e c, by simpa [map_pow, map_mul] using congrArg e hc⟩

/-- A multiplicative equivalence between semirings preserves left strong $\pi$-regularity. -/
theorem MulEquiv.isLeftStronglyPiRegular_iff (e : S ≃* T) :
    IsLeftStronglyPiRegular S ↔ IsLeftStronglyPiRegular T :=
  ⟨e.isLeftStronglyPiRegular_of_equiv, e.symm.isLeftStronglyPiRegular_of_equiv⟩

/-- A multiplicative equivalence between semirings preserves right strong $\pi$-regularity. -/
theorem MulEquiv.isRightStronglyPiRegular_iff (e : S ≃* T) :
    IsRightStronglyPiRegular S ↔ IsRightStronglyPiRegular T := by
  rw [← isLeftStronglyPiRegular_mulOpposite_iff, ← isLeftStronglyPiRegular_mulOpposite_iff]
  exact e.op.isLeftStronglyPiRegular_iff

private lemma MulEquiv.isStronglyPiRegular_of_equiv {A B : Type*} [Semiring A] [Semiring B]
    (e : A ≃* B) (h : IsStronglyPiRegular A) : IsStronglyPiRegular B where
  exists_commute_pow_eq_mul_pow_succ b := by
    obtain ⟨m, hm, c, hac, ha⟩ := h.exists_commute_pow_eq_mul_pow_succ (e.symm b)
    exact ⟨m, hm, e c, by simpa [Commute, SemiconjBy, map_mul] using congrArg e hac.eq,
      by simpa [map_pow, map_mul] using congrArg e ha⟩

/-- A multiplicative equivalence between semirings preserves strong $\pi$-regularity. -/
theorem MulEquiv.isStronglyPiRegular_iff (e : S ≃* T) :
    IsStronglyPiRegular S ↔ IsStronglyPiRegular T :=
  ⟨e.isStronglyPiRegular_of_equiv, e.symm.isStronglyPiRegular_of_equiv⟩

private lemma pow_eq_mul_pow_succ_of_le {a b : S} {m n : ℕ} (hmn : m ≤ n)
    (h : a ^ m = b * a ^ (m + 1)) : a ^ n = b * a ^ (n + 1) := by
  calc
    a ^ n = a ^ m * a ^ (n - m) := by rw [← pow_add, Nat.add_sub_of_le hmn]
    _ = b * a ^ (n + 1) := by
      rw [h, mul_assoc, ← pow_add, Nat.add_right_comm m 1 (n - m), Nat.add_sub_of_le hmn]

private lemma pow_eq_pow_succ_mul_of_le {a b : S} {m n : ℕ} (hmn : m ≤ n)
    (h : a ^ m = a ^ (m + 1) * b) : a ^ n = a ^ (n + 1) * b := by
  calc
    a ^ n = a ^ (n - m) * a ^ m := by rw [← pow_add, Nat.sub_add_cancel hmn]
    _ = a ^ (n + 1) * b := by
      rw [h, ← mul_assoc, ← pow_add, ← Nat.add_assoc, Nat.sub_add_cancel hmn]

namespace Prod

/-- Binary direct product of left strongly $\pi$-regular semirings. -/
instance instIsLeftStronglyPiRegular [IsLeftStronglyPiRegular S] [IsLeftStronglyPiRegular T] :
    IsLeftStronglyPiRegular (S × T) where
  exists_pow_eq_mul_pow_succ := by
    rintro ⟨s, t⟩
    obtain ⟨n₁, hn₁, b₁, hb₁⟩ := IsLeftStronglyPiRegular.exists_pow_eq_mul_pow_succ s
    obtain ⟨n₂, _, b₂, hb₂⟩ := IsLeftStronglyPiRegular.exists_pow_eq_mul_pow_succ t
    exact ⟨max n₁ n₂, le_trans hn₁ (le_max_left n₁ n₂), (b₁, b₂), Prod.ext
      (pow_eq_mul_pow_succ_of_le (le_max_left n₁ n₂) hb₁)
      (pow_eq_mul_pow_succ_of_le (le_max_right n₁ n₂) hb₂)⟩

end Prod

/-- `S × T` is left strongly $\pi$-regular iff both `S` and `T` are. -/
@[simp]
theorem isLeftStronglyPiRegular_prod_iff :
    IsLeftStronglyPiRegular (S × T) ↔ IsLeftStronglyPiRegular S ∧ IsLeftStronglyPiRegular T := by
  refine ⟨fun h ↦ ⟨⟨fun s ↦ ?_⟩, ⟨fun t ↦ ?_⟩⟩, fun ⟨_, _⟩ ↦ inferInstance⟩
  · obtain ⟨n, hn, ⟨b₁, _⟩, hb⟩ := h.exists_pow_eq_mul_pow_succ (s, 0)
    exact ⟨n, hn, b₁, by simpa [Prod.pow_def] using congrArg Prod.fst hb⟩
  · obtain ⟨n, hn, ⟨_, b₂⟩, hb⟩ := h.exists_pow_eq_mul_pow_succ (0, t)
    exact ⟨n, hn, b₂, by simpa [Prod.pow_def] using congrArg Prod.snd hb⟩

namespace Prod

/-- Binary direct product of right strongly $\pi$-regular semirings. -/
instance instIsRightStronglyPiRegular [IsRightStronglyPiRegular S]
    [IsRightStronglyPiRegular T] : IsRightStronglyPiRegular (S × T) where
  exists_pow_eq_pow_succ_mul := by
    rintro ⟨s, t⟩
    obtain ⟨n₁, hn₁, b₁, hb₁⟩ := IsRightStronglyPiRegular.exists_pow_eq_pow_succ_mul s
    obtain ⟨n₂, _, b₂, hb₂⟩ := IsRightStronglyPiRegular.exists_pow_eq_pow_succ_mul t
    exact ⟨max n₁ n₂, le_trans hn₁ (le_max_left n₁ n₂), (b₁, b₂), Prod.ext
      (pow_eq_pow_succ_mul_of_le (le_max_left n₁ n₂) hb₁)
      (pow_eq_pow_succ_mul_of_le (le_max_right n₁ n₂) hb₂)⟩

end Prod

/-- `S × T` is right strongly $\pi$-regular iff both `S` and `T` are. -/
@[simp]
theorem isRightStronglyPiRegular_prod_iff :
    IsRightStronglyPiRegular (S × T) ↔
      IsRightStronglyPiRegular S ∧ IsRightStronglyPiRegular T := by
  refine ⟨fun h ↦ ⟨⟨fun s ↦ ?_⟩, ⟨fun t ↦ ?_⟩⟩, fun ⟨_, _⟩ ↦ inferInstance⟩
  · obtain ⟨n, hn, ⟨b₁, _⟩, hb⟩ := h.exists_pow_eq_pow_succ_mul (s, 0)
    exact ⟨n, hn, b₁, by simpa [Prod.pow_def] using congrArg Prod.fst hb⟩
  · obtain ⟨n, hn, ⟨_, b₂⟩, hb⟩ := h.exists_pow_eq_pow_succ_mul (0, t)
    exact ⟨n, hn, b₂, by simpa [Prod.pow_def] using congrArg Prod.snd hb⟩

namespace Prod

/-- Binary direct product of strongly $\pi$-regular semirings. -/
instance instIsStronglyPiRegular [IsStronglyPiRegular S] [IsStronglyPiRegular T] :
    IsStronglyPiRegular (S × T) where
  exists_commute_pow_eq_mul_pow_succ := by
    rintro ⟨s, t⟩
    obtain ⟨m₁, hm₁, c₁, hc₁, hs⟩ := IsStronglyPiRegular.exists_commute_pow_eq_mul_pow_succ s
    obtain ⟨m₂, _, c₂, hc₂, ht⟩ := IsStronglyPiRegular.exists_commute_pow_eq_mul_pow_succ t
    exact ⟨max m₁ m₂, le_trans hm₁ (le_max_left m₁ m₂), (c₁, c₂), hc₁.prod hc₂, Prod.ext
      (pow_eq_mul_pow_succ_of_le (le_max_left m₁ m₂) hs)
      (pow_eq_mul_pow_succ_of_le (le_max_right m₁ m₂) ht)⟩

end Prod

/-- `S × T` is strongly $\pi$-regular iff both `S` and `T` are. -/
@[simp]
theorem isStronglyPiRegular_prod_iff :
    IsStronglyPiRegular (S × T) ↔ IsStronglyPiRegular S ∧ IsStronglyPiRegular T := by
  refine ⟨fun h ↦ ⟨⟨fun s ↦ ?_⟩, ⟨fun t ↦ ?_⟩⟩, fun ⟨_, _⟩ ↦ inferInstance⟩
  · obtain ⟨m, hm, ⟨c₁, _⟩, hc, hb⟩ := h.exists_commute_pow_eq_mul_pow_succ (s, 0)
    exact ⟨m, hm, c₁, congrArg Prod.fst hc.eq,
      by simpa [Prod.pow_def] using congrArg Prod.fst hb⟩
  · obtain ⟨m, hm, ⟨_, c₂⟩, hc, hb⟩ := h.exists_commute_pow_eq_mul_pow_succ (0, t)
    exact ⟨m, hm, c₂, congrArg Prod.snd hc.eq,
      by simpa [Prod.pow_def] using congrArg Prod.snd hb⟩

namespace Pi

/-- Finite indexed product of left strongly $\pi$-regular semirings. -/
instance instIsLeftStronglyPiRegular {ι : Type*} [Finite ι] {R : ι → Type*}
    [∀ i, Semiring (R i)] [∀ i, IsLeftStronglyPiRegular (R i)] :
    IsLeftStronglyPiRegular (∀ i, R i) where
  exists_pow_eq_mul_pow_succ x := by
    classical
    cases nonempty_fintype ι
    choose n _ b hb using fun i ↦ IsLeftStronglyPiRegular.exists_pow_eq_mul_pow_succ (x i)
    refine ⟨max 1 (Finset.univ.sup n), le_max_left 1 _, b, funext fun i ↦
      pow_eq_mul_pow_succ_of_le
        (le_trans (Finset.le_sup (Finset.mem_univ i)) (le_max_right 1 _)) (hb i)⟩

end Pi

/-- For `[Finite ι]`, `∀ i, R i` is left strongly $\pi$-regular iff each `R i` is. -/
theorem isLeftStronglyPiRegular_pi_iff {ι : Type*} [Finite ι] {R : ι → Type*}
    [∀ i, Semiring (R i)] :
    IsLeftStronglyPiRegular (∀ i, R i) ↔ ∀ i, IsLeftStronglyPiRegular (R i) := by
  classical
  refine ⟨fun h i ↦ ⟨fun s ↦ ?_⟩, fun _ ↦ inferInstance⟩
  obtain ⟨n, hn, b, hb⟩ := h.exists_pow_eq_mul_pow_succ (Pi.single i s)
  exact ⟨n, hn, b i, by simpa [Pi.pow_apply] using congrFun hb i⟩

namespace Pi

/-- Finite indexed product of right strongly $\pi$-regular semirings. -/
instance instIsRightStronglyPiRegular {ι : Type*} [Finite ι] {R : ι → Type*}
    [∀ i, Semiring (R i)] [∀ i, IsRightStronglyPiRegular (R i)] :
    IsRightStronglyPiRegular (∀ i, R i) where
  exists_pow_eq_pow_succ_mul x := by
    classical
    cases nonempty_fintype ι
    choose n _ b hb using fun i ↦ IsRightStronglyPiRegular.exists_pow_eq_pow_succ_mul (x i)
    refine ⟨max 1 (Finset.univ.sup n), le_max_left 1 _, b, funext fun i ↦
      pow_eq_pow_succ_mul_of_le
        (le_trans (Finset.le_sup (Finset.mem_univ i)) (le_max_right 1 _)) (hb i)⟩

end Pi

/-- For `[Finite ι]`, `∀ i, R i` is right strongly $\pi$-regular iff each `R i` is. -/
theorem isRightStronglyPiRegular_pi_iff {ι : Type*} [Finite ι] {R : ι → Type*}
    [∀ i, Semiring (R i)] :
    IsRightStronglyPiRegular (∀ i, R i) ↔ ∀ i, IsRightStronglyPiRegular (R i) := by
  classical
  refine ⟨fun h i ↦ ⟨fun s ↦ ?_⟩, fun _ ↦ inferInstance⟩
  obtain ⟨n, hn, b, hb⟩ := h.exists_pow_eq_pow_succ_mul (Pi.single i s)
  exact ⟨n, hn, b i, by simpa [Pi.pow_apply] using congrFun hb i⟩

namespace Pi

/-- Finite indexed product of strongly $\pi$-regular semirings. -/
instance instIsStronglyPiRegular {ι : Type*} [Finite ι] {R : ι → Type*}
    [∀ i, Semiring (R i)] [∀ i, IsStronglyPiRegular (R i)] :
    IsStronglyPiRegular (∀ i, R i) where
  exists_commute_pow_eq_mul_pow_succ x := by
    classical
    cases nonempty_fintype ι
    choose m _ c hc hx using
      fun i ↦ IsStronglyPiRegular.exists_commute_pow_eq_mul_pow_succ (x i)
    refine ⟨max 1 (Finset.univ.sup m), le_max_left 1 _, c, Commute.pi hc, funext fun i ↦
      pow_eq_mul_pow_succ_of_le
        (le_trans (Finset.le_sup (Finset.mem_univ i)) (le_max_right 1 _)) (hx i)⟩

end Pi

/-- For `[Finite ι]`, `∀ i, R i` is strongly $\pi$-regular iff each `R i` is. -/
theorem isStronglyPiRegular_pi_iff {ι : Type*} [Finite ι] {R : ι → Type*}
    [∀ i, Semiring (R i)] :
    IsStronglyPiRegular (∀ i, R i) ↔ ∀ i, IsStronglyPiRegular (R i) := by
  classical
  refine ⟨fun h i ↦ ⟨fun s ↦ ?_⟩, fun _ ↦ inferInstance⟩
  obtain ⟨m, hm, c, hc, hb⟩ := h.exists_commute_pow_eq_mul_pow_succ (Pi.single i s)
  exact ⟨m, hm, c i, by simpa [Commute, SemiconjBy] using congrFun hc.eq i,
    by simpa [Pi.pow_apply] using congrFun hb i⟩

end OppositeEquivProducts

section DedekindFiniteSemiring

variable {S : Type*} [Semiring S]

/-- If `a ^ n = a ^ (n + 1) * x` in `S`, then `a ^ n = a ^ (n + k) * x ^ k` for all `k : ℕ`. -/
theorem pow_eq_pow_add_mul_pow {a x : S} {n : ℕ} (hx : a ^ n = a ^ (n + 1) * x) :
    ∀ k : ℕ, a ^ n = a ^ (n + k) * x ^ k
  | 0 => by simp
  | k + 1 => by
    calc
      a ^ n = a ^ (n + k) * x ^ k := pow_eq_pow_add_mul_pow hx k
      _ = (a ^ k * a ^ n) * x ^ k := by rw [Nat.add_comm n k, pow_add]
      _ = (a ^ k * a ^ (n + 1)) * (x * x ^ k) := by rw [hx]; simp only [mul_assoc]
      _ = a ^ (n + (k + 1)) * x ^ (k + 1) := by rw [← pow_add, ← pow_succ']; congr 2; omega

/-- If `a ^ n = y * a ^ (n + 1)` in `S`, then `a ^ n = y ^ k * a ^ (n + k)` for all `k : ℕ`. -/
theorem pow_eq_pow_mul_pow_add {a y : S} {n : ℕ} (hy : a ^ n = y * a ^ (n + 1)) :
    ∀ k : ℕ, a ^ n = y ^ k * a ^ (n + k)
  | 0 => by simp
  | k + 1 => by
    calc
      a ^ n = y ^ k * a ^ (n + k) := pow_eq_pow_mul_pow_add hy k
      _ = y ^ k * (a ^ n * a ^ k) := by rw [pow_add]
      _ = (y ^ k * y) * (a ^ (n + 1) * a ^ k) := by rw [hy]; simp only [mul_assoc]
      _ = y ^ (k + 1) * a ^ (n + (k + 1)) := by rw [← pow_succ, ← pow_add]; congr 2; omega

private lemma pow_mul_pow_eq_one_of_mul_eq_one {u v : S} (huv : u * v = 1) :
    ∀ k : ℕ, u ^ k * v ^ k = 1
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, pow_succ', ← mul_assoc, mul_assoc (u ^ k) u v, huv, mul_one,
      pow_mul_pow_eq_one_of_mul_eq_one huv k]

/-- Every semiring `S` in which every `x` satisfies `x ^ n = x ^ (2 * n) * y` for some `n ≥ 1` and
`y : S` is Dedekind finite (`IsDedekindFiniteMonoid S`). -/
theorem isDedekindFiniteMonoid_of_forall_exists_pow_eq_pow_two_mul
    (hS : ∀ x : S, ∃ n ≥ 1, ∃ y : S, x ^ n = x ^ (2 * n) * y) :
    IsDedekindFiniteMonoid S := by
  rw [isDedekindFiniteMonoid_iff]
  intro u v huv
  obtain ⟨n, hn1, y, hy⟩ := hS v
  have hun : u ^ n * v ^ n = 1 := pow_mul_pow_eq_one_of_mul_eq_one huv n
  have hvn : v ^ n * y = 1 := by
    calc
      v ^ n * y = (u ^ n * v ^ n) * (v ^ n * y) := by rw [hun, one_mul]
      _ = u ^ n * (v ^ (2 * n) * y) := by
        rw [Nat.two_mul, pow_add, ← mul_assoc, ← mul_assoc, ← mul_assoc]
      _ = 1 := by rw [← hy, hun]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hvy : v * (v ^ m * y) = 1 := by rw [← mul_assoc, ← pow_succ', hvn]
  have huy : u = v ^ m * y := by rw [← mul_one u, ← hvy, ← mul_assoc, huv, one_mul]
  rw [huy, hvy]

namespace IsRightStronglyPiRegular

/-- Every right strongly $\pi$-regular semiring is Dedekind finite. -/
instance (priority := 100) toIsDedekindFiniteMonoid
    [IsRightStronglyPiRegular S] : IsDedekindFiniteMonoid S := by
  refine isDedekindFiniteMonoid_of_forall_exists_pow_eq_pow_two_mul fun b ↦ ?_
  obtain ⟨n, hn, c, hc⟩ := IsRightStronglyPiRegular.exists_pow_eq_pow_succ_mul b
  exact ⟨n, hn, c ^ n, by simpa [two_mul] using pow_eq_pow_add_mul_pow hc n⟩

end IsRightStronglyPiRegular

/-- Explicit theorem form of Dedekind finiteness for right strongly $\pi$-regular semirings. -/
theorem IsRightStronglyPiRegular.isDedekindFiniteMonoid (h : IsRightStronglyPiRegular S) :
    IsDedekindFiniteMonoid S :=
  @IsRightStronglyPiRegular.toIsDedekindFiniteMonoid S _ h

namespace IsLeftStronglyPiRegular

/-- Every left strongly $\pi$-regular semiring is Dedekind finite. -/
instance (priority := 100) toIsDedekindFiniteMonoid
    [IsLeftStronglyPiRegular S] : IsDedekindFiniteMonoid S :=
  MulOpposite.isDedekindFiniteMonoid_iff.mp inferInstance

end IsLeftStronglyPiRegular

/-- Explicit theorem form of Dedekind finiteness for left strongly $\pi$-regular semirings. -/
theorem IsLeftStronglyPiRegular.isDedekindFiniteMonoid (h : IsLeftStronglyPiRegular S) :
    IsDedekindFiniteMonoid S :=
  @IsLeftStronglyPiRegular.toIsDedekindFiniteMonoid S _ h

/-- Explicit theorem form of Dedekind finiteness for strongly $\pi$-regular semirings. -/
theorem IsStronglyPiRegular.isDedekindFiniteMonoid (h : IsStronglyPiRegular S) :
    IsDedekindFiniteMonoid S :=
  (@IsStronglyPiRegular.toIsRightStronglyPiRegular S _ h).isDedekindFiniteMonoid

private lemma eq_pow_succ_mul_pow_of_eq_sq_mul {a b : S} (hab : a = a ^ 2 * b) :
    ∀ k : ℕ, a = a ^ (k + 1) * b ^ k
  | 0 => by simp
  | k + 1 => by
    calc
      a = (a ^ k * a) * b ^ k := by rw [← pow_succ, ← eq_pow_succ_mul_pow_of_eq_sq_mul hab k]
      _ = (a ^ k * a * a) * (b * b ^ k) := by
        nth_rw 2 [hab]; rw [sq, ← mul_assoc, ← mul_assoc, ← mul_assoc]
      _ = a ^ (k + 2) * b ^ (k + 1) := by rw [← pow_succ, ← pow_succ, ← pow_succ']

private lemma pow_eq_sq_mul_pow_of_eq_sq_mul {a b : S} (hab : a = a ^ 2 * b) {k : ℕ}
    (hk : k ≥ 1) : a ^ k = (a ^ k) ^ 2 * b ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  calc
    a ^ (m + 1) = a ^ m * (a ^ (m + 2) * b ^ (m + 1)) := by
      rw [← eq_pow_succ_mul_pow_of_eq_sq_mul hab (m + 1), ← pow_succ]
    _ = (a ^ (m + 1)) ^ 2 * b ^ (m + 1) := by
      rw [← mul_assoc, ← pow_add, show m + (m + 2) = (m + 1) + (m + 1) by omega, pow_add, sq]

end DedekindFiniteSemiring

section DischingerTheorem

variable {S : Type*} [Ring S]

/-- In a ring `S`, if `IsIdempotentElem e`, `a * e = a`, `e * d = d`, and `a * d = e`, then
`(e * a + (1 - e)) * (d + (1 - e)) = 1`. -/
theorem corner_unit_mul_eq_one {a d e : S} (he : IsIdempotentElem e) (hae : a * e = a)
    (hed : e * d = d) (had : a * d = e) :
    (e * a + (1 - e)) * (d + (1 - e)) = 1 := by
  have head : e * a * d = e := by rw [mul_assoc, had, he.eq]
  have hea1 : e * a * (1 - e) = 0 := by rw [mul_sub, mul_one, mul_assoc, hae, sub_self]
  have h1ed : (1 - e) * d = 0 := by rw [sub_mul, one_mul, hed, sub_self]
  have h1e1 : (1 - e) * (1 - e) = 1 - e := by
    rw [mul_sub, mul_one, sub_mul, one_mul, he.eq, sub_self, sub_zero]
  rw [add_mul, mul_add, mul_add, head, hea1, h1ed, h1e1, add_zero, zero_add, add_sub_cancel]

/-- In a Dedekind-finite ring `S`, if `IsIdempotentElem e`, `a * e = a`, and `a * d₀ = e`, then
for `d = e * d₀ * e` one has `a = (a * d ^ 2) * a ^ 2`. -/
theorem eq_mul_sq_of_isIdempotentElem_of_isDedekindFiniteMonoid [IsDedekindFiniteMonoid S]
    {a d₀ e : S} (he : IsIdempotentElem e) (hae : a * e = a) (had₀ : a * d₀ = e) :
    a = (a * (e * d₀ * e) ^ 2) * a ^ 2 := by
  have hed : e * (e * d₀ * e) = e * d₀ * e := by rw [← mul_assoc, ← mul_assoc, he.eq]
  have hde : (e * d₀ * e) * e = e * d₀ * e := by rw [mul_assoc, he.eq]
  have had : a * (e * d₀ * e) = e := by rw [← mul_assoc, ← mul_assoc, hae, had₀, he.eq]
  have hvu := mul_eq_one_symm (corner_unit_mul_eq_one he hae hed had)
  have hda : (e * d₀ * e) * a = e := by
    have hev : e * (e * d₀ * e + (1 - e)) = e * d₀ * e := by
      rw [mul_add, hed, mul_sub, mul_one, he.eq, sub_self, add_zero]
    calc
      (e * d₀ * e) * a = (e * d₀ * e) * e * a + (e * d₀ * e) * (1 - e) := by
        rw [hde, mul_sub, mul_one, hde, sub_self, add_zero]
      _ = (e * d₀ * e) * (e * a + (1 - e)) := by rw [mul_add, mul_assoc]
      _ = e * ((e * d₀ * e + (1 - e)) * (e * a + (1 - e))) := by rw [← mul_assoc, hev]
      _ = e := by rw [hvu, mul_one]
  have hd2a2 : (e * d₀ * e) ^ 2 * a ^ 2 = e := by
    rw [sq (e * d₀ * e), sq a, ← mul_assoc, mul_assoc (e * d₀ * e) (e * d₀ * e) a, hda, hde, hda]
  calc
    a = a * e := hae.symm
    _ = a * ((e * d₀ * e) ^ 2 * a ^ 2) := by rw [hd2a2]
    _ = (a * (e * d₀ * e) ^ 2) * a ^ 2 := (mul_assoc _ _ _).symm

private lemma mul_sub_pow_eq_zero {A c : S} (hAc : A * (c - A) = 0) {k : ℕ} (hk : k ≥ 1) :
    A * (c - A) ^ k = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [pow_succ', ← mul_assoc, hAc, zero_mul]

private lemma sub_pow_succ_eq_pow_mul_sub {A c : S} (hAc : A * (c - A) = 0) :
    ∀ j : ℕ, (c - A) ^ (j + 1) = c ^ j * (c - A)
  | 0 => by simp
  | j + 1 => by
    rw [pow_succ' (c - A) (j + 1), sub_mul, mul_sub_pow_eq_zero hAc (by omega), sub_zero,
      sub_pow_succ_eq_pow_mul_sub hAc j, ← mul_assoc, ← pow_succ']

/-- In a ring `S` in which every `x` satisfies `x ^ n = x ^ (2 * n) * y` for some `n ≥ 1` and `y`,
if `A = A ^ 2 * B` and `B = B ^ 2 * c`, then `A = A * B * A`. -/
theorem eq_mul_self_of_eq_sq_mul_of_forall_exists_pow_eq_pow_two_mul
    (hS : ∀ x : S, ∃ n ≥ 1, ∃ y : S, x ^ n = x ^ (2 * n) * y)
    {A B c : S} (hAB : A = A ^ 2 * B) (hBc : B = B ^ 2 * c) :
    A = A * B * A := by
  have hABc : A * B * c = A := by
    calc
      A * B * c = (A ^ 2 * B) * B * c := by rw [← hAB]
      _ = A ^ 2 * (B ^ 2 * c) := by rw [sq B, ← mul_assoc, ← mul_assoc]
      _ = A := by rw [← hBc, ← hAB]
  have hAc : A * (c - A) = 0 := by
    have hAc2 : A * c = A * A := by
      calc
        A * c = (A ^ 2 * B) * c := by rw [← hAB]
        _ = A * (A * B * c) := by rw [sq A, ← mul_assoc, ← mul_assoc]
        _ = A * A := by rw [hABc]
    rw [mul_sub, hAc2, sub_self]
  obtain ⟨k, hk1, d, hd⟩ := hS (c - A)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hABk : A * B ^ (j + 1) * (c - A) ^ (j + 1) = A - A * B * A := by
    rw [mul_assoc A, sub_pow_succ_eq_pow_mul_sub hAc j, ← mul_assoc (B ^ (j + 1)),
      ← eq_pow_succ_mul_pow_of_eq_sq_mul hBc j, mul_sub B c A, mul_sub, ← mul_assoc A B c, hABc,
      ← mul_assoc]
  have h0 : A * (c - A) ^ (j + 1) = 0 := mul_sub_pow_eq_zero hAc hk1
  refine sub_eq_zero.mp ?_
  calc
    A - A * B * A = A * B ^ (j + 1) * (c - A) ^ (j + 1) := hABk.symm
    _ = A * B ^ (j + 1) * ((c - A) ^ (j + 1) * (c - A) ^ (j + 1) * d) := by
      rw [← pow_add, ← Nat.two_mul, ← hd]
    _ = (A * (c - A) ^ (j + 1) - A * B * (A * (c - A) ^ (j + 1))) * d := by
      rw [← mul_assoc, ← mul_assoc, hABk, sub_mul, mul_assoc (A * B)]
    _ = 0 := by rw [h0, mul_zero, sub_self, zero_mul]

/-- **Dischinger's theorem** (right-to-left, 1976): if every `x : S` satisfies
`x ^ n = x ^ (2 * n) * y` for some `n ≥ 1`, then every `x : S` satisfies `x ^ m = z * x ^ (2 * m)`
for some `m ≥ 1`. -/
theorem exists_pow_eq_mul_pow_two_of_forall_exists_pow_eq_pow_two_mul
    (hS : ∀ x : S, ∃ n ≥ 1, ∃ y : S, x ^ n = x ^ (2 * n) * y) (x : S) :
    ∃ m ≥ 1, ∃ z : S, x ^ m = z * x ^ (2 * m) := by
  have : IsDedekindFiniteMonoid S := isDedekindFiniteMonoid_of_forall_exists_pow_eq_pow_two_mul hS
  obtain ⟨n, hn1, b, hb⟩ := hS x
  have hab : x ^ n = (x ^ n) ^ 2 * b := by rw [sq, ← pow_add, ← Nat.two_mul]; exact hb
  obtain ⟨k, hk1, c, hc⟩ := hS b
  have hAB : (x ^ n) ^ k = ((x ^ n) ^ k) ^ 2 * b ^ k := pow_eq_sq_mul_pow_of_eq_sq_mul hab hk1
  have hBc : b ^ k = (b ^ k) ^ 2 * c := by rw [sq, ← pow_add, ← Nat.two_mul]; exact hc
  have hABA := eq_mul_self_of_eq_sq_mul_of_forall_exists_pow_eq_pow_two_mul hS hAB hBc
  have he : IsIdempotentElem ((x ^ n) ^ k * b ^ k) := by rw [IsIdempotentElem, ← mul_assoc, ← hABA]
  have hAe : (x ^ n) ^ k * ((x ^ n) ^ k * b ^ k) = (x ^ n) ^ k := by rw [← mul_assoc, ← sq, ← hAB]
  refine ⟨n * k, Nat.mul_pos hn1 hk1,
    (x ^ n) ^ k * (((x ^ n) ^ k * b ^ k) * b ^ k * ((x ^ n) ^ k * b ^ k)) ^ 2, ?_⟩
  rw [pow_mul x n k, Nat.mul_left_comm 2 n k, pow_mul, Nat.two_mul, pow_add, ← sq]
  exact eq_mul_sq_of_isIdempotentElem_of_isDedekindFiniteMonoid he hAe rfl

/-- **Dischinger's theorem** (left-to-right, 1976): if every `x : S` satisfies
`x ^ n = z * x ^ (2 * n)` for some `n ≥ 1`, then every `x : S` satisfies `x ^ m = x ^ (2 * m) * y`
for some `m ≥ 1`. -/
theorem exists_pow_eq_pow_two_mul_of_forall_exists_pow_eq_mul_pow_two
    (hS : ∀ x : S, ∃ n ≥ 1, ∃ z : S, x ^ n = z * x ^ (2 * n)) (x : S) :
    ∃ m ≥ 1, ∃ y : S, x ^ m = x ^ (2 * m) * y := by
  have hOp : ∀ u : Sᵐᵒᵖ, ∃ n ≥ 1, ∃ v : Sᵐᵒᵖ, u ^ n = u ^ (2 * n) * v := fun u ↦ by
    obtain ⟨n, hn1, z, hz⟩ := hS (MulOpposite.unop u)
    exact ⟨n, hn1, MulOpposite.op z,
      MulOpposite.unop_injective (by simpa [MulOpposite.unop_pow] using hz)⟩
  obtain ⟨m, hm1, w, hw⟩ :=
    exists_pow_eq_mul_pow_two_of_forall_exists_pow_eq_pow_two_mul hOp (MulOpposite.op x)
  exact ⟨m, hm1, MulOpposite.unop w,
    by simpa [MulOpposite.unop_pow] using congrArg MulOpposite.unop hw⟩

/-- **Dischinger's theorem** (1976) in equivalence form for doubled exponents on any ring `S`. -/
theorem forall_exists_pow_eq_pow_two_mul_iff :
    (∀ x : S, ∃ n ≥ 1, ∃ y : S, x ^ n = x ^ (2 * n) * y) ↔
      (∀ x : S, ∃ m ≥ 1, ∃ z : S, x ^ m = z * x ^ (2 * m)) :=
  ⟨exists_pow_eq_mul_pow_two_of_forall_exists_pow_eq_pow_two_mul,
   exists_pow_eq_pow_two_mul_of_forall_exists_pow_eq_mul_pow_two⟩

end DischingerTheorem

section AzumayaSemiring

variable {S : Type*} [Semiring S]

/-- If `a ^ n = a ^ (n + 1) * x` and `a ^ n = y * a ^ (n + 1)`, then `y ^ k * a ^ n = a ^ n * x ^ k`
for all `k : ℕ`. -/
theorem pow_mul_pow_eq_pow_mul_pow_of_pow_eq {a x y : S} {n : ℕ}
    (hxn : a ^ n = a ^ (n + 1) * x) (hyn : a ^ n = y * a ^ (n + 1)) (k : ℕ) :
    y ^ k * a ^ n = a ^ n * x ^ k := by
  calc
    y ^ k * a ^ n = y ^ k * (a ^ (n + k) * x ^ k) := by rw [pow_eq_pow_add_mul_pow hxn k]
    _ = (y ^ k * a ^ (n + k)) * x ^ k := by rw [mul_assoc]
    _ = a ^ n * x ^ k := by rw [← pow_eq_pow_mul_pow_add hyn k]

/-- **Azumaya's commuting witness** (1954): if `a ^ n = a ^ (n + 1) * x` and
`a ^ n = y * a ^ (n + 1)`, then `c = a ^ n * x ^ (n + 1)` commutes with `a`. -/
theorem commute_pow_mul_pow_succ_of_pow_eq {a x y : S} {n : ℕ}
    (hxn : a ^ n = a ^ (n + 1) * x) (hyn : a ^ n = y * a ^ (n + 1)) :
    Commute a (a ^ n * x ^ (n + 1)) := by
  have hac : a * (a ^ n * x ^ (n + 1)) = a ^ n * x ^ n := by
    calc
      a * (a ^ n * x ^ (n + 1)) = (a ^ n * a) * x ^ (n + 1) := by
        rw [← mul_assoc, ← pow_succ', ← pow_succ]
      _ = ((y ^ n * a ^ (n + n)) * a) * x ^ (n + 1) := by rw [← pow_eq_pow_mul_pow_add hyn n]
      _ = y ^ n * (a ^ (n + (n + 1)) * x ^ (n + 1)) := by
        simp only [mul_assoc, ← pow_succ, Nat.add_assoc]
      _ = a ^ n * x ^ n := by
        rw [← pow_eq_pow_add_mul_pow hxn (n + 1), pow_mul_pow_eq_pow_mul_pow_of_pow_eq hxn hyn n]
  have hca : (a ^ n * x ^ (n + 1)) * a = a ^ n * x ^ n := by
    calc
      (a ^ n * x ^ (n + 1)) * a = y ^ (n + 1) * (a * a ^ n) := by
        rw [← pow_mul_pow_eq_pow_mul_pow_of_pow_eq hxn hyn (n + 1), mul_assoc, ← pow_succ,
          ← pow_succ']
      _ = y ^ (n + 1) * (a * (a ^ (n + n) * x ^ n)) := by rw [← pow_eq_pow_add_mul_pow hxn n]
      _ = (y ^ (n + 1) * (a * a ^ (n + n))) * x ^ n := by simp only [mul_assoc]
      _ = (y ^ (n + 1) * a ^ (n + (n + 1))) * x ^ n := by rw [← pow_succ']; congr 3
      _ = a ^ n * x ^ n := by rw [← pow_eq_pow_mul_pow_add hyn (n + 1)]
  exact hac.trans hca.symm

/-- If `a ^ n = a ^ (n + 1) * x` and `a ^ n = y * a ^ (n + 1)`, then `c = a ^ n * x ^ (n + 1)`
satisfies `a ^ n = c * a ^ (n + 1)`. -/
theorem pow_eq_pow_mul_pow_succ_mul_pow_succ_of_pow_eq {a x y : S} {n : ℕ}
    (hxn : a ^ n = a ^ (n + 1) * x) (hyn : a ^ n = y * a ^ (n + 1)) :
    a ^ n = (a ^ n * x ^ (n + 1)) * a ^ (n + 1) := by
  calc
    a ^ n = y ^ (n + 1) * a ^ (n + (n + 1)) := pow_eq_pow_mul_pow_add hyn (n + 1)
    _ = (a ^ n * x ^ (n + 1)) * a ^ (n + 1) := by
      rw [pow_add a n (n + 1), ← mul_assoc, pow_mul_pow_eq_pow_mul_pow_of_pow_eq hxn hyn (n + 1)]

/-- If `a ^ n₁ = a ^ (n₁ + 1) * x` and `a ^ n₂ = y * a ^ (n₂ + 1)` with `1 ≤ n₁`, then at
`n = max n₁ n₂ ≥ 1` the witness `c = a ^ n * x ^ (n + 1)` commutes with `a` and satisfies
`a ^ n = c * a ^ (n + 1)`. -/
theorem exists_commute_pow_eq_mul_pow_succ_of_pow_eq {a x y : S} {n₁ n₂ : ℕ}
    (hn₁ : 1 ≤ n₁) (hx : a ^ n₁ = a ^ (n₁ + 1) * x) (hy : a ^ n₂ = y * a ^ (n₂ + 1)) :
    ∃ n ≥ 1, ∃ c : S, Commute a c ∧ a ^ n = c * a ^ (n + 1) := by
  have hxn := pow_eq_pow_succ_mul_of_le (le_max_left n₁ n₂) hx
  have hyn := pow_eq_mul_pow_succ_of_le (le_max_right n₁ n₂) hy
  exact ⟨max n₁ n₂, le_trans hn₁ (le_max_left n₁ n₂), a ^ max n₁ n₂ * x ^ (max n₁ n₂ + 1),
    commute_pow_mul_pow_succ_of_pow_eq hxn hyn,
    pow_eq_pow_mul_pow_succ_mul_pow_succ_of_pow_eq hxn hyn⟩

/-- **Azumaya's theorem** (1954): a semiring that is both left and right strongly $\pi$-regular is
strongly $\pi$-regular. -/
theorem IsStronglyPiRegular.of_isLeftStronglyPiRegular_of_isRightStronglyPiRegular
    [IsLeftStronglyPiRegular S] [IsRightStronglyPiRegular S] : IsStronglyPiRegular S where
  exists_commute_pow_eq_mul_pow_succ a := by
    obtain ⟨_, _, y, hy⟩ := IsLeftStronglyPiRegular.exists_pow_eq_mul_pow_succ a
    obtain ⟨n₁, hn₁, x, hx⟩ := IsRightStronglyPiRegular.exists_pow_eq_pow_succ_mul a
    exact exists_commute_pow_eq_mul_pow_succ_of_pow_eq hn₁ hx hy

/-- **Azumaya's semiring equivalence** (1954): a semiring is strongly $\pi$-regular if and only if
it is both left and right strongly $\pi$-regular. -/
theorem isStronglyPiRegular_iff_isLeftStronglyPiRegular_and_isRightStronglyPiRegular :
    IsStronglyPiRegular S ↔ IsLeftStronglyPiRegular S ∧ IsRightStronglyPiRegular S :=
  ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩,
   fun ⟨_, _⟩ ↦ IsStronglyPiRegular.of_isLeftStronglyPiRegular_of_isRightStronglyPiRegular⟩

/-- **Azumaya–Fitting commuting idempotent**: in a strongly $\pi$-regular semiring `S`, every
`a : S` admits `m ≥ 1`, a commuting idempotent `e : S`, and a commuting corner inverse `d : S`
such that `a ^ m = e * a ^ m`, `e * d = d`, and `d * a = e` (so `a` is invertible in the corner
`eSe` with inverse `d`, and in a ring `(1 - e) * a` is nilpotent of index at most `m`). -/
theorem IsStronglyPiRegular.exists_isIdempotentElem_commute_pow_eq_mul [IsStronglyPiRegular S]
    (a : S) :
    ∃ m ≥ 1, ∃ e d : S,
      IsIdempotentElem e ∧ Commute a e ∧ Commute a d ∧
        a ^ m = e * a ^ m ∧ e * d = d ∧ d * a = e := by
  obtain ⟨m, hm, c, hac, ham⟩ := IsStronglyPiRegular.exists_commute_pow_eq_mul_pow_succ a
  have ham_m : a ^ m = c ^ m * a ^ (m + m) := pow_eq_pow_mul_pow_add ham m
  have hae : Commute a (c ^ m * a ^ m) :=
    (hac.pow_right m).mul_right ((Commute.refl a).pow_right m)
  have hce : Commute c (c ^ m * a ^ m) :=
    ((Commute.refl c).pow_right m).mul_right (hac.symm.pow_right m)
  have he : IsIdempotentElem (c ^ m * a ^ m) := by
    rw [IsIdempotentElem]
    calc
      (c ^ m * a ^ m) * (c ^ m * a ^ m) = c ^ m * (a ^ m * c ^ m) * a ^ m := by
        simp only [mul_assoc]
      _ = c ^ m * (c ^ m * a ^ (m + m)) := by
        rw [((hac.pow_left m).pow_right m).eq, pow_add]; simp only [mul_assoc]
      _ = c ^ m * a ^ m := by rw [← ham_m]
  refine ⟨m, hm, c ^ m * a ^ m, c * (c ^ m * a ^ m), he, hae, hac.mul_right hae, ?_, ?_, ?_⟩
  · rw [mul_assoc, ← pow_add, ← ham_m]
  · rw [← mul_assoc, hce.symm.eq, mul_assoc, he.eq]
  · calc
      c * (c ^ m * a ^ m) * a = c ^ m * (c * a ^ (m + 1)) := by
        rw [← mul_assoc, ← pow_succ', pow_succ, mul_assoc, mul_assoc, ← pow_succ]
      _ = c ^ m * a ^ m := by rw [← ham]

/-- Characterization of strong $\pi$-regularity via the Azumaya–Fitting commuting idempotent and
corner inverse. -/
theorem isStronglyPiRegular_iff_exists_isIdempotentElem_commute_pow_eq_mul :
    IsStronglyPiRegular S ↔
      ∀ a : S, ∃ m ≥ 1, ∃ e d : S,
        IsIdempotentElem e ∧ Commute a e ∧ Commute a d ∧
          a ^ m = e * a ^ m ∧ e * d = d ∧ d * a = e := by
  refine ⟨fun _ ↦ IsStronglyPiRegular.exists_isIdempotentElem_commute_pow_eq_mul,
    fun h ↦ ⟨fun a ↦ ?_⟩⟩
  obtain ⟨m, hm, e, d, -, -, had, hame, -, hda⟩ := h a
  exact ⟨m, hm, d, had, by rw [hame, ← hda, mul_assoc, ← pow_succ']⟩

end AzumayaSemiring

section RingEquivalence

variable {S : Type*} [Ring S]

/-- **Dischinger's theorem** (left-to-right): every left strongly $\pi$-regular ring is right
strongly $\pi$-regular. -/
theorem IsLeftStronglyPiRegular.isRightStronglyPiRegular (hL : IsLeftStronglyPiRegular S) :
    IsRightStronglyPiRegular S where
  exists_pow_eq_pow_succ_mul a := by
    have hL2 : ∀ b : S, ∃ n ≥ 1, ∃ d : S, b ^ n = d * b ^ (2 * n) := fun b ↦ by
      obtain ⟨n, hn, d, hd⟩ := hL.exists_pow_eq_mul_pow_succ b
      exact ⟨n, hn, d ^ n, by simpa [two_mul] using pow_eq_pow_mul_pow_add hd n⟩
    obtain ⟨n, hn, c, hc⟩ := exists_pow_eq_pow_two_mul_of_forall_exists_pow_eq_mul_pow_two hL2 a
    exact ⟨n, hn, a ^ (n - 1) * c, by
      rw [← mul_assoc, ← pow_add, show n + 1 + (n - 1) = 2 * n by omega, hc]⟩

/-- **Dischinger's theorem** (right-to-left): every right strongly $\pi$-regular ring is left
strongly $\pi$-regular. -/
theorem IsRightStronglyPiRegular.isLeftStronglyPiRegular (hR : IsRightStronglyPiRegular S) :
    IsLeftStronglyPiRegular S :=
  have : IsLeftStronglyPiRegular Sᵐᵒᵖ := isLeftStronglyPiRegular_mulOpposite_iff.mpr hR
  isRightStronglyPiRegular_mulOpposite_iff.mp
    (IsLeftStronglyPiRegular.isRightStronglyPiRegular inferInstance)

/-- A ring is left strongly $\pi$-regular if and only if it is right strongly $\pi$-regular. -/
theorem isLeftStronglyPiRegular_iff_isRightStronglyPiRegular :
    IsLeftStronglyPiRegular S ↔ IsRightStronglyPiRegular S :=
  ⟨IsLeftStronglyPiRegular.isRightStronglyPiRegular,
   IsRightStronglyPiRegular.isLeftStronglyPiRegular⟩

/-- Every left strongly $\pi$-regular ring is two-sided strongly $\pi$-regular. -/
theorem IsLeftStronglyPiRegular.isStronglyPiRegular (hL : IsLeftStronglyPiRegular S) :
    IsStronglyPiRegular S :=
  have := hL.isRightStronglyPiRegular
  IsStronglyPiRegular.of_isLeftStronglyPiRegular_of_isRightStronglyPiRegular

/-- Every right strongly $\pi$-regular ring is two-sided strongly $\pi$-regular. -/
theorem IsRightStronglyPiRegular.isStronglyPiRegular (hR : IsRightStronglyPiRegular S) :
    IsStronglyPiRegular S :=
  have := hR.isLeftStronglyPiRegular
  IsStronglyPiRegular.of_isLeftStronglyPiRegular_of_isRightStronglyPiRegular

/-- A ring is left strongly $\pi$-regular if and only if it is strongly $\pi$-regular. -/
theorem isLeftStronglyPiRegular_iff_isStronglyPiRegular :
    IsLeftStronglyPiRegular S ↔ IsStronglyPiRegular S :=
  ⟨IsLeftStronglyPiRegular.isStronglyPiRegular, fun _ ↦ inferInstance⟩

/-- A ring is right strongly $\pi$-regular if and only if it is strongly $\pi$-regular. -/
theorem isRightStronglyPiRegular_iff_isStronglyPiRegular :
    IsRightStronglyPiRegular S ↔ IsStronglyPiRegular S :=
  ⟨IsRightStronglyPiRegular.isStronglyPiRegular, fun _ ↦ inferInstance⟩

/-- In a left strongly $\pi$-regular ring `S`, every `a : S` admits `m ≥ 1`, a commuting
idempotent `e : S`, and a commuting corner inverse `d : S` with `a ^ m = e * a ^ m`, `e * d = d`,
and `d * a = e`. -/
theorem IsLeftStronglyPiRegular.exists_isIdempotentElem_commute_pow_eq_mul
    [IsLeftStronglyPiRegular S] (a : S) :
    ∃ m ≥ 1, ∃ e d : S,
      IsIdempotentElem e ∧ Commute a e ∧ Commute a d ∧
        a ^ m = e * a ^ m ∧ e * d = d ∧ d * a = e :=
  have := (‹IsLeftStronglyPiRegular S›).isStronglyPiRegular
  IsStronglyPiRegular.exists_isIdempotentElem_commute_pow_eq_mul a

/-- In a right strongly $\pi$-regular ring `S`, every `a : S` admits `m ≥ 1`, a commuting
idempotent `e : S`, and a commuting corner inverse `d : S` with `a ^ m = e * a ^ m`, `e * d = d`,
and `d * a = e`. -/
theorem IsRightStronglyPiRegular.exists_isIdempotentElem_commute_pow_eq_mul
    [IsRightStronglyPiRegular S] (a : S) :
    ∃ m ≥ 1, ∃ e d : S,
      IsIdempotentElem e ∧ Commute a e ∧ Commute a d ∧
        a ^ m = e * a ^ m ∧ e * d = d ∧ d * a = e :=
  have := (‹IsRightStronglyPiRegular S›).isStronglyPiRegular
  IsStronglyPiRegular.exists_isIdempotentElem_commute_pow_eq_mul a

omit [Ring S] in
/-- For any ring `S`, the following three conditions are equivalent:
1. `S` is strongly $\pi$-regular (`IsStronglyPiRegular S`);
2. `S` is left strongly $\pi$-regular (`IsLeftStronglyPiRegular S`);
3. `S` is right strongly $\pi$-regular (`IsRightStronglyPiRegular S`). -/
theorem isStronglyPiRegular_tfae (S : Type*) [Ring S] :
    List.TFAE [IsStronglyPiRegular S, IsLeftStronglyPiRegular S, IsRightStronglyPiRegular S] := by
  tfae_have 1 → 2 := fun _ ↦ inferInstance
  tfae_have 2 → 3 := IsLeftStronglyPiRegular.isRightStronglyPiRegular
  tfae_have 3 → 1 := IsRightStronglyPiRegular.isStronglyPiRegular
  tfae_finish

namespace IsArtinianRing

/-- Every left Artinian ring is two-sided strongly $\pi$-regular (and hence also left and right
strongly $\pi$-regular and Dedekind finite). -/
instance (priority := 100) instIsStronglyPiRegular
    {R : Type*} [Ring R] [IsArtinianRing R] : IsStronglyPiRegular R :=
  IsArtinianRing.isLeftStronglyPiRegular.isStronglyPiRegular

end IsArtinianRing

/-- Explicit theorem form of strong $\pi$-regularity for left Artinian rings. -/
theorem IsArtinianRing.isStronglyPiRegular {R : Type*} [Ring R] [IsArtinianRing R] :
    IsStronglyPiRegular R :=
  inferInstance

/-- Explicit theorem form of right strong $\pi$-regularity for left Artinian rings. -/
theorem IsArtinianRing.isRightStronglyPiRegular {R : Type*} [Ring R] [IsArtinianRing R] :
    IsRightStronglyPiRegular R :=
  inferInstance

/-- In a left Artinian ring `R`, every `a : R` admits `m ≥ 1`, a commuting idempotent `e : R`, and
a commuting corner inverse `d : R` such that `a ^ m = e * a ^ m`, `e * d = d`, and `d * a = e`. -/
theorem IsArtinianRing.exists_isIdempotentElem_commute_pow_eq_mul
    {R : Type*} [Ring R] [IsArtinianRing R] (a : R) :
    ∃ m ≥ 1, ∃ e d : R,
      IsIdempotentElem e ∧ Commute a e ∧ Commute a d ∧
        a ^ m = e * a ^ m ∧ e * d = d ∧ d * a = e :=
  IsStronglyPiRegular.exists_isIdempotentElem_commute_pow_eq_mul a

end RingEquivalence

end
