module

public import Mathlib.Algebra.Order.Quantale
public import Mathlib.Data.Fintype.Order
public import Mathlib.Order.CompactlyGenerated.Basic
public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.Order.Heyting.Basic
public import Mathlib.Order.Hom.Lattice
public import Mathlib.Order.Irreducible

import Mathlib.Order.Zorn

/-!
# Multiplicative Lattices, Compactly Generated Structure, Annihilators, and Spectra

This module develops the foundational theory of commutative unital multiplicative lattices
(commutative integral quantales) in the sense of Dilworth, Ward--Dilworth, Anderson, and
Alarc\'on--Anderson--Jayaram, building directly on Mathlib's `CompleteLattice`, `CommMonoid`,
`IsQuantale`, and `IsCompactlyGenerated` typeclasses.

## Main declarations

- `MultiplicativeLattice.IsIntegral`: typeclass mixin encoding `(1 : L) = ⊤` in a multiplicative
  lattice (`CommMonoid L`, `CompleteLattice L`, `IsQuantale L`).
- `MultiplicativeLattice.IsNilpotent`, `MultiplicativeLattice.IsReduced`: nilpotent elements and
  reduced multiplicative lattices (`a ^ n = ⊥` for `n > 0` implies `a = ⊥`).
- `MultiplicativeLattice.IsCompactlyGeneratedMul`: typeclass mixin packaging compact generation,
  compactness of `⊤`, and closure of compact elements under binary multiplication.
- `MultiplicativeLattice.residual`, `MultiplicativeLattice.ann`: the residual `(a : b)` and
  annihilator `a⊥ = (⊥ : a)`, with full Galois-connection and calculus API (`le_residual_iff`,
  `ann_anti`, `le_ann_ann`, `ann_ann_ann`, `ann_ann_mul_eq_inf`, `ann_mul_le_ann_mul`).
- `MultiplicativeLattice.Annihilator`: the set of annihilator elements and its canonical
  `CompleteBooleanAlgebra` instance.
- `MultiplicativeLattice.IsProper`, `MultiplicativeLattice.IsMaximal`,
  `MultiplicativeLattice.IsPrime`, `MultiplicativeLattice.IsMinimalPrime`,
  `MultiplicativeLattice.IsMinimalPrimeOver`, `MultiplicativeLattice.IsSemiprime`,
  `MultiplicativeLattice.IsMeetIrreducible`, `MultiplicativeLattice.IsMeetPrime`,
  `MultiplicativeLattice.IsZeroDivisor`, `MultiplicativeLattice.IsDomain`,
  `MultiplicativeLattice.radical`, `MultiplicativeLattice.IsRadical`,
  `MultiplicativeLattice.jacobsonRadical`, `MultiplicativeLattice.IsSemisimple`: spectral notions,
  existence of maximal elements above every proper element, existence of minimal primes below a
  prime above an element, and the prime/minimal-prime intersection formula for `radical`.
- `MultiplicativeLattice.MulLatticeHom`: bundled multiplicative lattice homomorphisms preserving
  order, binary joins, binary meets, and multiplication.
- `MultiplicativeLattice.OfFrame`: canonical multiplicative lattice view of any `Order.Frame`
  with multiplication equal to binary meet `⊓`, plus concrete nontrivial witnesses on `Bool`,
  `Fin 3`, and `Bool × Bool`.
-/

@[expose] public section

namespace MultiplicativeLattice

/-! ### Core Typeclass Mixins -/

/-- A commutative unital quantale is *integral* (a Dilworth multiplicative lattice) if its
multiplicative identity `1` coincides with the top element `⊤`. -/
class IsIntegral (L : Type*) [One L] [Top L] : Prop where
  /-- The multiplicative identity equals the top element. -/
  one_eq_top : (1 : L) = ⊤

/-- Unfolding characterization of `MultiplicativeLattice.IsIntegral`. -/
@[simp, grind =]
lemma isIntegral_iff (L : Type*) [One L] [Top L] : IsIntegral L ↔ (1 : L) = ⊤ :=
  ⟨fun h ↦ h.one_eq_top, fun h ↦ ⟨h⟩⟩

/-- An element `a` of a multiplicative lattice is *nilpotent* if `a ^ n = ⊥` for some positive
natural number `n`. -/
def IsNilpotent {L : Type*} [Monoid L] [Bot L] (a : L) : Prop :=
  ∃ n : ℕ, 0 < n ∧ a ^ n = ⊥

/-- Unfolding equation for `MultiplicativeLattice.IsNilpotent`. -/
lemma isNilpotent_def {L : Type*} [Monoid L] [Bot L] (a : L) :
    IsNilpotent a = (∃ n : ℕ, 0 < n ∧ a ^ n = ⊥) := rfl

@[simp, grind =]
lemma isNilpotent_iff {L : Type*} [Monoid L] [Bot L] {a : L} :
    IsNilpotent a ↔ ∃ n : ℕ, 0 < n ∧ a ^ n = ⊥ := Iff.rfl

/-- A multiplicative lattice is *reduced* if `⊥` is its only nilpotent element. -/
class IsReduced (L : Type*) [Monoid L] [Bot L] : Prop where
  /-- Every nilpotent element equals `⊥`. -/
  eq_bot_of_pow_eq_bot : ∀ ⦃a : L⦄ ⦃n : ℕ⦄, 0 < n → a ^ n = ⊥ → a = ⊥

/-- Unfolding characterization of `MultiplicativeLattice.IsReduced`. -/
@[simp, grind =]
lemma isReduced_iff (L : Type*) [Monoid L] [Bot L] :
    IsReduced L ↔ ∀ ⦃a : L⦄ ⦃n : ℕ⦄, 0 < n → a ^ n = ⊥ → a = ⊥ :=
  ⟨fun h ↦ h.eq_bot_of_pow_eq_bot, fun h ↦ ⟨h⟩⟩

/-- Standing compactness hypotheses for compactly generated multiplicative lattices:
`L` is compactly generated, `⊤` is compact, and the product of any two compact elements is
compact. -/
class IsCompactlyGeneratedMul (L : Type*) [Mul L] [CompleteLattice L] : Prop
    extends IsCompactlyGenerated L where
  /-- The top element is compact. -/
  isCompactElement_top : IsCompactElement (⊤ : L)
  /-- Binary products of compact elements are compact. -/
  isCompactElement_mul :
    ∀ ⦃a b : L⦄, IsCompactElement a → IsCompactElement b → IsCompactElement (a * b)

/-- Unfolding characterization of `MultiplicativeLattice.IsCompactlyGeneratedMul`. -/
lemma isCompactlyGeneratedMul_iff (L : Type*) [Mul L] [CompleteLattice L] :
    IsCompactlyGeneratedMul L ↔
      IsCompactlyGenerated L ∧ IsCompactElement (⊤ : L) ∧
        ∀ ⦃a b : L⦄, IsCompactElement a → IsCompactElement b → IsCompactElement (a * b) :=
  ⟨fun h ↦ ⟨h.toIsCompactlyGenerated, h.isCompactElement_top, h.isCompactElement_mul⟩,
    fun ⟨h1, h2, h3⟩ ↦ @IsCompactlyGeneratedMul.mk L _ _ h1 h2 h3⟩

/-! ### Elementary Multiplicative Lattice Properties -/

section QuantaleMul

variable {L : Type*} [CommMonoid L] [CompleteLattice L] [IsQuantale L]

/-- Right monotonicity of multiplication in a quantale. -/
lemma mul_le_mul_right' {x y : L} (h : x ≤ y) (z : L) : x * z ≤ y * z :=
  mul_le_mul_left h z

/-- Left monotonicity of multiplication in a quantale. -/
lemma mul_le_mul_left' {x y : L} (h : x ≤ y) (z : L) : z * x ≤ z * y :=
  mul_le_mul_right h z

/-- Bimonotonicity of multiplication in a quantale. -/
lemma mul_le_mul {x y u v : L} (hxy : x ≤ y) (huv : u ≤ v) : x * u ≤ y * v :=
  mul_le_mul' hxy huv

/-- Powers are monotone in the base. -/
lemma pow_mono {x y : L} (h : x ≤ y) (n : ℕ) : x ^ n ≤ y ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact mul_le_mul ih h

end QuantaleMul

section IntegralMonoid

variable {L : Type*} [CommMonoid L] [CompleteLattice L] [IsIntegral L]

/-- In an integral multiplicative lattice, `1 = ⊤`. -/
@[simp, grind =]
lemma one_eq_top {M : Type*} [One M] [Top M] [IsIntegral M] : (1 : M) = ⊤ := IsIntegral.one_eq_top

/-- In a multiplicative lattice, `x * ⊤ = x`. -/
@[simp, grind =]
lemma mul_top (x : L) : x * ⊤ = x := by
  rw [← one_eq_top, mul_one]

/-- In a multiplicative lattice, `⊤ * x = x`. -/
@[simp, grind =]
lemma top_mul (x : L) : ⊤ * x = x := by
  rw [← one_eq_top, one_mul]

/-- In a compactly generated multiplicative lattice with products of compact elements compact,
any power of a compact element is compact. -/
lemma isCompactElement_pow [IsCompactlyGeneratedMul L] {c : L} (hc : IsCompactElement c) :
    ∀ n : ℕ, IsCompactElement (c ^ n)
  | 0 => by rw [pow_zero, one_eq_top]; exact IsCompactlyGeneratedMul.isCompactElement_top
  | n + 1 => by
    rw [pow_succ]
    exact IsCompactlyGeneratedMul.isCompactElement_mul (isCompactElement_pow hc n) hc

end IntegralMonoid

section IntegralMul

variable {L : Type*} [CommMonoid L] [CompleteLattice L] [IsQuantale L] [IsIntegral L]

/-- In a multiplicative lattice, `x * y ≤ x`. -/
lemma mul_le_left (x y : L) : x * y ≤ x := by
  calc x * y ≤ x * ⊤ := mul_le_mul_right le_top x
    _ = x * 1 := by rw [one_eq_top]
    _ = x := mul_one x

/-- In a multiplicative lattice, `x * y ≤ y`. -/
lemma mul_le_right (x y : L) : x * y ≤ y := by
  rw [mul_comm]
  exact mul_le_left y x

/-- In a multiplicative lattice, `x * y ≤ x ⊓ y`. -/
lemma mul_le_inf (x y : L) : x * y ≤ x ⊓ y :=
  le_inf (mul_le_left x y) (mul_le_right x y)

/-- Positive powers of `x` lie below `x`. -/
lemma pow_le_self (x : L) {n : ℕ} (hn : 0 < n) : x ^ n ≤ x := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ k =>
    cases k with
    | zero => simp
    | succ m =>
      rw [pow_succ]
      exact mul_le_right _ _

/-- Powers are antitone in the exponent: if `m ≤ n` then `x ^ n ≤ x ^ m`. -/
lemma pow_anti (x : L) {m n : ℕ} (h : m ≤ n) : x ^ n ≤ x ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  exact mul_le_left _ _

/-- If `a ⊔ b = ⊤` and `a ⊔ c = ⊤`, then `a ⊔ (b * c) = ⊤`. -/
lemma sup_mul_eq_top {a b c : L} (hab : a ⊔ b = ⊤) (hac : a ⊔ c = ⊤) : a ⊔ b * c = ⊤ := by
  apply top_unique
  calc (⊤ : L) = ⊤ * ⊤ := by rw [top_mul]
    _ = (a ⊔ b) * (a ⊔ c) := by rw [hab, hac]
    _ = a * (a ⊔ c) ⊔ b * (a ⊔ c) := Quantale.sup_mul_distrib
    _ = (a * a ⊔ a * c) ⊔ (b * a ⊔ b * c) := by
      rw [Quantale.mul_sup_distrib, Quantale.mul_sup_distrib]
    _ ≤ (a ⊔ a) ⊔ (a ⊔ b * c) :=
      sup_le_sup (sup_le_sup (mul_le_left _ _) (mul_le_left _ _))
        (sup_le_sup (mul_le_right _ _) le_rfl)
    _ = a ⊔ b * c := by rw [sup_idem, ← sup_assoc, sup_idem]

/-- If `a ⊔ b = ⊤` and `a ⊔ c = ⊤`, then `a ⊔ (b ⊓ c) = ⊤`. -/
lemma sup_inf_eq_top {a b c : L} (hab : a ⊔ b = ⊤) (hac : a ⊔ c = ⊤) : a ⊔ (b ⊓ c) = ⊤ :=
  top_unique ((sup_mul_eq_top hab hac).symm.le.trans (sup_le_sup_left (mul_le_inf b c) a))

/-- If `a ⊔ f i = ⊤` for all `i ∈ s`, then `a ⊔ (⨅ i ∈ s, f i) = ⊤` for a finite set `s`. -/
lemma sup_biInf_eq_top {ι : Type*} (s : Finset ι) {a : L} {f : ι → L}
    (h : ∀ i ∈ s, a ⊔ f i = ⊤) : a ⊔ (⨅ i ∈ s, f i) = ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.iInf_insert]
    exact sup_inf_eq_top (h i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- In a reduced multiplicative lattice, `x * x = ⊥` implies `x = ⊥`. -/
lemma eq_bot_of_mul_self_eq_bot {M : Type*} [Monoid M] [Bot M] [IsReduced M]
    {x : M} (hx : x * x = ⊥) : x = ⊥ :=
  IsReduced.eq_bot_of_pow_eq_bot (n := 2) (by decide) (by simpa [sq] using hx)

/-- In a reduced multiplicative lattice, `x * y = ⊥` iff `x ⊓ y = ⊥`. -/
lemma mul_eq_bot_iff_inf_eq_bot [IsReduced L] {x y : L} : x * y = ⊥ ↔ x ⊓ y = ⊥ := by
  constructor
  · intro h
    apply eq_bot_of_mul_self_eq_bot
    exact le_bot_iff.mp ((mul_le_mul inf_le_left inf_le_right).trans h.le)
  · intro h
    exact le_bot_iff.mp ((mul_le_inf x y).trans h.le)

/-- In a reduced multiplicative lattice, `x * y ^ n = ⊥` (with `n > 0`) implies `x * y = ⊥`. -/
lemma mul_eq_bot_of_mul_pow_eq_bot [IsReduced L] {x y : L} {n : ℕ} (hn : 0 < n)
    (h : x * y ^ n = ⊥) : x * y = ⊥ := by
  apply IsReduced.eq_bot_of_pow_eq_bot hn
  rw [mul_pow]
  exact le_bot_iff.mp ((mul_le_mul_right' (pow_le_self x hn) (y ^ n)).trans h.le)

end IntegralMul

/-! ### Residuals, Annihilators, and the Boolean Algebra of Annihilators -/

section ResidualDefs

variable {L : Type*} [Semigroup L] [CompleteLattice L]

/-- The residual `(a : b)` of `a` by `b` in a multiplicative lattice, defined as
`sSup {x | x * b ≤ a}`. -/
def residual (a b : L) : L := Quantale.leftMulResiduation b a

/-- Unfolding equation for `MultiplicativeLattice.residual`. -/
lemma residual_def (a b : L) : residual a b = sSup {x : L | x * b ≤ a} := rfl

/-- The annihilator `a⊥` of an element `a` in a multiplicative lattice, defined as
`sSup {x | x * a = ⊥}`. -/
def ann (a : L) : L := residual ⊥ a

/-- Unfolding equation for `MultiplicativeLattice.ann` in terms of `residual`. -/
lemma ann_eq_residual (a : L) : ann a = residual ⊥ a := rfl

/-- Unfolding equation for `MultiplicativeLattice.ann` as a supremum. -/
lemma ann_def (a : L) : ann a = sSup {x : L | x * a = ⊥} := by
  change sSup {x : L | x * a ≤ ⊥} = sSup {x : L | x * a = ⊥}
  congr 1
  ext x
  exact le_bot_iff

variable [IsQuantale L]

/-- Adjunction law for the residual: `x ≤ residual a b ↔ x * b ≤ a`. -/
@[simp, grind =]
lemma le_residual_iff {x a b : L} : x ≤ residual a b ↔ x * b ≤ a :=
  Quantale.leftMulResiduation_le_iff_mul_le

/-- Counit of residuation: `residual a b * b ≤ a`. -/
lemma residual_mul_le (a b : L) : residual a b * b ≤ a :=
  le_residual_iff.mp le_rfl

/-- Adjunction characterization of the annihilator: `x ≤ ann a ↔ x * a = ⊥`. -/
@[simp, grind =]
lemma le_ann_iff {x a : L} : x ≤ ann a ↔ x * a = ⊥ := by
  rw [ann_eq_residual, le_residual_iff, le_bot_iff]

/-- `ann a * a = ⊥`. -/
@[simp, grind =]
lemma ann_mul_self (a : L) : ann a * a = ⊥ :=
  le_ann_iff.mp le_rfl

/-- The annihilator of `⊥` is `⊤`. -/
@[simp, grind =]
lemma ann_bot : ann (⊥ : L) = ⊤ :=
  top_unique (le_ann_iff.mpr Quantale.mul_bot)

end ResidualDefs

section CommResidualAnn

variable {L : Type*} [CommMonoid L] [CompleteLattice L] [IsQuantale L]

/-- Symmetry form of counit: `b * residual a b ≤ a`. -/
lemma mul_residual_le (a b : L) : b * residual a b ≤ a := by
  rw [mul_comm]
  exact residual_mul_le a b

/-- Residual is monotone in its first argument and antitone in its second argument. -/
lemma residual_mono_anti {a₁ a₂ b₁ b₂ : L} (ha : a₁ ≤ a₂) (hb : b₂ ≤ b₁) :
    residual a₁ b₁ ≤ residual a₂ b₂ :=
  le_residual_iff.mpr ((mul_le_mul le_rfl hb).trans ((residual_mul_le a₁ b₁).trans ha))

/-- Currying identity for residuals: `residual (residual a b) c = residual a (b * c)`. -/
lemma residual_residual (a b c : L) : residual (residual a b) c = residual a (b * c) :=
  le_antisymm
    (le_residual_iff.mpr (by
      rw [mul_comm b c, ← mul_assoc]
      exact le_residual_iff.mp (le_residual_iff.mp le_rfl)))
    (le_residual_iff.mpr (le_residual_iff.mpr (by
      rw [mul_assoc, mul_comm c b]
      exact residual_mul_le a (b * c))))

/-- Residual distributes over arbitrary infima in its first argument. -/
lemma residual_iInf {ι : Type*} (a : ι → L) (b : L) :
    residual (⨅ i, a i) b = ⨅ i, residual (a i) b :=
  le_antisymm
    (le_iInf fun i ↦ residual_mono_anti (iInf_le a i) le_rfl)
    (le_residual_iff.mpr (le_iInf fun i ↦
      (mul_le_mul_right' (iInf_le _ i) b).trans (residual_mul_le (a i) b)))

/-- Residual turns arbitrary suprema in its second argument into infima. -/
lemma residual_iSup {ι : Type*} (a : L) (b : ι → L) :
    residual a (⨆ i, b i) = ⨅ i, residual a (b i) :=
  le_antisymm
    (le_iInf fun i ↦ residual_mono_anti le_rfl (le_iSup b i))
    (le_residual_iff.mpr (by
      rw [Quantale.mul_iSup_distrib]
      exact iSup_le fun i ↦
        (mul_le_mul_right' (iInf_le _ i) (b i)).trans (residual_mul_le a (b i))))

/-- Symmetric characterization of the annihilator: `x ≤ ann a ↔ a * x = ⊥`. -/
lemma le_ann_iff_mul_eq_bot {x a : L} : x ≤ ann a ↔ a * x = ⊥ := by
  rw [le_ann_iff, mul_comm]

/-- `a * ann a = ⊥`. -/
@[simp, grind =]
lemma mul_ann_self (a : L) : a * ann a = ⊥ := by
  rw [mul_comm, ann_mul_self]

/-- Annihilator is antitone: `a ≤ b → ann b ≤ ann a`. -/
lemma ann_anti {a b : L} (h : a ≤ b) : ann b ≤ ann a :=
  residual_mono_anti le_rfl h

/-- Double annihilator is inflationary: `a ≤ ann (ann a)`. -/
lemma le_ann_ann (a : L) : a ≤ ann (ann a) :=
  le_ann_iff.mpr (mul_ann_self a)

/-- Triple annihilator collapses: `ann (ann (ann a)) = ann a`. -/
@[simp, grind =]
lemma ann_ann_ann (a : L) : ann (ann (ann a)) = ann a :=
  le_antisymm (ann_anti (le_ann_ann a)) (le_ann_ann (ann a))

/-- Symmetry of the annihilator relation: `x ≤ ann y ↔ y ≤ ann x`. -/
lemma le_ann_comm {x y : L} : x ≤ ann y ↔ y ≤ ann x := by
  rw [le_ann_iff, mul_comm, ← le_ann_iff]

/-- Double annihilator is monotone. -/
lemma ann_ann_mono {a b : L} (h : a ≤ b) : ann (ann a) ≤ ann (ann b) :=
  ann_anti (ann_anti h)

/-- Annihilator of a supremum is the infimum of annihilators. -/
lemma ann_iSup {ι : Type*} (f : ι → L) : ann (⨆ i, f i) = ⨅ i, ann (f i) :=
  residual_iSup ⊥ f

/-- Annihilator of a binary join is the binary meet of annihilators. -/
lemma ann_sup (a b : L) : ann (a ⊔ b) = ann a ⊓ ann b := by
  apply le_antisymm
  · exact le_inf (ann_anti le_sup_left) (ann_anti le_sup_right)
  · rw [le_ann_iff, Quantale.mul_sup_distrib, sup_eq_bot_iff]
    exact ⟨le_ann_iff.mp inf_le_left, le_ann_iff.mp inf_le_right⟩

/-- Monotonicity of annihilators under multiplication: `ann a ≤ ann b → ann (a * c) ≤ ann (b * c)`.
-/
lemma ann_mul_le_ann_mul {a b : L} (h : ann a ≤ ann b) (c : L) :
    ann (a * c) ≤ ann (b * c) := by
  rw [le_ann_iff]
  have h1 : ann (a * c) * c ≤ ann a :=
    le_ann_iff.mpr (by rw [mul_assoc, mul_comm c a]; exact ann_mul_self _)
  have h2 : ann (a * c) * c * b = ⊥ := le_ann_iff.mp (h1.trans h)
  rwa [mul_assoc, mul_comm c b] at h2

/-- Annihilator of a product via double annihilator: `ann (a * b) = ann (ann (ann a) * b)`. -/
lemma ann_ann_ann_mul (a b : L) : ann (ann (ann a) * b) = ann (a * b) := by
  apply le_antisymm
  · exact ann_anti (mul_le_mul_right' (le_ann_ann a) b)
  · exact ann_mul_le_ann_mul (by rw [ann_ann_ann]) b

end CommResidualAnn

section ResidualAnn

variable {L : Type*} [CommMonoid L] [CompleteLattice L] [IsQuantale L] [IsIntegral L]

/-- The annihilator of `⊤` is `⊥`. -/
@[simp, grind =]
lemma ann_top : ann (⊤ : L) = ⊥ :=
  le_bot_iff.mp (by simpa [mul_top] using (ann_mul_self (⊤ : L)).le)

/-- Double annihilator of `⊥` is `⊥`. -/
lemma ann_ann_bot : ann (ann (⊥ : L)) = ⊥ := by
  rw [ann_bot, ann_top]

/-- Double annihilator of `⊤` is `⊤`. -/
lemma ann_ann_top : ann (ann (⊤ : L)) = ⊤ := by
  rw [ann_top, ann_bot]

/-- Double annihilator of a product equals the infimum of double annihilators:
`ann (ann a) ⊓ ann (ann b) = ann (ann (a * b))` in a reduced multiplicative lattice. -/
lemma ann_ann_mul_eq_inf [IsReduced L] (a b : L) :
    ann (ann a) ⊓ ann (ann b) = ann (ann (a * b)) := by
  apply le_antisymm
  · rw [le_ann_iff]
    have h1 : (ann (ann a) ⊓ ann (ann b)) * ann (a * b) ≤ ann a := by
      rw [le_ann_iff]
      have h2 : a * ann (a * b) ≤ ann b :=
        le_ann_iff.mpr (by rw [mul_comm, ← mul_assoc, mul_comm b a]; exact mul_ann_self (a * b))
      have h3 : (ann (ann a) ⊓ ann (ann b)) * (a * ann (a * b)) ≤ ann (ann b) * ann b :=
        mul_le_mul inf_le_right h2
      rw [ann_mul_self] at h3
      have h4 : (ann (ann a) ⊓ ann (ann b)) * ann (a * b) * a =
          (ann (ann a) ⊓ ann (ann b)) * (a * ann (a * b)) := by
        rw [mul_assoc, mul_comm (ann (a * b)) a]
      rw [h4]
      exact le_bot_iff.mp h3
    have h5 : (ann (ann a) ⊓ ann (ann b)) * ann (a * b) ≤ ann (ann a) :=
      (mul_le_left _ _).trans inf_le_left
    exact le_bot_iff.mp ((mul_eq_bot_iff_inf_eq_bot.mp (ann_mul_self (ann a))).symm ▸
      le_inf h5 h1)
  · exact le_inf (ann_ann_mono (mul_le_left a b)) (ann_ann_mono (mul_le_right a b))

/-- In a reduced multiplicative lattice, `ann (a * b) = ann (a ⊓ b)`. -/
lemma ann_mul_eq_ann_inf [IsReduced L] (a b : L) : ann (a * b) = ann (a ⊓ b) := by
  apply le_antisymm
  · rw [le_ann_iff]
    have hle : (ann (a * b) * (a ⊓ b)) * (ann (a * b) * (a ⊓ b)) ≤ ann (a * b) * (a * b) := by
      calc (ann (a * b) * (a ⊓ b)) * (ann (a * b) * (a ⊓ b))
        _ ≤ (ann (a * b) * a) * b :=
          mul_le_mul (mul_le_mul_left' inf_le_left _) ((mul_le_right _ _).trans inf_le_right)
        _ = ann (a * b) * (a * b) := mul_assoc _ _ _
    rw [ann_mul_self] at hle
    exact eq_bot_of_mul_self_eq_bot (le_bot_iff.mp hle)
  · exact ann_anti (mul_le_inf a b)

/-- In a reduced multiplicative lattice, `ann (a ^ n) = ann a` for `n > 0`. -/
lemma ann_pow [IsReduced L] (a : L) {n : ℕ} (hn : 0 < n) : ann (a ^ n) = ann a := by
  apply le_antisymm
  · rw [le_ann_iff]
    exact mul_eq_bot_of_mul_pow_eq_bot hn (ann_mul_self (a ^ n))
  · exact ann_anti (pow_le_self a hn)

/-- In an integral multiplicative lattice, `ann a = ⊤ ↔ a = ⊥`. -/
lemma ann_eq_top_iff {a : L} : ann a = ⊤ ↔ a = ⊥ := by
  constructor
  · intro h
    have hmul : ⊤ * a = ⊥ := by rw [← h]; exact ann_mul_self a
    rwa [top_mul] at hmul
  · rintro rfl; exact ann_bot

/-- In an integral multiplicative lattice, `ann (ann a) = ⊥ ↔ a = ⊥`. -/
lemma ann_ann_eq_bot_iff {a : L} : ann (ann a) = ⊥ ↔ a = ⊥ :=
  ⟨fun h ↦ le_bot_iff.mp ((le_ann_ann a).trans h.le), fun h ↦ by rw [h, ann_ann_bot]⟩

/-- In a reduced multiplicative lattice, `a ⊓ ann a = ⊥`. -/
lemma inf_ann_self [IsReduced L] (a : L) : a ⊓ ann a = ⊥ :=
  mul_eq_bot_iff_inf_eq_bot.mp (mul_ann_self a)

/-- In a reduced multiplicative lattice, `ann a ⊓ a = ⊥`. -/
lemma ann_inf_self [IsReduced L] (a : L) : ann a ⊓ a = ⊥ := by
  rw [inf_comm, inf_ann_self]

end ResidualAnn

/-- The set `Annihilator L` of annihilator elements of `L`:
`{x : L // ann (ann x) = x}` (equivalently `{x : L // ∃ a : L, x = ann a}`). -/
def Annihilator (L : Type*) [Semigroup L] [CompleteLattice L] : Type _ :=
  {x : L // ann (ann x) = x}

namespace Annihilator

variable {L : Type*}

/-- Underlying element of an annihilator element. -/
@[coe]
def val [Semigroup L] [CompleteLattice L] (x : Annihilator L) : L := x.1

instance [Semigroup L] [CompleteLattice L] : CoeOut (Annihilator L) L := ⟨val⟩

@[ext]
lemma ext [Semigroup L] [CompleteLattice L] {x y : Annihilator L} (h : x.1 = y.1) :
    x = y := Subtype.ext h

/-- Membership characterization: `x` is in `Annihilator L` iff `x = ann a` for some `a`. -/
lemma mem_iff_exists_ann [CommMonoid L] [CompleteLattice L] [IsQuantale L] {x : L} :
    ann (ann x) = x ↔ ∃ a : L, x = ann a :=
  ⟨fun h ↦ ⟨ann x, h.symm⟩, fun ⟨a, ha⟩ ↦ by rw [ha, ann_ann_ann]⟩

/-- Membership characterization: `x` is in `Annihilator L` iff `x = ann (ann y)` for some `y`. -/
lemma mem_iff_exists_ann_ann [CommMonoid L] [CompleteLattice L] [IsQuantale L] {x : L} :
    ann (ann x) = x ↔ ∃ y : L, x = ann (ann y) :=
  ⟨fun h ↦ ⟨x, h.symm⟩, fun ⟨y, hy⟩ ↦ by rw [hy, ann_ann_ann]⟩

/-- The canonical projection `a ↦ ann (ann a)` into `Annihilator L`. -/
def of [CommMonoid L] [CompleteLattice L] [IsQuantale L] (a : L) : Annihilator L :=
  ⟨ann (ann a), by rw [ann_ann_ann]⟩

@[simp, grind =]
lemma of_val [CommMonoid L] [CompleteLattice L] [IsQuantale L] (a : L) :
    (of a).1 = ann (ann a) := rfl

instance [Semigroup L] [CompleteLattice L] : PartialOrder (Annihilator L) :=
  Subtype.partialOrder _

@[simp, norm_cast]
lemma coe_le_coe [Semigroup L] [CompleteLattice L] {x y : Annihilator L} :
    x.1 ≤ y.1 ↔ x ≤ y := Iff.rfl

section Instances

variable [CommMonoid L] [CompleteLattice L] [IsQuantale L] [IsIntegral L]

/-- In a reduced multiplicative lattice, `Annihilator L` is a `CompleteLattice` with inherited
order and meets, and joins given by `ann (ann (sSup _))`. -/
instance instCompleteLattice [IsReduced L] : CompleteLattice (Annihilator L) where
  le := (· ≤ ·)
  lt := (· < ·)
  le_refl := le_refl
  le_trans := @le_trans (Annihilator L) _
  lt_iff_le_not_ge := @lt_iff_le_not_ge (Annihilator L) _
  le_antisymm := @le_antisymm (Annihilator L) _
  bot := ⟨⊥, ann_ann_bot⟩
  top := ⟨⊤, ann_ann_top⟩
  bot_le _ := bot_le
  le_top _ := le_top
  inf x y := ⟨x.1 ⊓ y.1, by
    have hx : ann (ann x.1) = x.1 := x.2
    have hy : ann (ann y.1) = y.1 := y.2
    calc ann (ann (x.1 ⊓ y.1)) = ann (ann (x.1 * y.1)) := by rw [ann_mul_eq_ann_inf]
      _ = ann (ann x.1) ⊓ ann (ann y.1) := (ann_ann_mul_eq_inf x.1 y.1).symm
      _ = x.1 ⊓ y.1 := by rw [hx, hy]⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf
  sup x y := of (x.1 ⊔ y.1)
  le_sup_left x y := le_sup_left.trans (le_ann_ann (x.1 ⊔ y.1))
  le_sup_right x y := le_sup_right.trans (le_ann_ann (x.1 ⊔ y.1))
  sup_le x y z hxz hyz := by
    change ann (ann (x.1 ⊔ y.1)) ≤ z.1
    rw [← z.2]
    exact ann_ann_mono (sup_le hxz hyz)
  sInf S := ⟨sInf (Subtype.val '' S), by
    apply le_antisymm _ (le_ann_ann _)
    refine le_sInf ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [← x.2]
    exact ann_ann_mono (sInf_le ⟨x, hx, rfl⟩)⟩
  isGLB_sInf S := ⟨fun x hx ↦ sInf_le ⟨x, hx, rfl⟩,
    fun z hz ↦ le_sInf (by rintro _ ⟨x, hx, rfl⟩; exact hz hx)⟩
  sSup S := of (sSup (Subtype.val '' S))
  isLUB_sSup S :=
    ⟨fun x hx ↦
        (le_sSup (Set.mem_image_of_mem Subtype.val hx)).trans (le_ann_ann _),
      fun z hz ↦ by
        change ann (ann (sSup (Subtype.val '' S))) ≤ z.1
        rw [← z.2]
        exact ann_ann_mono (sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact hz hx))⟩

/-- In a reduced multiplicative lattice, `Annihilator L` is a `CompleteBooleanAlgebra` with
complement `xᶜ = ann x`. -/
instance instCompleteBooleanAlgebra [IsReduced L] : CompleteBooleanAlgebra (Annihilator L) where
  __ := instCompleteLattice
  compl x := ⟨ann x.1, ann_ann_ann x.1⟩
  sdiff x y := x ⊓ ⟨ann y.1, ann_ann_ann y.1⟩
  himp x y := of (ann x.1 ⊔ y.1)
  le_sup_inf x y z := by
    change ann (ann (x.1 ⊔ y.1)) ⊓ ann (ann (x.1 ⊔ z.1)) ≤ ann (ann (x.1 ⊔ (y.1 ⊓ z.1)))
    rw [ann_ann_mul_eq_inf]
    apply ann_ann_mono
    rw [Quantale.sup_mul_distrib, Quantale.mul_sup_distrib, Quantale.mul_sup_distrib]
    refine sup_le (sup_le (mul_le_left x.1 x.1 |>.trans le_sup_left)
      (mul_le_left x.1 z.1 |>.trans le_sup_left))
      (sup_le (mul_le_right y.1 x.1 |>.trans le_sup_left)
        ((mul_le_inf y.1 z.1).trans le_sup_right))
  inf_compl_le_bot x := by
    change x.1 ⊓ ann x.1 ≤ ⊥
    exact (inf_ann_self x.1).le
  top_le_sup_compl x := by
    change ⊤ ≤ ann (ann (x.1 ⊔ ann x.1))
    rw [ann_sup, inf_ann_self, ann_bot]
  sdiff_eq _ _ := rfl
  himp_eq x y := by
    ext
    change ann (ann (ann x.1 ⊔ y.1)) = ann (ann (y.1 ⊔ ann x.1))
    rw [sup_comm]

end Instances

end Annihilator

/-! ### Spectral Elements, Radicals, and Domains -/

section OrderSpectrum

variable {L : Type*} [CompleteLattice L]

/-- An element `x` is *proper* if `x < ⊤`. -/
def IsProper (x : L) : Prop := x < ⊤

/-- Unfolding equation for `MultiplicativeLattice.IsProper`. -/
lemma isProper_def (x : L) : IsProper x = (x < ⊤) := rfl

@[simp, grind =]
lemma isProper_iff {x : L} : IsProper x ↔ x < ⊤ := Iff.rfl

/-- An element `m` is *maximal* if `m < ⊤` and there is no element strictly between `m` and `⊤`
(equivalently `IsCoatom m`). -/
def IsMaximal (m : L) : Prop := IsProper m ∧ ∀ x : L, m ≤ x → x < ⊤ → m = x

/-- Unfolding equation for `MultiplicativeLattice.IsMaximal`. -/
lemma isMaximal_def (m : L) : IsMaximal m = (IsProper m ∧ ∀ x : L, m ≤ x → x < ⊤ → m = x) := rfl

@[simp, grind =]
lemma isMaximal_iff {m : L} : IsMaximal m ↔ m < ⊤ ∧ ∀ x : L, m ≤ x → x < ⊤ → m = x := Iff.rfl

/-- `IsMaximal m` is equivalent to Mathlib's `IsCoatom m`. -/
lemma isMaximal_iff_isCoatom {m : L} : IsMaximal m ↔ IsCoatom m := by
  constructor
  · rintro ⟨hm, hmax⟩
    refine ⟨hm.ne, fun x hmx ↦ ?_⟩
    by_contra hx
    have hxlt : x < ⊤ := lt_top_iff_ne_top.mpr hx
    exact hmx.ne (hmax x hmx.le hxlt)
  · intro hm
    refine ⟨lt_top_iff_ne_top.mpr hm.1, fun x hmx hxlt ↦ ?_⟩
    rcases eq_or_lt_of_le hmx with h | h
    · exact h
    · exact absurd (hm.2 x h) hxlt.ne

/-- If `m` is maximal and `x` is not below `m`, then `x ⊔ m = ⊤`. -/
lemma IsMaximal.sup_eq_top_of_not_le {m x : L} (hm : IsMaximal m) (hx : ¬ x ≤ m) :
    x ⊔ m = ⊤ := by
  by_contra htop
  have hlt : x ⊔ m < ⊤ := lt_top_iff_ne_top.mpr htop
  have heq : m = x ⊔ m := hm.2 (x ⊔ m) le_sup_right hlt
  exact hx (heq ▸ le_sup_left)

/-- An element `s` is *meet-irreducible* if `x ⊓ y = s` implies `x = s` or `y = s`. -/
def IsMeetIrreducible (s : L) : Prop := ∀ x y : L, x ⊓ y = s → x = s ∨ y = s

/-- Unfolding equation for `MultiplicativeLattice.IsMeetIrreducible`. -/
lemma isMeetIrreducible_def (s : L) :
    IsMeetIrreducible s = (∀ x y : L, x ⊓ y = s → x = s ∨ y = s) := rfl

@[simp, grind =]
lemma isMeetIrreducible_iff {s : L} :
    IsMeetIrreducible s ↔ ∀ x y : L, x ⊓ y = s → x = s ∨ y = s := Iff.rfl

/-- Mathlib's `InfIrred s` is equivalent to `IsProper s ∧ IsMeetIrreducible s`. -/
lemma infIrred_iff_isProper_and_isMeetIrreducible {s : L} :
    InfIrred s ↔ IsProper s ∧ IsMeetIrreducible s := by
  simp [InfIrred, IsProper, IsMeetIrreducible, isMax_iff_eq_top, lt_top_iff_ne_top]

/-- An element `s` is *meet-prime* if `x ⊓ y ≤ s` implies `x ≤ s` or `y ≤ s`. -/
def IsMeetPrime (s : L) : Prop := ∀ x y : L, x ⊓ y ≤ s → x ≤ s ∨ y ≤ s

/-- Unfolding equation for `MultiplicativeLattice.IsMeetPrime`. -/
lemma isMeetPrime_def (s : L) :
    IsMeetPrime s = (∀ x y : L, x ⊓ y ≤ s → x ≤ s ∨ y ≤ s) := rfl

@[simp, grind =]
lemma isMeetPrime_iff {s : L} :
    IsMeetPrime s ↔ ∀ x y : L, x ⊓ y ≤ s → x ≤ s ∨ y ≤ s := Iff.rfl

/-- Mathlib's `InfPrime s` is equivalent to `IsProper s ∧ IsMeetPrime s`. -/
lemma infPrime_iff_isProper_and_isMeetPrime {s : L} :
    InfPrime s ↔ IsProper s ∧ IsMeetPrime s := by
  simp [InfPrime, IsProper, IsMeetPrime, isMax_iff_eq_top, lt_top_iff_ne_top]

/-- Every meet-prime element is meet-irreducible. -/
lemma IsMeetPrime.isMeetIrreducible {s : L} (hs : IsMeetPrime s) : IsMeetIrreducible s :=
  fun x y hxy ↦ (hs x y hxy.le).imp
    (fun hx ↦ le_antisymm hx (hxy ▸ inf_le_left))
    (fun hy ↦ le_antisymm hy (hxy ▸ inf_le_right))

/-- In a frame (in particular, any complete distributive lattice), meet-irreducibility and
meet-primality coincide. -/
lemma isMeetIrreducible_iff_isMeetPrime {M : Type*} [Order.Frame M] {s : M} :
    IsMeetIrreducible s ↔ IsMeetPrime s := by
  refine ⟨fun hs x y hxy ↦ ?_, IsMeetPrime.isMeetIrreducible⟩
  have hmeet : (s ⊔ x) ⊓ (s ⊔ y) = s := by
    rw [← sup_inf_left, sup_of_le_left hxy]
  rcases hs (s ⊔ x) (s ⊔ y) hmeet with hx | hy
  · exact Or.inl (le_sup_right.trans hx.le)
  · exact Or.inr (le_sup_right.trans hy.le)

/-- Existence of maximal elements (Krull's lemma): if `⊤` is compact in `L`, then every proper
element `a < ⊤` lies below some maximal element `m`. -/
theorem exists_isMaximal_le (htop : IsCompactElement (⊤ : L)) {a : L} (ha : IsProper a) :
    ∃ m : L, IsMaximal m ∧ a ≤ m := by
  have : IsCoatomic L := CompleteLattice.coatomic_of_top_compact htop
  rcases IsCoatomic.eq_top_or_exists_le_coatom a with h | ⟨m, hm, ham⟩
  · exact absurd h ha.ne
  · exact ⟨m, isMaximal_iff_isCoatom.mpr hm, ham⟩

/-- The *Jacobson radical* of `L` is the infimum of all maximal elements of `L`. -/
def jacobsonRadical (M : Type*) [CompleteLattice M] : M :=
  sInf {m : M | IsMaximal m}

/-- Unfolding equation for `MultiplicativeLattice.jacobsonRadical`. -/
lemma jacobsonRadical_def (M : Type*) [CompleteLattice M] :
    jacobsonRadical M = sInf {m : M | IsMaximal m} := rfl

/-- A complete lattice `L` is *semisimple* if its Jacobson radical is `⊥`. -/
def IsSemisimple (M : Type*) [CompleteLattice M] : Prop :=
  jacobsonRadical M = ⊥

/-- Unfolding equation for `MultiplicativeLattice.IsSemisimple`. -/
lemma isSemisimple_def (M : Type*) [CompleteLattice M] :
    IsSemisimple M = (jacobsonRadical M = ⊥) := rfl

@[simp, grind =]
lemma isSemisimple_iff : IsSemisimple L ↔ jacobsonRadical L = ⊥ := Iff.rfl

end OrderSpectrum

section MonoidSpectrum

variable {L : Type*} [CommMonoid L] [CompleteLattice L]

/-- An element `p` is *prime* if `p < ⊤` and whenever `x * y ≤ p`, either `x ≤ p` or `y ≤ p`. -/
def IsPrime (p : L) : Prop := IsProper p ∧ ∀ x y : L, x * y ≤ p → x ≤ p ∨ y ≤ p

/-- Unfolding equation for `MultiplicativeLattice.IsPrime`. -/
lemma isPrime_def (p : L) :
    IsPrime p = (IsProper p ∧ ∀ x y : L, x * y ≤ p → x ≤ p ∨ y ≤ p) := rfl

@[simp, grind =]
lemma isPrime_iff {p : L} : IsPrime p ↔ p < ⊤ ∧ ∀ x y : L, x * y ≤ p → x ≤ p ∨ y ≤ p := Iff.rfl

/-- An element `p` is a *minimal prime* if `p` is prime and no prime element lies strictly below
`p`. -/
def IsMinimalPrime (p : L) : Prop := IsPrime p ∧ ∀ q : L, IsPrime q → q < p → False

/-- Unfolding equation for `MultiplicativeLattice.IsMinimalPrime`. -/
lemma isMinimalPrime_def (p : L) :
    IsMinimalPrime p = (IsPrime p ∧ ∀ q : L, IsPrime q → q < p → False) := rfl

@[simp, grind =]
lemma isMinimalPrime_iff {p : L} :
    IsMinimalPrime p ↔ IsPrime p ∧ ∀ q : L, IsPrime q → q ≤ p → q = p := by
  constructor
  · rintro ⟨hp, hmin⟩
    exact ⟨hp, fun q hq hqp ↦ eq_of_le_of_not_lt hqp (hmin q hq)⟩
  · rintro ⟨hp, hmin⟩
    exact ⟨hp, fun q hq hqp ↦ hqp.ne (hmin q hq hqp.le)⟩

/-- An element `p` is a *minimal prime over* `a` if `p` is prime, `a ≤ p`, and there is no prime
`q` with `a ≤ q < p`. -/
def IsMinimalPrimeOver (a p : L) : Prop :=
  IsPrime p ∧ a ≤ p ∧ ∀ q : L, IsPrime q → a ≤ q → q ≤ p → q = p

/-- Unfolding equation for `MultiplicativeLattice.IsMinimalPrimeOver`. -/
lemma isMinimalPrimeOver_def (a p : L) :
    IsMinimalPrimeOver a p = (IsPrime p ∧ a ≤ p ∧ ∀ q : L, IsPrime q → a ≤ q → q ≤ p → q = p) :=
  rfl

@[simp, grind =]
lemma isMinimalPrimeOver_iff {a p : L} :
    IsMinimalPrimeOver a p ↔ IsPrime p ∧ a ≤ p ∧ ∀ q : L, IsPrime q → a ≤ q → q ≤ p → q = p :=
  Iff.rfl

/-- An element `q` is *semiprime* if `x ^ 2 ≤ q` implies `x ≤ q`. -/
def IsSemiprime (q : L) : Prop := ∀ x : L, x ^ 2 ≤ q → x ≤ q

/-- Unfolding equation for `MultiplicativeLattice.IsSemiprime`. -/
lemma isSemiprime_def (q : L) : IsSemiprime q = (∀ x : L, x ^ 2 ≤ q → x ≤ q) := rfl

@[simp, grind =]
lemma isSemiprime_iff {q : L} : IsSemiprime q ↔ ∀ x : L, x ^ 2 ≤ q → x ≤ q := Iff.rfl

/-- An element `x` is a *zero divisor* if there exists `y ≠ ⊥` such that `x * y = ⊥`. -/
def IsZeroDivisor (x : L) : Prop := ∃ y : L, y ≠ ⊥ ∧ x * y = ⊥

/-- Unfolding equation for `MultiplicativeLattice.IsZeroDivisor`. -/
lemma isZeroDivisor_def (x : L) : IsZeroDivisor x = (∃ y : L, y ≠ ⊥ ∧ x * y = ⊥) := rfl

@[simp, grind =]
lemma isZeroDivisor_iff {x : L} : IsZeroDivisor x ↔ ∃ y : L, y ≠ ⊥ ∧ x * y = ⊥ := Iff.rfl

/-- A multiplicative lattice `L` is a *domain* if it has no nonzero zero divisor. -/
def IsDomain (M : Type*) [CommMonoid M] [CompleteLattice M] : Prop :=
  ∀ x : M, IsZeroDivisor x → x = ⊥

/-- Unfolding equation for `MultiplicativeLattice.IsDomain`. -/
lemma isDomain_def (M : Type*) [CommMonoid M] [CompleteLattice M] :
    IsDomain M = (∀ x : M, IsZeroDivisor x → x = ⊥) := rfl

@[simp, grind =]
lemma isDomain_iff : IsDomain L ↔ ∀ x y : L, x * y = ⊥ → x = ⊥ ∨ y = ⊥ := by
  constructor
  · intro h x y hxy
    by_cases hy : y = ⊥
    · exact Or.inr hy
    · exact Or.inl (h x ⟨y, hy, hxy⟩)
  · rintro h x ⟨y, hy, hxy⟩
    exact (h x y hxy).resolve_right hy

/-- Every domain is reduced. -/
lemma IsDomain.isReduced (hL : IsDomain L) : IsReduced L := by
  refine ⟨fun a n hn hpow ↦ ?_⟩
  induction n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ k ih =>
    cases k with
    | zero => simpa using hpow
    | succ m =>
      rw [pow_succ] at hpow
      rcases isDomain_iff.mp hL _ _ hpow with h | h
      · exact ih (Nat.succ_pos m) h
      · exact h

/-- The *radical* `√x` of an element `x` in `L`, defined as the supremum of all compact elements
`y` such that `y ^ n ≤ x` for some `n > 0`. -/
def radical (x : L) : L :=
  sSup {y : L | IsCompactElement y ∧ ∃ n : ℕ, 0 < n ∧ y ^ n ≤ x}

/-- Unfolding equation for `MultiplicativeLattice.radical`. -/
lemma radical_def (x : L) :
    radical x = sSup {y : L | IsCompactElement y ∧ ∃ n : ℕ, 0 < n ∧ y ^ n ≤ x} := rfl

/-- An element `x` is a *radical element* if `x = radical x`. -/
def IsRadical (x : L) : Prop := x = radical x

/-- Unfolding equation for `MultiplicativeLattice.IsRadical`. -/
lemma isRadical_def (x : L) : IsRadical x = (x = radical x) := rfl

@[simp, grind =]
lemma isRadical_iff {x : L} : IsRadical x ↔ x = radical x := Iff.rfl

/-- In a compactly generated multiplicative lattice, `x ≤ radical x`. -/
lemma le_radical [IsCompactlyGenerated L] (x : L) : x ≤ radical x := by
  rw [← sSup_compact_le_eq x]
  refine sSup_le ?_
  rintro c ⟨hc, hcx⟩
  exact le_sSup ⟨hc, 1, Nat.one_pos, by simpa using hcx⟩

/-- `radical` is monotone. -/
lemma radical_mono {x y : L} (h : x ≤ y) : radical x ≤ radical y :=
  sSup_le_sSup fun _ ⟨hc, n, hn, hpow⟩ ↦ ⟨hc, n, hn, hpow.trans h⟩

end MonoidSpectrum

section SpectrumTheorems

variable {L : Type*} [CommMonoid L] [CompleteLattice L] [IsQuantale L] [IsIntegral L]

/-- Every maximal element of a multiplicative lattice is prime. -/
lemma IsMaximal.isPrime {m : L} (hm : IsMaximal m) : IsPrime m := by
  refine ⟨hm.1, fun x y hxy ↦ ?_⟩
  by_contra h
  push Not at h
  have hx : x ⊔ m = ⊤ := hm.sup_eq_top_of_not_le h.1
  have hy : y ⊔ m = ⊤ := hm.sup_eq_top_of_not_le h.2
  have htop : (⊤ : L) ≤ m := by
    calc (⊤ : L) = ⊤ * ⊤ := (top_mul ⊤).symm
      _ = (x ⊔ m) * (y ⊔ m) := by rw [hx, hy]
      _ = (x * y ⊔ x * m) ⊔ (m * y ⊔ m * m) := by
        rw [Quantale.sup_mul_distrib, Quantale.mul_sup_distrib, Quantale.mul_sup_distrib]
      _ ≤ (m ⊔ m) ⊔ (m ⊔ m) :=
        sup_le_sup (sup_le_sup hxy (mul_le_right x m))
          (sup_le_sup (mul_le_left m y) (mul_le_left m m))
      _ = m := by simp
  exact hm.1.not_ge htop

/-- In a prime element `p`, `x ^ n ≤ p` implies `x ≤ p` (for any `n : ℕ`). -/
lemma IsPrime.le_of_pow_le {M : Type*} [CommMonoid M] [CompleteLattice M] [IsIntegral M]
    {p x : M} (hp : IsPrime p) {n : ℕ} (h : x ^ n ≤ p) : x ≤ p := by
  induction n with
  | zero =>
    rw [pow_zero, one_eq_top] at h
    exact absurd h hp.1.not_ge
  | succ k ih =>
    rw [pow_succ] at h
    exact (hp.2 _ _ h).elim ih id

/-- Every prime element is semiprime. -/
lemma IsPrime.isSemiprime {M : Type*} [CommMonoid M] [CompleteLattice M] [IsIntegral M]
    {p : M} (hp : IsPrime p) : IsSemiprime p :=
  fun _ hx ↦ hp.le_of_pow_le hx

/-- In a domain, `ann a = ⊥` for every `a ≠ ⊥`. -/
lemma IsDomain.ann_eq_bot {M : Type*} [CommMonoid M] [CompleteLattice M] [IsQuantale M]
    (hM : IsDomain M) {a : M} (ha : a ≠ ⊥) : ann a = ⊥ := by
  rcases isDomain_iff.mp hM a (ann a) (mul_ann_self a) with h | h
  · exact absurd h ha
  · exact h

/-- In a domain, `ann (ann a) = ⊤` for every `a ≠ ⊥`. -/
lemma IsDomain.ann_ann_eq_top {M : Type*} [CommMonoid M] [CompleteLattice M] [IsQuantale M]
    (hM : IsDomain M) {a : M} (ha : a ≠ ⊥) : ann (ann a) = ⊤ := by
  rw [hM.ann_eq_bot ha, ann_bot]

/-- The radical of `x` lies below every prime element `p ≥ x`. -/
lemma radical_le_of_isPrime {M : Type*} [CommMonoid M] [CompleteLattice M] [IsIntegral M]
    {x p : M} (hp : IsPrime p) (hxp : x ≤ p) : radical x ≤ p :=
  sSup_le fun _ ⟨_, _, _, hpow⟩ ↦ hp.le_of_pow_le (hpow.trans hxp)

/-- Any compact element `c` with no positive power below `x` can be separated from `x` by a
prime element `p ≥ x` with `c ≰ p`. -/
theorem exists_isPrime_le_not_le [IsCompactlyGeneratedMul L] {x c : L}
    (hc : IsCompactElement c) (hnc : ∀ n : ℕ, 0 < n → ¬ c ^ n ≤ x) :
    ∃ p : L, IsPrime p ∧ x ≤ p ∧ ¬ c ≤ p := by
  let S : Set L := {y : L | x ≤ y ∧ ∀ n : ℕ, 0 < n → ¬ c ^ n ≤ y}
  have hxS : x ∈ S := ⟨le_rfl, hnc⟩
  have hchain : ∀ C ⊆ S, IsChain (· ≤ ·) C → ∀ y ∈ C, ∃ ub ∈ S, ∀ z ∈ C, z ≤ ub := by
    intro C hCS hC y hy
    refine ⟨sSup C, ⟨(hCS hy).1.trans (le_sSup hy), ?_⟩, fun z hz ↦ le_sSup hz⟩
    intro n hn hpow
    have hcpow : IsCompactElement (c ^ n) := isCompactElement_pow hc n
    obtain ⟨w, hwC, hcw⟩ :=
      (isCompactElement_iff_le_of_directed_sSup_le _).mp hcpow C ⟨y, hy⟩ hC.directedOn hpow
    exact (hCS hwC).2 n hn hcw
  obtain ⟨p, _, hpmax⟩ := zorn_le_nonempty₀ S hchain x hxS
  have hpS : p ∈ S := hpmax.prop
  have hp_proper : IsProper p := by
    rw [isProper_iff, lt_top_iff_ne_top]
    rintro rfl
    exact hpS.2 1 Nat.one_pos le_top
  have hp_prime : IsPrime p := by
    refine ⟨hp_proper, fun a b hab ↦ ?_⟩
    by_contra hnot
    push Not at hnot
    have ha_notS : a ⊔ p ∉ S := fun haS ↦
      hnot.1 ((hpmax.eq_of_le haS le_sup_right) ▸ le_sup_left)
    have hb_notS : b ⊔ p ∉ S := fun hbS ↦
      hnot.2 ((hpmax.eq_of_le hbS le_sup_right) ▸ le_sup_left)
    have ha_pow : ∃ m : ℕ, 0 < m ∧ c ^ m ≤ a ⊔ p := by
      by_contra h
      push Not at h
      exact ha_notS ⟨hpS.1.trans le_sup_right, h⟩
    have hb_pow : ∃ n : ℕ, 0 < n ∧ c ^ n ≤ b ⊔ p := by
      by_contra h
      push Not at h
      exact hb_notS ⟨hpS.1.trans le_sup_right, h⟩
    obtain ⟨m, hm, hcm⟩ := ha_pow
    obtain ⟨n, hn, hcn⟩ := hb_pow
    have hcmn : c ^ (m + n) ≤ p := by
      calc c ^ (m + n) = c ^ m * c ^ n := pow_add c m n
        _ ≤ (a ⊔ p) * (b ⊔ p) := mul_le_mul hcm hcn
        _ = (a * b ⊔ a * p) ⊔ (p * b ⊔ p * p) := by
          rw [Quantale.sup_mul_distrib, Quantale.mul_sup_distrib, Quantale.mul_sup_distrib]
        _ ≤ (p ⊔ p) ⊔ (p ⊔ p) :=
          sup_le_sup (sup_le_sup hab (mul_le_right a p))
            (sup_le_sup (mul_le_left p b) (mul_le_left p p))
        _ = p := by simp
    exact hpS.2 (m + n) (Nat.add_pos_left hm n) hcmn
  exact ⟨p, hp_prime, hpS.1, fun hcp ↦ hpS.2 1 Nat.one_pos (by simpa using hcp)⟩

/-- Below any prime `p ≥ a`, there exists a minimal prime `q` over `a` with `q ≤ p`. -/
theorem exists_isMinimalPrimeOver_le {M : Type*} [CommMonoid M] [CompleteLattice M] {a p : M}
    (hp : IsPrime p) (hap : a ≤ p) :
    ∃ q : M, IsMinimalPrimeOver a q ∧ q ≤ p := by
  let S : Set M := {q : M | IsPrime q ∧ a ≤ q ∧ q ≤ p}
  have hpS : p ∈ S := ⟨hp, hap, le_rfl⟩
  have hchain : ∀ C ⊆ S, IsChain (· ≥ ·) C → ∀ y ∈ C, ∃ lb ∈ S, ∀ q ∈ C, lb ≤ q := by
    intro C hCS hC y hy
    refine ⟨sInf C, ⟨⟨(sInf_le hy).trans_lt (hCS hy).1.1, ?_⟩,
      le_sInf fun q hq ↦ (hCS hq).2.1, (sInf_le hy).trans (hCS hy).2.2⟩, fun q hq ↦ sInf_le hq⟩
    intro x z hxz
    by_contra hnot
    push Not at hnot
    obtain ⟨qx, hqx, hnqx⟩ : ∃ q ∈ C, ¬ x ≤ q := by
      by_contra hall
      push Not at hall
      exact hnot.1 (le_sInf hall)
    obtain ⟨qz, hqz, hnqz⟩ : ∃ q ∈ C, ¬ z ≤ q := by
      by_contra hall
      push Not at hall
      exact hnot.2 (le_sInf hall)
    rcases hC.total hqx hqz with hle | hle
    · have hxzq : x * z ≤ qz := hxz.trans (sInf_le hqz)
      rcases (hCS hqz).1.2 x z hxzq with hx | hz
      · exact hnqx (hx.trans hle)
      · exact hnqz hz
    · have hxzq : x * z ≤ qx := hxz.trans (sInf_le hqx)
      rcases (hCS hqx).1.2 x z hxzq with hx | hz
      · exact hnqx hx
      · exact hnqz (hz.trans hle)
  obtain ⟨q, _, hqmin⟩ := zorn_ge_nonempty₀ S hchain p hpS
  refine ⟨q, ⟨hqmin.prop.1, hqmin.prop.2.1, fun r hr har hrq ↦ ?_⟩, hqmin.prop.2.2⟩
  exact hqmin.eq_of_le ⟨hr, har, hrq.trans hqmin.prop.2.2⟩ hrq

/-- Prime-intersection characterization of the radical:
`radical x = sInf {p | IsPrime p ∧ x ≤ p}`. -/
theorem radical_eq_sInf_isPrime [IsCompactlyGeneratedMul L] (x : L) :
    radical x = sInf {p : L | IsPrime p ∧ x ≤ p} := by
  apply le_antisymm
  · exact le_sInf fun p ⟨hp, hxp⟩ ↦ radical_le_of_isPrime hp hxp
  · rw [le_iff_forall_isCompactElement]
    intro c hc hcsInf
    by_contra hnc
    have hnpow : ∀ n : ℕ, 0 < n → ¬ c ^ n ≤ x := fun n hn hpow ↦
      hnc (le_sSup ⟨hc, n, hn, hpow⟩)
    obtain ⟨p, hp, hxp, hncp⟩ := exists_isPrime_le_not_le hc hnpow
    exact hncp (hcsInf.trans (sInf_le ⟨hp, hxp⟩))

/-- Minimal-prime-intersection characterization of the radical:
`radical x = sInf {p | IsMinimalPrimeOver x p}`. -/
theorem radical_eq_sInf_isMinimalPrimeOver [IsCompactlyGeneratedMul L] (x : L) :
    radical x = sInf {p : L | IsMinimalPrimeOver x p} := by
  rw [radical_eq_sInf_isPrime]
  apply le_antisymm
  · exact sInf_le_sInf fun p hp ↦ ⟨hp.1, hp.2.1⟩
  · refine le_sInf ?_
    rintro p ⟨hp, hxp⟩
    obtain ⟨q, hq, hqp⟩ := exists_isMinimalPrimeOver_le hp hxp
    exact (sInf_le hq).trans hqp

end SpectrumTheorems

/-! ### Multiplicative Lattice Homomorphisms -/

/-- A *multiplicative lattice homomorphism* between multiplicative lattices is a map preserving
order, binary joins, binary meets, and multiplication. -/
structure MulLatticeHom (L M : Type*) [Lattice L] [Mul L] [Lattice M] [Mul M]
    extends LatticeHom L M where
  /-- Preservation of binary multiplication. -/
  map_mul' : ∀ x y : L, toFun (x * y) = toFun x * toFun y

namespace MulLatticeHom

variable {L M N : Type*} [Lattice L] [Mul L] [Lattice M] [Mul M] [Lattice N] [Mul N]

instance : FunLike (MulLatticeHom L M) L M where
  coe f := f.toFun
  coe_injective f g h := by
    cases f; cases g
    congr
    exact DFunLike.coe_injective h

instance : LatticeHomClass (MulLatticeHom L M) L M where
  map_sup f := f.map_sup'
  map_inf f := f.map_inf'

@[ext]
lemma ext {f g : MulLatticeHom L M} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

lemma map_sup (f : MulLatticeHom L M) (x y : L) : f (x ⊔ y) = f x ⊔ f y := f.map_sup' x y

lemma map_inf (f : MulLatticeHom L M) (x y : L) : f (x ⊓ y) = f x ⊓ f y := f.map_inf' x y

@[simp, grind =]
lemma map_mul (f : MulLatticeHom L M) (x y : L) : f (x * y) = f x * f y := f.map_mul' x y

/-- Every multiplicative lattice homomorphism is monotone. -/
lemma monotone (f : MulLatticeHom L M) : Monotone f :=
  OrderHomClass.mono f

/-- The identity multiplicative lattice homomorphism. -/
def id (K : Type*) [Lattice K] [Mul K] : MulLatticeHom K K where
  toFun x := x
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_mul' _ _ := rfl

@[simp, grind =]
lemma id_apply (x : L) : id L x = x := rfl

/-- Composition of multiplicative lattice homomorphisms. -/
def comp (g : MulLatticeHom M N) (f : MulLatticeHom L M) : MulLatticeHom L N where
  toFun x := g (f x)
  map_sup' x y := by rw [f.map_sup, g.map_sup]
  map_inf' x y := by rw [f.map_inf, g.map_inf]
  map_mul' x y := by rw [f.map_mul, g.map_mul]

@[simp, grind =]
lemma comp_apply (g : MulLatticeHom M N) (f : MulLatticeHom L M) (x : L) :
    comp g f x = g (f x) := rfl

end MulLatticeHom

/-! ### Frames as Multiplicative Lattices and Concrete Witnesses -/

/-- Canonical wrapper viewing any `Order.Frame L` as a reduced integral multiplicative lattice
with multiplication given by binary meet `⊓` and identity `⊤`. -/
structure OfFrame (L : Type*) where
  /-- Underlying element of the frame. -/
  of : L

namespace OfFrame

variable {L : Type*}

/-- Construct an element of `OfFrame L` from `x : L`. -/
def toOfFrame (x : L) : OfFrame L := ⟨x⟩

@[ext]
lemma ext {x y : OfFrame L} (h : x.of = y.of) : x = y := by
  cases x; cases y; congr

/-- Underlying equivalence between `OfFrame L` and `L`. -/
def equiv : OfFrame L ≃ L where
  toFun := OfFrame.of
  invFun := OfFrame.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance [CompleteLattice L] : CompleteLattice (OfFrame L) :=
  equiv.completeLattice

@[simp, grind =]
lemma of_le_of [CompleteLattice L] {x y : OfFrame L} : x.of ≤ y.of ↔ x ≤ y := Iff.rfl

@[simp, grind =]
lemma of_bot [CompleteLattice L] : (⊥ : OfFrame L).of = ⊥ := rfl

@[simp, grind =]
lemma of_top [CompleteLattice L] : (⊤ : OfFrame L).of = ⊤ := rfl

@[simp, grind =]
lemma of_sup [CompleteLattice L] (x y : OfFrame L) : (x ⊔ y).of = x.of ⊔ y.of := rfl

@[simp, grind =]
lemma of_inf [CompleteLattice L] (x y : OfFrame L) : (x ⊓ y).of = x.of ⊓ y.of := rfl

/-- Order isomorphism between `OfFrame L` and `L`. -/
def orderIso [CompleteLattice L] : OfFrame L ≃o L :=
  ⟨equiv, Iff.rfl⟩

@[simp, grind =]
lemma orderIso_apply [CompleteLattice L] (x : OfFrame L) : orderIso x = x.of := rfl

lemma of_sSup [CompleteLattice L] (s : Set (OfFrame L)) :
    (sSup s).of = sSup (OfFrame.of '' s) := by
  rw [← orderIso_apply, (orderIso (L := L)).map_sSup s, sSup_image]
  rfl

instance instCommMonoid [Order.Frame L] : CommMonoid (OfFrame L) where
  mul x y := x ⊓ y
  one := ⊤
  mul_assoc x y z := inf_assoc x y z
  one_mul x := top_inf_eq x
  mul_one x := inf_top_eq x
  mul_comm x y := inf_comm x y

@[simp, grind =]
lemma mul_eq_inf [Order.Frame L] (x y : OfFrame L) : x * y = x ⊓ y := rfl

@[simp, grind =]
lemma of_mul [Order.Frame L] (x y : OfFrame L) : (x * y).of = x.of ⊓ y.of := rfl

@[simp, grind =]
lemma one_eq_top_ofFrame [Order.Frame L] : (1 : OfFrame L) = ⊤ := rfl

instance instIsIntegral [Order.Frame L] : IsIntegral (OfFrame L) := ⟨rfl⟩

instance instIsQuantale [Order.Frame L] : IsQuantale (OfFrame L) where
  mul_sSup_distrib x s := by
    apply le_antisymm
    · change (x ⊓ sSup s).of ≤ (⨆ y ∈ s, x * y).of
      rw [of_inf, of_sSup, inf_sSup_eq]
      refine iSup₂_le ?_
      rintro _ ⟨y, hy, rfl⟩
      exact orderIso.monotone (le_iSup₂_of_le y hy le_rfl)
    · exact iSup₂_le fun y hy ↦ inf_le_inf_left x (le_sSup hy)
  sSup_mul_distrib s y := by
    rw [mul_comm]
    have h : (⨆ x ∈ s, y * x) = ⨆ x ∈ s, x * y := by
      refine iSup_congr fun x ↦ iSup_congr fun _ ↦ mul_comm y x
    rw [← h]
    apply le_antisymm
    · change (y ⊓ sSup s).of ≤ (⨆ x ∈ s, y * x).of
      rw [of_inf, of_sSup, inf_sSup_eq]
      refine iSup₂_le ?_
      rintro _ ⟨x, hx, rfl⟩
      exact orderIso.monotone (le_iSup₂_of_le x hx le_rfl)
    · exact iSup₂_le fun x hx ↦ inf_le_inf_left y (le_sSup hx)

lemma pow_eq_self [Order.Frame L] (a : OfFrame L) {n : ℕ} (hn : 0 < n) : a ^ n = a := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ k =>
    induction k with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih (Nat.succ_pos m), mul_eq_inf, inf_idem]

instance instIsReduced [Order.Frame L] : IsReduced (OfFrame L) :=
  ⟨fun a _ hn hpow ↦ by rwa [pow_eq_self a hn] at hpow⟩

/-- Every finite frame viewed as `OfFrame L` satisfies `IsCompactlyGeneratedMul`. -/
instance instIsCompactlyGeneratedMulOfFinite [Order.Frame L] [Finite L] :
    IsCompactlyGeneratedMul (OfFrame L) := by
  have : Finite (OfFrame L) := Finite.of_equiv L equiv.symm
  exact
    { exists_isLUB := fun a ↦ ⟨{a}, fun x hx ↦ by
        rw [Set.mem_singleton_iff.mp hx]
        exact IsCompactElement.of_wellFoundedGT a, isLUB_singleton⟩
      isCompactElement_top := IsCompactElement.of_wellFoundedGT ⊤
      isCompactElement_mul := fun _ _ _ _ ↦ IsCompactElement.of_wellFoundedGT _ }

/-- In `OfFrame L`, the annihilator agrees with the Heyting pseudocomplement `a.ofᶜ`. -/
lemma of_ann [Order.Frame L] (a : OfFrame L) : (ann a).of = a.ofᶜ := by
  apply le_antisymm
  · rw [le_compl_iff_disjoint_left, disjoint_iff]
    exact congrArg OfFrame.of (mul_ann_self a)
  · have hle : toOfFrame a.ofᶜ ≤ ann a := by
      rw [le_ann_iff]
      apply ext
      simp [toOfFrame]
    exact hle

end OfFrame

/-! ### Concrete Nontrivial Witnesses -/

/-- `OfFrame Bool` is a reduced compactly generated multiplicative lattice that is a domain. -/
lemma isDomain_ofFrame_bool : IsDomain (OfFrame Bool) := by
  rw [isDomain_iff]
  rintro ⟨x⟩ ⟨y⟩ h
  cases x <;> cases y
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd (congrArg OfFrame.of h) (by decide)

/-- `OfFrame (Bool × Bool)` is a reduced compactly generated multiplicative lattice that is not a
domain. -/
lemma not_isDomain_ofFrame_bool_prod : ¬ IsDomain (OfFrame (Bool × Bool)) := by
  rw [isDomain_iff]
  push Not
  refine ⟨⟨(true, false)⟩, ⟨(false, true)⟩, ?_, ?_, ?_⟩
  · apply OfFrame.ext; rfl
  · intro h; exact absurd (congrArg (fun z ↦ z.of.1) h) (by decide)
  · intro h; exact absurd (congrArg (fun z ↦ z.of.2) h) (by decide)

/-- `OfFrame (Fin 3)` is a reduced compactly generated multiplicative lattice that is not
semisimple (its unique maximal element is `1`, so its Jacobson radical is `1 ≠ 0`). -/
lemma not_isSemisimple_ofFrame_fin3 : ¬ IsSemisimple (OfFrame (Fin 3)) := by
  rw [isSemisimple_iff, jacobsonRadical_def]
  have hle : (⟨1⟩ : OfFrame (Fin 3)) ≤ sInf {m : OfFrame (Fin 3) | IsMaximal m} := by
    refine le_sInf ?_
    rintro ⟨m⟩ ⟨hproper, hmax⟩
    have hm_ne_two : m ≠ 2 := fun h ↦ hproper.ne (OfFrame.ext h)
    have hm_ne_zero : m ≠ 0 := by
      rintro rfl
      have h1 : (⟨0⟩ : OfFrame (Fin 3)) = ⟨1⟩ :=
        hmax ⟨1⟩ (by decide) (by decide)
      exact absurd (congrArg OfFrame.of h1) (by decide)
    fin_cases m <;> simp_all
  intro hbot
  rw [hbot] at hle
  exact absurd hle (by decide)

/-- `OfFrame (Bool × Bool)` is semisimple. -/
lemma isSemisimple_ofFrame_bool_prod : IsSemisimple (OfFrame (Bool × Bool)) := by
  rw [isSemisimple_iff, jacobsonRadical_def]
  apply le_bot_iff.mp
  have h1 : IsMaximal (⟨(true, false)⟩ : OfFrame (Bool × Bool)) := by
    refine ⟨lt_top_iff_ne_top.mpr fun h ↦ absurd (congrArg (fun z ↦ z.of.2) h) (by decide), ?_⟩
    rintro ⟨⟨a, b⟩⟩ hle hlt
    cases a <;> cases b
    · exact absurd hle.1 (by decide)
    · exact absurd hle.1 (by decide)
    · rfl
    · exact absurd (OfFrame.ext rfl) hlt.ne
  have h2 : IsMaximal (⟨(false, true)⟩ : OfFrame (Bool × Bool)) := by
    refine ⟨lt_top_iff_ne_top.mpr fun h ↦ absurd (congrArg (fun z ↦ z.of.1) h) (by decide), ?_⟩
    rintro ⟨⟨a, b⟩⟩ hle hlt
    cases a <;> cases b
    · exact absurd hle.2 (by decide)
    · rfl
    · exact absurd hle.2 (by decide)
    · exact absurd (OfFrame.ext rfl) hlt.ne
  have hle : sInf {m : OfFrame (Bool × Bool) | IsMaximal m} ≤
      ⟨(true, false)⟩ ⊓ ⟨(false, true)⟩ :=
    le_inf (sInf_le h1) (sInf_le h2)
  exact hle.trans (le_of_eq (OfFrame.ext rfl))

end MultiplicativeLattice
