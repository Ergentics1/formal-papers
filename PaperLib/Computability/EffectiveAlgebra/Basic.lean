module

public import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
public import PaperLib.Computability.TuringDegree.Enumeration.Basic
public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Algebra.Ring.TransferInstance
public import Mathlib.Data.ZMod.Basic

/-!
# Computable Algebraic Structures, Automatic Field Inversion, and Non-Auto-Stability

Hierarchy of computable algebraic structures on `Primcodable` carriers, permanence under derived
operations, computable equivalences, and direct products, canonical models (`ℕ`, `ℤ`, `ℚ`,
`ZMod n`, `FreeMonoid α`), the Fröhlich--Shepherdson--Rabin automatic inversion theorem for
computable division rings, and the Mal'cev--Rabin non-auto-stability construction on `CommRing ℤ`.

## Main declarations

- Classes: `IsComputableMul`, `IsComputableAdd`, `IsComputableMonoid`, `IsComputableAddMonoid`,
  `IsComputableGroup`, `IsComputableAddGroup`, `IsComputableSemiring`, `IsComputableRing`,
  `IsComputableSMul`, `IsComputableModule`, `computablePred_eq`, `Computable.computablePred_eq`.
- List & predicate combinators: `Computable.list_foldr`, `ComputablePred.forall_mem_list`,
  `PaperLib.ComputablePred.exists_mem_list` (with `Computable.list_map` re-exported from
  `ComputableAnalysis.EffectiveEncoding`).
- Derived operations: `computable₂_mul`, `computable₂_add`, `computable_inv`, `computable_neg`,
  `computable₂_smul`, `computable₂_npow`, `computable₂_nsmul`, `computable_list_prod`,
  `computable_list_sum`, `computable₂_div`, `computable₂_zpow`, `computable₂_conj`,
  `computable₂_commutator`, `computable₂_sub`, `computable₂_zsmul`, `computable_natCast`,
  `computable_intCast`, and `Computable.*` composition lemmas.
- Permanence & models: `Equiv.computable_symm_of_computable`, `Equiv.computable_iff_computable`,
  `MulEquiv.isComputableMul`, `AddEquiv.isComputableAdd`, `MulEquiv.isComputableMonoid`,
  `AddEquiv.isComputableAddMonoid`, `MulEquiv.isComputableGroup`, `AddEquiv.isComputableAddGroup`,
  `RingEquiv.isComputableSemiring`, `RingEquiv.isComputableRing`, `LinearEquiv.isComputableModule`,
  `FreeMonoid.equivList`, and instances on `M × N`, `ℕ`, `ℤ`, `ℚ`, `ZMod n`, `FreeMonoid α`.
- Automatic inversion & non-auto-stability: `rePred_isUnit`, `computable_inv_of_divisionRing`,
  `computable₂_div_of_divisionRing`, `computable₂_zpow_of_divisionRing`, `malcevRabinPerm`,
  `malcevRabinCommRing`, `malcevRabinRingEquiv`, `malcevRabin_add_three_mul_succ_one`,
  `isComputableAdd_malcevRabinCommRing_iff`, `isComputableRing_malcevRabinCommRing_iff`,
  `exists_commRing_int_ringEquiv_not_isComputableAdd`, `exists_commRing_int_isComputableRing`,
  `exists_addGroup_int_addEquiv_not_isComputableAddGroup`,
  `exists_group_multiplicative_int_mulEquiv_not_isComputableGroup`,
  `exists_semiring_int_ringEquiv_not_isComputableSemiring`,
  `exists_module_nat_int_linearEquiv_not_isComputableModule`.
-/

public section

open Encodable

/-! ### Computable algebraic typeclasses and equality -/

/-- Equality on any `Primcodable` carrier is a computable predicate on pairs. -/
theorem computablePred_eq {α : Type*} [Primcodable α] :
    ComputablePred fun p : α × α ↦ p.1 = p.2 :=
  (Primrec.eq.comp Primrec.fst Primrec.snd).computablePred

/-- Equality between two computable maps into a `Primcodable` carrier is computable. -/
theorem Computable.computablePred_eq {α β : Type*} [Primcodable α] [Primcodable β]
    {f g : α → β} (hf : Computable f) (hg : Computable g) :
    ComputablePred fun a ↦ f a = g a := by
  classical exact ((Primrec.eq.decide.to_comp.comp hf hg).computablePred).of_eq fun _ ↦ Iff.rfl

/-- A `Primcodable` carrier equipped with a computable multiplication `(· * ·)`. -/
class IsComputableMul (M : Type*) [Primcodable M] [Mul M] : Prop where
  /-- Multiplication `(· * ·) : M → M → M` is computable. -/
  computable_mul : Computable₂ ((· * ·) : M → M → M)

/-- A `Primcodable` carrier equipped with a computable addition `(· + ·)`. -/
class IsComputableAdd (A : Type*) [Primcodable A] [Add A] : Prop where
  /-- Addition `(· + ·) : A → A → A` is computable. -/
  computable_add : Computable₂ ((· + ·) : A → A → A)

/-- A `Primcodable` monoid whose multiplication is computable. -/
class IsComputableMonoid (M : Type*) [Primcodable M] [Monoid M] : Prop extends IsComputableMul M

/-- A `Primcodable` additive monoid whose addition is computable. -/
class IsComputableAddMonoid (A : Type*) [Primcodable A] [AddMonoid A] : Prop
    extends IsComputableAdd A

/-- A `Primcodable` group whose multiplication and inversion are computable. -/
class IsComputableGroup (G : Type*) [Primcodable G] [Group G] : Prop
    extends IsComputableMonoid G where
  /-- Group inversion `(·⁻¹) : G → G` is computable. -/
  computable_inv : Computable (Inv.inv : G → G)

/-- A `Primcodable` additive group whose addition and negation are computable. -/
class IsComputableAddGroup (A : Type*) [Primcodable A] [AddGroup A] : Prop
    extends IsComputableAddMonoid A where
  /-- Group negation `(- ·) : A → A` is computable. -/
  computable_neg : Computable (Neg.neg : A → A)

/-- A `Primcodable` semiring whose addition and multiplication are computable. -/
class IsComputableSemiring (R : Type*) [Primcodable R] [Semiring R] : Prop
    extends IsComputableAddMonoid R, IsComputableMonoid R

/-- A `Primcodable` ring whose addition, negation, and multiplication are computable. -/
class IsComputableRing (R : Type*) [Primcodable R] [Ring R] : Prop
    extends IsComputableSemiring R, IsComputableAddGroup R

/-- A `Primcodable` scalar action `(· • ·) : R → M → M` that is computable. -/
class IsComputableSMul (R M : Type*) [Primcodable R] [Primcodable M] [SMul R M] : Prop where
  /-- Scalar multiplication `(· • ·) : R → M → M` is computable. -/
  computable_smul : Computable₂ ((· • ·) : R → M → M)

/-- A `Primcodable` module `M` over a `Primcodable` semiring `R` whose semiring operations on `R`,
additive monoid operation on `M`, and scalar multiplication `R → M → M` are all computable. -/
class IsComputableModule (R M : Type*) [Primcodable R] [Primcodable M]
    [Semiring R] [AddCommMonoid M] [Module R M] : Prop extends IsComputableSMul R M where
  /-- The underlying scalar semiring `R` is computable. -/
  toIsComputableSemiring : IsComputableSemiring R := by infer_instance
  /-- The underlying additive monoid `M` is computable. -/
  toIsComputableAddMonoid : IsComputableAddMonoid M := by infer_instance

/-- Extract `IsComputableSemiring R` from `[IsComputableModule R M]`. -/
theorem IsComputableModule.isComputableSemiring (R M : Type*) [Primcodable R] [Primcodable M]
    [Semiring R] [AddCommMonoid M] [Module R M] [h : IsComputableModule R M] :
    IsComputableSemiring R := h.toIsComputableSemiring

/-- Extract `IsComputableAddMonoid M` from `[IsComputableModule R M]`. -/
theorem IsComputableModule.isComputableAddMonoid (R M : Type*) [Primcodable R] [Primcodable M]
    [Semiring R] [AddCommMonoid M] [Module R M] [h : IsComputableModule R M] :
    IsComputableAddMonoid M := h.toIsComputableAddMonoid

/-- Characterization of `IsComputableMul M` by computability of binary multiplication. -/
@[simp, grind =] theorem isComputableMul_iff {M : Type*} [Primcodable M] [Mul M] :
    IsComputableMul M ↔ Computable₂ ((· * ·) : M → M → M) :=
  ⟨fun h ↦ h.computable_mul, fun h ↦ ⟨h⟩⟩

/-- Characterization of `IsComputableAdd A` by computability of binary addition. -/
@[simp, grind =] theorem isComputableAdd_iff {A : Type*} [Primcodable A] [Add A] :
    IsComputableAdd A ↔ Computable₂ ((· + ·) : A → A → A) :=
  ⟨fun h ↦ h.computable_add, fun h ↦ ⟨h⟩⟩

/-- Characterization of `IsComputableMonoid M` by computability of binary multiplication. -/
@[simp, grind =] theorem isComputableMonoid_iff {M : Type*} [Primcodable M] [Monoid M] :
    IsComputableMonoid M ↔ Computable₂ ((· * ·) : M → M → M) :=
  ⟨fun h ↦ h.computable_mul, fun h ↦ { computable_mul := h }⟩

/-- Characterization of `IsComputableAddMonoid A` by computability of binary addition. -/
@[simp, grind =] theorem isComputableAddMonoid_iff {A : Type*} [Primcodable A] [AddMonoid A] :
    IsComputableAddMonoid A ↔ Computable₂ ((· + ·) : A → A → A) :=
  ⟨fun h ↦ h.computable_add, fun h ↦ { computable_add := h }⟩

/-- Characterization of `IsComputableGroup G` by computability of multiplication and inversion. -/
@[simp, grind =] theorem isComputableGroup_iff {G : Type*} [Primcodable G] [Group G] :
    IsComputableGroup G ↔ Computable₂ ((· * ·) : G → G → G) ∧ Computable (Inv.inv : G → G) :=
  ⟨fun h ↦ ⟨h.computable_mul, h.computable_inv⟩,
    fun ⟨hm, hi⟩ ↦ { computable_mul := hm, computable_inv := hi }⟩

/-- Characterization of `IsComputableAddGroup A` by computability of addition and negation. -/
@[simp, grind =] theorem isComputableAddGroup_iff {A : Type*} [Primcodable A] [AddGroup A] :
    IsComputableAddGroup A ↔ Computable₂ ((· + ·) : A → A → A) ∧ Computable (Neg.neg : A → A) :=
  ⟨fun h ↦ ⟨h.computable_add, h.computable_neg⟩,
    fun ⟨ha, hn⟩ ↦ { computable_add := ha, computable_neg := hn }⟩

/-- Characterization of `IsComputableSemiring R` by computability of addition and
multiplication. -/
@[simp, grind =] theorem isComputableSemiring_iff {R : Type*} [Primcodable R] [Semiring R] :
    IsComputableSemiring R ↔
      Computable₂ ((· + ·) : R → R → R) ∧ Computable₂ ((· * ·) : R → R → R) :=
  ⟨fun h ↦ ⟨h.computable_add, h.computable_mul⟩,
    fun ⟨ha, hm⟩ ↦ { computable_add := ha, computable_mul := hm }⟩

/-- Characterization of `IsComputableRing R` by computability of addition, negation, and
multiplication. -/
@[simp, grind =] theorem isComputableRing_iff {R : Type*} [Primcodable R] [Ring R] :
    IsComputableRing R ↔ Computable₂ ((· + ·) : R → R → R) ∧
      Computable (Neg.neg : R → R) ∧ Computable₂ ((· * ·) : R → R → R) :=
  ⟨fun h ↦ ⟨h.computable_add, h.computable_neg, h.computable_mul⟩,
    fun ⟨ha, hn, hm⟩ ↦ { computable_add := ha, computable_neg := hn, computable_mul := hm }⟩

/-- Characterization of `IsComputableSMul R M` by computability of scalar multiplication. -/
@[simp, grind =] theorem isComputableSMul_iff {R M : Type*} [Primcodable R] [Primcodable M]
    [SMul R M] : IsComputableSMul R M ↔ Computable₂ ((· • ·) : R → M → M) :=
  ⟨fun h ↦ h.computable_smul, fun h ↦ ⟨h⟩⟩

/-- Characterization of `IsComputableModule R M` by computability of the scalar semiring `R`, the
additive monoid `M`, and the scalar action `R → M → M`. -/
@[simp, grind =] theorem isComputableModule_iff {R M : Type*} [Primcodable R] [Primcodable M]
    [Semiring R] [AddCommMonoid M] [Module R M] :
    IsComputableModule R M ↔
      IsComputableSemiring R ∧ IsComputableAddMonoid M ∧ IsComputableSMul R M :=
  ⟨fun h ↦ ⟨h.toIsComputableSemiring, h.toIsComputableAddMonoid, h.toIsComputableSMul⟩,
    fun ⟨hR, hM, hSM⟩ ↦
      { toIsComputableSemiring := hR, toIsComputableAddMonoid := hM, toIsComputableSMul := hSM }⟩

/-- Binary multiplication `(· * ·)` is computable in `[IsComputableMul M]`. -/
theorem computable₂_mul {M : Type*} [Primcodable M] [Mul M] [IsComputableMul M] :
    Computable₂ ((· * ·) : M → M → M) := IsComputableMul.computable_mul

/-- Binary addition `(· + ·)` is computable in `[IsComputableAdd A]`. -/
theorem computable₂_add {A : Type*} [Primcodable A] [Add A] [IsComputableAdd A] :
    Computable₂ ((· + ·) : A → A → A) := IsComputableAdd.computable_add

/-- Inversion `(·⁻¹)` is computable in `[IsComputableGroup G]`. -/
theorem computable_inv {G : Type*} [Primcodable G] [Group G] [IsComputableGroup G] :
    Computable (Inv.inv : G → G) := IsComputableGroup.computable_inv

/-- Negation `(- ·)` is computable in `[IsComputableAddGroup A]`. -/
theorem computable_neg {A : Type*} [Primcodable A] [AddGroup A] [IsComputableAddGroup A] :
    Computable (Neg.neg : A → A) := IsComputableAddGroup.computable_neg

/-- Scalar multiplication `(· • ·)` is computable in `[IsComputableSMul R M]`. -/
theorem computable₂_smul {R M : Type*} [Primcodable R] [Primcodable M]
    [SMul R M] [IsComputableSMul R M] :
    Computable₂ ((· • ·) : R → M → M) := IsComputableSMul.computable_smul

/-! ### Computable list combinators and bounded quantifiers -/

/-- Folding a computable binary operation `op : α → β → β` with initial value `e : β` from
the right over a list `L : List α` is computable. -/
theorem Computable.list_foldr {α β : Type*} [Primcodable α] [Primcodable β]
    {op : α → β → β} (hop : Computable₂ op) (e : β) :
    Computable (fun L : List α ↦ L.foldr op e) := by
  let step : β × List α → β × List α := fun p ↦ (p.2.head?.elim p.1 (op · p.1), p.2.tail)
  have hstep : Computable step :=
    ((Computable.option_casesOn (Primrec.list_head?.to_comp.comp Computable.snd) Computable.fst
      (hop.comp Computable.snd (Computable.fst.comp Computable.fst)).to₂).of_eq fun p ↦ by
        cases p.2 <;> rfl).pair (Primrec.list_tail.to_comp.comp Computable.snd)
  refine (Computable.fst.comp (Computable.nat_rec Computable.list_length
    ((Computable.const e).pair Computable.list_reverse)
    (hstep.comp (Computable.snd.comp Computable.snd)).to₂)).of_eq fun L ↦ ?_
  suffices ∀ R : List α, ∀ b : β,
      (Nat.rec (motive := fun _ ↦ β × List α) (b, R) (fun _ ↦ step) R.length).1 =
      R.foldl (fun acc a ↦ op a acc) b by simpa [List.foldl_reverse] using this L.reverse e
  intro R; induction R with
  | nil => simp
  | cons a s ih =>
    intro b
    have hcomm : ∀ n (p : β × List α),
        Nat.rec (motive := fun _ ↦ β × List α) p (fun _ ↦ step) (n + 1) =
        Nat.rec (step p) (fun _ ↦ step) n := fun n p ↦ by
      induction n with | zero => rfl | succ n ihn => exact congrArg step ihn
    rw [List.length_cons, hcomm, show step (b, a :: s) = (op a b, s) from rfl, ih]; rfl

/-- Computable predicates are closed under bounded universal quantification along a computable
list-valued map `L : α → List β`. -/
theorem ComputablePred.forall_mem_list {α β : Type*} [Primcodable α] [Primcodable β]
    {L : α → List β} {R : α × β → Prop} (hL : Computable L) (hR : ComputablePred R) :
    ComputablePred fun a ↦ ∀ b ∈ L a, R (a, b) := by
  classical
  have hpair : Computable fun a : α ↦ (L a).map (a, ·) :=
    Computable.list_map hL Computable.id.to₂
  have hop : Computable₂ fun (p : α × β) (acc : Bool) ↦ decide (R p) && acc :=
    Computable.to₂ <| Primrec.and.to_comp.comp (hR.decide.comp Computable.fst) Computable.snd
  refine (((Computable.list_foldr hop true).comp hpair).computablePred_eq
    (Computable.const true)).of_eq fun a ↦ ?_
  generalize L a = l; induction l with | nil => simp | cons b s ih => simp [ih]

/-- Computable predicates are closed under bounded existential quantification along a computable
list-valued map `L : α → List β`. -/
theorem PaperLib.ComputablePred.exists_mem_list {α β : Type*} [Primcodable α] [Primcodable β]
    {L : α → List β} {R : α × β → Prop} (hL : Computable L) (hR : ComputablePred R) :
    ComputablePred fun a ↦ ∃ b ∈ L a, R (a, b) :=
  (ComputablePred.forall_mem_list hL hR.not).not.of_eq fun _ ↦ by simp

/-! ### Derived operations and composition lemmas -/

/-- Natural-number exponentiation `(· ^ ·) : M → ℕ → M` is computable in any computable monoid. -/
theorem computable₂_npow {M : Type*} [Primcodable M] [Monoid M] [IsComputableMonoid M] :
    Computable₂ ((· ^ ·) : M → ℕ → M) := by
  refine Computable₂.mk <|
    (Computable.nat_rec (α := M × ℕ) Computable.snd (Computable.const (1 : M))
      (computable₂_mul.comp (Computable.snd.comp Computable.snd)
        (Computable.fst.comp Computable.fst)).to₂).of_eq fun ⟨x, n⟩ ↦ ?_
  induction n with | zero => simp | succ n ih => simp [pow_succ, ih]

/-- Natural-number scalar multiplication `(· • ·) : ℕ → A → A` is computable in
`[IsComputableAddMonoid A]`. -/
theorem computable₂_nsmul {A : Type*} [Primcodable A] [AddMonoid A] [IsComputableAddMonoid A] :
    Computable₂ ((· • ·) : ℕ → A → A) := by
  refine Computable₂.mk <|
    (Computable.nat_rec (α := ℕ × A) Computable.fst (Computable.const (0 : A))
      (computable₂_add.comp (Computable.snd.comp Computable.snd)
        (Computable.snd.comp Computable.fst)).to₂).of_eq fun ⟨n, x⟩ ↦ ?_
  induction n with | zero => simp | succ n ih => simp [succ_nsmul, ih]

/-- Product of a list `List.prod : List M → M` is computable in any computable monoid. -/
theorem computable_list_prod {M : Type*} [Primcodable M] [Monoid M] [IsComputableMonoid M] :
    Computable (List.prod : List M → M) :=
  (Computable.list_foldr computable₂_mul (1 : M)).of_eq fun _ ↦ List.prod_eq_foldr.symm

/-- Sum of a list `List.sum : List A → A` is computable in any computable additive monoid. -/
theorem computable_list_sum {A : Type*} [Primcodable A] [AddMonoid A] [IsComputableAddMonoid A] :
    Computable (List.sum : List A → A) :=
  (Computable.list_foldr computable₂_add (0 : A)).of_eq fun _ ↦ List.sum_eq_foldr.symm

/-- Group division `(· / ·) : G → G → G` is computable in any computable group. -/
theorem computable₂_div {G : Type*} [Primcodable G] [Group G] [IsComputableGroup G] :
    Computable₂ ((· / ·) : G → G → G) :=
  Computable₂.mk <|
    (computable₂_mul.comp Computable.fst (computable_inv.comp Computable.snd)).of_eq
      fun p ↦ (div_eq_mul_inv p.1 p.2).symm

private lemma computable₂_intCases {α σ : Type*} [Primcodable α] [Primcodable σ]
    {f : α → ℤ → σ} {pos neg : (α × ℤ) × ℕ → σ} (hpos : Computable pos) (hneg : Computable neg)
    (h1 : ∀ a n, pos ((a, Int.ofNat n), n) = f a (Int.ofNat n))
    (h2 : ∀ a n, neg ((a, Int.negSucc n), n) = f a (Int.negSucc n)) : Computable₂ f :=
  Computable₂.mk <| (Computable.sumCasesOn
    (Computability.primrec_intEquivNatSumNat.to_comp.comp Computable.snd)
    hpos.to₂ hneg.to₂).of_eq fun ⟨a, z⟩ ↦ by
      cases z with | ofNat n => exact h1 a n | negSucc n => exact h2 a n

/-- Integer exponentiation `(· ^ ·) : G → ℤ → G` is computable in any computable group. -/
theorem computable₂_zpow {G : Type*} [Primcodable G] [Group G] [IsComputableGroup G] :
    Computable₂ ((· ^ ·) : G → ℤ → G) :=
  computable₂_intCases
    (computable₂_npow.comp (Computable.fst.comp Computable.fst) Computable.snd)
    (computable_inv.comp (computable₂_npow.comp (Computable.fst.comp Computable.fst)
      (Computable.succ.comp Computable.snd)))
    (fun g n ↦ (zpow_natCast g n).symm) (fun g n ↦ (zpow_negSucc g n).symm)

/-- Group conjugation `fun g x : G ↦ g * x * g⁻¹` is computable in any computable group. -/
theorem computable₂_conj {G : Type*} [Primcodable G] [Group G] [IsComputableGroup G] :
    Computable₂ (fun g x : G ↦ g * x * g⁻¹) :=
  Computable₂.mk <| computable₂_mul.comp (computable₂_mul.comp Computable.fst Computable.snd)
    (computable_inv.comp Computable.fst)

/-- Group commutator `fun x y : G ↦ x * y * x⁻¹ * y⁻¹` is computable in any computable group. -/
theorem computable₂_commutator {G : Type*} [Primcodable G] [Group G] [IsComputableGroup G] :
    Computable₂ (fun x y : G ↦ x * y * x⁻¹ * y⁻¹) :=
  Computable₂.mk <| computable₂_mul.comp
    (computable₂_mul.comp (computable₂_mul.comp Computable.fst Computable.snd)
      (computable_inv.comp Computable.fst)) (computable_inv.comp Computable.snd)

/-- Subtraction `(· - ·) : A → A → A` is computable in any computable additive group. -/
theorem computable₂_sub {A : Type*} [Primcodable A] [AddGroup A] [IsComputableAddGroup A] :
    Computable₂ ((· - ·) : A → A → A) :=
  Computable₂.mk <|
    (computable₂_add.comp Computable.fst (computable_neg.comp Computable.snd)).of_eq
      fun p ↦ (sub_eq_add_neg p.1 p.2).symm

/-- Integer scalar action `(· • ·) : ℤ → A → A` is computable in `[IsComputableAddGroup A]`. -/
theorem computable₂_zsmul {A : Type*} [Primcodable A] [AddGroup A] [IsComputableAddGroup A] :
    Computable₂ ((· • ·) : ℤ → A → A) := by
  have hswap : Computable₂ fun (a : A) (z : ℤ) ↦ z • a := computable₂_intCases
    (computable₂_nsmul.comp Computable.snd (Computable.fst.comp Computable.fst))
    (computable_neg.comp (computable₂_nsmul.comp (Computable.succ.comp Computable.snd)
      (Computable.fst.comp Computable.fst)))
    (fun a n ↦ (natCast_zsmul a n).symm) (fun a n ↦ (negSucc_zsmul a n).symm)
  exact Computable₂.mk (hswap.comp Computable.snd Computable.fst)

/-- Natural-number coercion `Nat.cast : ℕ → R` is computable in `[IsComputableSemiring R]`. -/
theorem computable_natCast {R : Type*} [Primcodable R] [Semiring R] [IsComputableSemiring R] :
    Computable (Nat.cast : ℕ → R) :=
  (computable₂_nsmul.comp Computable.id (Computable.const (1 : R))).of_eq nsmul_one

/-- Integer coercion `Int.cast : ℤ → R` is computable in `[IsComputableRing R]`. -/
theorem computable_intCast {R : Type*} [Primcodable R] [Ring R] [IsComputableRing R] :
    Computable (Int.cast : ℤ → R) :=
  (computable₂_zsmul.comp Computable.id (Computable.const (1 : R))).of_eq zsmul_one

namespace Computable

section Mul
variable {α M : Type*} [Primcodable α] [Primcodable M]
/-- Pointwise product of computable maps into `[IsComputableMul M]`. -/
theorem mul [Mul M] [IsComputableMul M] {f g : α → M} (hf : Computable f) (hg : Computable g) :
    Computable fun a ↦ f a * g a := computable₂_mul.comp hf hg

/-- Pointwise natural-number power of computable maps into `[IsComputableMonoid M]`. -/
theorem pow [Monoid M] [IsComputableMonoid M] {f : α → M} {g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable fun a ↦ f a ^ g a :=
  computable₂_npow.comp hf hg

/-- Pointwise list product of a computable list-valued map into `[IsComputableMonoid M]`. -/
theorem list_prod [Monoid M] [IsComputableMonoid M] {f : α → List M} (hf : Computable f) :
    Computable fun a ↦ (f a).prod := computable_list_prod.comp hf
end Mul

section Add
variable {α A : Type*} [Primcodable α] [Primcodable A]
/-- Pointwise sum of computable maps into `[IsComputableAdd A]`. -/
theorem add [Add A] [IsComputableAdd A] {f g : α → A} (hf : Computable f) (hg : Computable g) :
    Computable fun a ↦ f a + g a := computable₂_add.comp hf hg

/-- Pointwise natural-number scalar product of computable maps into `[IsComputableAddMonoid A]`. -/
theorem nsmul [AddMonoid A] [IsComputableAddMonoid A] {f : α → ℕ} {g : α → A}
    (hf : Computable f) (hg : Computable g) : Computable fun a ↦ f a • g a :=
  computable₂_nsmul.comp hf hg

/-- Pointwise list sum of a computable list-valued map into `[IsComputableAddMonoid A]`. -/
theorem list_sum [AddMonoid A] [IsComputableAddMonoid A] {f : α → List A} (hf : Computable f) :
    Computable fun a ↦ (f a).sum := computable_list_sum.comp hf
end Add

section Group
variable {α G : Type*} [Primcodable α] [Primcodable G] [Group G] [IsComputableGroup G]
/-- Pointwise inverse of a computable map into `[IsComputableGroup G]`. -/
theorem inv {f : α → G} (hf : Computable f) : Computable fun a ↦ (f a)⁻¹ := computable_inv.comp hf

/-- Pointwise quotient of computable maps into `[IsComputableGroup G]`. -/
theorem div {f g : α → G} (hf : Computable f) (hg : Computable g) :
    Computable fun a ↦ f a / g a := computable₂_div.comp hf hg

/-- Pointwise integer power of computable maps into `[IsComputableGroup G]`. -/
theorem zpow {f : α → G} {g : α → ℤ} (hf : Computable f) (hg : Computable g) :
    Computable fun a ↦ f a ^ g a := computable₂_zpow.comp hf hg

/-- Pointwise conjugation of computable maps into `[IsComputableGroup G]`. -/
theorem conj {f g : α → G} (hf : Computable f) (hg : Computable g) :
    Computable fun a ↦ f a * g a * (f a)⁻¹ := computable₂_conj.comp hf hg

/-- Pointwise commutator of computable maps into `[IsComputableGroup G]`. -/
theorem commutatorElement {f g : α → G} (hf : Computable f) (hg : Computable g) :
    Computable fun a ↦ f a * g a * (f a)⁻¹ * (g a)⁻¹ := computable₂_commutator.comp hf hg
end Group

section AddGroup
variable {α A : Type*} [Primcodable α] [Primcodable A] [AddGroup A] [IsComputableAddGroup A]
/-- Pointwise negation of a computable map into `[IsComputableAddGroup A]`. -/
theorem neg {f : α → A} (hf : Computable f) : Computable fun a ↦ -f a := computable_neg.comp hf

/-- Pointwise difference of computable maps into `[IsComputableAddGroup A]`. -/
theorem sub {f g : α → A} (hf : Computable f) (hg : Computable g) :
    Computable fun a ↦ f a - g a := computable₂_sub.comp hf hg

/-- Pointwise integer scalar product of computable maps into `[IsComputableAddGroup A]`. -/
theorem zsmul {f : α → ℤ} {g : α → A} (hf : Computable f) (hg : Computable g) :
    Computable fun a ↦ f a • g a := computable₂_zsmul.comp hf hg
end AddGroup

section CastAndSMul
variable {α : Type*} [Primcodable α]
/-- Pointwise scalar product of computable maps into `[IsComputableSMul R M]`. -/
theorem smul {R M : Type*} [Primcodable R] [Primcodable M] [SMul R M] [IsComputableSMul R M]
    {f : α → R} {g : α → M} (hf : Computable f) (hg : Computable g) :
    Computable fun a ↦ f a • g a := computable₂_smul.comp hf hg

/-- Composing a computable `ℕ`-valued map with `Nat.cast` into `[IsComputableSemiring R]`. -/
theorem natCast {R : Type*} [Primcodable R] [Semiring R] [IsComputableSemiring R] {f : α → ℕ}
    (hf : Computable f) : Computable fun a ↦ (f a : R) := computable_natCast.comp hf

/-- Composing a computable `ℤ`-valued map with `Int.cast` into `[IsComputableRing R]`. -/
theorem intCast {R : Type*} [Primcodable R] [Ring R] [IsComputableRing R] {f : α → ℤ}
    (hf : Computable f) : Computable fun a ↦ (f a : R) := computable_intCast.comp hf
end CastAndSMul

end Computable

/-! ### Computable equivalences and algebraic transport -/

/-- Every computable bijection `e : α ≃ β` between `Primcodable` types automatically has a
computable inverse `e.symm`, obtained by unbounded search over encoded candidates `a : α` testing
`e a = b`. -/
theorem Equiv.computable_symm_of_computable {α β : Type*} [Primcodable α] [Primcodable β]
    {e : α ≃ β} (he : _root_.Computable e) : _root_.Computable e.symm := by
  classical
  let check (p : β × ℕ) (a : α) : Option α := bif decide (e a = p.1) then some a else Option.none
  have hcheck : Computable₂ check := Computable.to₂ <| Computable.cond
    (Primrec.eq.decide.to_comp.comp (he.comp Computable.snd) (Computable.fst.comp Computable.fst))
    (Computable.option_some.comp Computable.snd) (Computable.const Option.none)
  let step (b : β) (n : ℕ) : Option α := (decode (α := α) n).bind fun a ↦ check (b, n) a
  have hstep : Computable₂ step :=
    Computable.to₂ <| Computable.option_bind (Computable.decode.comp Computable.snd) hcheck
  refine (Partrec.rfindOpt hstep).of_eq_tot fun b ↦ ?_
  have hdom : (Nat.rfindOpt (step b)).Dom :=
    Nat.rfindOpt_dom.mpr ⟨encode (e.symm b), e.symm b, by simp [step, check, encodek]⟩
  have hmem := Part.get_mem hdom
  obtain ⟨n, hn⟩ := Nat.rfindOpt_spec hmem
  rw [Option.mem_def, Option.bind_eq_some_iff] at hn; obtain ⟨a, _, ha⟩ := hn
  dsimp only [check] at ha
  by_cases hea : e a = b
  · rw [decide_eq_true hea, Bool.cond_true, Option.some.injEq] at ha
    exact (((e.injective (by simp [hea])).symm : e.symm b = a).trans ha) ▸ hmem
  · simp [hea] at ha

/-- A bijection `e : α ≃ β` between `Primcodable` types is a two-way computable equivalence
(`e.Computable`) if and only if its forward map `e` is computable. -/
@[simp, grind =] theorem Equiv.computable_iff_computable {α β : Type*} [Primcodable α]
    [Primcodable β] (e : α ≃ β) : e.Computable ↔ _root_.Computable e :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, Equiv.computable_symm_of_computable h⟩⟩

/-- Transport `IsComputableMul` forward along a computable multiplicative equivalence `M ≃* N`. -/
theorem MulEquiv.isComputableMul {M N : Type*} [Primcodable M] [Primcodable N] [Mul M] [Mul N]
    [IsComputableMul M] (e : M ≃* N) (he : _root_.Computable e) : IsComputableMul N := by
  have hsymm := Equiv.computable_symm_of_computable (e := e.toEquiv) he
  refine ⟨Computable₂.mk <| (he.comp (computable₂_mul.comp (hsymm.comp Computable.fst)
    (hsymm.comp Computable.snd))).of_eq fun ⟨x, y⟩ ↦ ?_⟩
  change e (e.symm x * e.symm y) = x * y; rw [map_mul, e.apply_symm_apply, e.apply_symm_apply]

/-- Transport `IsComputableAdd` forward along a computable additive equivalence `A ≃+ B`. -/
theorem AddEquiv.isComputableAdd {A B : Type*} [Primcodable A] [Primcodable B] [Add A] [Add B]
    [IsComputableAdd A] (e : A ≃+ B) (he : _root_.Computable e) : IsComputableAdd B := by
  have hsymm := Equiv.computable_symm_of_computable (e := e.toEquiv) he
  refine ⟨Computable₂.mk <| (he.comp (computable₂_add.comp (hsymm.comp Computable.fst)
    (hsymm.comp Computable.snd))).of_eq fun ⟨x, y⟩ ↦ ?_⟩
  change e (e.symm x + e.symm y) = x + y; rw [map_add, e.apply_symm_apply, e.apply_symm_apply]

/-- Transport `IsComputableMonoid` forward along a computable multiplicative equivalence. -/
theorem MulEquiv.isComputableMonoid {M N : Type*} [Primcodable M] [Primcodable N]
    [Monoid M] [Monoid N] [IsComputableMonoid M] (e : M ≃* N) (he : _root_.Computable e) :
    IsComputableMonoid N := { toIsComputableMul := e.isComputableMul he }

/-- Transport `IsComputableAddMonoid` forward along a computable additive equivalence. -/
theorem AddEquiv.isComputableAddMonoid {A B : Type*} [Primcodable A] [Primcodable B]
    [AddMonoid A] [AddMonoid B] [IsComputableAddMonoid A] (e : A ≃+ B) (he : _root_.Computable e) :
    IsComputableAddMonoid B := { toIsComputableAdd := e.isComputableAdd he }

/-- Transport `IsComputableGroup` forward along a computable multiplicative equivalence `G ≃* H`. -/
theorem MulEquiv.isComputableGroup {G H : Type*} [Primcodable G] [Primcodable H] [Group G] [Group H]
    [IsComputableGroup G] (e : G ≃* H) (he : _root_.Computable e) : IsComputableGroup H := by
  have hsymm := Equiv.computable_symm_of_computable (e := e.toEquiv) he
  refine { toIsComputableMonoid := e.isComputableMonoid he
           computable_inv := (he.comp (computable_inv.comp hsymm)).of_eq fun x ↦ ?_ }
  change e (e.symm x)⁻¹ = x⁻¹; rw [map_inv, e.apply_symm_apply]

/-- Transport `IsComputableAddGroup` forward along a computable additive equivalence `A ≃+ B`. -/
theorem AddEquiv.isComputableAddGroup {A B : Type*} [Primcodable A] [Primcodable B] [AddGroup A]
    [AddGroup B] [IsComputableAddGroup A] (e : A ≃+ B) (he : _root_.Computable e) :
    IsComputableAddGroup B := by
  have hsymm := Equiv.computable_symm_of_computable (e := e.toEquiv) he
  refine { toIsComputableAddMonoid := e.isComputableAddMonoid he
           computable_neg := (he.comp (computable_neg.comp hsymm)).of_eq fun x ↦ ?_ }
  change e (-e.symm x) = -x; rw [map_neg, e.apply_symm_apply]

/-- Transport `IsComputableSemiring` forward along a computable ring equivalence `R ≃+* S`. -/
theorem RingEquiv.isComputableSemiring {R S : Type*} [Primcodable R] [Primcodable S] [Semiring R]
    [Semiring S] [IsComputableSemiring R] (e : R ≃+* S) (he : _root_.Computable e) :
    IsComputableSemiring S :=
  isComputableSemiring_iff.mpr
    ⟨(e.toAddEquiv.isComputableAdd he).computable_add,
      (e.toMulEquiv.isComputableMul he).computable_mul⟩

/-- Transport `IsComputableRing` forward along a computable ring equivalence `R ≃+* S`. -/
theorem RingEquiv.isComputableRing {R S : Type*} [Primcodable R] [Primcodable S]
    [Ring R] [Ring S] [IsComputableRing R] (e : R ≃+* S) (he : _root_.Computable e) :
    IsComputableRing S :=
  isComputableRing_iff.mpr ⟨(e.toAddEquiv.isComputableAdd he).computable_add,
    (e.toAddEquiv.isComputableAddGroup he).computable_neg,
    (e.toMulEquiv.isComputableMul he).computable_mul⟩

/-- Transport `IsComputableModule R` forward along a computable `R`-linear equivalence. -/
theorem LinearEquiv.isComputableModule {R M N : Type*} [Primcodable R] [Primcodable M]
    [Primcodable N] [Semiring R] [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
    [hM : IsComputableModule R M] (e : M ≃ₗ[R] N) (he : _root_.Computable e) :
    IsComputableModule R N := by
  have hsymm := Equiv.computable_symm_of_computable (e := e.toEquiv) he
  have _ : IsComputableAddMonoid M := hM.toIsComputableAddMonoid
  refine { toIsComputableSemiring := hM.toIsComputableSemiring
           toIsComputableAddMonoid := e.toAddEquiv.isComputableAddMonoid he
           computable_smul := Computable₂.mk <|
             (he.comp (computable₂_smul.comp Computable.fst (hsymm.comp Computable.snd))).of_eq
               fun ⟨r, x⟩ ↦ ?_ }
  change e (r • e.symm x) = r • x; rw [e.map_smul, e.apply_symm_apply]

/-! ### Direct products, canonical module actions, and standard models -/

private lemma computable₂_prodMap {α₁ α₂ β₁ β₂ γ₁ γ₂ : Type*}
    [Primcodable α₁] [Primcodable α₂] [Primcodable β₁] [Primcodable β₂]
    [Primcodable γ₁] [Primcodable γ₂] {f : α₁ → β₁ → γ₁} {g : α₂ → β₂ → γ₂}
    (hf : Computable₂ f) (hg : Computable₂ g) :
    Computable₂ (fun (p : α₁ × α₂) (q : β₁ × β₂) ↦ (f p.1 q.1, g p.2 q.2)) :=
  Computable₂.mk <|
    (hf.comp (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd)).pair
      (hg.comp (Computable.snd.comp Computable.fst) (Computable.snd.comp Computable.snd))

/-- Direct product of computable multiplicative carriers is computable. -/
instance instIsComputableMulProd {M N : Type*} [Primcodable M] [Primcodable N]
    [Mul M] [Mul N] [IsComputableMul M] [IsComputableMul N] : IsComputableMul (M × N) :=
  ⟨computable₂_prodMap computable₂_mul computable₂_mul⟩

/-- Direct product of computable additive carriers is computable. -/
instance instIsComputableAddProd {A B : Type*} [Primcodable A] [Primcodable B]
    [Add A] [Add B] [IsComputableAdd A] [IsComputableAdd B] : IsComputableAdd (A × B) :=
  ⟨computable₂_prodMap computable₂_add computable₂_add⟩

/-- Direct product of computable monoids is a computable monoid. -/
instance instIsComputableMonoidProd {M N : Type*} [Primcodable M] [Primcodable N]
    [Monoid M] [Monoid N] [IsComputableMonoid M] [IsComputableMonoid N] :
    IsComputableMonoid (M × N) := {}

/-- Direct product of computable additive monoids is a computable additive monoid. -/
instance instIsComputableAddMonoidProd {A B : Type*} [Primcodable A] [Primcodable B]
    [AddMonoid A] [AddMonoid B] [IsComputableAddMonoid A] [IsComputableAddMonoid B] :
    IsComputableAddMonoid (A × B) := {}

/-- Direct product of computable groups is a computable group. -/
instance instIsComputableGroupProd {G H : Type*} [Primcodable G] [Primcodable H]
    [Group G] [Group H] [IsComputableGroup G] [IsComputableGroup H] : IsComputableGroup (G × H) :=
  { computable_inv := (computable_inv.comp Computable.fst).pair
      (computable_inv.comp Computable.snd) }

/-- Direct product of computable additive groups is a computable additive group. -/
instance instIsComputableAddGroupProd {A B : Type*} [Primcodable A] [Primcodable B]
    [AddGroup A] [AddGroup B] [IsComputableAddGroup A] [IsComputableAddGroup B] :
    IsComputableAddGroup (A × B) :=
  { computable_neg := (computable_neg.comp Computable.fst).pair
      (computable_neg.comp Computable.snd) }

/-- Direct product of computable semirings is a computable semiring. -/
instance instIsComputableSemiringProd {R S : Type*} [Primcodable R] [Primcodable S]
    [Semiring R] [Semiring S] [IsComputableSemiring R] [IsComputableSemiring S] :
    IsComputableSemiring (R × S) := {}

/-- Direct product of computable rings is a computable ring. -/
instance instIsComputableRingProd {R S : Type*} [Primcodable R] [Primcodable S]
    [Ring R] [Ring S] [IsComputableRing R] [IsComputableRing S] : IsComputableRing (R × S) := {}

/-- Direct product of computable scalar actions is a computable scalar action. -/
instance instIsComputableSMulProd {R M N : Type*} [Primcodable R] [Primcodable M] [Primcodable N]
    [SMul R M] [SMul R N] [IsComputableSMul R M] [IsComputableSMul R N] :
    IsComputableSMul R (M × N) :=
  ⟨Computable₂.mk <|
    (computable₂_smul.comp Computable.fst (Computable.fst.comp Computable.snd)).pair
      (computable₂_smul.comp Computable.fst (Computable.snd.comp Computable.snd))⟩

/-- Direct product of computable `R`-modules is a computable `R`-module. -/
instance instIsComputableModuleProd {R M N : Type*} [Primcodable R] [Primcodable M] [Primcodable N]
    [Semiring R] [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
    [hM : IsComputableModule R M] [hN : IsComputableModule R N] : IsComputableModule R (M × N) :=
  { toIsComputableSemiring := hM.toIsComputableSemiring
    toIsComputableAddMonoid := @instIsComputableAddMonoidProd M N _ _ _ _
      hM.toIsComputableAddMonoid hN.toIsComputableAddMonoid
    computable_smul := instIsComputableSMulProd.computable_smul }

/-- Every computable multiplicative carrier has a computable left-multiplication self-action. -/
instance instIsComputableSMulSelf {M : Type*} [Primcodable M] [Mul M] [IsComputableMul M] :
    IsComputableSMul M M := ⟨computable₂_mul⟩

/-- Every computable semiring `R` is a computable left module over itself. -/
instance instIsComputableModuleSelf {R : Type*} [Primcodable R] [Semiring R]
    [IsComputableSemiring R] : IsComputableModule R R := {}

/-- The natural numbers `ℕ` form a computable semiring. -/
instance instIsComputableSemiringNat : IsComputableSemiring ℕ :=
  { computable_add := Primrec.nat_add.to_comp, computable_mul := Primrec.nat_mul.to_comp }

/-- The integers `ℤ` form a computable ring. -/
instance instIsComputableRingInt : IsComputableRing ℤ := isComputableRing_iff.mpr
  ⟨Computability.primrec_int_add.to_comp, Computability.primrec_int_neg.to_comp,
    Computability.primrec_int_mul.to_comp⟩

/-- The rational numbers `ℚ` form a computable ring. -/
instance instIsComputableRingRat : IsComputableRing ℚ := isComputableRing_iff.mpr
  ⟨Computability.computable_rat_add, Computability.computable_rat_neg,
    Computability.computable_rat_mul⟩

/-- Every computable additive monoid has a computable `ℕ`-action `n • x`. -/
instance instIsComputableSMulNat {A : Type*} [Primcodable A] [AddMonoid A]
    [IsComputableAddMonoid A] : IsComputableSMul ℕ A := ⟨computable₂_nsmul⟩

/-- Every computable additive commutative monoid is a computable `ℕ`-module. -/
instance instIsComputableModuleNat {A : Type*} [Primcodable A] [AddCommMonoid A]
    [IsComputableAddMonoid A] : IsComputableModule ℕ A := {}

/-- Every computable additive group has a computable `ℤ`-action `z • x`. -/
instance instIsComputableSMulInt {A : Type*} [Primcodable A] [AddGroup A]
    [IsComputableAddGroup A] : IsComputableSMul ℤ A := ⟨computable₂_zsmul⟩

/-- Every computable additive commutative group is a computable `ℤ`-module. -/
instance instIsComputableModuleInt {A : Type*} [Primcodable A] [AddCommGroup A]
    [IsComputableAddGroup A] : IsComputableModule ℤ A := {}
namespace ZMod

/-- Canonical `Primcodable` encoding of `ZMod n` for nonzero `n` via `ZMod.finEquiv n`. -/
instance instPrimcodable (n : ℕ) [NeZero n] : Primcodable (ZMod n) :=
  Primcodable.ofEquiv (Fin n) (ZMod.finEquiv n).symm.toEquiv

/-- For every nonzero modulus `n`, the residue ring `ZMod n` is a computable ring. -/
instance instIsComputableRing (n : ℕ) [NeZero n] : IsComputableRing (ZMod n) :=
  { computable_add :=
      (Primrec.dom_finite (Function.uncurry ((· + ·) : ZMod n → ZMod n → ZMod n))).to₂.to_comp
    computable_neg := (Primrec.dom_finite (Neg.neg : ZMod n → ZMod n)).to_comp
    computable_mul :=
      (Primrec.dom_finite (Function.uncurry ((· * ·) : ZMod n → ZMod n → ZMod n))).to₂.to_comp }

end ZMod

namespace FreeMonoid

/-- Canonical list equivalence `FreeMonoid α ≃ List α`. -/
def equivList (α : Type*) : FreeMonoid α ≃ List α :=
  ⟨FreeMonoid.toList, FreeMonoid.ofList, FreeMonoid.ofList_toList, FreeMonoid.toList_ofList⟩

/-- Definitional unfolding of `FreeMonoid.equivList`. -/
theorem equivList_def (α : Type*) : equivList α =
    ⟨FreeMonoid.toList, FreeMonoid.ofList, FreeMonoid.ofList_toList, FreeMonoid.toList_ofList⟩ :=
  (rfl)

/-- Forward evaluation of `FreeMonoid.equivList` is `FreeMonoid.toList`. -/
@[simp, grind =] theorem equivList_apply {α : Type*} (w : FreeMonoid α) :
    equivList α w = w.toList := (rfl)

/-- Inverse evaluation of `FreeMonoid.equivList` is `FreeMonoid.ofList`. -/
@[simp, grind =] theorem equivList_symm_apply {α : Type*} (l : List α) :
    (equivList α).symm l = FreeMonoid.ofList l := (rfl)

/-- Canonical `Primcodable` instance on `FreeMonoid α` transported from `List α`. -/
instance instPrimcodable {α : Type*} [Primcodable α] : Primcodable (FreeMonoid α) :=
  Primcodable.ofEquiv (List α) (equivList α)

/-- `FreeMonoid.toList` is primitive recursive on `[Primcodable α]`. -/
theorem primrec_toList {α : Type*} [Primcodable α] :
    Primrec (FreeMonoid.toList : FreeMonoid α → List α) :=
  (Primrec.of_equiv (e := equivList α)).of_eq equivList_apply

/-- `FreeMonoid.ofList` is primitive recursive on `[Primcodable α]`. -/
theorem primrec_ofList {α : Type*} [Primcodable α] :
    Primrec (FreeMonoid.ofList : List α → FreeMonoid α) :=
  (Primrec.of_equiv_symm (e := equivList α)).of_eq equivList_symm_apply

/-- The free monoid `FreeMonoid α` on any `Primcodable` alphabet `α` is a computable monoid under
word concatenation. -/
instance instIsComputableMonoid {α : Type*} [Primcodable α] :
    IsComputableMonoid (FreeMonoid α) :=
  { computable_mul := (primrec_ofList.comp
      (Primrec.list_append.comp (primrec_toList.comp Primrec.fst)
        (primrec_toList.comp Primrec.snd))).to₂.to_comp }

end FreeMonoid

/-! ### Fröhlich--Shepherdson--Rabin Automatic Inversion Theorem -/

/-- The predicate `IsUnit : M → Prop` is computably enumerable in every computable monoid `M`. -/
theorem rePred_isUnit {M : Type*} [Primcodable M] [Monoid M] [IsComputableMonoid M] :
    REPred (IsUnit : M → Prop) := by
  have h1 : ComputablePred fun q : M × (M × M) ↦ q.1 * q.2.1 = 1 :=
    (Computable.fst.mul (Computable.fst.comp Computable.snd)).computablePred_eq
      (Computable.const (1 : M))
  have h2 : ComputablePred fun q : M × (M × M) ↦ q.2.2 * q.1 = 1 :=
    ((Computable.snd.comp Computable.snd).mul Computable.fst).computablePred_eq
      (Computable.const (1 : M))
  refine (PaperLib.REPred.exists_primcodable (h1.to_re.and h2.to_re)).of_eq fun x ↦ ?_
  refine ⟨fun ⟨⟨y, z⟩, hxy, hzx⟩ ↦ ?_, fun ⟨u, hux⟩ ↦ hux ▸ ⟨(↑u⁻¹, ↑u⁻¹), u.mul_inv, u.inv_mul⟩⟩
  have hyz : z = y := by
    calc z = z * (x * y) := by rw [hxy, mul_one]
      _ = y := by rw [← mul_assoc, hzx, one_mul]
  exact ⟨⟨x, y, hxy, hyz ▸ hzx⟩, rfl⟩

/-- **Fröhlich--Shepherdson--Rabin Automatic Inversion Theorem**: in any `Primcodable` division
ring `D` whose ring operations (`+`, `-`, `*`) are computable, totalized multiplicative inversion
`(·⁻¹) : D → D` (sending `0` to `0`) is automatically computable, without assuming effective
invertibility a priori. -/
theorem computable_inv_of_divisionRing {D : Type*} [Primcodable D] [DivisionRing D]
    [IsComputableRing D] : Computable (Inv.inv : D → D) := by
  classical
  let check (p : D × ℕ) (y : D) : Option D := bif decide (p.1 * y = 1) then some y else Option.none
  have hcheck : Computable₂ check := Computable.to₂ <| Computable.cond
    (Primrec.eq.decide.to_comp.comp
      ((Computable.fst.comp Computable.fst).mul Computable.snd) (Computable.const (1 : D)))
    (Computable.option_some.comp Computable.snd) (Computable.const Option.none)
  let step (x : D) (n : ℕ) : Option D :=
    if x = 0 then some 0 else (decode (α := D) n).bind fun y ↦ check (x, n) y
  have hstep : Computable₂ step := by
    have hz : Computable fun p : D × ℕ ↦ decide (p.1 = 0) :=
      Primrec.eq.decide.to_comp.comp Computable.fst (Computable.const (0 : D))
    have hnz : Computable fun p : D × ℕ ↦ (decode (α := D) p.2).bind fun y ↦ check p y :=
      Computable.option_bind (Computable.decode.comp Computable.snd) hcheck
    refine (Computable.cond hz (Computable.const (some (0 : D))) hnz).of_eq fun p ↦ ?_
    dsimp only [step]; by_cases hx : p.1 = 0 <;> simp [hx]
  refine (Partrec.rfindOpt hstep).of_eq_tot fun x ↦ ?_
  by_cases hx : x = 0
  · subst hx; rw [inv_zero]
    have hdom : (Nat.rfindOpt (step 0)).Dom := Nat.rfindOpt_dom.mpr ⟨0, 0, by simp [step]⟩
    have hmem := Part.get_mem hdom; obtain ⟨n, hn⟩ := Nat.rfindOpt_spec hmem
    rw [Option.mem_def, show step 0 n = some 0 by simp [step], Option.some.injEq] at hn
    exact Eq.ndrec (motive := fun y ↦ y ∈ Nat.rfindOpt (step 0)) hmem hn.symm
  · have hstep_inv : step x (encode x⁻¹) = some x⁻¹ := by
      dsimp only [step, check]
      rw [ite_eq_right_iff.mpr fun h ↦ (hx h).elim, encodek, Option.bind_some,
        decide_eq_true (mul_inv_cancel₀ hx), Bool.cond_true]
    have hdom : (Nat.rfindOpt (step x)).Dom := Nat.rfindOpt_dom.mpr ⟨encode x⁻¹, x⁻¹, hstep_inv⟩
    have hmem := Part.get_mem hdom; obtain ⟨n, hn⟩ := Nat.rfindOpt_spec hmem
    rw [Option.mem_def, show step x n = _ from ite_eq_right_iff.mpr fun h ↦ (hx h).elim,
      Option.bind_eq_some_iff] at hn
    obtain ⟨y, _, hy⟩ := hn; dsimp only [check] at hy
    by_cases hxy : x * y = 1
    · rw [decide_eq_true hxy, Bool.cond_true, Option.some.injEq] at hy
      exact ((inv_eq_of_mul_eq_one_right hxy).trans hy) ▸ hmem
    · simp [hxy] at hy

/-- Totalized division `(· / ·) : D → D → D` is automatically computable in any computable
division ring `D`. -/
theorem computable₂_div_of_divisionRing {D : Type*} [Primcodable D] [DivisionRing D]
    [IsComputableRing D] : Computable₂ ((· / ·) : D → D → D) :=
  Computable₂.mk <|
    (Computable.fst.mul (computable_inv_of_divisionRing.comp Computable.snd)).of_eq
      fun p ↦ (div_eq_mul_inv p.1 p.2).symm

/-- Totalized integer exponentiation `(· ^ ·) : D → ℤ → D` is automatically computable in any
computable division ring `D`. -/
theorem computable₂_zpow_of_divisionRing {D : Type*} [Primcodable D] [DivisionRing D]
    [IsComputableRing D] : Computable₂ ((· ^ ·) : D → ℤ → D) :=
  computable₂_intCases
    (computable₂_npow.comp (Computable.fst.comp Computable.fst) Computable.snd)
    (computable_inv_of_divisionRing.comp (computable₂_npow.comp (Computable.fst.comp Computable.fst)
      (Computable.succ.comp Computable.snd)))
    (fun x n ↦ (zpow_natCast x n).symm) (fun x n ↦ (zpow_negSucc x n).symm)

/-- **Automatic Group Inversion**: in any `Primcodable` group `G` with computable multiplication,
group inversion `(·⁻¹) : G → G` is automatically computable via unbounded search. -/
theorem computable_inv_of_isComputableMul {G : Type*} [Primcodable G] [Group G]
    [IsComputableMul G] : Computable (Inv.inv : G → G) := by
  classical
  let check (p : G × ℕ) (y : G) : Option G := bif decide (p.1 * y = 1) then some y else Option.none
  have hcheck : Computable₂ check := Computable.to₂ <| Computable.cond
    (Primrec.eq.decide.to_comp.comp
      ((Computable.fst.comp Computable.fst).mul Computable.snd) (Computable.const (1 : G)))
    (Computable.option_some.comp Computable.snd) (Computable.const Option.none)
  let step (x : G) (n : ℕ) : Option G := (decode (α := G) n).bind fun y ↦ check (x, n) y
  have hstep : Computable₂ step :=
    Computable.to₂ <| Computable.option_bind (Computable.decode.comp Computable.snd) hcheck
  refine (Partrec.rfindOpt hstep).of_eq_tot fun x ↦ ?_
  have hdom : (Nat.rfindOpt (step x)).Dom :=
    Nat.rfindOpt_dom.mpr ⟨encode x⁻¹, x⁻¹, by simp [step, check, encodek]⟩
  have hmem := Part.get_mem hdom; obtain ⟨n, hn⟩ := Nat.rfindOpt_spec hmem
  rw [Option.mem_def, Option.bind_eq_some_iff] at hn; obtain ⟨y, _, hy⟩ := hn
  dsimp only [check] at hy
  by_cases hxy : x * y = 1
  · rw [decide_eq_true hxy, Bool.cond_true, Option.some.injEq] at hy
    exact ((inv_eq_of_mul_eq_one_right hxy).trans hy) ▸ hmem
  · simp [hxy] at hy

/-- Every `Primcodable` group with computable multiplication is a computable group. -/
theorem isComputableGroup_of_isComputableMul (G : Type*) [Primcodable G] [Group G]
    [IsComputableMul G] : IsComputableGroup G :=
  isComputableGroup_iff.mpr ⟨computable₂_mul, computable_inv_of_isComputableMul⟩

/-- Every `Primcodable` additive group with computable addition is a computable additive group. -/
theorem isComputableAddGroup_of_isComputableAdd (A : Type*) [Primcodable A] [AddGroup A]
    [IsComputableAdd A] : IsComputableAddGroup A := by
  let _ : Primcodable (Multiplicative A) := Primcodable.ofEquiv A Multiplicative.toAdd
  have hto := (Primrec.of_equiv (e := Multiplicative.toAdd (α := A))).to_comp
  have hof := (Primrec.of_equiv_symm (e := Multiplicative.toAdd (α := A))).to_comp
  have _ : IsComputableMul (Multiplicative A) :=
    ⟨Computable₂.mk <| hof.comp ((hto.comp Computable.fst).add (hto.comp Computable.snd))⟩
  have _ : IsComputableGroup (Multiplicative A) :=
    isComputableGroup_of_isComputableMul (Multiplicative A)
  exact isComputableAddGroup_iff.mpr ⟨computable₂_add, (hto.comp (computable_inv.comp hof)).of_eq
    fun _ ↦ rfl⟩

/-! ### Mal'cev--Rabin Non-Auto-Stability Construction -/

private noncomputable def malcevRabinPred (A : Set ℕ) (n : ℕ) : Bool := by
  classical exact decide (n ∈ A)

private lemma malcevRabinPred_eq_true_iff {A : Set ℕ} {n : ℕ} :
    malcevRabinPred A n = true ↔ n ∈ A := by classical simp [malcevRabinPred]

private def malcevRabinNat (p : ℕ → Bool) (m : ℕ) : ℕ :=
  if m < 4 then m
  else if p ((m - 4) / 3) then
    if (m - 4) % 3 = 0 then m + 1 else if (m - 4) % 3 = 1 then m - 1 else m
  else m

private lemma malcevRabinNat_involutive (p : ℕ → Bool) (m : ℕ) :
    malcevRabinNat p (malcevRabinNat p m) = m := by
  by_cases hm4 : m < 4
  · simp [malcevRabinNat, hm4]
  · by_cases hp : p ((m - 4) / 3) = true
    · by_cases hr0 : (m - 4) % 3 = 0
      · rw [show malcevRabinNat p m = m + 1 by simp [malcevRabinNat, hm4, hp, hr0]]
        dsimp only [malcevRabinNat]
        rw [ite_eq_right_iff.mpr fun h ↦ by omega, show (m + 1 - 4) / 3 = (m - 4) / 3 by omega,
          ite_eq_left_iff.mpr fun h ↦ (h hp).elim, ite_eq_right_iff.mpr fun h ↦ by omega,
          ite_eq_left_iff.mpr fun h ↦ False.elim (h (by omega))]; omega
      · by_cases hr1 : (m - 4) % 3 = 1
        · rw [show malcevRabinNat p m = m - 1 by simp [malcevRabinNat, hm4, hp, hr1]]
          dsimp only [malcevRabinNat]
          rw [ite_eq_right_iff.mpr fun h ↦ by omega, show (m - 1 - 4) / 3 = (m - 4) / 3 by omega,
            ite_eq_left_iff.mpr fun h ↦ (h hp).elim,
            ite_eq_left_iff.mpr fun h ↦ False.elim (h (by omega))]; omega
        · simp [malcevRabinNat, hm4, hp, hr0, hr1]
    · simp [malcevRabinNat, hm4, hp]

private noncomputable def malcevRabinFun (A : Set ℕ) : ℤ → ℤ
  | Int.ofNat m => Int.ofNat (malcevRabinNat (malcevRabinPred A) m)
  | Int.negSucc k => Int.negSucc k

private lemma malcevRabinFun_involutive (A : Set ℕ) : Function.Involutive (malcevRabinFun A) :=
  fun z ↦ by
    cases z with
    | ofNat m => exact congrArg Int.ofNat (malcevRabinNat_involutive (malcevRabinPred A) m)
    | negSucc _ => rfl

/-- The Mal'cev--Rabin self-inverse permutation of `ℤ` associated with `A : Set ℕ`: for each
`n ∈ A`, it transposes `3 * (n + 1) + 1` and `3 * (n + 1) + 2`, and fixes every other integer. -/
noncomputable def malcevRabinPerm (A : Set ℕ) : Equiv.Perm ℤ :=
  ⟨malcevRabinFun A, malcevRabinFun A, malcevRabinFun_involutive A, malcevRabinFun_involutive A⟩

/-- Explicit trichotomy characterization of `malcevRabinPerm A` on every integer `z : ℤ`. -/
theorem malcevRabinPerm_def (A : Set ℕ) (z : ℤ) :
    (∃ n ∈ A, z = 3 * (n + 1) + 1 ∧ malcevRabinPerm A z = 3 * (n + 1) + 2) ∨
      (∃ n ∈ A, z = 3 * (n + 1) + 2 ∧ malcevRabinPerm A z = 3 * (n + 1) + 1) ∨
      ((∀ n ∈ A, z ≠ 3 * (n + 1) + 1 ∧ z ≠ 3 * (n + 1) + 2) ∧ malcevRabinPerm A z = z) := by
  change (∃ n ∈ A, z = 3 * (n + 1) + 1 ∧ malcevRabinFun A z = 3 * (n + 1) + 2) ∨
    (∃ n ∈ A, z = 3 * (n + 1) + 2 ∧ malcevRabinFun A z = 3 * (n + 1) + 1) ∨
    ((∀ n ∈ A, z ≠ 3 * (n + 1) + 1 ∧ z ≠ 3 * (n + 1) + 2) ∧ malcevRabinFun A z = z)
  cases z with
  | negSucc _ => exact Or.inr (Or.inr ⟨fun _ _ ↦ ⟨by omega, by omega⟩, rfl⟩)
  | ofNat m =>
    change (∃ n ∈ A, (m : ℤ) = 3 * (n + 1) + 1 ∧
        ((malcevRabinNat (malcevRabinPred A) m : ℕ) : ℤ) = 3 * (n + 1) + 2) ∨
      (∃ n ∈ A, (m : ℤ) = 3 * (n + 1) + 2 ∧
        ((malcevRabinNat (malcevRabinPred A) m : ℕ) : ℤ) = 3 * (n + 1) + 1) ∨
      ((∀ n ∈ A, (m : ℤ) ≠ 3 * (n + 1) + 1 ∧ (m : ℤ) ≠ 3 * (n + 1) + 2) ∧
        ((malcevRabinNat (malcevRabinPred A) m : ℕ) : ℤ) = (m : ℤ))
    by_cases hm4 : m < 4
    · exact Or.inr (Or.inr ⟨fun _ _ ↦ ⟨by omega, by omega⟩, by simp [malcevRabinNat, hm4]⟩)
    · by_cases hp : malcevRabinPred A ((m - 4) / 3) = true
      · have hnA : (m - 4) / 3 ∈ A := malcevRabinPred_eq_true_iff.mp hp
        by_cases hr0 : (m - 4) % 3 = 0
        · refine Or.inl ⟨(m - 4) / 3, hnA, by exact_mod_cast (by omega : m = _), ?_⟩
          rw [show malcevRabinNat (malcevRabinPred A) m = m + 1 by
            simp [malcevRabinNat, hm4, hp, hr0]]
          exact_mod_cast (by omega : m + 1 = _)
        · by_cases hr1 : (m - 4) % 3 = 1
          · refine Or.inr (Or.inl ⟨(m - 4) / 3, hnA, by exact_mod_cast (by omega : m = _), ?_⟩)
            rw [show malcevRabinNat (malcevRabinPred A) m = m - 1 by
              simp [malcevRabinNat, hm4, hp, hr1]]
            exact_mod_cast (by omega : m - 1 = _)
          · refine Or.inr (Or.inr ⟨fun n _ ↦ ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩,
              by simp [malcevRabinNat, hm4, hp, hr0, hr1]⟩)
            · exact absurd (by exact_mod_cast heq : m = 3 * (n + 1) + 1) (by omega)
            · exact absurd (by exact_mod_cast heq : m = 3 * (n + 1) + 2) (by omega)
      · have hnA : (m - 4) / 3 ∉ A := mt malcevRabinPred_eq_true_iff.mpr hp
        refine Or.inr (Or.inr ⟨fun n hn ↦ ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩,
          by simp [malcevRabinNat, hm4, hp]⟩)
        · have : m = 3 * (n + 1) + 1 := by exact_mod_cast heq
          exact hnA ((show (m - 4) / 3 = n by omega) ▸ hn)
        · have : m = 3 * (n + 1) + 2 := by exact_mod_cast heq
          exact hnA ((show (m - 4) / 3 = n by omega) ▸ hn)

/-- `malcevRabinPerm A` is its own inverse. -/
@[simp, grind =] theorem symm_malcevRabinPerm (A : Set ℕ) :
    (malcevRabinPerm A).symm = malcevRabinPerm A := (rfl)

/-- `malcevRabinPerm A` is an involution on `ℤ`. -/
@[simp, grind =] theorem malcevRabinPerm_apply_apply (A : Set ℕ) (z : ℤ) :
    malcevRabinPerm A (malcevRabinPerm A z) = z := malcevRabinFun_involutive A z

private lemma malcevRabinPerm_fix_of_not_pair {A : Set ℕ} {z : ℤ}
    (h1 : ∀ n ∈ A, z ≠ 3 * (n + 1) + 1) (h2 : ∀ n ∈ A, z ≠ 3 * (n + 1) + 2) :
    malcevRabinPerm A z = z := by
  rcases malcevRabinPerm_def A z with ⟨n, hn, hz, _⟩ | ⟨n, hn, hz, _⟩ | ⟨_, hfix⟩
  · exact (h1 n hn hz).elim
  · exact (h2 n hn hz).elim
  · exact hfix

/-- `malcevRabinPerm A` fixes every integer strictly below `4`. -/
theorem malcevRabinPerm_of_lt_four (A : Set ℕ) {z : ℤ} (hz : z < 4) : malcevRabinPerm A z = z :=
  malcevRabinPerm_fix_of_not_pair (fun _ _ ↦ by omega) (fun _ _ ↦ by omega)

/-- `malcevRabinPerm A` fixes `0`. -/
@[simp, grind =] theorem malcevRabinPerm_zero (A : Set ℕ) : malcevRabinPerm A 0 = 0 := (rfl)

/-- `malcevRabinPerm A` fixes `1`. -/
@[simp, grind =] theorem malcevRabinPerm_one (A : Set ℕ) : malcevRabinPerm A 1 = 1 := (rfl)

/-- `malcevRabinPerm A` fixes every multiple `3 * z` of `3`. -/
@[simp, grind =] theorem malcevRabinPerm_three_mul (A : Set ℕ) (z : ℤ) :
    malcevRabinPerm A (3 * z) = 3 * z :=
  malcevRabinPerm_fix_of_not_pair (fun _ _ ↦ by omega) (fun _ _ ↦ by omega)

/-- `malcevRabinPerm A` fixes every integer divisible by `3`. -/
theorem malcevRabinPerm_of_three_dvd (A : Set ℕ) {z : ℤ} (hz : 3 ∣ z) :
    malcevRabinPerm A z = z := by
  obtain ⟨k, rfl⟩ := hz; exact malcevRabinPerm_three_mul A k

/-- `malcevRabinPerm A` fixes `3 * (n + 1)` for every natural number `n`. -/
@[grind =] theorem malcevRabinPerm_three_mul_succ (A : Set ℕ) (n : ℕ) :
    malcevRabinPerm A (3 * (n + 1)) = 3 * (n + 1) :=
  malcevRabinPerm_three_mul A (n + 1)

/-- When `n ∈ A`, `malcevRabinPerm A` sends `3 * (n + 1) + 1` to `3 * (n + 1) + 2`. -/
@[simp] theorem malcevRabinPerm_three_mul_succ_add_one_of_mem {A : Set ℕ} {n : ℕ} (hn : n ∈ A) :
    malcevRabinPerm A (3 * (n + 1) + 1) = 3 * (n + 1) + 2 := by
  rcases malcevRabinPerm_def A (3 * (n + 1) + 1) with ⟨k, _, hk, hval⟩ | ⟨_, _, hk, _⟩ | ⟨hnot, _⟩
  · exact (show k = n by omega) ▸ hval
  · omega
  · exact False.elim ((hnot n hn).1 rfl)

/-- When `n ∉ A`, `malcevRabinPerm A` fixes `3 * (n + 1) + 1`. -/
@[simp] theorem malcevRabinPerm_three_mul_succ_add_one_of_notMem {A : Set ℕ} {n : ℕ} (hn : n ∉ A) :
    malcevRabinPerm A (3 * (n + 1) + 1) = 3 * (n + 1) + 1 :=
  malcevRabinPerm_fix_of_not_pair (fun k hk h ↦ hn ((show k = n by omega) ▸ hk))
    (fun _ _ ↦ by omega)

/-- When `n ∈ A`, `malcevRabinPerm A` sends `3 * (n + 1) + 2` to `3 * (n + 1) + 1`. -/
@[simp] theorem malcevRabinPerm_three_mul_succ_add_two_of_mem {A : Set ℕ} {n : ℕ} (hn : n ∈ A) :
    malcevRabinPerm A (3 * (n + 1) + 2) = 3 * (n + 1) + 1 := by
  simpa using congrArg (malcevRabinPerm A)
    (malcevRabinPerm_three_mul_succ_add_one_of_mem hn).symm

/-- When `n ∉ A`, `malcevRabinPerm A` fixes `3 * (n + 1) + 2`. -/
@[simp] theorem malcevRabinPerm_three_mul_succ_add_two_of_notMem {A : Set ℕ} {n : ℕ} (hn : n ∉ A) :
    malcevRabinPerm A (3 * (n + 1) + 2) = 3 * (n + 1) + 2 :=
  malcevRabinPerm_fix_of_not_pair (fun _ _ ↦ by omega)
    (fun k hk h ↦ hn ((show k = n by omega) ▸ hk))

/-- If `A` is a computable subset of `ℕ`, then `malcevRabinPerm A` is computable on `ℤ`. -/
theorem computable_malcevRabinPerm_of_computablePred {A : Set ℕ}
    (hA : ComputablePred (· ∈ A)) : Computable (malcevRabinPerm A) := by
  classical
  have hp : Computable (malcevRabinPred A) :=
    hA.decide.of_eq fun n ↦ by simp [malcevRabinPred]
  have hsub4 := Primrec.nat_sub.comp Primrec.id (Primrec.const 4)
  have hdecA := hp.comp ((Primrec.nat_div.comp hsub4 (Primrec.const 3)).to_comp)
  have hnat : Computable (malcevRabinNat (malcevRabinPred A)) := by
    have hm4 := (Primrec.nat_lt.comp Primrec.id (Primrec.const 4)).decide.to_comp
    have hmod3 := Primrec.nat_mod.comp hsub4 (Primrec.const 3)
    have hr0 := (Primrec.eq.comp hmod3 (Primrec.const 0)).decide.to_comp
    have hr1 := (Primrec.eq.comp hmod3 (Primrec.const 1)).decide.to_comp
    refine (Computable.cond hm4 Computable.id (Computable.cond hdecA
      (Computable.cond hr0 Computable.succ (Computable.cond hr1 Computable.pred Computable.id))
      Computable.id)).of_eq fun m ↦ ?_
    change (bif decide (m < 4) then m else bif malcevRabinPred A ((m - 4) / 3) then
      bif decide ((m - 4) % 3 = 0) then m + 1 else bif decide ((m - 4) % 3 = 1) then m.pred else m
      else m) = malcevRabinNat (malcevRabinPred A) m
    dsimp only [malcevRabinNat]
    cases malcevRabinPred A ((m - 4) / 3) <;>
      by_cases h1 : m < 4 <;> by_cases h3 : (m - 4) % 3 = 0 <;>
      by_cases h4 : (m - 4) % 3 = 1 <;> simp [h1, h3, h4, Nat.pred_eq_sub_one]
  exact (Computable.sumCasesOn Computability.primrec_intEquivNatSumNat.to_comp
    (Computability.primrec_int_ofNat.to_comp.comp (hnat.comp Computable.snd)).to₂
    (Computability.primrec_int_negSucc.to_comp.comp Computable.snd).to₂).of_eq
    fun z ↦ by cases z <;> rfl

/-- The commutative ring structure on `ℤ` obtained by pulling back standard `CommRing ℤ` along
`malcevRabinPerm A`. -/
@[instance_reducible]
noncomputable def malcevRabinCommRing (A : Set ℕ) : CommRing ℤ := (malcevRabinPerm A).commRing

/-- Definitional unfolding of `malcevRabinCommRing`. -/
theorem malcevRabinCommRing_def (A : Set ℕ) :
    malcevRabinCommRing A = (malcevRabinPerm A).commRing := (rfl)

/-- `(ℤ, malcevRabinCommRing A)` is a commutative integral domain. -/
theorem isDomain_malcevRabinCommRing (A : Set ℕ) :
    @IsDomain ℤ (malcevRabinCommRing A).toSemiring :=
  (malcevRabinPerm A).isDomain

/-- Explicit ring isomorphism from `(ℤ, malcevRabinCommRing A)` onto standard `ℤ`. -/
noncomputable def malcevRabinRingEquiv (A : Set ℕ) :
    @RingEquiv ℤ ℤ (malcevRabinCommRing A).toMul Int.instMul
      (malcevRabinCommRing A).toAdd Int.instAdd := (malcevRabinPerm A).ringEquiv

/-- The underlying function of `malcevRabinRingEquiv A` is `malcevRabinPerm A`. -/
@[simp, grind =] theorem malcevRabinRingEquiv_apply (A : Set ℕ) (z : ℤ) :
    malcevRabinRingEquiv A z = malcevRabinPerm A z := (rfl)

/-- **Rigidity of `ℤ` (Effective Auto-Stability Among Computable Copies)**: every ring isomorphism
`e : ℤ ≃+* R` onto a computable ring `R` is automatically two-way computable
(`e.toEquiv.Computable`), because `e` necessarily coincides with `Int.cast : ℤ → R`. -/
theorem RingEquiv.computable_of_int {R : Type*} [Primcodable R] [Ring R] [IsComputableRing R]
    (e : ℤ ≃+* R) : e.toEquiv.Computable :=
  (Equiv.computable_iff_computable e.toEquiv).mpr
    (computable_intCast.of_eq fun z ↦ by simp)

/-- Any two computable rings `R` and `S` classically ring-isomorphic to `ℤ` are computably
ring-isomorphic via `eR.symm.trans eS`. -/
theorem RingEquiv.computable_trans_of_int {R S : Type*} [Primcodable R] [Primcodable S]
    [Ring R] [Ring S] [IsComputableRing R] [IsComputableRing S]
    (eR : ℤ ≃+* R) (eS : ℤ ≃+* S) : (eR.symm.trans eS).toEquiv.Computable :=
  (Equiv.computable_iff_computable _).mpr
    ((RingEquiv.computable_of_int eS).1.comp (RingEquiv.computable_of_int eR).2)

/-- For any ring `R` and ring isomorphism `e : R ≃+* ℤ`, the unique ring isomorphism `ℤ ≃+* R`
is `e.symm`. -/
theorem RingEquiv.eq_symm_of_int {R : Type*} [Ring R] (e : R ≃+* ℤ) (φ : ℤ ≃+* R) (z : ℤ) :
    φ z = e.symm z :=
  e.injective <| by
    have h : (φ.trans e).toRingHom = RingHom.id ℤ := RingHom.ext_int _ _
    exact (DFunLike.congr_fun h z).trans (e.apply_symm_apply z).symm

private lemma ringEquiv_toEquiv_eq_symm_of_int {R : Type*} [inst : Ring R] (e : R ≃+* ℤ)
    (φ : ℤ ≃+* R) (z : ℤ) :
    (@RingEquiv.toEquiv ℤ R Int.instMul inst.toMul Int.instAdd inst.toAdd φ) z =
      (@RingEquiv.toEquiv R ℤ inst.toMul Int.instMul inst.toAdd Int.instAdd e).symm z :=
  RingEquiv.eq_symm_of_int e φ z

/-- **Rigidity of `ℤ` on `malcevRabinCommRing A`**: the unique classical ring isomorphism from
standard `ℤ` onto `(ℤ, malcevRabinCommRing A)` is `malcevRabinPerm A` itself. -/
theorem eq_malcevRabinPerm_of_ringEquiv (A : Set ℕ)
    (φ : @RingEquiv ℤ ℤ Int.instMul (malcevRabinCommRing A).toMul
      Int.instAdd (malcevRabinCommRing A).toAdd) (z : ℤ) :
    (@RingEquiv.toEquiv ℤ ℤ Int.instMul (malcevRabinCommRing A).toMul
      Int.instAdd (malcevRabinCommRing A).toAdd φ) z = malcevRabinPerm A z :=
  @ringEquiv_toEquiv_eq_symm_of_int ℤ (malcevRabinCommRing A).toRing (malcevRabinRingEquiv A) φ z

/-- When `n ∈ A`, transported addition in `malcevRabinCommRing A` sends `(3 * (n + 1), 1)` to
`3 * (n + 1) + 2`. -/
@[simp] theorem malcevRabin_add_three_mul_succ_one_of_mem {A : Set ℕ} {n : ℕ} (hn : n ∈ A) :
    (malcevRabinCommRing A).add (3 * (n + 1)) 1 = 3 * (n + 1) + 2 := by
  change (malcevRabinPerm A).symm (malcevRabinPerm A (3 * (n + 1)) + malcevRabinPerm A 1) = _
  rw [symm_malcevRabinPerm, malcevRabinPerm_three_mul_succ, malcevRabinPerm_one,
    malcevRabinPerm_three_mul_succ_add_one_of_mem hn]

/-- When `n ∉ A`, transported addition in `malcevRabinCommRing A` sends `(3 * (n + 1), 1)` to
`3 * (n + 1) + 1`. -/
@[simp] theorem malcevRabin_add_three_mul_succ_one_of_notMem {A : Set ℕ} {n : ℕ} (hn : n ∉ A) :
    (malcevRabinCommRing A).add (3 * (n + 1)) 1 = 3 * (n + 1) + 1 := by
  change (malcevRabinPerm A).symm (malcevRabinPerm A (3 * (n + 1)) + malcevRabinPerm A 1) = _
  rw [symm_malcevRabinPerm, malcevRabinPerm_three_mul_succ, malcevRabinPerm_one,
    malcevRabinPerm_three_mul_succ_add_one_of_notMem hn]

/-- Encoding dichotomy for `malcevRabinCommRing A`: adding `3 * (n + 1)` and `1` under the
transported addition yields `3 * (n + 1) + 2` when `n ∈ A` and `3 * (n + 1) + 1` when `n ∉ A`. -/
theorem malcevRabin_add_three_mul_succ_one (A : Set ℕ) (n : ℕ) :
    (n ∈ A ∧ (malcevRabinCommRing A).add (3 * (n + 1)) 1 = 3 * (n + 1) + 2) ∨
      (n ∉ A ∧ (malcevRabinCommRing A).add (3 * (n + 1)) 1 = 3 * (n + 1) + 1) := by
  by_cases hn : n ∈ A
  · exact Or.inl ⟨hn, malcevRabin_add_three_mul_succ_one_of_mem hn⟩
  · exact Or.inr ⟨hn, malcevRabin_add_three_mul_succ_one_of_notMem hn⟩

/-- **Mal'cev--Rabin Non-Auto-Stability Equivalence (Additive Form)**: addition in
`malcevRabinCommRing A` is computable on `ℤ` if and only if `A` is a computable subset of `ℕ`. -/
theorem isComputableAdd_malcevRabinCommRing_iff (A : Set ℕ) :
    @IsComputableAdd ℤ _ (malcevRabinCommRing A).toAdd ↔ ComputablePred (· ∈ A) := by
  refine ⟨fun hAdd ↦ ?_, fun hA ↦ ?_⟩
  · have hadd_comp := @IsComputableAdd.computable_add ℤ _ (malcevRabinCommRing A).toAdd hAdd
    have hthree : Computable fun n : ℕ ↦ (3 * ((n : ℤ) + 1) : ℤ) :=
      (Computable.const (3 : ℤ)).mul
        ((Computability.primrec_int_ofNat.to_comp).add (Computable.const (1 : ℤ)))
    have hlhs : Computable fun n : ℕ ↦ (malcevRabinCommRing A).add (3 * ((n : ℤ) + 1)) 1 :=
      hadd_comp.comp hthree (Computable.const (1 : ℤ))
    refine (hlhs.computablePred_eq (hthree.add (Computable.const (2 : ℤ)))).of_eq fun n ↦ ?_
    rcases malcevRabin_add_three_mul_succ_one A n with ⟨hn, heq⟩ | ⟨hn, heq⟩
    · rw [heq]; exact ⟨fun _ ↦ hn, fun _ ↦ rfl⟩
    · rw [heq]; exact ⟨fun h ↦ by omega, fun h ↦ (hn h).elim⟩
  · have hp := computable_malcevRabinPerm_of_computablePred hA
    exact @IsComputableAdd.mk ℤ _ (malcevRabinCommRing A).toAdd <|
      Computable₂.mk <| hp.comp ((hp.comp Computable.fst).add (hp.comp Computable.snd))

/-- **Mal'cev--Rabin Non-Auto-Stability Equivalence (Ring Form)**: the isomorphic ring copy
`malcevRabinCommRing A` on `ℤ` is a computable ring if and only if `A` is a computable subset of
`ℕ`. -/
theorem isComputableRing_malcevRabinCommRing_iff (A : Set ℕ) :
    @IsComputableRing ℤ _ (malcevRabinCommRing A).toRing ↔ ComputablePred (· ∈ A) := by
  refine ⟨fun hRing ↦ (isComputableAdd_malcevRabinCommRing_iff A).mp
    (@IsComputableAddMonoid.toIsComputableAdd ℤ _ (malcevRabinCommRing A).toAddMonoid
      (@IsComputableSemiring.toIsComputableAddMonoid ℤ _ (malcevRabinCommRing A).toSemiring
        (@IsComputableRing.toIsComputableSemiring ℤ _ (malcevRabinCommRing A).toRing hRing))),
    fun hA ↦ ?_⟩
  have hp := computable_malcevRabinPerm_of_computablePred hA
  exact (@isComputableRing_iff ℤ _ (malcevRabinCommRing A).toRing).mpr
    ⟨Computable₂.mk <| hp.comp ((hp.comp Computable.fst).add (hp.comp Computable.snd)),
      (hp.comp hp.neg).of_eq fun _ ↦ rfl,
      Computable₂.mk <| hp.comp ((hp.comp Computable.fst).mul (hp.comp Computable.snd))⟩

/-! ### Nontrivial Positive and Negative Separation Witnesses -/

/-- **Mal'cev--Rabin Non-Auto-Stability Witness (`CommRing ℤ`)**: there exists a commutative
integral domain structure on the nontrivial carrier `ℤ` that is ring-isomorphic to standard `ℤ` yet
has neither computable addition nor computable ring operations. -/
theorem exists_commRing_int_ringEquiv_not_isComputableAdd :
    ∃ inst : CommRing ℤ,
      @IsDomain ℤ inst.toSemiring ∧
      Nonempty (@RingEquiv ℤ ℤ inst.toMul Int.instMul inst.toAdd Int.instAdd) ∧
      ¬ @IsComputableAdd ℤ _ inst.toAdd ∧ ¬ @IsComputableRing ℤ _ inst.toRing :=
  ⟨malcevRabinCommRing Nat.Partrec.diagonalHaltingSet,
    isDomain_malcevRabinCommRing Nat.Partrec.diagonalHaltingSet,
    ⟨malcevRabinRingEquiv Nat.Partrec.diagonalHaltingSet⟩,
    (isComputableAdd_malcevRabinCommRing_iff _).mp.mt
      PaperLib.Nat.Partrec.not_computablePred_mem_diagonalHaltingSet,
    (isComputableRing_malcevRabinCommRing_iff _).mp.mt
      PaperLib.Nat.Partrec.not_computablePred_mem_diagonalHaltingSet⟩

/-- Positive witness for `IsComputableRing` on the nontrivial carrier `ℤ`. -/
theorem exists_commRing_int_isComputableRing :
    ∃ inst : CommRing ℤ, @IsComputableRing ℤ _ inst.toRing := ⟨inferInstance, inferInstance⟩

/-- Negative witness for `IsComputableAddGroup` and `IsComputableAddMonoid` on `ℤ`. -/
theorem exists_addGroup_int_addEquiv_not_isComputableAddGroup :
    ∃ inst : AddCommGroup ℤ,
      Nonempty (@AddEquiv ℤ ℤ inst.toAdd Int.instAdd) ∧
      ¬ @IsComputableAddMonoid ℤ _ inst.toAddMonoid ∧
      ¬ @IsComputableAddGroup ℤ _ inst.toAddGroup := by
  let R := malcevRabinCommRing Nat.Partrec.diagonalHaltingSet
  have hnotAdd := (isComputableAdd_malcevRabinCommRing_iff _).mp.mt
    PaperLib.Nat.Partrec.not_computablePred_mem_diagonalHaltingSet
  exact ⟨R.toAddCommGroup,
    ⟨@RingEquiv.toAddEquiv ℤ ℤ R.toMul Int.instMul R.toAdd Int.instAdd
      (malcevRabinRingEquiv Nat.Partrec.diagonalHaltingSet)⟩,
    fun hM ↦ hnotAdd (@IsComputableAddMonoid.toIsComputableAdd ℤ _ R.toAddMonoid hM),
    fun hG ↦ hnotAdd (@IsComputableAddMonoid.toIsComputableAdd ℤ _ R.toAddMonoid
      (@IsComputableAddGroup.toIsComputableAddMonoid ℤ _ R.toAddGroup hG))⟩
namespace Multiplicative

/-- Canonical `Primcodable` encoding of `Multiplicative α` via `Multiplicative.toAdd`. -/
instance instPrimcodable {α : Type*} [Primcodable α] :
    Primcodable (Multiplicative α) := Primcodable.ofEquiv α Multiplicative.toAdd

/-- `Multiplicative ℤ` is a computable group via `Multiplicative.toAdd`. -/
instance instIsComputableGroupInt : IsComputableGroup (Multiplicative ℤ) where
  computable_mul := ((Primrec.of_equiv_symm (e := Multiplicative.toAdd)).comp
    (Computability.primrec_int_add.comp
      ((Primrec.of_equiv (e := Multiplicative.toAdd)).comp Primrec.fst)
      ((Primrec.of_equiv (e := Multiplicative.toAdd)).comp Primrec.snd))).to₂.to_comp
  computable_inv := ((Primrec.of_equiv_symm (e := Multiplicative.toAdd)).comp
    (Computability.primrec_int_neg.comp (Primrec.of_equiv (e := Multiplicative.toAdd)))).to_comp

end Multiplicative

/-- Negative witness for `IsComputableGroup`, `IsComputableMonoid`, and `IsComputableMul` on the
nontrivial carrier `Multiplicative ℤ`. -/
theorem exists_group_multiplicative_int_mulEquiv_not_isComputableGroup :
    ∃ inst : CommGroup (Multiplicative ℤ),
      Nonempty (@MulEquiv (Multiplicative ℤ) (Multiplicative ℤ) inst.toMul _) ∧
      ¬ @IsComputableMul (Multiplicative ℤ) _ inst.toMul ∧
      ¬ @IsComputableMonoid (Multiplicative ℤ) _ inst.toMonoid ∧
      ¬ @IsComputableGroup (Multiplicative ℤ) _ inst.toGroup := by
  let e : Equiv.Perm (Multiplicative ℤ) := Multiplicative.toAdd.trans
    ((malcevRabinPerm Nat.Partrec.diagonalHaltingSet).trans Multiplicative.toAdd.symm)
  let G : CommGroup (Multiplicative ℤ) := e.commGroup
  have hnot : ¬ @IsComputableMul (Multiplicative ℤ) _ G.toMul := fun hMul ↦ by
    have hmul_comp := @IsComputableMul.computable_mul (Multiplicative ℤ) _ G.toMul hMul
    have hto := (Primrec.of_equiv (e := Multiplicative.toAdd (α := ℤ))).to_comp
    have hof := (Primrec.of_equiv_symm (e := Multiplicative.toAdd (α := ℤ))).to_comp
    exact PaperLib.Nat.Partrec.not_computablePred_mem_diagonalHaltingSet
      ((isComputableAdd_malcevRabinCommRing_iff _).mp
        (@IsComputableAdd.mk ℤ _ (malcevRabinCommRing Nat.Partrec.diagonalHaltingSet).toAdd <|
          Computable₂.mk <|
            hto.comp (hmul_comp.comp (hof.comp Computable.fst) (hof.comp Computable.snd))))
  exact ⟨G, ⟨e.mulEquiv⟩, hnot,
    fun hM ↦ hnot (@IsComputableMonoid.toIsComputableMul _ _ G.toMonoid hM),
    fun hG ↦ hnot (@IsComputableMonoid.toIsComputableMul _ _ G.toMonoid
      (@IsComputableGroup.toIsComputableMonoid _ _ G.toGroup hG))⟩

/-- Negative witness for `IsComputableSemiring` on `ℤ`, isomorphic to standard `ℤ`. -/
theorem exists_semiring_int_ringEquiv_not_isComputableSemiring :
    ∃ inst : Semiring ℤ,
      Nonempty (@RingEquiv ℤ ℤ inst.toMul Int.instMul inst.toAdd Int.instAdd) ∧
      ¬ @IsComputableSemiring ℤ _ inst := by
  let R := malcevRabinCommRing Nat.Partrec.diagonalHaltingSet
  have hnotAdd := (isComputableAdd_malcevRabinCommRing_iff _).mp.mt
    PaperLib.Nat.Partrec.not_computablePred_mem_diagonalHaltingSet
  exact ⟨R.toSemiring, ⟨malcevRabinRingEquiv Nat.Partrec.diagonalHaltingSet⟩, fun hS ↦
    hnotAdd (@IsComputableAddMonoid.toIsComputableAdd ℤ _ R.toAddMonoid
      (@IsComputableSemiring.toIsComputableAddMonoid ℤ _ R.toSemiring hS))⟩

private structure MalcevRabinCopy (A : Set ℕ) where ofRaw :: raw : ℤ

private def MalcevRabinCopy.equivRaw (A : Set ℕ) : MalcevRabinCopy A ≃ ℤ :=
  ⟨MalcevRabinCopy.raw, MalcevRabinCopy.ofRaw, fun x ↦ by cases x; rfl, fun _ ↦ rfl⟩

private instance instPrimcodableMalcevRabinCopy (A : Set ℕ) : Primcodable (MalcevRabinCopy A) :=
  Primcodable.ofEquiv ℤ (MalcevRabinCopy.equivRaw A)

private noncomputable instance instAddCommGroupMalcevRabinCopy (A : Set ℕ) :
    AddCommGroup (MalcevRabinCopy A) :=
  ((MalcevRabinCopy.equivRaw A).trans (malcevRabinPerm A)).addCommGroup

/-- Negative witness for `IsComputableSMul ℕ` and `IsComputableModule ℕ` on a nontrivial
`Primcodable` carrier linearly isomorphic over `ℕ` to the standard `ℕ`-module `ℤ`. -/
theorem exists_module_nat_int_linearEquiv_not_isComputableModule :
    ∃ (M : Type) (_ : Primcodable M) (_ : Nontrivial M) (_ : AddCommGroup M) (_ : Module ℕ M),
      Nonempty (M ≃ₗ[ℕ] ℤ) ∧ ¬ IsComputableSMul ℕ M ∧ ¬ IsComputableModule ℕ M := by
  let A := Nat.Partrec.diagonalHaltingSet
  let M := MalcevRabinCopy A
  have hnt : Nontrivial M :=
    ⟨⟨MalcevRabinCopy.ofRaw 0, MalcevRabinCopy.ofRaw 1, fun h ↦ by injection h with h01; omega⟩⟩
  let eAdd : M ≃+ ℤ := ((MalcevRabinCopy.equivRaw A).trans (malcevRabinPerm A)).addEquiv
  have hnotSMul : ¬ IsComputableSMul ℕ M := fun hSMul ↦ by
    have hraw : Computable (MalcevRabinCopy.raw : M → ℤ) :=
      (Primrec.of_equiv (e := MalcevRabinCopy.equivRaw A)).to_comp
    have hidx : Computable fun n : ℕ ↦ 3 * (n + 1) + 1 :=
      ((Computable.const 3).mul Computable.succ).add (Computable.const 1)
    have hlhs : Computable fun n : ℕ ↦ ((3 * (n + 1) + 1) • MalcevRabinCopy.ofRaw 1 : M).raw :=
      hraw.comp (hSMul.computable_smul.comp hidx (Computable.const (MalcevRabinCopy.ofRaw 1)))
    have hrhs : Computable fun n : ℕ ↦ (3 * ((n : ℤ) + 1) + 2 : ℤ) :=
      (((Computable.const (3 : ℤ)).mul
        ((Computability.primrec_int_ofNat.to_comp).add (Computable.const 1))).add
        (Computable.const 2))
    refine PaperLib.Nat.Partrec.not_computablePred_mem_diagonalHaltingSet
      ((hlhs.computablePred_eq hrhs).of_eq fun n ↦ ?_)
    have heq : ((3 * (n + 1) + 1) • MalcevRabinCopy.ofRaw 1 : M).raw =
        malcevRabinPerm A (3 * (n + 1) + 1) := by
      change malcevRabinPerm A (((3 * (n + 1) + 1 : ℕ) • malcevRabinPerm A 1 : ℤ)) = _
      rw [malcevRabinPerm_one, nsmul_eq_mul, mul_one]; push_cast; rfl
    rw [heq]
    by_cases hn : n ∈ A
    · rw [malcevRabinPerm_three_mul_succ_add_one_of_mem hn]
      exact ⟨fun _ ↦ hn, fun _ ↦ rfl⟩
    · rw [malcevRabinPerm_three_mul_succ_add_one_of_notMem hn]
      exact ⟨fun h ↦ by omega, fun h ↦ (hn h).elim⟩
  exact ⟨M, inferInstance, hnt, inferInstance, inferInstance,
    ⟨{ eAdd with map_smul' := fun n x ↦ map_nsmul eAdd n x }⟩,
    hnotSMul, fun hMod ↦ hnotSMul hMod.toIsComputableSMul⟩

end
