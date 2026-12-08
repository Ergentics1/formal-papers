module

public import PaperLib.GroupTheory.Semigroup.EnvelopingGroup
public import PaperLib.GroupTheory.Semigroup.GreenRelations
public import PaperLib.GroupTheory.Semigroup.Monogenic

/-!
# The Bicyclic Monoid, Bruck–Preston Injectivity, and Congruences

Constructs the bicyclic monoid $\mathcal{B} = \mathbb{N} \times \mathbb{N}$
(`Semigroup.BicyclicMonoid`) as an infinite, noncommutative, simple, bisimple, combinatorial,
$E$-unitary inverse monoid that is neither periodic, stable, nor completely semisimple, together
with its canonical normal form, idempotent order isomorphism $\mathbb{N}^{\mathrm{op}} \simeq_o
E(\mathcal{B})$, right-unit submonoid isomorphism $R_{(0, 0)} \simeq^* (\mathbb{N}, +)$, maximal
group quotient and enveloping group isomorphisms $\mathcal{B} / \sigma \simeq^*
\mathcal{G}(\mathcal{B}) \simeq^* (\mathbb{Z}, +)$, the universal evaluation homomorphism
`Semigroup.bicyclicEvalHom`, the Bruck–Preston injectivity criterion, the Goberstein–Howie
theorem, and the Clifford–Preston congruence theorem on $\mathcal{B}$.

## Main declarations

- `Semigroup.BicyclicMonoid`, `Semigroup.BicyclicMonoid.instMonoid`,
  `Semigroup.BicyclicMonoid.instInverseSemigroup`, `Semigroup.BicyclicMonoid.p`,
  `Semigroup.BicyclicMonoid.q`, `Semigroup.BicyclicMonoid.idem`.
- `Semigroup.BicyclicMonoid.q_pow_mul_p_pow`, `Semigroup.BicyclicMonoid.idemOrderIso`,
  `Semigroup.BicyclicMonoid.greenR_iff`, `Semigroup.BicyclicMonoid.greenL_iff`,
  `Semigroup.BicyclicMonoid.greenH_iff`, `Semigroup.BicyclicMonoid.isBisimple`,
  `Semigroup.BicyclicMonoid.isSimple`, `Semigroup.BicyclicMonoid.isCombinatorial`,
  `Semigroup.BicyclicMonoid.isEUnitary`, `Semigroup.BicyclicMonoid.not_isPeriodic`,
  `Semigroup.BicyclicMonoid.not_isStable`, `Semigroup.BicyclicMonoid.not_isCompletelySemisimple`.
- `Semigroup.BicyclicMonoid.rightUnitSubmonoid`,
  `Semigroup.BicyclicMonoid.rightUnitSubmonoidMulEquiv`,
  `Semigroup.BicyclicMonoid.minGroupCon_iff`,
  `Semigroup.BicyclicMonoid.maxGroupQuotientMulEquivInt`,
  `Semigroup.BicyclicMonoid.envelopingGroupMulEquivInt`.
- `Semigroup.relPow`, `Semigroup.bicyclicEvalHom`, `Semigroup.bicyclic_mulHom_injective_iff`,
  `Semigroup.bicyclicOfElement`,
  `Semigroup.isCompletelySemisimple_iff_not_exists_injective_bicyclic`,
  `Semigroup.IsPeriodic.isCompletelySemisimple`.
- `Semigroup.BicyclicMonoid.con_idem_rel_of_ne`,
  `Semigroup.BicyclicMonoid.con_minGroupCon_le_of_ne`,
  `Semigroup.BicyclicMonoid.con_eq_bot_or_minGroupCon_le`.
-/

@[expose] public section

namespace Semigroup

/-! ### 1. Carrier, Inverse Monoid Structure, and Normal Form -/

/-- The bicyclic monoid $\mathcal{B} = \mathbb{N} \times \mathbb{N}$, representing elements in
canonical normal form $q^{\mathrm{left}} p^{\mathrm{right}}$. -/
@[ext]
structure BicyclicMonoid where
  /-- The exponent of the left generator $q = (1, 0)$. -/
  left : ℕ
  /-- The exponent of the right generator $p = (0, 1)$. -/
  right : ℕ
  deriving DecidableEq

namespace BicyclicMonoid

/-- Multiplication on the bicyclic monoid:
$(a, b)(c, d) = (a + c - \min(b, c),\, b + d - \min(b, c))$. -/
instance instMul : Mul BicyclicMonoid where
  mul x y := ⟨x.left + y.left - min x.right y.left, x.right + y.right - min x.right y.left⟩

@[simp, grind =] lemma mul_left (x y : BicyclicMonoid) :
    (x * y).left = x.left + y.left - min x.right y.left := rfl

@[simp, grind =] lemma mul_right (x y : BicyclicMonoid) :
    (x * y).right = x.right + y.right - min x.right y.left := rfl

/-- Explicit `min`-based coordinate formula for multiplication in `BicyclicMonoid`. -/
lemma mul_mk (a b c d : ℕ) :
    (⟨a, b⟩ : BicyclicMonoid) * ⟨c, d⟩ = ⟨a + c - min b c, b + d - min b c⟩ := rfl

/-- Equivalent `max`-based coordinate formula for multiplication in `BicyclicMonoid`:
$(a, b)(c, d) = (a + \max(b, c) - b,\, d + \max(b, c) - c)$. -/
theorem mul_mk_eq_max (a b c d : ℕ) :
    (⟨a, b⟩ : BicyclicMonoid) * ⟨c, d⟩ = ⟨a + max b c - b, d + max b c - c⟩ := by
  ext <;> simp only [mul_left, mul_right] <;> omega

/-- Identity element $1_{\mathcal{B}} = (0, 0)$ of the bicyclic monoid. -/
instance instOne : One BicyclicMonoid where
  one := ⟨0, 0⟩

/-- Definitional expansion of `1 : BicyclicMonoid`. -/
lemma one_def : (1 : BicyclicMonoid) = ⟨0, 0⟩ := rfl

@[simp, grind =] lemma one_left : (1 : BicyclicMonoid).left = 0 := rfl

@[simp, grind =] lemma one_right : (1 : BicyclicMonoid).right = 0 := rfl

/-- Monoid structure on the bicyclic monoid $\mathcal{B}$. -/
instance instMonoid : Monoid BicyclicMonoid where
  mul_assoc x y z := by ext <;> simp only [mul_left, mul_right] <;> omega
  one_mul x := by ext <;> simp only [mul_left, mul_right, one_left, one_right] <;> omega
  mul_one x := by ext <;> simp only [mul_left, mul_right, one_left, one_right] <;> omega

/-- Involution $(a, b)^* = (b, a)$ on the bicyclic monoid. -/
instance instStar : Star BicyclicMonoid where
  star x := ⟨x.right, x.left⟩

/-- Definitional expansion of `star` on `BicyclicMonoid`. -/
lemma star_def (x : BicyclicMonoid) : star x = ⟨x.right, x.left⟩ := rfl

@[simp, grind =] lemma star_left (x : BicyclicMonoid) : (star x).left = x.right := rfl

@[simp, grind =] lemma star_right (x : BicyclicMonoid) : (star x).right = x.left := rfl

@[simp, grind =] lemma star_mk (a b : ℕ) : star (⟨a, b⟩ : BicyclicMonoid) = ⟨b, a⟩ := rfl

/-- Involutive anti-automorphism structure on `BicyclicMonoid`. -/
instance instStarMul : StarMul BicyclicMonoid where
  star_involutive _ := rfl
  star_mul x y := by ext <;> simp only [star_left, star_right, mul_left, mul_right] <;> omega

private lemma eq_right_of_mul_self_eq {e : BicyclicMonoid} (he : e * e = e) : e.left = e.right := by
  have hl := congrArg left he
  have hr := congrArg right he
  simp only [mul_left, mul_right] at hl hr
  omega

/-- Inverse semigroup structure on the bicyclic monoid $\mathcal{B}$. -/
instance instInverseSemigroup : InverseSemigroup BicyclicMonoid where
  mul_star_mul_self x := by ext <;> simp only [mul_left, mul_right, star_left, star_right] <;> omega
  comm_of_idempotent {e f} he hf := by
    have he' := eq_right_of_mul_self_eq he
    have hf' := eq_right_of_mul_self_eq hf
    ext <;> simp only [mul_left, mul_right] <;> omega

/-- Canonical right generator $p = (0, 1)$ of the bicyclic monoid. -/
def p : BicyclicMonoid := ⟨0, 1⟩

/-- Definitional expansion of `BicyclicMonoid.p`. -/
lemma p_def : p = ⟨0, 1⟩ := rfl

@[simp, grind =] lemma p_left : p.left = 0 := rfl

@[simp, grind =] lemma p_right : p.right = 1 := rfl

/-- Canonical left generator $q = (1, 0)$ of the bicyclic monoid. -/
def q : BicyclicMonoid := ⟨1, 0⟩

/-- Definitional expansion of `BicyclicMonoid.q`. -/
lemma q_def : q = ⟨1, 0⟩ := rfl

@[simp, grind =] lemma q_left : q.left = 1 := rfl

@[simp, grind =] lemma q_right : q.right = 0 := rfl

/-- The $n$-th diagonal idempotent $e_n = (n, n)$ of the bicyclic monoid. -/
def idem (n : ℕ) : BicyclicMonoid := ⟨n, n⟩

/-- Definitional expansion of `BicyclicMonoid.idem`. -/
lemma idem_def (n : ℕ) : idem n = ⟨n, n⟩ := rfl

@[simp, grind =] lemma idem_left (n : ℕ) : (idem n).left = n := rfl

@[simp, grind =] lemma idem_right (n : ℕ) : (idem n).right = n := rfl

/-- The zeroth diagonal idempotent is the identity element: `(0, 0) = 1`. -/
lemma idem_zero : idem 0 = 1 := rfl

@[simp, grind =] theorem p_mul_q : p * q = 1 := by
  ext <;> simp only [mul_left, mul_right, p_left, p_right, q_left, q_right, one_left, one_right] <;>
    omega

@[simp, grind =] theorem q_mul_p : q * p = ⟨1, 1⟩ := by
  ext <;> simp only [mul_left, mul_right, p_left, p_right, q_left, q_right] <;> omega

/-- The product $q p = (1, 1)$ is distinct from the identity $1_{\mathcal{B}} = (0, 0)$. -/
theorem q_mul_p_ne_one : q * p ≠ 1 := fun h ↦ by
  have h0 := congrArg left h
  simp only [q_mul_p, one_left] at h0
  omega

/-- The bicyclic monoid is noncommutative: $p q \ne q p$. -/
theorem not_comm : p * q ≠ q * p := by
  rw [p_mul_q]
  exact q_mul_p_ne_one.symm

@[simp, grind =] theorem star_p : star p = q := rfl

@[simp, grind =] theorem star_q : star q = p := rfl

@[simp, grind =] theorem star_idem (n : ℕ) : star (idem n) = idem n := rfl

@[simp, grind =] theorem p_pow (n : ℕ) : p ^ n = ⟨0, n⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, ih]
    ext <;> simp only [mul_left, mul_right, p_left, p_right] <;> omega

@[simp, grind =] theorem q_pow (n : ℕ) : q ^ n = ⟨n, 0⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, ih]
    ext <;> simp only [mul_left, mul_right, q_left, q_right] <;> omega

/-- Canonical normal form in the bicyclic monoid: $q^a p^b = (a, b)$ for all
$a, b \in \mathbb{N}$. -/
theorem q_pow_mul_p_pow (a b : ℕ) : q ^ a * p ^ b = ⟨a, b⟩ := by
  rw [q_pow, p_pow]
  ext <;> simp only [mul_left, mul_right] <;> omega

/-- Uniqueness of the bicyclic normal form: $q^{a_1} p^{b_1} = q^{a_2} p^{b_2}$ if and only if
$a_1 = a_2$ and $b_1 = b_2$. -/
theorem q_pow_mul_p_pow_inj {a₁ b₁ a₂ b₂ : ℕ} :
    q ^ a₁ * p ^ b₁ = q ^ a₂ * p ^ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  rw [q_pow_mul_p_pow, q_pow_mul_p_pow, BicyclicMonoid.mk.injEq]

/-- The bicyclic monoid is nontrivial ($q p \ne 1$). -/
instance instNontrivial : Nontrivial BicyclicMonoid := ⟨⟨q * p, 1, q_mul_p_ne_one⟩⟩

/-- The bicyclic monoid is infinite ($n \mapsto (0, n)$ is injective). -/
instance instInfinite : Infinite BicyclicMonoid :=
  Infinite.of_injective (fun n : ℕ ↦ (⟨0, n⟩ : BicyclicMonoid)) fun _ _ h ↦ congrArg right h

/-! ### 2. Idempotents, Green's Relations, and Structural Properties -/

/-- Right-source idempotent in $\mathcal{B}$: $(a, b)(a, b)^* = (a, a)$. -/
@[simp, grind =] theorem mul_star_self (x : BicyclicMonoid) : x * star x = idem x.left := by
  ext <;> simp only [mul_left, mul_right, star_left, star_right, idem_left, idem_right] <;> omega

/-- Left-source idempotent in $\mathcal{B}$: $(a, b)^*(a, b) = (b, b)$. -/
@[simp, grind =] theorem star_mul_self (x : BicyclicMonoid) : star x * x = idem x.right := by
  ext <;> simp only [mul_left, mul_right, star_left, star_right, idem_left, idem_right] <;> omega

/-- An element $(a, b) \in \mathcal{B}$ is idempotent if and only if $a = b$. -/
@[simp, grind =] theorem isIdempotentElem_iff {x : BicyclicMonoid} :
    IsIdempotentElem x ↔ x.left = x.right :=
  ⟨fun h ↦ eq_right_of_mul_self_eq h.eq, fun h ↦ by
    change x * x = x
    ext <;> simp only [mul_left, mul_right] <;> omega⟩

/-- Membership in $E(\mathcal{B})$: $(a, b) \in E(\mathcal{B}) \iff a = b$. -/
theorem mem_idempotents_iff {x : BicyclicMonoid} :
    x ∈ InverseSemigroup.idempotents BicyclicMonoid ↔ x.left = x.right :=
  InverseSemigroup.mem_idempotents_iff_isIdempotentElem.trans isIdempotentElem_iff

/-- Every diagonal element `idem n = (n, n)` is an idempotent of `BicyclicMonoid`. -/
theorem idem_mem_idempotents (n : ℕ) : idem n ∈ InverseSemigroup.idempotents BicyclicMonoid :=
  mem_idempotents_iff.mpr rfl

/-- Product of diagonal idempotents in $\mathcal{B}$: $(m, m)(n, n) = (\max(m, n), \max(m, n))$. -/
@[simp, grind =] theorem idem_mul_idem (m n : ℕ) : idem m * idem n = idem (max m n) := by
  ext <;> simp only [mul_left, mul_right, idem_left, idem_right] <;> omega

/-- Order isomorphism $(\mathbb{N}, \ge) \simeq_o (E(\mathcal{B}), \le_{\mathcal{E}})$ sending
$n \mapsto (n, n)$. -/
def idemOrderIso : ℕᵒᵈ ≃o IdempotentPoset BicyclicMonoid where
  toFun n := ⟨idem (OrderDual.ofDual n), isIdempotentElem_iff.mpr rfl⟩
  invFun e := OrderDual.toDual e.val.left
  left_inv _ := rfl
  right_inv e :=
    IdempotentPoset.ext (BicyclicMonoid.ext rfl (isIdempotentElem_iff.mp e.isIdempotent))
  map_rel_iff' {a b} := by
    rw [IdempotentPoset.le_iff_mul_eq_left]
    change idem (OrderDual.ofDual a) * idem (OrderDual.ofDual b) = idem (OrderDual.ofDual a) ↔
      (OrderDual.ofDual b : ℕ) ≤ OrderDual.ofDual a
    rw [idem_mul_idem]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [Nat.max_eq_left h]⟩
    have h' := congrArg left h
    simp only [idem_left] at h'
    omega

@[simp, grind =] lemma idemOrderIso_apply (n : ℕᵒᵈ) :
    (idemOrderIso n).val = idem (OrderDual.ofDual n) := rfl

@[simp, grind =] lemma idemOrderIso_symm_apply (e : IdempotentPoset BicyclicMonoid) :
    idemOrderIso.symm e = OrderDual.toDual e.val.left := rfl

/-- Green's $\mathcal{R}$-relation on $\mathcal{B}$: $(a, b) \mathrel{\mathcal{R}} (c, d)
\iff a = c$. -/
theorem greenR_iff {x y : BicyclicMonoid} : GreenR x y ↔ x.left = y.left := by
  rw [InverseSemigroup.greenR_iff_mul_star_eq, mul_star_self, mul_star_self]
  exact ⟨fun h ↦ by simpa only [idem_left] using congrArg left h, fun h ↦ by rw [h]⟩

/-- Green's $\mathcal{L}$-relation on $\mathcal{B}$: $(a, b) \mathrel{\mathcal{L}} (c, d)
\iff b = d$. -/
theorem greenL_iff {x y : BicyclicMonoid} : GreenL x y ↔ x.right = y.right := by
  rw [InverseSemigroup.greenL_iff_star_mul_eq, star_mul_self, star_mul_self]
  exact ⟨fun h ↦ by simpa only [idem_left] using congrArg left h, fun h ↦ by rw [h]⟩

/-- Green's $\mathcal{H}$-relation on $\mathcal{B}$ is equality. -/
theorem greenH_iff {x y : BicyclicMonoid} : GreenH x y ↔ x = y := by
  rw [Semigroup.greenH_iff, greenL_iff, greenR_iff]
  exact ⟨fun ⟨hr, hl⟩ ↦ BicyclicMonoid.ext hl hr, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩

/-- Any two elements of the bicyclic monoid are $\mathcal{D}$-related. -/
theorem greenD (x y : BicyclicMonoid) : GreenD x y :=
  ⟨⟨y.left, x.right⟩, greenL_iff.mpr rfl, greenR_iff.mpr rfl⟩

/-- Any two elements of the bicyclic monoid are $\mathcal{J}$-related. -/
theorem greenJ (x y : BicyclicMonoid) : GreenJ x y := (greenD x y).greenJ

/-- The bicyclic monoid is bisimple. -/
theorem isBisimple : IsBisimple BicyclicMonoid := greenD

/-- The bicyclic monoid is simple. -/
theorem isSimple : IsSimple BicyclicMonoid := isBisimple.isSimple

/-- The bicyclic monoid is combinatorial ($\mathcal{H}$ is equality). -/
theorem isCombinatorial : IsCombinatorial BicyclicMonoid := fun _ _ h ↦ greenH_iff.mp h

/-- The bicyclic monoid is $E$-unitary. -/
theorem isEUnitary : IsEUnitary BicyclicMonoid := fun _ _ he hes ↦ by
  rw [isIdempotentElem_iff] at he hes ⊢
  simp only [mul_left, mul_right] at hes
  omega

/-- The bicyclic monoid is not periodic ($p^n = (0, n)$ are pairwise distinct). -/
theorem not_isPeriodic : ¬ IsPeriodic BicyclicMonoid := fun h ↦
  finite_closure_singleton_iff_not_injective_ppow.mp (h p) fun _ _ hmn ↦ PNat.eq <| by
    simpa only [ppow_eq_pow, p_pow, BicyclicMonoid.mk.injEq, true_and] using hmn

/-- The bicyclic monoid is not stable: $(0, 0)(1, 0) = (1, 0) \mathrel{\mathcal{J}} (0, 0)$
whereas $(1, 0) \not\mathrel{\mathcal{R}} (0, 0)$. -/
theorem not_isStable : ¬ IsStable BicyclicMonoid := fun h ↦ by
  have hr := greenR_iff.mp ((h (a := 1) (b := q)).1 (greenJ _ _))
  simp only [one_mul, q_left, one_left] at hr
  omega

/-- The bicyclic monoid is not completely semisimple: $(1, 1) \mathrel{\mathcal{D}} (0, 0)$ and
$(1, 1) <_{\mathcal{E}} (0, 0)$. -/
theorem not_isCompletelySemisimple : ¬ IsCompletelySemisimple BicyclicMonoid := fun h ↦ by
  have heq : idem 1 = idem 0 :=
    h.2 (idem_mem_idempotents 1) (idem_mem_idempotents 0) (greenD _ _)
      (by rw [idem_mul_idem]; rfl) (by rw [idem_mul_idem]; rfl)
  have h0 := congrArg left heq
  simp only [idem_left] at h0
  omega

/-! ### 3. Right-Unit Submonoid and Maximal Group Quotient -/

/-- The right-unit submonoid $R_{(0, 0)} = \{x \in \mathcal{B} \mid x \mathrel{\mathcal{R}} 1\}$
of the bicyclic monoid. -/
def rightUnitSubmonoid : Submonoid BicyclicMonoid where
  carrier := {x : BicyclicMonoid | GreenR x 1}
  one_mem' := GreenR.refl 1
  mul_mem' {a b} ha hb := by
    rw [Set.mem_ofPred_eq, greenR_iff, one_left] at ha hb ⊢
    simp only [mul_left, ha, hb]
    omega

@[simp, grind =] lemma mem_rightUnitSubmonoid_iff {x : BicyclicMonoid} :
    x ∈ rightUnitSubmonoid ↔ x.left = 0 := greenR_iff

/-- Canonical monoid isomorphism $R_{(0, 0)} \simeq^* (\mathbb{N}, +)$ sending
$(0, n) \mapsto n$. -/
def rightUnitSubmonoidMulEquiv : rightUnitSubmonoid ≃* Multiplicative ℕ where
  toFun x := Multiplicative.ofAdd x.1.right
  invFun n := ⟨⟨0, Multiplicative.toAdd n⟩, mem_rightUnitSubmonoid_iff.mpr rfl⟩
  left_inv x := Subtype.ext (BicyclicMonoid.ext (mem_rightUnitSubmonoid_iff.mp x.2).symm rfl)
  right_inv _ := rfl
  map_mul' x y := by
    have hy := mem_rightUnitSubmonoid_iff.mp y.2
    change Multiplicative.ofAdd (x.1 * y.1).right =
      Multiplicative.ofAdd x.1.right * Multiplicative.ofAdd y.1.right
    rw [← ofAdd_add]
    congr 1
    simp only [mul_right, hy]
    omega

@[simp, grind =] lemma rightUnitSubmonoidMulEquiv_apply (x : rightUnitSubmonoid) :
    rightUnitSubmonoidMulEquiv x = Multiplicative.ofAdd x.1.right := rfl

@[simp, grind =] lemma rightUnitSubmonoidMulEquiv_symm_apply (n : Multiplicative ℕ) :
    (rightUnitSubmonoidMulEquiv.symm n).1 = ⟨0, Multiplicative.toAdd n⟩ := rfl

/-- Right-unit factorization of every element of $\mathcal{B}$: $(a, b) = (0, a)^* (0, b)$. -/
theorem eq_star_rightUnit_mul_rightUnit (x : BicyclicMonoid) :
    x = star (⟨0, x.left⟩ : BicyclicMonoid) * ⟨0, x.right⟩ := by
  ext <;> simp only [mul_left, mul_right, star_mk] <;> omega

/-- Canonical difference homomorphism $\chi : \mathcal{B} \to^* (\mathbb{Z}, +)$ given by
$(a, b) \mapsto a - b$. -/
def toMultiplicativeInt : BicyclicMonoid →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd ((x.left : ℤ) - x.right)
  map_one' := by
    change Multiplicative.ofAdd ((0 : ℤ) - 0) = Multiplicative.ofAdd 0
    simp only [sub_self]
  map_mul' x y := by
    change Multiplicative.ofAdd (((x * y).left : ℤ) - (x * y).right) =
      Multiplicative.ofAdd ((x.left : ℤ) - x.right) *
        Multiplicative.ofAdd ((y.left : ℤ) - y.right)
    rw [← ofAdd_add]
    congr 1
    simp only [mul_left, mul_right]
    omega

@[simp, grind =] lemma toMultiplicativeInt_apply (x : BicyclicMonoid) :
    toMultiplicativeInt x = Multiplicative.ofAdd ((x.left : ℤ) - x.right) := rfl

/-- Characterization of the minimum group congruence $\sigma$ on $\mathcal{B}$:
$(a, b) \mathrel{\sigma} (c, d) \iff a - b = c - d$ in $\mathbb{Z}$. -/
theorem minGroupCon_iff {x y : BicyclicMonoid} :
    InverseSemigroup.minGroupCon BicyclicMonoid x y ↔
      (x.left : ℤ) - x.right = (y.left : ℤ) - y.right := by
  rw [InverseSemigroup.minGroupCon_iff]
  refine ⟨fun ⟨e, he, hxy⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hchi := congrArg toMultiplicativeInt hxy
    simp only [map_mul, toMultiplicativeInt_apply, mem_idempotents_iff.mp he, sub_self,
      ofAdd_zero, mul_one] at hchi
    exact Multiplicative.ofAdd.injective hchi
  · refine ⟨idem (max x.right y.right), idem_mem_idempotents _, ?_⟩
    ext <;> simp only [mul_left, mul_right, idem_left, idem_right] <;> omega

/-- Canonical group isomorphism $\mathcal{B} / \sigma \simeq^* (\mathbb{Z}, +)$ induced by
$(a, b) \mapsto a - b$. -/
noncomputable def maxGroupQuotientMulEquivInt :
    InverseSemigroup.MaxGroupQuotient BicyclicMonoid ≃* Multiplicative ℤ :=
  MonoidHom.toMulEquiv
    (InverseSemigroup.MaxGroupQuotient.lift toMultiplicativeInt.toMulHom)
    (zpowersHom (InverseSemigroup.MaxGroupQuotient BicyclicMonoid)
      (InverseSemigroup.mkMaxGroupQuotient q))
    (InverseSemigroup.MaxGroupQuotient.hom_ext fun x ↦ by
      have hqp : InverseSemigroup.mkMaxGroupQuotient q * InverseSemigroup.mkMaxGroupQuotient p =
          1 := by
        rw [← map_mul, q_mul_p]
        exact InverseSemigroup.mkMaxGroupQuotient_eq_one_of_mem_idempotents
          (mem_idempotents_iff.mpr rfl)
      have hp_inv : InverseSemigroup.mkMaxGroupQuotient p =
          (InverseSemigroup.mkMaxGroupQuotient q)⁻¹ := eq_inv_of_mul_eq_one_right hqp
      have hpow : ∀ (y : BicyclicMonoid) (n : ℕ),
          InverseSemigroup.mkMaxGroupQuotient (y ^ n) =
            (InverseSemigroup.mkMaxGroupQuotient y) ^ n := fun y n ↦ by
        induction n with
        | zero =>
          rw [pow_zero, pow_zero]
          exact InverseSemigroup.mkMaxGroupQuotient_eq_one_of_mem_idempotents
            (idem_mem_idempotents 0)
        | succ n ih => rw [pow_succ, map_mul, ih, pow_succ]
      change (InverseSemigroup.mkMaxGroupQuotient q) ^ ((x.left : ℤ) - x.right) =
        InverseSemigroup.mkMaxGroupQuotient x
      have hx : x = q ^ x.left * p ^ x.right := (q_pow_mul_p_pow x.left x.right).symm
      conv_rhs => rw [hx]
      rw [map_mul, hpow, hpow, hp_inv, zpow_sub, zpow_natCast, zpow_natCast, inv_pow])
    (MonoidHom.ext fun z ↦ by
      simp only [MonoidHom.comp_apply, zpowersHom_apply, map_zpow,
        InverseSemigroup.MaxGroupQuotient.lift_mk, MonoidHom.id_apply]
      let k : ℤ := Multiplicative.toAdd z
      change (Multiplicative.ofAdd ((1 : ℤ) - 0)) ^ k = Multiplicative.ofAdd k
      rw [sub_zero, ← ofAdd_zsmul, zsmul_eq_mul, mul_one, Int.cast_id])

@[simp, grind =] lemma maxGroupQuotientMulEquivInt_mk (x : BicyclicMonoid) :
    maxGroupQuotientMulEquivInt (InverseSemigroup.mkMaxGroupQuotient x) =
      Multiplicative.ofAdd ((x.left : ℤ) - x.right) := rfl

@[simp, grind =] lemma maxGroupQuotientMulEquivInt_symm_ofAdd (z : ℤ) :
    maxGroupQuotientMulEquivInt.symm (Multiplicative.ofAdd z) =
      (InverseSemigroup.mkMaxGroupQuotient q) ^ z := rfl

/-- Canonical group isomorphism $\mathcal{G}(\mathcal{B}) \simeq^* (\mathbb{Z}, +)$ for the
universal enveloping group of the bicyclic monoid. -/
noncomputable def envelopingGroupMulEquivInt :
    EnvelopingGroup BicyclicMonoid ≃* Multiplicative ℤ :=
  (InverseSemigroup.MaxGroupQuotient.mulEquivEnvelopingGroup BicyclicMonoid).symm.trans
    maxGroupQuotientMulEquivInt

@[simp, grind =] lemma envelopingGroupMulEquivInt_of (x : BicyclicMonoid) :
    envelopingGroupMulEquivInt (EnvelopingGroup.of x) =
      Multiplicative.ofAdd ((x.left : ℤ) - x.right) := by
  simp only [envelopingGroupMulEquivInt, MulEquiv.trans_apply,
    InverseSemigroup.MaxGroupQuotient.mulEquivEnvelopingGroup_symm_of,
    maxGroupQuotientMulEquivInt_mk]

@[simp, grind =] lemma envelopingGroupMulEquivInt_symm_ofAdd (z : ℤ) :
    envelopingGroupMulEquivInt.symm (Multiplicative.ofAdd z) = (EnvelopingGroup.of q) ^ z := by
  simp only [envelopingGroupMulEquivInt, MulEquiv.symm_trans_apply, MulEquiv.symm_symm,
    maxGroupQuotientMulEquivInt_symm_ofAdd, map_zpow,
    InverseSemigroup.MaxGroupQuotient.mulEquivEnvelopingGroup_mk]

end BicyclicMonoid

/-! ### 4. Relative Powers, Universal Evaluation, Bruck–Preston, and Goberstein–Howie -/

section UniversalAndBruckPreston

/-- Powers of $a$ relative to a local identity $e$ in a semigroup $S$:
$a^{(0)} = e$ and $a^{(n + 1)} = a^{(n)} \cdot a$. -/
def relPow {S : Type*} [Semigroup S] (e a : S) : ℕ → S
  | 0 => e
  | n + 1 => relPow e a n * a

@[simp, grind =] lemma relPow_zero {S : Type*} [Semigroup S] (e a : S) : relPow e a 0 = e := rfl

@[simp, grind =] lemma relPow_succ {S : Type*} [Semigroup S] (e a : S) (n : ℕ) :
    relPow e a (n + 1) = relPow e a n * a := rfl

/-- First relative power when $e$ is a left identity for $a$: $a^{(1)} = a$. -/
theorem relPow_one {S : Type*} [Semigroup S] {e a : S} (hea : e * a = a) : relPow e a 1 = a := hea

/-- Left absorption of a local identity into relative powers: $e \cdot a^{(n)} = a^{(n)}$. -/
theorem left_id_mul_relPow {S : Type*} [Semigroup S] {e a : S} (he : e * e = e) (n : ℕ) :
    e * relPow e a n = relPow e a n := by
  induction n with
  | zero => exact he
  | succ n ih => rw [relPow_succ, ← mul_assoc, ih]

/-- Right absorption of a local identity into relative powers: $a^{(n)} \cdot e = a^{(n)}$. -/
theorem relPow_mul_right_id {S : Type*} [Semigroup S] {e a : S}
    (he : e * e = e) (hae : a * e = a) (n : ℕ) : relPow e a n * e = relPow e a n := by
  induction n with
  | zero => exact he
  | succ n _ => rw [relPow_succ, mul_assoc, hae]

/-- Left multiplication by $a$ shifts relative powers by one: $a \cdot a^{(n)} = a^{(n + 1)}$. -/
theorem mul_relPow_eq_succ {S : Type*} [Semigroup S] {e a : S}
    (hea : e * a = a) (hae : a * e = a) (n : ℕ) : a * relPow e a n = relPow e a (n + 1) := by
  induction n with
  | zero => rw [relPow_zero, hae, relPow_succ, relPow_zero, hea]
  | succ n ih => rw [relPow_succ e a n, ← mul_assoc, ih]; rfl

/-- Additive law for relative powers: $a^{(m)} \cdot a^{(n)} = a^{(m + n)}$. -/
theorem relPow_add {S : Type*} [Semigroup S] {e a : S}
    (he : e * e = e) (hae : a * e = a) (m n : ℕ) :
    relPow e a m * relPow e a n = relPow e a (m + n) := by
  induction n with
  | zero => rw [relPow_zero, Nat.add_zero, relPow_mul_right_id he hae]
  | succ n ih => rw [relPow_succ, ← mul_assoc, ih, ← relPow_succ, Nat.add_assoc]

/-- Cancellation law for relative powers of a bicyclic pair: $p^{(k)} \cdot q^{(k)} = e$. -/
theorem relPow_mul_relPow_cancel {S : Type*} [Semigroup S] {e p q : S}
    (he : e * e = e) (hep : e * p = p) (hpe : p * e = p) (heq : e * q = q) (hpq : p * q = e)
    (k : ℕ) : relPow e p k * relPow e q k = e := by
  induction k with
  | zero => exact he
  | succ k ih =>
    rw [← mul_relPow_eq_succ hep hpe k, relPow_succ, mul_assoc p, ← mul_assoc (relPow e p k), ih,
      heq, hpq]

/-- In a `StarMul` semigroup with $e^* = e$, involution commutes with relative powers:
$(a^{(n)})^* = (a^*)^{(n)}$. -/
theorem star_relPow {S : Type*} [Semigroup S] [StarMul S] {e a : S}
    (he : star e = e) (hea : e * a = a) (hae : a * e = a) (n : ℕ) :
    star (relPow e a n) = relPow e (star a) n := by
  have hes : e * star a = star a := by simpa only [star_mul, he] using congrArg star hae
  have hse : star a * e = star a := by simpa only [star_mul, he] using congrArg star hea
  induction n with
  | zero => exact he
  | succ n ih => rw [relPow_succ, star_mul, ih, mul_relPow_eq_succ hes hse]

/-- Universal evaluation homomorphism $\mathcal{B} \to_{\mathrm{n}*} S$ determined by an idempotent
local identity $e$ and a bicyclic pair $p, q \in S$ satisfying $e p = p e = p$, $e q = q e = q$,
and $p q = e$. -/
def bicyclicEvalHom {S : Type*} [Semigroup S] (e p q : S)
    (he : e * e = e) (hep : e * p = p) (hpe : p * e = p)
    (heq : e * q = q) (hqe : q * e = q) (hpq : p * q = e) : BicyclicMonoid →ₙ* S where
  toFun x := relPow e q x.left * relPow e p x.right
  map_mul' x y := by
    symm
    rcases le_total x.right y.left with hle | hle
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
      have hl : (x * y).left = x.left + k := by simp only [BicyclicMonoid.mul_left]; omega
      have hr : (x * y).right = y.right := by simp only [BicyclicMonoid.mul_right]; omega
      rw [hl, hr, hk, ← relPow_add he hqe x.right k, ← relPow_add he hqe x.left k]
      calc
        relPow e q x.left * relPow e p x.right *
            (relPow e q x.right * relPow e q k * relPow e p y.right)
          = relPow e q x.left * ((relPow e p x.right * relPow e q x.right) * relPow e q k) *
              relPow e p y.right := by simp only [mul_assoc]
        _ = relPow e q x.left * relPow e q k * relPow e p y.right := by
            rw [relPow_mul_relPow_cancel he hep hpe heq hpq, left_id_mul_relPow he, mul_assoc]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
      have hl : (x * y).left = x.left := by simp only [BicyclicMonoid.mul_left]; omega
      have hr : (x * y).right = k + y.right := by simp only [BicyclicMonoid.mul_right]; omega
      rw [hl, hr, hk, Nat.add_comm y.left k, ← relPow_add he hpe k y.left,
        ← relPow_add he hpe k y.right]
      calc
        relPow e q x.left * (relPow e p k * relPow e p y.left) *
            (relPow e q y.left * relPow e p y.right)
          = relPow e q x.left * (relPow e p k * (relPow e p y.left * relPow e q y.left)) *
              relPow e p y.right := by simp only [mul_assoc]
        _ = relPow e q x.left * (relPow e p k * relPow e p y.right) := by
            rw [relPow_mul_relPow_cancel he hep hpe heq hpq, relPow_mul_right_id he hpe, mul_assoc]

section BicyclicEvalHomAPI

variable {S : Type*} [Semigroup S] (e p q : S) (he : e * e = e) (hep : e * p = p)
  (hpe : p * e = p) (heq : e * q = q) (hqe : q * e = q) (hpq : p * q = e)

@[simp, grind =] lemma bicyclicEvalHom_apply (x : BicyclicMonoid) :
    bicyclicEvalHom e p q he hep hpe heq hqe hpq x =
      relPow e q x.left * relPow e p x.right := rfl

lemma bicyclicEvalHom_one : bicyclicEvalHom e p q he hep hpe heq hqe hpq 1 = e := he

lemma bicyclicEvalHom_p : bicyclicEvalHom e p q he hep hpe heq hqe hpq BicyclicMonoid.p = p := by
  simp only [bicyclicEvalHom_apply, BicyclicMonoid.p_left, BicyclicMonoid.p_right, relPow_zero,
    relPow_succ, hep]

lemma bicyclicEvalHom_q : bicyclicEvalHom e p q he hep hpe heq hqe hpq BicyclicMonoid.q = q := by
  simp only [bicyclicEvalHom_apply, BicyclicMonoid.q_left, BicyclicMonoid.q_right, relPow_zero,
    relPow_succ, heq, hqe]

lemma bicyclicEvalHom_idem_one :
    bicyclicEvalHom e p q he hep hpe heq hqe hpq (BicyclicMonoid.idem 1) = q * p := by
  simp only [bicyclicEvalHom_apply, BicyclicMonoid.idem_left, BicyclicMonoid.idem_right,
    relPow_succ, relPow_zero, heq, hep]

end BicyclicEvalHomAPI

/-- **Bruck–Preston injectivity theorem**: a semigroup homomorphism $\varphi : \mathcal{B} \to S$
is injective if and only if $\varphi(1, 1) \ne \varphi(0, 0)$. -/
theorem bicyclic_mulHom_injective_iff {S : Type*} [Semigroup S] (φ : BicyclicMonoid →ₙ* S) :
    Function.Injective φ ↔ φ ⟨1, 1⟩ ≠ φ ⟨0, 0⟩ := by
  refine ⟨fun hinj h ↦ Nat.one_ne_zero (congrArg BicyclicMonoid.left (hinj h)), fun hne ↦ ?_⟩
  have hdiag : ∀ r : ℕ, 1 ≤ r → φ ⟨r, r⟩ ≠ φ ⟨0, 0⟩ := fun r hr heq ↦ by
    have h1 : (⟨1, 1⟩ : BicyclicMonoid) * ⟨r, r⟩ = ⟨r, r⟩ := by
      ext <;> simp only [BicyclicMonoid.mul_left, BicyclicMonoid.mul_right] <;> omega
    have h2 : (⟨1, 1⟩ : BicyclicMonoid) * ⟨0, 0⟩ = ⟨1, 1⟩ := by
      ext <;> simp only [BicyclicMonoid.mul_left, BicyclicMonoid.mul_right] <;> omega
    have h3 : φ ⟨r, r⟩ = φ ⟨1, 1⟩ := by rw [← h1, map_mul, heq, ← map_mul, h2]
    exact hne (h3.symm.trans heq)
  have hright_ne : ∀ k : ℕ, 1 ≤ k → φ ⟨0, k⟩ ≠ φ ⟨0, 0⟩ := fun k hk heq ↦ by
    have h1 : (⟨0, k⟩ : BicyclicMonoid) * ⟨k, 0⟩ = ⟨0, 0⟩ := by
      ext <;> simp only [BicyclicMonoid.mul_left, BicyclicMonoid.mul_right] <;> omega
    have h2 : (⟨k, 0⟩ : BicyclicMonoid) * ⟨0, k⟩ = ⟨k, k⟩ := by
      ext <;> simp only [BicyclicMonoid.mul_left, BicyclicMonoid.mul_right] <;> omega
    have hk0 : φ ⟨k, 0⟩ = φ ⟨0, 0⟩ := by
      calc
        φ ⟨k, 0⟩ = φ ((⟨0, 0⟩ : BicyclicMonoid) * ⟨k, 0⟩) := by
          rw [← BicyclicMonoid.one_def, one_mul]
        _ = φ ⟨0, 0⟩ * φ ⟨k, 0⟩ := map_mul φ _ _
        _ = φ ⟨0, k⟩ * φ ⟨k, 0⟩ := by rw [heq]
        _ = φ ⟨0, 0⟩ := by rw [← map_mul, h1]
    have hkk : φ ⟨k, k⟩ = φ ⟨0, 0⟩ := by
      calc
        φ ⟨k, k⟩ = φ ⟨k, 0⟩ * φ ⟨0, k⟩ := by rw [← map_mul, h2]
        _ = φ ⟨0, 0⟩ * φ ⟨0, 0⟩ := by rw [hk0, heq]
        _ = φ ⟨0, 0⟩ := by rw [← map_mul, ← BicyclicMonoid.one_def, one_mul]
    exact hdiag k hk hkk
  have hright_lt : ∀ u₁ u₂ : ℕ, φ ⟨0, u₁⟩ = φ ⟨0, u₂⟩ → u₁ < u₂ → False := fun u₁ u₂ hu hlt ↦ by
    have h1 : (⟨0, u₁⟩ : BicyclicMonoid) * ⟨u₁, 0⟩ = ⟨0, 0⟩ := by
      ext <;> simp only [BicyclicMonoid.mul_left, BicyclicMonoid.mul_right] <;> omega
    have h2 : (⟨0, u₂⟩ : BicyclicMonoid) * ⟨u₁, 0⟩ = ⟨0, u₂ - u₁⟩ := by
      ext <;> simp only [BicyclicMonoid.mul_left, BicyclicMonoid.mul_right] <;> omega
    have h3 : φ ⟨0, u₂ - u₁⟩ = φ ⟨0, 0⟩ := by rw [← h2, map_mul, ← hu, ← map_mul, h1]
    exact hright_ne (u₂ - u₁) (by omega) h3
  have hright_inj : ∀ u₁ u₂ : ℕ, φ ⟨0, u₁⟩ = φ ⟨0, u₂⟩ → u₁ = u₂ := fun u₁ u₂ hu ↦ by
    rcases lt_trichotomy u₁ u₂ with hlt | rfl | hgt
    · exact False.elim (hright_lt u₁ u₂ hu hlt)
    · rfl
    · exact False.elim (hright_lt u₂ u₁ hu.symm hgt)
  intro x y hxy
  have hdiff : x.left + y.right = y.left + x.right := by
    let M := max x.left y.left
    have hxM : (⟨0, M⟩ : BicyclicMonoid) * x = ⟨0, x.right + M - x.left⟩ := by
      ext <;> simp only [BicyclicMonoid.mul_left, BicyclicMonoid.mul_right] <;> omega
    have hyM : (⟨0, M⟩ : BicyclicMonoid) * y = ⟨0, y.right + M - y.left⟩ := by
      ext <;> simp only [BicyclicMonoid.mul_left, BicyclicMonoid.mul_right] <;> omega
    have hval : x.right + M - x.left = y.right + M - y.left :=
      hright_inj _ _ (by rw [← hxM, ← hyM, map_mul, map_mul, hxy])
    omega
  have hsnd : ∀ u v : BicyclicMonoid, φ u = φ v → u.left + v.right = v.left + u.right →
      u.left < v.left → False := fun u v huv hd hlt ↦ by
    have h1 : (⟨0, u.left⟩ : BicyclicMonoid) * u * ⟨u.right, 0⟩ = ⟨0, 0⟩ := by
      ext <;> simp only [BicyclicMonoid.mul_left, BicyclicMonoid.mul_right] <;> omega
    have h2 : (⟨0, u.left⟩ : BicyclicMonoid) * v * ⟨u.right, 0⟩ =
        ⟨v.left - u.left, v.left - u.left⟩ := by
      ext <;> simp only [BicyclicMonoid.mul_left, BicyclicMonoid.mul_right] <;> omega
    have h3 : φ ⟨v.left - u.left, v.left - u.left⟩ = φ ⟨0, 0⟩ := by
      rw [← h2, map_mul, map_mul, ← huv, ← map_mul, ← map_mul, h1]
    exact hdiag (v.left - u.left) (by omega) h3
  rcases lt_trichotomy x.left y.left with hlt | hEq | hgt
  · exact False.elim (hsnd x y hxy hdiff hlt)
  · exact BicyclicMonoid.ext hEq (by omega)
  · exact False.elim (hsnd y x hxy.symm hdiff.symm hgt)

private lemma mul_right_id_of_inverse {S : Type*} [InverseSemigroup S] {e f : S} (a : S)
    (hae : a * star a = e) (haf : star a * a = f) (hef : e * f = f) : a * e = a := by
  have he : e * e = e := hae ▸ InverseSemigroup.mul_star_self_mem_idempotents a
  have hf : f * f = f := haf ▸ InverseSemigroup.star_mul_self_mem_idempotents a
  calc
    a * e = a * (star a * a) * e := by rw [← mul_assoc, InverseSemigroup.mul_star_mul_self]
    _ = a * (f * e) := by rw [haf, mul_assoc]
    _ = a * f := by rw [InverseSemigroup.comm_of_idempotent hf he, hef]
    _ = a := by rw [← haf, ← mul_assoc, InverseSemigroup.mul_star_mul_self]

private lemma left_id_mul_star_of_inverse {S : Type*} [InverseSemigroup S] {e f : S} (a : S)
    (hae : a * star a = e) (haf : star a * a = f) (hef : e * f = f) : e * star a = star a := by
  have he : e * e = e := hae ▸ InverseSemigroup.mul_star_self_mem_idempotents a
  simpa only [star_mul, InverseSemigroup.star_eq_self_of_mem_idempotents he] using
    congrArg star (mul_right_id_of_inverse a hae haf hef)

/-- Bicyclic homomorphism $\varphi_a : \mathcal{B} \to_{\mathrm{n}*} S$ generated by an element
$a$ of an inverse semigroup $S$ with $a a^* = e$, $a^* a = f$, and $e f = f$. -/
def bicyclicOfElement {S : Type*} [InverseSemigroup S] {e f : S} (a : S)
    (hae : a * star a = e) (haf : star a * a = f) (hef : e * f = f) : BicyclicMonoid →ₙ* S where
  toFun x := relPow e (star a) x.left * relPow e a x.right
  map_mul' := by
    exact (bicyclicEvalHom e a (star a)
      (hae ▸ InverseSemigroup.mul_star_self_mem_idempotents a)
      (by rw [← hae, InverseSemigroup.mul_star_mul_self])
      (mul_right_id_of_inverse a hae haf hef)
      (left_id_mul_star_of_inverse a hae haf hef)
      (by rw [← hae, ← mul_assoc, InverseSemigroup.star_mul_self_mul_star])
      hae).map_mul'

section BicyclicOfElementAPI

variable {S : Type*} [InverseSemigroup S] {e f : S} (a : S)
  (hae : a * star a = e) (haf : star a * a = f) (hef : e * f = f)

@[simp, grind =] lemma bicyclicOfElement_apply (x : BicyclicMonoid) :
    bicyclicOfElement a hae haf hef x = relPow e (star a) x.left * relPow e a x.right := rfl

lemma bicyclicOfElement_one : bicyclicOfElement a hae haf hef 1 = e :=
  hae ▸ InverseSemigroup.mul_star_self_mem_idempotents a

lemma bicyclicOfElement_p : bicyclicOfElement a hae haf hef BicyclicMonoid.p = a := by
  simp only [bicyclicOfElement_apply, BicyclicMonoid.p_left, BicyclicMonoid.p_right, relPow_zero,
    relPow_succ, ← hae, InverseSemigroup.mul_star_mul_self]

lemma bicyclicOfElement_q : bicyclicOfElement a hae haf hef BicyclicMonoid.q = star a := by
  rw [bicyclicOfElement_apply, BicyclicMonoid.q_left, BicyclicMonoid.q_right, relPow_succ,
    relPow_zero, relPow_zero, left_id_mul_star_of_inverse a hae haf hef, ← hae, ← mul_assoc,
    InverseSemigroup.star_mul_self_mul_star]

lemma bicyclicOfElement_idem_one :
    bicyclicOfElement a hae haf hef (BicyclicMonoid.idem 1) = f := by
  have hmul : BicyclicMonoid.idem 1 = BicyclicMonoid.q * BicyclicMonoid.p :=
    BicyclicMonoid.q_mul_p.symm
  rw [hmul, map_mul, bicyclicOfElement_q, bicyclicOfElement_p, haf]

/-- The bicyclic homomorphism `bicyclicOfElement` preserves the inverse-semigroup involution. -/
theorem bicyclicOfElement_star (x : BicyclicMonoid) :
    bicyclicOfElement a hae haf hef (star x) = star (bicyclicOfElement a hae haf hef x) :=
  InverseSemigroup.map_star (bicyclicOfElement a hae haf hef) x

/-- Injectivity criterion for `bicyclicOfElement`: $\varphi_a$ is injective if and only if
$f \ne e$. -/
theorem bicyclicOfElement_injective_iff :
    Function.Injective (bicyclicOfElement a hae haf hef) ↔ f ≠ e := by
  rw [bicyclic_mulHom_injective_iff]
  change bicyclicOfElement a hae haf hef (BicyclicMonoid.idem 1) ≠
      bicyclicOfElement a hae haf hef 1 ↔ f ≠ e
  rw [bicyclicOfElement_idem_one, bicyclicOfElement_one]

/-- If $a a^* = e$, $a^* a = f$, $e f = f$, and $f \ne e$ in an inverse semigroup $S$, then
`bicyclicOfElement` embeds $\mathcal{B}$ injectively into $S$. -/
theorem bicyclicOfElement_injective (hne : f ≠ e) :
    Function.Injective (bicyclicOfElement a hae haf hef) :=
  (bicyclicOfElement_injective_iff a hae haf hef).mpr hne

end BicyclicOfElementAPI

/-- **Goberstein–Howie theorem**: an inverse semigroup $S$ is completely semisimple if and only if
it admits no injective semigroup homomorphism from the bicyclic monoid $\mathcal{B}$. -/
theorem isCompletelySemisimple_iff_not_exists_injective_bicyclic
    {S : Type*} [InverseSemigroup S] :
    IsCompletelySemisimple S ↔ ¬ ∃ φ : BicyclicMonoid →ₙ* S, Function.Injective φ := by
  constructor
  · rintro hS ⟨φ, hinj⟩
    have hidem : ∀ n : ℕ, IsIdempotentElem (φ (BicyclicMonoid.idem n)) := fun n ↦ by
      change φ (BicyclicMonoid.idem n) * φ (BicyclicMonoid.idem n) = φ (BicyclicMonoid.idem n)
      rw [← map_mul, BicyclicMonoid.idem_mul_idem, max_self]
    have h10 : φ (BicyclicMonoid.idem 1) * φ (BicyclicMonoid.idem 0) =
        φ (BicyclicMonoid.idem 1) := by rw [← map_mul, BicyclicMonoid.idem_mul_idem]; rfl
    have h01 : φ (BicyclicMonoid.idem 0) * φ (BicyclicMonoid.idem 1) =
        φ (BicyclicMonoid.idem 1) := by rw [← map_mul, BicyclicMonoid.idem_mul_idem]; rfl
    exact (bicyclic_mulHom_injective_iff φ).mp hinj
      (hS.2 (hidem 1) (hidem 0) ((BicyclicMonoid.greenD _ _).map φ) h10 h01)
  · refine fun hno ↦ ⟨InverseSemigroup.isRegular S, fun e f he hf hD hef hfe ↦ ?_⟩
    by_contra hne
    obtain ⟨a, haf, hae⟩ := (InverseSemigroup.greenD_idempotents_iff hf he).mp hD.symm
    exact hno ⟨bicyclicOfElement a haf hae hfe, bicyclicOfElement_injective a haf hae hfe hne⟩

/-- Every periodic inverse semigroup is completely semisimple. -/
theorem IsPeriodic.isCompletelySemisimple {S : Type*} [InverseSemigroup S] (hS : IsPeriodic S) :
    IsCompletelySemisimple S := by
  rw [isCompletelySemisimple_iff_not_exists_injective_bicyclic]
  rintro ⟨φ, hinj⟩
  refine finite_closure_singleton_iff_not_injective_ppow.mp (hS (φ BicyclicMonoid.p))
    fun m n hmn ↦ PNat.eq ?_
  rw [← map_ppow, ← map_ppow] at hmn
  simpa only [ppow_eq_pow, BicyclicMonoid.p_pow, BicyclicMonoid.mk.injEq, true_and] using hinj hmn

/-- Every finite inverse semigroup is completely semisimple. -/
theorem isCompletelySemisimple_of_finite (S : Type*) [InverseSemigroup S] [Finite S] :
    IsCompletelySemisimple S :=
  (IsPeriodic.of_finite S).isCompletelySemisimple

end UniversalAndBruckPreston

/-! ### 5. Clifford–Preston Congruence Theorem and Nontrivial Witnesses -/

namespace BicyclicMonoid

/-- **Clifford–Preston idempotent collapse**: every non-identity congruence on the bicyclic monoid
identifies all idempotents `idem m` and `idem n`. -/
theorem con_idem_rel_of_ne {c : Con BicyclicMonoid} {x y : BicyclicMonoid}
    (hne : x ≠ y) (hxy : c x y) (m n : ℕ) : c (idem m) (idem n) := by
  have h10 : c (idem 1) (idem 0) := by
    by_contra hne10
    have hinj : Function.Injective c.mk'.toMulHom :=
      (bicyclic_mulHom_injective_iff c.mk'.toMulHom).mpr fun h ↦ hne10 ((Con.eq c).mp h)
    exact hne (hinj ((Con.eq c).mpr hxy))
  have hzero : ∀ k : ℕ, c (idem k) (idem 0) := fun k ↦ by
    induction k with
    | zero => exact c.refl (idem 0)
    | succ k ih =>
      have hstep := c.mul (c.mul (c.refl q) ih) (c.refl p)
      have hl : q * idem k * p = idem (k + 1) := by
        ext <;> simp only [mul_left, mul_right, q_left, q_right, p_left, p_right, idem_left,
          idem_right] <;> omega
      have hr : q * idem 0 * p = idem 1 := by
        ext <;> simp only [mul_left, mul_right, q_left, q_right, p_left, p_right, idem_left,
          idem_right] <;> omega
      rw [hl, hr] at hstep
      exact c.trans hstep h10
  exact c.trans (hzero m) (c.symm (hzero n))

/-- **Clifford–Preston congruence theorem**: every non-identity congruence on the bicyclic monoid
contains the minimum group congruence $\sigma$. -/
theorem con_minGroupCon_le_of_ne {c : Con BicyclicMonoid} {x y : BicyclicMonoid}
    (hne : x ≠ y) (hxy : c x y) : InverseSemigroup.minGroupCon BicyclicMonoid ≤ c :=
  InverseSemigroup.minGroupCon_le_of_idempotents fun e he f hf ↦ by
    have he_eq : e = idem e.left := BicyclicMonoid.ext rfl (mem_idempotents_iff.mp he).symm
    have hf_eq : f = idem f.left := BicyclicMonoid.ext rfl (mem_idempotents_iff.mp hf).symm
    rw [he_eq, hf_eq]
    exact con_idem_rel_of_ne hne hxy e.left f.left

/-- Dichotomy for congruences on the bicyclic monoid: every congruence $c$ on $\mathcal{B}$ is
either the equality congruence $\bot$ or contains the minimum group congruence $\sigma$. -/
theorem con_eq_bot_or_minGroupCon_le (c : Con BicyclicMonoid) :
    c = ⊥ ∨ InverseSemigroup.minGroupCon BicyclicMonoid ≤ c := by
  by_cases h : ∃ x y : BicyclicMonoid, x ≠ y ∧ c x y
  · obtain ⟨x, y, hne, hxy⟩ := h
    exact Or.inr (con_minGroupCon_le_of_ne hne hxy)
  · left
    ext x y
    exact ⟨fun hxy ↦ by_contra fun hne ↦ h ⟨x, y, hne, hxy⟩, fun hxy ↦ hxy ▸ c.refl x⟩

/-- Positive nontrivial witness: the minimum group congruence $\sigma$ on $\mathcal{B}$ identifies
all diagonal idempotents `idem m` and `idem n`. -/
theorem minGroupCon_idem_rel (m n : ℕ) :
    InverseSemigroup.minGroupCon BicyclicMonoid (idem m) (idem n) :=
  InverseSemigroup.minGroupCon_of_mem_idempotents
    (idem_mem_idempotents m) (idem_mem_idempotents n)

/-- Negative nontrivial witness: the equality congruence $\bot$ on $\mathcal{B}$ does not relate
`idem 0` and `idem 1`. -/
theorem not_bot_con_idem_zero_one : ¬ (⊥ : Con BicyclicMonoid) (idem 0) (idem 1) := fun h ↦ by
  have h0 := congrArg left h
  simp only [idem_left] at h0
  omega

/-- Positive witness that a nontrivial congruence containing $\sigma$ exists on `BicyclicMonoid`. -/
theorem exists_nontrivial_con_minGroupCon_le :
    ∃ c : Con BicyclicMonoid, c ≠ ⊥ ∧ InverseSemigroup.minGroupCon BicyclicMonoid ≤ c :=
  ⟨InverseSemigroup.minGroupCon BicyclicMonoid, fun h ↦
    not_bot_con_idem_zero_one (h ▸ minGroupCon_idem_rel 0 1), le_rfl⟩

/-- Negative witness that not every congruence on `BicyclicMonoid` contains $\sigma$. -/
theorem exists_nontrivial_con_not_minGroupCon_le :
    ∃ c : Con BicyclicMonoid, ¬ InverseSemigroup.minGroupCon BicyclicMonoid ≤ c :=
  ⟨⊥, fun h ↦ not_bot_con_idem_zero_one (h (minGroupCon_idem_rel 0 1))⟩

end BicyclicMonoid

end Semigroup
