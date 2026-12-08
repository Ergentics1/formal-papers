module

public import PaperLib.GroupTheory.Semigroup.InverseStructure

/-!
# Brandt Semigroups

Constructs the Brandt semigroup $\mathcal{B}^0(G, I) = \{0\} \sqcup (I \times G \times I)$
(`Semigroup.BrandtSemigroup`) over a group $G$ and index set $I$ as a $0$-bisimple, $0$-simple,
completely semisimple inverse semigroup with absorbing zero that is categorical at zero, together
with its idempotent classification and $0$-primitivity, idempotent absorption laws, diagonal
subsemigroups $D_i \simeq^* G$ and identification with the maximal subgroups $H_{e_i}$, complete
characterizations of Green's relations $\mathcal{R}, \mathcal{L}, \mathcal{H}, \mathcal{D},
\mathcal{J}$, nonexistence of one-sided identities and failure of the Clifford and $E$-unitary
properties whenever $|I| \ge 2$, and concrete `[Nontrivial]` witnesses on
`BrandtSemigroup (Multiplicative ℤ) (Fin 2)`.

## Main declarations

- `Semigroup.BrandtSemigroup`, `Semigroup.BrandtSemigroup.instZero`,
  `Semigroup.BrandtSemigroup.instMul`, `Semigroup.BrandtSemigroup.instSemigroupWithZero`,
  `Semigroup.BrandtSemigroup.instStar`, `Semigroup.BrandtSemigroup.instStarMul`,
  `Semigroup.BrandtSemigroup.instInverseSemigroup`, `Semigroup.BrandtSemigroup.instNontrivial`.
- `Semigroup.BrandtSemigroup.idem`, `Semigroup.BrandtSemigroup.isIdempotentElem_iff`,
  `Semigroup.BrandtSemigroup.mem_idempotents_iff`,
  `Semigroup.BrandtSemigroup.isZeroPrimitive_idem`,
  `Semigroup.BrandtSemigroup.mul_mul_ne_zero`,
  `Semigroup.BrandtSemigroup.mul_eq_right_of_isIdempotentElem_of_ne_zero`,
  `Semigroup.BrandtSemigroup.mul_eq_left_of_isIdempotentElem_of_ne_zero`.
- `Semigroup.BrandtSemigroup.diagSubsemigroup`, `Semigroup.BrandtSemigroup.diagMulEquiv`,
  `Semigroup.BrandtSemigroup.maximalSubgroupMulEquiv`,
  `Semigroup.BrandtSemigroup.diagSubsemigroupMulEquivMaximalSubgroup`.
- `Semigroup.BrandtSemigroup.greenJ_zero_iff`, `Semigroup.BrandtSemigroup.greenR_mk_iff`,
  `Semigroup.BrandtSemigroup.greenL_mk_iff`, `Semigroup.BrandtSemigroup.greenH_mk_iff`,
  `Semigroup.BrandtSemigroup.greenD_mk`, `Semigroup.BrandtSemigroup.greenJ_mk`,
  `Semigroup.BrandtSemigroup.greenD_iff`, `Semigroup.BrandtSemigroup.greenJ_iff`,
  `Semigroup.BrandtSemigroup.eq_univ_of_twoSidedIdeal_of_ne_zero`,
  `Semigroup.BrandtSemigroup.isCompletelySemisimple`,
  `Semigroup.BrandtSemigroup.not_exists_left_id`,
  `Semigroup.BrandtSemigroup.isEmpty_mulEquiv_of_mulOneClass`,
  `Semigroup.BrandtSemigroup.exists_mul_star_ne_star_mul`,
  `Semigroup.BrandtSemigroup.not_isEUnitary`.
-/

@[expose] public section

namespace Semigroup

/-! ### 1. Carrier, Operations, and Inverse Semigroup Structure -/

/-- The Brandt semigroup $\mathcal{B}^0(G, I) = \{0\} \sqcup (I \times G \times I)$ over a group
$G$ and index set $I$, consisting of an absorbing zero element `zero` and matrix-unit triples
`mk i g j`. -/
inductive BrandtSemigroup (G : Type*) (I : Type*) where
  /-- The absorbing zero element $0 \in \mathcal{B}^0(G, I)$. -/
  | zero : BrandtSemigroup G I
  /-- A nonzero triple $(i, g, j) \in I \times G \times I$. -/
  | mk (row : I) (val : G) (col : I) : BrandtSemigroup G I
  deriving DecidableEq

namespace BrandtSemigroup

section BasicCarrier

variable {G I : Type*}

/-- Absorbing zero element $0 \in \mathcal{B}^0(G, I)$. -/
instance instZero : Zero (BrandtSemigroup G I) := ⟨BrandtSemigroup.zero⟩

/-- Definitional expansion of `0 : BrandtSemigroup G I`. -/
lemma zero_def : (0 : BrandtSemigroup G I) = BrandtSemigroup.zero := rfl

@[simp] lemma mk_ne_zero (i : I) (g : G) (j : I) : (mk i g j : BrandtSemigroup G I) ≠ 0 :=
  fun h ↦ by cases h

@[simp] lemma zero_ne_mk (i : I) (g : G) (j : I) : (0 : BrandtSemigroup G I) ≠ mk i g j :=
  fun h ↦ by cases h

/-- Every element of `BrandtSemigroup G I` is either `0` or a triple `mk i g j`. -/
theorem eq_zero_or_exists_mk (x : BrandtSemigroup G I) :
    x = 0 ∨ ∃ (i : I) (g : G) (j : I), x = mk i g j := by
  cases x with
  | zero => exact Or.inl rfl
  | mk i g j => exact Or.inr ⟨i, g, j, rfl⟩

/-- Any nonzero element of `BrandtSemigroup G I` is of the form `mk i g j`. -/
theorem exists_mk_of_ne_zero {x : BrandtSemigroup G I} (hx : x ≠ 0) :
    ∃ (i : I) (g : G) (j : I), x = mk i g j := by
  cases x with
  | zero => exact False.elim (hx rfl)
  | mk i g j => exact ⟨i, g, j, rfl⟩

/-- A Brandt semigroup over a nonempty type with a nonempty index set is nontrivial. -/
theorem nontrivial_of_nonempty [Nonempty G] [Nonempty I] : Nontrivial (BrandtSemigroup G I) :=
  let ⟨g⟩ := ‹Nonempty G›; let ⟨i⟩ := ‹Nonempty I›
  ⟨⟨mk i g i, 0, mk_ne_zero i g i⟩⟩

/-- When `G` has an identity element and `I` is nonempty, `BrandtSemigroup G I` is nontrivial. -/
instance instNontrivial [One G] [Nonempty I] : Nontrivial (BrandtSemigroup G I) :=
  let ⟨i⟩ := ‹Nonempty I›
  ⟨⟨mk i 1 i, 0, mk_ne_zero i 1 i⟩⟩

end BasicCarrier

section MulAPI

variable {G I : Type*} [Mul G]

/-- Brandt multiplication on $\mathcal{B}^0(G, I)$: zero absorbs on both sides, while
$(i, g, j)(k, h, \ell) = (i, g h, \ell)$ if $j = k$ and $0$ otherwise. -/
noncomputable instance instMul : Mul (BrandtSemigroup G I) where
  mul x y :=
    match x, y with
    | zero, _ => zero
    | _, zero => zero
    | mk i g j, mk k h l =>
      have := Classical.propDecidable (j = k)
      if j = k then mk i (g * h) l else zero

/-- Left multiplication by `0` in `BrandtSemigroup G I` yields `0`. -/
lemma zero_mul (x : BrandtSemigroup G I) : (0 : BrandtSemigroup G I) * x = 0 := rfl

/-- Right multiplication by `0` in `BrandtSemigroup G I` yields `0`. -/
lemma mul_zero (x : BrandtSemigroup G I) : x * (0 : BrandtSemigroup G I) = 0 := by cases x <;> rfl

/-- Explicit `if`-formula for multiplying two nonzero triples in `BrandtSemigroup G I`. -/
theorem mk_mul_mk {i j k l : I} [Decidable (j = k)] (g h : G) :
    mk i g j * mk k h l = if j = k then mk i (g * h) l else 0 := by
  change (have := Classical.propDecidable (j = k); if j = k then mk i (g * h) l else 0) = _
  split_ifs <;> rfl

/-- Product of two triples with matching inner indices:
$(i, g, j)(k, h, \ell) = (i, g h, \ell)$ when $j = k$. -/
theorem mk_mul_mk_of_eq {i j k l : I} {g h : G} (hjk : j = k) :
    mk i g j * mk k h l = mk i (g * h) l := by
  classical rw [mk_mul_mk]; simp only [hjk, ↓reduceIte]

/-- Product of two triples with equal inner index: $(i, g, j)(j, h, \ell) = (i, g h, \ell)$. -/
@[simp, grind =] theorem mk_mul_mk_same (i j l : I) (g h : G) :
    mk i g j * mk j h l = mk i (g * h) l := mk_mul_mk_of_eq rfl

/-- Product of two triples with distinct inner indices vanishes:
$(i, g, j)(k, h, \ell) = 0$ when $j \ne k$. -/
@[simp] theorem mk_mul_mk_of_ne {i j k l : I} {g h : G} (hjk : j ≠ k) :
    mk i g j * mk k h l = 0 := by
  classical rw [mk_mul_mk]; simp only [hjk, ↓reduceIte]

/-- A product of two triples vanishes if and only if their inner indices are distinct. -/
@[simp, grind =] theorem mk_mul_mk_eq_zero_iff {i j k l : I} {g h : G} :
    mk i g j * mk k h l = 0 ↔ j ≠ k := by
  by_cases hjk : j = k
  · subst hjk; simp only [mk_mul_mk_same, mk_ne_zero, ne_eq, not_true_eq_false]
  · simp only [mk_mul_mk_of_ne hjk, ne_eq, hjk, not_false_eq_true]

/-- A product of two triples is nonzero if and only if their inner indices match. -/
@[grind =] theorem mk_mul_mk_ne_zero_iff {i j k l : I} {g h : G} :
    mk i g j * mk k h l ≠ 0 ↔ j = k := by
  rw [ne_eq, mk_mul_mk_eq_zero_iff, not_not]

/-- **Categoricality at zero**: if $a b \ne 0$ and $b c \ne 0$ in $\mathcal{B}^0(G, I)$, then
$a b c \ne 0$. -/
theorem mul_mul_ne_zero {a b c : BrandtSemigroup G I}
    (hab : a * b ≠ 0) (hbc : b * c ≠ 0) : a * b * c ≠ 0 := by
  cases a with
  | zero => exact False.elim (hab (zero_mul b))
  | mk i g j =>
    cases b with
    | zero => exact False.elim (hab (mul_zero _))
    | mk k h l =>
      cases c with
      | zero => exact False.elim (hbc (mul_zero _))
      | mk m u n =>
        have hjk : j = k := mk_mul_mk_ne_zero_iff.mp hab
        have hlm : l = m := mk_mul_mk_ne_zero_iff.mp hbc
        subst hjk hlm
        rw [mk_mul_mk_same, mk_mul_mk_same]
        exact mk_ne_zero i (g * h * u) n

end MulAPI

section SemigroupWithZeroAndStar

variable {G I : Type*}

/-- `SemigroupWithZero` structure on `BrandtSemigroup G I` for any semigroup `G`. -/
noncomputable instance instSemigroupWithZero [Semigroup G] :
    SemigroupWithZero (BrandtSemigroup G I) where
  mul_assoc x y z := by
    cases x with
    | zero => simp only [← zero_def, zero_mul]
    | mk i g j =>
      cases y with
      | zero => simp only [← zero_def, mul_zero, zero_mul]
      | mk k h l =>
        cases z with
        | zero => simp only [← zero_def, mul_zero]
        | mk m u n =>
          by_cases hjk : j = k <;> by_cases hlm : l = m
          · subst hjk hlm
            simp only [mk_mul_mk_same, mul_assoc]
          · subst hjk
            simp only [mk_mul_mk_same, mk_mul_mk_of_ne hlm, mul_zero]
          · subst hlm
            simp only [mk_mul_mk_of_ne hjk, zero_mul, mk_mul_mk_same]
          · simp only [mk_mul_mk_of_ne hjk, zero_mul, mk_mul_mk_of_ne hlm, mul_zero]
  zero_mul := zero_mul
  mul_zero := mul_zero

/-- Involution on `BrandtSemigroup G I`: $0^* = 0$ and $(i, g, j)^* = (j, g^{-1}, i)$. -/
instance instStar [Inv G] : Star (BrandtSemigroup G I) where
  star
    | zero => zero
    | mk i g j => mk j g⁻¹ i

/-- Definitional formula for `star` on `BrandtSemigroup G I`. -/
lemma star_def [Inv G] (x : BrandtSemigroup G I) :
    star x = match x with | zero => zero | mk i g j => mk j g⁻¹ i := rfl

@[simp, grind =] lemma star_zero [Inv G] : star (0 : BrandtSemigroup G I) = 0 := rfl

@[simp, grind =] lemma star_mk [Inv G] (i : I) (g : G) (j : I) :
    star (mk i g j : BrandtSemigroup G I) = mk j g⁻¹ i := rfl

/-- The diagonal idempotent $e_i = (i, 1_G, i) \in \mathcal{B}^0(G, I)$ at index $i \in I$. -/
def idem [One G] (i : I) : BrandtSemigroup G I := mk i 1 i

/-- Definitional expansion of `BrandtSemigroup.idem`. -/
lemma idem_def [One G] (i : I) : idem (G := G) i = mk i 1 i := rfl

@[simp] lemma idem_ne_zero [One G] (i : I) : idem (G := G) i ≠ 0 :=
  mk_ne_zero i 1 i

@[simp, grind =] lemma idem_inj [One G] {i j : I} :
    idem (G := G) i = idem j ↔ i = j := by
  simp only [idem_def, mk.injEq, true_and, and_self]

/-- Involutive anti-automorphism structure on `BrandtSemigroup G I` over a group `G`. -/
instance instStarMul [Group G] : StarMul (BrandtSemigroup G I) where
  star_involutive x := by
    cases x with
    | zero => rfl
    | mk i g j => simp only [star_mk, inv_inv]
  star_mul x y := by
    cases x with
    | zero => simp only [← zero_def, zero_mul, star_zero, mul_zero]
    | mk i g j =>
      cases y with
      | zero => simp only [← zero_def, mul_zero, star_zero, zero_mul]
      | mk k h l =>
        by_cases hjk : j = k
        · subst hjk
          simp only [mk_mul_mk_same, star_mk, mul_inv_rev]
        · have hkj : k ≠ j := Ne.symm hjk
          simp only [mk_mul_mk_of_ne hjk, star_zero, star_mk, mk_mul_mk_of_ne hkj]

end SemigroupWithZeroAndStar

section InverseSemigroupAndIdempotents

variable {G I : Type*} [Group G]

@[simp, grind =] theorem star_idem (i : I) : star (idem (G := G) i) = idem i := by
  simp only [idem_def, star_mk, inv_one]

/-- Right-source idempotent in $\mathcal{B}^0(G, I)$: $(i, g, j)(i, g, j)^* = e_i$. -/
@[grind =] theorem mul_star_self (i : I) (g : G) (j : I) :
    mk i g j * star (mk i g j) = idem i := by
  simp only [star_mk, mk_mul_mk_same, mul_inv_cancel, idem_def]

/-- Left-source idempotent in $\mathcal{B}^0(G, I)$: $(i, g, j)^*(i, g, j) = e_j$. -/
@[grind =] theorem star_mul_self (i : I) (g : G) (j : I) :
    star (mk i g j) * mk i g j = idem j := by
  simp only [star_mk, mk_mul_mk_same, inv_mul_cancel, idem_def]

/-- Product of a diagonal idempotent with itself: $e_i e_i = e_i$. -/
@[simp, grind =] theorem idem_mul_idem_same (i : I) :
    idem (G := G) i * idem i = idem i := by
  simp only [idem_def, mk_mul_mk_same, mul_one]

/-- Product of equal diagonal idempotents: $e_i e_j = e_i$ when $i = j$. -/
theorem idem_mul_idem_of_eq {i j : I} (hij : i = j) :
    idem (G := G) i * idem j = idem i := by
  subst hij; exact idem_mul_idem_same i

/-- Orthogonality of distinct diagonal idempotents: $e_i e_j = 0$ whenever $i \ne j$. -/
@[simp] theorem idem_mul_idem_of_ne {i j : I} (hij : i ≠ j) :
    idem (G := G) i * idem j = 0 := by
  simp only [idem_def, mk_mul_mk_of_ne hij]

/-- An element of `BrandtSemigroup G I` is idempotent if and only if it is `0` or a diagonal
idempotent `idem i`. -/
@[simp, grind =] theorem isIdempotentElem_iff {x : BrandtSemigroup G I} :
    IsIdempotentElem x ↔ x = 0 ∨ ∃ i : I, x = idem i := by
  constructor
  · intro hx
    cases x with
    | zero => exact Or.inl rfl
    | mk i g j =>
      have hne : mk i g j * mk i g j ≠ 0 := hx.eq.symm ▸ mk_ne_zero i g j
      have hji : j = i := mk_mul_mk_ne_zero_iff.mp hne
      subst hji
      have hmul : mk j (g * g) j = mk j g j := (mk_mul_mk_same j j j g g).symm.trans hx.eq
      have hgg : g * g = g := (mk.injEq j (g * g) j j g j).mp hmul |>.2.1
      have hg : g = 1 := mul_left_cancel (hgg.trans (mul_one g).symm)
      subst hg
      exact Or.inr ⟨j, rfl⟩
  · rintro (rfl | ⟨i, rfl⟩)
    · exact zero_mul 0
    · exact idem_mul_idem_same i

/-- Every diagonal idempotent `idem i` satisfies `IsIdempotentElem`. -/
theorem isIdempotentElem_idem (i : I) : IsIdempotentElem (idem (G := G) i) :=
  isIdempotentElem_iff.mpr (Or.inr ⟨i, rfl⟩)

/-- Inverse semigroup structure on `BrandtSemigroup G I` over any group `G`. -/
noncomputable instance instInverseSemigroup : InverseSemigroup (BrandtSemigroup G I) where
  mul_star_mul_self x := by
    cases x with
    | zero => simp only [← zero_def, star_zero, zero_mul]
    | mk i g j => simp only [mul_star_self, idem_def, mk_mul_mk_same, one_mul]
  comm_of_idempotent {e f} he hf := by
    rcases isIdempotentElem_iff.mp he with rfl | ⟨i, rfl⟩
    · rw [zero_mul, mul_zero]
    · rcases isIdempotentElem_iff.mp hf with rfl | ⟨j, rfl⟩
      · rw [mul_zero, zero_mul]
      · by_cases hij : i = j
        · subst hij; rfl
        · rw [idem_mul_idem_of_ne hij, idem_mul_idem_of_ne (Ne.symm hij)]

/-- Membership in $E(\mathcal{B}^0(G, I))$: idempotents are precisely $0$ and the diagonal
elements $e_i$ ($i \in I$). -/
theorem mem_idempotents_iff {x : BrandtSemigroup G I} :
    x ∈ InverseSemigroup.idempotents (BrandtSemigroup G I) ↔ x = 0 ∨ ∃ i : I, x = idem i :=
  InverseSemigroup.mem_idempotents_iff_isIdempotentElem.trans isIdempotentElem_iff

/-- Every diagonal element `idem i` belongs to `InverseSemigroup.idempotents`. -/
theorem idem_mem_idempotents (i : I) :
    idem (G := G) i ∈ InverseSemigroup.idempotents (BrandtSemigroup G I) :=
  mem_idempotents_iff.mpr (Or.inr ⟨i, rfl⟩)

/-- **$0$-primitivity of diagonal idempotents**: every idempotent $f \in E(\mathcal{B}^0(G, I))$
with $f e_i = f$ (equivalently $f \le_{\mathcal{E}} e_i$) is either $0$ or $e_i$. -/
theorem isZeroPrimitive_idem (i : I) {f : BrandtSemigroup G I}
    (hf : IsIdempotentElem f) (hfe : f * idem i = f) :
    f = 0 ∨ f = idem i := by
  rcases isIdempotentElem_iff.mp hf with rfl | ⟨j, rfl⟩
  · exact Or.inl rfl
  · by_cases hji : j = i
    · exact Or.inr (hji ▸ rfl)
    · rw [idem_mul_idem_of_ne hji] at hfe
      exact Or.inl hfe.symm

/-- Bundled `IdempotentPoset` form of $0$-primitivity: any idempotent `f ≤ ⟨idem i, _⟩` has
underlying value `0` or `idem i`. -/
theorem eq_zero_or_eq_idem_of_le_idem (i : I) {f : IdempotentPoset (BrandtSemigroup G I)}
    (hle : f ≤ ⟨idem i, isIdempotentElem_idem i⟩) :
    f.val = 0 ∨ f.val = idem i :=
  isZeroPrimitive_idem i f.isIdempotent (IdempotentPoset.le_iff_mul_eq_left.mp hle)

/-- Left idempotent absorption: if $e \in E(\mathcal{B}^0(G, I))$ and $e a \ne 0$, then
$e a = a$. -/
theorem mul_eq_right_of_isIdempotentElem_of_ne_zero {e a : BrandtSemigroup G I}
    (he : IsIdempotentElem e) (hne : e * a ≠ 0) : e * a = a := by
  rcases isIdempotentElem_iff.mp he with rfl | ⟨i, rfl⟩
  · exact False.elim (hne (zero_mul a))
  · cases a with
    | zero => exact False.elim (hne (mul_zero _))
    | mk j g k =>
      have hij : i = j := mk_mul_mk_ne_zero_iff.mp hne
      subst hij
      simp only [idem_def, mk_mul_mk_same, one_mul]

/-- Right idempotent absorption: if $e \in E(\mathcal{B}^0(G, I))$ and $a e \ne 0$, then
$a e = a$. -/
theorem mul_eq_left_of_isIdempotentElem_of_ne_zero {e a : BrandtSemigroup G I}
    (he : IsIdempotentElem e) (hne : a * e ≠ 0) : a * e = a := by
  rcases isIdempotentElem_iff.mp he with rfl | ⟨i, rfl⟩
  · exact False.elim (hne (mul_zero a))
  · cases a with
    | zero => exact False.elim (hne (zero_mul _))
    | mk j g k =>
      have hki : k = i := mk_mul_mk_ne_zero_iff.mp hne
      subst hki
      simp only [idem_def, mk_mul_mk_same, mul_one]

end InverseSemigroupAndIdempotents

/-! ### 2. Diagonal Subsemigroups and Maximal Subgroups -/

section DiagonalSubsemigroup

variable {G I : Type*}

/-- The diagonal subsemigroup $D_i = \{(i, g, i) \mid g \in G\} \subseteq \mathcal{B}^0(G, I)$
at index $i \in I$. -/
def diagSubsemigroup [Mul G] (i : I) : Subsemigroup (BrandtSemigroup G I) where
  carrier := {x : BrandtSemigroup G I | ∃ g : G, x = mk i g i}
  mul_mem' := by
    rintro _ _ ⟨g, rfl⟩ ⟨h, rfl⟩
    exact ⟨g * h, mk_mul_mk_same i i i g h⟩

/-- Definitional expansion of `BrandtSemigroup.diagSubsemigroup`. -/
lemma diagSubsemigroup_def [Mul G] (i : I) :
    (diagSubsemigroup (G := G) i : Set (BrandtSemigroup G I)) =
      {x : BrandtSemigroup G I | ∃ g : G, x = mk i g i} := rfl

@[simp, grind =] lemma mem_diagSubsemigroup_iff [Mul G] {i : I} {x : BrandtSemigroup G I} :
    x ∈ diagSubsemigroup i ↔ ∃ g : G, x = mk i g i := Iff.rfl

/-- Every diagonal triple `mk i g i` belongs to `diagSubsemigroup i`. -/
lemma mk_mem_diagSubsemigroup [Mul G] (i : I) (g : G) :
    mk i g i ∈ diagSubsemigroup i := ⟨g, rfl⟩

/-- Canonical multiplicative isomorphism $G \simeq^* D_i$ sending $g \mapsto (i, g, i)$. -/
def diagMulEquiv [Mul G] (i : I) : G ≃* diagSubsemigroup (G := G) i where
  toFun g := ⟨mk i g i, mk_mem_diagSubsemigroup i g⟩
  invFun x :=
    match h : x.1 with
    | zero =>
      False.elim (by rcases x.2 with ⟨g, hg⟩; exact mk_ne_zero i g i (hg.symm.trans h))
    | mk _ g _ => g
  left_inv _ := rfl
  right_inv x := by
    rcases x with ⟨_, g, rfl⟩
    rfl
  map_mul' g h := Subtype.ext (mk_mul_mk_same i i i g h).symm

@[simp, grind =] lemma diagMulEquiv_apply [Mul G] (i : I) (g : G) :
    ((diagMulEquiv i g : diagSubsemigroup i) : BrandtSemigroup G I) = mk i g i := rfl

@[simp, grind =] lemma diagMulEquiv_symm_mk [Mul G] (i : I) (g : G)
    (hx : mk i g i ∈ diagSubsemigroup i) :
    (diagMulEquiv i).symm ⟨mk i g i, hx⟩ = g := rfl

end DiagonalSubsemigroup

/-! ### 3. Green's Relations, 0-Bisimplicity, 0-Simplicity, and Complete Semisimplicity -/

section GreenRelationsAndStructure

variable {G I : Type*} [Group G]

private lemma withOne_mul_zero {S : Type*} [SemigroupWithZero S] (u : WithOne S) :
    u * ((0 : S) : WithOne S) = ((0 : S) : WithOne S) :=
  WithOne.cases_on u (one_mul _) fun s ↦ by
    rw [← WithOne.coe_mul, MulZeroClass.mul_zero]

private lemma zero_mul_withOne {S : Type*} [SemigroupWithZero S] (v : WithOne S) :
    ((0 : S) : WithOne S) * v = ((0 : S) : WithOne S) :=
  WithOne.cases_on v (mul_one _) fun s ↦ by
    rw [← WithOne.coe_mul, MulZeroClass.zero_mul]

/-- In `BrandtSemigroup G I`, $x \le_{\mathcal{J}} 0$ holds if and only if $x = 0$. -/
@[grind =] theorem greenJLE_zero_iff {x : BrandtSemigroup G I} :
    GreenJLE x 0 ↔ x = 0 := by
  refine ⟨fun ⟨u, v, huv⟩ ↦ ?_, ?_⟩
  · rw [withOne_mul_zero, zero_mul_withOne] at huv
    exact (WithOne.coe_inj.mp huv).symm
  · rintro rfl
    exact GreenJLE.refl 0

/-- The absorbing zero $0$ is below every element in $\le_{\mathcal{J}}$. -/
theorem zero_greenJLE (x : BrandtSemigroup G I) : GreenJLE 0 x :=
  ⟨(0 : BrandtSemigroup G I), 1, by rw [mul_one, ← WithOne.coe_mul, zero_mul]⟩

/-- The absorbing zero $0$ forms a singleton $\mathcal{J}$-class:
$x \mathrel{\mathcal{J}} 0 \iff x = 0$. -/
@[grind =] theorem greenJ_zero_iff {x : BrandtSemigroup G I} :
    GreenJ x 0 ↔ x = 0 :=
  ⟨fun h ↦ greenJLE_zero_iff.mp h.1, by rintro rfl; exact GreenJ.refl 0⟩

/-- Symmetric form of zero isolation in $\mathcal{J}$: $0 \mathrel{\mathcal{J}} x \iff x = 0$. -/
@[grind =] theorem zero_greenJ_iff {x : BrandtSemigroup G I} :
    GreenJ 0 x ↔ x = 0 :=
  ⟨fun h ↦ greenJ_zero_iff.mp h.symm, by rintro rfl; exact GreenJ.refl 0⟩

/-- Zero forms a singleton $\mathcal{D}$-class: $x \mathrel{\mathcal{D}} 0 \iff x = 0$. -/
@[grind =] theorem greenD_zero_iff {x : BrandtSemigroup G I} :
    GreenD x 0 ↔ x = 0 :=
  ⟨fun h ↦ greenJ_zero_iff.mp h.greenJ, by rintro rfl; exact GreenD.refl 0⟩

/-- Symmetric form of zero isolation in $\mathcal{D}$: $0 \mathrel{\mathcal{D}} x \iff x = 0$. -/
@[grind =] theorem zero_greenD_iff {x : BrandtSemigroup G I} :
    GreenD 0 x ↔ x = 0 :=
  ⟨fun h ↦ greenD_zero_iff.mp h.symm, by rintro rfl; exact GreenD.refl 0⟩

/-- Zero forms a singleton $\mathcal{L}$-class: $x \mathrel{\mathcal{L}} 0 \iff x = 0$. -/
@[grind =] theorem greenL_zero_iff {x : BrandtSemigroup G I} :
    GreenL x 0 ↔ x = 0 :=
  ⟨fun h ↦ greenD_zero_iff.mp h.greenD, by rintro rfl; exact GreenL.refl 0⟩

/-- Zero forms a singleton $\mathcal{R}$-class: $x \mathrel{\mathcal{R}} 0 \iff x = 0$. -/
@[grind =] theorem greenR_zero_iff {x : BrandtSemigroup G I} :
    GreenR x 0 ↔ x = 0 :=
  ⟨fun h ↦ greenD_zero_iff.mp h.greenD, by rintro rfl; exact GreenR.refl 0⟩

/-- Zero forms a singleton $\mathcal{H}$-class: $x \mathrel{\mathcal{H}} 0 \iff x = 0$. -/
@[grind =] theorem greenH_zero_iff {x : BrandtSemigroup G I} :
    GreenH x 0 ↔ x = 0 :=
  ⟨fun h ↦ greenD_zero_iff.mp h.greenD, by rintro rfl; exact GreenH.refl 0⟩

/-- No nonzero triple is $\mathcal{J}$-related to $0$. -/
theorem not_greenJ_mk_zero (i : I) (g : G) (j : I) : ¬ GreenJ (mk i g j) 0 :=
  fun h ↦ mk_ne_zero i g j (greenJ_zero_iff.mp h)

/-- Green's $\mathcal{R}$-relation on nonzero triples:
$(i, g, j) \mathrel{\mathcal{R}} (i', g', j') \iff i = i'$. -/
@[grind =] theorem greenR_mk_iff {i j i' j' : I} {g g' : G} :
    GreenR (mk i g j) (mk i' g' j') ↔ i = i' := by
  rw [InverseSemigroup.greenR_iff_mul_star_eq, mul_star_self, mul_star_self, idem_inj]

/-- Green's $\mathcal{L}$-relation on nonzero triples:
$(i, g, j) \mathrel{\mathcal{L}} (i', g', j') \iff j = j'$. -/
@[grind =] theorem greenL_mk_iff {i j i' j' : I} {g g' : G} :
    GreenL (mk i g j) (mk i' g' j') ↔ j = j' := by
  rw [InverseSemigroup.greenL_iff_star_mul_eq, star_mul_self, star_mul_self, idem_inj]

/-- Green's $\mathcal{H}$-relation on nonzero triples:
$(i, g, j) \mathrel{\mathcal{H}} (i', g', j') \iff i = i' \land j = j'$. -/
@[grind =] theorem greenH_mk_iff {i j i' j' : I} {g g' : G} :
    GreenH (mk i g j) (mk i' g' j') ↔ i = i' ∧ j = j' := by
  rw [Semigroup.greenH_iff, greenL_mk_iff, greenR_mk_iff, and_comm]

/-- Any two nonzero triples in `BrandtSemigroup G I` are $\mathcal{D}$-related. -/
theorem greenD_mk (i j i' j' : I) (g g' : G) : GreenD (mk i g j) (mk i' g' j') :=
  ⟨mk i' 1 j, greenL_mk_iff.mpr rfl, greenR_mk_iff.mpr rfl⟩

/-- Any two nonzero triples in `BrandtSemigroup G I` are $\mathcal{J}$-related. -/
theorem greenJ_mk (i j i' j' : I) (g g' : G) : GreenJ (mk i g j) (mk i' g' j') :=
  (greenD_mk i j i' j' g g').greenJ

/-- **$0$-bisimplicity**: any two nonzero elements of `BrandtSemigroup G I` are
$\mathcal{D}$-related. -/
theorem greenD_of_ne_zero {x y : BrandtSemigroup G I} (hx : x ≠ 0) (hy : y ≠ 0) :
    GreenD x y := by
  obtain ⟨i, g, j, rfl⟩ := exists_mk_of_ne_zero hx
  obtain ⟨i', g', j', rfl⟩ := exists_mk_of_ne_zero hy
  exact greenD_mk i j i' j' g g'

/-- Any two nonzero elements of `BrandtSemigroup G I` are $\mathcal{J}$-related. -/
theorem greenJ_of_ne_zero {x y : BrandtSemigroup G I} (hx : x ≠ 0) (hy : y ≠ 0) :
    GreenJ x y :=
  (greenD_of_ne_zero hx hy).greenJ

/-- Complete characterization of $\mathcal{D}$ on `BrandtSemigroup G I`:
$x \mathrel{\mathcal{D}} y \iff (x = 0 \iff y = 0)$. -/
theorem greenD_iff {x y : BrandtSemigroup G I} : GreenD x y ↔ (x = 0 ↔ y = 0) := by
  refine ⟨fun h ↦ ⟨fun hx ↦ zero_greenD_iff.mp (hx ▸ h), fun hy ↦ greenD_zero_iff.mp (hy ▸ h)⟩,
    fun h ↦ ?_⟩
  by_cases hx : x = 0
  · rw [hx, h.mp hx]
  · exact greenD_of_ne_zero hx (fun hy ↦ hx (h.mpr hy))

/-- Complete characterization of $\mathcal{J}$ on `BrandtSemigroup G I`:
$x \mathrel{\mathcal{J}} y \iff (x = 0 \iff y = 0)$. -/
theorem greenJ_iff {x y : BrandtSemigroup G I} : GreenJ x y ↔ (x = 0 ↔ y = 0) := by
  refine ⟨fun h ↦ ⟨fun hx ↦ zero_greenJ_iff.mp (hx ▸ h), fun hy ↦ greenJ_zero_iff.mp (hy ▸ h)⟩,
    fun h ↦ (greenD_iff.mpr h).greenJ⟩

/-- The maximal subgroup $H_{e_i}$ of $\mathcal{B}^0(G, I)$ coincides with the diagonal
subsemigroup $D_i = \{(i, g, i) \mid g \in G\}$. -/
theorem mem_maximalSubgroup_idem_iff {i : I} {x : BrandtSemigroup G I} :
    GreenH x (idem i) ↔ ∃ g : G, x = mk i g i := by
  cases x with
  | zero =>
    refine ⟨fun h ↦ False.elim (idem_ne_zero i (greenH_zero_iff.mp h.symm)), ?_⟩
    rintro ⟨g, hg⟩
    exact False.elim (zero_ne_mk i g i hg)
  | mk r g c =>
    rw [idem_def, greenH_mk_iff]
    refine ⟨fun ⟨hr, hc⟩ ↦ ?_, ?_⟩
    · subst hr hc
      exact ⟨g, rfl⟩
    · rintro ⟨h, hh⟩
      rcases (mk.injEq r g c i h i).mp hh with ⟨hr, -, hc⟩
      exact ⟨hr, hc⟩

/-- Set-level equality between the maximal subgroup $H_{e_i}$ and the diagonal subsemigroup
$D_i$. -/
theorem greenH_idem_iff_mem_diagSubsemigroup {i : I} {x : BrandtSemigroup G I} :
    GreenH x (idem i) ↔ x ∈ diagSubsemigroup i :=
  mem_maximalSubgroup_idem_iff

/-- Canonical group isomorphism $G \simeq^* H_{e_i}$ between $G$ and the maximal subgroup of
$\mathcal{B}^0(G, I)$ at $e_i$. -/
def maximalSubgroupMulEquiv (i : I) :
    G ≃* InverseSemigroup.MaximalSubgroup
      (⟨idem i, isIdempotentElem_idem i⟩ : IdempotentPoset (BrandtSemigroup G I)) where
  toFun g := ⟨mk i g i, mem_maximalSubgroup_idem_iff.mpr ⟨g, rfl⟩⟩
  invFun x :=
    match h : (x : BrandtSemigroup G I) with
    | zero =>
      False.elim (by
        rcases mem_maximalSubgroup_idem_iff.mp x.2 with ⟨g, hg⟩
        exact mk_ne_zero i g i (hg.symm.trans h))
    | mk _ g _ => g
  left_inv _ := rfl
  right_inv x := by
    rcases x with ⟨y, hy⟩
    obtain ⟨g, rfl⟩ := mem_maximalSubgroup_idem_iff.mp hy
    rfl
  map_mul' g h := InverseSemigroup.MaximalSubgroup.ext (mk_mul_mk_same i i i g h).symm

@[simp, grind =] lemma maximalSubgroupMulEquiv_apply (i : I) (g : G) :
    ((maximalSubgroupMulEquiv i g :
      InverseSemigroup.MaximalSubgroup
        (⟨idem i, isIdempotentElem_idem i⟩ : IdempotentPoset (BrandtSemigroup G I))) :
      BrandtSemigroup G I) = mk i g i := rfl

@[simp, grind =] lemma maximalSubgroupMulEquiv_symm_mk (i : I) (g : G)
    (hx : GreenH (mk i g i) (idem i)) :
    (maximalSubgroupMulEquiv i).symm ⟨mk i g i, hx⟩ = g := rfl

/-- Canonical multiplicative isomorphism $D_i \simeq^* H_{e_i}$ identifying the diagonal
subsemigroup with the maximal subgroup at $e_i$. -/
noncomputable def diagSubsemigroupMulEquivMaximalSubgroup (i : I) :
    diagSubsemigroup (G := G) i ≃* InverseSemigroup.MaximalSubgroup
      (⟨idem i, isIdempotentElem_idem i⟩ : IdempotentPoset (BrandtSemigroup G I)) :=
  (diagMulEquiv i).symm.trans (maximalSubgroupMulEquiv i)

@[simp, grind =] lemma diagSubsemigroupMulEquivMaximalSubgroup_apply (i : I)
    (x : diagSubsemigroup (G := G) i) :
    ((diagSubsemigroupMulEquivMaximalSubgroup i x :
      InverseSemigroup.MaximalSubgroup
        (⟨idem i, isIdempotentElem_idem i⟩ : IdempotentPoset (BrandtSemigroup G I))) :
      BrandtSemigroup G I) = (x : BrandtSemigroup G I) := by
  rcases x with ⟨_, g, rfl⟩
  rfl

/-- **$0$-simplicity in ideals**: any two-sided ideal of `BrandtSemigroup G I` containing a nonzero
element is `Set.univ`. -/
theorem eq_univ_of_twoSidedIdeal_of_ne_zero {K : Set (BrandtSemigroup G I)}
    (hleft : ∀ a ∈ K, ∀ s : BrandtSemigroup G I, s * a ∈ K)
    (hright : ∀ a ∈ K, ∀ s : BrandtSemigroup G I, a * s ∈ K)
    {x : BrandtSemigroup G I} (hxK : x ∈ K) (hx0 : x ≠ 0) :
    K = Set.univ := by
  obtain ⟨i, g, j, rfl⟩ := exists_mk_of_ne_zero hx0
  refine Set.eq_univ_iff_forall.mpr fun y ↦ ?_
  cases y with
  | zero =>
    simpa only [← zero_def, zero_mul] using hleft (mk i g j) hxK 0
  | mk i' g' j' =>
    have h1 : mk i' (g' * g⁻¹) i * mk i g j ∈ K := hleft _ hxK (mk i' (g' * g⁻¹) i)
    have h2 : mk i' (g' * g⁻¹) i * mk i g j * mk j 1 j' ∈ K := hright _ h1 (mk j 1 j')
    simpa only [mk_mul_mk_same, inv_mul_cancel_right, mul_one] using h2

/-- Every nonempty two-sided ideal of `BrandtSemigroup G I` is either `{0}` or `Set.univ`. -/
theorem twoSidedIdeal_eq_singleton_zero_or_univ {K : Set (BrandtSemigroup G I)}
    (hne : K.Nonempty)
    (hleft : ∀ a ∈ K, ∀ s : BrandtSemigroup G I, s * a ∈ K)
    (hright : ∀ a ∈ K, ∀ s : BrandtSemigroup G I, a * s ∈ K) :
    K = {0} ∨ K = Set.univ := by
  by_cases h : ∃ x ∈ K, x ≠ 0
  · obtain ⟨x, hxK, hx0⟩ := h
    exact Or.inr (eq_univ_of_twoSidedIdeal_of_ne_zero hleft hright hxK hx0)
  · left
    push Not at h
    obtain ⟨a, haK⟩ := hne
    exact Set.ext fun y ↦ ⟨fun hyK ↦ h y hyK, fun hy0 ↦ (hy0 ▸ h a haK ▸ haK)⟩

/-- Every Brandt semigroup $\mathcal{B}^0(G, I)$ is completely semisimple. -/
theorem isCompletelySemisimple : IsCompletelySemisimple (BrandtSemigroup G I) := by
  refine ⟨InverseSemigroup.isRegular _, fun e f he hf hD hef _ ↦ ?_⟩
  rcases isIdempotentElem_iff.mp he with rfl | ⟨i, rfl⟩
  · exact (zero_greenD_iff.mp hD).symm
  · rcases isIdempotentElem_iff.mp hf with rfl | ⟨j, rfl⟩
    · exact False.elim (idem_ne_zero i (hef.symm.trans (mul_zero _)))
    · by_cases hij : i = j
      · exact hij ▸ rfl
      · rw [idem_mul_idem_of_ne hij] at hef
        exact False.elim (idem_ne_zero i hef.symm)

/-- Whenever `I` is nonempty, `BrandtSemigroup G I` is not simple ($0$ and $e_i$ are not
$\mathcal{J}$-related). -/
theorem not_isSimple [Nonempty I] : ¬ IsSimple (BrandtSemigroup G I) := fun h ↦
  let ⟨i⟩ := ‹Nonempty I›
  not_greenJ_mk_zero i 1 i (h (idem i) 0)

/-- Whenever `I` is nonempty, `BrandtSemigroup G I` is not bisimple. -/
theorem not_isBisimple [Nonempty I] : ¬ IsBisimple (BrandtSemigroup G I) := fun h ↦
  not_isSimple h.isSimple

/-- Whenever $|I| \ge 2$, `BrandtSemigroup G I` admits no left identity element. -/
theorem not_exists_left_id [Nontrivial I] :
    ¬ ∃ e : BrandtSemigroup G I, ∀ x : BrandtSemigroup G I, e * x = x := by
  rintro ⟨e, he⟩
  obtain ⟨i, j, hij⟩ := exists_pair_ne I
  have hi : e * idem i = idem i := he (idem i)
  have hj : e * idem j = idem j := he (idem j)
  cases e with
  | zero => exact idem_ne_zero i (hi.symm.trans (zero_mul _))
  | mk r g c =>
    have hci : c = i := mk_mul_mk_ne_zero_iff.mp (hi.symm ▸ idem_ne_zero i)
    have hcj : c = j := mk_mul_mk_ne_zero_iff.mp (hj.symm ▸ idem_ne_zero j)
    exact hij (hci.symm.trans hcj)

/-- Whenever $|I| \ge 2$, `BrandtSemigroup G I` admits no right identity element. -/
theorem not_exists_right_id [Nontrivial I] :
    ¬ ∃ e : BrandtSemigroup G I, ∀ x : BrandtSemigroup G I, x * e = x := by
  rintro ⟨e, he⟩
  obtain ⟨i, j, hij⟩ := exists_pair_ne I
  have hi : idem i * e = idem i := he (idem i)
  have hj : idem j * e = idem j := he (idem j)
  cases e with
  | zero => exact idem_ne_zero i (hi.symm.trans (mul_zero _))
  | mk r g c =>
    have hir : i = r := mk_mul_mk_ne_zero_iff.mp (hi.symm ▸ idem_ne_zero i)
    have hjr : j = r := mk_mul_mk_ne_zero_iff.mp (hj.symm ▸ idem_ne_zero j)
    exact hij (hir.trans hjr.symm)

/-- Whenever $|I| \ge 2$, `BrandtSemigroup G I` is not multiplicatively isomorphic to any
`MulOneClass` (in particular, to any monoid). -/
theorem isEmpty_mulEquiv_of_mulOneClass [Nontrivial I] (M : Type*) [MulOneClass M] :
    IsEmpty (BrandtSemigroup G I ≃* M) :=
  ⟨fun e ↦ not_exists_left_id ⟨e.symm 1, fun x ↦ by
    calc
      e.symm 1 * x = e.symm 1 * e.symm (e x) := by rw [e.symm_apply_apply]
      _ = e.symm (1 * e x) := (map_mul e.symm 1 (e x)).symm
      _ = e.symm (e x) := by rw [one_mul]
      _ = x := e.symm_apply_apply x⟩⟩

/-- Whenever $|I| \ge 2$, `BrandtSemigroup G I` is not a Clifford inverse semigroup: there exists
$x \in \mathcal{B}^0(G, I)$ with $x x^* \ne x^* x$. -/
theorem exists_mul_star_ne_star_mul [Nontrivial I] :
    ∃ x : BrandtSemigroup G I, x * star x ≠ star x * x := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne I
  refine ⟨mk i 1 j, ?_⟩
  rw [mul_star_self, star_mul_self]
  exact fun h ↦ hij (idem_inj.mp h)

/-- Whenever $|I| \ge 2$, `BrandtSemigroup G I` is not $E$-unitary. -/
theorem not_isEUnitary [Nontrivial I] : ¬ IsEUnitary (BrandtSemigroup G I) := fun h ↦ by
  obtain ⟨i, j, hij⟩ := exists_pair_ne I
  have he : IsIdempotentElem (idem (G := G) i) := isIdempotentElem_idem i
  have hes : IsIdempotentElem (idem (G := G) i * mk j 1 i) := by
    rw [idem_def, mk_mul_mk_of_ne hij]
    exact isIdempotentElem_iff.mpr (Or.inl rfl)
  rcases isIdempotentElem_iff.mp (h he hes) with h0 | ⟨k, hk⟩
  · exact mk_ne_zero j 1 i h0
  · rcases (mk.injEq j 1 i k 1 k).mp hk with ⟨rfl, -, rfl⟩
    exact hij rfl

end GreenRelationsAndStructure

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

section NontrivialWitnesses

/-- Concrete `[Nontrivial]` witness on `BrandtSemigroup (Multiplicative ℤ) (Fin 2)` exhibiting
complete semisimplicity alongside failure of simplicity, bisimplicity, combinatoriality,
$E$-unitarity, existence of a left identity, and the Clifford property. -/
theorem nontrivial_witness_brandt_int_fin2 :
    Nontrivial (BrandtSemigroup (Multiplicative ℤ) (Fin 2)) ∧
      IsCompletelySemisimple (BrandtSemigroup (Multiplicative ℤ) (Fin 2)) ∧
      ¬ IsSimple (BrandtSemigroup (Multiplicative ℤ) (Fin 2)) ∧
      ¬ IsBisimple (BrandtSemigroup (Multiplicative ℤ) (Fin 2)) ∧
      ¬ IsCombinatorial (BrandtSemigroup (Multiplicative ℤ) (Fin 2)) ∧
      ¬ IsEUnitary (BrandtSemigroup (Multiplicative ℤ) (Fin 2)) ∧
      (¬ ∃ e : BrandtSemigroup (Multiplicative ℤ) (Fin 2), ∀ x, e * x = x) ∧
      (∃ x : BrandtSemigroup (Multiplicative ℤ) (Fin 2), x * star x ≠ star x * x) := by
  refine ⟨inferInstance, isCompletelySemisimple, not_isSimple, not_isBisimple, ?_,
    not_isEUnitary, not_exists_left_id, exists_mul_star_ne_star_mul⟩
  intro hComb
  have hH : GreenH
      (mk (0 : Fin 2) (Multiplicative.ofAdd (0 : ℤ)) 0)
      (mk (0 : Fin 2) (Multiplicative.ofAdd (1 : ℤ)) 0) :=
    greenH_mk_iff.mpr ⟨rfl, rfl⟩
  have hval : Multiplicative.ofAdd (0 : ℤ) = Multiplicative.ofAdd (1 : ℤ) :=
    ((mk.injEq _ _ _ _ _ _).mp (hComb hH)).2.1
  exact zero_ne_one (Multiplicative.ofAdd.injective hval)

/-- Active witness on `BrandtSemigroup (Multiplicative ℤ) (Fin 2)` separating Green's relations:
$(0, 1, 1)$ and $(0, 1, 0)$ satisfy $\mathcal{R}$ and $\mathcal{D}$ without $\mathcal{L}$, while
$(0, 1, 1)$ and $(1, 1, 1)$ satisfy $\mathcal{L}$ without $\mathcal{R}$. -/
theorem green_separation_witness_int_fin2 :
    GreenR (mk (0 : Fin 2) (1 : Multiplicative ℤ) 1) (mk 0 1 0) ∧
      ¬ GreenL (mk (0 : Fin 2) (1 : Multiplicative ℤ) 1) (mk 0 1 0) ∧
      GreenL (mk (0 : Fin 2) (1 : Multiplicative ℤ) 1) (mk 1 1 1) ∧
      ¬ GreenR (mk (0 : Fin 2) (1 : Multiplicative ℤ) 1) (mk 1 1 1) ∧
      GreenD (mk (0 : Fin 2) (1 : Multiplicative ℤ) 0) (mk 1 1 1) ∧
      ¬ GreenJ (mk (0 : Fin 2) (1 : Multiplicative ℤ) 0) 0 := by
  refine ⟨greenR_mk_iff.mpr rfl, ?_, greenL_mk_iff.mpr rfl, ?_, greenD_mk 0 0 1 1 1 1,
    not_greenJ_mk_zero 0 1 0⟩
  · rw [greenL_mk_iff]; decide
  · rw [greenR_mk_iff]; decide

/-- Active witness for categoricality at zero and idempotent absorption on
`BrandtSemigroup (Multiplicative ℤ) (Fin 2)`. -/
theorem categorical_and_absorption_witness_int_fin2 :
    let a : BrandtSemigroup (Multiplicative ℤ) (Fin 2) := mk 0 (Multiplicative.ofAdd 2) 1
    let b : BrandtSemigroup (Multiplicative ℤ) (Fin 2) := mk 1 (Multiplicative.ofAdd 3) 0
    let c : BrandtSemigroup (Multiplicative ℤ) (Fin 2) := mk 0 (Multiplicative.ofAdd 5) 1
    a * b ≠ 0 ∧ b * c ≠ 0 ∧ a * b * c ≠ 0 ∧ idem 0 * a = a ∧ a * idem 1 = a :=
  ⟨mk_mul_mk_ne_zero_iff.mpr rfl, mk_mul_mk_ne_zero_iff.mpr rfl,
    mul_mul_ne_zero (mk_mul_mk_ne_zero_iff.mpr rfl) (mk_mul_mk_ne_zero_iff.mpr rfl),
    mul_eq_right_of_isIdempotentElem_of_ne_zero (isIdempotentElem_idem 0)
      (mk_mul_mk_ne_zero_iff.mpr rfl),
    mul_eq_left_of_isIdempotentElem_of_ne_zero (isIdempotentElem_idem 1)
      (mk_mul_mk_ne_zero_iff.mpr rfl)⟩

end NontrivialWitnesses

end BrandtSemigroup

end Semigroup
