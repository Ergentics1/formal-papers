module

public import PaperLib.LinearAlgebra.FreeAlgebra.AugmentedFiltration.Coordinates
public import PaperLib.LinearAlgebra.FreeAlgebra.AugmentedFiltration.Filtration
public import PaperLib.LinearAlgebra.FreeAlgebra.AugmentedFiltration.Grading
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Matrix.Basic

/-!
# Diagonal Braiding Matrices, Twist Equivalence, and Braided Skew Derivations

Given an index type `I` and a commutative monoid, group, or semiring of braiding scalars, a diagonal
braiding matrix `q = (q_{i,j})_{i,j ∈ I}` encodes a braided vector space with diagonal braiding
`c(x_i ⊗ x_j) = q_{i,j} (x_j ⊗ x_i)`. Two diagonal braiding matrices `q` and `q'` are
Kulish–Reshetikhin twist equivalent when they share all diagonal entries `q_{i,i} = q'_{i,i}` and
all symmetrized mutual braidings `q_{i,j} q_{j,i} = q'_{i,j} q'_{j,i}`, equivalently (over any
commutative group) when they differ entrywise by a unique antisymmetric bicharacter twist
`τ_{i,i} = 1`, `τ_{i,j} τ_{j,i} = 1`, or (on a linearly ordered index set) when their unique
upper-normalized representatives `upperNormalize q` coincide.

Over a commutative semiring `R`, each row and column of `q : Matrix I I R` defines a homogeneous
`R`-algebra endomorphism (`NicholsAlgebra.rowTwist`, `NicholsAlgebra.colTwist`) of `FreeAlgebra R I`
scaling each generator `FreeAlgebra.ι R a` by `q i a` or `q a k` (promoting to bundled `R`-algebra
automorphisms `NicholsAlgebra.rowTwistEquiv` and `NicholsAlgebra.colTwistEquiv` when `q` takes
values in `Rˣ`). Via the upper-triangular `2 × 2` matrix algebra lift, we construct for each
`k : I` the unique left braided skew derivation `NicholsAlgebra.skewDeriv q k` satisfying
`∂_k(x_a) = δ_{a,k}` and `∂_k(u v) = ∂_k(u) v + τ_k(u) ∂_k(v)`, establish its explicit
prefix-weighted word-deletion formula (`NicholsAlgebra.skewDeriv_list_prod_map_ι`,
`NicholsAlgebra.skewDeriv_basisFreeMonoid`), prove its eigen-commutation laws with `rowTwist` and
`colTwist` and compatibility with the `ℕ`-grading of `FreeAlgebra R I`, and evaluate iterated word
derivations `NicholsAlgebra.iteratedSkewDeriv` (`∂_{(k_1, …, k_m)} = ∂_{k_1} ∘ ⋯ ∘ ∂_{k_m}`) on
pure generator powers via characteristic-free $q$-integers and $q$-factorials (`QAnalogue.qInt`,
`QAnalogue.qFactorial`).

The Woronowicz–Kharchenko Nichols radical, `ℕ`-graded Nichols quotient algebra `NicholsAlgebra q`,
and descended operators are constructed in
`PaperLib.RepresentationTheory.NicholsAlgebraClassification.NicholsQuotient`.

## Main declarations

- `NicholsAlgebra.mutualBraiding`, `NicholsAlgebra.IsTwistEquiv`, `NicholsAlgebra.twistSetoid`,
  `NicholsAlgebra.diagramGraph`, `NicholsAlgebra.upperNormalize`,
  `NicholsAlgebra.eq_upperNormalize_of_isTwistEquiv`,
  `NicholsAlgebra.existsUnique_isTwistEquiv_upper_eq_one`,
  `NicholsAlgebra.isTwistEquiv_iff_upperNormalize_eq`: symmetrized mutual braiding, twist
  equivalence, generalized Dynkin simple graph, and unique upper-normalized representatives.
- `NicholsAlgebra.invBraiding`, `NicholsAlgebra.IsAntisymmTwist`, `NicholsAlgebra.twistBy`,
  `NicholsAlgebra.twistBy_left_injective`, `NicholsAlgebra.upperTwist`,
  `NicholsAlgebra.isAntisymmTwist_upperTwist`, `NicholsAlgebra.twistBy_upperTwist`,
  `NicholsAlgebra.isTwistEquiv_iff_exists_isAntisymmTwist`,
  `NicholsAlgebra.isTwistEquiv_iff_existsUnique_isAntisymmTwist`, `NicholsAlgebra.valMatrix`:
  entrywise inverse braiding, free action of antisymmetric twists, upper-normalizing twist, and
  unique cocycle parameterization.
- `NicholsAlgebra.rowTwist`, `NicholsAlgebra.colTwist`, `NicholsAlgebra.rowTwistEquiv`,
  `NicholsAlgebra.colTwistEquiv`: row and column diagonal braiding endomorphisms and automorphisms.
- `NicholsAlgebra.skewDeriv`, `NicholsAlgebra.skewDeriv_mul`, `NicholsAlgebra.skewDeriv_unique`,
  `NicholsAlgebra.skewDeriv_list_prod_map_ι`, `NicholsAlgebra.skewDeriv_basisFreeMonoid`,
  `NicholsAlgebra.skewDeriv_ι_pow_self`, `NicholsAlgebra.iteratedSkewDeriv`,
  `NicholsAlgebra.iteratedSkewDeriv_append`,
  `NicholsAlgebra.iteratedSkewDeriv_eq_zero_of_lt_length`,
  `NicholsAlgebra.iteratedSkewDeriv_mem_homogeneousSubmodule_sub`,
  `NicholsAlgebra.iteratedSkewDeriv_eq_algebraMap_of_mem_homogeneousSubmodule`,
  `NicholsAlgebra.algebraMapInv_iteratedSkewDeriv_ι_pow`: left braided skew derivations, braided
  Leibniz rule, uniqueness, explicit word-deletion formula, homogeneity, and $q$-factorial word
  evaluations.
-/

@[expose] public section

open scoped Matrix

namespace NicholsAlgebra

/-! ### 1. Diagonal braiding matrices, twist equivalence, and generalized Dynkin graphs -/

section CommMonoidBraiding

variable {I M : Type*} [CommMonoid M]

/-- The symmetrized mutual braiding scalar `q i j * q j i` of `q : Matrix I I M` at `i, j : I`. -/
def mutualBraiding (q : Matrix I I M) (i j : I) : M := q i j * q j i

theorem mutualBraiding_def (q : Matrix I I M) (i j : I) :
    mutualBraiding q i j = q i j * q j i := rfl

@[simp, grind =] theorem mutualBraiding_self (q : Matrix I I M) (i : I) :
    mutualBraiding q i i = q i i ^ 2 := by rw [mutualBraiding_def, sq]

/-- Symmetry of the mutual braiding scalar `mutualBraiding q j i = mutualBraiding q i j`. -/
theorem mutualBraiding_symm (q : Matrix I I M) (i j : I) :
    mutualBraiding q j i = mutualBraiding q i j := mul_comm (q j i) (q i j)

@[simp, grind =] theorem mutualBraiding_transpose (q : Matrix I I M) (i j : I) :
    mutualBraiding qᵀ i j = mutualBraiding q i j := mul_comm (q j i) (q i j)

/-- Two diagonal braiding matrices `q` and `q'` are twist equivalent when they share all diagonal
entries `q i i = q' i i` and all mutual braiding scalars `q i j * q j i = q' i j * q' j i`. -/
def IsTwistEquiv (q q' : Matrix I I M) : Prop :=
  (∀ i, q i i = q' i i) ∧ ∀ i j, mutualBraiding q i j = mutualBraiding q' i j

theorem isTwistEquiv_def (q q' : Matrix I I M) :
    IsTwistEquiv q q' =
      ((∀ i, q i i = q' i i) ∧ ∀ i j, mutualBraiding q i j = mutualBraiding q' i j) := rfl

@[simp, grind =] theorem isTwistEquiv_iff {q q' : Matrix I I M} :
    IsTwistEquiv q q' ↔
      (∀ i, q i i = q' i i) ∧ ∀ i j, mutualBraiding q i j = mutualBraiding q' i j := Iff.rfl

/-- Reflexivity of `NicholsAlgebra.IsTwistEquiv`. -/
@[refl]
theorem IsTwistEquiv.refl (q : Matrix I I M) : IsTwistEquiv q q := ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Symmetry of `NicholsAlgebra.IsTwistEquiv`. -/
@[symm]
theorem IsTwistEquiv.symm {q q' : Matrix I I M} (h : IsTwistEquiv q q') : IsTwistEquiv q' q :=
  ⟨fun i ↦ (h.1 i).symm, fun i j ↦ (h.2 i j).symm⟩

/-- Transitivity of `NicholsAlgebra.IsTwistEquiv`. -/
@[trans] theorem IsTwistEquiv.trans {q₁ q₂ q₃ : Matrix I I M}
    (h₁₂ : IsTwistEquiv q₁ q₂) (h₂₃ : IsTwistEquiv q₂ q₃) : IsTwistEquiv q₁ q₃ :=
  ⟨fun i ↦ (h₁₂.1 i).trans (h₂₃.1 i), fun i j ↦ (h₁₂.2 i j).trans (h₂₃.2 i j)⟩

variable (I M) in
/-- The `Setoid` of twist equivalence on diagonal braiding matrices `Matrix I I M`. -/
def twistSetoid : Setoid (Matrix I I M) where
  r := IsTwistEquiv
  iseqv := ⟨IsTwistEquiv.refl, IsTwistEquiv.symm, IsTwistEquiv.trans⟩

@[simp, grind =]
theorem twistSetoid_rel {q q' : Matrix I I M} : twistSetoid I M q q' ↔ IsTwistEquiv q q' := Iff.rfl

/-- Every diagonal braiding matrix is twist equivalent to its transpose. -/
theorem isTwistEquiv_transpose (q : Matrix I I M) : IsTwistEquiv qᵀ q :=
  ⟨fun _ ↦ rfl, fun i j ↦ mutualBraiding_transpose q i j⟩

/-- The generalized Dynkin simple graph of `q : Matrix I I M`, with an undirected edge between
distinct vertices `i ≠ j` whenever `mutualBraiding q i j ≠ 1`. -/
def diagramGraph (q : Matrix I I M) : SimpleGraph I where
  Adj i j := i ≠ j ∧ mutualBraiding q i j ≠ 1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun h1 ↦ h.2 ((mutualBraiding_symm q _ _).trans h1)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =] theorem diagramGraph_adj (q : Matrix I I M) (i j : I) :
    (diagramGraph q).Adj i j ↔ i ≠ j ∧ mutualBraiding q i j ≠ 1 := Iff.rfl

@[simp, grind =]
theorem diagramGraph_transpose (q : Matrix I I M) : diagramGraph qᵀ = diagramGraph q := by
  ext i j; simp

/-- Twist-equivalent diagonal braiding matrices have identical generalized Dynkin graphs. -/
theorem IsTwistEquiv.diagramGraph_eq {q q' : Matrix I I M} (h : IsTwistEquiv q q') :
    diagramGraph q = diagramGraph q' := by ext i j; simp [h.2 i j]

/-- Canonical upper-normalized representative of `q : Matrix I I M` on a linearly ordered index
type `I`, equal to `1` for `i < j`, `q i i` on the diagonal, and `mutualBraiding q i j` for
`j < i`. -/
def upperNormalize [LinearOrder I] (q : Matrix I I M) : Matrix I I M :=
  Matrix.of fun i j ↦ if i < j then 1 else if j < i then mutualBraiding q i j else q i j

theorem upperNormalize_def [LinearOrder I] (q : Matrix I I M) :
    upperNormalize q = Matrix.of fun i j ↦
      if i < j then 1 else if j < i then mutualBraiding q i j else q i j := rfl

@[simp, grind =]
theorem upperNormalize_apply_of_lt [LinearOrder I] (q : Matrix I I M) {i j : I} (h : i < j) :
    upperNormalize q i j = 1 := by simp [upperNormalize_def, h]

@[simp, grind =] theorem upperNormalize_apply_self [LinearOrder I] (q : Matrix I I M) (i : I) :
    upperNormalize q i i = q i i := by simp [upperNormalize_def]

@[simp, grind =]
theorem upperNormalize_apply_of_gt [LinearOrder I] (q : Matrix I I M) {i j : I} (h : j < i) :
    upperNormalize q i j = mutualBraiding q i j := by simp [upperNormalize_def, asymm h, h]

/-- Every diagonal braiding matrix is twist equivalent to its `upperNormalize` representative. -/
theorem isTwistEquiv_upperNormalize [LinearOrder I] (q : Matrix I I M) :
    IsTwistEquiv (upperNormalize q) q := by
  refine ⟨fun i ↦ upperNormalize_apply_self q i, fun i j ↦ ?_⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [mutualBraiding_def, upperNormalize_apply_of_lt q hij, upperNormalize_apply_of_gt q hij,
      one_mul, mutualBraiding_symm]
  · rw [mutualBraiding_def, upperNormalize_apply_self, ← mutualBraiding_def]
  · rw [mutualBraiding_def, upperNormalize_apply_of_gt q hji, upperNormalize_apply_of_lt q hji,
      mul_one]

/-- Two diagonal braiding matrices over `[CommMonoid M]` on `[LinearOrder I]` are twist equivalent
if and only if their `upperNormalize` representatives coincide. -/
theorem isTwistEquiv_iff_upperNormalize_eq [LinearOrder I] {q q' : Matrix I I M} :
    IsTwistEquiv q q' ↔ upperNormalize q = upperNormalize q' := by
  refine ⟨fun h ↦ ?_, fun heq ↦ (isTwistEquiv_upperNormalize q).symm.trans
    (heq ▸ isTwistEquiv_upperNormalize q')⟩
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij]
  · simp [h.1 i]
  · simp [hji, h.2 i j]

/-- Any matrix `r` twist equivalent to `q` whose strictly upper-triangular entries equal `1`
coincides with `upperNormalize q`. -/
theorem eq_upperNormalize_of_isTwistEquiv [LinearOrder I] {r q : Matrix I I M}
    (hr : IsTwistEquiv r q) (hup : ∀ i j, i < j → r i j = 1) : r = upperNormalize q := by
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [hup i j hij, upperNormalize_apply_of_lt q hij]
  · rw [hr.1 i, upperNormalize_apply_self]
  · rw [upperNormalize_apply_of_gt q hji, ← hr.2 i j, mutualBraiding_def, hup j i hji, mul_one]

/-- Every twist equivalence class on a linearly ordered index set `I` over `[CommMonoid M]`
contains a unique upper-normalized representative with `1` above the diagonal. -/
theorem existsUnique_isTwistEquiv_upper_eq_one [LinearOrder I] (q : Matrix I I M) :
    ∃! r : Matrix I I M, IsTwistEquiv r q ∧ ∀ i j, i < j → r i j = 1 :=
  ⟨upperNormalize q,
    ⟨isTwistEquiv_upperNormalize q, fun _ _ hij ↦ upperNormalize_apply_of_lt q hij⟩,
    fun _ ⟨hr, hup⟩ ↦ eq_upperNormalize_of_isTwistEquiv hr hup⟩

end CommMonoidBraiding

section CommGroupBraiding

variable {I G : Type*} [CommGroup G]

/-- Entrywise inverse braiding matrix `(q i j)⁻¹` over a commutative group `G`. -/
def invBraiding (q : Matrix I I G) : Matrix I I G := Matrix.of fun i j ↦ (q i j)⁻¹

theorem invBraiding_def (q : Matrix I I G) : invBraiding q = Matrix.of fun i j ↦ (q i j)⁻¹ := rfl

@[simp, grind =]
theorem invBraiding_apply (q : Matrix I I G) (i j : I) : invBraiding q i j = (q i j)⁻¹ := rfl

@[simp] theorem invBraiding_invBraiding (q : Matrix I I G) : invBraiding (invBraiding q) = q := by
  ext i j; simp

@[simp, grind =] theorem mutualBraiding_invBraiding (q : Matrix I I G) (i j : I) :
    mutualBraiding (invBraiding q) i j = (mutualBraiding q i j)⁻¹ := by
  rw [mutualBraiding_def, invBraiding_apply, invBraiding_apply, mutualBraiding_def, mul_inv]

/-- Entrywise inversion preserves twist equivalence of diagonal braiding matrices. -/
theorem IsTwistEquiv.invBraiding {q q' : Matrix I I G} (h : IsTwistEquiv q q') :
    IsTwistEquiv (NicholsAlgebra.invBraiding q) (NicholsAlgebra.invBraiding q') :=
  ⟨fun i ↦ by simp [h.1 i], fun i j ↦ by simp [h.2 i j]⟩

/-- A matrix `τ : Matrix I I G` is an antisymmetric 2-cocycle twist when `τ i i = 1` for all `i`
and `τ i j * τ j i = 1` for all `i, j`. -/
def IsAntisymmTwist (τ : Matrix I I G) : Prop := (∀ i, τ i i = 1) ∧ ∀ i j, τ i j * τ j i = 1

theorem isAntisymmTwist_def (τ : Matrix I I G) :
    IsAntisymmTwist τ = ((∀ i, τ i i = 1) ∧ ∀ i j, τ i j * τ j i = 1) := rfl

@[simp, grind =] theorem isAntisymmTwist_iff {τ : Matrix I I G} :
    IsAntisymmTwist τ ↔ (∀ i, τ i i = 1) ∧ ∀ i j, τ i j * τ j i = 1 := Iff.rfl

/-- The constant-`1` matrix `Matrix.of (fun _ _ ↦ 1)` is an antisymmetric twist. -/
theorem isAntisymmTwist_one : IsAntisymmTwist (Matrix.of fun (_ _ : I) ↦ (1 : G)) :=
  ⟨fun _ ↦ rfl, fun _ _ ↦ mul_one 1⟩

/-- Entrywise product of two antisymmetric twists is an antisymmetric twist. -/
theorem IsAntisymmTwist.mul {τ₁ τ₂ : Matrix I I G}
    (h₁ : IsAntisymmTwist τ₁) (h₂ : IsAntisymmTwist τ₂) :
    IsAntisymmTwist (Matrix.of fun i j ↦ τ₁ i j * τ₂ i j) :=
  ⟨fun i ↦ by simp [h₁.1 i, h₂.1 i], fun i j ↦ by
    rw [Matrix.of_apply, Matrix.of_apply, mul_mul_mul_comm, h₁.2 i j, h₂.2 i j, mul_one]⟩

/-- Entrywise inverse of an antisymmetric twist is an antisymmetric twist. -/
theorem IsAntisymmTwist.invBraiding {τ : Matrix I I G} (h : IsAntisymmTwist τ) :
    IsAntisymmTwist (NicholsAlgebra.invBraiding τ) :=
  ⟨fun i ↦ by simp [h.1 i], fun i j ↦ by
    rw [invBraiding_apply, invBraiding_apply, ← mul_inv, h.2 i j, inv_one]⟩

/-- Entrywise twisting `(τ i j * q i j)` of a diagonal braiding matrix `q` by `τ`. -/
def twistBy (τ q : Matrix I I G) : Matrix I I G := Matrix.of fun i j ↦ τ i j * q i j

theorem twistBy_def (τ q : Matrix I I G) : twistBy τ q = Matrix.of fun i j ↦ τ i j * q i j := rfl

@[simp, grind =]
theorem twistBy_apply (τ q : Matrix I I G) (i j : I) : twistBy τ q i j = τ i j * q i j := rfl

@[simp]
theorem twistBy_one (q : Matrix I I G) : twistBy (Matrix.of fun (_ _ : I) ↦ (1 : G)) q = q := by
  ext i j; simp

/-- Associativity of entrywise twisting under entrywise cocycle multiplication. -/
theorem twistBy_mul (τ₁ τ₂ q : Matrix I I G) :
    twistBy (Matrix.of fun i j ↦ τ₁ i j * τ₂ i j) q = twistBy τ₁ (twistBy τ₂ q) := by
  ext i j; simp [mul_assoc]

/-- Twisting `q` by an antisymmetric twist `τ` produces a twist-equivalent braiding matrix. -/
theorem IsAntisymmTwist.isTwistEquiv_twistBy {τ : Matrix I I G}
    (hτ : IsAntisymmTwist τ) (q : Matrix I I G) : IsTwistEquiv (twistBy τ q) q :=
  ⟨fun i ↦ by simp [hτ.1 i], fun i j ↦ by
    rw [mutualBraiding_def, twistBy_apply, twistBy_apply, mul_mul_mul_comm, hτ.2 i j, one_mul,
      ← mutualBraiding_def]⟩

/-- Over any commutative group `G` and index type `I`, two diagonal braiding matrices `q` and `q'`
are twist equivalent if and only if there exists a unique antisymmetric 2-cocycle twist `τ` such
that `q' = twistBy τ q` (given entrywise by `τ i j = q' i j * (q i j)⁻¹`). -/
theorem isTwistEquiv_iff_existsUnique_isAntisymmTwist {q q' : Matrix I I G} :
    IsTwistEquiv q q' ↔ ∃! τ, IsAntisymmTwist τ ∧ q' = twistBy τ q := by
  refine ⟨fun h ↦ ?_, fun ⟨τ, ⟨hτ, hq⟩, _⟩ ↦ hq ▸ (hτ.isTwistEquiv_twistBy q).symm⟩
  refine ⟨Matrix.of fun i j ↦ q' i j * (q i j)⁻¹, ⟨⟨fun i ↦ ?_, fun i j ↦ ?_⟩, ?_⟩, ?_⟩
  · simp [(h.1 i).symm]
  · have hm : q' i j * q' j i = q i j * q j i := by
      simpa [mutualBraiding_def] using (h.2 i j).symm
    calc
      (q' i j * (q i j)⁻¹) * (q' j i * (q j i)⁻¹)
          = (q' i j * q' j i) * ((q i j)⁻¹ * (q j i)⁻¹) := mul_mul_mul_comm _ _ _ _
      _ = (q i j * q j i) * (q i j * q j i)⁻¹ := by rw [hm, mul_inv]
      _ = 1 := mul_inv_cancel _
  · ext i j; simp [inv_mul_cancel_right]
  · rintro τ' ⟨_, rfl⟩; ext i j; simp [mul_inv_cancel_right]

/-- Over any commutative group `G` and index type `I`, two diagonal braiding matrices `q` and `q'`
are twist equivalent if and only if `q' = twistBy τ q` for some antisymmetric twist `τ`. -/
theorem isTwistEquiv_iff_exists_isAntisymmTwist {q q' : Matrix I I G} :
    IsTwistEquiv q q' ↔ ∃ τ, IsAntisymmTwist τ ∧ q' = twistBy τ q :=
  ⟨fun h ↦ (isTwistEquiv_iff_existsUnique_isAntisymmTwist.mp h).exists,
    fun ⟨_, hτ, hq⟩ ↦ hq ▸ (hτ.isTwistEquiv_twistBy q).symm⟩

/-- Freeness of the entrywise twist action `τ ↦ twistBy τ q` over a commutative group `G`. -/
theorem twistBy_left_injective (q : Matrix I I G) :
    Function.Injective fun τ ↦ twistBy τ q := fun τ₁ τ₂ h ↦ by
  ext i j
  exact mul_right_cancel (congrFun (congrFun h i) j)

@[simp, grind =] theorem twistBy_inj_left {τ₁ τ₂ q : Matrix I I G} :
    twistBy τ₁ q = twistBy τ₂ q ↔ τ₁ = τ₂ :=
  (twistBy_left_injective q).eq_iff

/-- Explicit antisymmetric bicharacter twist `τ^{up}(q)` normalizing `q : Matrix I I G` onto
`upperNormalize q` on a linearly ordered index type `I`. -/
def upperTwist [LinearOrder I] (q : Matrix I I G) : Matrix I I G :=
  Matrix.of fun i j ↦ if i < j then (q i j)⁻¹ else if j < i then q j i else 1

theorem upperTwist_def [LinearOrder I] (q : Matrix I I G) :
    upperTwist q =
      Matrix.of fun i j ↦ if i < j then (q i j)⁻¹ else if j < i then q j i else 1 := rfl

@[simp, grind =] theorem upperTwist_apply_of_lt [LinearOrder I] (q : Matrix I I G) {i j : I}
    (h : i < j) : upperTwist q i j = (q i j)⁻¹ := by simp [upperTwist_def, h]

@[simp, grind =] theorem upperTwist_apply_self [LinearOrder I] (q : Matrix I I G) (i : I) :
    upperTwist q i i = 1 := by simp [upperTwist_def]

@[simp, grind =] theorem upperTwist_apply_of_gt [LinearOrder I] (q : Matrix I I G) {i j : I}
    (h : j < i) : upperTwist q i j = q j i := by simp [upperTwist_def, asymm h, h]

/-- `upperTwist q` is an antisymmetric bicharacter twist in `Matrix I I G`. -/
theorem isAntisymmTwist_upperTwist [LinearOrder I] (q : Matrix I I G) :
    IsAntisymmTwist (upperTwist q) := by
  refine ⟨fun i ↦ upperTwist_apply_self q i, fun i j ↦ ?_⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [upperTwist_apply_of_lt q hij, upperTwist_apply_of_gt q hij, inv_mul_cancel]
  · rw [upperTwist_apply_self, mul_one]
  · rw [upperTwist_apply_of_gt q hji, upperTwist_apply_of_lt q hji, mul_inv_cancel]

/-- Twisting `q` by `upperTwist q` yields `upperNormalize q`. -/
@[simp, grind =] theorem twistBy_upperTwist [LinearOrder I] (q : Matrix I I G) :
    twistBy (upperTwist q) q = upperNormalize q := by
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij]
  · simp
  · simp [hji, mutualBraiding_def, mul_comm]

end CommGroupBraiding

section ValMatrixAndWitnesses

variable {I R : Type*} [CommSemiring R]

/-- Entrywise coercion of a matrix of units `Matrix I I Rˣ` to `Matrix I I R`. -/
def valMatrix (q : Matrix I I Rˣ) : Matrix I I R := Matrix.of fun i j ↦ (q i j : R)

theorem valMatrix_def (q : Matrix I I Rˣ) : valMatrix q = Matrix.of fun i j ↦ (q i j : R) := rfl

@[simp, grind =]
theorem valMatrix_apply (q : Matrix I I Rˣ) (i j : I) : valMatrix q i j = (q i j : R) := rfl

@[simp, grind =] theorem mutualBraiding_valMatrix (q : Matrix I I Rˣ) (i j : I) :
    mutualBraiding (valMatrix q) i j = ((mutualBraiding q i j : Rˣ) : R) := by
  simp [mutualBraiding_def]

/-- Non-symmetric `2 × 2` diagonal braiding matrix `[[-1, 2], [3, 5]]` over `ℚˣ` with mutual
braiding `m_{0,1} = 6 ≠ 1`. -/
def sampleBraidingLeft : Matrix (Fin 2) (Fin 2) ℚˣ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => -1 | 0, 1 => Units.mk0 2 (by decide)
    | 1, 0 => Units.mk0 3 (by decide) | 1, 1 => Units.mk0 5 (by decide)

/-- Twist-equivalent partner `[[-1, 6], [1, 5]]` of `sampleBraidingLeft` over `ℚˣ`. -/
def sampleBraidingRight : Matrix (Fin 2) (Fin 2) ℚˣ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => -1 | 0, 1 => Units.mk0 6 (by decide)
    | 1, 0 => 1 | 1, 1 => Units.mk0 5 (by decide)

/-- Decoupled `2 × 2` diagonal braiding matrix `[[-1, 1], [1, 5]]` over `ℚˣ`. -/
def sampleDecoupledBraiding : Matrix (Fin 2) (Fin 2) ℚˣ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => -1 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => Units.mk0 5 (by decide)

/-- Nontrivial antisymmetric twist `[[1, 3], [1/3, 1]]` on `Fin 2` over `ℚˣ`. -/
def sampleAntisymmTwist : Matrix (Fin 2) (Fin 2) ℚˣ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => 1 | 0, 1 => Units.mk0 3 (by decide)
    | 1, 0 => (Units.mk0 3 (by decide))⁻¹ | 1, 1 => 1

/-- Non-vacuity witness: `sampleBraidingLeft` (`[[-1, 2], [3, 5]]`) and `sampleBraidingRight`
(`[[-1, 6], [1, 5]]`) are distinct yet twist equivalent via `sampleAntisymmTwist`. -/
theorem sampleBraidingLeft_ne_and_isTwistEquiv :
    sampleBraidingLeft ≠ sampleBraidingRight ∧
      sampleBraidingRight = twistBy sampleAntisymmTwist sampleBraidingLeft ∧
      IsTwistEquiv sampleBraidingLeft sampleBraidingRight := by
  refine ⟨fun h ↦ ?_, ?_, ⟨fun i ↦ ?_, fun i j ↦ ?_⟩⟩
  · have h01 := congrArg Units.val (congrFun (congrFun h 0) 1)
    norm_num [sampleBraidingLeft, sampleBraidingRight] at h01
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [sampleBraidingLeft, sampleBraidingRight, sampleAntisymmTwist]
  · fin_cases i <;> rfl
  · fin_cases i <;> fin_cases j <;> ext <;>
      norm_num [mutualBraiding_def, sampleBraidingLeft, sampleBraidingRight]

/-- Non-tautology witness: `sampleBraidingLeft` and `sampleDecoupledBraiding` are not twist
equivalent on `Matrix (Fin 2) (Fin 2) ℚˣ`. -/
theorem not_isTwistEquiv_sampleBraidingLeft_decoupled :
    ¬ IsTwistEquiv sampleBraidingLeft sampleDecoupledBraiding := by
  intro h
  have h01 := congrArg Units.val (h.2 0 1)
  norm_num [mutualBraiding_def, sampleBraidingLeft, sampleDecoupledBraiding] at h01

/-- Non-vacuity witness: `sampleAntisymmTwist` is an antisymmetric twist on `Fin 2`, whereas
`sampleBraidingLeft` is not. -/
theorem isAntisymmTwist_sample_and_not_sampleBraidingLeft :
    IsAntisymmTwist sampleAntisymmTwist ∧ ¬ IsAntisymmTwist sampleBraidingLeft := by
  refine ⟨⟨fun i ↦ ?_, fun i j ↦ ?_⟩, fun h ↦ ?_⟩
  · fin_cases i <;> rfl
  · fin_cases i <;> fin_cases j <;> ext <;> simp [sampleAntisymmTwist]
  · have h00 := congrArg Units.val (h.1 0)
    norm_num [sampleBraidingLeft] at h00

/-- Non-vacuity witness for `diagramGraph`: `sampleBraidingLeft` has a connected generalized
Dynkin graph on `Fin 2`, whereas `sampleDecoupledBraiding` has a disconnected graph. -/
theorem connected_diagramGraph_sample_and_not_connected_decoupled :
    (diagramGraph sampleBraidingLeft).Connected ∧
      ¬ (diagramGraph sampleDecoupledBraiding).Connected := by
  refine ⟨(diagramGraph sampleBraidingLeft).connected_iff_exists_forall_reachable.mpr
    ⟨0, fun j ↦ ?_⟩, fun hconn ↦ ?_⟩
  · fin_cases j
    · exact SimpleGraph.Reachable.refl 0
    · refine SimpleGraph.Adj.reachable ⟨by decide, fun hm ↦ ?_⟩
      have h01 := congrArg Units.val hm
      norm_num [mutualBraiding_def, sampleBraidingLeft] at h01
  · obtain ⟨w⟩ := hconn.preconnected 0 1
    cases w with
    | @cons _ u _ hadj _ =>
      rcases hadj with ⟨hne, hm⟩
      fin_cases u
      · exact hne rfl
      · exact hm (by ext; simp [mutualBraiding_def, sampleDecoupledBraiding])

end ValMatrixAndWitnesses

/-! ### 2. Row and column braiding automorphisms on `FreeAlgebra R I` -/

section BraidingAutomorphisms

variable {I R : Type*} [CommSemiring R]

/-- The row braiding endomorphism `σ_i` on `FreeAlgebra R I` scaling each generator
`FreeAlgebra.ι R a` by `q i a`. -/
def rowTwist (q : Matrix I I R) (i : I) : FreeAlgebra R I →ₐ[R] FreeAlgebra R I :=
  FreeAlgebra.lift R fun a ↦ q i a • FreeAlgebra.ι R a

theorem rowTwist_def (q : Matrix I I R) (i : I) :
    rowTwist q i = FreeAlgebra.lift R fun a ↦ q i a • FreeAlgebra.ι R a := rfl

/-- The column braiding endomorphism `τ_k` on `FreeAlgebra R I` scaling each generator
`FreeAlgebra.ι R a` by `q a k`. -/
def colTwist (q : Matrix I I R) (k : I) : FreeAlgebra R I →ₐ[R] FreeAlgebra R I :=
  FreeAlgebra.lift R fun a ↦ q a k • FreeAlgebra.ι R a

theorem colTwist_def (q : Matrix I I R) (k : I) :
    colTwist q k = FreeAlgebra.lift R fun a ↦ q a k • FreeAlgebra.ι R a := rfl

@[simp, grind =] theorem rowTwist_ι (q : Matrix I I R) (i a : I) :
    rowTwist q i (FreeAlgebra.ι R a) = q i a • FreeAlgebra.ι R a := FreeAlgebra.lift_ι_apply _ a

@[simp, grind =] theorem colTwist_ι (q : Matrix I I R) (k a : I) :
    colTwist q k (FreeAlgebra.ι R a) = q a k • FreeAlgebra.ι R a := FreeAlgebra.lift_ι_apply _ a

/-- `rowTwist` equals `colTwist` of the transposed braiding matrix. -/
theorem rowTwist_eq_colTwist_transpose (q : Matrix I I R) (i : I) :
    rowTwist q i = colTwist qᵀ i := by ext a; simp

/-- `colTwist` equals `rowTwist` of the transposed braiding matrix. -/
theorem colTwist_eq_rowTwist_transpose (q : Matrix I I R) (k : I) :
    colTwist q k = rowTwist qᵀ k := by ext a; simp

/-- Row braiding endomorphisms commute pairwise. -/
theorem rowTwist_comm (q : Matrix I I R) (i j : I) (u : FreeAlgebra R I) :
    rowTwist q i (rowTwist q j u) = rowTwist q j (rowTwist q i u) := by
  refine AlgHom.congr_fun (φ₁ := (rowTwist q i).comp (rowTwist q j))
    (φ₂ := (rowTwist q j).comp (rowTwist q i)) ?_ u
  ext a; simp [smul_smul, mul_comm]

/-- Column braiding endomorphisms commute pairwise. -/
theorem colTwist_comm (q : Matrix I I R) (j k : I) (u : FreeAlgebra R I) :
    colTwist q j (colTwist q k u) = colTwist q k (colTwist q j u) := by
  simp only [colTwist_eq_rowTwist_transpose]; exact rowTwist_comm qᵀ j k u

/-- Every row braiding endomorphism commutes with every column braiding endomorphism. -/
theorem rowTwist_colTwist_comm (q : Matrix I I R) (i k : I) (u : FreeAlgebra R I) :
    rowTwist q i (colTwist q k u) = colTwist q k (rowTwist q i u) := by
  refine AlgHom.congr_fun (φ₁ := (rowTwist q i).comp (colTwist q k))
    (φ₂ := (colTwist q k).comp (rowTwist q i)) ?_ u
  ext a; simp [smul_smul, mul_comm]

@[simp, grind =] theorem rowTwist_ι_pow (q : Matrix I I R) (i a : I) (n : ℕ) :
    rowTwist q i (FreeAlgebra.ι R a ^ n) = (q i a ^ n) • (FreeAlgebra.ι R a ^ n) := by
  rw [map_pow, rowTwist_ι, smul_pow]

@[simp, grind =] theorem colTwist_ι_pow (q : Matrix I I R) (k a : I) (n : ℕ) :
    colTwist q k (FreeAlgebra.ι R a ^ n) = (q a k ^ n) • (FreeAlgebra.ι R a ^ n) := by
  rw [map_pow, colTwist_ι, smul_pow]

@[simp, grind =] theorem rowTwist_list_prod_map_ι (q : Matrix I I R) (i : I) (l : List I) :
    rowTwist q i (l.map (FreeAlgebra.ι R)).prod =
      (l.map (q i ·)).prod • (l.map (FreeAlgebra.ι R)).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, rowTwist_ι, ih]
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]

@[simp, grind =] theorem colTwist_list_prod_map_ι (q : Matrix I I R) (k : I) (l : List I) :
    colTwist q k (l.map (FreeAlgebra.ι R)).prod =
      (l.map (q · k)).prod • (l.map (FreeAlgebra.ι R)).prod := by
  rw [colTwist_eq_rowTwist_transpose, rowTwist_list_prod_map_ι]; rfl

@[simp, grind =]
theorem coeff_rowTwist (q : Matrix I I R) (i : I) (w : FreeMonoid I) (u : FreeAlgebra R I) :
    FreeAlgebra.coeff w (rowTwist q i u) =
      (w.toList.map (q i ·)).prod * FreeAlgebra.coeff w u := by
  classical
  refine LinearMap.congr_fun
    (f := (FreeAlgebra.coeff w).comp (rowTwist q i).toLinearMap)
    (g := (w.toList.map (q i ·)).prod • FreeAlgebra.coeff w)
    ((FreeAlgebra.basisFreeMonoid R I).ext fun v ↦ ?_) u
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, TauCeti.basisFreeMonoid_apply,
    rowTwist_list_prod_map_ι, map_smul, FreeAlgebra.coeff_list_prod_map_ι, LinearMap.smul_apply,
    smul_eq_mul]
  split_ifs with hv
  · rw [hv]
  · simp

@[simp, grind =]
theorem coeff_colTwist (q : Matrix I I R) (k : I) (w : FreeMonoid I) (u : FreeAlgebra R I) :
    FreeAlgebra.coeff w (colTwist q k u) =
      (w.toList.map (q · k)).prod * FreeAlgebra.coeff w u := by
  rw [colTwist_eq_rowTwist_transpose, coeff_rowTwist]; rfl

/-- `rowTwist` preserves the augmentation counit `FreeAlgebra.algebraMapInv`. -/
@[grind =] theorem algebraMapInv_rowTwist (q : Matrix I I R) (i : I) (u : FreeAlgebra R I) :
    FreeAlgebra.algebraMapInv (rowTwist q i u) = FreeAlgebra.algebraMapInv u := by simp

/-- `colTwist` preserves the augmentation counit `FreeAlgebra.algebraMapInv`. -/
@[grind =] theorem algebraMapInv_colTwist (q : Matrix I I R) (k : I) (u : FreeAlgebra R I) :
    FreeAlgebra.algebraMapInv (colTwist q k u) = FreeAlgebra.algebraMapInv u := by simp

/-- `rowTwist` preserves every homogeneous component `FreeAlgebra.homogeneousSubmodule R I n`. -/
theorem rowTwist_mem_homogeneousSubmodule (q : Matrix I I R) (i : I) {n : ℕ}
    {u : FreeAlgebra R I} (hu : u ∈ FreeAlgebra.homogeneousSubmodule R I n) :
    rowTwist q i u ∈ FreeAlgebra.homogeneousSubmodule R I n := by
  rw [FreeAlgebra.mem_homogeneousSubmodule_iff_coeff] at hu ⊢
  intro w hw; rw [coeff_rowTwist, hu w hw, mul_zero]

/-- `colTwist` preserves every homogeneous component `FreeAlgebra.homogeneousSubmodule R I n`. -/
theorem colTwist_mem_homogeneousSubmodule (q : Matrix I I R) (k : I) {n : ℕ}
    {u : FreeAlgebra R I} (hu : u ∈ FreeAlgebra.homogeneousSubmodule R I n) :
    colTwist q k u ∈ FreeAlgebra.homogeneousSubmodule R I n := by
  rw [colTwist_eq_rowTwist_transpose]; exact rowTwist_mem_homogeneousSubmodule qᵀ k hu

@[simp, grind =]
theorem homogeneousProj_rowTwist (q : Matrix I I R) (i : I) (n : ℕ) (u : FreeAlgebra R I) :
    FreeAlgebra.homogeneousProj R I n (rowTwist q i u) =
      rowTwist q i (FreeAlgebra.homogeneousProj R I n u) := by
  apply FreeAlgebra.ext_coeff fun w ↦ ?_
  rw [FreeAlgebra.coeff_homogeneousProj, coeff_rowTwist, coeff_rowTwist,
    FreeAlgebra.coeff_homogeneousProj]
  split_ifs <;> simp

@[simp, grind =]
theorem homogeneousProj_colTwist (q : Matrix I I R) (k : I) (n : ℕ) (u : FreeAlgebra R I) :
    FreeAlgebra.homogeneousProj R I n (colTwist q k u) =
      colTwist q k (FreeAlgebra.homogeneousProj R I n u) := by
  rw [colTwist_eq_rowTwist_transpose, homogeneousProj_rowTwist]

/-- Bundled `R`-algebra automorphism `σ_i` on `FreeAlgebra R I` for `q : Matrix I I Rˣ`. -/
def rowTwistEquiv (q : Matrix I I Rˣ) (i : I) : FreeAlgebra R I ≃ₐ[R] FreeAlgebra R I :=
  AlgEquiv.ofAlgHom (rowTwist (valMatrix q) i) (rowTwist (valMatrix (invBraiding q)) i)
    (by ext a; simp [smul_smul]) (by ext a; simp [smul_smul])

theorem rowTwistEquiv_def (q : Matrix I I Rˣ) (i : I) :
    rowTwistEquiv q i =
      AlgEquiv.ofAlgHom (rowTwist (valMatrix q) i) (rowTwist (valMatrix (invBraiding q)) i)
        (by ext a; simp [smul_smul]) (by ext a; simp [smul_smul]) := rfl

@[simp, grind =] theorem rowTwistEquiv_apply (q : Matrix I I Rˣ) (i : I) (u : FreeAlgebra R I) :
    rowTwistEquiv q i u = rowTwist (valMatrix q) i u := rfl

@[simp, grind =]
theorem rowTwistEquiv_symm_apply (q : Matrix I I Rˣ) (i : I) (u : FreeAlgebra R I) :
    (rowTwistEquiv q i).symm u = rowTwist (valMatrix (invBraiding q)) i u := rfl

/-- Bundled `R`-algebra automorphism `τ_k` on `FreeAlgebra R I` for `q : Matrix I I Rˣ`. -/
def colTwistEquiv (q : Matrix I I Rˣ) (k : I) : FreeAlgebra R I ≃ₐ[R] FreeAlgebra R I :=
  AlgEquiv.ofAlgHom (colTwist (valMatrix q) k) (colTwist (valMatrix (invBraiding q)) k)
    (by ext a; simp [smul_smul]) (by ext a; simp [smul_smul])

theorem colTwistEquiv_def (q : Matrix I I Rˣ) (k : I) :
    colTwistEquiv q k =
      AlgEquiv.ofAlgHom (colTwist (valMatrix q) k) (colTwist (valMatrix (invBraiding q)) k)
        (by ext a; simp [smul_smul]) (by ext a; simp [smul_smul]) := rfl

@[simp, grind =] theorem colTwistEquiv_apply (q : Matrix I I Rˣ) (k : I) (u : FreeAlgebra R I) :
    colTwistEquiv q k u = colTwist (valMatrix q) k u := rfl

@[simp, grind =]
theorem colTwistEquiv_symm_apply (q : Matrix I I Rˣ) (k : I) (u : FreeAlgebra R I) :
    (colTwistEquiv q k).symm u = colTwist (valMatrix (invBraiding q)) k u := rfl

end BraidingAutomorphisms

/-! ### 3. Left braided skew derivations -/

section SkewDerivations

variable {I R : Type*} [CommSemiring R]

/-- Upper-triangular `2 × 2` matrix algebra lift encoding the `k`-th left braided skew derivation
together with `colTwist q k` and the identity on the diagonal. -/
@[no_expose] noncomputable def skewDerivLift (q : Matrix I I R) (k : I) :
    FreeAlgebra R I →ₐ[R] Matrix (Fin 2) (Fin 2) (FreeAlgebra R I) := by
  classical
  exact FreeAlgebra.lift R fun a ↦
    Matrix.of fun r s : Fin 2 ↦
      match r, s with
      | 0, 0 => colTwist q k (FreeAlgebra.ι R a) | 0, 1 => if a = k then 1 else 0
      | 1, 0 => 0 | 1, 1 => FreeAlgebra.ι R a

/-- The `k`-th left braided skew derivation `∂_k` on `FreeAlgebra R I` associated to a diagonal
braiding matrix `q : Matrix I I R`, constructed via the upper-triangular `2 × 2` matrix lift. -/
@[no_expose] noncomputable def skewDeriv (q : Matrix I I R) (k : I) :
    FreeAlgebra R I →ₗ[R] FreeAlgebra R I where
  toFun u := skewDerivLift q k u 0 1
  map_add' u v := by simp
  map_smul' r u := by simp

private theorem skewDeriv_apply_eq_lift (q : Matrix I I R) (k : I) (u : FreeAlgebra R I) :
    skewDeriv q k u = skewDerivLift q k u 0 1 := rfl

private theorem skewDerivLift_entries (q : Matrix I I R) (k : I) (u : FreeAlgebra R I) :
    skewDerivLift q k u 0 0 = colTwist q k u ∧
      skewDerivLift q k u 1 0 = 0 ∧ skewDerivLift q k u 1 1 = u := by
  induction u using FreeAlgebra.induction with
  | grade0 r => simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal]
  | grade1 a => classical simp [skewDerivLift]
  | mul u v ihu ihv =>
    rcases ihu with ⟨hu00, hu10, hu11⟩; rcases ihv with ⟨hv00, hv10, hv11⟩
    simp only [map_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact ⟨by rw [hu00, hv00, hv10, mul_zero, add_zero],
      by rw [hu10, zero_mul, hv10, mul_zero, add_zero],
      by rw [hu10, zero_mul, hu11, hv11, zero_add]⟩
  | add u v ihu ihv =>
    rcases ihu with ⟨hu00, hu10, hu11⟩; rcases ihv with ⟨hv00, hv10, hv11⟩
    simp [map_add, hu00, hu10, hu11, hv00, hv10, hv11]

@[simp, grind =] theorem skewDeriv_algebraMap (q : Matrix I I R) (k : I) (r : R) :
    skewDeriv q k (algebraMap R (FreeAlgebra R I) r) = 0 := by
  rw [skewDeriv_apply_eq_lift, AlgHom.commutes]
  simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal]

@[simp, grind =] theorem skewDeriv_one (q : Matrix I I R) (k : I) : skewDeriv q k 1 = 0 := by
  simpa using skewDeriv_algebraMap q k 1

@[simp, grind =]
theorem skewDeriv_ι_self (q : Matrix I I R) (k : I) : skewDeriv q k (FreeAlgebra.ι R k) = 1 := by
  classical simp [skewDeriv_apply_eq_lift, skewDerivLift]

/-- `skewDeriv q k` vanishes on every generator `FreeAlgebra.ι R a` with `a ≠ k`. -/
theorem skewDeriv_ι_of_ne (q : Matrix I I R) {k a : I} (h : a ≠ k) :
    skewDeriv q k (FreeAlgebra.ι R a) = 0 := by
  classical simp [skewDeriv_apply_eq_lift, skewDerivLift, h]

/-- Braided Leibniz product rule for `skewDeriv q k`. -/
theorem skewDeriv_mul (q : Matrix I I R) (k : I) (u v : FreeAlgebra R I) :
    skewDeriv q k (u * v) = skewDeriv q k u * v + colTwist q k u * skewDeriv q k v := by
  rcases skewDerivLift_entries q k u with ⟨hu00, _, _⟩
  rcases skewDerivLift_entries q k v with ⟨_, _, hv11⟩
  rw [skewDeriv_apply_eq_lift, skewDeriv_apply_eq_lift, skewDeriv_apply_eq_lift,
    map_mul, Matrix.mul_apply, Fin.sum_univ_two, hu00, hv11, add_comm]

/-- Uniqueness of the `k`-th left braided skew derivation on `FreeAlgebra R I`. -/
theorem skewDeriv_unique (q : Matrix I I R) (k : I)
    (D : FreeAlgebra R I →ₗ[R] FreeAlgebra R I) (hone : D 1 = 0)
    (hself : D (FreeAlgebra.ι R k) = 1) (hne : ∀ a : I, a ≠ k → D (FreeAlgebra.ι R a) = 0)
    (hmul : ∀ u v : FreeAlgebra R I, D (u * v) = D u * v + colTwist q k u * D v) :
    D = skewDeriv q k := by
  ext u
  induction u using FreeAlgebra.induction with
  | grade0 r => rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, hone, skewDeriv_one]
  | grade1 a =>
    classical
    by_cases hak : a = k
    · subst hak; rw [hself, skewDeriv_ι_self]
    · rw [hne a hak, skewDeriv_ι_of_ne q hak]
  | mul u v ihu ihv => rw [hmul, skewDeriv_mul, ihu, ihv]
  | add u v ihu ihv => rw [map_add, map_add, ihu, ihv]

/-- Explicit word-deletion formula for `skewDeriv q k` on an ordered generator product
`(l.map (FreeAlgebra.ι R)).prod`, summing over positions `r` with `l[r] = k` weighted by the prefix
braiding product `∏_{s < r} q_{l_s, k}`. -/
theorem skewDeriv_list_prod_map_ι [DecidableEq I] (q : Matrix I I R) (k : I) (l : List I) :
    skewDeriv q k (l.map (FreeAlgebra.ι R)).prod =
      ∑ r : Fin l.length,
        if l[r] = k then
          ((l.take r).map (q · k)).prod •
            (((l.take r).map (FreeAlgebra.ι R)).prod *
              ((l.drop (r + 1)).map (FreeAlgebra.ι R)).prod)
        else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, skewDeriv_mul, colTwist_ι, ih,
      Algebra.smul_mul_assoc, List.length_cons]
    rw [Fin.sum_univ_succ, Finset.mul_sum, Finset.smul_sum]
    congr 1
    · by_cases hak : a = k
      · subst hak; simp
      · simp [hak, skewDeriv_ι_of_ne q hak]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hget : (a :: l)[r.succ] = l[r] := rfl
      simp only [hget, Fin.val_succ, List.take_succ_cons, List.drop_succ_cons, List.map_cons,
        List.prod_cons]
      split_ifs
      · rw [Algebra.mul_smul_comm, mul_assoc, smul_smul]
      · simp

/-- Explicit word-deletion formula for `skewDeriv q k` on a word-basis vector
`FreeAlgebra.basisFreeMonoid R I w`. -/
theorem skewDeriv_basisFreeMonoid [DecidableEq I] (q : Matrix I I R) (k : I) (w : FreeMonoid I) :
    skewDeriv q k (FreeAlgebra.basisFreeMonoid R I w) =
      ∑ r : Fin w.toList.length,
        if w.toList[r] = k then
          ((w.toList.take r).map (q · k)).prod •
            FreeAlgebra.basisFreeMonoid R I
              (FreeMonoid.ofList (w.toList.take r ++ w.toList.drop (r + 1)))
        else 0 := by
  simp only [TauCeti.basisFreeMonoid_apply, skewDeriv_list_prod_map_ι, List.map_append,
    List.prod_append]

/-- Commutation relation `∂_k(σ_i(u)) = q_{i,k} σ_i(∂_k(u))` between `skewDeriv` and `rowTwist`. -/
theorem skewDeriv_rowTwist (q : Matrix I I R) (k i : I) (u : FreeAlgebra R I) :
    skewDeriv q k (rowTwist q i u) = q i k • rowTwist q i (skewDeriv q k u) := by
  induction u using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 a =>
    classical rw [rowTwist_ι, map_smul]
    by_cases hak : a = k
    · subst hak; simp
    · simp [skewDeriv_ι_of_ne q hak]
  | mul u v ihu ihv =>
    rw [map_mul, skewDeriv_mul, ihu, ihv, skewDeriv_mul, map_add, map_mul, map_mul,
      rowTwist_colTwist_comm, smul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
  | add u v ihu ihv => rw [map_add, map_add, ihu, ihv, map_add, map_add, smul_add]

/-- Commutation relation `∂_k(τ_i(u)) = q_{k,i} τ_i(∂_k(u))` between `skewDeriv` and `colTwist`. -/
theorem skewDeriv_colTwist (q : Matrix I I R) (k i : I) (u : FreeAlgebra R I) :
    skewDeriv q k (colTwist q i u) = q k i • colTwist q i (skewDeriv q k u) := by
  induction u using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 a =>
    classical rw [colTwist_ι, map_smul]
    by_cases hak : a = k
    · subst hak; simp
    · simp [skewDeriv_ι_of_ne q hak]
  | mul u v ihu ihv =>
    rw [map_mul, skewDeriv_mul, ihu, ihv, skewDeriv_mul, map_add, map_mul, map_mul,
      colTwist_comm, smul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
  | add u v ihu ihv => rw [map_add, map_add, ihu, ihv, map_add, map_add, smul_add]

/-- `skewDeriv q k` vanishes on the degree-`0` homogeneous component of `FreeAlgebra R I`. -/
theorem skewDeriv_eq_zero_of_mem_homogeneousSubmodule_zero (q : Matrix I I R) (k : I)
    {u : FreeAlgebra R I} (hu : u ∈ FreeAlgebra.homogeneousSubmodule R I 0) :
    skewDeriv q k u = 0 := by
  rw [FreeAlgebra.homogeneousSubmodule_zero, Submodule.mem_one] at hu
  obtain ⟨r, rfl⟩ := hu; exact skewDeriv_algebraMap q k r

/-- `skewDeriv q k` maps `homogeneousSubmodule R I (n + 1)` into `homogeneousSubmodule R I n`. -/
theorem skewDeriv_mem_homogeneousSubmodule (q : Matrix I I R) (k : I) {n : ℕ}
    {u : FreeAlgebra R I} (hu : u ∈ FreeAlgebra.homogeneousSubmodule R I (n + 1)) :
    skewDeriv q k u ∈ FreeAlgebra.homogeneousSubmodule R I n := by
  classical
  rw [FreeAlgebra.homogeneousSubmodule_eq_span_basisFreeMonoid] at hu
  refine Submodule.span_induction (p := fun x _ ↦
      skewDeriv q k x ∈ FreeAlgebra.homogeneousSubmodule R I n) ?_ (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
      (fun r _ _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ r hx) hu
  rintro _ ⟨w, hw, rfl⟩
  rw [skewDeriv_basisFreeMonoid]
  refine sum_mem fun r _ ↦ ?_
  split_ifs
  · refine Submodule.smul_mem _ _ (FreeAlgebra.basisFreeMonoid_mem_homogeneousSubmodule R I ?_)
    simp only [List.length_append, List.length_take, List.length_drop]
    omega
  · exact zero_mem _

/-- `skewDeriv q k` shifts `FreeAlgebra.homogeneousProj` down by `1` in degree. -/
@[simp, grind =]
theorem homogeneousProj_skewDeriv (q : Matrix I I R) (k : I) (n : ℕ) (u : FreeAlgebra R I) :
    FreeAlgebra.homogeneousProj R I n (skewDeriv q k u) =
      skewDeriv q k (FreeAlgebra.homogeneousProj R I (n + 1) u) := by
  refine LinearMap.congr_fun
    (f := (FreeAlgebra.homogeneousProj R I n).comp (skewDeriv q k))
    (g := (skewDeriv q k).comp (FreeAlgebra.homogeneousProj R I (n + 1)))
    ((FreeAlgebra.basisFreeMonoid R I).ext fun w ↦ ?_) u
  simp only [LinearMap.comp_apply, FreeAlgebra.homogeneousProj_basisFreeMonoid]
  rcases hw_len : w.toList.length with _ | m
  · simp [TauCeti.basisFreeMonoid_apply, List.length_eq_zero_iff.mp hw_len]
  · have hdm : skewDeriv q k (FreeAlgebra.basisFreeMonoid R I w) ∈
        FreeAlgebra.homogeneousSubmodule R I m :=
      skewDeriv_mem_homogeneousSubmodule q k
        (FreeAlgebra.basisFreeMonoid_mem_homogeneousSubmodule R I hw_len)
    by_cases hmn : m = n
    · subst hmn; simp only [↓reduceIte]
      rw [FreeAlgebra.homogeneousProj_def, GradedAlgebra.proj_apply]
      exact DirectSum.decompose_of_mem_same (FreeAlgebra.homogeneousSubmodule R I) hdm
    · simp only [show m + 1 ≠ n + 1 from fun h ↦ hmn (Nat.succ.inj h), ↓reduceIte, map_zero]
      rw [FreeAlgebra.homogeneousProj_def, GradedAlgebra.proj_apply]
      exact DirectSum.decompose_of_mem_ne (FreeAlgebra.homogeneousSubmodule R I) hdm hmn

/-- Successor pure-power evaluation `∂_i(x_i^{n + 1}) = [n + 1]_{q_{i,i}} • x_i^n`. -/
@[simp, grind =] theorem skewDeriv_ι_pow_self_succ (q : Matrix I I R) (i : I) (n : ℕ) :
    skewDeriv q i (FreeAlgebra.ι R i ^ (n + 1)) =
      QAnalogue.qInt (q i i) (n + 1) • (FreeAlgebra.ι R i ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (FreeAlgebra.ι R i) (n + 1), skewDeriv_mul, ih, skewDeriv_ι_self, mul_one,
      colTwist_ι_pow, Algebra.smul_mul_assoc, ← pow_succ, ← add_smul, ← QAnalogue.qInt_succ]

/-- General pure-power evaluation `∂_i(x_i^n) = [n]_{q_{i,i}} • x_i^{n - 1}` for all `n : ℕ`. -/
theorem skewDeriv_ι_pow_self (q : Matrix I I R) (i : I) (n : ℕ) :
    skewDeriv q i (FreeAlgebra.ι R i ^ n) =
      QAnalogue.qInt (q i i) n • (FreeAlgebra.ι R i ^ (n - 1)) := by
  cases n with
  | zero => simp
  | succ n => exact skewDeriv_ι_pow_self_succ q i n

/-- `skewDeriv q k` vanishes on pure powers `FreeAlgebra.ι R i ^ n` whenever `i ≠ k`. -/
theorem skewDeriv_ι_pow_of_ne (q : Matrix I I R) {k i : I} (h : i ≠ k) (n : ℕ) :
    skewDeriv q k (FreeAlgebra.ι R i ^ n) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, skewDeriv_mul, ih, skewDeriv_ι_of_ne q h, zero_mul, mul_zero, add_zero]

/-- Iterated word skew derivation `∂_w` on `FreeAlgebra R I` for `w = [k_1, …, k_m]`, defined
covariantly as `∂_{k_1} ∘ ⋯ ∘ ∂_{k_m}`:
`iteratedSkewDeriv q (k :: w) u = skewDeriv q k (iteratedSkewDeriv q w u)`. -/
noncomputable def iteratedSkewDeriv (q : Matrix I I R) :
    List I → (FreeAlgebra R I →ₗ[R] FreeAlgebra R I)
  | [] => LinearMap.id
  | k :: w => (skewDeriv q k).comp (iteratedSkewDeriv q w)

theorem iteratedSkewDeriv_def (q : Matrix I I R) (w : List I) :
    iteratedSkewDeriv q w =
      match w with
      | [] => LinearMap.id
      | k :: rest => (skewDeriv q k).comp (iteratedSkewDeriv q rest) := by cases w <;> rfl

@[simp, grind =]
theorem iteratedSkewDeriv_nil (q : Matrix I I R) : iteratedSkewDeriv q [] = LinearMap.id := rfl

@[simp, grind =] theorem iteratedSkewDeriv_cons (q : Matrix I I R) (k : I) (w : List I) :
    iteratedSkewDeriv q (k :: w) = (skewDeriv q k).comp (iteratedSkewDeriv q w) := rfl

@[simp, grind =] theorem iteratedSkewDeriv_cons_apply (q : Matrix I I R) (k : I) (w : List I)
    (u : FreeAlgebra R I) :
    iteratedSkewDeriv q (k :: w) u = skewDeriv q k (iteratedSkewDeriv q w u) := rfl

/-- Covariant functoriality of `iteratedSkewDeriv` under word concatenation `v ++ w`:
`∂_{v ++ w} = ∂_v ∘ ∂_w`. -/
theorem iteratedSkewDeriv_append (q : Matrix I I R) (v w : List I) :
    iteratedSkewDeriv q (v ++ w) = (iteratedSkewDeriv q v).comp (iteratedSkewDeriv q w) := by
  induction v with
  | nil => ext u; simp
  | cons k v ih => ext u; simp [ih]

@[simp, grind =] theorem iteratedSkewDeriv_concat_apply (q : Matrix I I R) (w : List I) (k : I)
    (u : FreeAlgebra R I) :
    iteratedSkewDeriv q (w ++ [k]) u = iteratedSkewDeriv q w (skewDeriv q k u) := by
  rw [iteratedSkewDeriv_append]; rfl

/-- Eigen-commutation of `iteratedSkewDeriv q w` with `rowTwist q i`. -/
theorem iteratedSkewDeriv_rowTwist (q : Matrix I I R) (w : List I) (i : I)
    (u : FreeAlgebra R I) :
    iteratedSkewDeriv q w (rowTwist q i u) =
      (w.map (q i ·)).prod • rowTwist q i (iteratedSkewDeriv q w u) := by
  induction w with
  | nil => simp
  | cons k w ih =>
    rw [iteratedSkewDeriv_cons_apply, ih, map_smul, skewDeriv_rowTwist, smul_smul, mul_comm,
      List.map_cons, List.prod_cons, iteratedSkewDeriv_cons_apply]

/-- Eigen-commutation of `iteratedSkewDeriv q w` with `colTwist q i`. -/
theorem iteratedSkewDeriv_colTwist (q : Matrix I I R) (w : List I) (i : I)
    (u : FreeAlgebra R I) :
    iteratedSkewDeriv q w (colTwist q i u) =
      (w.map (q · i)).prod • colTwist q i (iteratedSkewDeriv q w u) := by
  induction w with
  | nil => simp
  | cons k w ih =>
    rw [iteratedSkewDeriv_cons_apply, ih, map_smul, skewDeriv_colTwist, smul_smul, mul_comm,
      List.map_cons, List.prod_cons, iteratedSkewDeriv_cons_apply]

/-- `iteratedSkewDeriv q w` maps `homogeneousSubmodule R I (n + w.length)` into
`homogeneousSubmodule R I n`. -/
theorem iteratedSkewDeriv_mem_homogeneousSubmodule (q : Matrix I I R) (w : List I) {n : ℕ}
    {u : FreeAlgebra R I} (hu : u ∈ FreeAlgebra.homogeneousSubmodule R I (n + w.length)) :
    iteratedSkewDeriv q w u ∈ FreeAlgebra.homogeneousSubmodule R I n := by
  induction w generalizing n with
  | nil => simpa using hu
  | cons k w ih =>
    rw [List.length_cons, show n + (w.length + 1) = (n + 1) + w.length by omega] at hu
    exact skewDeriv_mem_homogeneousSubmodule q k (ih hu)

/-- `iteratedSkewDeriv q w` vanishes on `FreeAlgebra.homogeneousSubmodule R I n` whenever
`n < w.length`. -/
theorem iteratedSkewDeriv_eq_zero_of_lt_length (q : Matrix I I R) (w : List I) {n : ℕ}
    (h : n < w.length) {u : FreeAlgebra R I} (hu : u ∈ FreeAlgebra.homogeneousSubmodule R I n) :
    iteratedSkewDeriv q w u = 0 := by
  induction w generalizing n with
  | nil => exact False.elim (Nat.not_lt_zero _ h)
  | cons k w ih =>
    rw [List.length_cons] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | rfl
    · rw [iteratedSkewDeriv_cons_apply, ih hlt hu, map_zero]
    · rw [iteratedSkewDeriv_cons_apply]
      exact skewDeriv_eq_zero_of_mem_homogeneousSubmodule_zero q k
        (iteratedSkewDeriv_mem_homogeneousSubmodule q w (by simpa using hu))

/-- `iteratedSkewDeriv q w` maps `FreeAlgebra.homogeneousSubmodule R I n` into
`FreeAlgebra.homogeneousSubmodule R I (n - w.length)` whenever `w.length ≤ n`. -/
theorem iteratedSkewDeriv_mem_homogeneousSubmodule_sub (q : Matrix I I R) (w : List I) {n : ℕ}
    (h : w.length ≤ n) {u : FreeAlgebra R I} (hu : u ∈ FreeAlgebra.homogeneousSubmodule R I n) :
    iteratedSkewDeriv q w u ∈ FreeAlgebra.homogeneousSubmodule R I (n - w.length) := by
  refine iteratedSkewDeriv_mem_homogeneousSubmodule q w ?_
  rwa [Nat.sub_add_cancel h]

/-- For `u ∈ FreeAlgebra.homogeneousSubmodule R I w.length`, `iteratedSkewDeriv q w u` equals
`algebraMap R (FreeAlgebra R I) (FreeAlgebra.algebraMapInv (iteratedSkewDeriv q w u))`. -/
theorem iteratedSkewDeriv_eq_algebraMap_of_mem_homogeneousSubmodule (q : Matrix I I R) (w : List I)
    {u : FreeAlgebra R I} (hu : u ∈ FreeAlgebra.homogeneousSubmodule R I w.length) :
    iteratedSkewDeriv q w u =
      algebraMap R (FreeAlgebra R I) (FreeAlgebra.algebraMapInv (iteratedSkewDeriv q w u)) := by
  have h0 : iteratedSkewDeriv q w u ∈ FreeAlgebra.homogeneousSubmodule R I 0 :=
    iteratedSkewDeriv_mem_homogeneousSubmodule q w (by simpa using hu)
  rw [FreeAlgebra.homogeneousSubmodule_zero, Submodule.mem_one] at h0
  obtain ⟨r, hr⟩ := h0
  rw [← hr]; simp

@[simp, grind =] theorem homogeneousProj_iteratedSkewDeriv (q : Matrix I I R) (w : List I) (n : ℕ)
    (u : FreeAlgebra R I) :
    FreeAlgebra.homogeneousProj R I n (iteratedSkewDeriv q w u) =
      iteratedSkewDeriv q w (FreeAlgebra.homogeneousProj R I (n + w.length) u) := by
  induction w generalizing n with
  | nil => simp
  | cons k w ih =>
    rw [iteratedSkewDeriv_cons_apply, homogeneousProj_skewDeriv, ih, List.length_cons,
      show n + 1 + w.length = n + (w.length + 1) by omega, iteratedSkewDeriv_cons_apply]

/-- Iterating `∂_i` `n` times on `x_i^n` yields the scalar `[n]_{q_{i,i}}!`. -/
@[simp, grind =] theorem iteratedSkewDeriv_replicate_ι_pow_self (q : Matrix I I R) (i : I) (n : ℕ) :
    iteratedSkewDeriv q (List.replicate n i) (FreeAlgebra.ι R i ^ n) =
      algebraMap R (FreeAlgebra R I) (QAnalogue.qFactorial (q i i) n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ', iteratedSkewDeriv_concat_apply, skewDeriv_ι_pow_self_succ, map_smul,
      ih, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_smul, mul_comm,
      ← QAnalogue.qFactorial_succ]

/-- Counit evaluation of `iteratedSkewDeriv q (List.replicate n i)` on `FreeAlgebra.ι R i ^ n`. -/
@[grind =]
theorem algebraMapInv_iteratedSkewDeriv_replicate_ι_pow (q : Matrix I I R) (i : I) (n : ℕ) :
    FreeAlgebra.algebraMapInv
      (iteratedSkewDeriv q (List.replicate n i) (FreeAlgebra.ι R i ^ n)) =
      QAnalogue.qFactorial (q i i) n := by simp

/-- `iteratedSkewDeriv q w` vanishes on `FreeAlgebra.ι R i ^ n` whenever `n ≤ w.length` and
`w ≠ List.replicate n i`. -/
theorem iteratedSkewDeriv_ι_pow_of_ne_of_le (q : Matrix I I R) {w : List I} {i : I} {n : ℕ}
    (hlen : n ≤ w.length) (hw : w ≠ List.replicate n i) :
    iteratedSkewDeriv q w (FreeAlgebra.ι R i ^ n) = 0 := by
  classical
  induction w using List.reverseRecOn generalizing n with
  | nil =>
    obtain rfl := Nat.eq_zero_of_le_zero hlen
    exact False.elim (hw rfl)
  | append_singleton w k ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [iteratedSkewDeriv_concat_apply]
      by_cases hik : i = k
      · subst hik
        have hw' : w ≠ List.replicate n i := fun h ↦ hw (by rw [List.replicate_succ', h])
        rw [skewDeriv_ι_pow_self_succ, map_smul,
          ih (by simpa [List.length_append] using hlen) hw', smul_zero]
      · rw [skewDeriv_ι_pow_of_ne q hik, map_zero]

/-- `FreeAlgebra.algebraMapInv` of `iteratedSkewDeriv q w (x_i^n)` vanishes whenever
`w ≠ List.replicate n i`. -/
theorem algebraMapInv_iteratedSkewDeriv_ι_pow_of_ne (q : Matrix I I R) {w : List I}
    {i : I} {n : ℕ} (hw : w ≠ List.replicate n i) :
    FreeAlgebra.algebraMapInv (iteratedSkewDeriv q w (FreeAlgebra.ι R i ^ n)) = 0 := by
  classical
  induction w using List.reverseRecOn generalizing n with
  | nil =>
    cases n with
    | zero => exact False.elim (hw rfl)
    | succ n => simp [FreeAlgebra.algebraMapInv, zero_pow (Nat.succ_ne_zero n)]
  | append_singleton w k ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [iteratedSkewDeriv_concat_apply]
      by_cases hik : i = k
      · subst hik
        have hw' : w ≠ List.replicate n i := fun h ↦ hw (by rw [List.replicate_succ', h])
        rw [skewDeriv_ι_pow_self_succ, map_smul, map_smul, ih hw', smul_zero]
      · rw [skewDeriv_ι_pow_of_ne q hik, map_zero, map_zero]

/-- Exact counit evaluation of `iteratedSkewDeriv q w` on a pure generator power `x_i^n`:
it equals `[n]_{q_{i,i}}!` when `w = List.replicate n i` and vanishes for every other word `w`. -/
theorem algebraMapInv_iteratedSkewDeriv_ι_pow [DecidableEq I] (q : Matrix I I R) (w : List I)
    (i : I) (n : ℕ) :
    FreeAlgebra.algebraMapInv (iteratedSkewDeriv q w (FreeAlgebra.ι R i ^ n)) =
      if w = List.replicate n i then QAnalogue.qFactorial (q i i) n else 0 := by
  split_ifs with hw
  · subst hw; exact algebraMapInv_iteratedSkewDeriv_replicate_ι_pow q i n
  · exact algebraMapInv_iteratedSkewDeriv_ι_pow_of_ne q hw

end SkewDerivations

end NicholsAlgebra
