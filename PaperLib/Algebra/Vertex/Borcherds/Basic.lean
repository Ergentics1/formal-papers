module

public import PaperLib.Algebra.Vertex.Hasse
public import PaperLib.Algebra.Vertex.Morphism.Subalgebra

import PaperLib.Algebra.Vertex.Dong

/-!
# State--Field Associativity, Center Commutativity, and Borcherds Identities

Core operator-algebraic identities of formal vertex algebras (`TauCeti.FormalVertexAxioms`),
extending `PaperLib.Algebra.Vertex.Hasse`, `PaperLib.Algebra.Vertex.Dong`, and
`PaperLib.Algebra.Vertex.Morphism.Subalgebra`:

1. **Translation covariance & State--Field Product Identity**: Every vertex field `A.field a` is
   translation-covariant over `R`. Over a $\mathbb{Q}$-algebra `R`, Goddard's uniqueness theorem
   and Dong's Lemma yield $Y(a_{(n)} b, z) = Y(a, z)_{(n)} Y(b, z)$ for all $n \in \mathbb{Z}$.
2. **Vertex center characterization & subalgebra structure**: Over any commutative ring `R`,
   $a \in Z(V)$ is equivalent both to $[a_{(m)}, b_{(n)}] = 0$ ($\forall b, m, n$) and to
   $[a_{(n)}, b_{(-1)}] = 0$ ($\forall b, n \ge 0$), and gives $a_{(-1)} b = b_{(-1)} a$. Over a
   $\mathbb{Q}$-algebra `R`, `PaperLib.Algebra.Vertex.FormalVertexAxioms.center A` is a vertex
   subalgebra with associative $(-1)$-product.
3. **Borcherds Iterate, Cauchy--Jacobi, and Commutator Identities**: Characteristic-free
   vertex-operator Borcherds identity (`VertexOperator.borcherds_identity`) over any commutative
   ring `R`, and over a $\mathbb{Q}$-algebra `R`, pointwise finite support of all Borcherds sums,
   the Borcherds iterate formula, the full Borcherds / Cauchy--Jacobi identity, and the Borcherds
   commutator formulas.

## Main declarations

- `TauCeti.FormalVertexAxioms.isTranslationCovariant_field`,
  `TauCeti.FormalVertexAxioms.eq_field_of_isTranslationCovariant`,
  `PaperLib.Algebra.Vertex.FormalVertexAxioms.field_ncoeff_apply`,
  `PaperLib.Algebra.Vertex.FormalVertexAxioms.field_ncoeff_natCast_apply`,
  `PaperLib.Algebra.Vertex.FormalVertexAxioms.field_ncoeff_zero_apply`,
  `PaperLib.Algebra.Vertex.FormalVertexAxioms.field_ncoeff_neg_one_apply`,
  `TauCeti.FormalVertexAxioms.field_ncoeff_neg_succ_apply`.
- `TauCeti.FormalVertexAxioms.commute_ncoeff_of_mem_center`,
  `TauCeti.FormalVertexAxioms.mem_center_iff_forall_commute_ncoeff`,
  `TauCeti.FormalVertexAxioms.mem_center_iff_commute_ncoeff_neg_one`,
  `TauCeti.FormalVertexAxioms.isVertexSubalgebra_center`,
  `TauCeti.FormalVertexAxioms.ncoeff_neg_one_comm_of_mem_center`,
  `TauCeti.FormalVertexAxioms.ncoeff_neg_one_assoc_of_mem_center`,
  `TauCeti.FormalVertexAxioms.ncoeff_neg_succ_apply_of_mem_center`.
- `VertexOperator.borcherds_identity`,
  `TauCeti.FormalVertexAxioms.finite_support_borcherds_lhs`,
  `TauCeti.FormalVertexAxioms.finite_support_borcherds_choose_lhs`,
  `TauCeti.FormalVertexAxioms.finite_support_borcherds_rhs_first`,
  `TauCeti.FormalVertexAxioms.finite_support_borcherds_rhs_second`,
  `TauCeti.FormalVertexAxioms.borcherds_iterate`,
  `TauCeti.FormalVertexAxioms.borcherds_iterate_eq_sum`,
  `TauCeti.FormalVertexAxioms.borcherds_identity`,
  `TauCeti.FormalVertexAxioms.borcherds_identity_eq_sum`,
  `TauCeti.FormalVertexAxioms.lie_ncoeff_eq_sum_of_isLocalOfOrder`,
  `TauCeti.FormalVertexAxioms.lie_ncoeff_natCast`,
  `TauCeti.FormalVertexAxioms.lie_ncoeff_apply_eq_finsum`.
-/

public section

noncomputable section

open Finset VertexOperator
open PaperLib.Algebra.Vertex.VertexOperator PaperLib.Algebra.Vertex.FormalVertexAxioms
open scoped VertexOperator

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.FormalVertexAxioms

/-! ### Internal rational-factorial helpers -/

section InternalHelpers

private lemma eq_inv_factorial_smul_of_factorial_nsmul_eq (R : Type*) {V : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] [Algebra ℚ R] {r : ℕ} {x y : V} (h : r.factorial • x = y) :
    x = algebraMap ℚ R (r.factorial : ℚ)⁻¹ • y := by
  rw [← h, ← Nat.cast_smul_eq_nsmul R, ← map_natCast (algebraMap ℚ R), smul_smul,
    ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr r.factorial_ne_zero), map_one, one_smul]

private lemma eq_of_factorial_nsmul_eq (R : Type*) {V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] [Algebra ℚ R] {r : ℕ} {x y : V} (h : r.factorial • x = r.factorial • y) :
    x = y := by
  rw [eq_inv_factorial_smul_of_factorial_nsmul_eq R h,
    ← eq_inv_factorial_smul_of_factorial_nsmul_eq R (rfl : r.factorial • y = r.factorial • y)]

end InternalHelpers

/-! ### 1. Translation covariance and the State--Field Product Identity -/

section StateFieldProduct
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Every state field `A.field a` of a formal vertex algebra is translation-covariant with respect
to `A.translation`. -/
theorem isTranslationCovariant_field (A : FormalVertexAxioms R V) (a : V) :
    IsTranslationCovariant A.translation (A.field a) :=
  isTranslationCovariant_iff.mpr (A.lie_translation_ncoeff a)

/-- Over a $\mathbb{Q}$-algebra `R`, any translation-covariant formal field `B` that is mutually
local with every state field `A.field c`, annihilates `A.vacuum` in nonnegative modes, and sends
`A.vacuum` to `b` under its `(-1)`-mode equals `A.field b`. -/
theorem eq_field_of_isTranslationCovariant [Algebra ℚ R] (A : FormalVertexAxioms R V)
    {B : VertexOperator R V} {b : V}
    (hloc : ∀ c : V, ∃ N : ℕ, B.IsLocalOfOrder (A.field c) N)
    (hcov : IsTranslationCovariant A.translation B)
    (hnonneg : ∀ m : ℤ, 0 ≤ m → (B[[m]]) A.vacuum = 0)
    (hneg1 : (B[[-1]]) A.vacuum = b) : B = A.field b := by
  refine A.eq_field_of_ncoeff_apply_vacuum_eq hloc fun m ↦ ?_
  cases m with
  | ofNat r =>
    rw [Int.ofNat_eq_natCast, hnonneg r (Nat.cast_nonneg r),
      A.ncoeff_field_apply_vacuum_of_nonneg b r (Nat.cast_nonneg r)]
  | negSucc r =>
    rw [show Int.negSucc r = -(r : ℤ) - 1 by omega]
    apply eq_of_factorial_nsmul_eq R (r := r)
    rw [hcov.factorial_smul_ncoeff_apply_eq A.translation_vacuum r, hneg1,
      A.factorial_smul_ncoeff_field_apply_vacuum b r]

end StateFieldProduct
end TauCeti.FormalVertexAxioms

namespace PaperLib.Algebra.Vertex.FormalVertexAxioms
section StateFieldProduct
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- **State--Field Product Identity**: over a $\mathbb{Q}$-algebra `R`, the vertex field of any
normalized product $a_{(n)} b$ ($n \in \mathbb{Z}$) equals
`PaperLib.Algebra.Vertex.VertexOperator.nthProduct n (A.field a) (A.field b)`. -/
theorem field_ncoeff_apply [Algebra ℚ R] (A : TauCeti.FormalVertexAxioms R V) (a b : V) (n : ℤ) :
    A.field (((A.field a)[[n]]) b) = nthProduct n (A.field a) (A.field b) := by
  symm
  refine A.eq_field_of_isTranslationCovariant ?_
    ((A.isTranslationCovariant_field a).nthProduct (A.isTranslationCovariant_field b) n)
    (ncoeff_nthProduct_apply_eq_zero_of_nonneg
      (A.ncoeff_field_apply_vacuum_of_nonneg a) (A.ncoeff_field_apply_vacuum_of_nonneg b) n)
    (by rw [ncoeff_neg_one_nthProduct_apply_of_nonneg
          (A.ncoeff_field_apply_vacuum_of_nonneg a) (A.ncoeff_field_apply_vacuum_of_nonneg b),
        A.ncoeff_neg_one_field_apply_vacuum])
  intro c
  obtain ⟨N₁, h₁⟩ := A.exists_isLocalOfOrder a b
  obtain ⟨N₂, h₂⟩ := A.exists_isLocalOfOrder a c
  obtain ⟨N₃, h₃⟩ := A.exists_isLocalOfOrder b c
  exact ⟨_, IsLocalOfOrder.nthProduct_left h₁ h₂ h₃ n⟩

/-- Over a $\mathbb{Q}$-algebra `R`, the vertex field of $a_{(k)} b$ ($k \in \mathbb{N}$) is
`nonnegResidueProduct k (A.field a) (A.field b)`. -/
theorem field_ncoeff_natCast_apply [Algebra ℚ R] (A : TauCeti.FormalVertexAxioms R V)
    (a b : V) (k : ℕ) :
    A.field (((A.field a)[[k]]) b) = nonnegResidueProduct k (A.field a) (A.field b) := by
  rw [field_ncoeff_apply, nthProduct_natCast]

/-- Over a $\mathbb{Q}$-algebra `R`, the vertex field of $a_{(0)} b$ is
`nonnegResidueProduct 0 (A.field a) (A.field b)`. -/
theorem field_ncoeff_zero_apply [Algebra ℚ R] (A : TauCeti.FormalVertexAxioms R V) (a b : V) :
    A.field (((A.field a)[[0]]) b) = nonnegResidueProduct 0 (A.field a) (A.field b) := by
  simpa using field_ncoeff_natCast_apply A a b 0

/-- Over a $\mathbb{Q}$-algebra `R`, the vertex field of $a_{(-1)} b$ is
`normalOrder (A.field a) (A.field b)`. -/
theorem field_ncoeff_neg_one_apply [Algebra ℚ R] (A : TauCeti.FormalVertexAxioms R V) (a b : V) :
    A.field (((A.field a)[[-1]]) b) = normalOrder (A.field a) (A.field b) := by
  rw [field_ncoeff_apply, nthProduct_neg_one]

end StateFieldProduct
end PaperLib.Algebra.Vertex.FormalVertexAxioms

namespace TauCeti.FormalVertexAxioms
section StateFieldProductNegSucc
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Over a $\mathbb{Q}$-algebra `R`, the vertex field of $a_{(-k-1)} b$ ($k \in \mathbb{N}$) is
`normalOrder (PaperLib.Algebra.Vertex.VertexOperator.hasseDeriv k (A.field a)) (A.field b)`. -/
theorem field_ncoeff_neg_succ_apply [Algebra ℚ R] (A : FormalVertexAxioms R V)
    (a b : V) (k : ℕ) :
    A.field (((A.field a)[[-(k : ℤ) - 1]]) b) =
      normalOrder (hasseDeriv k (A.field a)) (A.field b) := by
  rw [field_ncoeff_apply, nthProduct_neg_succ]

end StateFieldProductNegSucc

/-! ### 2. Commutativity characterization and subalgebra structure of the vertex center -/

section CenterCommRing
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

private lemma ncoeff_hasseDeriv_field_eq_zero_of_mem_center (A : FormalVertexAxioms R V)
    {a : V} (ha : a ∈ center A) (k i : ℕ) : (hasseDeriv k (A.field a))[[(i : ℤ)]] = 0 := by
  rw [ncoeff_hasseDeriv]
  by_cases hik : i < k
  · rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt hik, Nat.cast_zero, zero_smul, smul_zero]
  · rw [mem_center_iff.mp ha ((i : ℤ) - k) (by omega), smul_zero, smul_zero]

/-- Over any commutative ring `R`, every mode of a central state $a \in Z(V)$ commutes with every
mode of every state $b \in V$. -/
theorem commute_ncoeff_of_mem_center (A : FormalVertexAxioms R V) {a : V} (ha : a ∈ center A)
    (b : V) (m n : ℤ) : Commute ((A.field a)[[m]]) ((A.field b)[[n]]) := by
  rw [commute_iff_eq, ← sub_eq_zero]
  obtain ⟨N, hN⟩ := A.exists_isLocalOfOrder a b
  have hdelta := congrFun (congrFun hN.commutatorDistribution_eq_sum_deltaTerm m) n
  rw [commutatorDistribution_apply] at hdelta
  rw [hdelta, Finset.sum_apply m, Finset.sum_apply n]
  refine sum_eq_zero fun j _ ↦ ?_
  rw [FormalDistribution.deltaTerm_apply, residue_mulSub_pow_commutatorDistribution,
    ncoeff_nonnegResidueProduct]
  have hres : (∑ ij ∈ HasAntidiagonal.antidiagonal j, j.choose ij.1 • (-1 : ℤ) ^ ij.2 •
      ((A.field a)[[(ij.1 : ℤ)]] * (A.field b)[[m + n - j + ij.2]] -
        (A.field b)[[m + n - j + ij.2]] * (A.field a)[[(ij.1 : ℤ)]])) = 0 :=
    sum_eq_zero fun ij _ ↦ by
      rw [mem_center_iff.mp ha (ij.1 : ℤ) (Nat.cast_nonneg _), zero_mul, mul_zero, sub_self,
        smul_zero, smul_zero]
  rw [hres, smul_zero]

/-- Over any commutative ring `R`, a state $a \in V$ belongs to
`PaperLib.Algebra.Vertex.FormalVertexAxioms.center A` if and only if every mode of `a` commutes
with every mode of every state $b \in V$. -/
theorem mem_center_iff_forall_commute_ncoeff (A : FormalVertexAxioms R V) (a : V) :
    a ∈ center A ↔ ∀ (b : V) (m n : ℤ), Commute ((A.field a)[[m]]) ((A.field b)[[n]]) :=
  ⟨fun ha b m n ↦ A.commute_ncoeff_of_mem_center ha b m n,
    fun h ↦ mem_center_of_commute_ncoeff A a fun b n _ ↦ h b n (-1)⟩

/-- Over any commutative ring `R`, a state $a \in V$ belongs to
`PaperLib.Algebra.Vertex.FormalVertexAxioms.center A` if and only if all nonnegative modes of `a`
commute with all `(-1)`-modes of states in `V`. -/
theorem mem_center_iff_commute_ncoeff_neg_one (A : FormalVertexAxioms R V) (a : V) :
    a ∈ center A ↔
      ∀ (b : V) (n : ℤ), 0 ≤ n → Commute ((A.field a)[[n]]) ((A.field b)[[-1]]) :=
  ⟨fun ha b n _ ↦ A.commute_ncoeff_of_mem_center ha b n (-1),
    mem_center_of_commute_ncoeff A a⟩

/-- Over any commutative ring `R`, the `(-1)`-mode of a central state $a \in Z(V)$ commutes with
any state $b \in V$: $a_{(-1)} b = b_{(-1)} a$. -/
theorem ncoeff_neg_one_comm_of_mem_center (A : FormalVertexAxioms R V) {a : V}
    (ha : a ∈ center A) (b : V) : ((A.field a)[[-1]]) b = ((A.field b)[[-1]]) a := by
  calc
    ((A.field a)[[-1]]) b = (((A.field a)[[-1]] * (A.field b)[[-1]]) A.vacuum) := by
      rw [mul_apply_eq_comp, A.ncoeff_neg_one_field_apply_vacuum]
    _ = (((A.field b)[[-1]] * (A.field a)[[-1]]) A.vacuum) := by
      rw [(A.commute_ncoeff_of_mem_center ha b (-1) (-1)).eq]
    _ = ((A.field b)[[-1]]) a := by rw [mul_apply_eq_comp, A.ncoeff_neg_one_field_apply_vacuum]

end CenterCommRing

section CenterRat
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] [Algebra ℚ R]

/-- Over a $\mathbb{Q}$-algebra `R`, the vertex center
`PaperLib.Algebra.Vertex.FormalVertexAxioms.center A` is a vertex subalgebra of `A`. -/
theorem isVertexSubalgebra_center (A : FormalVertexAxioms R V) :
    IsVertexSubalgebra A (center A) := by
  rw [isVertexSubalgebra_iff]
  refine ⟨vacuum_mem_center A, fun a ha b hb n ↦ ?_⟩
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, mem_center_iff.mp ha k (Nat.cast_nonneg k), LinearMap.zero_apply]
    exact (center A).zero_mem
  | negSucc k =>
    rw [show Int.negSucc k = -(k : ℤ) - 1 by omega, mem_center_iff]
    intro m hm; ext c
    rw [A.field_ncoeff_neg_succ_apply, ncoeff_normalOrder,
      normalOrderCoeff_eq_sum (hasseDeriv k (A.field a)) (A.field b) m c (P := 0) (Q := 0)
        (fun i _ ↦ by rw [mem_center_iff.mp hb (m + i) (by omega), LinearMap.zero_apply])
        (fun i _ ↦ by
          rw [A.ncoeff_hasseDeriv_field_eq_zero_of_mem_center ha k i, LinearMap.zero_apply])]
    simp

/-- Over a $\mathbb{Q}$-algebra `R`, for central states $a, b \in Z(V)$, the `(-1)`-mode of
$a_{(-1)} b$ equals the endomorphism composite $a_{(-1)} b_{(-1)}$. -/
theorem ncoeff_neg_one_field_ncoeff_neg_one_of_mem_center (A : FormalVertexAxioms R V)
    {a b : V} (ha : a ∈ center A) (hb : b ∈ center A) :
    (A.field (((A.field a)[[-1]]) b))[[-1]] = (A.field a)[[-1]] * (A.field b)[[-1]] := by
  ext c
  rw [field_ncoeff_neg_one_apply, ncoeff_normalOrder,
    normalOrderCoeff_eq_sum (A.field a) (A.field b) (-1) c (P := 1) (Q := 0)
      (fun i hi ↦ by rw [mem_center_iff.mp hb (-1 + i) (by omega), LinearMap.zero_apply])
      (fun i _ ↦ by rw [mem_center_iff.mp ha i (Nat.cast_nonneg i), LinearMap.zero_apply])]
  simp [mul_apply_eq_comp]

/-- Over a $\mathbb{Q}$-algebra `R`, the `(-1)`-product on
`PaperLib.Algebra.Vertex.FormalVertexAxioms.center A` is associative:
$(a_{(-1)} b)_{(-1)} c = a_{(-1)} (b_{(-1)} c)$ for $a, b \in Z(V)$ and any $c \in V$. -/
theorem ncoeff_neg_one_assoc_of_mem_center (A : FormalVertexAxioms R V)
    {a b : V} (ha : a ∈ center A) (hb : b ∈ center A) (c : V) :
    (((A.field (((A.field a)[[-1]]) b))[[-1]]) c) =
      ((A.field a)[[-1]]) (((A.field b)[[-1]]) c) := by
  rw [A.ncoeff_neg_one_field_ncoeff_neg_one_of_mem_center ha hb, mul_apply_eq_comp]

/-- Over a $\mathbb{Q}$-algebra `R`, the negative modes of a central state $a \in Z(V)$ are
given by divided powers of `A.translation` multiplied via the `(-1)`-product:
$a_{(-k-1)} b = (k!)^{-1} (T^k a)_{(-1)} b$. -/
theorem ncoeff_neg_succ_apply_of_mem_center (A : FormalVertexAxioms R V)
    {a : V} (ha : a ∈ center A) (b : V) (k : ℕ) :
    ((A.field a)[[-(k : ℤ) - 1]]) b =
      algebraMap ℚ R (k.factorial : ℚ)⁻¹ •
        ((A.field ((A.translation ^ k) a))[[-1]]) b := by
  have hTk_mem : (A.translation ^ k) a ∈ center A := by
    induction k with
    | zero => simpa using ha
    | succ k ih => rw [pow_succ', mul_apply_eq_comp]; exact translation_mem_center A ih
  have hvac : ((A.field a)[[-(k : ℤ) - 1]]) A.vacuum =
      algebraMap ℚ R (k.factorial : ℚ)⁻¹ • (A.translation ^ k) a :=
    eq_inv_factorial_smul_of_factorial_nsmul_eq R
      (A.factorial_smul_ncoeff_field_apply_vacuum a k)
  calc
    ((A.field a)[[-(k : ℤ) - 1]]) b =
        (((A.field a)[[-(k : ℤ) - 1]] * (A.field b)[[-1]]) A.vacuum) := by
      rw [mul_apply_eq_comp, A.ncoeff_neg_one_field_apply_vacuum]
    _ = (((A.field b)[[-1]] * (A.field a)[[-(k : ℤ) - 1]]) A.vacuum) := by
      rw [(A.commute_ncoeff_of_mem_center ha b (-(k : ℤ) - 1) (-1)).eq]
    _ = algebraMap ℚ R (k.factorial : ℚ)⁻¹ •
          ((A.field b)[[-1]]) ((A.translation ^ k) a) := by
      rw [mul_apply_eq_comp, hvac, map_smul]
    _ = algebraMap ℚ R (k.factorial : ℚ)⁻¹ •
          ((A.field ((A.translation ^ k) a))[[-1]]) b := by
      rw [A.ncoeff_neg_one_comm_of_mem_center hTk_mem b]

end CenterRat

end TauCeti.FormalVertexAxioms

/-! ### 3. Borcherds Commutator, Iterate, and Full Cauchy--Jacobi Identities -/

namespace VertexOperator

section BorcherdsIdentity
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

private def borcherdsLHS (X Y : VertexOperator R V) (c : V) (m n q : ℤ) : V :=
  ∑ᶠ i : ℕ, Ring.choose m i • ((nthProduct (q + i) X Y)[[m + n - i]]) c

private def borcherdsRHS₁ (X Y : VertexOperator R V) (c : V) (m n q : ℤ) : V :=
  ∑ᶠ i : ℕ, (-1 : ℤ) ^ i • Ring.choose q i • (X[[m + q - i]]) ((Y[[n + i]]) c)

private def borcherdsRHS₂ (X Y : VertexOperator R V) (c : V) (m n q : ℤ) : V :=
  ∑ᶠ i : ℕ, (-1 : ℤ) ^ i • Ring.choose q i • (q.negOnePow : ℤ) •
    (Y[[n + q - i]]) ((X[[m + i]]) c)

private def borcherdsDiff (X Y : VertexOperator R V) (c : V) (m n q : ℤ) : V :=
  borcherdsLHS X Y c m n q - (borcherdsRHS₁ X Y c m n q - borcherdsRHS₂ X Y c m n q)

private lemma borcherdsRHS_natCast (X Y : VertexOperator R V) (c : V) (m n : ℤ) (k : ℕ) :
    borcherdsRHS₁ X Y c m n k - borcherdsRHS₂ X Y c m n k =
      (∑ ij ∈ HasAntidiagonal.antidiagonal k, k.choose ij.1 • (-1 : ℤ) ^ ij.2 •
        (X[[m + ij.1]] * Y[[n + ij.2]] - Y[[n + ij.2]] * X[[m + ij.1]])) c := by
  have hs1 : borcherdsRHS₁ X Y c m n k =
      ∑ i ∈ range (k + 1), (-1 : ℤ) ^ i • Ring.choose (k : ℤ) i •
        (X[[m + (k : ℤ) - i]]) ((Y[[n + i]]) c) :=
    finsum_eq_sum_of_support_subset _ fun i hi ↦ by
      rw [mem_coe, mem_range]; by_contra! hge
      exact hi (by dsimp only; rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt hge,
        Nat.cast_zero, zero_smul, smul_zero])
  have hs2 : borcherdsRHS₂ X Y c m n k =
      ∑ i ∈ range (k + 1), (-1 : ℤ) ^ i • Ring.choose (k : ℤ) i •
        (((k : ℤ).negOnePow : ℤ)) • (Y[[n + (k : ℤ) - i]]) ((X[[m + i]]) c) :=
    finsum_eq_sum_of_support_subset _ fun i hi ↦ by
      rw [mem_coe, mem_range]; by_contra! hge
      exact hi (by dsimp only; rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt hge,
        Nat.cast_zero, zero_smul, smul_zero])
  rw [hs1, hs2]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    mul_apply_eq_comp, smul_sub, sum_sub_distrib]
  congr 1
  · rw [← Nat.sum_antidiagonal_swap]
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ k.choose j • (-1 : ℤ) ^ i • (X[[m + j]]) ((Y[[n + i]]) c))]
    refine sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [Nat.choose_symm hik, Ring.choose_natCast, natCast_zsmul, smul_comm ((-1 : ℤ) ^ i),
      show m + (k : ℤ) - i = m + ↑(k - i) by omega]
  · rw [Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ k.choose i • (-1 : ℤ) ^ j • (Y[[n + j]]) ((X[[m + i]]) c))]
    refine sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hpow : (-1 : ℤ) ^ i * (-1 : ℤ) ^ k = (-1 : ℤ) ^ (k - i) := by
      conv_lhs => rw [show k = k - i + i by omega, pow_add]
      rw [mul_comm ((-1 : ℤ) ^ (k - i)), ← mul_assoc, ← pow_add, ← two_mul,
        (even_two_mul i).neg_one_pow, one_mul]
    rw [Ring.choose_natCast, Int.coe_negOnePow_natCast, ← natCast_zsmul (G := V),
      show n + (k : ℤ) - i = n + ↑(k - i) by omega, smul_comm ((k.choose i : ℤ)),
      smul_smul ((-1 : ℤ) ^ i) ((-1 : ℤ) ^ k), hpow, smul_comm ((-1 : ℤ) ^ (k - i))]

private lemma borcherdsLHS_succ {X Y : VertexOperator R V} {N : ℕ}
    (hloc : X.IsLocalOfOrder Y N) (c : V) (m n q : ℤ) :
    borcherdsLHS X Y c (m + 1) n q =
      borcherdsLHS X Y c m (n + 1) q + borcherdsLHS X Y c m n (q + 1) := by
  let P := N + q.natAbs + 1
  have hcut (m' n' q' : ℤ) (hq' : q ≤ q') (P' : ℕ) (hP' : P ≤ P') :
      borcherdsLHS X Y c m' n' q' =
        ∑ i ∈ range P', Ring.choose m' i • ((nthProduct (q' + i) X Y)[[m' + n' - i]]) c :=
    finsum_eq_sum_of_support_subset _ fun i hi ↦ by
      rw [mem_coe, mem_range]; by_contra! hge
      exact hi (by
        dsimp only
        have hnn : 0 ≤ q' + (i : ℤ) := by omega
        have hle : N ≤ (q' + (i : ℤ)).toNat := by omega
        rw [← Int.toNat_of_nonneg hnn, nthProduct_natCast, hloc.nonnegResidueProduct_eq_zero hle,
          map_zero, Pi.zero_apply, LinearMap.zero_apply, smul_zero])
  rw [hcut (m + 1) n q (le_refl q) (P + 1) (Nat.le_succ P),
    hcut m (n + 1) q (le_refl q) (P + 1) (Nat.le_succ P),
    hcut m n (q + 1) (by omega) P (le_refl P), sum_range_succ' _ P, sum_range_succ' _ P]
  simp only [Ring.choose_zero_right, one_smul, Nat.cast_zero, add_zero, sub_zero,
    show m + 1 + n = m + (n + 1) by omega]
  have hstep : ∑ i ∈ range P, Ring.choose (m + 1) (i + 1) •
        ((nthProduct (q + ↑(i + 1)) X Y)[[m + (n + 1) - ↑(i + 1)]]) c =
      (∑ i ∈ range P, Ring.choose m (i + 1) •
        ((nthProduct (q + ↑(i + 1)) X Y)[[m + (n + 1) - ↑(i + 1)]]) c) +
      ∑ i ∈ range P, Ring.choose m i •
        ((nthProduct (q + 1 + i) X Y)[[m + n - i]]) c := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun i _ ↦ ?_
    rw [Ring.choose_succ_succ, add_smul, show q + ↑(i + 1) = q + 1 + (i : ℤ) by omega,
      show m + (n + 1) - ↑(i + 1) = m + n - (i : ℤ) by omega]; abel
  rw [hstep]; abel

private lemma borcherdsRHS₁_succ (X Y : VertexOperator R V) (c : V) (m n q : ℤ) :
    borcherdsRHS₁ X Y c (m + 1) n q =
      borcherdsRHS₁ X Y c m (n + 1) q + borcherdsRHS₁ X Y c m n (q + 1) := by
  obtain ⟨N, hN⟩ := Y.exists_forall_ncoeff_apply_eq_zero c
  let P := N + n.natAbs + 1
  have hcut (m' n' q' : ℤ) (hn' : n ≤ n') (P' : ℕ) (hP' : P ≤ P') :
      borcherdsRHS₁ X Y c m' n' q' =
        ∑ i ∈ range P', (-1 : ℤ) ^ i • Ring.choose q' i •
          (X[[m' + q' - i]]) ((Y[[n' + i]]) c) :=
    finsum_eq_sum_of_support_subset _ fun i hi ↦ by
      rw [mem_coe, mem_range]; by_contra! hge
      exact hi (by dsimp only; rw [hN _ (by omega), map_zero, smul_zero, smul_zero])
  rw [hcut (m + 1) n q (le_refl n) (P + 1) (Nat.le_succ P),
    hcut m (n + 1) q (by omega) P (le_refl P),
    hcut m n (q + 1) (le_refl n) (P + 1) (Nat.le_succ P), sum_range_succ' _ P, sum_range_succ' _ P]
  simp only [pow_zero, Ring.choose_zero_right, one_smul, Nat.cast_zero, add_zero, sub_zero,
    show m + (q + 1) = m + 1 + q by omega]
  have hstep : ∑ i ∈ range P, (-1 : ℤ) ^ (i + 1) • Ring.choose (q + 1) (i + 1) •
        (X[[m + 1 + q - ↑(i + 1)]]) ((Y[[n + ↑(i + 1)]]) c) =
      (∑ i ∈ range P, (-1 : ℤ) ^ (i + 1) • Ring.choose q (i + 1) •
        (X[[m + 1 + q - ↑(i + 1)]]) ((Y[[n + ↑(i + 1)]]) c)) -
      ∑ i ∈ range P, (-1 : ℤ) ^ i • Ring.choose q i •
        (X[[m + q - i]]) ((Y[[n + 1 + i]]) c) := by
    rw [← sum_sub_distrib]; refine sum_congr rfl fun i _ ↦ ?_
    rw [Ring.choose_succ_succ, pow_succ, show m + 1 + q - ↑(i + 1) = m + q - (i : ℤ) by omega,
      show n + ↑(i + 1) = n + 1 + (i : ℤ) by omega]; module
  rw [hstep]; abel

private lemma borcherdsRHS₂_succ (X Y : VertexOperator R V) (c : V) (m n q : ℤ) :
    borcherdsRHS₂ X Y c (m + 1) n q =
      borcherdsRHS₂ X Y c m (n + 1) q + borcherdsRHS₂ X Y c m n (q + 1) := by
  obtain ⟨N, hN⟩ := X.exists_forall_ncoeff_apply_eq_zero c
  let P := N + m.natAbs + 1
  have hcut (m' n' q' : ℤ) (hm' : m ≤ m') (P' : ℕ) (hP' : P ≤ P') :
      borcherdsRHS₂ X Y c m' n' q' =
        ∑ i ∈ range P', (-1 : ℤ) ^ i • Ring.choose q' i • (q'.negOnePow : ℤ) •
          (Y[[n' + q' - i]]) ((X[[m' + i]]) c) :=
    finsum_eq_sum_of_support_subset _ fun i hi ↦ by
      rw [mem_coe, mem_range]; by_contra! hge
      exact hi (by dsimp only; rw [hN _ (by omega), map_zero, smul_zero, smul_zero, smul_zero])
  rw [hcut (m + 1) n q (by omega) P (le_refl P),
    hcut m (n + 1) q (le_refl m) (P + 1) (Nat.le_succ P),
    hcut m n (q + 1) (le_refl m) (P + 1) (Nat.le_succ P), sum_range_succ' _ P, sum_range_succ' _ P]
  simp only [pow_zero, Ring.choose_zero_right, one_smul, Nat.cast_zero, add_zero, sub_zero,
    Int.negOnePow_succ, Units.val_neg, neg_smul, show n + (q + 1) = n + 1 + q by omega]
  have hstep : ∑ i ∈ range P, (-1 : ℤ) ^ (i + 1) • Ring.choose (q + 1) (i + 1) •
        -((q.negOnePow : ℤ) • (Y[[n + 1 + q - ↑(i + 1)]]) ((X[[m + ↑(i + 1)]]) c)) =
      (∑ i ∈ range P, (-1 : ℤ) ^ i • Ring.choose q i • (q.negOnePow : ℤ) •
        (Y[[n + q - i]]) ((X[[m + 1 + i]]) c)) -
      ∑ i ∈ range P, (-1 : ℤ) ^ (i + 1) • Ring.choose q (i + 1) • (q.negOnePow : ℤ) •
        (Y[[n + 1 + q - ↑(i + 1)]]) ((X[[m + ↑(i + 1)]]) c) := by
    rw [← sum_sub_distrib]; refine sum_congr rfl fun i _ ↦ ?_
    rw [Ring.choose_succ_succ, pow_succ, show n + 1 + q - ↑(i + 1) = n + q - (i : ℤ) by omega,
      show m + ↑(i + 1) = m + 1 + (i : ℤ) by omega]; module
  rw [hstep]; abel

private lemma borcherdsDiff_succ {X Y : VertexOperator R V} {N : ℕ}
    (hloc : X.IsLocalOfOrder Y N) (c : V) (m n q : ℤ) :
    borcherdsDiff X Y c (m + 1) n q =
      borcherdsDiff X Y c m (n + 1) q + borcherdsDiff X Y c m n (q + 1) := by
  simp only [borcherdsDiff, borcherdsLHS_succ hloc, borcherdsRHS₁_succ, borcherdsRHS₂_succ]
  abel

private lemma borcherdsDiff_zero_left (X Y : VertexOperator R V) (c : V) (n q : ℤ) :
    borcherdsDiff X Y c 0 n q = 0 := by
  have hlhs : borcherdsLHS X Y c 0 n q = ((nthProduct q X Y)[[n]]) c := by
    rw [borcherdsLHS, finsum_eq_single _ 0]
    · simp
    · intro i hi
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
      rw [show (0 : ℤ) = ↑(0 : ℕ) from rfl, Ring.choose_natCast, Nat.choose_zero_succ,
        Nat.cast_zero, zero_smul]
  simp only [borcherdsDiff, hlhs, borcherdsRHS₁, borcherdsRHS₂, zero_add,
    ncoeff_nthProduct_apply X Y q n c, sub_self]

private lemma borcherdsDiff_eq_zero_of_le {X Y : VertexOperator R V} {N : ℕ}
    (hloc : X.IsLocalOfOrder Y N) (c : V) {m n q : ℤ} (hq : (N : ℤ) ≤ q) :
    borcherdsDiff X Y c m n q = 0 := by
  lift q to ℕ using (by omega)
  have hk : N ≤ q := Int.ofNat_le.mp hq
  have hlhs : borcherdsLHS X Y c m n q = 0 :=
    finsum_eq_zero_of_forall_eq_zero fun i ↦ by
      rw [show (q : ℤ) + (i : ℤ) = ↑(q + i) by omega, nthProduct_natCast,
        hloc.nonnegResidueProduct_eq_zero (by omega), map_zero, Pi.zero_apply,
        LinearMap.zero_apply, smul_zero]
  have hrhs : borcherdsRHS₁ X Y c m n q - borcherdsRHS₂ X Y c m n q = 0 := by
    rw [borcherdsRHS_natCast, isLocalOfOrder_iff.mp (hloc.mono hk) m n, LinearMap.zero_apply]
  rw [borcherdsDiff, hlhs, hrhs, sub_zero]

/-- Characteristic-free **Vertex-Operator Borcherds / Cauchy--Jacobi Identity**: over any
commutative ring `R`, for mutually local vertex operators `X, Y : VertexOperator R V` of order `N`,
any vector `c : V`, and all `m, n, q : ℤ`,
$\sum_{i \ge 0} \binom{m}{i} (X_{(q+i)} Y)_{(m+n-i)} c
  = \sum_{i \ge 0} (-1)^i \binom{q}{i} X_{(m+q-i)}(Y_{(n+i)} c)
  - \sum_{i \ge 0} (-1)^i \binom{q}{i} (-1)^q Y_{(n+q-i)}(X_{(m+i)} c)$. -/
theorem borcherds_identity {X Y : VertexOperator R V} {N : ℕ}
    (hloc : X.IsLocalOfOrder Y N) (c : V) (m n q : ℤ) :
    ∑ᶠ i : ℕ, Ring.choose m i • ((nthProduct (q + i) X Y)[[m + n - i]]) c =
      (∑ᶠ i : ℕ, (-1 : ℤ) ^ i • Ring.choose q i • (X[[m + q - i]]) ((Y[[n + i]]) c)) -
      ∑ᶠ i : ℕ, (-1 : ℤ) ^ i • Ring.choose q i • (q.negOnePow : ℤ) •
        (Y[[n + q - i]]) ((X[[m + i]]) c) := by
  suffices h : ∀ (m n q : ℤ), borcherdsDiff X Y c m n q = 0 from sub_eq_zero.mp (h m n q)
  intro m
  induction m using Int.induction_on with
  | zero => exact borcherdsDiff_zero_left X Y c
  | succ k ih => intro n q; rw [borcherdsDiff_succ hloc, ih (n + 1) q, ih n (q + 1), add_zero]
  | pred k ih =>
    have hdown (d : ℕ) :
        ∀ n q : ℤ, (N : ℤ) - d ≤ q → borcherdsDiff X Y c (-(k : ℤ) - 1) n q = 0 := by
      induction d with
      | zero => intro n q hq; exact borcherdsDiff_eq_zero_of_le hloc c (by omega)
      | succ d ihd =>
        intro n q hq
        have hstep := borcherdsDiff_succ hloc c (-(k : ℤ) - 1) (n - 1) q
        rw [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by omega, ih (n - 1) q,
          show n - 1 + 1 = n by omega, ihd (n - 1) (q + 1) (by omega), add_zero] at hstep
        exact hstep.symm
    intro n q; exact hdown ((N : ℤ) - q).toNat n q (by omega)

end BorcherdsIdentity

end VertexOperator

namespace TauCeti.FormalVertexAxioms

section BorcherdsSupport
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Pointwise finite support of the bare left-hand summand $(a_{(q+i)} b)_{(m+n-i)} c$ in
Borcherds' identity. -/
theorem finite_support_borcherds_lhs (A : FormalVertexAxioms R V) (a b c : V) (m n q : ℤ) :
    (Function.support fun i : ℕ ↦
      ((A.field (((A.field a)[[q + i]]) b))[[m + n - i]]) c).Finite := by
  obtain ⟨N, hN⟩ := (A.field a).exists_forall_ncoeff_apply_eq_zero b
  refine (finite_toSet (range (N + q.natAbs))).subset fun i hi ↦ ?_
  rw [mem_coe, mem_range]; by_contra! hge
  exact hi (by dsimp only; rw [hN _ (by omega), map_zero, map_zero, Pi.zero_apply,
    LinearMap.zero_apply])

/-- Pointwise finite support of the binomially weighted left-hand summand
$\binom{m}{i} (a_{(q+i)} b)_{(m+n-i)} c$ in Borcherds' identity. -/
theorem finite_support_borcherds_choose_lhs (A : FormalVertexAxioms R V) (a b c : V)
    (m n q : ℤ) :
    (Function.support fun i : ℕ ↦
      Ring.choose m i • ((A.field (((A.field a)[[q + i]]) b))[[m + n - i]]) c).Finite :=
  (A.finite_support_borcherds_lhs a b c m n q).subset fun _ hi h0 ↦
    hi (by dsimp only at h0 ⊢; rw [h0, smul_zero])

/-- Pointwise finite support of the first right-hand summand
$(-1)^i \binom{q}{i} a_{(m+q-i)}(b_{(n+i)} c)$ in Borcherds' identity. -/
theorem finite_support_borcherds_rhs_first (A : FormalVertexAxioms R V) (a b c : V)
    (m n q : ℤ) :
    (Function.support fun i : ℕ ↦
      (-1 : ℤ) ^ i • Ring.choose q i •
        ((A.field a)[[m + q - i]]) (((A.field b)[[n + i]]) c)).Finite := by
  obtain ⟨N, hN⟩ := (A.field b).exists_forall_ncoeff_apply_eq_zero c
  refine (finite_toSet (range (N + n.natAbs))).subset fun i hi ↦ ?_
  rw [mem_coe, mem_range]; by_contra! hge
  exact hi (by dsimp only; rw [hN _ (by omega), map_zero, smul_zero, smul_zero])

/-- Pointwise finite support of the second right-hand summand
$(-1)^i \binom{q}{i} (-1)^q b_{(n+q-i)}(a_{(m+i)} c)$ in Borcherds' identity. -/
theorem finite_support_borcherds_rhs_second (A : FormalVertexAxioms R V) (a b c : V)
    (m n q : ℤ) :
    (Function.support fun i : ℕ ↦
      (-1 : ℤ) ^ i • Ring.choose q i • (q.negOnePow : ℤ) •
        ((A.field b)[[n + q - i]]) (((A.field a)[[m + i]]) c)).Finite := by
  obtain ⟨N, hN⟩ := (A.field a).exists_forall_ncoeff_apply_eq_zero c
  refine (finite_toSet (range (N + m.natAbs))).subset fun i hi ↦ ?_
  rw [mem_coe, mem_range]; by_contra! hge
  exact hi (by dsimp only; rw [hN _ (by omega), map_zero, smul_zero, smul_zero, smul_zero])

end BorcherdsSupport

section BorcherdsIdentities
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] [Algebra ℚ R]

/-- **Borcherds Iterate Formula**: over a $\mathbb{Q}$-algebra `R`, for all $a, b, c \in V$ and
$q, n \in \mathbb{Z}$,
$(a_{(q)} b)_{(n)} c = \sum_{i \ge 0} (-1)^i \binom{q}{i} a_{(q-i)}(b_{(n+i)} c)
  - \sum_{i \ge 0} (-1)^i \binom{q}{i} (-1)^q b_{(n+q-i)}(a_{(i)} c)$. -/
theorem borcherds_iterate (A : FormalVertexAxioms R V) (a b c : V) (q n : ℤ) :
    (((A.field (((A.field a)[[q]]) b))[[n]]) c) =
      (∑ᶠ i : ℕ, (-1 : ℤ) ^ i • Ring.choose q i •
        ((A.field a)[[q - i]]) (((A.field b)[[n + i]]) c)) -
      ∑ᶠ i : ℕ, (-1 : ℤ) ^ i • Ring.choose q i • (q.negOnePow : ℤ) •
        ((A.field b)[[n + q - i]]) (((A.field a)[[(i : ℤ)]]) c) := by
  rw [field_ncoeff_apply, ncoeff_nthProduct_apply]

/-- Finite-cutoff form of the **Borcherds Iterate Formula** over `Finset.range M`. -/
theorem borcherds_iterate_eq_sum (A : FormalVertexAxioms R V) (a b c : V) (q n : ℤ)
    {M : ℕ} (hb : ∀ i : ℕ, M ≤ i → ((A.field b)[[n + i]]) c = 0)
    (ha : ∀ i : ℕ, M ≤ i → ((A.field a)[[(i : ℤ)]]) c = 0) :
    (((A.field (((A.field a)[[q]]) b))[[n]]) c) =
      ∑ i ∈ range M, (-1 : ℤ) ^ i • Ring.choose q i •
        (((A.field a)[[q - i]]) (((A.field b)[[n + i]]) c) -
          (q.negOnePow : ℤ) • ((A.field b)[[n + q - i]]) (((A.field a)[[(i : ℤ)]]) c)) := by
  rw [A.borcherds_iterate a b c q n,
    finsum_eq_sum_of_support_subset _ (s := range M) (fun i hi ↦ by
      rw [mem_coe, mem_range]; by_contra! hge
      exact hi (by dsimp only; rw [hb i hge, map_zero, smul_zero, smul_zero])),
    finsum_eq_sum_of_support_subset _ (s := range M) (fun i hi ↦ by
      rw [mem_coe, mem_range]; by_contra! hge
      exact hi (by dsimp only; rw [ha i hge, map_zero, smul_zero, smul_zero, smul_zero])),
    ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ ↦ by rw [smul_sub, smul_sub]

/-- **Full Borcherds / Cauchy--Jacobi Identity**: over a $\mathbb{Q}$-algebra `R`, for all
$a, b, c \in V$ and all $m, n, q \in \mathbb{Z}$,
$\sum_{i \ge 0} \binom{m}{i} (a_{(q+i)} b)_{(m+n-i)} c
  = \sum_{i \ge 0} (-1)^i \binom{q}{i} a_{(m+q-i)}(b_{(n+i)} c)
  - \sum_{i \ge 0} (-1)^i \binom{q}{i} (-1)^q b_{(n+q-i)}(a_{(m+i)} c)$. -/
theorem borcherds_identity (A : FormalVertexAxioms R V) (a b c : V) (m n q : ℤ) :
    ∑ᶠ i : ℕ, Ring.choose m i • (((A.field (((A.field a)[[q + i]]) b))[[m + n - i]]) c) =
      (∑ᶠ i : ℕ, (-1 : ℤ) ^ i • Ring.choose q i •
        ((A.field a)[[m + q - i]]) (((A.field b)[[n + i]]) c)) -
      ∑ᶠ i : ℕ, (-1 : ℤ) ^ i • Ring.choose q i • (q.negOnePow : ℤ) •
        ((A.field b)[[n + q - i]]) (((A.field a)[[m + i]]) c) := by
  obtain ⟨N, hN⟩ := A.exists_isLocalOfOrder a b
  simpa only [field_ncoeff_apply] using VertexOperator.borcherds_identity hN c m n q

/-- Finite-cutoff form of the **Full Borcherds / Cauchy--Jacobi Identity**. -/
theorem borcherds_identity_eq_sum (A : FormalVertexAxioms R V) (a b c : V) (m n q : ℤ)
    {L M : ℕ} (hab : ∀ i : ℕ, L ≤ i → ((A.field a)[[q + i]]) b = 0)
    (hb : ∀ i : ℕ, M ≤ i → ((A.field b)[[n + i]]) c = 0)
    (ha : ∀ i : ℕ, M ≤ i → ((A.field a)[[m + i]]) c = 0) :
    ∑ i ∈ range L, Ring.choose m i • (((A.field (((A.field a)[[q + i]]) b))[[m + n - i]]) c) =
      ∑ i ∈ range M, (-1 : ℤ) ^ i • Ring.choose q i •
        (((A.field a)[[m + q - i]]) (((A.field b)[[n + i]]) c) -
          (q.negOnePow : ℤ) • ((A.field b)[[n + q - i]]) (((A.field a)[[m + i]]) c)) := by
  rw [← finsum_eq_sum_of_support_subset _ (s := range L) (fun i hi ↦ by
      rw [mem_coe, mem_range]; by_contra! hge
      exact hi (by dsimp only; rw [hab i hge, map_zero, map_zero, Pi.zero_apply,
        LinearMap.zero_apply, smul_zero])),
    A.borcherds_identity a b c m n q,
    finsum_eq_sum_of_support_subset _ (s := range M) (fun i hi ↦ by
      rw [mem_coe, mem_range]; by_contra! hge
      exact hi (by dsimp only; rw [hb i hge, map_zero, smul_zero, smul_zero])),
    finsum_eq_sum_of_support_subset _ (s := range M) (fun i hi ↦ by
      rw [mem_coe, mem_range]; by_contra! hge
      exact hi (by dsimp only; rw [ha i hge, map_zero, smul_zero, smul_zero, smul_zero])),
    ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ ↦ by rw [smul_sub, smul_sub]

/-- **Borcherds Commutator Formula (local-order bound form)**: over a $\mathbb{Q}$-algebra `R`, if
`A.field a` and `A.field b` are mutually local of order `N`, then
$[a_{(m)}, b_{(n)}] = \sum_{j < N} \binom{m}{j} (a_{(j)} b)_{(m+n-j)}$ in $\mathrm{End}_R(V)$. -/
theorem lie_ncoeff_eq_sum_of_isLocalOfOrder (A : FormalVertexAxioms R V) {a b : V} {N : ℕ}
    (h : (A.field a).IsLocalOfOrder (A.field b) N) (m n : ℤ) :
    ⁅(A.field a)[[m]], (A.field b)[[n]]⁆ =
      ∑ j ∈ range N, Ring.choose m j • (A.field (((A.field a)[[j]]) b))[[m + n - j]] := by
  have hdelta := congrFun (congrFun h.commutatorDistribution_eq_sum_deltaTerm m) n
  rw [Ring.lie_def, ← commutatorDistribution_apply, hdelta, Finset.sum_apply m,
    Finset.sum_apply n]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [FormalDistribution.deltaTerm_apply, residue_mulSub_pow_commutatorDistribution,
    ← field_ncoeff_natCast_apply]

/-- **Borcherds Commutator Formula (nonnegative mode form)**: over a $\mathbb{Q}$-algebra `R`, for
all $a, b \in V$, $m \in \mathbb{N}$, and $n \in \mathbb{Z}$,
$[a_{(m)}, b_{(n)}] = \sum_{j = 0}^m \binom{m}{j} (a_{(j)} b)_{(m+n-j)}$ in $\mathrm{End}_R(V)$. -/
theorem lie_ncoeff_natCast (A : FormalVertexAxioms R V) (a b : V) (m : ℕ) (n : ℤ) :
    ⁅(A.field a)[[m]], (A.field b)[[n]]⁆ =
      ∑ j ∈ range (m + 1), m.choose j •
        (A.field (((A.field a)[[j]]) b))[[(m : ℤ) + n - j]] := by
  obtain ⟨N, hN⟩ := A.exists_isLocalOfOrder a b
  have hsub : ∑ j ∈ range (m + 1), Ring.choose (m : ℤ) j •
        (A.field (((A.field a)[[j]]) b))[[(m : ℤ) + n - j]] =
      ∑ j ∈ range (max N (m + 1)), Ring.choose (m : ℤ) j •
        (A.field (((A.field a)[[j]]) b))[[(m : ℤ) + n - j]] :=
    sum_subset (range_mono (le_max_right N (m + 1))) fun j _ hj ↦ by
      rw [mem_range, not_lt] at hj
      rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt hj, Nat.cast_zero, zero_smul]
  rw [A.lie_ncoeff_eq_sum_of_isLocalOfOrder (hN.mono (le_max_left N (m + 1))) m n, ← hsub]
  exact sum_congr rfl fun _ _ ↦ by rw [Ring.choose_natCast, natCast_zsmul]

/-- **Borcherds Commutator Formula (pointwise `finsum` form)**: over a $\mathbb{Q}$-algebra `R`,
for all $a, b, c \in V$ and all $m, n \in \mathbb{Z}$,
$[a_{(m)}, b_{(n)}] c = \sum_{j \ge 0} \binom{m}{j} (a_{(j)} b)_{(m+n-j)} c$. -/
theorem lie_ncoeff_apply_eq_finsum (A : FormalVertexAxioms R V) (a b c : V) (m n : ℤ) :
    (⁅(A.field a)[[m]], (A.field b)[[n]]⁆) c =
      ∑ᶠ j : ℕ, Ring.choose m j • (((A.field (((A.field a)[[j]]) b))[[m + n - j]]) c) := by
  obtain ⟨N, hN⟩ := A.exists_isLocalOfOrder a b
  rw [A.lie_ncoeff_eq_sum_of_isLocalOfOrder hN m n, LinearMap.sum_apply,
    finsum_eq_sum_of_support_subset _ (s := range N) fun j hj ↦ by
      rw [mem_coe, mem_range]; by_contra! hge
      exact hj (by dsimp only; rw [field_ncoeff_natCast_apply,
        hN.nonnegResidueProduct_eq_zero hge, map_zero, Pi.zero_apply, LinearMap.zero_apply,
        smul_zero])]
  exact sum_congr rfl fun _ _ ↦ LinearMap.smul_apply _ _ _

end BorcherdsIdentities

end TauCeti.FormalVertexAxioms
