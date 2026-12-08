module

public import TauCeti.Algebra.Algebra.CyclicQuotient
public import TauCeti.Algebra.Homology.DG.Algebra.Defs
public import TauCeti.Algebra.Homology.DG.Coalgebra.Defs

import TauCeti.Algebra.Ring.NegOnePow

/-!
# Differential Graded Lie Algebras, Graded Cyclic Quotients, and Cyclic Pairings

This module develops four reusable foundations for internally `ℤ`-graded differential graded
algebras, shifted differential graded Lie algebras, graded cyclic quotients, and degree-`n` cyclic
pairings over a commutative ring `R`:

1. **Graded commutator bracket**: `TauCeti.gradedCommutator` on an internally `ℤ`-graded ring `A`
   (`[DirectSum.Decomposition 𝒜]`), acting on homogeneous elements `a ∈ 𝒜 p`, `b ∈ 𝒜 q` by
   `a * b - (p * q).negOnePow • (b * a)`. Proves degree closure, Koszul skew-symmetry, the graded
   Jacobi identity, vanishing on `1` and `algebraMap R A`, diagonal parity formulas, vanishing
   characterization via Koszul graded commutativity, and the graded Leibniz rule
   `TauCeti.IsDGAlgebra.leibniz_gradedCommutator` (named distinct from
   `TauCeti.IsDGAlgebra.map_gradedCommutator` in
   `PaperLib.NoncommutativeGeometry.UniversalDifferential.KaroubiComplex`).
2. **Shifted graded & DG Lie algebras and modules**: `Prop` classes `TauCeti.IsGradedLieAlgebra`,
   `TauCeti.IsDGLieAlgebra`, `TauCeti.IsGradedLieModule`, and `TauCeti.IsDGLieModule` of arbitrary
   degree shift `s : ℤ` (covering both standard `s = 0` DG Lie algebras and shifted `s = n + 2`
   cyclic brackets), cyclic Jacobi forms, `IsDGAlgebra.isDGLieAlgebra_gradedCommutator`, adjoint
   module structures, and cycles/boundaries ideal closure.
3. **Graded cyclic quotient and reduced graded cyclic quotient**: `TauCeti.gradedCommutatorSpan`
   (the span of `gradedCommutator 𝒜`, avoiding collision with `TauCeti.gradedCommutatorSubmodule`
   in `KaroubiComplex`), `TauCeti.gradedCyclicQuotient` (`A_♮ = A ⧸ [A, A]_gr`),
   `TauCeti.reducedGradedCyclicQuotient` (`Ā_♮ = A ⧸ (R·1 + [A, A]_gr)`), universal lifts,
   identification with `TauCeti.commutatorSubmodule` on `trivialGrading R A`, and descended
   square-zero differentials `TauCeti.gradedCyclicDiff` and `TauCeti.reducedGradedCyclicDiff`.
4. **Degree-`n` graded symmetric, DG, and cyclic pairings**: `TauCeti.IsGradedSymmetricPairing`,
   `TauCeti.IsDGPairing`, `TauCeti.IsCyclicAlgebraPairing`, and `TauCeti.IsCyclicCoalgebraPairing`
   via coordinate-free contractions `TauCeti.coalgebraLeftContract` and
   `TauCeti.coalgebraRightContract`.
5. **Nontrivial positive and negative separation witnesses** for every predicate introduced here on
   `[Nontrivial]` carriers.

## Main declarations

- `TauCeti.gradedCommutator`, `TauCeti.gradedCommutator_of_mem`, `TauCeti.gradedCommutator_mem`,
  `TauCeti.gradedCommutator_skew`, `TauCeti.gradedCommutator_jacobi`,
  `TauCeti.gradedCommutator_one_left`, `TauCeti.gradedCommutator_one_right`,
  `TauCeti.gradedCommutator_algebraMap_left`, `TauCeti.gradedCommutator_algebraMap_right`,
  `TauCeti.IsNonUnitalDGAlgebra.leibniz_gradedCommutator`,
  `TauCeti.IsDGAlgebra.leibniz_gradedCommutator`.
- `TauCeti.IsGradedLieAlgebra`, `TauCeti.isGradedLieAlgebra_iff`, `TauCeti.IsDGLieAlgebra`,
  `TauCeti.isDGLieAlgebra_iff`, `TauCeti.IsDGAlgebra.isDGLieAlgebra_gradedCommutator`,
  `TauCeti.IsDGLieAlgebra.bracket_mem_ker`, `TauCeti.IsDGLieAlgebra.bracket_mem_range_left`,
  `TauCeti.IsDGLieAlgebra.bracket_mem_range_right`, `TauCeti.IsGradedLieModule`,
  `TauCeti.IsDGLieModule`.
- `TauCeti.gradedCommutatorSpan`, `TauCeti.gradedCommutatorSpan_trivialGrading`,
  `TauCeti.gradedCyclicQuotient`, `TauCeti.gradedCyclicQuotient.mk`,
  `TauCeti.gradedCyclicQuotient.lift`, `TauCeti.reducedGradedCyclicQuotient`,
  `TauCeti.reducedGradedCyclicQuotient.mk`, `TauCeti.reducedGradedCyclicQuotient.lift`,
  `TauCeti.gradedCyclicDiff`, `TauCeti.reducedGradedCyclicDiff`,
  `TauCeti.gradedCyclicQuotientTrivialEquiv`.
- `TauCeti.IsGradedSymmetricPairing`, `TauCeti.IsDGPairing`, `TauCeti.IsCyclicAlgebraPairing`,
  `TauCeti.coalgebraLeftContract`, `TauCeti.coalgebraRightContract`,
  `TauCeti.IsCyclicCoalgebraPairing`.
-/

@[expose] public section

open scoped DirectSum TensorProduct

namespace TauCeti

private lemma units_smul_mul_left {A : Type*} [NonUnitalNonAssocRing A] (u : ℤˣ) (x y : A) :
    (u • x) * y = u • (x * y) := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h]

private lemma mul_units_smul_right {A : Type*} [NonUnitalNonAssocRing A] (u : ℤˣ) (x y : A) :
    x * (u • y) = u • (x * y) := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h]

/-! ### 1. Graded commutator on an internally `ℤ`-graded ring -/

section GradedCommutator

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- The **graded commutator** `[a, b]_gr` on an internally `ℤ`-graded `R`-algebra `(A, 𝒜)`,
extended bilinearly from homogeneous elements `a ∈ 𝒜 p` and `b ∈ 𝒜 q` via
`[a, b]_gr = a * b - (-1)^(p * q) • (b * a)`. -/
noncomputable def gradedCommutator (𝒜 : ℤ → Submodule R A) [DirectSum.Decomposition 𝒜] :
    A →ₗ[R] A →ₗ[R] A :=
  (DirectSum.toModule R ℤ (A →ₗ[R] A) fun p ↦
    ((LinearMap.mul R A) -
      (LinearMap.llcomp R A A A).flip ((InternalGrading.ofDecomposition 𝒜).koszulTwist p) ∘ₗ
        (LinearMap.mul R A).flip) ∘ₗ (𝒜 p).subtype) ∘ₗ
    (DirectSum.decomposeLinearEquiv (ℳ := 𝒜)).toLinearMap

/-- Definitional formula for `TauCeti.gradedCommutator` via `DirectSum.toModule`. -/
theorem gradedCommutator_def (𝒜 : ℤ → Submodule R A) [DirectSum.Decomposition 𝒜] :
    gradedCommutator 𝒜 =
      (DirectSum.toModule R ℤ (A →ₗ[R] A) fun p ↦
        ((LinearMap.mul R A) -
          (LinearMap.llcomp R A A A).flip ((InternalGrading.ofDecomposition 𝒜).koszulTwist p) ∘ₗ
            (LinearMap.mul R A).flip) ∘ₗ (𝒜 p).subtype) ∘ₗ
        (DirectSum.decomposeLinearEquiv (ℳ := 𝒜)).toLinearMap :=
  rfl

/-- Evaluation of `gradedCommutator 𝒜 a b` when the left factor `a ∈ 𝒜 p` is homogeneous and `b`
is arbitrary, expressed using the Koszul degree twist. -/
theorem gradedCommutator_of_mem_left {𝒜 : ℤ → Submodule R A} [DirectSum.Decomposition 𝒜]
    {p : ℤ} {a : A} (ha : a ∈ 𝒜 p) (b : A) :
    gradedCommutator 𝒜 a b =
      a * b - (InternalGrading.ofDecomposition 𝒜).koszulTwist p b * a := by
  rw [gradedCommutator_def, LinearMap.comp_apply, LinearEquiv.coe_coe,
    DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem (ℳ := 𝒜) ha,
    ← DirectSum.lof_eq_of R ℤ (fun i : ℤ ↦ 𝒜 i), DirectSum.toModule_lof]
  simp

/-- Evaluation of `gradedCommutator 𝒜 a b` on homogeneous elements `a ∈ 𝒜 p` and `b ∈ 𝒜 q`. -/
theorem gradedCommutator_of_mem {𝒜 : ℤ → Submodule R A} [DirectSum.Decomposition 𝒜]
    {p q : ℤ} {a b : A} (ha : a ∈ 𝒜 p) (hb : b ∈ 𝒜 q) :
    gradedCommutator 𝒜 a b = a * b - (p * q).negOnePow • (b * a) := by
  rw [gradedCommutator_of_mem_left ha b,
    InternalGrading.koszulTwist_ofDecomposition_apply_of_mem 𝒜 hb p,
    smul_mul_assoc, Units.smul_def, Int.cast_smul_eq_zsmul]

/-- Homogeneous degree closure of `gradedCommutator`: if `a ∈ 𝒜 p` and `b ∈ 𝒜 q`, then
`gradedCommutator 𝒜 a b ∈ 𝒜 (p + q)`. -/
theorem gradedCommutator_mem {𝒜 : ℤ → Submodule R A} [DirectSum.Decomposition 𝒜]
    [SetLike.GradedMul 𝒜] {p q : ℤ} {a b : A} (ha : a ∈ 𝒜 p) (hb : b ∈ 𝒜 q) :
    gradedCommutator 𝒜 a b ∈ 𝒜 (p + q) := by
  rw [gradedCommutator_of_mem ha hb, Units.smul_def]
  refine sub_mem (SetLike.mul_mem_graded ha hb) ?_
  rw [add_comm p q]
  exact zsmul_mem (SetLike.mul_mem_graded hb ha) _

/-- Koszul skew-symmetry of `gradedCommutator` on homogeneous elements `a ∈ 𝒜 p` and `b ∈ 𝒜 q`. -/
theorem gradedCommutator_skew {𝒜 : ℤ → Submodule R A} [DirectSum.Decomposition 𝒜]
    {p q : ℤ} {a b : A} (ha : a ∈ 𝒜 p) (hb : b ∈ 𝒜 q) :
    gradedCommutator 𝒜 b a = -((p * q).negOnePow • gradedCommutator 𝒜 a b) := by
  rw [gradedCommutator_of_mem hb ha, gradedCommutator_of_mem ha hb, smul_sub, smul_smul,
    Int.units_mul_self, one_smul, neg_sub, mul_comm q p]

/-- On an even-degree homogeneous element `a ∈ 𝒜 p`, `gradedCommutator 𝒜 a a = 0`. -/
theorem gradedCommutator_self_of_even {𝒜 : ℤ → Submodule R A} [DirectSum.Decomposition 𝒜]
    {p : ℤ} (hp : Even p) {a : A} (ha : a ∈ 𝒜 p) :
    gradedCommutator 𝒜 a a = 0 := by
  rw [gradedCommutator_of_mem ha ha, Int.negOnePow_even _ (hp.mul_right p), one_smul, sub_self]

/-- On an odd-degree homogeneous element `a ∈ 𝒜 p`, `gradedCommutator 𝒜 a a = 2 • (a * a)`. -/
theorem gradedCommutator_self_of_odd {𝒜 : ℤ → Submodule R A} [DirectSum.Decomposition 𝒜]
    {p : ℤ} (hp : Odd p) {a : A} (ha : a ∈ 𝒜 p) :
    gradedCommutator 𝒜 a a = 2 • (a * a) := by
  rw [gradedCommutator_of_mem ha ha, Int.negOnePow_odd _ (hp.mul hp), Units.neg_smul, one_smul,
    sub_neg_eq_add, two_nsmul]

/-- On the trivial grading concentrated in degree `0`, `gradedCommutator` reduces to the ordinary
ring commutator `a * b - b * a`. -/
@[simp, grind =]
theorem gradedCommutator_trivialGrading (a b : A) :
    gradedCommutator (trivialGrading R A) a b = a * b - b * a := by
  have ha : a ∈ trivialGrading R A 0 := (mem_trivialGrading_iff R A).mpr (Or.inl rfl)
  have hb : b ∈ trivialGrading R A 0 := (mem_trivialGrading_iff R A).mpr (Or.inl rfl)
  rw [gradedCommutator_of_mem ha hb, zero_mul, Int.negOnePow_zero, one_smul]

end GradedCommutator

section GradedCommutatorAssoc

variable {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- **Graded Jacobi identity** for `gradedCommutator` in an associative internally `ℤ`-graded ring
`(A, 𝒜)`: `[a, [b, c]] = [[a, b], c] + (-1)^(p * q) • [b, [a, c]]`. -/
theorem gradedCommutator_jacobi {𝒜 : ℤ → Submodule R A} [DirectSum.Decomposition 𝒜]
    [SetLike.GradedMul 𝒜] {p q r : ℤ} {a b c : A}
    (ha : a ∈ 𝒜 p) (hb : b ∈ 𝒜 q) (hc : c ∈ 𝒜 r) :
    gradedCommutator 𝒜 a (gradedCommutator 𝒜 b c) =
      gradedCommutator 𝒜 (gradedCommutator 𝒜 a b) c +
        (p * q).negOnePow • gradedCommutator 𝒜 b (gradedCommutator 𝒜 a c) := by
  have hab : gradedCommutator 𝒜 a b ∈ 𝒜 (p + q) := gradedCommutator_mem ha hb
  have hbc : gradedCommutator 𝒜 b c ∈ 𝒜 (q + r) := gradedCommutator_mem hb hc
  have hac : gradedCommutator 𝒜 a c ∈ 𝒜 (p + r) := gradedCommutator_mem ha hc
  rw [gradedCommutator_of_mem ha hbc, gradedCommutator_of_mem hab hc,
    gradedCommutator_of_mem hb hac, gradedCommutator_of_mem hb hc, gradedCommutator_of_mem ha hb,
    gradedCommutator_of_mem ha hc]
  simp only [mul_sub, sub_mul, mul_units_smul_right, units_smul_mul_left, smul_sub, smul_smul,
    mul_assoc]
  have hs1 : (p * (q + r)).negOnePow * (q * r).negOnePow = ((p + q) * r + p * q).negOnePow := by
    rw [← Int.negOnePow_add, Int.negOnePow_eq_iff]; exact ⟨0, by ring⟩
  have hs2 : ((p + q) * r).negOnePow * (p * q).negOnePow = ((p + q) * r + p * q).negOnePow := by
    rw [← Int.negOnePow_add]
  have hs3 : (p * q).negOnePow * (p * r).negOnePow = (p * (q + r)).negOnePow := by
    rw [← Int.negOnePow_add, Int.negOnePow_eq_iff]; exact ⟨0, by ring⟩
  have hs4 : (p * q).negOnePow * (q * (p + r)).negOnePow = (q * r).negOnePow := by
    rw [← Int.negOnePow_add, Int.negOnePow_eq_iff]; exact ⟨p * q, by ring⟩
  have hs5 : (p * q).negOnePow * ((q * (p + r)).negOnePow * (p * r).negOnePow) =
      ((p + q) * r).negOnePow := by
    rw [← Int.negOnePow_add, ← Int.negOnePow_add, Int.negOnePow_eq_iff]; exact ⟨p * q, by ring⟩
  rw [hs1, hs2, hs3, hs4, hs5]
  abel

/-- Differential graded Leibniz identity for `gradedCommutator` on a nonunital DG algebra
`(A, 𝒜, d)`: `d [a, b]_gr = [d a, b]_gr + (-1)^p • [a, d b]_gr` for `a ∈ 𝒜 p` and arbitrary
`b : A`. -/
theorem IsNonUnitalDGAlgebra.leibniz_gradedCommutator {𝒜 : ℤ → Submodule R A}
    [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜] {d : A →ₗ[R] A}
    (hA : IsNonUnitalDGAlgebra 𝒜 d) {p : ℤ} {a : A} (ha : a ∈ 𝒜 p) (b : A) :
    d (gradedCommutator 𝒜 a b) =
      gradedCommutator 𝒜 (d a) b + p.negOnePow • gradedCommutator 𝒜 a (d b) := by
  induction b using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, smul_add, hx, hy]
    abel
  | @homogeneous q b =>
    obtain ⟨b, hb⟩ := b
    rw [gradedCommutator_of_mem ha hb, gradedCommutator_of_mem (hA.map_mem ha) hb,
      gradedCommutator_of_mem ha (hA.map_mem hb), map_sub, hA.leibniz ha b,
      Units.smul_def (p * q).negOnePow, map_zsmul, ← Units.smul_def, hA.leibniz hb a,
      smul_add, smul_sub, smul_smul, smul_smul]
    have h1 : (p * q).negOnePow * q.negOnePow = ((p + 1) * q).negOnePow := by
      rw [← Int.negOnePow_add, Int.negOnePow_eq_iff]; exact ⟨0, by ring⟩
    have h2 : p.negOnePow * (p * (q + 1)).negOnePow = (p * q).negOnePow := by
      rw [← Int.negOnePow_add, Int.negOnePow_eq_iff]; exact ⟨p, by ring⟩
    rw [h1, h2]
    abel

end GradedCommutatorAssoc

section GradedCommutatorUnital

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- The graded commutator with `1` on the left vanishes identically. -/
@[simp, grind =]
theorem gradedCommutator_one_left {𝒜 : ℤ → Submodule R A} [DirectSum.Decomposition 𝒜]
    [SetLike.GradedOne 𝒜] (b : A) : gradedCommutator 𝒜 (1 : A) b = 0 := by
  induction b using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy, add_zero]
  | @homogeneous q b =>
    rw [gradedCommutator_of_mem (SetLike.one_mem_graded 𝒜) b.2, zero_mul, Int.negOnePow_zero,
      one_smul, one_mul, mul_one, sub_self]

/-- The graded commutator with `1` on the right vanishes identically. -/
@[simp, grind =]
theorem gradedCommutator_one_right {𝒜 : ℤ → Submodule R A} [DirectSum.Decomposition 𝒜]
    [SetLike.GradedOne 𝒜] (a : A) : gradedCommutator 𝒜 a (1 : A) = 0 := by
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add x y hx hy => rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
  | @homogeneous p a =>
    rw [gradedCommutator_of_mem a.2 (SetLike.one_mem_graded 𝒜), mul_zero, Int.negOnePow_zero,
      one_smul, mul_one, one_mul, sub_self]

/-- The graded commutator with a scalar `algebraMap R A r` on the left vanishes identically. -/
@[simp, grind =]
theorem gradedCommutator_algebraMap_left {𝒜 : ℤ → Submodule R A} [DirectSum.Decomposition 𝒜]
    [SetLike.GradedOne 𝒜] (r : R) (b : A) :
    gradedCommutator 𝒜 (algebraMap R A r) b = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply, gradedCommutator_one_left,
    smul_zero]

/-- The graded commutator with a scalar `algebraMap R A r` on the right vanishes identically. -/
@[simp, grind =]
theorem gradedCommutator_algebraMap_right {𝒜 : ℤ → Submodule R A} [DirectSum.Decomposition 𝒜]
    [SetLike.GradedOne 𝒜] (a : A) (r : R) :
    gradedCommutator 𝒜 a (algebraMap R A r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, gradedCommutator_one_right, smul_zero]

/-- The bilinear map `gradedCommutator 𝒜` vanishes identically if and only if homogeneous elements
of `𝒜` satisfy Koszul graded commutativity. -/
@[simp, grind =]
theorem gradedCommutator_eq_zero_iff {𝒜 : ℤ → Submodule R A} [DirectSum.Decomposition 𝒜] :
    gradedCommutator 𝒜 = 0 ↔
      ∀ (p q : ℤ) (a b : A), a ∈ 𝒜 p → b ∈ 𝒜 q → a * b = (p * q).negOnePow • (b * a) := by
  constructor
  · intro h p q a b ha hb
    have h0 : gradedCommutator 𝒜 a b = 0 := by
      simpa using LinearMap.congr_fun (LinearMap.congr_fun h a) b
    rw [gradedCommutator_of_mem ha hb, sub_eq_zero] at h0
    exact h0
  · intro h
    refine (InternalGrading.ofDecomposition 𝒜).linearMap_ext fun p a ha ↦ ?_
    refine (InternalGrading.ofDecomposition 𝒜).linearMap_ext fun q b hb ↦ ?_
    have ha' : a ∈ 𝒜 p := by rwa [InternalGrading.ofDecomposition_piece] at ha
    have hb' : b ∈ 𝒜 q := by rwa [InternalGrading.ofDecomposition_piece] at hb
    simp [gradedCommutator_of_mem ha' hb', h p q a b ha' hb']

/-- Differential graded Leibniz identity for `gradedCommutator` on a unital DG algebra
`(A, 𝒜, d)`: `d [a, b]_gr = [d a, b]_gr + (-1)^p • [a, d b]_gr` for `a ∈ 𝒜 p` and arbitrary
`b : A`. Named `leibniz_gradedCommutator` to avoid colliding with
`TauCeti.IsDGAlgebra.map_gradedCommutator` in
`PaperLib.NoncommutativeGeometry.UniversalDifferential.KaroubiComplex`. -/
theorem IsDGAlgebra.leibniz_gradedCommutator {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜]
    {d : A →ₗ[R] A} (hA : IsDGAlgebra 𝒜 d) {p : ℤ} {a : A} (ha : a ∈ 𝒜 p) (b : A) :
    d (gradedCommutator 𝒜 a b) =
      gradedCommutator 𝒜 (d a) b + p.negOnePow • gradedCommutator 𝒜 a (d b) :=
  hA.toIsNonUnitalDGAlgebra.leibniz_gradedCommutator ha b

end GradedCommutatorUnital

/-! ### 2. Shifted graded & differential graded Lie algebras and modules -/

section GradedLieAlgebra

variable {R L : Type*} [CommSemiring R] [AddCommGroup L] [Module R L]

/-- A **graded Lie algebra of degree `s`** on an internally `ℤ`-graded `R`-module `(L, ℒ)`:
a bilinear bracket `bracket : L →ₗ[R] L →ₗ[R] L` of degree `s` (`ℒ p × ℒ q → ℒ (p + q + s)`)
satisfying Koszul skew-symmetry and the graded Jacobi identity with shifted degrees `p + s`. -/
class IsGradedLieAlgebra (ℒ : ℤ → Submodule R L) (s : ℤ) (bracket : L →ₗ[R] L →ₗ[R] L) :
    Prop where
  /-- The bracket shifts homogeneous degrees by `s`. -/
  bracket_mem : ∀ ⦃p q : ℤ⦄ ⦃x y : L⦄, x ∈ ℒ p → y ∈ ℒ q → bracket x y ∈ ℒ (p + q + s)
  /-- Koszul skew-symmetry with shifted degrees `p + s`, `q + s`. -/
  skew : ∀ ⦃p q : ℤ⦄ ⦃x y : L⦄, x ∈ ℒ p → y ∈ ℒ q →
    bracket y x = -(((p + s) * (q + s)).negOnePow • bracket x y)
  /-- Graded Jacobi identity in derivation form with shifted degrees. -/
  jacobi : ∀ ⦃p q r : ℤ⦄ ⦃x y z : L⦄, x ∈ ℒ p → y ∈ ℒ q → z ∈ ℒ r →
    bracket x (bracket y z) =
      bracket (bracket x y) z + ((p + s) * (q + s)).negOnePow • bracket y (bracket x z)

/-- Characterization of `IsGradedLieAlgebra` by degree shift, Koszul skew-symmetry, and Jacobi. -/
@[simp, grind =]
theorem isGradedLieAlgebra_iff {ℒ : ℤ → Submodule R L} {s : ℤ} {bracket : L →ₗ[R] L →ₗ[R] L} :
    IsGradedLieAlgebra ℒ s bracket ↔
      (∀ ⦃p q : ℤ⦄ ⦃x y : L⦄, x ∈ ℒ p → y ∈ ℒ q → bracket x y ∈ ℒ (p + q + s)) ∧
      (∀ ⦃p q : ℤ⦄ ⦃x y : L⦄, x ∈ ℒ p → y ∈ ℒ q →
        bracket y x = -(((p + s) * (q + s)).negOnePow • bracket x y)) ∧
      (∀ ⦃p q r : ℤ⦄ ⦃x y z : L⦄, x ∈ ℒ p → y ∈ ℒ q → z ∈ ℒ r →
        bracket x (bracket y z) =
          bracket (bracket x y) z + ((p + s) * (q + s)).negOnePow • bracket y (bracket x z)) :=
  ⟨fun h ↦ ⟨h.bracket_mem, h.skew, h.jacobi⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- Every `ℤ`-graded module equipped with the zero bracket is a graded Lie algebra of any degree
`s`. -/
theorem isGradedLieAlgebra_zero (ℒ : ℤ → Submodule R L) (s : ℤ) :
    IsGradedLieAlgebra ℒ s (0 : L →ₗ[R] L →ₗ[R] L) where
  bracket_mem {_ _ _ _} _ _ := zero_mem _
  skew {_ _ _ _} _ _ := by simp
  jacobi {_ _ _ _ _ _} _ _ _ := by simp

namespace IsGradedLieAlgebra

variable {ℒ : ℤ → Submodule R L} {s : ℤ} {bracket : L →ₗ[R] L →ₗ[R] L}

/-- Cyclic-sum form of the graded Jacobi identity for a degree-`s` graded Lie algebra. -/
theorem jacobi_cyclic (hL : IsGradedLieAlgebra ℒ s bracket) {p q r : ℤ} {x y z : L}
    (hx : x ∈ ℒ p) (hy : y ∈ ℒ q) (hz : z ∈ ℒ r) :
    ((p + s) * (r + s)).negOnePow • bracket x (bracket y z) +
      ((q + s) * (p + s)).negOnePow • bracket y (bracket z x) +
      ((r + s) * (q + s)).negOnePow • bracket z (bracket x y) = 0 := by
  rw [hL.jacobi hx hy hz, hL.skew hx hz, map_neg, LinearMap.map_smul_of_tower,
    hL.skew (hL.bracket_mem hx hy) hz]
  simp only [smul_add, smul_neg, smul_smul]
  have h1 : ((q + s) * (p + s)).negOnePow * ((p + s) * (r + s)).negOnePow =
      ((p + s) * (r + s)).negOnePow * ((p + s) * (q + s)).negOnePow := by
    rw [mul_comm (q + s) (p + s), mul_comm]
  have h2 : ((r + s) * (q + s)).negOnePow * (((p + q + s) + s) * (r + s)).negOnePow =
      ((p + s) * (r + s)).negOnePow := by
    rw [← Int.negOnePow_add, Int.negOnePow_eq_iff]
    exact ⟨(r + s) * (q + s), by ring⟩
  rw [h1, h2]
  abel

/-- On a decomposed module, the graded Jacobi identity extends to arbitrary right inputs `z : L`. -/
theorem jacobi_of_decomposition [DirectSum.Decomposition ℒ] (hL : IsGradedLieAlgebra ℒ s bracket)
    {p q : ℤ} {x y : L} (hx : x ∈ ℒ p) (hy : y ∈ ℒ q) (z : L) :
    bracket x (bracket y z) =
      bracket (bracket x y) z + ((p + s) * (q + s)).negOnePow • bracket y (bracket x z) := by
  induction z using DirectSum.Decomposition.inductionOn ℒ with
  | zero => simp
  | add u v hu hv =>
    simp only [map_add, smul_add, hu, hv]
    abel
  | @homogeneous r z => exact hL.jacobi hx hy z.2

end IsGradedLieAlgebra

/-- A **differential graded Lie algebra of degree `s`**: a graded Lie algebra `(ℒ, s, bracket)`
equipped with a degree-`+1` square-zero differential `d` satisfying the Koszul-signed Leibniz rule
`d [x, y] = [d x, y] + (-1)^(p + s) • [x, d y]` for `x ∈ ℒ p` and arbitrary `y : L`. -/
class IsDGLieAlgebra (ℒ : ℤ → Submodule R L) (s : ℤ) (bracket : L →ₗ[R] L →ₗ[R] L)
    (d : L →ₗ[R] L) : Prop extends IsGradedLieAlgebra ℒ s bracket where
  /-- The differential raises homogeneous degree by `1`. -/
  map_mem : ∀ ⦃p : ℤ⦄ ⦃x : L⦄, x ∈ ℒ p → d x ∈ ℒ (p + 1)
  /-- The differential squares to zero. -/
  sq_zero (x : L) : d (d x) = 0
  /-- Koszul-signed Leibniz rule for the differential on the bracket. -/
  leibniz : ∀ ⦃p : ℤ⦄ ⦃x : L⦄, x ∈ ℒ p → ∀ y : L,
    d (bracket x y) = bracket (d x) y + (p + s).negOnePow • bracket x (d y)

/-- Characterization of `IsDGLieAlgebra` by `IsGradedLieAlgebra`, degree shift `+1`, `d² = 0`, and
the graded Leibniz rule. -/
@[simp, grind =]
theorem isDGLieAlgebra_iff {ℒ : ℤ → Submodule R L} {s : ℤ} {bracket : L →ₗ[R] L →ₗ[R] L}
    {d : L →ₗ[R] L} :
    IsDGLieAlgebra ℒ s bracket d ↔
      IsGradedLieAlgebra ℒ s bracket ∧
      (∀ ⦃p : ℤ⦄ ⦃x : L⦄, x ∈ ℒ p → d x ∈ ℒ (p + 1)) ∧
      (∀ x : L, d (d x) = 0) ∧
      (∀ ⦃p : ℤ⦄ ⦃x : L⦄, x ∈ ℒ p → ∀ y : L,
        d (bracket x y) = bracket (d x) y + (p + s).negOnePow • bracket x (d y)) :=
  ⟨fun h ↦ ⟨h.toIsGradedLieAlgebra, h.map_mem, h.sq_zero, h.leibniz⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦
      { toIsGradedLieAlgebra := h₁, map_mem := h₂, sq_zero := h₃, leibniz := h₄ }⟩

/-- Any graded Lie algebra with zero differential is a differential graded Lie algebra. -/
theorem isDGLieAlgebra_zero {ℒ : ℤ → Submodule R L} {s : ℤ} {bracket : L →ₗ[R] L →ₗ[R] L}
    (hL : IsGradedLieAlgebra ℒ s bracket) : IsDGLieAlgebra ℒ s bracket (0 : L →ₗ[R] L) where
  __ := hL
  map_mem {_ _} _ := zero_mem _
  sq_zero _ := rfl
  leibniz {_ _} _ _ := by simp

namespace IsDGLieAlgebra

variable {ℒ : ℤ → Submodule R L} {s : ℤ} {bracket : L →ₗ[R] L →ₗ[R] L} {d : L →ₗ[R] L}

/-- The differential of a DG Lie algebra is homogeneous of degree `1`. -/
theorem isHomogeneous_d (hL : IsDGLieAlgebra ℒ s bracket d) :
    LinearMap.IsHomogeneous d ℒ ℒ 1 :=
  LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ hL.map_mem hx

/-- Against a cycle `d y = 0` on the right, `d [x, y] = [d x, y]` for every `x : L`. -/
theorem leibniz_of_map_eq_zero [DirectSum.Decomposition ℒ] (hL : IsDGLieAlgebra ℒ s bracket d)
    (x : L) {y : L} (hy : d y = 0) : d (bracket x y) = bracket (d x) y := by
  induction x using DirectSum.Decomposition.inductionOn ℒ with
  | zero => simp
  | add u v hu hv =>
    simp only [map_add, LinearMap.add_apply, hu, hv]
  | @homogeneous p x => simp [hL.leibniz x.2 y, hy]

/-- Cycles `ker d` in a DG Lie algebra are closed under the Lie bracket. -/
theorem bracket_mem_ker [DirectSum.Decomposition ℒ] (hL : IsDGLieAlgebra ℒ s bracket d)
    {x y : L} (hx : x ∈ _root_.LinearMap.ker d) (hy : y ∈ _root_.LinearMap.ker d) :
    bracket x y ∈ _root_.LinearMap.ker d := by
  rw [_root_.LinearMap.mem_ker] at hx hy ⊢
  rw [hL.leibniz_of_map_eq_zero x hy, hx, map_zero, LinearMap.zero_apply]

/-- Left ideal closure of boundaries inside cycles: `[d u, y] ∈ range d` when `d y = 0`. -/
theorem bracket_mem_range_left [DirectSum.Decomposition ℒ] (hL : IsDGLieAlgebra ℒ s bracket d)
    {x y : L} (hx : x ∈ _root_.LinearMap.range d) (hy : y ∈ _root_.LinearMap.ker d) :
    bracket x y ∈ _root_.LinearMap.range d := by
  obtain ⟨u, rfl⟩ := hx
  exact ⟨bracket u y, hL.leibniz_of_map_eq_zero u (_root_.LinearMap.mem_ker.mp hy)⟩

/-- Right ideal closure of boundaries inside cycles: `[x, d v] ∈ range d` when `d x = 0`. -/
theorem bracket_mem_range_right [DirectSum.Decomposition ℒ] (hL : IsDGLieAlgebra ℒ s bracket d)
    {x y : L} (hx : x ∈ _root_.LinearMap.ker d) (hy : y ∈ _root_.LinearMap.range d) :
    bracket x y ∈ _root_.LinearMap.range d := by
  classical
  obtain ⟨v, rfl⟩ := hy
  rw [← DirectSum.sum_support_decompose ℒ x, map_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun p _ ↦ ?_
  have hxp : (DirectSum.decompose ℒ x p : L) ∈ ℒ p := (DirectSum.decompose ℒ x p).2
  have hdx : d (DirectSum.decompose ℒ x p : L) = 0 := by
    rw [hL.isHomogeneous_d.map_decompose p x, _root_.LinearMap.mem_ker.mp hx]
    simp
  refine ⟨(p + s).negOnePow • bracket (DirectSum.decompose ℒ x p : L) v, ?_⟩
  rw [LinearMap.map_smul_of_tower, hL.leibniz hxp v, hdx, map_zero, LinearMap.zero_apply,
    zero_add, negOnePow_smul_negOnePow_smul]

end IsDGLieAlgebra

end GradedLieAlgebra

section AssocDGLie

variable {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Every associative internally `ℤ`-graded ring `(A, 𝒜)` is a graded Lie algebra of degree `0`
under `gradedCommutator 𝒜`. -/
theorem isGradedLieAlgebra_gradedCommutator (𝒜 : ℤ → Submodule R A)
    [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜] :
    IsGradedLieAlgebra 𝒜 0 (gradedCommutator 𝒜) where
  bracket_mem {_ _ _ _} ha hb := by simpa only [add_zero] using gradedCommutator_mem ha hb
  skew {_ _ _ _} ha hb := by simpa only [add_zero] using gradedCommutator_skew ha hb
  jacobi {_ _ _ _ _ _} ha hb hc := by
    simpa only [add_zero] using gradedCommutator_jacobi ha hb hc

/-- Every nonunital differential graded algebra `(A, 𝒜, d)` is a differential graded Lie algebra of
degree `0` under `gradedCommutator 𝒜`. -/
theorem IsNonUnitalDGAlgebra.isDGLieAlgebra_gradedCommutator {𝒜 : ℤ → Submodule R A}
    [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜] {d : A →ₗ[R] A}
    (hA : IsNonUnitalDGAlgebra 𝒜 d) :
    IsDGLieAlgebra 𝒜 0 (gradedCommutator 𝒜) d where
  __ := isGradedLieAlgebra_gradedCommutator 𝒜
  map_mem {_ _} ha := hA.map_mem ha
  sq_zero := hA.sq_zero
  leibniz {_ _} ha b := by simpa only [add_zero] using hA.leibniz_gradedCommutator ha b

/-- Every unital differential graded algebra `(A, 𝒜, d)` is a differential graded Lie algebra of
degree `0` under `gradedCommutator 𝒜`. -/
theorem IsDGAlgebra.isDGLieAlgebra_gradedCommutator {B : Type*} [Ring B] [Algebra R B]
    {ℬ : ℤ → Submodule R B} [GradedAlgebra ℬ] {d : B →ₗ[R] B} (hB : IsDGAlgebra ℬ d) :
    IsDGLieAlgebra ℬ 0 (gradedCommutator ℬ) d :=
  hB.toIsNonUnitalDGAlgebra.isDGLieAlgebra_gradedCommutator

end AssocDGLie

section GradedLieModule

variable {R L M : Type*} [CommSemiring R] [AddCommGroup L] [AddCommGroup M]
  [Module R L] [Module R M]

/-- A **graded Lie module of degree `s`**: an internally `ℤ`-graded `R`-module `(M, ℳ)` equipped
with a bilinear action `act : L →ₗ[R] M →ₗ[R] M` of degree `s` (`ℒ p × ℳ q → ℳ (p + q + s)`)
representing the graded bracket via
`act (bracket x y) m = act x (act y m) - (-1)^((p + s) * (q + s)) • act y (act x m)`. -/
class IsGradedLieModule (ℒ : ℤ → Submodule R L) (s : ℤ) (bracket : L →ₗ[R] L →ₗ[R] L)
    (ℳ : ℤ → Submodule R M) (act : L →ₗ[R] M →ₗ[R] M) : Prop where
  /-- The action shifts degrees by `s`. -/
  act_mem : ∀ ⦃p q : ℤ⦄ ⦃x : L⦄ ⦃m : M⦄, x ∈ ℒ p → m ∈ ℳ q → act x m ∈ ℳ (p + q + s)
  /-- Koszul-signed Lie module representation identity on homogeneous elements. -/
  lie_act : ∀ ⦃p q r : ℤ⦄ ⦃x y : L⦄ ⦃m : M⦄, x ∈ ℒ p → y ∈ ℒ q → m ∈ ℳ r →
    act (bracket x y) m =
      act x (act y m) - ((p + s) * (q + s)).negOnePow • act y (act x m)

/-- Characterization of `IsGradedLieModule`. -/
@[simp, grind =]
theorem isGradedLieModule_iff {ℒ : ℤ → Submodule R L} {s : ℤ} {bracket : L →ₗ[R] L →ₗ[R] L}
    {ℳ : ℤ → Submodule R M} {act : L →ₗ[R] M →ₗ[R] M} :
    IsGradedLieModule ℒ s bracket ℳ act ↔
      (∀ ⦃p q : ℤ⦄ ⦃x : L⦄ ⦃m : M⦄, x ∈ ℒ p → m ∈ ℳ q → act x m ∈ ℳ (p + q + s)) ∧
      (∀ ⦃p q r : ℤ⦄ ⦃x y : L⦄ ⦃m : M⦄, x ∈ ℒ p → y ∈ ℒ q → m ∈ ℳ r →
        act (bracket x y) m =
          act x (act y m) - ((p + s) * (q + s)).negOnePow • act y (act x m)) :=
  ⟨fun h ↦ ⟨h.act_mem, h.lie_act⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- The zero action makes any graded module `(M, ℳ)` a graded Lie module of any degree `s`. -/
theorem isGradedLieModule_zero (ℒ : ℤ → Submodule R L) (s : ℤ) (bracket : L →ₗ[R] L →ₗ[R] L)
    (ℳ : ℤ → Submodule R M) : IsGradedLieModule ℒ s bracket ℳ (0 : L →ₗ[R] M →ₗ[R] M) where
  act_mem {_ _ _ _} _ _ := zero_mem _
  lie_act {_ _ _ _ _ _} _ _ _ := by simp

/-- On a decomposed module `ℳ`, the Lie action identity holds for arbitrary `m : M`. -/
theorem IsGradedLieModule.lie_act_of_decomposition {ℒ : ℤ → Submodule R L} {s : ℤ}
    {bracket : L →ₗ[R] L →ₗ[R] L} {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
    {act : L →ₗ[R] M →ₗ[R] M} (hM : IsGradedLieModule ℒ s bracket ℳ act)
    {p q : ℤ} {x y : L} (hx : x ∈ ℒ p) (hy : y ∈ ℒ q) (m : M) :
    act (bracket x y) m =
      act x (act y m) - ((p + s) * (q + s)).negOnePow • act y (act x m) := by
  induction m using DirectSum.Decomposition.inductionOn ℳ with
  | zero => simp
  | add u v hu hv =>
    simp only [map_add, smul_add, hu, hv]
    abel
  | @homogeneous r m => exact hM.lie_act hx hy m.2

/-- Every graded Lie algebra of degree `s` acts on itself via the adjoint action `bracket`. -/
theorem IsGradedLieAlgebra.isGradedLieModule_adjoint {ℒ : ℤ → Submodule R L} {s : ℤ}
    {bracket : L →ₗ[R] L →ₗ[R] L} (hL : IsGradedLieAlgebra ℒ s bracket) :
    IsGradedLieModule ℒ s bracket ℒ bracket where
  act_mem := hL.bracket_mem
  lie_act {_ _ _ _ _ _} hx hy hm := eq_sub_of_add_eq (hL.jacobi hx hy hm).symm

/-- A **differential graded Lie module of degree `s`** over `(L, ℒ, bracket, dL)`: a graded Lie
module `(M, ℳ, act)` equipped with a degree-`+1` square-zero differential `dM` satisfying
`dM (act x m) = act (dL x) m + (-1)^(p + s) • act x (dM m)` for `x ∈ ℒ p` and arbitrary `m : M`. -/
class IsDGLieModule (ℒ : ℤ → Submodule R L) (s : ℤ) (bracket : L →ₗ[R] L →ₗ[R] L)
    (dL : L →ₗ[R] L) (ℳ : ℤ → Submodule R M) (act : L →ₗ[R] M →ₗ[R] M) (dM : M →ₗ[R] M) :
    Prop extends IsGradedLieModule ℒ s bracket ℳ act where
  /-- The module differential raises homogeneous degree by `1`. -/
  map_mem : ∀ ⦃q : ℤ⦄ ⦃m : M⦄, m ∈ ℳ q → dM m ∈ ℳ (q + 1)
  /-- The module differential squares to zero. -/
  sq_zero (m : M) : dM (dM m) = 0
  /-- Koszul-signed Leibniz rule for the action and differentials. -/
  leibniz : ∀ ⦃p : ℤ⦄ ⦃x : L⦄, x ∈ ℒ p → ∀ m : M,
    dM (act x m) = act (dL x) m + (p + s).negOnePow • act x (dM m)

/-- Characterization of `IsDGLieModule`. -/
@[simp, grind =]
theorem isDGLieModule_iff {ℒ : ℤ → Submodule R L} {s : ℤ} {bracket : L →ₗ[R] L →ₗ[R] L}
    {dL : L →ₗ[R] L} {ℳ : ℤ → Submodule R M} {act : L →ₗ[R] M →ₗ[R] M} {dM : M →ₗ[R] M} :
    IsDGLieModule ℒ s bracket dL ℳ act dM ↔
      IsGradedLieModule ℒ s bracket ℳ act ∧
      (∀ ⦃q : ℤ⦄ ⦃m : M⦄, m ∈ ℳ q → dM m ∈ ℳ (q + 1)) ∧
      (∀ m : M, dM (dM m) = 0) ∧
      (∀ ⦃p : ℤ⦄ ⦃x : L⦄, x ∈ ℒ p → ∀ m : M,
        dM (act x m) = act (dL x) m + (p + s).negOnePow • act x (dM m)) :=
  ⟨fun h ↦ ⟨h.toIsGradedLieModule, h.map_mem, h.sq_zero, h.leibniz⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦
      { toIsGradedLieModule := h₁, map_mem := h₂, sq_zero := h₃, leibniz := h₄ }⟩

/-- Every differential graded Lie algebra is a differential graded Lie module over itself via the
adjoint action. -/
theorem IsDGLieAlgebra.isDGLieModule_adjoint {ℒ : ℤ → Submodule R L} {s : ℤ}
    {bracket : L →ₗ[R] L →ₗ[R] L} {d : L →ₗ[R] L} (hL : IsDGLieAlgebra ℒ s bracket d) :
    IsDGLieModule ℒ s bracket d ℒ bracket d where
  __ := hL.toIsGradedLieAlgebra.isGradedLieModule_adjoint
  map_mem := hL.map_mem
  sq_zero := hL.sq_zero
  leibniz := hL.leibniz

/-- The action of a cycle on a cycle in a DG Lie module is a cycle. -/
theorem IsDGLieModule.act_mem_ker {ℒ : ℤ → Submodule R L} [DirectSum.Decomposition ℒ] {s : ℤ}
    {bracket : L →ₗ[R] L →ₗ[R] L} {dL : L →ₗ[R] L} {ℳ : ℤ → Submodule R M}
    {act : L →ₗ[R] M →ₗ[R] M} {dM : M →ₗ[R] M}
    (hM : IsDGLieModule ℒ s bracket dL ℳ act dM) {x : L} {m : M}
    (hx : x ∈ _root_.LinearMap.ker dL) (hm : m ∈ _root_.LinearMap.ker dM) :
    act x m ∈ _root_.LinearMap.ker dM := by
  have hleib : ∀ u : L, dM (act u m) = act (dL u) m := fun u ↦ by
    induction u using DirectSum.Decomposition.inductionOn ℒ with
    | zero => simp
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | @homogeneous p a => simp [hM.leibniz a.2 m, _root_.LinearMap.mem_ker.mp hm]
  rw [_root_.LinearMap.mem_ker, hleib x, _root_.LinearMap.mem_ker.mp hx, map_zero,
    LinearMap.zero_apply]

end GradedLieModule

/-! ### 3. Graded cyclic quotients and descended differentials -/

section GradedCyclicQuotient

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- The `R`-submodule `[A, A]_gr` spanned by all graded commutators `gradedCommutator 𝒜 a b`.
Named `gradedCommutatorSpan` to avoid colliding with `TauCeti.gradedCommutatorSubmodule` in
`PaperLib.NoncommutativeGeometry.UniversalDifferential.KaroubiComplex`; proved equal to the
homogeneous commutator span in `gradedCommutatorSpan_eq_span_homogeneous`. -/
noncomputable def gradedCommutatorSpan (𝒜 : ℤ → Submodule R A) [DirectSum.Decomposition 𝒜] :
    Submodule R A :=
  Submodule.span R (Set.range fun p : A × A ↦ gradedCommutator 𝒜 p.1 p.2)

/-- Explicit `Submodule.span` formula for `gradedCommutatorSpan`. -/
theorem gradedCommutatorSpan_def (𝒜 : ℤ → Submodule R A) [DirectSum.Decomposition 𝒜] :
    gradedCommutatorSpan 𝒜 =
      Submodule.span R (Set.range fun p : A × A ↦ gradedCommutator 𝒜 p.1 p.2) :=
  rfl

/-- Every graded commutator lies in `gradedCommutatorSpan 𝒜`. -/
theorem gradedCommutator_mem_span {𝒜 : ℤ → Submodule R A} [DirectSum.Decomposition 𝒜] (a b : A) :
    gradedCommutator 𝒜 a b ∈ gradedCommutatorSpan 𝒜 :=
  Submodule.subset_span ⟨(a, b), rfl⟩

/-- Every homogeneous Koszul commutator `a * b - (-1)^(p * q) • (b * a)` lies in
`gradedCommutatorSpan 𝒜`. -/
theorem mul_sub_negOnePow_mem_gradedCommutatorSpan {𝒜 : ℤ → Submodule R A}
    [DirectSum.Decomposition 𝒜] {p q : ℤ} {a b : A} (ha : a ∈ 𝒜 p) (hb : b ∈ 𝒜 q) :
    a * b - (p * q).negOnePow • (b * a) ∈ gradedCommutatorSpan 𝒜 := by
  rw [← gradedCommutator_of_mem ha hb]
  exact gradedCommutator_mem_span a b

/-- `f : A →ₗ[R] M` kills `gradedCommutatorSpan 𝒜` iff it kills every `gradedCommutator 𝒜 a b`. -/
@[simp, grind =]
theorem gradedCommutatorSpan_le_ker_iff {𝒜 : ℤ → Submodule R A} [DirectSum.Decomposition 𝒜]
    {M : Type*} [AddCommGroup M] [Module R M] (f : A →ₗ[R] M) :
    gradedCommutatorSpan 𝒜 ≤ _root_.LinearMap.ker f ↔
      ∀ a b : A, f (gradedCommutator 𝒜 a b) = 0 := by
  rw [gradedCommutatorSpan_def, Submodule.span_le, Set.range_subset_iff]
  exact ⟨fun h a b ↦ _root_.LinearMap.mem_ker.mp (h (a, b)), fun h ⟨a, b⟩ ↦ h a b⟩

/-- `f : A →ₗ[R] M` kills `gradedCommutatorSpan 𝒜` iff it is Koszul graded-tracial on homogeneous
elements. -/
theorem gradedCommutatorSpan_le_ker_iff_homogeneous {𝒜 : ℤ → Submodule R A}
    [DirectSum.Decomposition 𝒜] {M : Type*} [AddCommGroup M] [Module R M] (f : A →ₗ[R] M) :
    gradedCommutatorSpan 𝒜 ≤ _root_.LinearMap.ker f ↔
      ∀ ⦃p q : ℤ⦄ ⦃a b : A⦄, a ∈ 𝒜 p → b ∈ 𝒜 q →
        f (a * b) = (p * q).negOnePow • f (b * a) := by
  rw [gradedCommutatorSpan_le_ker_iff]
  constructor
  · intro h p q a b ha hb
    have h0 := h a b
    rw [gradedCommutator_of_mem ha hb, map_sub, Units.smul_def, map_zsmul, sub_eq_zero,
      ← Units.smul_def] at h0
    exact h0
  · intro h a b
    induction a using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | @homogeneous p a =>
      induction b using DirectSum.Decomposition.inductionOn 𝒜 with
      | zero => simp
      | add u v hu hv => simp [hu, hv]
      | @homogeneous q b =>
        rw [gradedCommutator_of_mem a.2 b.2, map_sub, Units.smul_def, map_zsmul,
          ← Units.smul_def, h a.2 b.2, sub_self]

/-- `gradedCommutatorSpan 𝒜` coincides with the `R`-span of homogeneous Koszul commutators. -/
theorem gradedCommutatorSpan_eq_span_homogeneous (𝒜 : ℤ → Submodule R A)
    [DirectSum.Decomposition 𝒜] :
    gradedCommutatorSpan 𝒜 =
      Submodule.span R {z | ∃ p q a b, a ∈ 𝒜 p ∧ b ∈ 𝒜 q ∧
        a * b - (p * q).negOnePow • (b * a) = z} := by
  refine le_antisymm ?_ ?_
  · rw [gradedCommutatorSpan_def, Submodule.span_le, Set.range_subset_iff]
    rintro ⟨a, b⟩
    change gradedCommutator 𝒜 a b ∈ _
    induction a using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | add x y hx hy => rw [map_add, LinearMap.add_apply]; exact add_mem hx hy
    | @homogeneous p a =>
      induction b using DirectSum.Decomposition.inductionOn 𝒜 with
      | zero => simp
      | add u v hu hv => rw [map_add]; exact add_mem hu hv
      | @homogeneous q b =>
        rw [gradedCommutator_of_mem a.2 b.2]
        exact Submodule.subset_span ⟨p, q, a, b, a.2, b.2, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨p, q, a, b, ha, hb, rfl⟩
    exact mul_sub_negOnePow_mem_gradedCommutatorSpan ha hb

/-- On the trivial grading `trivialGrading R A`, `gradedCommutatorSpan` equals the ordinary
ungraded commutator submodule `TauCeti.commutatorSubmodule R A`. -/
@[simp]
theorem gradedCommutatorSpan_trivialGrading :
    gradedCommutatorSpan (trivialGrading R A) = commutatorSubmodule R A := by
  refine le_antisymm ?_ ?_
  · rw [gradedCommutatorSpan_def, Submodule.span_le, Set.range_subset_iff]
    rintro ⟨a, b⟩
    change gradedCommutator (trivialGrading R A) a b ∈ commutatorSubmodule R A
    rw [gradedCommutator_trivialGrading]
    exact mul_sub_mul_mem_commutatorSubmodule R A a b
  · rw [← Submodule.ker_mkQ (gradedCommutatorSpan (trivialGrading R A)),
      commutatorSubmodule_le_ker_iff]
    intro a b
    rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      ← gradedCommutator_trivialGrading (R := R)]
    exact gradedCommutator_mem_span a b

/-- The **graded cyclic quotient** `A_♮ := A ⧸ gradedCommutatorSpan 𝒜`. -/
abbrev gradedCyclicQuotient (𝒜 : ℤ → Submodule R A) [DirectSum.Decomposition 𝒜] :=
  A ⧸ gradedCommutatorSpan 𝒜

namespace gradedCyclicQuotient

/-- The canonical surjective `R`-linear quotient projection `A →ₗ[R] gradedCyclicQuotient 𝒜`. -/
noncomputable def mk (𝒜 : ℤ → Submodule R A) [DirectSum.Decomposition 𝒜] :
    A →ₗ[R] gradedCyclicQuotient 𝒜 :=
  (gradedCommutatorSpan 𝒜).mkQ

/-- Definitional formula for `gradedCyclicQuotient.mk`. -/
theorem mk_def (𝒜 : ℤ → Submodule R A) [DirectSum.Decomposition 𝒜] :
    mk 𝒜 = (gradedCommutatorSpan 𝒜).mkQ := rfl

/-- Surjectivity of `gradedCyclicQuotient.mk 𝒜`. -/
theorem mk_surjective (𝒜 : ℤ → Submodule R A) [DirectSum.Decomposition 𝒜] :
    Function.Surjective (mk 𝒜) := Submodule.mkQ_surjective _

/-- The kernel of `gradedCyclicQuotient.mk 𝒜` is `gradedCommutatorSpan 𝒜`. -/
@[simp, grind =]
theorem ker_mk (𝒜 : ℤ → Submodule R A) [DirectSum.Decomposition 𝒜] :
    _root_.LinearMap.ker (mk 𝒜) = gradedCommutatorSpan 𝒜 := Submodule.ker_mkQ _

/-- `mk 𝒜 a = 0` iff `a ∈ gradedCommutatorSpan 𝒜`. -/
@[simp, grind =]
theorem mk_eq_zero_iff {𝒜 : ℤ → Submodule R A} [DirectSum.Decomposition 𝒜] {a : A} :
    mk 𝒜 a = 0 ↔ a ∈ gradedCommutatorSpan 𝒜 := Submodule.Quotient.mk_eq_zero _

/-- Koszul graded-commutativity of homogeneous products inside `gradedCyclicQuotient 𝒜`. -/
theorem mk_mul_comm {𝒜 : ℤ → Submodule R A} [DirectSum.Decomposition 𝒜] {p q : ℤ} {a b : A}
    (ha : a ∈ 𝒜 p) (hb : b ∈ 𝒜 q) :
    mk 𝒜 (a * b) = (p * q).negOnePow • mk 𝒜 (b * a) := by
  rw [Units.smul_def, ← map_zsmul, ← sub_eq_zero, ← map_sub, mk_eq_zero_iff, ← Units.smul_def]
  exact mul_sub_negOnePow_mem_gradedCommutatorSpan ha hb

/-- Extensionality for linear maps out of `gradedCyclicQuotient 𝒜`. -/
@[ext]
theorem hom_ext {𝒜 : ℤ → Submodule R A} [DirectSum.Decomposition 𝒜] {M : Type*}
    [AddCommMonoid M] [Module R M] {f g : gradedCyclicQuotient 𝒜 →ₗ[R] M}
    (h : ∀ a : A, f (mk 𝒜 a) = g (mk 𝒜 a)) : f = g :=
  LinearMap.ext fun x ↦ by obtain ⟨a, rfl⟩ := mk_surjective 𝒜 x; exact h a

/-- Universal descent of a graded-tracial `R`-linear map `f : A →ₗ[R] M` to
`gradedCyclicQuotient 𝒜`. -/
noncomputable def lift {𝒜 : ℤ → Submodule R A} [DirectSum.Decomposition 𝒜] {M : Type*}
    [AddCommGroup M] [Module R M] (f : A →ₗ[R] M)
    (hf : ∀ ⦃p q : ℤ⦄ ⦃a b : A⦄, a ∈ 𝒜 p → b ∈ 𝒜 q → f (a * b) = (p * q).negOnePow • f (b * a)) :
    gradedCyclicQuotient 𝒜 →ₗ[R] M :=
  (gradedCommutatorSpan 𝒜).liftQ f ((gradedCommutatorSpan_le_ker_iff_homogeneous f).mpr hf)

/-- Definitional formula for `gradedCyclicQuotient.lift`. -/
theorem lift_def {𝒜 : ℤ → Submodule R A} [DirectSum.Decomposition 𝒜] {M : Type*} [AddCommGroup M]
    [Module R M] (f : A →ₗ[R] M)
    (hf : ∀ ⦃p q : ℤ⦄ ⦃a b : A⦄, a ∈ 𝒜 p → b ∈ 𝒜 q → f (a * b) = (p * q).negOnePow • f (b * a)) :
    lift f hf =
      (gradedCommutatorSpan 𝒜).liftQ f ((gradedCommutatorSpan_le_ker_iff_homogeneous f).mpr hf) :=
  rfl

/-- Evaluation of `gradedCyclicQuotient.lift f hf` on `gradedCyclicQuotient.mk 𝒜 a`. -/
@[simp, grind =]
theorem lift_mk {𝒜 : ℤ → Submodule R A} [DirectSum.Decomposition 𝒜] {M : Type*} [AddCommGroup M]
    [Module R M] (f : A →ₗ[R] M)
    (hf : ∀ ⦃p q : ℤ⦄ ⦃a b : A⦄, a ∈ 𝒜 p → b ∈ 𝒜 q → f (a * b) = (p * q).negOnePow • f (b * a))
    (a : A) : lift f hf (mk 𝒜 a) = f a := rfl

end gradedCyclicQuotient

/-- Canonical `R`-linear equivalence identifying `gradedCyclicQuotient (trivialGrading R A)` with
`TauCeti.cyclicQuotient R A`. -/
noncomputable def gradedCyclicQuotientTrivialEquiv :
    gradedCyclicQuotient (trivialGrading R A) ≃ₗ[R] cyclicQuotient R A :=
  Submodule.quotEquivOfEq _ _ gradedCommutatorSpan_trivialGrading

/-- Evaluation of `gradedCyclicQuotientTrivialEquiv` on a quotient class. -/
@[simp, grind =]
theorem gradedCyclicQuotientTrivialEquiv_mk (a : A) :
    gradedCyclicQuotientTrivialEquiv (gradedCyclicQuotient.mk (trivialGrading R A) a) =
      (commutatorSubmodule R A).mkQ a := rfl

end GradedCyclicQuotient

section ReducedGradedCyclicQuotient

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- The **reduced graded cyclic quotient** `Ā_♮ := A ⧸ (range (Algebra.linearMap R A) ⊔ [A, A]_gr)`.
-/
abbrev reducedGradedCyclicQuotient (𝒜 : ℤ → Submodule R A) [DirectSum.Decomposition 𝒜] :=
  A ⧸ (_root_.LinearMap.range (Algebra.linearMap R A) ⊔ gradedCommutatorSpan 𝒜)

namespace reducedGradedCyclicQuotient

/-- Canonical surjective `R`-linear projection `A →ₗ[R] reducedGradedCyclicQuotient 𝒜`. -/
noncomputable def mk (𝒜 : ℤ → Submodule R A) [DirectSum.Decomposition 𝒜] :
    A →ₗ[R] reducedGradedCyclicQuotient 𝒜 :=
  (_root_.LinearMap.range (Algebra.linearMap R A) ⊔ gradedCommutatorSpan 𝒜).mkQ

/-- Definitional formula for `reducedGradedCyclicQuotient.mk`. -/
theorem mk_def (𝒜 : ℤ → Submodule R A) [DirectSum.Decomposition 𝒜] :
    mk 𝒜 = (_root_.LinearMap.range (Algebra.linearMap R A) ⊔ gradedCommutatorSpan 𝒜).mkQ := rfl

/-- Surjectivity of `reducedGradedCyclicQuotient.mk 𝒜`. -/
theorem mk_surjective (𝒜 : ℤ → Submodule R A) [DirectSum.Decomposition 𝒜] :
    Function.Surjective (mk 𝒜) := Submodule.mkQ_surjective _

/-- The kernel of `reducedGradedCyclicQuotient.mk 𝒜`. -/
@[simp, grind =]
theorem ker_mk (𝒜 : ℤ → Submodule R A) [DirectSum.Decomposition 𝒜] :
    _root_.LinearMap.ker (mk 𝒜) =
      _root_.LinearMap.range (Algebra.linearMap R A) ⊔ gradedCommutatorSpan 𝒜 :=
  Submodule.ker_mkQ _

/-- `mk 𝒜 a = 0` iff `a ∈ range (Algebra.linearMap R A) ⊔ gradedCommutatorSpan 𝒜`. -/
@[simp, grind =]
theorem mk_eq_zero_iff {𝒜 : ℤ → Submodule R A} [DirectSum.Decomposition 𝒜] {a : A} :
    mk 𝒜 a = 0 ↔
      a ∈ _root_.LinearMap.range (Algebra.linearMap R A) ⊔ gradedCommutatorSpan 𝒜 :=
  Submodule.Quotient.mk_eq_zero _

/-- Every scalar `algebraMap R A r` vanishes in `reducedGradedCyclicQuotient 𝒜`. -/
@[simp, grind =]
theorem mk_algebraMap (𝒜 : ℤ → Submodule R A) [DirectSum.Decomposition 𝒜] (r : R) :
    mk 𝒜 (algebraMap R A r) = 0 :=
  mk_eq_zero_iff.mpr (Submodule.mem_sup_left ⟨r, rfl⟩)

/-- The unit `1 : A` vanishes in `reducedGradedCyclicQuotient 𝒜`. -/
@[simp, grind =]
theorem mk_one (𝒜 : ℤ → Submodule R A) [DirectSum.Decomposition 𝒜] :
    mk 𝒜 (1 : A) = 0 := by
  simpa only [map_one] using mk_algebraMap 𝒜 1

/-- Koszul graded-commutativity of homogeneous products inside `reducedGradedCyclicQuotient 𝒜`. -/
theorem mk_mul_comm {𝒜 : ℤ → Submodule R A} [DirectSum.Decomposition 𝒜] {p q : ℤ} {a b : A}
    (ha : a ∈ 𝒜 p) (hb : b ∈ 𝒜 q) :
    mk 𝒜 (a * b) = (p * q).negOnePow • mk 𝒜 (b * a) := by
  rw [Units.smul_def, ← map_zsmul, ← sub_eq_zero, ← map_sub, mk_eq_zero_iff, ← Units.smul_def]
  exact Submodule.mem_sup_right (mul_sub_negOnePow_mem_gradedCommutatorSpan ha hb)

/-- Extensionality for linear maps out of `reducedGradedCyclicQuotient 𝒜`. -/
@[ext]
theorem hom_ext {𝒜 : ℤ → Submodule R A} [DirectSum.Decomposition 𝒜] {M : Type*}
    [AddCommMonoid M] [Module R M] {f g : reducedGradedCyclicQuotient 𝒜 →ₗ[R] M}
    (h : ∀ a : A, f (mk 𝒜 a) = g (mk 𝒜 a)) : f = g :=
  LinearMap.ext fun x ↦ by obtain ⟨a, rfl⟩ := mk_surjective 𝒜 x; exact h a

/-- Universal descent of a normalized graded-tracial `R`-linear map `f : A →ₗ[R] M` (killing `1`
and homogeneous graded commutators) to `reducedGradedCyclicQuotient 𝒜`. -/
noncomputable def lift {𝒜 : ℤ → Submodule R A} [DirectSum.Decomposition 𝒜] {M : Type*}
    [AddCommGroup M] [Module R M] (f : A →ₗ[R] M) (h1 : f 1 = 0)
    (hf : ∀ ⦃p q : ℤ⦄ ⦃a b : A⦄, a ∈ 𝒜 p → b ∈ 𝒜 q → f (a * b) = (p * q).negOnePow • f (b * a)) :
    reducedGradedCyclicQuotient 𝒜 →ₗ[R] M :=
  (_root_.LinearMap.range (Algebra.linearMap R A) ⊔ gradedCommutatorSpan 𝒜).liftQ f <|
    sup_le (fun _ ⟨r, hr⟩ ↦ by
      rw [_root_.LinearMap.mem_ker, ← hr, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one,
        map_smul, h1, smul_zero])
      ((gradedCommutatorSpan_le_ker_iff_homogeneous f).mpr hf)

/-- Definitional formula for `reducedGradedCyclicQuotient.lift`. -/
theorem lift_def {𝒜 : ℤ → Submodule R A} [DirectSum.Decomposition 𝒜] {M : Type*}
    [AddCommGroup M] [Module R M] (f : A →ₗ[R] M) (h1 : f 1 = 0)
    (hf : ∀ ⦃p q : ℤ⦄ ⦃a b : A⦄, a ∈ 𝒜 p → b ∈ 𝒜 q → f (a * b) = (p * q).negOnePow • f (b * a)) :
    lift f h1 hf =
      (_root_.LinearMap.range (Algebra.linearMap R A) ⊔ gradedCommutatorSpan 𝒜).liftQ f
        (sup_le (fun _ ⟨r, hr⟩ ↦ by
          rw [_root_.LinearMap.mem_ker, ← hr, Algebra.linearMap_apply,
            Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero])
          ((gradedCommutatorSpan_le_ker_iff_homogeneous f).mpr hf)) := rfl

/-- Evaluation of `reducedGradedCyclicQuotient.lift` on `reducedGradedCyclicQuotient.mk 𝒜 a`. -/
@[simp, grind =]
theorem lift_mk {𝒜 : ℤ → Submodule R A} [DirectSum.Decomposition 𝒜] {M : Type*} [AddCommGroup M]
    [Module R M] (f : A →ₗ[R] M) (h1 : f 1 = 0)
    (hf : ∀ ⦃p q : ℤ⦄ ⦃a b : A⦄, a ∈ 𝒜 p → b ∈ 𝒜 q → f (a * b) = (p * q).negOnePow • f (b * a))
    (a : A) : lift f h1 hf (mk 𝒜 a) = f a := rfl

end reducedGradedCyclicQuotient

/-- Canonical surjective projection `A_♮ →ₗ[R] Ā_♮`. -/
noncomputable def gradedCyclicQuotient.toReduced (𝒜 : ℤ → Submodule R A)
    [DirectSum.Decomposition 𝒜] :
    gradedCyclicQuotient 𝒜 →ₗ[R] reducedGradedCyclicQuotient 𝒜 :=
  Submodule.factor (le_sup_right : gradedCommutatorSpan 𝒜 ≤
    _root_.LinearMap.range (Algebra.linearMap R A) ⊔ gradedCommutatorSpan 𝒜)

/-- Evaluation of `gradedCyclicQuotient.toReduced` on a quotient class. -/
@[simp, grind =]
theorem gradedCyclicQuotient.toReduced_mk (𝒜 : ℤ → Submodule R A) [DirectSum.Decomposition 𝒜]
    (a : A) : toReduced 𝒜 (gradedCyclicQuotient.mk 𝒜 a) = reducedGradedCyclicQuotient.mk 𝒜 a :=
  rfl

/-- Stability of `gradedCommutatorSpan 𝒜` under the differential of a DG algebra `(A, 𝒜, d)`. -/
theorem IsDGAlgebra.map_mem_gradedCommutatorSpan {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜]
    {d : A →ₗ[R] A} (hA : IsDGAlgebra 𝒜 d) {z : A} (hz : z ∈ gradedCommutatorSpan 𝒜) :
    d z ∈ gradedCommutatorSpan 𝒜 := by
  induction hz using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨⟨a, b⟩, rfl⟩ := hw
    change d (gradedCommutator 𝒜 a b) ∈ gradedCommutatorSpan 𝒜
    induction a using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | add x y hx hy => rw [map_add, LinearMap.add_apply, map_add]; exact add_mem hx hy
    | @homogeneous p a =>
      rw [hA.leibniz_gradedCommutator a.2 b, Units.smul_def]
      exact add_mem (gradedCommutator_mem_span (d (a : A)) b)
        (zsmul_mem (gradedCommutator_mem_span (a : A) (d b)) _)
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

/-- Stability of `range (Algebra.linearMap R A) ⊔ gradedCommutatorSpan 𝒜` under the differential of
a DG algebra `(A, 𝒜, d)`: `d` annihilates scalars and preserves `gradedCommutatorSpan 𝒜`. -/
theorem IsDGAlgebra.map_mem_reducedGradedCommutatorSpan {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜]
    {d : A →ₗ[R] A} (hA : IsDGAlgebra 𝒜 d) {z : A}
    (hz : z ∈ _root_.LinearMap.range (Algebra.linearMap R A) ⊔ gradedCommutatorSpan 𝒜) :
    d z ∈ _root_.LinearMap.range (Algebra.linearMap R A) ⊔ gradedCommutatorSpan 𝒜 := by
  obtain ⟨u, ⟨r, rfl⟩, v, hv, rfl⟩ := Submodule.mem_sup.mp hz
  rw [map_add, Algebra.linearMap_apply, hA.map_algebraMap r, zero_add]
  exact Submodule.mem_sup_right (hA.map_mem_gradedCommutatorSpan hv)

/-- The descended square-zero differential on the graded cyclic quotient `A_♮`. -/
noncomputable def gradedCyclicDiff {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A}
    (hA : IsDGAlgebra 𝒜 d) : gradedCyclicQuotient 𝒜 →ₗ[R] gradedCyclicQuotient 𝒜 :=
  Submodule.mapQ (gradedCommutatorSpan 𝒜) (gradedCommutatorSpan 𝒜) d
    fun _ hz ↦ hA.map_mem_gradedCommutatorSpan hz

/-- Definitional formula for `gradedCyclicDiff`. -/
theorem gradedCyclicDiff_def {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A}
    (hA : IsDGAlgebra 𝒜 d) :
    gradedCyclicDiff hA = Submodule.mapQ (gradedCommutatorSpan 𝒜) (gradedCommutatorSpan 𝒜) d
      (fun _ hz ↦ hA.map_mem_gradedCommutatorSpan hz) := rfl

/-- `gradedCyclicDiff hA` commutes with the canonical projection `gradedCyclicQuotient.mk 𝒜`. -/
@[simp, grind =]
theorem gradedCyclicDiff_mk {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A}
    (hA : IsDGAlgebra 𝒜 d) (a : A) :
    gradedCyclicDiff hA (gradedCyclicQuotient.mk 𝒜 a) = gradedCyclicQuotient.mk 𝒜 (d a) := rfl

/-- `gradedCyclicDiff hA` squares to zero. -/
@[simp, grind =]
theorem gradedCyclicDiff_sq_zero {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A}
    (hA : IsDGAlgebra 𝒜 d) (x : gradedCyclicQuotient 𝒜) :
    gradedCyclicDiff hA (gradedCyclicDiff hA x) = 0 := by
  obtain ⟨a, rfl⟩ := gradedCyclicQuotient.mk_surjective 𝒜 x
  rw [gradedCyclicDiff_mk, gradedCyclicDiff_mk, hA.sq_zero, map_zero]

/-- The descended square-zero differential on the reduced graded cyclic quotient `Ā_♮`. -/
noncomputable def reducedGradedCyclicDiff {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A}
    (hA : IsDGAlgebra 𝒜 d) :
    reducedGradedCyclicQuotient 𝒜 →ₗ[R] reducedGradedCyclicQuotient 𝒜 :=
  Submodule.mapQ
    (_root_.LinearMap.range (Algebra.linearMap R A) ⊔ gradedCommutatorSpan 𝒜)
    (_root_.LinearMap.range (Algebra.linearMap R A) ⊔ gradedCommutatorSpan 𝒜) d
    fun _ hz ↦ hA.map_mem_reducedGradedCommutatorSpan hz

/-- Definitional formula for `reducedGradedCyclicDiff`. -/
theorem reducedGradedCyclicDiff_def {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A}
    (hA : IsDGAlgebra 𝒜 d) :
    reducedGradedCyclicDiff hA =
      Submodule.mapQ
        (_root_.LinearMap.range (Algebra.linearMap R A) ⊔ gradedCommutatorSpan 𝒜)
        (_root_.LinearMap.range (Algebra.linearMap R A) ⊔ gradedCommutatorSpan 𝒜) d
        (fun _ hz ↦ hA.map_mem_reducedGradedCommutatorSpan hz) := rfl

/-- `reducedGradedCyclicDiff hA` commutes with `reducedGradedCyclicQuotient.mk 𝒜`. -/
@[simp, grind =]
theorem reducedGradedCyclicDiff_mk {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A}
    (hA : IsDGAlgebra 𝒜 d) (a : A) :
    reducedGradedCyclicDiff hA (reducedGradedCyclicQuotient.mk 𝒜 a) =
      reducedGradedCyclicQuotient.mk 𝒜 (d a) := rfl

/-- `reducedGradedCyclicDiff hA` squares to zero. -/
@[simp, grind =]
theorem reducedGradedCyclicDiff_sq_zero {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A}
    (hA : IsDGAlgebra 𝒜 d) (x : reducedGradedCyclicQuotient 𝒜) :
    reducedGradedCyclicDiff hA (reducedGradedCyclicDiff hA x) = 0 := by
  obtain ⟨a, rfl⟩ := reducedGradedCyclicQuotient.mk_surjective 𝒜 x
  rw [reducedGradedCyclicDiff_mk, reducedGradedCyclicDiff_mk, hA.sq_zero, map_zero]

end ReducedGradedCyclicQuotient

/-! ### 4. Degree-`n` graded symmetric, differential graded, and cyclic pairings -/

section GradedPairings

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- A **graded symmetric pairing of degree `n`** on an internally `ℤ`-graded `R`-module `(V, G)`:
an `R`-bilinear form `B : V →ₗ[R] V →ₗ[R] R` supported on `p + q + n = 0` and satisfying Koszul
graded symmetry `B y x = (-1)^(p * q) • B x y` on homogeneous inputs `x ∈ G.piece p`,
`y ∈ G.piece q`. -/
class IsGradedSymmetricPairing (G : InternalGrading R V ℤ) (n : ℤ)
    (B : V →ₗ[R] V →ₗ[R] R) : Prop where
  /-- Degree-`n` support condition: `B x y = 0` whenever `p + q + n ≠ 0`. -/
  apply_eq_zero_of_ne : ∀ ⦃p q : ℤ⦄ ⦃x y : V⦄,
    x ∈ G.piece p → y ∈ G.piece q → p + q + n ≠ 0 → B x y = 0
  /-- Koszul graded symmetry `B y x = (-1)^(p * q) • B x y`. -/
  symm : ∀ ⦃p q : ℤ⦄ ⦃x y : V⦄,
    x ∈ G.piece p → y ∈ G.piece q → B y x = (p * q).negOnePow • B x y

/-- Characterization of `IsGradedSymmetricPairing`. -/
@[simp, grind =]
theorem isGradedSymmetricPairing_iff {G : InternalGrading R V ℤ} {n : ℤ}
    {B : V →ₗ[R] V →ₗ[R] R} :
    IsGradedSymmetricPairing G n B ↔
      (∀ ⦃p q : ℤ⦄ ⦃x y : V⦄, x ∈ G.piece p → y ∈ G.piece q → p + q + n ≠ 0 → B x y = 0) ∧
      (∀ ⦃p q : ℤ⦄ ⦃x y : V⦄, x ∈ G.piece p → y ∈ G.piece q →
        B y x = (p * q).negOnePow • B x y) :=
  ⟨fun h ↦ ⟨h.apply_eq_zero_of_ne, h.symm⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- The zero bilinear form is a graded symmetric pairing of every integer degree `n`. -/
theorem isGradedSymmetricPairing_zero (G : InternalGrading R V ℤ) (n : ℤ) :
    IsGradedSymmetricPairing G n (0 : V →ₗ[R] V →ₗ[R] R) where
  apply_eq_zero_of_ne {_ _ _ _} _ _ _ := rfl
  symm {_ _ _ _} _ _ := by simp

/-- When the pairing degree `n` is odd, every graded symmetric pairing of degree `n` is strictly
symmetric (`B y x = B x y`) on homogeneous elements, because `p + q + n = 0` forces `p * q` to be
even. -/
theorem IsGradedSymmetricPairing.symm_of_odd_degree {G : InternalGrading R V ℤ} {n : ℤ}
    (hn : Odd n) {B : V →ₗ[R] V →ₗ[R] R} (hB : IsGradedSymmetricPairing G n B)
    {p q : ℤ} {x y : V} (hx : x ∈ G.piece p) (hy : y ∈ G.piece q) : B y x = B x y := by
  by_cases hsum : p + q + n = 0
  · obtain ⟨k, rfl⟩ := hn
    have hev : Even (p * q) := by
      rcases Int.even_or_odd p with ⟨a, hp⟩ | ⟨a, hp⟩
      · exact ⟨a * q, by rw [hp]; ring⟩
      · have hq : q = 2 * (-a - k - 1) := by omega
        exact ⟨p * (-a - k - 1), by rw [hq]; ring⟩
    rw [hB.symm hx hy, Int.negOnePow_even _ hev, one_smul]
  · have hsum' : q + p + n ≠ 0 := by omega
    rw [hB.apply_eq_zero_of_ne hx hy hsum, hB.apply_eq_zero_of_ne hy hx hsum']

/-- A **differential graded pairing of degree `n`**: a graded symmetric pairing `(G, n, B)`
compatible with a differential `d : V →ₗ[R] V` via the tensor-product closedness law
`B (d x) y + (-1)^p • B x (d y) = 0` for `x ∈ G.piece p` and arbitrary `y : V`. -/
class IsDGPairing (G : InternalGrading R V ℤ) (n : ℤ) (d : V →ₗ[R] V)
    (B : V →ₗ[R] V →ₗ[R] R) : Prop extends IsGradedSymmetricPairing G n B where
  /-- Differential compatibility on a homogeneous left input `x ∈ G.piece p`. -/
  map_d_compat : ∀ ⦃p : ℤ⦄ ⦃x : V⦄, x ∈ G.piece p → ∀ y : V,
    B (d x) y + p.negOnePow • B x (d y) = 0

/-- Characterization of `IsDGPairing`. -/
@[simp, grind =]
theorem isDGPairing_iff {G : InternalGrading R V ℤ} {n : ℤ} {d : V →ₗ[R] V}
    {B : V →ₗ[R] V →ₗ[R] R} :
    IsDGPairing G n d B ↔
      IsGradedSymmetricPairing G n B ∧
      (∀ ⦃p : ℤ⦄ ⦃x : V⦄, x ∈ G.piece p → ∀ y : V,
        B (d x) y + p.negOnePow • B x (d y) = 0) :=
  ⟨fun h ↦ ⟨h.toIsGradedSymmetricPairing, h.map_d_compat⟩,
    fun ⟨h₁, h₂⟩ ↦ { toIsGradedSymmetricPairing := h₁, map_d_compat := h₂ }⟩

/-- Every graded symmetric pairing is a DG pairing for the zero differential. -/
theorem isDGPairing_zero {G : InternalGrading R V ℤ} {n : ℤ} {B : V →ₗ[R] V →ₗ[R] R}
    (hB : IsGradedSymmetricPairing G n B) : IsDGPairing G n (0 : V →ₗ[R] V) B where
  __ := hB
  map_d_compat {_ _} _ _ := by simp

end GradedPairings

section CyclicAlgebraPairing

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- A **cyclic pairing of degree `n` on a graded algebra** `(A, G)`: a degree-`n` graded symmetric
pairing `B : A →ₗ[R] A →ₗ[R] R` satisfying associative invariance `B (a * b) c = B a (b * c)`. -/
class IsCyclicAlgebraPairing (G : InternalGrading R A ℤ) (n : ℤ)
    (B : A →ₗ[R] A →ₗ[R] R) : Prop extends IsGradedSymmetricPairing G n B where
  /-- Associative invariance `B (a * b) c = B a (b * c)`. -/
  assoc (a b c : A) : B (a * b) c = B a (b * c)

/-- Characterization of `IsCyclicAlgebraPairing`. -/
@[simp, grind =]
theorem isCyclicAlgebraPairing_iff {G : InternalGrading R A ℤ} {n : ℤ}
    {B : A →ₗ[R] A →ₗ[R] R} :
    IsCyclicAlgebraPairing G n B ↔
      IsGradedSymmetricPairing G n B ∧ ∀ a b c : A, B (a * b) c = B a (b * c) :=
  ⟨fun h ↦ ⟨h.toIsGradedSymmetricPairing, h.assoc⟩,
    fun ⟨h₁, h₂⟩ ↦ { toIsGradedSymmetricPairing := h₁, assoc := h₂ }⟩

/-- Graded cyclicity of `IsCyclicAlgebraPairing`: for homogeneous `a ∈ G.piece p`,
`b ∈ G.piece q`, `c ∈ G.piece r`, `B a (b * c) = (-1)^((p + q) * r) • B (c * a) b`. -/
theorem IsCyclicAlgebraPairing.cyclic {G : InternalGrading R A ℤ} [SetLike.GradedMul G.piece]
    {n : ℤ} {B : A →ₗ[R] A →ₗ[R] R} (hB : IsCyclicAlgebraPairing G n B)
    {p q r : ℤ} {a b c : A} (ha : a ∈ G.piece p) (hb : b ∈ G.piece q) (hc : c ∈ G.piece r) :
    B a (b * c) = ((p + q) * r).negOnePow • B (c * a) b := by
  rw [← hB.assoc a b c, hB.symm hc (SetLike.mul_mem_graded ha hb), hB.assoc c a b,
    mul_comm r (p + q)]

/-- For a cyclic algebra pairing, the induced linear functional `a ↦ B a 1` kills graded
commutators. -/
theorem IsCyclicAlgebraPairing.map_gradedCommutator_one {G : InternalGrading R A ℤ}
    {n : ℤ} {B : A →ₗ[R] A →ₗ[R] R} (hB : IsCyclicAlgebraPairing G n B) (a b : A) :
    B (gradedCommutator G.piece a b) 1 = 0 := by
  induction a using DirectSum.Decomposition.inductionOn G.piece with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | @homogeneous p a =>
    induction b using DirectSum.Decomposition.inductionOn G.piece with
    | zero => simp
    | add u v hu hv => simp [hu, hv]
    | @homogeneous q b =>
      rw [gradedCommutator_of_mem a.2 b.2, map_sub, LinearMap.sub_apply, Units.smul_def,
        map_zsmul, LinearMap.smul_apply, ← Units.smul_def, hB.assoc, mul_one, hB.assoc, mul_one,
        hB.symm a.2 b.2, negOnePow_smul_negOnePow_smul, sub_self]

end CyclicAlgebraPairing

section CyclicCoalgebraPairing

variable {R C : Type*} [CommRing R] [AddCommGroup C] [Module R C]

/-- Left tensor contraction `x ⊗ₜ y ↦ B x w • y` against a pairing `B : C →ₗ[R] C →ₗ[R] R` and
element `w : C`. -/
def coalgebraLeftContract (B : C →ₗ[R] C →ₗ[R] R) (w : C) : C ⊗[R] C →ₗ[R] C :=
  (TensorProduct.lid R C).toLinearMap ∘ₗ (B.flip w).rTensor C

/-- Definitional formula for `coalgebraLeftContract`. -/
theorem coalgebraLeftContract_def (B : C →ₗ[R] C →ₗ[R] R) (w : C) :
    coalgebraLeftContract B w = (TensorProduct.lid R C).toLinearMap ∘ₗ (B.flip w).rTensor C := rfl

/-- Evaluation of `coalgebraLeftContract B w` on a pure tensor `x ⊗ₜ y`. -/
@[simp, grind =]
theorem coalgebraLeftContract_tmul (B : C →ₗ[R] C →ₗ[R] R) (w x y : C) :
    coalgebraLeftContract B w (x ⊗ₜ[R] y) = B x w • y := rfl

/-- Right tensor contraction `x ⊗ₜ y ↦ B v y • x` against a pairing `B : C →ₗ[R] C →ₗ[R] R` and
element `v : C`. -/
def coalgebraRightContract (B : C →ₗ[R] C →ₗ[R] R) (v : C) : C ⊗[R] C →ₗ[R] C :=
  (TensorProduct.rid R C).toLinearMap ∘ₗ (B v).lTensor C

/-- Definitional formula for `coalgebraRightContract`. -/
theorem coalgebraRightContract_def (B : C →ₗ[R] C →ₗ[R] R) (v : C) :
    coalgebraRightContract B v = (TensorProduct.rid R C).toLinearMap ∘ₗ (B v).lTensor C := rfl

/-- Evaluation of `coalgebraRightContract B v` on a pure tensor `x ⊗ₜ y`. -/
@[simp, grind =]
theorem coalgebraRightContract_tmul (B : C →ₗ[R] C →ₗ[R] R) (v x y : C) :
    coalgebraRightContract B v (x ⊗ₜ[R] y) = B v y • x := rfl

/-- A **cyclic pairing of degree `n` on a differential graded coalgebra** `(C, G, Δ, d)`: a
degree-`n` DG pairing `(G, n, d, B)` satisfying the coordinate-free coalgebra cyclicity identity
`∑ B(v', w) • v'' = ∑ B(v, w'') • w'` expressed via `coalgebraLeftContract` and
`coalgebraRightContract`. -/
class IsCyclicCoalgebraPairing (G : InternalGrading R C ℤ) (n : ℤ) (Δ : C →ₗ[R] C ⊗[R] C)
    (d : C →ₗ[R] C) (B : C →ₗ[R] C →ₗ[R] R) : Prop extends IsDGPairing G n d B where
  /-- Coordinate-free coalgebra cyclicity: `coalgebraLeftContract B w (Δ v) =
  coalgebraRightContract B v (Δ w)`. -/
  coalgebra_cyclic (v w : C) :
    coalgebraLeftContract B w (Δ v) = coalgebraRightContract B v (Δ w)

/-- Characterization of `IsCyclicCoalgebraPairing`. -/
@[simp, grind =]
theorem isCyclicCoalgebraPairing_iff {G : InternalGrading R C ℤ} {n : ℤ} {Δ : C →ₗ[R] C ⊗[R] C}
    {d : C →ₗ[R] C} {B : C →ₗ[R] C →ₗ[R] R} :
    IsCyclicCoalgebraPairing G n Δ d B ↔
      IsDGPairing G n d B ∧
      ∀ v w : C, coalgebraLeftContract B w (Δ v) = coalgebraRightContract B v (Δ w) :=
  ⟨fun h ↦ ⟨h.toIsDGPairing, h.coalgebra_cyclic⟩,
    fun ⟨h₁, h₂⟩ ↦ { toIsDGPairing := h₁, coalgebra_cyclic := h₂ }⟩

/-- Every DG pairing is a cyclic coalgebra pairing for the zero coproduct. -/
theorem isCyclicCoalgebraPairing_zero {G : InternalGrading R C ℤ} {n : ℤ} {d : C →ₗ[R] C}
    {B : C →ₗ[R] C →ₗ[R] R} (hB : IsDGPairing G n d B) :
    IsCyclicCoalgebraPairing G n (0 : C →ₗ[R] C ⊗[R] C) d B where
  __ := hB
  coalgebra_cyclic _ _ := by simp

end CyclicCoalgebraPairing

/-! ### 5. Nontrivial positive and negative separation witnesses -/

section SeparationWitnesses

variable (R : Type*) [CommRing R] [Nontrivial R]

private def elemMat (i j : Fin 2) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun a b ↦ if a = i ∧ b = j then 1 else 0

/-- Positive witness for `IsGradedLieAlgebra` and `IsDGLieAlgebra`: on the nontrivial algebra
`Matrix (Fin 2) (Fin 2) R`, the trivial grading and `gradedCommutator` form a nonabelian DG Lie
algebra of degree `0` (`[E₁₂, E₂₁] ≠ 0`). -/
theorem witness_isDGLieAlgebra_matrix :
    Nontrivial (Matrix (Fin 2) (Fin 2) R) ∧
      IsDGLieAlgebra (trivialGrading R (Matrix (Fin 2) (Fin 2) R)) 0
        (gradedCommutator (trivialGrading R (Matrix (Fin 2) (Fin 2) R)))
        (0 : Matrix (Fin 2) (Fin 2) R →ₗ[R] Matrix (Fin 2) (Fin 2) R) ∧
      gradedCommutator (trivialGrading R (Matrix (Fin 2) (Fin 2) R)) ≠ 0 := by
  refine ⟨inferInstance, (isDGAlgebra_zero _).isDGLieAlgebra_gradedCommutator, fun h0 ↦ ?_⟩
  have hval := congrFun (congrFun (LinearMap.congr_fun
    (LinearMap.congr_fun h0 (elemMat R 0 1)) (elemMat R 1 0)) 0) 0
  simp [gradedCommutator_trivialGrading, elemMat, Matrix.mul_apply] at hval

/-- Positive shifted (`s = n`) witness for `IsGradedLieAlgebra`: `Matrix (Fin 2) (Fin 2) R`
concentrated in degree `-n` with the ordinary commutator bracket is a nonabelian graded Lie
algebra of arbitrary degree `n : ℤ`. -/
theorem witness_isGradedLieAlgebra_shifted (n : ℤ) :
    IsGradedLieAlgebra
      (fun p : ℤ ↦ if p = -n then (⊤ : Submodule R (Matrix (Fin 2) (Fin 2) R)) else ⊥) n
      (gradedCommutator (trivialGrading R (Matrix (Fin 2) (Fin 2) R))) ∧
      gradedCommutator (trivialGrading R (Matrix (Fin 2) (Fin 2) R)) ≠ 0 := by
  refine ⟨⟨?_, ?_, ?_⟩, (witness_isDGLieAlgebra_matrix R).2.2⟩
  · intro p q x y hx hy
    by_cases hp : p = -n <;> by_cases hq : q = -n
    · subst hp; subst hq; simp
    · simp only [hq, ↓reduceIte, Submodule.mem_bot] at hy; subst hy; simp
    · simp only [hp, ↓reduceIte, Submodule.mem_bot] at hx; subst hx; simp
    · simp only [hp, ↓reduceIte, Submodule.mem_bot] at hx; subst hx; simp
  · intro p q x y hx hy
    by_cases hp : p = -n <;> by_cases hq : q = -n
    · subst hp; subst hq
      simp only [neg_add_cancel, zero_mul, Int.negOnePow_zero, one_smul,
        gradedCommutator_trivialGrading, neg_sub]
    · simp only [hq, ↓reduceIte, Submodule.mem_bot] at hy; subst hy; simp
    · simp only [hp, ↓reduceIte, Submodule.mem_bot] at hx; subst hx; simp
    · simp only [hp, ↓reduceIte, Submodule.mem_bot] at hx; subst hx; simp
  · intro p q r x y z hx hy hz
    by_cases hp : p = -n <;> by_cases hq : q = -n
    · subst hp; subst hq
      have hx0 : x ∈ trivialGrading R (Matrix (Fin 2) (Fin 2) R) 0 := by simp
      have hy0 : y ∈ trivialGrading R (Matrix (Fin 2) (Fin 2) R) 0 := by simp
      have hz0 : z ∈ trivialGrading R (Matrix (Fin 2) (Fin 2) R) 0 := by simp
      simpa only [neg_add_cancel, zero_mul, Int.negOnePow_zero, one_smul] using
        gradedCommutator_jacobi hx0 hy0 hz0
    · simp only [hq, ↓reduceIte, Submodule.mem_bot] at hy; subst hy; simp
    · simp only [hp, ↓reduceIte, Submodule.mem_bot] at hx; subst hx; simp
    · simp only [hp, ↓reduceIte, Submodule.mem_bot] at hx; subst hx; simp

/-- Negative witness for `IsGradedLieAlgebra`: on `Matrix (Fin 2) (Fin 2) R` with trivial grading,
ordinary matrix multiplication fails Koszul skew-symmetry over every nontrivial ring `R`. -/
theorem not_isGradedLieAlgebra_mul_matrix :
    ¬ IsGradedLieAlgebra (trivialGrading R (Matrix (Fin 2) (Fin 2) R)) 0
        (LinearMap.mul R (Matrix (Fin 2) (Fin 2) R)) := by
  intro hL
  have h01 : elemMat R 0 1 ∈ trivialGrading R (Matrix (Fin 2) (Fin 2) R) 0 := by simp
  have h10 : elemMat R 1 0 ∈ trivialGrading R (Matrix (Fin 2) (Fin 2) R) 0 := by simp
  have hsk := congrFun (congrFun (hL.skew h01 h10) 1) 1
  simp [elemMat, Matrix.mul_apply] at hsk

/-- Negative witness for `IsDGLieAlgebra`: on `Matrix (Fin 2) (Fin 2) R` with trivial grading and
`gradedCommutator`, the identity map fails `d² = 0` (`d (d 1) = 1 ≠ 0`). -/
theorem not_isDGLieAlgebra_id_matrix :
    ¬ IsDGLieAlgebra (trivialGrading R (Matrix (Fin 2) (Fin 2) R)) 0
        (gradedCommutator (trivialGrading R (Matrix (Fin 2) (Fin 2) R))) LinearMap.id := by
  intro hL
  have hsq := congrFun (congrFun (hL.sq_zero 1) 0) 0
  simp at hsq

/-- Positive witness for `IsGradedLieModule` and `IsDGLieModule`: the adjoint representation of
`Matrix (Fin 2) (Fin 2) R` is a nontrivial DG Lie module. -/
theorem witness_isDGLieModule_adjoint_matrix :
    IsDGLieModule (trivialGrading R (Matrix (Fin 2) (Fin 2) R)) 0
      (gradedCommutator (trivialGrading R (Matrix (Fin 2) (Fin 2) R))) 0
      (trivialGrading R (Matrix (Fin 2) (Fin 2) R))
      (gradedCommutator (trivialGrading R (Matrix (Fin 2) (Fin 2) R))) 0 :=
  (witness_isDGLieAlgebra_matrix R).2.1.isDGLieModule_adjoint

/-- Negative witness for `IsGradedLieModule` (and hence `IsDGLieModule`): with zero bracket on
`Matrix (Fin 2) (Fin 2) R`, left multiplication fails the Lie action identity in every
characteristic. -/
theorem not_isGradedLieModule_zero_mul_matrix :
    ¬ IsGradedLieModule (trivialGrading R (Matrix (Fin 2) (Fin 2) R)) 0 0
        (trivialGrading R (Matrix (Fin 2) (Fin 2) R))
        (LinearMap.mul R (Matrix (Fin 2) (Fin 2) R)) := by
  intro hM
  have h01 : elemMat R 0 1 ∈ trivialGrading R (Matrix (Fin 2) (Fin 2) R) 0 := by simp
  have h10 : elemMat R 1 0 ∈ trivialGrading R (Matrix (Fin 2) (Fin 2) R) 0 := by simp
  have hact := congrFun (congrFun (hM.lie_act h01 h10 h01) 0) 1
  simp [elemMat, Matrix.mul_apply] at hact

/-- Nontriviality witnesses for `gradedCommutatorSpan`, `gradedCyclicQuotient`, and
`reducedGradedCyclicQuotient`: on `Matrix (Fin 2) (Fin 2) R`, both the commutator span and the
cyclic class of `E₁₁` are nonzero; on `R × R`, the reduced cyclic class of `(1, 0)` is nonzero. -/
theorem witness_gradedCyclicQuotient_nontrivial :
    gradedCommutatorSpan (trivialGrading R (Matrix (Fin 2) (Fin 2) R)) ≠ ⊥ ∧
      (∃ M : Matrix (Fin 2) (Fin 2) R,
        gradedCyclicQuotient.mk (trivialGrading R (Matrix (Fin 2) (Fin 2) R)) M ≠ 0) ∧
      reducedGradedCyclicQuotient.mk (trivialGrading R (R × R)) (1, 0) ≠ 0 := by
  refine ⟨fun hbot ↦ ?_, ⟨elemMat R 0 0, fun hmk ↦ ?_⟩, fun hred ↦ ?_⟩
  · have hmem : gradedCommutator (trivialGrading R (Matrix (Fin 2) (Fin 2) R))
        (elemMat R 0 1) (elemMat R 1 0) ∈ (⊥ : Submodule R _) := hbot ▸
      gradedCommutator_mem_span (elemMat R 0 1) (elemMat R 1 0)
    rw [Submodule.mem_bot] at hmem
    have h0 := congrFun (congrFun hmem 0) 0
    simp [gradedCommutator_trivialGrading, elemMat, Matrix.mul_apply] at h0
  · let tr := Matrix.traceLinearMap (Fin 2) R R
    have htr : gradedCyclicQuotient.lift tr
        (fun {p q a b} ha _ ↦ by
          rcases (mem_trivialGrading_iff R _).mp ha with rfl | rfl
          · simp only [zero_mul, Int.negOnePow_zero, one_smul, tr, Matrix.traceLinearMap_apply]
            exact Matrix.trace_mul_comm a b
          · simp)
        (gradedCyclicQuotient.mk (trivialGrading R (Matrix (Fin 2) (Fin 2) R))
          (elemMat R 0 0)) = 1 := by
      simp [tr, elemMat, Matrix.trace]
    rw [hmk, map_zero] at htr
    exact zero_ne_one htr
  · let diff : R × R →ₗ[R] R := LinearMap.fst R R R - LinearMap.snd R R R
    have hdiff : reducedGradedCyclicQuotient.lift diff (by simp [diff])
        (fun {p q a b} ha _ ↦ by
          rcases (mem_trivialGrading_iff R (R × R)).mp ha with rfl | rfl
          · simp [diff, mul_comm]
          · simp)
        (reducedGradedCyclicQuotient.mk (trivialGrading R (R × R)) (1, 0)) = 1 := by
      simp [diff]
    rw [hred, map_zero] at hdiff
    exact zero_ne_one hdiff

/-- Positive witness for `IsGradedSymmetricPairing`, `IsDGPairing`, `IsCyclicAlgebraPairing`, and
`IsCyclicCoalgebraPairing`: on `(R, trivialGrading R R)` with `n = 0`, `B = LinearMap.mul R R` is
nonzero, symmetric, associative-invariant, DG-compatible with `d = 0`, and coalgebra-cyclic for
`Δ(r) = r ⊗ₜ 1`. -/
theorem witness_cyclicPairings_groundRing :
    IsCyclicAlgebraPairing (InternalGrading.ofDecomposition (trivialGrading R R)) 0
        (LinearMap.mul R R) ∧
      IsCyclicCoalgebraPairing (InternalGrading.ofDecomposition (trivialGrading R R)) 0
        (TensorProduct.rid R R).symm.toLinearMap (0 : R →ₗ[R] R) (LinearMap.mul R R) ∧
      LinearMap.mul R R (1 : R) 1 ≠ 0 := by
  have hsym : IsGradedSymmetricPairing (InternalGrading.ofDecomposition (trivialGrading R R)) 0
      (LinearMap.mul R R) :=
    { apply_eq_zero_of_ne := fun {p q x y} hx hy hne ↦ by
        rw [InternalGrading.ofDecomposition_piece] at hx hy
        rcases (mem_trivialGrading_iff R R).mp hx with rfl | rfl
        · rcases (mem_trivialGrading_iff R R).mp hy with rfl | rfl
          · exact absurd rfl hne
          · simp
        · simp
      symm := fun {p q x y} hx hy ↦ by
        rw [InternalGrading.ofDecomposition_piece] at hx hy
        rcases (mem_trivialGrading_iff R R).mp hx with rfl | rfl
        · simp [mul_comm]
        · simp }
  refine ⟨⟨by intro a b c; simp [mul_assoc]⟩,
    { toIsDGPairing := isDGPairing_zero hsym
      coalgebra_cyclic := fun v w ↦ by
        change coalgebraLeftContract (LinearMap.mul R R) w (v ⊗ₜ[R] 1) =
          coalgebraRightContract (LinearMap.mul R R) v (w ⊗ₜ[R] 1)
        simp },
    by simp⟩

/-- Positive odd-degree witness for `IsDGPairing` with nonzero differential: on `R × R` graded with
`R` in degree `-1` (`R × {0}`) and `R` in degree `0` (`{0} × R`), the degree-`1` symmetric pairing
`B (x₁, y₁) (x₂, y₂) = x₁ * y₂ + y₁ * x₂` is compatible with the degree-`+1` differential
`d (x, y) = (0, x)` over every nontrivial commutative ring `R`, with `B (1, 0) (0, 1) ≠ 0` and
`d (1, 0) ≠ 0`. -/
theorem witness_isDGPairing_odd_degree :
    let B : R × R →ₗ[R] R × R →ₗ[R] R :=
      (LinearMap.fst R R R).smulRight (LinearMap.snd R R R) +
        (LinearMap.snd R R R).smulRight (LinearMap.fst R R R)
    let d : R × R →ₗ[R] R × R := (LinearMap.inr R R R).comp (LinearMap.fst R R R)
    ∃ G : InternalGrading R (R × R) ℤ,
      G.piece (-1) = _root_.LinearMap.range (LinearMap.inl R R R) ∧
      G.piece 0 = _root_.LinearMap.range (LinearMap.inr R R R) ∧
      IsDGPairing G 1 d B ∧ B (1, 0) (0, 1) ≠ 0 ∧ d (1, 0) ≠ 0 := by
  intro B d
  let P : ℤ → Submodule R (R × R) := fun p ↦
    if p = -1 then _root_.LinearMap.range (LinearMap.inl R R R)
    else if p = 0 then _root_.LinearMap.range (LinearMap.inr R R R) else ⊥
  have hmem : ∀ {p : ℤ} {x : R × R}, x ∈ P p →
      (p = -1 ∧ x.2 = 0) ∨ (p = 0 ∧ x.1 = 0) ∨ x = 0 := by
    intro p x hx; by_cases hp1 : p = -1
    · subst hp1; rcases (by simpa [P] using hx) with ⟨a, rfl⟩; exact Or.inl ⟨rfl, rfl⟩
    · by_cases hp0 : p = 0
      · subst hp0; rcases (by simpa [P] using hx) with ⟨a, rfl⟩; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr (by simpa [P, hp1, hp0] using hx))
  let in1 : R × R →+ P (-1) :=
    ⟨⟨fun x ↦ ⟨(x.1, 0), by simp [P]⟩, rfl⟩, fun _ _ ↦ Subtype.ext (by ext <;> simp)⟩
  let in0 : R × R →+ P 0 :=
    ⟨⟨fun x ↦ ⟨(0, x.2), by simp [P]⟩, rfl⟩, fun _ _ ↦ Subtype.ext (by ext <;> simp)⟩
  let dec : R × R →+ ⨁ p : ℤ, P p :=
    (DirectSum.of (fun p ↦ P p) (-1)).comp in1 + (DirectSum.of (fun p ↦ P p) 0).comp in0
  have hdecomp : DirectSum.Decomposition P :=
    { decompose' := dec
      left_inv := fun x ↦ by ext <;> simp [dec, in1, in0]
      right_inv := fun s ↦ by
        induction s using DirectSum.induction_on with
        | zero => simp
        | of p y =>
          rw [DirectSum.coeAddMonoidHom_of]
          rcases hmem y.2 with ⟨rfl, hy2⟩ | ⟨rfl, hy1⟩ | hy0
          · have h0 : in0 y.1 = 0 := Subtype.ext (Prod.ext rfl hy2)
            have h1 : in1 y.1 = y := Subtype.ext (Prod.ext rfl hy2.symm)
            simp [dec, h0, h1]
          · have h1 : in1 y.1 = 0 := Subtype.ext (Prod.ext hy1 rfl)
            have h0 : in0 y.1 = y := Subtype.ext (Prod.ext hy1.symm rfl)
            simp [dec, h1, h0]
          · have hy : y = 0 := Subtype.ext hy0; subst hy; simp
        | add x y hx hy => simp [map_add, hx, hy] }
  refine ⟨⟨P, DirectSum.Decomposition.isInternal P⟩, by simp [P], by simp [P],
    { apply_eq_zero_of_ne := fun {p q x y} hx hy hne ↦ by
        rcases hmem hx with ⟨rfl, hx2⟩ | ⟨rfl, hx1⟩ | rfl <;>
          rcases hmem hy with ⟨rfl, hy2⟩ | ⟨rfl, hy1⟩ | rfl <;>
          first | exact absurd (by omega) hne | simp [B, *]
      symm := fun {p q x y} hx hy ↦ by
        rcases hmem hx with ⟨rfl, hx2⟩ | ⟨rfl, hx1⟩ | rfl <;>
          rcases hmem hy with ⟨rfl, hy2⟩ | ⟨rfl, hy1⟩ | rfl <;> simp [B, mul_comm, *]
      map_d_compat := fun {p x} hx y ↦ by
        rcases hmem hx with ⟨rfl, hx2⟩ | ⟨rfl, hx1⟩ | rfl <;> simp [B, d, *] },
    by simp [B], by simp [d]⟩

/-- Negative witness for `IsGradedSymmetricPairing`: on `R × R` with trivial grading and `n = 0`,
`B (x₁, y₁) (x₂, y₂) = x₁ * y₂` fails Koszul symmetry over every nontrivial ring `R`. -/
theorem not_isGradedSymmetricPairing_asym :
    let B : R × R →ₗ[R] R × R →ₗ[R] R :=
      (LinearMap.fst R R R).smulRight (LinearMap.snd R R R)
    ¬ IsGradedSymmetricPairing
        (InternalGrading.ofDecomposition (trivialGrading R (R × R))) 0 B := by
  intro B hB
  have h10 : ((1 : R), (0 : R)) ∈
      (InternalGrading.ofDecomposition (trivialGrading R (R × R))).piece 0 := by simp
  have h01 : ((0 : R), (1 : R)) ∈
      (InternalGrading.ofDecomposition (trivialGrading R (R × R))).piece 0 := by simp
  have hs := hB.symm h10 h01
  simp [B] at hs

/-- Negative witness for `IsDGPairing`: on `R × R` with trivial grading (`n = 0`), symmetric form
`B (x₁, y₁) (x₂, y₂) = x₁ * x₂`, and differential `d (x, y) = (y, 0)`, differential compatibility
fails at `x = (0, 1)`, `y = (1, 0)` over every nontrivial ring `R`. -/
theorem not_isDGPairing_shift :
    let B : R × R →ₗ[R] R × R →ₗ[R] R :=
      (LinearMap.fst R R R).smulRight (LinearMap.fst R R R)
    let d : R × R →ₗ[R] R × R := (LinearMap.inl R R R).comp (LinearMap.snd R R R)
    ¬ IsDGPairing (InternalGrading.ofDecomposition (trivialGrading R (R × R))) 0 d B := by
  intro B d hDG
  have h01 : ((0 : R), (1 : R)) ∈
      (InternalGrading.ofDecomposition (trivialGrading R (R × R))).piece 0 := by simp
  have hc := hDG.map_d_compat h01 (1, 0)
  simp [B, d] at hc

/-- Negative witness for `IsCyclicAlgebraPairing`: on `R × R` with trivial grading (`n = 0`), the
symmetric pairing `B (x₁, y₁) (x₂, y₂) = x₁ * y₂ + y₁ * x₂` fails `B (a * b) c = B a (b * c)`. -/
theorem not_isCyclicAlgebraPairing_swap :
    let B : R × R →ₗ[R] R × R →ₗ[R] R :=
      (LinearMap.fst R R R).smulRight (LinearMap.snd R R R) +
        (LinearMap.snd R R R).smulRight (LinearMap.fst R R R)
    ¬ IsCyclicAlgebraPairing (InternalGrading.ofDecomposition (trivialGrading R (R × R))) 0 B := by
  intro B hC
  have ha := hC.assoc (1, 0) (1, 0) (0, 1)
  simp [B] at ha

/-- Negative witness for `IsCyclicCoalgebraPairing`: on `R × R` with trivial grading (`n = 0`),
symmetric dot pairing `B (x₁, y₁) (x₂, y₂) = x₁ * x₂ + y₁ * y₂`, `d = 0`, and coproduct
`Δ (x, y) = (x, 0) ⊗ₜ (1, 0) + (1, 0) ⊗ₜ (0, y)`, coalgebra cyclicity fails over every nontrivial
ring `R`. -/
theorem not_isCyclicCoalgebraPairing_noncyclic :
    let B : R × R →ₗ[R] R × R →ₗ[R] R :=
      (LinearMap.fst R R R).smulRight (LinearMap.fst R R R) +
        (LinearMap.snd R R R).smulRight (LinearMap.snd R R R)
    let Δ : R × R →ₗ[R] (R × R) ⊗[R] (R × R) :=
      (LinearMap.fst R R R).smulRight ((1, 0) ⊗ₜ[R] (1, 0)) +
        (LinearMap.snd R R R).smulRight ((1, 0) ⊗ₜ[R] (0, 1))
    ¬ IsCyclicCoalgebraPairing (InternalGrading.ofDecomposition (trivialGrading R (R × R))) 0
        Δ 0 B := by
  intro B Δ hC
  have hc := congrArg Prod.snd (hC.coalgebra_cyclic (0, 1) (1, 0))
  simp [B, Δ] at hc

end SeparationWitnesses

end TauCeti
