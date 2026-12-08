module

public import PaperLib.Combinatorics.Digraph.Cayley
public import PaperLib.Combinatorics.Digraph.WalkCounting
public import PaperLib.Combinatorics.WeightedSpectrum.MatrixEnergy
public import PaperLib.NumberTheory.Cyclotomic.Eisenstein.Basic
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.RepresentationTheory.Character
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Hermitian-Adjacency Spectra, Eisenstein Integrality, and Abelian Mixed Cayley Digraphs

This module develops Mohar's second-kind Hermitian-adjacency matrix (`Digraph.hermitianAdjMatrix`),
Guo–Mohar's first-kind Hermitian-adjacency matrix (`Digraph.guoMoharHermitianAdjMatrix`),
Eisenstein integrality, and complex Fourier spectral diagonalization for additive and
multiplicative abelian Cayley digraphs (`Digraph.addCayley`, `AddCommGroup.cayleyColorMatrix`).

## Main declarations

- **Roots of unity and Eisenstein integers**: `Complex.omegaSix`, `Complex.omegaThree`,
  `Complex.omegaThree_eq_omegaComplex`, `Complex.isPrimitiveRoot_omegaSix`,
  `Complex.isPrimitiveRoot_omegaThree`, `Complex.IsEisensteinInteger`,
  `Complex.isEisensteinInteger_iff_mem_range_toComplex`,
  `Complex.not_isEisensteinInteger_I`, `Complex.isIntegral_and_mem_range_ratCast_iff`.
- **Hermitian-adjacency matrices and integrality**: `Digraph.weightedHermitianAdjMatrix`,
  `Digraph.hermitianAdjMatrix`, `Digraph.guoMoharHermitianAdjMatrix`,
  `Digraph.isHermitian_hermitianAdjMatrix`, `Digraph.isHermitian_guoMoharHermitianAdjMatrix`,
  `Digraph.hermitianAdjMatrix_eq_adjMatrix_of_isSymmetric`,
  `Digraph.hermitianAdjMatrix_eq_symm_add_oriented`, `Digraph.IsHSIntegral`,
  `Digraph.IsGuoMoharIntegral`, `Digraph.IsEisensteinIntegral`,
  `Digraph.isHSIntegral_iff_eigenvalues`, `Digraph.isHSIntegral_iff_spectrum`,
  `Digraph.isEisensteinIntegral_iff_spectrum`,
  `Digraph.IsSymmetric.isEisensteinIntegral_iff_isHSIntegral`,
  `SimpleGraph.toDigraph_isHSIntegral_iff`, `SimpleGraph.toDigraph_isGuoMoharIntegral_iff`,
  `SimpleGraph.toDigraph_isEisensteinIntegral_iff`.
- **Abelian Cayley Fourier diagonalization**: `Digraph.addCayley`, `Digraph.addCayley_inf_reverse`,
  `Digraph.addCayley_sdiff_reverse`, `Digraph.addCayleyIsoCayley`,
  `Digraph.addCayley_eq_toDigraph_addCayley`, `Digraph.cayley_eq_toDigraph_mulCayley`,
  `AddChar.toCharRepresentation`, `AddChar.character_toCharRepresentation`,
  `AddCommGroup.cayleyColorMatrix`, `AddCommGroup.cayleyColorMatrix_mulVec_addChar`,
  `AddCommGroup.charpoly_cayleyColorMatrix`, `AddCommGroup.spectrum_cayleyColorMatrix`,
  `AddCommGroup.hsMixedCharEig`, `AddCommGroup.adjMixedCharEig`,
  `Digraph.charpoly_hermitianAdjMatrix_addCayley`, `Digraph.isHSIntegral_addCayley_iff`,
  `Digraph.isEisensteinIntegral_addCayley_iff`.
- **Concrete witnesses**: `Digraph.directedCycle_zmod_three_witness`,
  `Digraph.directedCycle_zmod_four_witness`, `Digraph.mixedCayley_zmod_three_sq_witness`,
  `Digraph.fin_two_witnesses`.
-/

@[expose] public section

open scoped BigOperators Matrix Polynomial Pointwise

/-! ### 1. Sixth and Cube Roots of Unity and Eisenstein Integers -/

section RootsAndEisenstein

namespace Complex

/-- The canonical primitive sixth root of unity `ω₆ = (1 + i √3) / 2 = exp (2 π i / 6)`. -/
noncomputable def omegaSix : ℂ := (1 + Complex.I * Real.sqrt 3) / 2

/-- The canonical primitive cube root of unity `ω₃ = (-1 + i √3) / 2 = exp (2 π i / 3)`. -/
noncomputable def omegaThree : ℂ := (-1 + Complex.I * Real.sqrt 3) / 2

/-- Definitional expansion of `Complex.omegaSix`. -/
lemma omegaSix_def : omegaSix = (1 + Complex.I * Real.sqrt 3) / 2 := rfl

/-- Definitional expansion of `Complex.omegaThree`. -/
lemma omegaThree_def : omegaThree = (-1 + Complex.I * Real.sqrt 3) / 2 := rfl

@[simp] theorem omegaSix_re : omegaSix.re = 1 / 2 := by simp [omegaSix_def]

@[simp] theorem omegaSix_im : omegaSix.im = Real.sqrt 3 / 2 := by simp [omegaSix_def]

@[simp] theorem omegaThree_re : omegaThree.re = -(1 / 2) := by simp [omegaThree_def]; ring

@[simp] theorem omegaThree_im : omegaThree.im = Real.sqrt 3 / 2 := by simp [omegaThree_def]

@[simp] theorem star_omegaSix : star omegaSix = (1 - Complex.I * Real.sqrt 3) / 2 := by
  apply Complex.ext <;> simp [neg_div]

@[simp] theorem star_omegaThree : star omegaThree = (-1 - Complex.I * Real.sqrt 3) / 2 := by
  apply Complex.ext <;> simp [neg_div]

private theorem sq_sqrt_three : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

@[simp] theorem omegaSix_sq : omegaSix ^ 2 = omegaThree :=
  Complex.ext (by simp [pow_two]; linear_combination -sq_sqrt_three / 4) (by simp [pow_two]; ring)

@[simp] theorem omegaSix_pow_three : omegaSix ^ 3 = -1 :=
  Complex.ext (by simp [pow_succ]; linear_combination -(3 : ℝ) / 8 * sq_sqrt_three)
    (by simp [pow_succ]; linear_combination -Real.sqrt 3 / 8 * sq_sqrt_three)

@[simp] theorem omegaSix_pow_five : omegaSix ^ 5 = star omegaSix := by
  have h5 : omegaSix ^ 5 = -(omegaSix ^ 2) := by
    rw [show (5 : ℕ) = 3 + 2 by rfl, pow_add, omegaSix_pow_three]; ring
  rw [h5, omegaSix_sq]; exact Complex.ext (by simp) (by simp; ring)

@[simp] theorem omegaSix_pow_six : omegaSix ^ 6 = 1 := by
  rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, omegaSix_pow_three]; norm_num

@[simp] theorem omegaThree_pow_three : omegaThree ^ 3 = 1 := by
  rw [← omegaSix_sq, ← pow_mul, mul_comm, pow_mul, omegaSix_pow_three]; norm_num

@[simp] theorem omegaThree_sq_add_omegaThree_add_one : omegaThree ^ 2 + omegaThree + 1 = 0 :=
  Complex.ext (by simp [pow_two]; linear_combination -sq_sqrt_three / 4) (by simp [pow_two]; ring)

/-- `Complex.omegaThree ^ 2 = star Complex.omegaThree`. -/
theorem omegaThree_sq_eq_star : omegaThree ^ 2 = star omegaThree :=
  Complex.ext (by simp [pow_two]; linear_combination -sq_sqrt_three / 4) (by simp [pow_two]; ring)

/-- `Complex.omegaSix + star Complex.omegaSix = 1`. -/
theorem omegaSix_add_star : omegaSix + star omegaSix = 1 :=
  Complex.ext (by simp; ring) (by simp; ring)

/-- `Complex.omegaSix - star Complex.omegaSix = Complex.I * Real.sqrt 3`. -/
theorem omegaSix_sub_star : omegaSix - star omegaSix = Complex.I * Real.sqrt 3 :=
  Complex.ext (by simp) (by simp; ring)

/-- `Complex.omegaThree - star Complex.omegaThree = Complex.I * Real.sqrt 3`. -/
theorem omegaThree_sub_star : omegaThree - star omegaThree = Complex.I * Real.sqrt 3 :=
  Complex.ext (by simp; ring) (by simp; ring)

/-- Exponential characterization `Complex.omegaSix = exp (2 * π * i / 6)`. -/
theorem omegaSix_eq_exp : omegaSix = Complex.exp (2 * Real.pi * Complex.I / 6) := by
  have h : (2 * Real.pi * Complex.I / 6 : ℂ) = ((Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_ofReal_mul_I, Real.cos_pi_div_three, Real.sin_pi_div_three]
  apply Complex.ext <;> simp [omegaSix_def]

/-- Exponential characterization `Complex.omegaThree = exp (2 * π * i / 3)`. -/
theorem omegaThree_eq_exp : omegaThree = Complex.exp (2 * Real.pi * Complex.I / 3) := by
  have h : (2 * Real.pi * Complex.I / 3 : ℂ) =
      ((2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 6) := by norm_num; ring
  rw [h, Complex.exp_nat_mul, ← omegaSix_eq_exp, omegaSix_sq]

/-- `Complex.omegaSix` is a primitive `6`-th root of unity. -/
theorem isPrimitiveRoot_omegaSix : IsPrimitiveRoot omegaSix 6 := by
  rw [omegaSix_eq_exp]; exact Complex.isPrimitiveRoot_exp 6 (by norm_num)

/-- `Complex.omegaThree` is a primitive `3`-rd root of unity. -/
theorem isPrimitiveRoot_omegaThree : IsPrimitiveRoot omegaThree 3 := by
  rw [omegaThree_eq_exp]; exact Complex.isPrimitiveRoot_exp 3 (by norm_num)

/-- `Complex.omegaSix` is integral over `ℤ`. -/
theorem isIntegral_omegaSix : IsIntegral ℤ omegaSix :=
  IsIntegral.of_pow (n := 6) (by norm_num) (by rw [omegaSix_pow_six]; exact isIntegral_one)

/-- `Complex.omegaThree` is integral over `ℤ`. -/
theorem isIntegral_omegaThree : IsIntegral ℤ omegaThree :=
  IsIntegral.of_pow (n := 3) (by norm_num) (by rw [omegaThree_pow_three]; exact isIntegral_one)

/-- `Complex.I * Real.sqrt 3` is integral over `ℤ`. -/
theorem isIntegral_I_mul_sqrt_three : IsIntegral ℤ (Complex.I * Real.sqrt 3) := by
  rw [← omegaSix_sub_star, ← omegaSix_pow_five]
  exact isIntegral_omegaSix.sub (isIntegral_omegaSix.pow 5)

/-- `Complex.omegaThree` agrees with `PaperLib.EisensteinInt.omegaComplex`. -/
theorem omegaThree_eq_omegaComplex : omegaThree = PaperLib.EisensteinInt.omegaComplex :=
  Complex.ext (by simp [PaperLib.EisensteinInt.omegaComplex_re])
    (by simp [PaperLib.EisensteinInt.omegaComplex_im])

/-- A complex number is an Eisenstein integer if it belongs to `ℤ[ω₃]`. -/
def IsEisensteinInteger (z : ℂ) : Prop :=
  ∃ a b : ℤ, z = (a : ℂ) + (b : ℂ) * omegaThree

/-- Definitional expansion of `Complex.IsEisensteinInteger`. -/
lemma isEisensteinInteger_def (z : ℂ) :
    IsEisensteinInteger z ↔ ∃ a b : ℤ, z = (a : ℂ) + (b : ℂ) * omegaThree := Iff.rfl

/-- A complex number satisfies `IsEisensteinInteger z` iff it lies in the range of
`PaperLib.EisensteinInt.toComplex`. -/
theorem isEisensteinInteger_iff_mem_range_toComplex {z : ℂ} :
    IsEisensteinInteger z ↔ z ∈ Set.range PaperLib.EisensteinInt.toComplex := by
  constructor
  · rintro ⟨a, b, rfl⟩
    exact ⟨⟨a, b⟩, by rw [PaperLib.EisensteinInt.toComplex_mk, omegaThree_eq_omegaComplex]⟩
  · rintro ⟨w, rfl⟩
    have hw : w = ⟨w.re, w.im⟩ := rfl
    exact ⟨w.re, w.im, by
      rw [omegaThree_eq_omegaComplex, ← PaperLib.EisensteinInt.toComplex_mk, ← hw]⟩

@[simp] theorem isEisensteinInteger_zero : IsEisensteinInteger 0 := ⟨0, 0, by simp⟩

@[simp] theorem isEisensteinInteger_one : IsEisensteinInteger 1 := ⟨1, 0, by simp⟩

@[simp] theorem isEisensteinInteger_intCast (k : ℤ) : IsEisensteinInteger (k : ℂ) :=
  ⟨k, 0, by simp⟩

@[simp] theorem isEisensteinInteger_omegaThree : IsEisensteinInteger omegaThree := ⟨0, 1, by simp⟩

@[simp] theorem isEisensteinInteger_omegaSix : IsEisensteinInteger omegaSix :=
  ⟨1, 1, by apply Complex.ext <;> simp; ring⟩

/-- Eisenstein integers are closed under addition. -/
theorem IsEisensteinInteger.add {w z : ℂ} (hw : IsEisensteinInteger w)
    (hz : IsEisensteinInteger z) : IsEisensteinInteger (w + z) := by
  rw [isEisensteinInteger_iff_mem_range_toComplex] at hw hz ⊢
  rcases hw with ⟨u, rfl⟩; rcases hz with ⟨v, rfl⟩; exact ⟨u + v, map_add _ _ _⟩

/-- Eisenstein integers are closed under negation. -/
theorem IsEisensteinInteger.neg {z : ℂ} (hz : IsEisensteinInteger z) :
    IsEisensteinInteger (-z) := by
  rw [isEisensteinInteger_iff_mem_range_toComplex] at hz ⊢
  rcases hz with ⟨u, rfl⟩; exact ⟨-u, map_neg _ _⟩

/-- Eisenstein integers are closed under subtraction. -/
theorem IsEisensteinInteger.sub {w z : ℂ} (hw : IsEisensteinInteger w)
    (hz : IsEisensteinInteger z) : IsEisensteinInteger (w - z) := hw.add hz.neg

/-- Eisenstein integers are closed under multiplication. -/
theorem IsEisensteinInteger.mul {w z : ℂ} (hw : IsEisensteinInteger w)
    (hz : IsEisensteinInteger z) : IsEisensteinInteger (w * z) := by
  rw [isEisensteinInteger_iff_mem_range_toComplex] at hw hz ⊢
  rcases hw with ⟨u, rfl⟩; rcases hz with ⟨v, rfl⟩; exact ⟨u * v, map_mul _ _ _⟩

/-- Eisenstein integers are closed under complex conjugation. -/
theorem IsEisensteinInteger.star {z : ℂ} (hz : IsEisensteinInteger z) :
    IsEisensteinInteger (Star.star z) := by
  rw [isEisensteinInteger_iff_mem_range_toComplex] at hz ⊢
  rcases hz with ⟨u, rfl⟩; exact ⟨Star.star u, PaperLib.EisensteinInt.toComplex_star u⟩

/-- Finite sums of Eisenstein integers are Eisenstein integers. -/
theorem IsEisensteinInteger.sum {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ i ∈ s, IsEisensteinInteger (f i)) : IsEisensteinInteger (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Every Eisenstein integer is integral over `ℤ`. -/
theorem IsEisensteinInteger.isIntegral {z : ℂ} (hz : IsEisensteinInteger z) : IsIntegral ℤ z := by
  rcases hz with ⟨a, b, rfl⟩
  exact (isIntegral_intCast (n := a)).add ((isIntegral_intCast (n := b)).mul isIntegral_omegaThree)

@[simp] theorem isEisensteinInteger_ofReal_iff {x : ℝ} :
    IsEisensteinInteger (x : ℂ) ↔ ∃ k : ℤ, x = (k : ℝ) := by
  constructor
  · rintro ⟨a, b, h⟩
    have him := congrArg Complex.im h
    simp only [Complex.ofReal_im, Complex.add_im, Complex.intCast_im, zero_add,
      Complex.mul_im, Complex.intCast_re, Complex.omegaThree_im, Complex.omegaThree_re] at him
    have hsqrt : Real.sqrt 3 / 2 ≠ 0 := by positivity
    have hb0 : b = 0 := by
      exact_mod_cast mul_right_cancel₀ hsqrt
        (by linarith : (b : ℝ) * (Real.sqrt 3 / 2) = 0 * (Real.sqrt 3 / 2))
    subst hb0
    have hre := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.intCast_re, Int.cast_zero, zero_mul, add_zero] at hre
    exact ⟨a, hre⟩
  · rintro ⟨k, rfl⟩; exact ⟨k, 0, by simp⟩

/-- The imaginary unit `i` is not an Eisenstein integer. -/
theorem not_isEisensteinInteger_I : ¬ IsEisensteinInteger Complex.I := by
  rintro ⟨a, b, h⟩
  have hre := congrArg Complex.re h; have him := congrArg Complex.im h
  simp only [Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im, Complex.intCast_re,
    Complex.intCast_im, Complex.mul_re, Complex.mul_im, Complex.omegaThree_re,
    Complex.omegaThree_im, zero_mul, sub_zero, zero_add, add_zero] at hre him
  have hb : (b : ℝ) * Real.sqrt 3 = 2 := by linarith
  have hsq : 3 * ((b : ℝ) ^ 2) = 4 := by
    calc 3 * (b : ℝ) ^ 2 = ((b : ℝ) * Real.sqrt 3) ^ 2 := by
          linear_combination -(b : ℝ) ^ 2 * sq_sqrt_three
      _ = 4 := by rw [hb]; norm_num
  have hzb : 3 * b ^ 2 = 4 := by exact_mod_cast hsq
  have hmod : (3 * b ^ 2) % 3 = 4 % 3 := congrArg (· % 3) hzb
  omega

/-- A rational algebraic integer is an ordinary integer. -/
theorem isIntegral_and_mem_range_ratCast_iff {z : ℂ} :
    (IsIntegral ℤ z ∧ z ∈ Set.range (Rat.cast : ℚ → ℂ)) ↔ z ∈ Set.range (Int.cast : ℤ → ℂ) := by
  constructor
  · rintro ⟨hint, q, rfl⟩
    rw [isIntegral_ratCast_iff] at hint
    obtain ⟨k, hk⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).mp hint
    exact ⟨k, by rw [← hk]; norm_cast⟩
  · rintro ⟨k, rfl⟩; exact ⟨isIntegral_intCast (n := k), (k : ℚ), by norm_cast⟩

end Complex

end RootsAndEisenstein

/-! ### 2. Digraph Hermitian-Adjacency Matrices and Spectral Integrality -/

section DigraphHermitianMatrices

namespace Digraph

open PaperLib.Digraph (adjMatrix adjMatrix_apply)

section MatrixDefs

variable {V : Type*}

/-- The `w`-weighted Hermitian-adjacency matrix of a digraph `D`: entry `(u, v)` is `1` if both
`(u, v)` and `(v, u)` are arcs, `w` if only `(u, v)` is an arc, `star w` if only `(v, u)` is
an arc, and `0` otherwise. -/
noncomputable def weightedHermitianAdjMatrix (D : Digraph V) (w : ℂ) : Matrix V V ℂ := by
  classical
  exact Matrix.of fun u v ↦
    if D.Adj u v then (if D.Adj v u then 1 else w)
    else (if D.Adj v u then star w else 0)

/-- Definitional expansion of `Digraph.weightedHermitianAdjMatrix`. -/
lemma weightedHermitianAdjMatrix_def (D : Digraph V) (w : ℂ) [DecidableRel D.Adj] :
    D.weightedHermitianAdjMatrix w = Matrix.of fun u v ↦
      if D.Adj u v then (if D.Adj v u then 1 else w)
      else (if D.Adj v u then star w else 0) := by
  classical
  ext u v; simp only [weightedHermitianAdjMatrix, Matrix.of_apply]; split_ifs <;> rfl

@[simp] theorem weightedHermitianAdjMatrix_apply (D : Digraph V) (w : ℂ)
    [DecidableRel D.Adj] (u v : V) :
    D.weightedHermitianAdjMatrix w u v =
      if D.Adj u v then (if D.Adj v u then 1 else w)
      else (if D.Adj v u then star w else 0) := by
  rw [weightedHermitianAdjMatrix_def, Matrix.of_apply]

/-- Mohar's (2020) second-kind Hermitian-adjacency matrix of a digraph `D`, with weight
`ω₆ = (1 + i √3) / 2` on forward unbidirected arcs and `star ω₆` on backward arcs. -/
noncomputable def hermitianAdjMatrix (D : Digraph V) : Matrix V V ℂ :=
  D.weightedHermitianAdjMatrix Complex.omegaSix

/-- Definitional expansion of `Digraph.hermitianAdjMatrix`. -/
lemma hermitianAdjMatrix_def (D : Digraph V) :
    D.hermitianAdjMatrix = D.weightedHermitianAdjMatrix Complex.omegaSix := rfl

@[simp] theorem hermitianAdjMatrix_apply (D : Digraph V) [DecidableRel D.Adj] (u v : V) :
    D.hermitianAdjMatrix u v =
      if D.Adj u v then (if D.Adj v u then 1 else Complex.omegaSix)
      else (if D.Adj v u then star Complex.omegaSix else 0) :=
  D.weightedHermitianAdjMatrix_apply Complex.omegaSix u v

/-- Guo–Mohar's (2017) first-kind Hermitian-adjacency matrix of a digraph `D`, with weight `i`
on forward unbidirected arcs and `-i` on backward arcs. -/
noncomputable def guoMoharHermitianAdjMatrix (D : Digraph V) : Matrix V V ℂ :=
  D.weightedHermitianAdjMatrix Complex.I

/-- Definitional expansion of `Digraph.guoMoharHermitianAdjMatrix`. -/
lemma guoMoharHermitianAdjMatrix_def (D : Digraph V) :
    D.guoMoharHermitianAdjMatrix = D.weightedHermitianAdjMatrix Complex.I := rfl

@[simp] theorem guoMoharHermitianAdjMatrix_apply (D : Digraph V) [DecidableRel D.Adj] (u v : V) :
    D.guoMoharHermitianAdjMatrix u v =
      if D.Adj u v then (if D.Adj v u then 1 else Complex.I)
      else (if D.Adj v u then -Complex.I else 0) := by
  simp [guoMoharHermitianAdjMatrix_def]

/-- Every `w`-weighted Hermitian-adjacency matrix is Hermitian. -/
theorem isHermitian_weightedHermitianAdjMatrix (D : Digraph V) (w : ℂ) :
    (D.weightedHermitianAdjMatrix w).IsHermitian := by
  classical
  ext u v; simp only [Matrix.conjTranspose_apply, weightedHermitianAdjMatrix_apply]
  split_ifs <;> simp

/-- Mohar's second-kind Hermitian-adjacency matrix `D.hermitianAdjMatrix` is Hermitian. -/
theorem isHermitian_hermitianAdjMatrix (D : Digraph V) : D.hermitianAdjMatrix.IsHermitian :=
  D.isHermitian_weightedHermitianAdjMatrix Complex.omegaSix

/-- Guo–Mohar's first-kind Hermitian-adjacency matrix `D.guoMoharHermitianAdjMatrix` is
Hermitian. -/
theorem isHermitian_guoMoharHermitianAdjMatrix (D : Digraph V) :
    D.guoMoharHermitianAdjMatrix.IsHermitian := D.isHermitian_weightedHermitianAdjMatrix Complex.I

@[simp] theorem weightedHermitianAdjMatrix_reverse (D : Digraph V) (w : ℂ) :
    D.reverse.weightedHermitianAdjMatrix w = D.weightedHermitianAdjMatrix (star w) := by
  classical
  ext u v; simp only [weightedHermitianAdjMatrix_apply, reverse_adj]; split_ifs <;> simp

/-- A symmetric digraph has equal `(0, 1)`-adjacency matrix and `w`-weighted Hermitian-adjacency
matrix for every weight `w : ℂ`. -/
theorem IsSymmetric.weightedHermitianAdjMatrix_eq_adjMatrix {D : Digraph V} (hD : D.IsSymmetric)
    (w : ℂ) : D.weightedHermitianAdjMatrix w = adjMatrix D ℂ := by
  classical
  ext u v; simp only [weightedHermitianAdjMatrix_apply, adjMatrix_apply]
  split_ifs with huv hvu hvu
  · rfl
  · exact absurd (hD huv) hvu
  · exact absurd (hD hvu) huv
  · rfl

/-- On any symmetric digraph, Mohar's second-kind Hermitian-adjacency matrix coincides with
`adjMatrix D ℂ`. -/
theorem hermitianAdjMatrix_eq_adjMatrix_of_isSymmetric {D : Digraph V} (hD : D.IsSymmetric) :
    D.hermitianAdjMatrix = adjMatrix D ℂ :=
  hD.weightedHermitianAdjMatrix_eq_adjMatrix Complex.omegaSix

/-- On any symmetric digraph, Guo–Mohar's first-kind Hermitian-adjacency matrix coincides with
`adjMatrix D ℂ`. -/
theorem guoMoharHermitianAdjMatrix_eq_adjMatrix_of_isSymmetric {D : Digraph V}
    (hD : D.IsSymmetric) : D.guoMoharHermitianAdjMatrix = adjMatrix D ℂ :=
  hD.weightedHermitianAdjMatrix_eq_adjMatrix Complex.I

/-- On any symmetric digraph, `adjMatrix D ℂ` is Hermitian. -/
theorem IsSymmetric.isHermitian_adjMatrix {D : Digraph V} (hD : D.IsSymmetric) :
    (adjMatrix D ℂ).IsHermitian := by
  rw [← hD.weightedHermitianAdjMatrix_eq_adjMatrix 0]
  exact D.isHermitian_weightedHermitianAdjMatrix 0

private theorem isSymmetric_isHermitian_adjMatrix_real {D : Digraph V} (hD : D.IsSymmetric) :
    (adjMatrix D ℝ).IsHermitian := by
  classical
  ext u v; simp only [Matrix.conjTranspose_apply, star_trivial, adjMatrix_apply]
  by_cases huv : D.Adj u v
  · simp [huv, hD huv]
  · simp [huv, show ¬ D.Adj v u from fun h ↦ huv (hD h)]

/-- Decomposition of `D.weightedHermitianAdjMatrix w` into its symmetric bidirected part
`D ⊓ D.reverse` and its oriented part `D \ D.reverse`. -/
theorem weightedHermitianAdjMatrix_eq_symm_add_oriented (D : Digraph V) (w : ℂ) :
    D.weightedHermitianAdjMatrix w =
      adjMatrix (D ⊓ D.reverse) ℂ + w • adjMatrix (D \ D.reverse) ℂ +
        star w • adjMatrix (D \ D.reverse).reverse ℂ := by
  classical
  ext u v
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, weightedHermitianAdjMatrix_apply,
    adjMatrix_apply, inf_adj, sdiff_adj, reverse_adj]
  by_cases huv : D.Adj u v <;> by_cases hvu : D.Adj v u <;> simp [huv, hvu]

/-- Decomposition of `D.hermitianAdjMatrix` into its symmetric bidirected part and oriented part. -/
theorem hermitianAdjMatrix_eq_symm_add_oriented (D : Digraph V) :
    D.hermitianAdjMatrix =
      adjMatrix (D ⊓ D.reverse) ℂ + Complex.omegaSix • adjMatrix (D \ D.reverse) ℂ +
        star Complex.omegaSix • adjMatrix (D \ D.reverse).reverse ℂ :=
  D.weightedHermitianAdjMatrix_eq_symm_add_oriented Complex.omegaSix

/-- Reindexing of `D.weightedHermitianAdjMatrix w` along a digraph isomorphism. -/
theorem Iso.reindex_weightedHermitianAdjMatrix {W : Type*} {D₁ : Digraph V} {D₂ : Digraph W}
    (e : D₁.Iso D₂) (w : ℂ) :
    Matrix.reindex e.toEquiv e.toEquiv (D₁.weightedHermitianAdjMatrix w) =
      D₂.weightedHermitianAdjMatrix w := by
  classical
  ext u v
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, weightedHermitianAdjMatrix_apply]
  have hu : e (e.toEquiv.symm u) = u := e.toEquiv.apply_symm_apply u
  have hv : e (e.toEquiv.symm v) = v := e.toEquiv.apply_symm_apply v
  simp only [show D₁.Adj (e.toEquiv.symm u) (e.toEquiv.symm v) ↔ D₂.Adj u v by
      rw [← e.map_rel_iff, hu, hv],
    show D₁.Adj (e.toEquiv.symm v) (e.toEquiv.symm u) ↔ D₂.Adj v u by
      rw [← e.map_rel_iff, hu, hv]]

end MatrixDefs

section IntegralityPredicates

variable {V : Type*} [Fintype V]

/-- A finite digraph `D` is **HS-integral** (Hermitian-spectrum integral) if every root of the
characteristic polynomial of Mohar's second-kind Hermitian-adjacency matrix `D.hermitianAdjMatrix`
is a rational integer. -/
def IsHSIntegral (D : Digraph V) : Prop := by
  classical exact ∀ r ∈ D.hermitianAdjMatrix.charpoly.roots, ∃ k : ℤ, r = (k : ℂ)

/-- Definitional expansion of `Digraph.IsHSIntegral`. -/
lemma isHSIntegral_def [DecidableEq V] (D : Digraph V) :
    D.IsHSIntegral ↔ ∀ r ∈ D.hermitianAdjMatrix.charpoly.roots, ∃ k : ℤ, r = (k : ℂ) := by
  classical cases Subsingleton.elim (Classical.decEq V) ‹DecidableEq V›; rfl

/-- A finite digraph `D` is **Guo–Mohar integral** if every root of the characteristic polynomial
of its first-kind Hermitian-adjacency matrix `D.guoMoharHermitianAdjMatrix` is an integer. -/
def IsGuoMoharIntegral (D : Digraph V) : Prop := by
  classical exact ∀ r ∈ D.guoMoharHermitianAdjMatrix.charpoly.roots, ∃ k : ℤ, r = (k : ℂ)

/-- Definitional expansion of `Digraph.IsGuoMoharIntegral`. -/
lemma isGuoMoharIntegral_def [DecidableEq V] (D : Digraph V) :
    D.IsGuoMoharIntegral ↔
      ∀ r ∈ D.guoMoharHermitianAdjMatrix.charpoly.roots, ∃ k : ℤ, r = (k : ℂ) := by
  classical cases Subsingleton.elim (Classical.decEq V) ‹DecidableEq V›; rfl

/-- A finite digraph `D` is **Eisenstein integral** if every root of the characteristic polynomial
of its `(0, 1)`-adjacency matrix `adjMatrix D ℂ` is an Eisenstein integer `a + b ω₃`. -/
def IsEisensteinIntegral (D : Digraph V) : Prop := by
  classical exact ∀ r ∈ (adjMatrix D ℂ).charpoly.roots, Complex.IsEisensteinInteger r

/-- Definitional expansion of `Digraph.IsEisensteinIntegral`. -/
lemma isEisensteinIntegral_def [DecidableEq V] (D : Digraph V) :
    D.IsEisensteinIntegral ↔
      ∀ r ∈ (adjMatrix D ℂ).charpoly.roots, Complex.IsEisensteinInteger r := by
  classical cases Subsingleton.elim (Classical.decEq V) ‹DecidableEq V›; rfl

private theorem isHermitian_roots_charpoly_int_iff [DecidableEq V] {A : Matrix V V ℂ}
    (hA : A.IsHermitian) :
    (∀ r ∈ A.charpoly.roots, ∃ k : ℤ, r = (k : ℂ)) ↔
      ∀ i : V, ∃ k : ℤ, hA.eigenvalues i = (k : ℝ) := by
  rw [hA.roots_charpoly_eq_eigenvalues]
  simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and,
    Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, forall_exists_index,
    forall_apply_eq_imp_iff]
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩ <;> obtain ⟨k, hk⟩ := h i <;> exact ⟨k, by exact_mod_cast hk⟩

/-- `D.IsHSIntegral` holds if and only if every Hermitian eigenvalue
`D.isHermitian_hermitianAdjMatrix.eigenvalues i` is an integer. -/
theorem isHSIntegral_iff_eigenvalues [DecidableEq V] (D : Digraph V) :
    D.IsHSIntegral ↔
      ∀ i : V, ∃ k : ℤ, D.isHermitian_hermitianAdjMatrix.eigenvalues i = (k : ℝ) := by
  rw [isHSIntegral_def, isHermitian_roots_charpoly_int_iff D.isHermitian_hermitianAdjMatrix]

/-- `D.IsHSIntegral` holds if and only if every element of `spectrum ℂ D.hermitianAdjMatrix` is
an integer. -/
theorem isHSIntegral_iff_spectrum [DecidableEq V] (D : Digraph V) :
    D.IsHSIntegral ↔ ∀ r ∈ spectrum ℂ D.hermitianAdjMatrix, ∃ k : ℤ, r = (k : ℂ) := by
  rw [isHSIntegral_def]
  simp_rw [Matrix.mem_spectrum_iff_isRoot_charpoly,
    Polynomial.mem_roots D.hermitianAdjMatrix.charpoly_monic.ne_zero]

/-- `D.IsGuoMoharIntegral` holds if and only if every Hermitian eigenvalue
`D.isHermitian_guoMoharHermitianAdjMatrix.eigenvalues i` is an integer. -/
theorem isGuoMoharIntegral_iff_eigenvalues [DecidableEq V] (D : Digraph V) :
    D.IsGuoMoharIntegral ↔
      ∀ i : V, ∃ k : ℤ, D.isHermitian_guoMoharHermitianAdjMatrix.eigenvalues i = (k : ℝ) := by
  rw [isGuoMoharIntegral_def,
    isHermitian_roots_charpoly_int_iff D.isHermitian_guoMoharHermitianAdjMatrix]

/-- `D.IsEisensteinIntegral` holds if and only if every element of `spectrum ℂ (adjMatrix D ℂ)`
is an Eisenstein integer. -/
theorem isEisensteinIntegral_iff_spectrum [DecidableEq V] (D : Digraph V) :
    D.IsEisensteinIntegral ↔
      ∀ r ∈ spectrum ℂ (adjMatrix D ℂ), Complex.IsEisensteinInteger r := by
  rw [isEisensteinIntegral_def]
  simp_rw [Matrix.mem_spectrum_iff_isRoot_charpoly,
    Polynomial.mem_roots (adjMatrix D ℂ).charpoly_monic.ne_zero]

/-- Isomorphic finite digraphs agree on `Digraph.IsHSIntegral`. -/
theorem Iso.isHSIntegral_iff {W : Type*} [Fintype W] {D₁ : Digraph V} {D₂ : Digraph W}
    (e : D₁.Iso D₂) : D₁.IsHSIntegral ↔ D₂.IsHSIntegral := by
  classical
  rw [isHSIntegral_def, isHSIntegral_def, hermitianAdjMatrix_def, hermitianAdjMatrix_def,
    ← e.reindex_weightedHermitianAdjMatrix Complex.omegaSix, Matrix.charpoly_reindex]

/-- Isomorphic finite digraphs agree on `Digraph.IsGuoMoharIntegral`. -/
theorem Iso.isGuoMoharIntegral_iff {W : Type*} [Fintype W] {D₁ : Digraph V} {D₂ : Digraph W}
    (e : D₁.Iso D₂) : D₁.IsGuoMoharIntegral ↔ D₂.IsGuoMoharIntegral := by
  classical
  rw [isGuoMoharIntegral_def, isGuoMoharIntegral_def, guoMoharHermitianAdjMatrix_def,
    guoMoharHermitianAdjMatrix_def, ← e.reindex_weightedHermitianAdjMatrix Complex.I,
    Matrix.charpoly_reindex]

/-- Isomorphic finite digraphs agree on `Digraph.IsEisensteinIntegral`. -/
theorem Iso.isEisensteinIntegral_iff {W : Type*} [Fintype W] {D₁ : Digraph V} {D₂ : Digraph W}
    (e : D₁.Iso D₂) : D₁.IsEisensteinIntegral ↔ D₂.IsEisensteinIntegral := by
  classical
  rw [isEisensteinIntegral_def, isEisensteinIntegral_def, ← e.reindex_adjMatrix ℂ,
    Matrix.charpoly_reindex]

/-- A real Hermitian matrix has integral spectrum iff every complex root of its complexified
characteristic polynomial is an integer. -/
theorem hasIntegralSpectrum_real_iff_complex_charpoly [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    A.HasIntegralSpectrum ↔
      ∀ r ∈ (A.map (algebraMap ℝ ℂ)).charpoly.roots, ∃ k : ℤ, r = (k : ℂ) := by
  have hcp : (A.map (algebraMap ℝ ℂ)).charpoly =
      ∏ i : V, (Polynomial.X - Polynomial.C ((hA.eigenvalues i : ℝ) : ℂ)) := by
    rw [Matrix.charpoly_map, hA.charpoly_eq, Polynomial.map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by simp
  have hne : ∏ i : V, (Polynomial.X - Polynomial.C ((hA.eigenvalues i : ℝ) : ℂ)) ≠ 0 :=
    (Polynomial.monic_prod_of_monic Finset.univ _ fun _ _ ↦ Polynomial.monic_X_sub_C _).ne_zero
  rw [Matrix.hasIntegralSpectrum_iff, hA.roots_charpoly_eq_eigenvalues, hcp,
    Polynomial.roots_prod _ _ hne]
  simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and, Function.comp_apply,
    RCLike.ofReal_real_eq_id, id_eq, forall_exists_index, forall_apply_eq_imp_iff,
    Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩ <;> obtain ⟨k, hk⟩ := h i <;> exact ⟨k, by exact_mod_cast hk⟩

/-- For a symmetric finite digraph `D`, `D.IsHSIntegral` holds if and only if `adjMatrix D ℝ`
has integral spectrum. -/
theorem IsSymmetric.isHSIntegral_iff_hasIntegralSpectrum [DecidableEq V] {D : Digraph V}
    (hD : D.IsSymmetric) : D.IsHSIntegral ↔ (adjMatrix D ℝ).HasIntegralSpectrum := by
  rw [isHSIntegral_def, D.hermitianAdjMatrix_eq_adjMatrix_of_isSymmetric hD]
  have hmap : adjMatrix D ℂ = (adjMatrix D ℝ).map (algebraMap ℝ ℂ) :=
    (D.map_adjMatrix (algebraMap ℝ ℂ) (map_zero _) (map_one _)).symm
  rw [hmap, (hasIntegralSpectrum_real_iff_complex_charpoly
    (isSymmetric_isHermitian_adjMatrix_real hD)).symm]

/-- For a symmetric finite digraph `D`, `D.IsEisensteinIntegral` holds if and only if
`adjMatrix D ℝ` has integral spectrum (equivalently, `D.IsHSIntegral`). -/
theorem IsSymmetric.isEisensteinIntegral_iff_hasIntegralSpectrum [DecidableEq V] {D : Digraph V}
    (hD : D.IsSymmetric) : D.IsEisensteinIntegral ↔ (adjMatrix D ℝ).HasIntegralSpectrum := by
  have hsymm := isSymmetric_isHermitian_adjMatrix_real hD
  have hmap : adjMatrix D ℂ = (adjMatrix D ℝ).map (algebraMap ℝ ℂ) :=
    (D.map_adjMatrix (algebraMap ℝ ℂ) (map_zero _) (map_one _)).symm
  have hcp : (adjMatrix D ℂ).charpoly =
      ∏ i : V, (Polynomial.X - Polynomial.C ((hsymm.eigenvalues i : ℝ) : ℂ)) := by
    rw [hmap, Matrix.charpoly_map, hsymm.charpoly_eq, Polynomial.map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by simp
  have hne : ∏ i : V, (Polynomial.X - Polynomial.C ((hsymm.eigenvalues i : ℝ) : ℂ)) ≠ 0 :=
    (Polynomial.monic_prod_of_monic Finset.univ _ fun _ _ ↦ Polynomial.monic_X_sub_C _).ne_zero
  rw [isEisensteinIntegral_def, hcp, Polynomial.roots_prod _ _ hne,
    Matrix.hasIntegralSpectrum_iff, hsymm.roots_charpoly_eq_eigenvalues]
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, Multiset.mem_map, Finset.mem_val,
    Finset.mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff,
    Complex.isEisensteinInteger_ofReal_iff, Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq]

/-- On any symmetric finite digraph, Eisenstein integrality coincides with HS-integrality. -/
theorem IsSymmetric.isEisensteinIntegral_iff_isHSIntegral {D : Digraph V} (hD : D.IsSymmetric) :
    D.IsEisensteinIntegral ↔ D.IsHSIntegral := by
  classical
  rw [hD.isEisensteinIntegral_iff_hasIntegralSpectrum, hD.isHSIntegral_iff_hasIntegralSpectrum]

end IntegralityPredicates

end Digraph

namespace SimpleGraph

variable {V : Type*}

private lemma toDigraph_adjMatrix (G : SimpleGraph V) (R : Type*) [Zero R] [One R]
    [DecidableRel G.Adj] : PaperLib.Digraph.adjMatrix G.toDigraph R = G.adjMatrix R := by
  classical
  ext u v; simp only [PaperLib.Digraph.adjMatrix_apply, toDigraph_adj, adjMatrix_apply]

@[simp] theorem toDigraph_hermitianAdjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.toDigraph.hermitianAdjMatrix = G.adjMatrix ℂ := by
  rw [Digraph.hermitianAdjMatrix_eq_adjMatrix_of_isSymmetric (isSymmetric_toDigraph G),
    toDigraph_adjMatrix]

@[simp] theorem toDigraph_guoMoharHermitianAdjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.toDigraph.guoMoharHermitianAdjMatrix = G.adjMatrix ℂ := by
  rw [Digraph.guoMoharHermitianAdjMatrix_eq_adjMatrix_of_isSymmetric (isSymmetric_toDigraph G),
    toDigraph_adjMatrix]

variable [Fintype V] [DecidableEq V]

/-- For a finite simple graph `G`, `G.toDigraph` is HS-integral if and only if `G.IsIntegral`. -/
theorem toDigraph_isHSIntegral_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.toDigraph.IsHSIntegral ↔ G.IsIntegral := by
  rw [(isSymmetric_toDigraph G).isHSIntegral_iff_hasIntegralSpectrum, toDigraph_adjMatrix,
    isIntegral_def]

/-- For a finite simple graph `G`, `G.toDigraph` is Guo–Mohar integral if and only if
`G.IsIntegral`. -/
theorem toDigraph_isGuoMoharIntegral_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.toDigraph.IsGuoMoharIntegral ↔ G.IsIntegral := by
  rw [Digraph.isGuoMoharIntegral_def, toDigraph_guoMoharHermitianAdjMatrix, isIntegral_def]
  have hmap : G.adjMatrix ℂ = (G.adjMatrix ℝ).map (algebraMap ℝ ℂ) := by
    ext u v; simp only [Matrix.map_apply, adjMatrix_apply]; split_ifs <;> simp
  rw [hmap]
  exact (Digraph.hasIntegralSpectrum_real_iff_complex_charpoly G.isHermitian_adjMatrix_real).symm

/-- For a finite simple graph `G`, `G.toDigraph` is Eisenstein integral if and only if
`G.IsIntegral`. -/
theorem toDigraph_isEisensteinIntegral_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.toDigraph.IsEisensteinIntegral ↔ G.IsIntegral := by
  rw [(isSymmetric_toDigraph G).isEisensteinIntegral_iff_hasIntegralSpectrum, toDigraph_adjMatrix,
    isIntegral_def]

end SimpleGraph

end DigraphHermitianMatrices

/-! ### 3. Abelian Cayley Digraphs, Fourier Diagonalization, and Mixed Spectrum Splitting -/

section AbelianCayley

namespace Digraph

section AddCayley

variable {G : Type*}

/-- The additive Cayley digraph on an additive group `G` with connection set `S`, having a
directed arc from `x` to `y` whenever `-x + y ∈ S`. -/
def addCayley (G : Type*) [AddGroup G] (S : Set G) : Digraph G where
  Adj x y := -x + y ∈ S

/-- Definitional expansion of `Digraph.addCayley`. -/
lemma addCayley_def (G : Type*) [AddGroup G] (S : Set G) :
    addCayley G S = ⟨fun x y ↦ -x + y ∈ S⟩ := rfl

@[simp, grind =] theorem addCayley_adj [AddGroup G] (S : Set G) (x y : G) :
    (addCayley G S).Adj x y ↔ -x + y ∈ S := Iff.rfl

@[simp] theorem reverse_addCayley [AddGroup G] (S : Set G) :
    (addCayley G S).reverse = addCayley G (-S) := by
  ext x y; simp only [reverse_adj, addCayley_adj, Set.mem_neg, neg_add_rev, neg_neg]

/-- An additive Cayley digraph on a nonempty group is loopless iff `0 ∉ S`. -/
theorem isLoopless_addCayley_iff [AddGroup G] [Nonempty G] (S : Set G) :
    (addCayley G S).IsLoopless ↔ (0 : G) ∉ S := by
  simp only [isLoopless_def, addCayley_adj, neg_add_cancel]
  exact ⟨fun h h0 ↦ h (Classical.arbitrary G) h0, fun h _ h0 ↦ h h0⟩

/-- An additive Cayley digraph `addCayley G S` is symmetric iff `-S = S`. -/
theorem isSymmetric_addCayley_iff [AddGroup G] (S : Set G) :
    (addCayley G S).IsSymmetric ↔ -S = S := by
  rw [isSymmetric_iff_reverse_eq, reverse_addCayley]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  ext x; simpa [addCayley_adj] using congrArg (fun D : Digraph G ↦ D.Adj 0 x) h

/-- An additive Cayley digraph `addCayley G S` is oriented iff `S` is disjoint from `-S`. -/
theorem isOriented_addCayley_iff [AddGroup G] (S : Set G) :
    (addCayley G S).IsOriented ↔ Disjoint S (-S) := by
  rw [isOriented_iff_inf_reverse_eq_bot, reverse_addCayley, Set.disjoint_left]
  refine ⟨fun h x hx hxneg ↦ ?_, fun h ↦ ?_⟩
  · have hadj : (addCayley G S ⊓ addCayley G (-S)).Adj 0 x := by simp [addCayley_adj, hx, hxneg]
    rw [h] at hadj; exact hadj
  · ext x y; simp only [inf_adj, addCayley_adj, Set.mem_neg, bot_adj, iff_false, not_and]
    exact fun hxy hneg ↦ h hxy (by simpa [neg_add_rev] using hneg)

/-- The symmetric bidirected part of `Digraph.addCayley G S` is `Digraph.addCayley G (S ∩ (-S))`. -/
theorem addCayley_inf_reverse [AddGroup G] (S : Set G) :
    addCayley G S ⊓ (addCayley G S).reverse = addCayley G (S ∩ (-S)) := by
  ext x y; simp [reverse_addCayley, addCayley_adj]

/-- The oriented part of `Digraph.addCayley G S` is `Digraph.addCayley G (S \ (-S))`. -/
theorem addCayley_sdiff_reverse [AddGroup G] (S : Set G) :
    addCayley G S \ (addCayley G S).reverse = addCayley G (S \ (-S)) := by
  ext x y; simp [reverse_addCayley, addCayley_adj]

/-- Canonical isomorphism between `Digraph.addCayley G S` and `Digraph.cayley (Multiplicative G)`
for the image connection set `Multiplicative.ofAdd '' S`. -/
def addCayleyIsoCayley (G : Type*) [AddGroup G] (S : Set G) :
    (addCayley G S).Iso (cayley (Multiplicative G) (Multiplicative.ofAdd '' S)) where
  toEquiv := Multiplicative.ofAdd
  map_rel_iff' := by
    intro x y; simp only [cayley_adj, addCayley_adj, Set.mem_image]
    constructor
    · rintro ⟨z, hz, hzeq⟩
      have h' : z = -x + y := by
        simpa [toAdd_mul, toAdd_inv] using congrArg Multiplicative.toAdd hzeq
      exact h' ▸ hz
    · intro h; exact ⟨-x + y, h, by simp [ofAdd_add, ofAdd_neg]⟩

/-- Forward evaluation of `Digraph.addCayleyIsoCayley`. -/
@[simp, grind =] theorem addCayleyIsoCayley_apply (G : Type*) [AddGroup G] (S : Set G) (x : G) :
    addCayleyIsoCayley G S x = Multiplicative.ofAdd x := rfl

/-- Inverse evaluation of `Digraph.addCayleyIsoCayley`. -/
@[simp, grind =] theorem addCayleyIsoCayley_symm_apply (G : Type*) [AddGroup G] (S : Set G)
    (y : Multiplicative G) : (addCayleyIsoCayley G S).symm y = Multiplicative.toAdd y := rfl

/-- When `S` is symmetric (`-S = S`) and `0 ∉ S`, `Digraph.addCayley G S` equals the bidirected
digraph of Mathlib's `SimpleGraph.addCayley S`. -/
theorem addCayley_eq_toDigraph_addCayley [AddGroup G] {S : Set G}
    (hS : -S = S) (h0 : (0 : G) ∉ S) :
    addCayley G S = (SimpleGraph.addCayley S).toDigraph := by
  ext x y; simp only [addCayley_adj, SimpleGraph.toDigraph_adj, SimpleGraph.addCayley_adj]
  constructor
  · intro h; refine ⟨?_, Or.inl (by simpa [sub_eq_add_neg, add_comm] using h)⟩
    rintro rfl; simp only [neg_add_cancel] at h; exact h0 h
  · rintro ⟨_, h1 | h2⟩
    · simpa [sub_eq_add_neg, add_comm] using h1
    · have : -y + x ∈ -S := by rw [hS]; simpa [sub_eq_add_neg, add_comm] using h2
      simpa [Set.mem_neg, neg_add_rev] using this

/-- The symmetric bidirected part of `Digraph.cayley G S` is `Digraph.cayley G (S ∩ S⁻¹)`. -/
theorem cayley_inf_reverse [Group G] (S : Set G) :
    cayley G S ⊓ (cayley G S).reverse = cayley G (S ∩ S⁻¹) := by
  ext x y; simp [reverse_cayley, cayley_adj]

/-- The oriented part of `Digraph.cayley G S` is `Digraph.cayley G (S \ S⁻¹)`. -/
theorem cayley_sdiff_reverse [Group G] (S : Set G) :
    cayley G S \ (cayley G S).reverse = cayley G (S \ S⁻¹) := by
  ext x y; simp [reverse_cayley, cayley_adj]

/-- When `S⁻¹ = S` and `1 ∉ S`, `Digraph.cayley G S` equals the bidirected digraph of Mathlib's
`SimpleGraph.mulCayley S`. -/
theorem cayley_eq_toDigraph_mulCayley [Group G] {S : Set G} (hS : S⁻¹ = S) (h1 : (1 : G) ∉ S) :
    cayley G S = (SimpleGraph.mulCayley S).toDigraph := by
  ext x y; simp only [cayley_adj, SimpleGraph.toDigraph_adj, SimpleGraph.mulCayley_adj]
  constructor
  · intro h; refine ⟨?_, Or.inl h⟩; rintro rfl; simp only [inv_mul_cancel] at h; exact h1 h
  · rintro ⟨_, hxy | hyx⟩
    · exact hxy
    · have : y⁻¹ * x ∈ S⁻¹ := by rwa [hS]
      simpa [Set.mem_inv, mul_inv_rev] using this

end AddCayley

end Digraph

namespace AddChar

/-- The 1-dimensional complex representation on `Multiplicative G` induced by an additive
character `ψ : AddChar G ℂ`. -/
noncomputable def toCharRepresentation {G : Type*} [AddCommGroup G] (ψ : AddChar G ℂ) :
    Representation ℂ (Multiplicative G) ℂ where
  toFun g := LinearMap.lsmul ℂ ℂ (ψ (Multiplicative.toAdd g))
  map_one' := by ext; simp
  map_mul' g₁ g₂ := by ext; simp [AddChar.map_add_eq_mul]

/-- Action of `ψ.toCharRepresentation` on `g : Multiplicative G` and `v : ℂ`. -/
@[simp] theorem toCharRepresentation_apply {G : Type*} [AddCommGroup G] (ψ : AddChar G ℂ)
    (g : Multiplicative G) (v : ℂ) :
    ψ.toCharRepresentation g v = ψ (Multiplicative.toAdd g) * v := rfl

@[simp] theorem character_toCharRepresentation {G : Type*} [AddCommGroup G] (ψ : AddChar G ℂ)
    (g : Multiplicative G) :
    ψ.toCharRepresentation.character g = ψ (Multiplicative.toAdd g) := by
  rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ (Module.Basis.singleton Unit ℂ)]
  simp [toCharRepresentation, Matrix.trace]

end AddChar

namespace AddCommGroup

section CayleyColorMatrix

variable (G : Type*) [AddCommGroup G]

/-- The Cayley color matrix of a weight function `f : G → ℂ` on an additive abelian group `G`,
with `(x, y)`-entry `f (-x + y)`. -/
def cayleyColorMatrix (f : G → ℂ) : Matrix G G ℂ :=
  Matrix.of fun x y ↦ f (-x + y)

/-- Definitional expansion of `AddCommGroup.cayleyColorMatrix`. -/
lemma cayleyColorMatrix_def (f : G → ℂ) :
    cayleyColorMatrix G f = Matrix.of fun x y ↦ f (-x + y) := rfl

@[simp] theorem cayleyColorMatrix_apply (f : G → ℂ) (x y : G) :
    cayleyColorMatrix G f x y = f (-x + y) := rfl

/-- `cayleyColorMatrix G f` is Hermitian iff `star (f x) = f (-x)` for all `x : G`. -/
theorem isHermitian_cayleyColorMatrix_iff (f : G → ℂ) :
    (cayleyColorMatrix G f).IsHermitian ↔ ∀ x : G, star (f x) = f (-x) := by
  constructor
  · intro h x; simpa [Matrix.conjTranspose_apply] using congrFun (congrFun h x) 0
  · intro h; ext x y
    simp only [Matrix.conjTranspose_apply, cayleyColorMatrix_apply, h (-y + x)]
    congr 1; abel

variable [Fintype G]

/-- **Babai's eigenvector theorem** for finite abelian Cayley color matrices: every additive
character `ψ : AddChar G ℂ` is an eigenvector of `cayleyColorMatrix G f` with eigenvalue
`∑ y : G, f y * ψ y`. -/
theorem cayleyColorMatrix_mulVec_addChar (f : G → ℂ) (ψ : AddChar G ℂ) :
    cayleyColorMatrix G f *ᵥ (fun x ↦ ψ x) = (∑ y : G, f y * ψ y) • (fun x ↦ ψ x) := by
  ext x; simp only [Matrix.mulVec, dotProduct, cayleyColorMatrix_apply, Pi.smul_apply, smul_eq_mul]
  have hbij : ∑ y : G, f (-x + y) * ψ y = ∑ z : G, f z * ψ (x + z) :=
    Fintype.sum_equiv (Equiv.addLeft (-x)) _ _ fun y ↦ by simp [add_neg_cancel_left]
  rw [hbij]
  calc ∑ z : G, f z * ψ (x + z)
      = ∑ z : G, (f z * ψ z) * ψ x :=
        Finset.sum_congr rfl fun z _ ↦ by rw [AddChar.map_add_eq_mul]; ring
    _ = (∑ z : G, f z * ψ z) * ψ x := (Finset.sum_mul _ _ _).symm

/-- **Babai's spectral diagonalization theorem**: the characteristic polynomial of
`cayleyColorMatrix G f` splits completely over `ℂ` into linear factors indexed by `AddChar G ℂ`. -/
theorem charpoly_cayleyColorMatrix [DecidableEq G] (f : G → ℂ) :
    (cayleyColorMatrix G f).charpoly =
      ∏ ψ : AddChar G ℂ, (Polynomial.X - Polynomial.C (∑ y : G, f y * ψ y)) := by
  let b : Module.Basis (AddChar G ℂ) ℂ (G → ℂ) := AddChar.complexBasis G
  have hmat : LinearMap.toMatrix b b (Matrix.mulVecLin (cayleyColorMatrix G f)) =
      Matrix.diagonal (fun ψ : AddChar G ℂ ↦ ∑ y : G, f y * ψ y) := by
    ext χ ψ
    rw [LinearMap.toMatrix_apply, Matrix.mulVecLin_apply, AddChar.complexBasis_apply,
      cayleyColorMatrix_mulVec_addChar, map_smul, Finsupp.smul_apply, smul_eq_mul]
    have hrepr : b.repr (AddChar.complexBasis G ψ) = Finsupp.single ψ (1 : ℂ) :=
      Module.Basis.repr_self b ψ
    rw [AddChar.complexBasis_apply] at hrepr
    rw [hrepr, Finsupp.single_apply, Matrix.diagonal_apply]
    by_cases h1 : ψ = χ <;> simp [h1, Ne.symm]
  rw [← Matrix.charpoly_toLin', Matrix.toLin'_apply', ← LinearMap.charpoly_toMatrix _ b, hmat,
    Matrix.charpoly_diagonal]

/-- The multiset of roots of `(cayleyColorMatrix G f).charpoly`. -/
theorem roots_charpoly_cayleyColorMatrix [DecidableEq G] (f : G → ℂ) :
    (cayleyColorMatrix G f).charpoly.roots =
      Multiset.map (fun ψ : AddChar G ℂ ↦ ∑ y : G, f y * ψ y) Finset.univ.val := by
  have hne : ∏ ψ : AddChar G ℂ, (Polynomial.X - Polynomial.C (∑ y : G, f y * ψ y)) ≠ 0 :=
    (Polynomial.monic_prod_of_monic Finset.univ _ fun _ _ ↦ Polynomial.monic_X_sub_C _).ne_zero
  rw [charpoly_cayleyColorMatrix, Polynomial.roots_prod _ _ hne]
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]

/-- The complex spectrum of `cayleyColorMatrix G f` equals the set of character eigenvalues
`∑ y : G, f y * ψ y`. -/
theorem spectrum_cayleyColorMatrix [DecidableEq G] (f : G → ℂ) :
    spectrum ℂ (cayleyColorMatrix G f) = Set.range (fun ψ : AddChar G ℂ ↦ ∑ y : G, f y * ψ y) := by
  ext r
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, charpoly_cayleyColorMatrix,
    Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    sub_eq_zero, Set.mem_range]
  exact ⟨fun ⟨ψ, hψ⟩ ↦ ⟨ψ, hψ.symm⟩, fun ⟨ψ, hψ⟩ ↦ ⟨ψ, hψ.symm⟩⟩

end CayleyColorMatrix

section MixedCayleySpectrum

variable (G : Type*)

/-- The `(0, 1)`-indicator weight of `S ⊆ G` on `ℂ`. -/
noncomputable def adjWeight (S : Set G) (x : G) : ℂ := by classical exact if x ∈ S then 1 else 0

/-- Definitional expansion of `AddCommGroup.adjWeight`. -/
lemma adjWeight_def (S : Set G) (x : G) :
    adjWeight G S x = by classical exact if x ∈ S then 1 else 0 := rfl

variable [AddCommGroup G]

/-- The `w`-weighted Hermitian connection weight of a set `S ⊆ G`: `1` on `S ∩ (-S)`, `w` on
`S \ (-S)`, `star w` on `(-S) \ S`, and `0` elsewhere. -/
noncomputable def weightedHermitianWeight (S : Set G) (w : ℂ) (x : G) : ℂ := by
  classical
  exact if x ∈ S then (if -x ∈ S then 1 else w) else (if -x ∈ S then star w else 0)

/-- Definitional expansion of `AddCommGroup.weightedHermitianWeight`. -/
lemma weightedHermitianWeight_def (S : Set G) (w : ℂ) (x : G) :
    weightedHermitianWeight G S w x = by
      classical
      exact if x ∈ S then (if -x ∈ S then 1 else w) else (if -x ∈ S then star w else 0) := rfl

/-- `weightedHermitianAdjMatrix` of `Digraph.addCayley G S` equals `cayleyColorMatrix` of
`weightedHermitianWeight G S w`. -/
theorem weightedHermitianAdjMatrix_addCayley (S : Set G) (w : ℂ) :
    (Digraph.addCayley G S).weightedHermitianAdjMatrix w =
      cayleyColorMatrix G (weightedHermitianWeight G S w) := by
  classical
  ext x y; simp only [Digraph.weightedHermitianAdjMatrix_apply, Digraph.addCayley_adj,
    cayleyColorMatrix_apply, weightedHermitianWeight_def, show -y + x = -(-x + y) by abel]

/-- `(0, 1)`-adjacency matrix of `Digraph.addCayley G S` equals `cayleyColorMatrix` of
`adjWeight G S`. -/
theorem adjMatrix_addCayley (S : Set G) :
    PaperLib.Digraph.adjMatrix (Digraph.addCayley G S) ℂ = cayleyColorMatrix G (adjWeight G S) := by
  classical
  ext x y; simp only [PaperLib.Digraph.adjMatrix_apply, Digraph.addCayley_adj,
    cayleyColorMatrix_apply, adjWeight_def]

variable [Fintype G]

/-- The mixed Cayley HS-eigenvalue `λ_ψ + μ_ψ` associated with `S ⊆ G` and `ψ : AddChar G ℂ`,
splitting cleanly into the symmetric part `S ∩ (-S)` and oriented part `S \ (-S)`. -/
noncomputable def hsMixedCharEig (S : Set G) (ψ : AddChar G ℂ) : ℂ := by
  classical
  exact (∑ s ∈ Finset.univ.filter (fun x : G ↦ x ∈ S ∩ (-S)), ψ s) +
    ∑ s ∈ Finset.univ.filter (fun x : G ↦ x ∈ S \ (-S)),
      (Complex.omegaSix * ψ s + star Complex.omegaSix * ψ (-s))

/-- Definitional expansion of `AddCommGroup.hsMixedCharEig`. -/
lemma hsMixedCharEig_def (S : Set G) [DecidablePred (· ∈ S)] (ψ : AddChar G ℂ) :
    hsMixedCharEig G S ψ =
      (∑ s ∈ Finset.univ.filter (fun x : G ↦ x ∈ S ∧ -x ∈ S), ψ s) +
        ∑ s ∈ Finset.univ.filter (fun x : G ↦ x ∈ S ∧ -x ∉ S),
          (Complex.omegaSix * ψ s + star Complex.omegaSix * ψ (-s)) := by
  classical
  simp [hsMixedCharEig, Finset.sum_filter, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_neg]

/-- The mixed Cayley `(0, 1)`-adjacency eigenvalue associated with `S ⊆ G` and `ψ : AddChar G ℂ`. -/
noncomputable def adjMixedCharEig (S : Set G) (ψ : AddChar G ℂ) : ℂ := by
  classical
  exact ∑ s ∈ Finset.univ.filter (fun x : G ↦ x ∈ S), ψ s

/-- Definitional expansion of `AddCommGroup.adjMixedCharEig`. -/
lemma adjMixedCharEig_def (S : Set G) [DecidablePred (· ∈ S)] (ψ : AddChar G ℂ) :
    adjMixedCharEig G S ψ = ∑ s ∈ Finset.univ.filter (fun x : G ↦ x ∈ S), ψ s := by
  classical
  rw [adjMixedCharEig, Finset.sum_filter, Finset.sum_filter]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl

/-- Fourier sum of `weightedHermitianWeight G S Complex.omegaSix` equals `hsMixedCharEig G S ψ`.
-/
theorem sum_weightedHermitianWeight_mul_addChar (S : Set G) (ψ : AddChar G ℂ) :
    ∑ y : G, weightedHermitianWeight G S Complex.omegaSix y * ψ y = hsMixedCharEig G S ψ := by
  classical
  have hsplit : ∑ y : G, weightedHermitianWeight G S Complex.omegaSix y * ψ y =
      (∑ y : G, if y ∈ S ∩ (-S) then ψ y else 0) +
        (∑ y : G, if y ∈ S \ (-S) then Complex.omegaSix * ψ y else 0) +
        ∑ y : G, if y ∈ (-S) \ S then star Complex.omegaSix * ψ y else 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [weightedHermitianWeight_def, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_neg]
    by_cases hy : y ∈ S <;> by_cases hny : -y ∈ S <;> simp [hy, hny]
  have hneg_bij : (∑ y : G, if y ∈ (-S) \ S then star Complex.omegaSix * ψ y else 0) =
      ∑ s : G, if s ∈ S \ (-S) then star Complex.omegaSix * ψ (-s) else 0 :=
    Fintype.sum_equiv (Equiv.neg G) _ _ fun y ↦ by simp [Set.mem_sdiff, Set.mem_neg, and_comm]
  rw [hsplit, hneg_bij, hsMixedCharEig_def, add_assoc, ← Finset.sum_add_distrib]
  simp only [Finset.sum_filter]; congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [Set.mem_sdiff, Set.mem_neg]; split_ifs <;> simp

/-- Fourier sum of `adjWeight G S` equals `adjMixedCharEig G S ψ`. -/
theorem sum_adjWeight_mul_addChar (S : Set G) (ψ : AddChar G ℂ) :
    ∑ y : G, adjWeight G S y * ψ y = adjMixedCharEig G S ψ := by
  classical
  rw [adjMixedCharEig_def, Finset.sum_filter]
  exact Finset.sum_congr rfl fun y _ ↦ by simp only [adjWeight_def]; split_ifs <;> simp

/-- Splitting of the `(0, 1)`-eigenvalue `adjMixedCharEig G S ψ` into its symmetric part
`S ∩ (-S)` and oriented part `S \ (-S)`. -/
theorem adjMixedCharEig_eq_symm_add_oriented (S : Set G) [DecidablePred (· ∈ S)]
    (ψ : AddChar G ℂ) :
    adjMixedCharEig G S ψ =
      (∑ s ∈ Finset.univ.filter (fun x : G ↦ x ∈ S ∧ -x ∈ S), ψ s) +
        ∑ s ∈ Finset.univ.filter (fun x : G ↦ x ∈ S ∧ -x ∉ S), ψ s := by
  rw [adjMixedCharEig_def, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ ↦ by
    by_cases hs : s ∈ S <;> by_cases hns : -s ∈ S <;> simp [hs, hns]

end MixedCayleySpectrum

end AddCommGroup

namespace Digraph

open PaperLib.Digraph (adjMatrix adjMatrix_apply)

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Character-polynomial factorization for Mohar's Hermitian-adjacency matrix of
`Digraph.addCayley G S`. -/
theorem charpoly_hermitianAdjMatrix_addCayley [DecidableEq G] (S : Set G) :
    (addCayley G S).hermitianAdjMatrix.charpoly =
      ∏ ψ : AddChar G ℂ, (Polynomial.X - Polynomial.C (AddCommGroup.hsMixedCharEig G S ψ)) := by
  rw [hermitianAdjMatrix_def, AddCommGroup.weightedHermitianAdjMatrix_addCayley,
    AddCommGroup.charpoly_cayleyColorMatrix]
  exact Finset.prod_congr rfl fun ψ _ ↦ by
    rw [AddCommGroup.sum_weightedHermitianWeight_mul_addChar]

/-- Character-polynomial factorization for the `(0, 1)`-adjacency matrix of
`Digraph.addCayley G S`. -/
theorem charpoly_adjMatrix_addCayley [DecidableEq G] (S : Set G) :
    (adjMatrix (addCayley G S) ℂ).charpoly =
      ∏ ψ : AddChar G ℂ, (Polynomial.X - Polynomial.C (AddCommGroup.adjMixedCharEig G S ψ)) := by
  rw [AddCommGroup.adjMatrix_addCayley, AddCommGroup.charpoly_cayleyColorMatrix]
  exact Finset.prod_congr rfl fun ψ _ ↦ by rw [AddCommGroup.sum_adjWeight_mul_addChar]

/-- `Digraph.addCayley G S` is HS-integral if and only if every mixed character eigenvalue
`AddCommGroup.hsMixedCharEig G S ψ` is an integer. -/
theorem isHSIntegral_addCayley_iff (S : Set G) :
    (addCayley G S).IsHSIntegral ↔
      ∀ ψ : AddChar G ℂ, ∃ k : ℤ, AddCommGroup.hsMixedCharEig G S ψ = (k : ℂ) := by
  classical
  rw [isHSIntegral_def, charpoly_hermitianAdjMatrix_addCayley]
  have hne : ∏ ψ : AddChar G ℂ,
      (Polynomial.X - Polynomial.C (AddCommGroup.hsMixedCharEig G S ψ)) ≠ 0 :=
    (Polynomial.monic_prod_of_monic Finset.univ _ fun _ _ ↦ Polynomial.monic_X_sub_C _).ne_zero
  rw [Polynomial.roots_prod _ _ hne]; simp

/-- `Digraph.addCayley G S` is Eisenstein integral if and only if every character eigenvalue
`AddCommGroup.adjMixedCharEig G S ψ` is an Eisenstein integer. -/
theorem isEisensteinIntegral_addCayley_iff (S : Set G) :
    (addCayley G S).IsEisensteinIntegral ↔
      ∀ ψ : AddChar G ℂ, Complex.IsEisensteinInteger (AddCommGroup.adjMixedCharEig G S ψ) := by
  classical
  rw [isEisensteinIntegral_def, charpoly_adjMatrix_addCayley]
  have hne : ∏ ψ : AddChar G ℂ,
      (Polynomial.X - Polynomial.C (AddCommGroup.adjMixedCharEig G S ψ)) ≠ 0 :=
    (Polynomial.monic_prod_of_monic Finset.univ _ fun _ _ ↦ Polynomial.monic_X_sub_C _).ne_zero
  rw [Polynomial.roots_prod _ _ hne]; simp

/-- Multiplicative Cayley bridge: `Digraph.cayley (Multiplicative G) (Multiplicative.ofAdd '' S)`
is HS-integral if and only if `Digraph.addCayley G S` is HS-integral. -/
theorem isHSIntegral_cayley_multiplicative_iff (S : Set G) :
    (cayley (Multiplicative G) (Multiplicative.ofAdd '' S)).IsHSIntegral ↔
      (addCayley G S).IsHSIntegral :=
  (addCayleyIsoCayley G S).isHSIntegral_iff.symm

/-- Multiplicative Cayley bridge: `Digraph.cayley (Multiplicative G) (Multiplicative.ofAdd '' S)`
is Eisenstein integral if and only if `Digraph.addCayley G S` is Eisenstein integral. -/
theorem isEisensteinIntegral_cayley_multiplicative_iff (S : Set G) :
    (cayley (Multiplicative G) (Multiplicative.ofAdd '' S)).IsEisensteinIntegral ↔
      (addCayley G S).IsEisensteinIntegral :=
  (addCayleyIsoCayley G S).isEisensteinIntegral_iff.symm

end Digraph

end AbelianCayley

/-! ### 4. Concrete Nontrivial Witnesses -/

namespace Digraph

open PaperLib.Digraph (adjMatrix adjMatrix_apply)

section Witnesses

private theorem sqrt_three_ne_int (k : ℤ) : Real.sqrt 3 ≠ (k : ℝ) := by
  intro hk
  have hsq : (3 : ℤ) = k ^ 2 := by
    have : (3 : ℝ) = (k : ℝ) ^ 2 := by
      calc (3 : ℝ) = Real.sqrt 3 ^ 2 := Complex.sq_sqrt_three.symm
        _ = (k : ℝ) ^ 2 := by rw [hk]
    exact_mod_cast this
  have h1 : -2 ≤ k := by nlinarith
  have h2 : k ≤ 2 := by nlinarith
  interval_cases k <;> norm_num at hsq

private theorem cube_root_cases {z : ℂ} (hz : z ^ 3 = 1) :
    z = 1 ∨ z = Complex.omegaThree ∨ z = Complex.omegaThree ^ 2 := by
  obtain ⟨i, hi3, hi⟩ := Complex.isPrimitiveRoot_omegaThree.eq_pow_of_pow_eq_one hz
  interval_cases i
  · exact Or.inl (by simpa using hi.symm)
  · exact Or.inr (Or.inl (by simpa using hi.symm))
  · exact Or.inr (Or.inr hi.symm)

private theorem hs_cube_root_int {z : ℂ} (hz : z ^ 3 = 1) :
    ∃ k : ℤ, Complex.omegaSix * z + star Complex.omegaSix * z ^ 2 = (k : ℂ) := by
  rcases cube_root_cases hz with rfl | rfl | rfl
  · exact ⟨1, by rw [one_pow, mul_one, mul_one, Complex.omegaSix_add_star]; norm_num⟩
  · refine ⟨-2, ?_⟩; rw [← Complex.omegaSix_sq, ← Complex.omegaSix_pow_five, show
      Complex.omegaSix * Complex.omegaSix ^ 2 + Complex.omegaSix ^ 5 * (Complex.omegaSix ^ 2) ^ 2 =
        Complex.omegaSix ^ 3 + Complex.omegaSix ^ 6 * Complex.omegaSix ^ 3 by ring,
      Complex.omegaSix_pow_six, Complex.omegaSix_pow_three]; norm_num
  · refine ⟨1, ?_⟩; rw [← Complex.omegaSix_sq, ← Complex.omegaSix_pow_five, show
      Complex.omegaSix * (Complex.omegaSix ^ 2) ^ 2 +
        Complex.omegaSix ^ 5 * ((Complex.omegaSix ^ 2) ^ 2) ^ 2 =
        Complex.omegaSix ^ 5 + (Complex.omegaSix ^ 6) ^ 2 * Complex.omegaSix by ring,
      Complex.omegaSix_pow_six, one_pow, one_mul, Complex.omegaSix_pow_five, add_comm,
      Complex.omegaSix_add_star]; norm_num

private lemma hsMixedCharEig_singleton {G : Type*} [AddCommGroup G] [Fintype G]
    {a : G} (ha : a ≠ -a) (ψ : AddChar G ℂ) :
    AddCommGroup.hsMixedCharEig G {a} ψ =
      Complex.omegaSix * ψ a + star Complex.omegaSix * ψ (-a) := by
  classical
  rw [AddCommGroup.hsMixedCharEig_def, Finset.sum_filter, Finset.sum_filter]
  have h1 : (∑ s : G, if s ∈ ({a} : Set G) ∧ -s ∈ ({a} : Set G) then ψ s else 0) = 0 :=
    Finset.sum_eq_zero fun s _ ↦ by
      split_ifs with h
      · exact absurd (h.1.symm.trans (neg_eq_iff_eq_neg.mp h.2)) ha
      · rfl
  have h2 : ∀ s : G, (if s ∈ ({a} : Set G) ∧ -s ∉ ({a} : Set G) then
      Complex.omegaSix * ψ s + star Complex.omegaSix * ψ (-s) else 0) =
      if s = a then Complex.omegaSix * ψ s + star Complex.omegaSix * ψ (-s) else 0 := fun s ↦ by
    by_cases hs : s = a <;> simp [hs, ha.symm]
  rw [h1, zero_add, Finset.sum_congr rfl fun s _ ↦ h2 s, Finset.sum_ite_eq']; simp

private lemma adjMixedCharEig_singleton {G : Type*} [AddCommGroup G] [Fintype G]
    (a : G) (ψ : AddChar G ℂ) : AddCommGroup.adjMixedCharEig G {a} ψ = ψ a := by
  classical rw [AddCommGroup.adjMixedCharEig_def, Finset.sum_filter]; simp [Set.mem_singleton_iff]

private lemma sum_weighted_singleton_I {G : Type*} [AddCommGroup G] [Fintype G]
    {a : G} (ha : a ≠ -a) (ψ : AddChar G ℂ) :
    ∑ y : G, AddCommGroup.weightedHermitianWeight G {a} Complex.I y * ψ y =
      Complex.I * ψ a + -Complex.I * ψ (-a) := by
  classical
  have hterm : ∀ y : G, AddCommGroup.weightedHermitianWeight G {a} Complex.I y * ψ y =
      (if y = a then Complex.I * ψ y else 0) + (if y = -a then -Complex.I * ψ y else 0) := by
    intro y; rw [AddCommGroup.weightedHermitianWeight_def]; simp only [Set.mem_singleton_iff]
    by_cases hya : y = a
    · subst hya; simp [ha, ha.symm]
    · by_cases hyna : y = -a
      · subst hyna; simp [neg_neg, ha.symm]
      · simp [hya, hyna, show -y ≠ a from fun h ↦ hyna (by rw [← h, neg_neg])]
  simp only [Finset.sum_congr rfl fun y _ ↦ hterm y, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem zmodAddEquiv_one_apply_one (n : ℕ) [NeZero n] :
    (AddChar.zmodAddEquiv (n := n) 1) 1 = Complex.exp (2 * Real.pi * Complex.I / n) := by
  rw [AddChar.zmodAddEquiv_apply]
  change ((AddChar.zmod n (1 : ZMod n) (1 : ZMod n) : Circle) : ℂ) = _
  rw [show (1 : ZMod n) = ((1 : ℤ) : ZMod n) by norm_num, AddChar.zmod_intCast, Circle.coe_exp]
  congr 1; push_cast; ring

private theorem zmod3_cases (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]

private theorem zmod3_sq_split_mem :
    let S : Set (ZMod 3 × ZMod 3) := {(0, 1), (1, 0), (2, 0)}
    (∀ a b : ZMod 3, ((a, b) ∈ S ∧ -(a, b) ∈ S) ↔ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 0)) ∧
      (∀ a b : ZMod 3, ((a, b) ∈ S ∧ -(a, b) ∉ S) ↔ (a = 0 ∧ b = 1)) := by
  intro S
  have ⟨h01, h02, h12, hn0, hn1, hn2⟩ :
      (0 : ZMod 3) ≠ 1 ∧ (0 : ZMod 3) ≠ 2 ∧ (1 : ZMod 3) ≠ 2 ∧
      -(0 : ZMod 3) = 0 ∧ -(1 : ZMod 3) = 2 ∧ -(2 : ZMod 3) = 1 := by decide
  refine ⟨fun a b ↦ ?_, fun a b ↦ ?_⟩ <;>
    (rcases zmod3_cases a with rfl | rfl | rfl <;> rcases zmod3_cases b with rfl | rfl | rfl <;>
      simp [S, h01, h02, h12, h01.symm, h02.symm, h12.symm, hn0, hn1, hn2])

/-- The directed `3`-cycle `Digraph.addCayley (ZMod 3) {1}` is loopless, oriented, non-symmetric,
HS-integral (eigenvalues `1, -2, 1`), and Eisenstein integral (eigenvalues `1, ω₃, ω₃²`), yet not
Guo–Mohar integral (eigenvalues `0, -√3, √3`). -/
theorem directedCycle_zmod_three_witness :
    let D := Digraph.addCayley (ZMod 3) ({1} : Set (ZMod 3))
    D.IsLoopless ∧ D.IsOriented ∧ ¬ D.IsSymmetric ∧
      D.IsHSIntegral ∧ D.IsEisensteinIntegral ∧ ¬ D.IsGuoMoharIntegral := by
  intro D
  have hloop : D.IsLoopless := (Digraph.isLoopless_addCayley_iff _).mpr (by decide)
  have hori : D.IsOriented := (Digraph.isOriented_addCayley_iff _).mpr (by
    rw [Set.disjoint_left]; rintro x hx1 hx2
    simp only [Set.mem_singleton_iff] at hx1; subst hx1
    simp only [Set.mem_neg, Set.mem_singleton_iff] at hx2; exact absurd hx2 (by decide))
  have hnsymm : ¬ D.IsSymmetric := by
    rw [Digraph.isSymmetric_addCayley_iff]; intro h
    have hmem : (2 : ZMod 3) ∈ -({1} : Set (ZMod 3)) := by
      simp only [Set.neg_singleton, Set.mem_singleton_iff]; decide
    rw [h] at hmem; exact absurd hmem (by decide)
  have ⟨h1n, hn1, h30⟩ : (1 : ZMod 3) ≠ -1 ∧ (-1 : ZMod 3) = (2 : ℕ) • (1 : ZMod 3) ∧
      (3 : ℕ) • (1 : ZMod 3) = 0 := by decide
  have hpow : ∀ ψ : AddChar (ZMod 3) ℂ, (ψ 1) ^ 3 = 1 := fun ψ ↦ by
    rw [← AddChar.map_nsmul_eq_pow, h30, AddChar.map_zero_eq_one]
  have hhs : D.IsHSIntegral := by
    rw [Digraph.isHSIntegral_addCayley_iff]; intro ψ
    rw [hsMixedCharEig_singleton h1n, hn1, AddChar.map_nsmul_eq_pow]
    exact hs_cube_root_int (hpow ψ)
  have heis : D.IsEisensteinIntegral := by
    rw [Digraph.isEisensteinIntegral_addCayley_iff]; intro ψ; rw [adjMixedCharEig_singleton]
    rcases cube_root_cases (hpow ψ) with h | h | h
    · rw [h]; exact Complex.isEisensteinInteger_one
    · rw [h]; exact Complex.isEisensteinInteger_omegaThree
    · rw [h, pow_two]
      exact Complex.isEisensteinInteger_omegaThree.mul Complex.isEisensteinInteger_omegaThree
  have hgm : ¬ D.IsGuoMoharIntegral := by
    intro h; rw [Digraph.isGuoMoharIntegral_def] at h
    let ψ : AddChar (ZMod 3) ℂ := AddChar.zmodAddEquiv 1
    have hψ1 : ψ 1 = Complex.omegaThree := by
      rw [zmodAddEquiv_one_apply_one, Complex.omegaThree_eq_exp]; norm_num
    have hψ2 : ψ (-1) = star Complex.omegaThree := by
      rw [hn1, AddChar.map_nsmul_eq_pow, hψ1, Complex.omegaThree_sq_eq_star]
    have heig : (-Real.sqrt 3 : ℂ) ∈ spectrum ℂ D.guoMoharHermitianAdjMatrix := by
      rw [Digraph.guoMoharHermitianAdjMatrix_def, AddCommGroup.weightedHermitianAdjMatrix_addCayley,
        AddCommGroup.spectrum_cayleyColorMatrix]
      refine ⟨ψ, ?_⟩; dsimp only; rw [sum_weighted_singleton_I h1n, hψ1, hψ2]
      calc Complex.I * Complex.omegaThree + -Complex.I * star Complex.omegaThree
          = Complex.I * (Complex.omegaThree - star Complex.omegaThree) := by ring
        _ = (Complex.I * Complex.I) * Real.sqrt 3 := by rw [Complex.omegaThree_sub_star]; ring
        _ = -(Real.sqrt 3 : ℂ) := by rw [Complex.I_mul_I]; ring
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly,
      ← Polynomial.mem_roots D.guoMoharHermitianAdjMatrix.charpoly_monic.ne_zero] at heig
    obtain ⟨k, hk⟩ := h _ heig
    exact sqrt_three_ne_int (-k)
      (by push_cast; linarith [show -Real.sqrt 3 = (k : ℝ) by exact_mod_cast hk])
  exact ⟨hloop, hori, hnsymm, hhs, heis, hgm⟩

/-- The directed `4`-cycle `Digraph.addCayley (ZMod 4) {1}` is Guo–Mohar integral (eigenvalues
`0, -2, 0, 2`), yet neither HS-integral (eigenvalues `1, -√3, -1, √3`) nor Eisenstein integral
(eigenvalue `i`). -/
theorem directedCycle_zmod_four_witness :
    let D := Digraph.addCayley (ZMod 4) ({1} : Set (ZMod 4))
    D.IsGuoMoharIntegral ∧ ¬ D.IsHSIntegral ∧ ¬ D.IsEisensteinIntegral := by
  intro D
  have h1n : (1 : ZMod 4) ≠ -1 := by decide
  have hn1 : (-1 : ZMod 4) = (3 : ℕ) • (1 : ZMod 4) := by decide
  have h40 : (4 : ℕ) • (1 : ZMod 4) = 0 := by decide
  have hgm : D.IsGuoMoharIntegral := by
    rw [Digraph.isGuoMoharIntegral_def, Digraph.guoMoharHermitianAdjMatrix_def,
      AddCommGroup.weightedHermitianAdjMatrix_addCayley, AddCommGroup.charpoly_cayleyColorMatrix]
    have hne : ∏ ψ : AddChar (ZMod 4) ℂ, (Polynomial.X - Polynomial.C
        (∑ y : ZMod 4, AddCommGroup.weightedHermitianWeight (ZMod 4) {1} Complex.I y * ψ y)) ≠ 0 :=
      (Polynomial.monic_prod_of_monic Finset.univ _ fun _ _ ↦ Polynomial.monic_X_sub_C _).ne_zero
    rw [Polynomial.roots_prod _ _ hne]; rintro r hr
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, Multiset.mem_map,
      Finset.mem_val, Finset.mem_univ, true_and] at hr
    obtain ⟨ψ, rfl⟩ := hr
    rw [sum_weighted_singleton_I h1n, hn1, AddChar.map_nsmul_eq_pow]
    have h4 : (ψ 1) ^ 4 = 1 := by rw [← AddChar.map_nsmul_eq_pow, h40, AddChar.map_zero_eq_one]
    have hsq : ((ψ 1) ^ 2 - 1) * ((ψ 1) ^ 2 + 1) = 0 := by linear_combination h4
    rcases mul_eq_zero.mp hsq with h1 | h2
    · rcases mul_eq_zero.mp (by linear_combination h1 : (ψ 1 - 1) * (ψ 1 + 1) = 0) with ha | hb
      · exact ⟨0, by rw [sub_eq_zero.mp ha]; ring⟩
      · exact ⟨0, by rw [eq_neg_of_add_eq_zero_left hb]; ring⟩
    · have hmul : (ψ 1 - Complex.I) * (ψ 1 + Complex.I) = 0 := by
        calc (ψ 1 - Complex.I) * (ψ 1 + Complex.I) = (ψ 1) ^ 2 - Complex.I ^ 2 := by ring
          _ = 0 := by rw [Complex.I_sq]; linear_combination h2
      rcases mul_eq_zero.mp hmul with ha | hb
      · refine ⟨-2, ?_⟩; rw [sub_eq_zero.mp ha]
        calc Complex.I * Complex.I + -Complex.I * Complex.I ^ 3
            = Complex.I ^ 2 * (1 - Complex.I ^ 2) := by ring
          _ = ((-2 : ℤ) : ℂ) := by rw [Complex.I_sq]; norm_num
      · refine ⟨2, ?_⟩; rw [eq_neg_of_add_eq_zero_left hb]
        calc Complex.I * -Complex.I + -Complex.I * (-Complex.I) ^ 3
            = -(Complex.I ^ 2) + (Complex.I ^ 2) ^ 2 := by ring
          _ = ((2 : ℤ) : ℂ) := by rw [Complex.I_sq]; norm_num
  let ψ : AddChar (ZMod 4) ℂ := AddChar.zmodAddEquiv 1
  have hψ1 : ψ 1 = Complex.I := by
    rw [zmodAddEquiv_one_apply_one]
    have h : (2 * Real.pi * Complex.I / (4 : ℕ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h, Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  have hnhs : ¬ D.IsHSIntegral := by
    intro h; rw [Digraph.isHSIntegral_addCayley_iff] at h; obtain ⟨k, hk⟩ := h ψ
    rw [hsMixedCharEig_singleton h1n, hn1, AddChar.map_nsmul_eq_pow, hψ1,
      show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring] at hk
    have hval : Complex.omegaSix * Complex.I + star Complex.omegaSix * -Complex.I =
        -(Real.sqrt 3 : ℂ) := by
      calc Complex.omegaSix * Complex.I + star Complex.omegaSix * -Complex.I
          = (Complex.omegaSix - star Complex.omegaSix) * Complex.I := by ring
        _ = -(Real.sqrt 3 : ℂ) := by
          rw [Complex.omegaSix_sub_star]; linear_combination Real.sqrt 3 * Complex.I_sq
    rw [hval] at hk
    exact sqrt_three_ne_int (-k)
      (by push_cast; linarith [show -Real.sqrt 3 = (k : ℝ) by exact_mod_cast hk])
  have hneis : ¬ D.IsEisensteinIntegral := by
    intro h; rw [Digraph.isEisensteinIntegral_addCayley_iff] at h; have hI := h ψ
    rw [adjMixedCharEig_singleton, hψ1] at hI; exact Complex.not_isEisensteinInteger_I hI
  exact ⟨hgm, hnhs, hneis⟩

/-- A genuinely mixed (neither symmetric nor oriented) loopless Cayley digraph on
`ZMod 3 × ZMod 3` with connection set `S = {(0, 1), (1, 0), (2, 0)}` is both HS-integral and
Eisenstein integral. -/
theorem mixedCayley_zmod_three_sq_witness :
    let S : Set (ZMod 3 × ZMod 3) := {(0, 1), (1, 0), (2, 0)}
    let D := Digraph.addCayley (ZMod 3 × ZMod 3) S
    D.IsLoopless ∧ ¬ D.IsSymmetric ∧ ¬ D.IsOriented ∧
      D.IsHSIntegral ∧ D.IsEisensteinIntegral := by
  intro S D
  have hloop : D.IsLoopless := (Digraph.isLoopless_addCayley_iff _).mpr (by decide)
  have hnsymm : ¬ D.IsSymmetric := by
    rw [Digraph.isSymmetric_addCayley_iff]; intro h
    have hmem : (0, (2 : ZMod 3)) ∈ -S := by
      simp only [S, Set.mem_neg, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.neg_mk, neg_zero]
      decide
    rw [h] at hmem; exact absurd hmem (by decide)
  have hnori : ¬ D.IsOriented := by
    rw [Digraph.isOriented_addCayley_iff, Set.disjoint_left]; intro h
    refine h (by simp only [S, Set.mem_insert_iff, true_or, or_true] :
      ((1 : ZMod 3), (0 : ZMod 3)) ∈ S) ?_
    simp only [S, Set.mem_neg, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.neg_mk, neg_zero]
    decide
  have h20 : ((2 : ZMod 3), (0 : ZMod 3)) = (2 : ℕ) • ((1 : ZMod 3), (0 : ZMod 3)) := by decide
  have h02n : -((0 : ZMod 3), (1 : ZMod 3)) = (2 : ℕ) • ((0 : ZMod 3), (1 : ZMod 3)) := by decide
  have h3z : (3 : ZMod 3) = 0 := by decide
  have h12pair : ((1 : ZMod 3), (0 : ZMod 3)) ≠ (2, 0) := by decide
  obtain ⟨hmem1, hmem2⟩ := zmod3_sq_split_mem
  classical
  have hpow3 : ∀ (ψ : AddChar (ZMod 3 × ZMod 3) ℂ) (x : ZMod 3 × ZMod 3), (ψ x) ^ 3 = 1 := by
    intro ψ x; rw [← AddChar.map_nsmul_eq_pow]
    have h0 : (3 : ℕ) • x = 0 := by rcases x with ⟨a, b⟩; ext <;> simp [nsmul_eq_mul, h3z]
    rw [h0, AddChar.map_zero_eq_one]
  have hsplit : ∀ ψ : AddChar (ZMod 3 × ZMod 3) ℂ,
      (∑ s ∈ Finset.univ.filter (fun x : ZMod 3 × ZMod 3 ↦ x ∈ S ∧ -x ∈ S), ψ s) =
        ψ (1, 0) + ψ (2, 0) := fun ψ ↦ by
    have hfilter : Finset.univ.filter (fun x : ZMod 3 × ZMod 3 ↦ x ∈ S ∧ -x ∈ S) =
        {(1, 0), (2, 0)} := by
      ext ⟨a, b⟩; simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq] using hmem1 a b
    rw [hfilter, Finset.sum_pair h12pair]
  have hdiff : Finset.univ.filter (fun x : ZMod 3 × ZMod 3 ↦ x ∈ S ∧ -x ∉ S) = {(0, 1)} := by
    ext ⟨a, b⟩; simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Prod.mk.injEq] using hmem2 a b
  have hhs : D.IsHSIntegral := by
    rw [Digraph.isHSIntegral_addCayley_iff]; intro ψ
    rw [AddCommGroup.hsMixedCharEig_def, hsplit, hdiff, Finset.sum_singleton, h20, h02n,
      AddChar.map_nsmul_eq_pow, AddChar.map_nsmul_eq_pow]
    have ha_int : ∃ k₁ : ℤ, ψ (1, 0) + ψ (1, 0) ^ 2 = (k₁ : ℂ) := by
      rcases cube_root_cases (hpow3 ψ (1, 0)) with ha | ha | ha
      · exact ⟨2, by rw [ha]; norm_num⟩
      · exact ⟨-1, by rw [ha]; linear_combination Complex.omegaThree_sq_add_omegaThree_add_one⟩
      · refine ⟨-1, ?_⟩; rw [ha]
        have h4 : (Complex.omegaThree ^ 2) ^ 2 = Complex.omegaThree := by
          calc (Complex.omegaThree ^ 2) ^ 2 = Complex.omegaThree ^ 3 * Complex.omegaThree := by ring
            _ = Complex.omegaThree := by rw [Complex.omegaThree_pow_three, one_mul]
        rw [h4]; linear_combination Complex.omegaThree_sq_add_omegaThree_add_one
    obtain ⟨k₁, hk₁⟩ := ha_int; obtain ⟨k₂, hk₂⟩ := hs_cube_root_int (hpow3 ψ (0, 1))
    exact ⟨k₁ + k₂, by push_cast; rw [hk₁, hk₂]⟩
  have heis : D.IsEisensteinIntegral := by
    rw [Digraph.isEisensteinIntegral_addCayley_iff]; intro ψ
    rw [AddCommGroup.adjMixedCharEig_eq_symm_add_oriented, hsplit, hdiff, Finset.sum_singleton]
    have h_mem : ∀ x : ZMod 3 × ZMod 3, Complex.IsEisensteinInteger (ψ x) := fun x ↦ by
      rcases cube_root_cases (hpow3 ψ x) with h | h | h
      · rw [h]; exact Complex.isEisensteinInteger_one
      · rw [h]; exact Complex.isEisensteinInteger_omegaThree
      · rw [h, pow_two]; exact Complex.isEisensteinInteger_omegaThree.mul
          Complex.isEisensteinInteger_omegaThree
    exact ((h_mem (1, 0)).add (h_mem (2, 0))).add (h_mem (0, 1))
  exact ⟨hloop, hnsymm, hnori, hhs, heis⟩

/-- On `Fin 2`, the symmetric complete graph `K₂` is HS-integral and Eisenstein integral,
while the oriented single-arc digraph `0 → 1` is also HS-integral (eigenvalues `±1`) and
Eisenstein integral (eigenvalues `0, 0`). -/
theorem fin_two_witnesses :
    (⊤ : SimpleGraph (Fin 2)).toDigraph.IsHSIntegral ∧
      (⊤ : SimpleGraph (Fin 2)).toDigraph.IsEisensteinIntegral ∧
      (⟨fun u v : Fin 2 ↦ u = 0 ∧ v = 1⟩ : Digraph (Fin 2)).IsHSIntegral ∧
      (⟨fun u v : Fin 2 ↦ u = 0 ∧ v = 1⟩ : Digraph (Fin 2)).IsEisensteinIntegral := by
  let D : Digraph (Fin 2) := ⟨fun u v ↦ u = 0 ∧ v = 1⟩
  refine ⟨(SimpleGraph.toDigraph_isHSIntegral_iff _).mpr SimpleGraph.isIntegral_top_fin_two,
    (SimpleGraph.toDigraph_isEisensteinIntegral_iff _).mpr SimpleGraph.isIntegral_top_fin_two,
    ?_, ?_⟩
  · rw [Digraph.isHSIntegral_def]
    have hcp : D.hermitianAdjMatrix.charpoly =
        (Polynomial.X - Polynomial.C (1 : ℂ)) * (Polynomial.X - Polynomial.C (-1 : ℂ)) := by
      have hnorm : Complex.omegaSix * star Complex.omegaSix = 1 :=
        Complex.ext (by simp; ring_nf; rw [Complex.sq_sqrt_three]; norm_num) (by simp; ring)
      rw [Matrix.charpoly, Matrix.det_fin_two]
      simp only [Matrix.charmatrix_apply_eq,
        Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
        Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0),
        show D.hermitianAdjMatrix 0 0 = 0 by simp [D],
        show D.hermitianAdjMatrix 1 1 = 0 by simp [D],
        show D.hermitianAdjMatrix 0 1 = Complex.omegaSix by simp [D],
        show D.hermitianAdjMatrix 1 0 = star Complex.omegaSix by simp [D], map_zero, sub_zero]
      calc Polynomial.X * Polynomial.X - (-Polynomial.C Complex.omegaSix) *
            (-Polynomial.C (star Complex.omegaSix))
          = Polynomial.X ^ 2 - Polynomial.C (Complex.omegaSix * star Complex.omegaSix) := by
            rw [map_mul]; ring
        _ = (Polynomial.X - Polynomial.C (1 : ℂ)) * (Polynomial.X - Polynomial.C (-1 : ℂ)) := by
            rw [hnorm, map_one, map_neg, map_one]; ring
    intro r hr
    rw [hcp, Polynomial.roots_mul
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero 1) (Polynomial.X_sub_C_ne_zero (-1))),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C] at hr
    rcases (by simpa only [Multiset.mem_add, Multiset.mem_singleton] using hr :
      r = 1 ∨ r = -1) with rfl | rfl <;> [exact ⟨1, by norm_num⟩; exact ⟨-1, by norm_num⟩]
  · rw [Digraph.isEisensteinIntegral_def]
    have hcp : (adjMatrix D ℂ).charpoly = Polynomial.X ^ 2 := by
      rw [Matrix.charpoly, Matrix.det_fin_two]
      simp only [Matrix.charmatrix_apply_eq,
        Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
        Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0),
        show adjMatrix D ℂ 0 0 = 0 by simp [D, adjMatrix_apply],
        show adjMatrix D ℂ 1 1 = 0 by simp [D, adjMatrix_apply],
        show adjMatrix D ℂ 0 1 = 1 by simp [D, adjMatrix_apply],
        show adjMatrix D ℂ 1 0 = 0 by simp [D, adjMatrix_apply],
        map_zero, map_one, sub_zero, neg_zero, mul_zero]; ring
    intro r hr; rw [hcp, Polynomial.roots_X_pow] at hr
    obtain ⟨_, rfl⟩ := by simpa only [Multiset.mem_nsmul, Multiset.mem_singleton] using hr
    exact Complex.isEisensteinInteger_zero

end Witnesses

end Digraph
