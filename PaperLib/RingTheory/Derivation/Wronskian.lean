module

public import TauCeti.RingTheory.Derivation.Localization
public import TauCeti.RingTheory.Derivation.Wronskian.Basic

import TauCeti.Algebra.Polynomial.Laurent.Derivative

/-!
# Algebraic Wronskian Calculus, Abel–Liouville Identity, and Domain Independence

This module develops the characteristic-free determinantal calculus of Wronskians of derivations
over commutative rings, the bordered-row derivative formula and algebraic Abel–Liouville trace
identity for monic homogeneous linear differential equations, and the integral-domain Wronskian
linear-independence criterion via localization to the fraction field, building directly on
`Derivation.wronskian` (`TauCeti.RingTheory.Derivation.Wronskian.Basic`) and
`Derivation.extendOfIsLocalization` (`TauCeti.RingTheory.Derivation.Localization`):

1. **Wronskian matrices and characteristic-free determinantal identities
   (`PaperLib.Derivation.wronskianMatrix`, `Derivation.wronskian_fin_two`,
   `Derivation.wronskian_comp_perm`, `Derivation.map_wronskian`, `Derivation.wronskian_mul_left`)**:
   explicit `n × n` Wronskian matrix `PaperLib.Derivation.wronskianMatrix D f` bridging via
   `det_wronskianMatrix` to
   `D.wronskian f`, pair formula `a * D b - b * D a`, column-permutation sign alternation,
   vanishing on repeated or zero entries, constant-column block reduction
   `D.wronskian (Fin.cons 1 g) = D.wronskian (D ∘ g)`, covariance along intertwining ring
   homomorphisms, and the Leibniz lower-triangular factor-scaling law
   `D.wronskian (fun j ↦ g * f j) = g ^ n * D.wronskian f` with unit invariance corollaries.
2. **Bordered-row derivative formula and algebraic Abel–Liouville identity
   (`Derivation.apply_wronskian_succ`, `Derivation.apply_wronskian_of_linear_ode`,
   `Derivation.apply_wronskian_pair_of_second_order_ode`)**:
   for `f : Fin (n + 1) → A`, `D (D.wronskian f)` equals the determinant obtained from
   `PaperLib.Derivation.wronskianMatrix D f` by replacing its last row `Fin.last n` with
   `(D : A → A)^[n + 1] ∘ f`;
   consequently, solutions of a monic order-`(n + 1)` linear differential equation satisfy
   `D (D.wronskian f) = -a (Fin.last n) * D.wronskian f`, with constant Wronskian in the
   trace-free case `a (Fin.last n) = 0`.
3. **Integral-domain Wronskian criterion and polynomial specialization
   (`Derivation.wronskian_ne_zero_iff_fraction_wronskian_ne_zero`,
   `Derivation.wronskian_ne_zero_iff_linearIndependent_subfield`,
   `Derivation.wronskian_ne_zero_iff_linearIndependent_of_isFractionRing`,
   `Polynomial.wronskian_derivative'_ne_zero_iff`)**:
   over an integral domain `A` with fraction field `K`, nonvanishing of `D.wronskian f` is
   equivalent to linear independence of `algebraMap A K ∘ f` over the constant subfield of the
   localized derivation on `K`, and to `k`-linear independence of `f` whenever `k` embeds
   faithfully and exhausts all fraction constants—in particular for `Polynomial.derivative'` over
   characteristic-zero fields and integral domains.
4. **Domain-authentic non-vacuity and sharpness witnesses**:
   explicit evaluations on `ℚ[X]` (`![1, X, X ^ 2]` and its `(X + 1)`-multiple), Laurent-polynomial
   trace-free and nonzero-trace second-order ODE witnesses on `ℚ[T;T⁻¹]`, and the characteristic-`2`
   counterexample `![1, X ^ 2]` on `(ZMod 2)[X]`.

## Main declarations

* `PaperLib.Derivation.wronskianMatrix`, `Derivation.det_wronskianMatrix`: `n × n` Wronskian matrix
  of jets and determinant bridge to `Derivation.wronskian`.
* `Derivation.wronskian_fin_two`, `Derivation.wronskian_pair`, `Derivation.wronskian_comp_perm`,
  `Derivation.wronskian_eq_zero_of_eq`, `Derivation.wronskian_cons_of_apply_eq_zero`,
  `Derivation.wronskian_cons_one`: low-order formulas, alternation, degeneracy, and constant-column
  reduction.
* `Derivation.map_iterate_of_intertwine`, `Derivation.map_wronskianMatrix`,
  `Derivation.map_wronskian`: covariance under intertwining maps and ring homomorphisms.
* `Derivation.wronskian_mul_left`, `Derivation.wronskian_mul_right`,
  `Derivation.isUnit_wronskian_mul_left_iff`, `Derivation.wronskian_mul_left_ne_zero_iff`:
  characteristic-free uniform factor scaling and unit invariance.
* `Derivation.apply_wronskian_succ`, `Derivation.apply_wronskian_of_linear_ode`,
  `Derivation.apply_wronskian_eq_zero_of_linear_ode`,
  `Derivation.apply_wronskian_pair_of_second_order_ode`: bordered-row derivative formula and
  algebraic Abel–Liouville trace law.
* `Derivation.wronskian_ne_zero_iff_fraction_wronskian_ne_zero`,
  `Derivation.wronskian_ne_zero_iff_linearIndependent_subfield`,
  `Derivation.wronskian_ne_zero_iff_linearIndependent_of_isFractionRing`,
  `Polynomial.exists_C_eq_of_isFractionRing_derivative'_eq_zero`,
  `Polynomial.wronskian_derivative'_ne_zero_iff`,
  `Polynomial.wronskian_derivative'_ne_zero_iff_of_isDomain`: integral-domain Wronskian
  independence criteria and univariate polynomial specializations.
-/

@[expose] public section

open scoped Matrix Polynomial LaurentPolynomial

namespace PaperLib.Derivation

section Semiring

variable {k A : Type*} [CommSemiring k] [CommSemiring A] [Algebra k A]

/-- The `n × n` Wronskian matrix of `f : Fin n → A` with respect to a `k`-derivation `D`, whose
`(i, j)`-entry is the `i`-th iterated derivative `(D : A → A)^[i.val] (f j)`. -/
def wronskianMatrix (D : Derivation k A A) {n : ℕ} (f : Fin n → A) :
    Matrix (Fin n) (Fin n) A :=
  Matrix.of fun i j ↦ (D : A → A)^[i.val] (f j)

end Semiring

end PaperLib.Derivation

namespace Derivation

open PaperLib.Derivation (wronskianMatrix)

/-! ### Wronskian matrices and basic jet identities -/

section Semiring

variable {k A : Type*} [CommSemiring k] [CommSemiring A] [Algebra k A]

/-- Definitional expansion of `PaperLib.Derivation.wronskianMatrix`. -/
theorem wronskianMatrix_def (D : Derivation k A A) {n : ℕ} (f : Fin n → A) :
    wronskianMatrix D f = Matrix.of fun i j ↦ (D : A → A)^[i.val] (f j) :=
  rfl

@[simp, grind =]
theorem wronskianMatrix_apply (D : Derivation k A A) {n : ℕ} (f : Fin n → A) (i j : Fin n) :
    wronskianMatrix D f i j = (D : A → A)^[i.val] (f j) :=
  rfl

/-- Reindexing a tuple `f : Fin n → A` along `τ : Fin n → Fin n` reindexes the columns of
`PaperLib.Derivation.wronskianMatrix D f`. -/
theorem wronskianMatrix_comp (D : Derivation k A A) {n : ℕ} (f : Fin n → A)
    (τ : Fin n → Fin n) :
    wronskianMatrix D (f ∘ τ) = (wronskianMatrix D f).submatrix id τ :=
  rfl

/-- Every positive iterate of a derivation vanishes at `1`. -/
@[simp]
theorem iterate_succ_map_one (D : Derivation k A A) (m : ℕ) : (D : A → A)^[m + 1] 1 = 0 := by
  rw [Function.iterate_succ_apply, D.map_one_eq_zero, iterate_map_zero]

end Semiring

/-! ### Homomorphism covariance on iterates and Wronskian matrices -/

section IntertwineSemiring

variable {k₁ k₂ A B : Type*} [CommSemiring k₁] [CommSemiring k₂]
  [CommSemiring A] [CommSemiring B] [Algebra k₁ A] [Algebra k₂ B]

/-- Any map `φ : A → B` intertwining `D` and `E` intertwines all iterated derivatives. -/
theorem map_iterate_of_intertwine (D : Derivation k₁ A A) (E : Derivation k₂ B B) (φ : A → B)
    (hφ : ∀ a, φ (D a) = E (φ a)) (m : ℕ) (a : A) :
    φ ((D : A → A)^[m] a) = (E : B → B)^[m] (φ a) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hφ, ih]

/-- Applying an intertwining map `φ : A → B` entrywise to
`PaperLib.Derivation.wronskianMatrix D f` produces
`PaperLib.Derivation.wronskianMatrix E (φ ∘ f)`. -/
theorem map_wronskianMatrix (D : Derivation k₁ A A) (E : Derivation k₂ B B) (φ : A → B)
    (hφ : ∀ a, φ (D a) = E (φ a)) {n : ℕ} (f : Fin n → A) :
    (wronskianMatrix D f).map φ = wronskianMatrix E (φ ∘ f) := by
  ext i j
  exact D.map_iterate_of_intertwine E φ hφ i.val (f j)

end IntertwineSemiring

/-! ### Characteristic-free determinantal identities and alternation -/

section DeterminantalIdentities

variable {k A : Type*} [CommSemiring k] [CommRing A] [Algebra k A]

/-- The determinant of `PaperLib.Derivation.wronskianMatrix D f` coincides with
`D.wronskian f`. -/
@[simp]
theorem det_wronskianMatrix (D : Derivation k A A) {n : ℕ} (f : Fin n → A) :
    (wronskianMatrix D f).det = D.wronskian f := by
  rw [wronskian_def, wronskianMatrix_def]

/-- Explicit formula for the Wronskian of a `2`-tuple `f : Fin 2 → A`:
`D.wronskian f = f 0 * D (f 1) - f 1 * D (f 0)`. -/
theorem wronskian_fin_two (D : Derivation k A A) (f : Fin 2 → A) :
    D.wronskian f = f 0 * D (f 1) - f 1 * D (f 0) := by
  rw [← det_wronskianMatrix, Matrix.det_fin_two]
  simp [sub_eq_add_neg]

/-- Explicit formula for the Wronskian of a pair `![a, b]`:
`D.wronskian ![a, b] = a * D b - b * D a`. -/
theorem wronskian_pair (D : Derivation k A A) (a b : A) :
    D.wronskian ![a, b] = a * D b - b * D a := by
  simpa using D.wronskian_fin_two ![a, b]

/-- Swapping the two entries of a pair negates its Wronskian. -/
theorem wronskian_pair_symm (D : Derivation k A A) (a b : A) :
    D.wronskian ![b, a] = -D.wronskian ![a, b] := by
  rw [D.wronskian_pair, D.wronskian_pair]
  ring

/-- The Wronskian of a repeated pair `![a, a]` vanishes. -/
@[simp]
theorem wronskian_pair_self (D : Derivation k A A) (a : A) :
    D.wronskian ![a, a] = 0 := by
  rw [D.wronskian_pair, sub_self]

/-- Permuting the entries of `f : Fin n → A` by `σ : Equiv.Perm (Fin n)` multiplies `D.wronskian f`
by `Equiv.Perm.sign σ`. -/
theorem wronskian_comp_perm (D : Derivation k A A) {n : ℕ} (f : Fin n → A)
    (σ : Equiv.Perm (Fin n)) :
    D.wronskian (f ∘ σ) = Equiv.Perm.sign σ • D.wronskian f := by
  rw [← det_wronskianMatrix, ← det_wronskianMatrix, D.wronskianMatrix_comp f σ,
    Matrix.det_permute', Units.smul_def, zsmul_eq_mul]

/-- If `f` takes equal values at two distinct indices `i ≠ j`, its Wronskian vanishes. -/
theorem wronskian_eq_zero_of_eq (D : Derivation k A A) {n : ℕ} {f : Fin n → A} {i j : Fin n}
    (hij : i ≠ j) (hf : f i = f j) : D.wronskian f = 0 := by
  rw [← det_wronskianMatrix]
  exact Matrix.det_zero_of_column_eq hij fun r ↦ by simp [hf]

/-- Any tuple with nonzero Wronskian is injective on indices. -/
theorem injective_of_wronskian_ne_zero (D : Derivation k A A) {n : ℕ} {f : Fin n → A}
    (hw : D.wronskian f ≠ 0) : Function.Injective f := by
  intro i j hij
  by_contra hne
  exact hw (D.wronskian_eq_zero_of_eq hne hij)

/-- If any entry `f j` vanishes, then `D.wronskian f = 0`. -/
theorem wronskian_eq_zero_of_apply_eq_zero (D : Derivation k A A) {n : ℕ} {f : Fin n → A}
    {j : Fin n} (hf : f j = 0) : D.wronskian f = 0 := by
  rw [← det_wronskianMatrix]
  exact Matrix.det_eq_zero_of_column_eq_zero j fun i ↦ by simp [hf]

/-- Every member of a tuple with nonzero Wronskian is nonzero. -/
theorem apply_ne_zero_of_wronskian_ne_zero (D : Derivation k A A) {n : ℕ} {f : Fin n → A}
    (hw : D.wronskian f ≠ 0) (j : Fin n) : f j ≠ 0 :=
  fun hj ↦ hw (D.wronskian_eq_zero_of_apply_eq_zero hj)

/-- Prepending a constant `c` (`D c = 0`) to `g : Fin n → A` factors the Wronskian as
`c * D.wronskian (D ∘ g)`. -/
theorem wronskian_cons_of_apply_eq_zero (D : Derivation k A A) {c : A} (hc : D c = 0) {n : ℕ}
    (g : Fin n → A) :
    D.wronskian (Fin.cons c g) = c * D.wronskian (D ∘ g) := by
  rw [← det_wronskianMatrix, ← det_wronskianMatrix, Matrix.det_succ_column_zero,
    Fin.sum_univ_succ]
  have hzero : ∀ r : Fin n, (D : A → A)^[r.val + 1] c = 0 := fun r ↦ by
    rw [Function.iterate_succ_apply, hc, iterate_map_zero]
  have hsub :
      (wronskianMatrix D (Fin.cons c g)).submatrix Fin.succ Fin.succ =
        wronskianMatrix D (D ∘ g) := by
    ext i j
    simp [Function.iterate_succ_apply]
  simp [hzero, hsub]

/-- Prepending `1` to `g : Fin n → A` reduces the Wronskian of order `n + 1` to the order-`n`
Wronskian of `D ∘ g`. -/
@[simp]
theorem wronskian_cons_one (D : Derivation k A A) {n : ℕ} (g : Fin n → A) :
    D.wronskian (Fin.cons 1 g) = D.wronskian (D ∘ g) := by
  simpa using D.wronskian_cons_of_apply_eq_zero D.map_one_eq_zero g

/-- Prepending `algebraMap k A c` to `g : Fin n → A` scales `D.wronskian (D ∘ g)` by `c`. -/
theorem wronskian_cons_algebraMap (D : Derivation k A A) (c : k) {n : ℕ} (g : Fin n → A) :
    D.wronskian (Fin.cons (algebraMap k A c) g) = algebraMap k A c * D.wronskian (D ∘ g) :=
  D.wronskian_cons_of_apply_eq_zero (D.map_algebraMap c) g

end DeterminantalIdentities

/-! ### Covariance of Wronskian determinants along intertwining ring homomorphisms -/

section IntertwineRing

variable {k₁ k₂ A B F : Type*} [CommSemiring k₁] [CommSemiring k₂]
  [CommRing A] [CommRing B] [Algebra k₁ A] [Algebra k₂ B]
  [FunLike F A B] [RingHomClass F A B]

/-- Any ring homomorphism `φ` intertwining `φ ∘ D = E ∘ φ` maps `D.wronskian f` to
`E.wronskian (φ ∘ f)`. -/
theorem map_wronskian (D : Derivation k₁ A A) (E : Derivation k₂ B B) (φ : F)
    (hφ : ∀ a, φ (D a) = E (φ a)) {n : ℕ} (f : Fin n → A) :
    φ (D.wronskian f) = E.wronskian (φ ∘ f) := by
  have hdet := RingHom.map_det (RingHomClass.toRingHom φ) (wronskianMatrix D f)
  rw [RingHom.mapMatrix_apply] at hdet
  change φ (wronskianMatrix D f).det = ((wronskianMatrix D f).map φ).det at hdet
  rw [D.map_wronskianMatrix E φ hφ f] at hdet
  simpa only [det_wronskianMatrix] using hdet

/-- Along an injective ring homomorphism `φ` intertwining `φ ∘ D = E ∘ φ`, nonvanishing of the
Wronskian is preserved and reflected. -/
theorem wronskian_ne_zero_iff_of_injective (D : Derivation k₁ A A) (E : Derivation k₂ B B)
    (φ : F) (hφ : ∀ a, φ (D a) = E (φ a)) (hinj : Function.Injective φ) {n : ℕ}
    (f : Fin n → A) :
    D.wronskian f ≠ 0 ↔ E.wronskian (φ ∘ f) ≠ 0 := by
  rw [← D.map_wronskian E φ hφ f]
  exact (map_ne_zero_iff φ hinj).symm

end IntertwineRing

/-! ### Uniform factor scaling via the lower-triangular Leibniz transition matrix -/

section FactorScaling

variable {k A : Type*} [CommSemiring k] [CommRing A] [Algebra k A]

/-- Multiplying every member of `f : Fin n → A` on the left by `g : A` scales the Wronskian by
`g ^ n`, in arbitrary characteristic and without assuming `D g = 0` or invertibility of `g`. -/
theorem wronskian_mul_left (D : Derivation k A A) (g : A) {n : ℕ} (f : Fin n → A) :
    D.wronskian (fun j ↦ g * f j) = g ^ n * D.wronskian f := by
  let L : Matrix (Fin n) (Fin n) A :=
    Matrix.of fun i m ↦
      if m ≤ i then (i.val.choose m.val : A) * (D : A → A)^[i.val - m.val] g else 0
  have htri : L.IsLowerTriangular := fun i m him ↦ by
    have hlt : i < m := him
    simp [L, not_le_of_gt hlt]
  have hmat : wronskianMatrix D (fun j ↦ g * f j) = L * wronskianMatrix D f := by
    ext i j
    rw [wronskianMatrix_apply, mul_comm g (f j), D.iterate_apply_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun p q ↦ i.val.choose p • ((D : A → A)^[p] (f j) * (D : A → A)^[q] g)),
      Matrix.mul_apply]
    simp only [L, Matrix.of_apply, wronskianMatrix_apply, Fin.le_def]
    rw [Fin.sum_univ_eq_sum_range
        (fun m ↦
          (if m ≤ i.val then (i.val.choose m : A) * (D : A → A)^[i.val - m] g else 0) *
            (D : A → A)^[m] (f j)) n]
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt i.isLt))]
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmi : m ≤ i.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      simp only [hmi, ↓reduceIte, nsmul_eq_mul]
      ring
    · intro m _ hmi
      have him : ¬ m ≤ i.val := by
        simp only [Finset.mem_range] at hmi
        omega
      simp [him]
  rw [← det_wronskianMatrix, ← det_wronskianMatrix, hmat, Matrix.det_mul,
    Matrix.det_of_isLowerTriangular L htri]
  have hdiag : (∏ i : Fin n, L i i) = g ^ n := by
    simp [L]
  rw [hdiag]

/-- Multiplying every member of `f : Fin n → A` on the right by `g : A` scales the Wronskian by
`g ^ n`. -/
theorem wronskian_mul_right (D : Derivation k A A) {n : ℕ} (f : Fin n → A) (g : A) :
    D.wronskian (fun j ↦ f j * g) = D.wronskian f * g ^ n := by
  simp_rw [mul_comm _ g]
  rw [D.wronskian_mul_left, mul_comm]

/-- Scaling every member of `f : Fin n → A` by a scalar `c : k` multiplies the Wronskian by
`c ^ n`. -/
@[simp]
theorem wronskian_smul_left (D : Derivation k A A) (c : k) {n : ℕ} (f : Fin n → A) :
    D.wronskian (fun j ↦ c • f j) = c ^ n • D.wronskian f := by
  simp_rw [Algebra.smul_def]
  rw [D.wronskian_mul_left, ← map_pow]

/-- Scaling a family on the left by a unit `u` preserves and reflects invertibility of the
Wronskian. -/
theorem isUnit_wronskian_mul_left_iff (D : Derivation k A A) {u : A} (hu : IsUnit u) {n : ℕ}
    (f : Fin n → A) :
    IsUnit (D.wronskian (fun j ↦ u * f j)) ↔ IsUnit (D.wronskian f) := by
  rw [D.wronskian_mul_left]
  exact (hu.pow n).mul_left_iff

/-- Scaling a family on the right by a unit `u` preserves and reflects invertibility of the
Wronskian. -/
theorem isUnit_wronskian_mul_right_iff (D : Derivation k A A) {u : A} (hu : IsUnit u) {n : ℕ}
    (f : Fin n → A) :
    IsUnit (D.wronskian (fun j ↦ f j * u)) ↔ IsUnit (D.wronskian f) := by
  rw [D.wronskian_mul_right]
  exact (hu.pow n).mul_right_iff

/-- Scaling a family on the left by a unit `u` preserves and reflects nonvanishing of the Wronskian
over any commutative ring `A`. -/
theorem wronskian_mul_left_ne_zero_iff (D : Derivation k A A) {u : A} (hu : IsUnit u) {n : ℕ}
    (f : Fin n → A) :
    D.wronskian (fun j ↦ u * f j) ≠ 0 ↔ D.wronskian f ≠ 0 := by
  rw [D.wronskian_mul_left]
  simpa using ((hu.pow n).mul_right_inj (b := D.wronskian f) (c := 0)).not

/-- Scaling a family on the right by a unit `u` preserves and reflects nonvanishing of the
Wronskian over any commutative ring `A`. -/
theorem wronskian_mul_right_ne_zero_iff (D : Derivation k A A) {u : A} (hu : IsUnit u) {n : ℕ}
    (f : Fin n → A) :
    D.wronskian (fun j ↦ f j * u) ≠ 0 ↔ D.wronskian f ≠ 0 := by
  rw [D.wronskian_mul_right]
  simpa using ((hu.pow n).mul_left_inj (b := D.wronskian f) (c := 0)).not

end FactorScaling

/-! ### Bordered-row derivative formula and algebraic Abel–Liouville identity -/

section AbelLiouville

variable {k A : Type*} [CommSemiring k] [CommRing A] [Algebra k A]

/-- Row-wise Leibniz formula for the derivative of a determinant under `D`. -/
private theorem apply_det_eq_sum_updateRow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Derivation k A A) (M : Matrix ι ι A) :
    D M.det = ∑ r : ι, (M.updateRow r fun j ↦ D (M r j)).det := by
  have hrow (σ : Equiv.Perm ι) (r : ι) :
      ∏ i : ι, M.updateRow r (fun j ↦ D (M r j)) i (σ i) =
        (∏ i ∈ Finset.univ.erase r, M i (σ i)) * D (M r (σ r)) := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ r), Matrix.updateRow_self]
    congr 1
    exact Finset.prod_congr rfl fun i hi ↦
      congrFun (Matrix.updateRow_ne (Finset.ne_of_mem_erase hi)) (σ i)
  calc
    D M.det = D (Mᵀ).det := by rw [Matrix.det_transpose]
    _ = ∑ σ : Equiv.Perm ι,
          Equiv.Perm.sign σ • ∑ r : ι, ∏ i : ι, M.updateRow r (fun j ↦ D (M r j)) i (σ i) := by
      simp only [Matrix.det_apply, Matrix.transpose_apply, map_sum, map_zsmul, Units.smul_def,
        D.leibniz_prod, smul_eq_mul, hrow]
    _ = ∑ r : ι, ((M.updateRow r fun j ↦ D (M r j))ᵀ).det := by
      simp only [Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [Matrix.det_apply, Units.smul_def]
    _ = ∑ r : ι, (M.updateRow r fun j ↦ D (M r j)).det := by
      refine Finset.sum_congr rfl fun r _ ↦ Matrix.det_transpose _

/-- **Bordered-row derivative formula**: for `f : Fin (n + 1) → A`, `D (D.wronskian f)` equals the
determinant of the matrix obtained from `PaperLib.Derivation.wronskianMatrix D f` by replacing its
last row `Fin.last n` with `j ↦ (D : A → A)^[n + 1] (f j)`. -/
theorem apply_wronskian_succ (D : Derivation k A A) {n : ℕ} (f : Fin (n + 1) → A) :
    D (D.wronskian f) =
      ((wronskianMatrix D f).updateRow (Fin.last n)
        (fun j ↦ (D : A → A)^[n + 1] (f j))).det := by
  rw [← det_wronskianMatrix, apply_det_eq_sum_updateRow, Fin.sum_univ_castSucc]
  have hinit :
      ∑ i : Fin n,
        ((wronskianMatrix D f).updateRow i.castSucc
          (fun j ↦ D (wronskianMatrix D f i.castSucc j))).det = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    refine Matrix.det_zero_of_row_eq (i := i.castSucc) (j := i.succ)
      (by simp [Fin.ext_iff]) ?_
    ext j
    rw [Matrix.updateRow_self,
      Matrix.updateRow_ne (by simp [Fin.ext_iff] : i.succ ≠ i.castSucc)]
    simp [Function.iterate_succ_apply']
  rw [hinit, zero_add]
  congr 2
  ext j
  simp [Function.iterate_succ_apply']

/-- **Algebraic Abel–Liouville identity**: if `f : Fin (n + 1) → A` is a tuple of solutions to the
monic order-`(n + 1)` homogeneous linear differential equation
`D^[n + 1] (f j) + ∑ r : Fin (n + 1), a r * D^[r] (f j) = 0`, then its Wronskian satisfies the
first-order linear equation `D (D.wronskian f) = -a (Fin.last n) * D.wronskian f`. -/
theorem apply_wronskian_of_linear_ode (D : Derivation k A A) {n : ℕ}
    (a : Fin (n + 1) → A) (f : Fin (n + 1) → A)
    (hode : ∀ j : Fin (n + 1),
      (D : A → A)^[n + 1] (f j) + ∑ r : Fin (n + 1), a r * (D : A → A)^[r.val] (f j) = 0) :
    D (D.wronskian f) = -a (Fin.last n) * D.wronskian f := by
  rw [D.apply_wronskian_succ f]
  have hrow :
      (fun j : Fin (n + 1) ↦ (D : A → A)^[n + 1] (f j)) =
        ∑ r : Fin (n + 1), (-a r) • (wronskianMatrix D f r) := by
    ext j
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, wronskianMatrix_apply, smul_eq_mul, neg_mul, Finset.sum_neg_distrib]
    exact eq_neg_of_add_eq_zero_left (hode j)
  rw [hrow, Matrix.det_updateRow_sum, det_wronskianMatrix, smul_eq_mul]

/-- When the subleading coefficient `a (Fin.last n)` vanishes, the Wronskian of any tuple of
solutions to `D^[n + 1] (f j) + ∑ r, a r * D^[r] (f j) = 0` is a constant of `D`. -/
theorem apply_wronskian_eq_zero_of_linear_ode (D : Derivation k A A) {n : ℕ}
    (a : Fin (n + 1) → A) (f : Fin (n + 1) → A)
    (hode : ∀ j : Fin (n + 1),
      (D : A → A)^[n + 1] (f j) + ∑ r : Fin (n + 1), a r * (D : A → A)^[r.val] (f j) = 0)
    (htrace : a (Fin.last n) = 0) :
    D (D.wronskian f) = 0 := by
  rw [D.apply_wronskian_of_linear_ode a f hode, htrace, neg_zero, zero_mul]

/-- Second-order Abel–Liouville identity: if `f : Fin 2 → A` satisfies
`D (D (f j)) + p * D (f j) + q * f j = 0` for both `j`, then
`D (D.wronskian f) = -p * D.wronskian f`. -/
theorem apply_wronskian_pair_of_second_order_ode (D : Derivation k A A) {p q : A}
    (f : Fin 2 → A)
    (hode : ∀ j : Fin 2, D (D (f j)) + p * D (f j) + q * f j = 0) :
    D (D.wronskian f) = -p * D.wronskian f := by
  have hlin : ∀ j : Fin 2,
      (D : A → A)^[2] (f j) + ∑ r : Fin 2, ![q, p] r * (D : A → A)^[r.val] (f j) = 0 := by
    intro j
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, Function.iterate_succ_apply',
      Function.iterate_zero_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination hode j
  simpa using D.apply_wronskian_of_linear_ode ![q, p] f hlin

/-- Second-order Sturm–Liouville constancy: if `f : Fin 2 → A` satisfies `D (D (f j)) + q * f j = 0`
for both `j`, then `D (D.wronskian f) = 0`. -/
theorem apply_wronskian_pair_eq_zero_of_second_order_ode (D : Derivation k A A) {q : A}
    (f : Fin 2 → A) (hode : ∀ j : Fin 2, D (D (f j)) + q * f j = 0) :
    D (D.wronskian f) = 0 := by
  have hp := D.apply_wronskian_pair_of_second_order_ode (p := 0) (q := q) f (fun j ↦ by
    simpa using hode j)
  simpa using hp

end AbelLiouville

/-! ### Integral-domain Wronskian criterion via fraction-field extension -/

section DomainIntertwine

variable {k₁ k₂ A K : Type*} [CommSemiring k₁] [CommSemiring k₂]
  [CommRing A] [Algebra k₁ A] [Field K] [Algebra k₂ K] [Algebra A K] [IsFractionRing A K]

/-- Over a commutative ring `A` admitting a fraction field `K`, `D.wronskian f` is nonzero in `A`
if and only if the fraction-field Wronskian `E.wronskian (algebraMap A K ∘ f)` is nonzero in `K`
for any derivation `E` on `K` extending `D`. -/
theorem wronskian_ne_zero_iff_fraction_wronskian_ne_zero
    (D : Derivation k₁ A A) (E : Derivation k₂ K K)
    (hE : ∀ a : A, E (algebraMap A K a) = algebraMap A K (D a))
    {n : ℕ} (f : Fin n → A) :
    D.wronskian f ≠ 0 ↔ E.wronskian (algebraMap A K ∘ f) ≠ 0 :=
  D.wronskian_ne_zero_iff_of_injective E (algebraMap A K) (fun a ↦ (hE a).symm)
    (IsFractionRing.injective A K) f

/-- Restriction of scalars lifting a derivation `E : Derivation k₂ K K` to a `C`-derivation over any
subfield `C : Subfield K` annihilated by `E`. -/
private def toSubfieldDerivation (E : Derivation k₂ K K) (C : Subfield K)
    (hC : ∀ q ∈ C, E q = 0) : Derivation C K K where
  toFun := E
  map_add' := E.map_add
  map_smul' c x := by
    change E ((c : K) * x) = (c : K) * E x
    rw [E.leibniz, hC c c.prop, smul_zero, add_zero, smul_eq_mul]
  map_one_eq_zero' := E.map_one_eq_zero
  leibniz' := E.leibniz

/-- If `E` extends `D` to the fraction field `K` and `C : Subfield K` is the constant subfield
`{q : K | E q = 0}`, then `D.wronskian f ≠ 0` if and only if `algebraMap A K ∘ f` is `C`-linearly
independent in `K`. -/
theorem wronskian_ne_zero_iff_linearIndependent_subfield
    (D : Derivation k₁ A A) (E : Derivation k₂ K K)
    (hE : ∀ a : A, E (algebraMap A K a) = algebraMap A K (D a))
    (C : Subfield K) (hC : ∀ q : K, q ∈ C ↔ E q = 0) {n : ℕ} (f : Fin n → A) :
    D.wronskian f ≠ 0 ↔ LinearIndependent C (algebraMap A K ∘ f) := by
  let EC : Derivation C K K := toSubfieldDerivation E C fun q hq ↦ (hC q).mp hq
  have hEC : E.wronskian (algebraMap A K ∘ f) = EC.wronskian (algebraMap A K ∘ f) := by
    rw [wronskian_def, wronskian_def]
    rfl
  rw [D.wronskian_ne_zero_iff_fraction_wronskian_ne_zero E hE f, hEC]
  exact EC.wronskian_ne_zero_iff (fun y hy ↦ ⟨⟨y, (hC y).mpr hy⟩, rfl⟩) (algebraMap A K ∘ f)

end DomainIntertwine

section DomainScalars

variable {k A K : Type*} [CommSemiring k] [CommRing A] [Algebra k A] [FaithfulSMul k A]
  [Field K] [Algebra k K] [Algebra A K] [IsScalarTower k A K] [IsFractionRing A K]

/-- Over an integral domain `A` with fraction field `K`, if `k` acts faithfully on `A` and every
fraction constant killed by `E` lies in `algebraMap k K`, then `D.wronskian f ≠ 0` if and only if
`f` is `k`-linearly independent in `A`. -/
theorem wronskian_ne_zero_iff_linearIndependent_of_isFractionRing
    (D : Derivation k A A) (E : Derivation k K K)
    (hE : ∀ a : A, E (algebraMap A K a) = algebraMap A K (D a))
    (hconst : ∀ q : K, E q = 0 → ∃ c : k, algebraMap k K c = q)
    {n : ℕ} (f : Fin n → A) :
    D.wronskian f ≠ 0 ↔ LinearIndependent k f := by
  have hfaith : FaithfulSMul k K := by
    rw [faithfulSMul_iff_algebraMap_injective, IsScalarTower.algebraMap_eq k A K, RingHom.coe_comp]
    exact (IsFractionRing.injective A K).comp (FaithfulSMul.algebraMap_injective k A)
  have hsmul (r : k) (x : A) : algebraMap A K (r • x) = r • algebraMap A K x := by
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply k A K, ← Algebra.smul_def]
  rw [D.wronskian_ne_zero_iff_fraction_wronskian_ne_zero E hE f,
    E.wronskian_ne_zero_iff hconst (algebraMap A K ∘ f)]
  classical
  simp only [Fintype.linearIndependent_iffₛ, Function.comp_apply]
  refine ⟨fun h a b hab ↦ h a b ?_, fun h a b hab ↦ h a b ?_⟩
  · have hmap := congrArg (algebraMap A K) hab
    simpa only [map_sum, hsmul] using hmap
  · refine IsFractionRing.injective A K ?_
    simpa only [map_sum, hsmul] using hab

end DomainScalars

section CanonicalFractionExtension

variable {k A K : Type*} [CommRing k] [CommRing A] [Algebra k A]
  [Field K] [Algebra k K] [Algebra A K] [IsScalarTower k A K] [IsFractionRing A K]

/-- Canonical localization form of `wronskian_ne_zero_iff_fraction_wronskian_ne_zero` for
`((Algebra.linearMap A K).compDer D).extendOfIsLocalization (nonZeroDivisors A)`. -/
theorem wronskian_ne_zero_iff_extendOfIsLocalization_ne_zero
    (D : Derivation k A A) {n : ℕ} (f : Fin n → A) :
    D.wronskian f ≠ 0 ↔
      (((Algebra.linearMap A K).compDer D).extendOfIsLocalization
        (nonZeroDivisors A)).wronskian (algebraMap A K ∘ f) ≠ 0 :=
  D.wronskian_ne_zero_iff_fraction_wronskian_ne_zero
    (((Algebra.linearMap A K).compDer D).extendOfIsLocalization (nonZeroDivisors A))
    (fun a ↦ by simp) f

/-- Canonical localization form of `wronskian_ne_zero_iff_linearIndependent_subfield` for the
canonical fraction-field extension of `D`. -/
theorem wronskian_ne_zero_iff_linearIndependent_subfield_of_isFractionRing
    (D : Derivation k A A) (C : Subfield K)
    (hC : ∀ q : K, q ∈ C ↔
      (((Algebra.linearMap A K).compDer D).extendOfIsLocalization (nonZeroDivisors A)) q = 0)
    {n : ℕ} (f : Fin n → A) :
    D.wronskian f ≠ 0 ↔ LinearIndependent C (algebraMap A K ∘ f) :=
  D.wronskian_ne_zero_iff_linearIndependent_subfield
    (((Algebra.linearMap A K).compDer D).extendOfIsLocalization (nonZeroDivisors A))
    (fun a ↦ by simp) C hC f

/-- Canonical localization form of `wronskian_ne_zero_iff_linearIndependent_of_isFractionRing` for
the canonical fraction-field extension of `D`. -/
theorem wronskian_ne_zero_iff_linearIndependent_of_extendOfIsLocalization [FaithfulSMul k A]
    (D : Derivation k A A)
    (hconst : ∀ q : K,
      (((Algebra.linearMap A K).compDer D).extendOfIsLocalization (nonZeroDivisors A)) q = 0 →
        ∃ c : k, algebraMap k K c = q)
    {n : ℕ} (f : Fin n → A) :
    D.wronskian f ≠ 0 ↔ LinearIndependent k f :=
  D.wronskian_ne_zero_iff_linearIndependent_of_isFractionRing
    (((Algebra.linearMap A K).compDer D).extendOfIsLocalization (nonZeroDivisors A))
    (fun a ↦ by simp) hconst f

end CanonicalFractionExtension

end Derivation

/-! ### Rational-function constants and Wronskian criterion on univariate polynomials -/

namespace Polynomial

/-- Over a characteristic-zero field `K₀`, every element of the rational function field `K`
(`IsFractionRing K₀[X] K`) annihilated by the localized formal derivative `d/dX` lies in the image
of `algebraMap K₀ K`. -/
theorem exists_C_eq_of_isFractionRing_derivative'_eq_zero {K₀ K : Type*}
    [Field K₀] [CharZero K₀] [Field K] [Algebra K₀ K] [Algebra K₀[X] K]
    [IsScalarTower K₀ K₀[X] K] [IsFractionRing K₀[X] K] {x : K}
    (hx : (((Algebra.linearMap K₀[X] K).compDer
      (Polynomial.derivative' : Derivation K₀ K₀[X] K₀[X])).extendOfIsLocalization
        (nonZeroDivisors K₀[X])) x = 0) :
    ∃ c : K₀, algebraMap K₀ K c = x := by
  classical
  let E : Derivation K₀ K K :=
    ((Algebra.linearMap K₀[X] K).compDer
      (Polynomial.derivative' : Derivation K₀ K₀[X] K₀[X])).extendOfIsLocalization
        (nonZeroDivisors K₀[X])
  have hE (p : K₀[X]) : E (algebraMap K₀[X] K p) = algebraMap K₀[X] K p.derivative := by
    simp [E]
  have hex : ∃ n : ℕ, ∃ p q : K₀[X],
      q ≠ 0 ∧ x * algebraMap K₀[X] K q = algebraMap K₀[X] K p ∧ q.natDegree = n := by
    obtain ⟨⟨p, s⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors K₀[X]) x
    exact ⟨(s : K₀[X]).natDegree, p, s, nonZeroDivisors.ne_zero s.prop, hs, rfl⟩
  obtain ⟨p, q, hq0, hxq, hdeg⟩ := Nat.find_spec hex
  have hdiff : x * algebraMap K₀[X] K q.derivative = algebraMap K₀[X] K p.derivative := by
    have hd := congrArg E hxq
    have hx0 : E x = 0 := hx
    rw [E.leibniz, hx0, smul_zero, add_zero, hE q, hE p, smul_eq_mul] at hd
    exact hd
  have hq_deriv : q.derivative = 0 := by
    by_contra hq_ne
    have hlt : q.derivative.natDegree < Nat.find hex :=
      hdeg ▸ Polynomial.natDegree_derivative_lt (Polynomial.derivative_ne_zero.mp hq_ne)
    exact Nat.find_min hex hlt ⟨p.derivative, q.derivative, hq_ne, hdiff, rfl⟩
  have hp_deriv : p.derivative = 0 := by
    apply IsFractionRing.injective K₀[X] K
    rw [map_zero, ← hdiff, hq_deriv, map_zero, mul_zero]
  have hqC : q = C (q.coeff 0) := Polynomial.eq_C_of_derivative_eq_zero hq_deriv
  have hpC : p = C (p.coeff 0) := Polynomial.eq_C_of_derivative_eq_zero hp_deriv
  have hqc0 : q.coeff 0 ≠ 0 := by
    intro hc0
    apply hq0
    rw [hqC, hc0, map_zero]
  refine ⟨p.coeff 0 / q.coeff 0, ?_⟩
  have hunit : algebraMap K₀ K (q.coeff 0) ≠ 0 :=
    (map_ne_zero_iff (algebraMap K₀ K) (RingHom.injective _)).mpr hqc0
  rw [map_div₀, div_eq_iff hunit]
  rw [hqC, hpC, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply K₀ K₀[X] K,
    ← IsScalarTower.algebraMap_apply K₀ K₀[X] K] at hxq
  exact hxq.symm

/-- Over any field `K₀` of characteristic zero, the polynomial Wronskian of `f : Fin n → K₀[X]`
with respect to `Polynomial.derivative'` is nonzero if and only if `f` is `K₀`-linearly
independent. -/
theorem wronskian_derivative'_ne_zero_iff {K₀ : Type*} [Field K₀] [CharZero K₀] {n : ℕ}
    (f : Fin n → K₀[X]) :
    (Polynomial.derivative' : Derivation K₀ K₀[X] K₀[X]).wronskian f ≠ 0 ↔
      LinearIndependent K₀ f :=
  (Polynomial.derivative' : Derivation K₀ K₀[X] K₀[X])
    |>.wronskian_ne_zero_iff_linearIndependent_of_extendOfIsLocalization
      (K := FractionRing K₀[X])
      (fun _ hq ↦ exists_C_eq_of_isFractionRing_derivative'_eq_zero hq) f

/-- Over any characteristic-zero integral domain `R`, the polynomial Wronskian of
`f : Fin n → R[X]` with respect to `Polynomial.derivative'` is nonzero if and only if `f` is
`R`-linearly independent. -/
theorem wronskian_derivative'_ne_zero_iff_of_isDomain {R : Type*} [CommRing R] [IsDomain R]
    [CharZero R] {n : ℕ} (f : Fin n → R[X]) :
    (Polynomial.derivative' : Derivation R R[X] R[X]).wronskian f ≠ 0 ↔
      LinearIndependent R f := by
  refine ⟨Derivation.linearIndependent_of_wronskian_ne_zero _, fun hf ↦ ?_⟩
  let K₀ := FractionRing R
  have hchar : CharZero K₀ := ⟨fun a b hab ↦
    Nat.cast_injective (R := R)
      (IsFractionRing.injective R K₀ (by simpa only [map_natCast] using hab))⟩
  let φ : R[X] →+* K₀[X] := Polynomial.mapRingHom (algebraMap R K₀)
  have hinj : Function.Injective φ :=
    Polynomial.map_injective (algebraMap R K₀) (IsFractionRing.injective R K₀)
  have hintertwine : ∀ p : R[X],
      φ ((Polynomial.derivative' : Derivation R R[X] R[X]) p) =
        (Polynomial.derivative' : Derivation K₀ K₀[X] K₀[X]) (φ p) := fun p ↦ by
    simp only [φ, Polynomial.coe_mapRingHom, Polynomial.derivative'_apply,
      Polynomial.derivative_map]
  rw [(Polynomial.derivative' : Derivation R R[X] R[X]).wronskian_ne_zero_iff_of_injective
    (Polynomial.derivative' : Derivation K₀ K₀[X] K₀[X]) φ hintertwine hinj f,
    wronskian_derivative'_ne_zero_iff]
  classical
  rw [Fintype.linearIndependent_iff] at hf ⊢
  intro c hc
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R) Finset.univ c
  choose r hr using fun j : Fin n ↦ hs j (Finset.mem_univ j)
  have hrel : ∑ j : Fin n, r j • f j = 0 := by
    apply hinj
    rw [map_zero, map_sum]
    simp only [Function.comp_apply] at hc
    have hmul : (s : R) • ∑ j : Fin n, c j • φ (f j) = 0 := by rw [hc, smul_zero]
    rw [Finset.smul_sum] at hmul
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hmul
    change φ (r j • f j) = (s : R) • (c j • φ (f j))
    rw [← smul_assoc, ← hr j, Algebra.smul_def, Polynomial.algebraMap_eq,
      Algebra.smul_def, Polynomial.algebraMap_eq, map_mul]
    simp [φ]
  intro j
  have hr0 : r j = 0 := hf r hrel j
  have hs0 : algebraMap R K₀ (s : R) ≠ 0 :=
    (map_ne_zero_iff (algebraMap R K₀) (IsFractionRing.injective R K₀)).mpr
      (nonZeroDivisors.ne_zero s.prop)
  have hsc : algebraMap R K₀ (s : R) * c j = 0 := by
    have h := hr j
    rw [hr0, map_zero, Algebra.smul_def] at h
    exact h.symm
  exact (mul_eq_zero.mp hsc).resolve_left hs0

end Polynomial

/-! ### Domain-authentic non-vacuity and sharpness witnesses -/

namespace Derivation

/-- On `ℚ[X]`, the quadratic monomial tuple `![1, X, X ^ 2]` has Wronskian `2 ≠ 0` under
`Polynomial.derivative'`. -/
theorem wronskian_rat_poly_monomial_three :
    (Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X]).wronskian
      ![(1 : ℚ[X]), Polynomial.X, Polynomial.X ^ 2] = 2 ∧
    (Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X]).wronskian
      ![(1 : ℚ[X]), Polynomial.X, Polynomial.X ^ 2] ≠ 0 := by
  have hw :
      (Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X]).wronskian
        ![(1 : ℚ[X]), Polynomial.X, Polynomial.X ^ 2] = 2 := by
    rw [wronskian_def, Matrix.det_fin_three]
    simp [Function.iterate_succ_apply']
  refine ⟨hw, ?_⟩
  rw [hw]
  norm_num

/-- Scaling `![1, X, X ^ 2]` on `ℚ[X]` by the non-unit factor `X + 1` yields Wronskian
`(X + 1) ^ 3 * 2 ≠ 0`. -/
theorem wronskian_rat_poly_scaled_monomial_three :
    (Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X]).wronskian
      (fun j ↦ (Polynomial.X + 1 : ℚ[X]) * ![(1 : ℚ[X]), Polynomial.X, Polynomial.X ^ 2] j) =
      (Polynomial.X + 1) ^ 3 * 2 ∧
    (Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X]).wronskian
      (fun j ↦ (Polynomial.X + 1 : ℚ[X]) * ![(1 : ℚ[X]), Polynomial.X, Polynomial.X ^ 2] j) ≠
      0 := by
  have hw :
      (Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X]).wronskian
        (fun j ↦ (Polynomial.X + 1 : ℚ[X]) * ![(1 : ℚ[X]), Polynomial.X, Polynomial.X ^ 2] j) =
        (Polynomial.X + 1) ^ 3 * 2 := by
    rw [wronskian_mul_left, wronskian_rat_poly_monomial_three.1]
  refine ⟨hw, ?_⟩
  rw [hw]
  refine mul_ne_zero (pow_ne_zero 3 ?_) (by norm_num)
  intro h
  have hc := congrArg (fun p : ℚ[X] ↦ p.coeff 1) h
  simp [Polynomial.coeff_one] at hc

private theorem laurent_euler_apply_T (n : ℤ) :
    ((LaurentPolynomial.T 1 : ℚ[T;T⁻¹]) • LaurentPolynomial.derivative' ℚ)
      (LaurentPolynomial.T n : ℚ[T;T⁻¹]) =
      (n : ℚ[T;T⁻¹]) * LaurentPolynomial.T n := by
  rw [_root_.smul_apply, smul_eq_mul, LaurentPolynomial.derivative'_apply,
    LaurentPolynomial.derivative_T, mul_left_comm, ← LaurentPolynomial.T_add, add_sub_cancel]

/-- Non-vacuity witness for trace-free second-order ODE constancy on the Laurent domain `ℚ[T;T⁻¹]`:
under the Euler derivation `E = T 1 • derivative' ℚ`, the independent solutions
`![T 1, T (-1)]` of `E (E y) + (-1) * y = 0` have nonzero constant Wronskian `-2`. -/
theorem exists_laurent_trace_free_ode_wronskian :
    ∃ (E : Derivation ℚ ℚ[T;T⁻¹] ℚ[T;T⁻¹]) (f : Fin 2 → ℚ[T;T⁻¹]),
      (∀ j : Fin 2, E (E (f j)) + (-1 : ℚ[T;T⁻¹]) * f j = 0) ∧
      E.wronskian f = -2 ∧ E.wronskian f ≠ 0 ∧ E (E.wronskian f) = 0 := by
  let E : Derivation ℚ ℚ[T;T⁻¹] ℚ[T;T⁻¹] :=
    (LaurentPolynomial.T 1 : ℚ[T;T⁻¹]) • LaurentPolynomial.derivative' ℚ
  let f : Fin 2 → ℚ[T;T⁻¹] := ![LaurentPolynomial.T 1, LaurentPolynomial.T (-1)]
  have hode : ∀ j : Fin 2, E (E (f j)) + (-1 : ℚ[T;T⁻¹]) * f j = 0 := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · change E (E (LaurentPolynomial.T 1)) + (-1 : ℚ[T;T⁻¹]) * LaurentPolynomial.T 1 = 0
      rw [laurent_euler_apply_T, Int.cast_one, one_mul, laurent_euler_apply_T]
      ring
    · change E (E (LaurentPolynomial.T (-1))) + (-1 : ℚ[T;T⁻¹]) * LaurentPolynomial.T (-1) = 0
      rw [laurent_euler_apply_T, Int.cast_neg, Int.cast_one, neg_one_mul, map_neg,
        laurent_euler_apply_T]
      ring
  have hw : E.wronskian f = -2 := by
    change E.wronskian ![LaurentPolynomial.T 1, LaurentPolynomial.T (-1)] = -2
    rw [E.wronskian_pair]
    simp only [E, laurent_euler_apply_T, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul,
      mul_neg, ← LaurentPolynomial.T_add, add_neg_cancel, neg_add_cancel, LaurentPolynomial.T_zero]
    ring
  refine ⟨E, f, hode, hw, ?_, E.apply_wronskian_pair_eq_zero_of_second_order_ode f hode⟩
  rw [hw]
  have hC := (map_ne_zero_iff LaurentPolynomial.C (RingHom.injective _)).mpr
    (show (-2 : ℚ) ≠ 0 by norm_num)
  rwa [_root_.map_neg, _root_.map_ofNat] at hC

/-- Active non-vacuity witness for the algebraic Abel–Liouville identity with nonzero trace on
`ℚ[T;T⁻¹]`: under `E = T 1 • derivative' ℚ`, `![T 1, T 2]` solves
`E (E y) + (-3) * E y + 2 * y = 0` with nonconstant Wronskian `T 3` satisfying
`E (E.wronskian g) = 3 * T 3 ≠ 0`. -/
theorem exists_laurent_nonzero_trace_ode_wronskian :
    ∃ (E : Derivation ℚ ℚ[T;T⁻¹] ℚ[T;T⁻¹]) (g : Fin 2 → ℚ[T;T⁻¹]),
      (∀ j : Fin 2, E (E (g j)) + (-3 : ℚ[T;T⁻¹]) * E (g j) + 2 * g j = 0) ∧
      E.wronskian g = LaurentPolynomial.T 3 ∧
      E (E.wronskian g) = 3 * LaurentPolynomial.T 3 ∧
      E (E.wronskian g) ≠ 0 := by
  let E : Derivation ℚ ℚ[T;T⁻¹] ℚ[T;T⁻¹] :=
    (LaurentPolynomial.T 1 : ℚ[T;T⁻¹]) • LaurentPolynomial.derivative' ℚ
  let g : Fin 2 → ℚ[T;T⁻¹] := ![LaurentPolynomial.T 1, LaurentPolynomial.T 2]
  have hode : ∀ j : Fin 2, E (E (g j)) + (-3 : ℚ[T;T⁻¹]) * E (g j) + 2 * g j = 0 := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · change E (E (LaurentPolynomial.T 1)) + (-3 : ℚ[T;T⁻¹]) * E (LaurentPolynomial.T 1) +
        2 * LaurentPolynomial.T 1 = 0
      rw [laurent_euler_apply_T, Int.cast_one, one_mul, laurent_euler_apply_T, Int.cast_one,
        one_mul]
      ring
    · change E (E (LaurentPolynomial.T 2)) + (-3 : ℚ[T;T⁻¹]) * E (LaurentPolynomial.T 2) +
        2 * LaurentPolynomial.T 2 = 0
      have h2 : E (LaurentPolynomial.T 2) = 2 * LaurentPolynomial.T 2 := by simp [E]
      have h22 : E (E (LaurentPolynomial.T 2)) = 4 * LaurentPolynomial.T 2 := by
        rw [h2, E.leibniz, E.map_ofNat 2, smul_zero, add_zero, smul_eq_mul, h2]
        ring
      rw [h22, h2]
      ring
  have hw : E.wronskian g = LaurentPolynomial.T 3 := by
    change E.wronskian ![LaurentPolynomial.T 1, LaurentPolynomial.T 2] = LaurentPolynomial.T 3
    rw [E.wronskian_pair]
    simp only [E, laurent_euler_apply_T, Int.cast_one, Int.cast_ofNat, one_mul]
    calc
      LaurentPolynomial.T 1 * (2 * LaurentPolynomial.T 2) -
          LaurentPolynomial.T 2 * LaurentPolynomial.T 1
        = 2 * (LaurentPolynomial.T 1 * LaurentPolynomial.T 2) -
            LaurentPolynomial.T 2 * LaurentPolynomial.T 1 := by ring
      _ = 2 * LaurentPolynomial.T (1 + 2) - LaurentPolynomial.T (2 + 1) := by
            rw [← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
      _ = LaurentPolynomial.T 3 := by norm_num; ring
  have hEw : E (E.wronskian g) = 3 * LaurentPolynomial.T 3 := by
    rw [E.apply_wronskian_pair_of_second_order_ode g hode, hw]
    ring
  refine ⟨E, g, hode, hw, hEw, ?_⟩
  rw [hEw]
  have hT3 : (LaurentPolynomial.T 3 : ℚ[T;T⁻¹]) ≠ 0 := by
    intro h0
    have h1 : (1 : ℚ[T;T⁻¹]) = 0 := by
      calc
        (1 : ℚ[T;T⁻¹]) = LaurentPolynomial.T (3 + (-3)) := by simp
        _ = LaurentPolynomial.T 3 * LaurentPolynomial.T (-3) := LaurentPolynomial.T_add 3 (-3)
        _ = 0 := by rw [h0, zero_mul]
    exact one_ne_zero h1
  have h3 := (map_ne_zero_iff LaurentPolynomial.C (RingHom.injective _)).mpr
    (show (3 : ℚ) ≠ 0 by norm_num)
  rw [_root_.map_ofNat] at h3
  exact mul_ne_zero h3 hT3

/-- Positive-characteristic sharpness witness on `(ZMod 2)[X]`: the pair `![1, X ^ 2]` is
`ZMod 2`-linearly independent, yet its Wronskian under `Polynomial.derivative'` vanishes because
`X ^ 2` is a non-scalar constant of `d/dX` in characteristic `2`. -/
theorem exists_char_two_linearIndependent_wronskian_eq_zero :
    ∃ f : Fin 2 → (ZMod 2)[X],
      LinearIndependent (ZMod 2) f ∧
      (Polynomial.derivative' : Derivation (ZMod 2) (ZMod 2)[X] (ZMod 2)[X]).wronskian f = 0 := by
  refine ⟨![(1 : (ZMod 2)[X]), Polynomial.X ^ 2], ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 0) hc
    have h2 := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 2) hc
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply,
      Polynomial.coeff_one, Polynomial.coeff_X_pow, Polynomial.coeff_zero,
      smul_eq_mul] at h0 h2
    fin_cases i
    · simpa using h0
    · simpa using h2
  · rw [wronskian_pair]
    simp only [Polynomial.derivative'_apply, Polynomial.derivative_one, mul_zero, sub_zero,
      Polynomial.derivative_X_pow]
    rw [CharP.cast_eq_zero (ZMod 2) 2, map_zero, zero_mul, mul_zero]

end Derivation
