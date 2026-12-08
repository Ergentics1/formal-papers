module

public import PaperLib.FieldTheory.DifferentialGalois.Simple
public import PaperLib.FieldTheory.DifferentialGalois.System
public import PaperLib.RingTheory.Derivation.Polynomial
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.HopfAlgebra

/-!
# Universal Matrix Differential Coordinate Algebras and Picard--Vessiot Foundations

This module constructs the universal matrix differential coordinate algebra on
`TauCeti.GeneralLinear.CoordinateRing F n` over a differential ring or field `(F, D_F)`, proves its
universal bijection with fundamental solution matrices in `GL (Fin n) R`, defines differential
`F`-algebra morphisms, differential Galois groups, and Picard--Vessiot rings and field extensions,
constructs the tensor-product derivation on `R₁ ⊗[F] R₂`, and provides concrete `[Nontrivial]`
positive and negative witnesses over `ℚ` and `ℚ[X]`.

## Main declarations

- `Derivation.apply_mvPolynomial_aeval`: multivariate polynomial evaluation chain rule expressed
  via `MvPolynomial.coeffDerivation` and `MvPolynomial.pderiv`.
- `Derivation.IsDifferentialAlgHom`, `Derivation.IsDifferentialAlgHom.isFundamentalMatrix_map`,
  `Derivation.IsDifferentialAlgEquiv`, `Derivation.isDifferentialAlgEquiv_iff_conjAlgEquiv_eq`,
  `Derivation.diffGal`: differential `F`-algebra homomorphisms, equivalences, conjugation
  characterization, fundamental-matrix transport, and differential Galois groups.
- `Derivation.polySystemDerivation`, `Derivation.univSystemDerivation`,
  `Derivation.univFundamentalMatrix`, `Derivation.isFundamentalMatrix_univFundamentalMatrix`,
  `Derivation.adjoin_univFundamentalMatrix`, `Derivation.coordRingLift`,
  `Derivation.fundamentalMatrixOfAlgHom`, `Derivation.isDifferentialAlgHom_iff_isFundamentalMatrix`,
  `Derivation.diffAlgHomEquivFundamentalMatrix`, `Derivation.instNontrivialCoordinateRing`:
  universal system derivation on `TauCeti.GeneralLinear.CoordinateRing F n` and its universal
  bijection with fundamental solution matrices.
- `Derivation.HasNoNewConstants`, `Derivation.toBaseConstantSubfield`,
  `Derivation.isFundamentalMatrix_toConstantSubring_iff`,
  `Derivation.isFundamentalMatrix_toBaseConstantSubfield_iff`,
  `Derivation.IsPicardVessiotRingFor`, `Derivation.IsPicardVessiotRing`,
  `Derivation.IsPicardVessiotExtensionFor`, `Derivation.IsPicardVessiotExtension`: no-new-constants
  condition and Picard--Vessiot ring and field extension predicates.
- `Derivation.tensorDerivation`, `Derivation.tensorDerivation_tmul`,
  `Derivation.tensorDerivation_algebraMap_left`, `Derivation.tensorDerivation_algebraMap_right`,
  `Derivation.tensorDerivation_extends`: tensor-product derivation `D₁ ⊗ id + id ⊗ D₂` on
  `R₁ ⊗[F] R₂`.
- `Derivation.ratNilpotentMat`, `Derivation.isPicardVessiotRingFor_rat_polynomial`,
  `Derivation.isPicardVessiotRing_rat_polynomial`, `Derivation.not_isPicardVessiotRing_rat_one`,
  `Derivation.algEquivAevalXAddC_one_mem_diffGal`, `Derivation.algEquivAevalNegX_notMem_diffGal`:
  concrete `[Nontrivial]` witnesses over `ℚ` and `ℚ[X]`.
-/

@[expose] public section

open scoped Matrix Polynomial TensorProduct

namespace Derivation

/-! ### Multivariate polynomial evaluation chain rule -/

section MvChainRule
variable {k R S σ : Type*} [CommSemiring k] [CommSemiring R] [Algebra k R]

/-- Multivariate polynomial chain rule: if `D_S` extends `D_R` along `algebraMap R S`, then
applying `D_S` to `MvPolynomial.aeval x p` decomposes into evaluating
`MvPolynomial.coeffDerivation σ D_R p` plus the sum of partial derivatives `MvPolynomial.pderiv i p`
weighted by `D_S (x i)`. -/
theorem apply_mvPolynomial_aeval [CommSemiring S] [Algebra k S] [Algebra R S]
    {D_R : Derivation k R R} {D_S : Derivation k S S}
    (h_ext : ∀ r : R, D_S (algebraMap R S r) = algebraMap R S (D_R r))
    (x : σ → S) (p : MvPolynomial σ R) :
    D_S (MvPolynomial.aeval x p) = MvPolynomial.aeval x (MvPolynomial.coeffDerivation σ D_R p) +
      ∑ i ∈ p.vars, MvPolynomial.aeval x (MvPolynomial.pderiv i p) * D_S (x i) := by
  classical
  have hpad (q : MvPolynomial σ R) {U : Finset σ} (hU : q.vars ⊆ U) :
      ∑ i ∈ q.vars, MvPolynomial.aeval x (MvPolynomial.pderiv i q) * D_S (x i) =
        ∑ i ∈ U, MvPolynomial.aeval x (MvPolynomial.pderiv i q) * D_S (x i) :=
    Finset.sum_subset hU fun i _ hi ↦ by
      rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars hi, map_zero, zero_mul]
  induction p using MvPolynomial.induction_on with
  | C r => simp [MvPolynomial.vars_C, h_ext]
  | add p q hp hq =>
    let U := (p + q).vars ∪ p.vars ∪ q.vars
    rw [map_add, map_add, hp, hq,
      hpad p (U := U) (fun _ h ↦ Finset.mem_union_left _ (Finset.mem_union_right _ h)),
      hpad q (U := U) (fun _ h ↦ Finset.mem_union_right _ h),
      hpad (p + q) (U := U) (fun _ h ↦ Finset.mem_union_left _ (Finset.mem_union_left _ h)),
      map_add, map_add]
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    exact add_add_add_comm _ _ _ _
  | mul_X p j hp =>
    let U := (p * MvPolynomial.X j).vars ∪ insert j p.vars
    have hjU : j ∈ U := Finset.mem_union_right _ (Finset.mem_insert_self j p.vars)
    rw [map_mul, MvPolynomial.aeval_X, D_S.leibniz, smul_eq_mul, smul_eq_mul, hp,
      (MvPolynomial.coeffDerivation σ D_R).leibniz, MvPolynomial.coeffDerivation_X, smul_zero,
      zero_add, smul_eq_mul, map_mul, MvPolynomial.aeval_X,
      hpad p (U := U) (fun _ h ↦ Finset.mem_union_right _ (Finset.mem_insert_of_mem h)),
      hpad (p * MvPolynomial.X j) (U := U) Finset.subset_union_left]
    have hsplit : ∀ i ∈ U,
        MvPolynomial.aeval x (MvPolynomial.pderiv i (p * MvPolynomial.X j)) * D_S (x i) =
          x j * (MvPolynomial.aeval x (MvPolynomial.pderiv i p) * D_S (x i)) +
            (if i = j then MvPolynomial.aeval x p * D_S (x j) else 0) := fun i _ ↦ by
      rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, MvPolynomial.aeval_X]
      by_cases hij : j = i
      · subst hij
        simp [add_mul, mul_comm (MvPolynomial.aeval x (MvPolynomial.pderiv j p)) (x j), mul_assoc]
      · simp [hij, Ne.symm hij, mul_comm (MvPolynomial.aeval x (MvPolynomial.pderiv i p)) (x j),
          mul_assoc]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq' U j]
    simp only [hjU, ↓reduceIte, ← Finset.mul_sum, mul_add]
    ac_rfl

end MvChainRule

/-! ### Differential algebra morphisms and differential Galois groups -/

section Morphisms
variable {k F R₁ R₂ R₃ : Type*} [CommSemiring k] [CommSemiring F]
  [CommSemiring R₁] [CommSemiring R₂] [CommSemiring R₃]
  [Algebra k R₁] [Algebra k R₂] [Algebra k R₃]
  [Algebra F R₁] [Algebra F R₂] [Algebra F R₃]

/-- Predicate asserting that an `F`-algebra homomorphism `φ : R₁ →ₐ[F] R₂` intertwines derivations
`D₁` and `D₂` via `φ (D₁ x) = D₂ (φ x)`. -/
def IsDifferentialAlgHom (D₁ : Derivation k R₁ R₁) (D₂ : Derivation k R₂ R₂)
    (φ : R₁ →ₐ[F] R₂) : Prop := ∀ x : R₁, φ (D₁ x) = D₂ (φ x)

/-- Unfolding characterization of `IsDifferentialAlgHom`. -/
@[simp, grind =] theorem isDifferentialAlgHom_iff {D₁ : Derivation k R₁ R₁}
    {D₂ : Derivation k R₂ R₂} {φ : R₁ →ₐ[F] R₂} :
    IsDifferentialAlgHom D₁ D₂ φ ↔ ∀ x : R₁, φ (D₁ x) = D₂ (φ x) := Iff.rfl

/-- The identity `F`-algebra homomorphism is a differential `F`-algebra homomorphism. -/
theorem IsDifferentialAlgHom.id (D₁ : Derivation k R₁ R₁) :
    IsDifferentialAlgHom D₁ D₁ (AlgHom.id F R₁) := fun _ ↦ rfl

/-- Composition of differential `F`-algebra homomorphisms is a differential `F`-algebra
homomorphism. -/
theorem IsDifferentialAlgHom.comp {D₁ : Derivation k R₁ R₁} {D₂ : Derivation k R₂ R₂}
    {D₃ : Derivation k R₃ R₃} {ψ : R₂ →ₐ[F] R₃} {φ : R₁ →ₐ[F] R₂}
    (hψ : IsDifferentialAlgHom D₂ D₃ ψ) (hφ : IsDifferentialAlgHom D₁ D₂ φ) :
    IsDifferentialAlgHom D₁ D₃ (ψ.comp φ) := fun x ↦ by
  rw [AlgHom.comp_apply, hφ x, hψ (φ x), AlgHom.comp_apply]

/-- Predicate asserting that an `F`-algebra equivalence `e : R₁ ≃ₐ[F] R₂` intertwines derivations
`D₁` and `D₂` via `e (D₁ x) = D₂ (e x)`. -/
def IsDifferentialAlgEquiv (D₁ : Derivation k R₁ R₁) (D₂ : Derivation k R₂ R₂)
    (e : R₁ ≃ₐ[F] R₂) : Prop := ∀ x : R₁, e (D₁ x) = D₂ (e x)

/-- Unfolding characterization of `IsDifferentialAlgEquiv`. -/
@[simp, grind =] theorem isDifferentialAlgEquiv_iff {D₁ : Derivation k R₁ R₁}
    {D₂ : Derivation k R₂ R₂} {e : R₁ ≃ₐ[F] R₂} :
    IsDifferentialAlgEquiv D₁ D₂ e ↔ ∀ x : R₁, e (D₁ x) = D₂ (e x) := Iff.rfl

/-- Every differential `F`-algebra equivalence induces a differential `F`-algebra homomorphism. -/
theorem IsDifferentialAlgEquiv.toAlgHom {D₁ : Derivation k R₁ R₁} {D₂ : Derivation k R₂ R₂}
    {e : R₁ ≃ₐ[F] R₂} (he : IsDifferentialAlgEquiv D₁ D₂ e) :
    IsDifferentialAlgHom D₁ D₂ (e : R₁ →ₐ[F] R₂) := he

/-- The identity `F`-algebra equivalence is a differential `F`-algebra equivalence. -/
theorem IsDifferentialAlgEquiv.refl (D₁ : Derivation k R₁ R₁) :
    IsDifferentialAlgEquiv D₁ D₁ (AlgEquiv.refl : R₁ ≃ₐ[F] R₁) := fun _ ↦ rfl

/-- Symmetry of differential `F`-algebra equivalences. -/
theorem IsDifferentialAlgEquiv.symm {D₁ : Derivation k R₁ R₁} {D₂ : Derivation k R₂ R₂}
    {e : R₁ ≃ₐ[F] R₂} (he : IsDifferentialAlgEquiv D₁ D₂ e) :
    IsDifferentialAlgEquiv D₂ D₁ e.symm := fun y ↦
  e.injective (by rw [e.apply_symm_apply, he, e.apply_symm_apply])

/-- Transitivity of differential `F`-algebra equivalences. -/
theorem IsDifferentialAlgEquiv.trans {D₁ : Derivation k R₁ R₁} {D₂ : Derivation k R₂ R₂}
    {D₃ : Derivation k R₃ R₃} {e₁ : R₁ ≃ₐ[F] R₂} {e₂ : R₂ ≃ₐ[F] R₃}
    (h₁ : IsDifferentialAlgEquiv D₁ D₂ e₁) (h₂ : IsDifferentialAlgEquiv D₂ D₃ e₂) :
    IsDifferentialAlgEquiv D₁ D₃ (e₁.trans e₂) := fun x ↦ by
  rw [AlgEquiv.trans_apply, h₁ x, h₂ (e₁ x), AlgEquiv.trans_apply]

/-- An `F`-algebra equivalence `e : R₁ ≃ₐ[F] R₂` (compatible with `k`-scalars) intertwines `D₁`
and `D₂` if and only if conjugating `D₁` along `e.restrictScalars k` equals `D₂`. -/
theorem isDifferentialAlgEquiv_iff_conjAlgEquiv_eq [Algebra k F]
    [IsScalarTower k F R₁] [IsScalarTower k F R₂]
    {D₁ : Derivation k R₁ R₁} {D₂ : Derivation k R₂ R₂} {e : R₁ ≃ₐ[F] R₂} :
    IsDifferentialAlgEquiv D₁ D₂ e ↔
      PaperLib.DifferentialGalois.conjAlgEquiv (e.restrictScalars k) D₁ = D₂ := by
  constructor
  · intro he; ext y
    simpa [PaperLib.DifferentialGalois.conjAlgEquiv_apply] using he (e.symm y)
  · intro h x
    simpa [PaperLib.DifferentialGalois.conjAlgEquiv_apply] using
      congrArg (fun D : Derivation k R₂ R₂ ↦ D (e x)) h

end Morphisms

section MorphismsMatrix
variable {k F R₁ R₂ ι : Type*} [CommSemiring k] [CommSemiring F] [CommRing R₁] [CommRing R₂]
  [Algebra k R₁] [Algebra k R₂] [Algebra F R₁] [Algebra F R₂] [Fintype ι] [DecidableEq ι]

/-- Transport of fundamental solution matrices along a differential `F`-algebra homomorphism
`φ : R₁ →ₐ[F] R₂`. -/
theorem IsDifferentialAlgHom.isFundamentalMatrix_map {D₁ : Derivation k R₁ R₁}
    {D₂ : Derivation k R₂ R₂} {φ : R₁ →ₐ[F] R₂} (hφ : IsDifferentialAlgHom D₁ D₂ φ)
    {A : Matrix ι ι F} {Z : Matrix.GeneralLinearGroup ι R₁}
    (hZ : D₁.IsFundamentalMatrix (A.map (algebraMap F R₁)) Z) :
    D₂.IsFundamentalMatrix (A.map (algebraMap F R₂))
      (Matrix.GeneralLinearGroup.map φ.toRingHom Z) := by
  rw [isFundamentalMatrix_iff, isMatrixSolution_iff] at hZ ⊢
  ext i j
  simp only [Matrix.map_apply, Matrix.GeneralLinearGroup.map_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, Matrix.mul_apply]
  rw [← isDifferentialAlgHom_iff.mp hφ]
  have hij := congrFun (congrFun hZ i) j
  simp only [Matrix.map_apply, Matrix.mul_apply] at hij
  rw [hij, map_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [map_mul, AlgHom.commutes]

end MorphismsMatrix

section DiffGal
variable {k R : Type*} [CommSemiring k] [CommSemiring R] [Algebra k R]

/-- The differential Galois group $\mathrm{Gal}_\partial(R/F)$ of a differential `F`-algebra
`(R, D_R)`, realized as the subgroup of `R ≃ₐ[F] R` commuting with `D_R`. -/
def diffGal (F : Type*) [CommSemiring F] [Algebra F R] (D_R : Derivation k R R) :
    Subgroup (R ≃ₐ[F] R) where
  carrier := {σ | ∀ x : R, σ (D_R x) = D_R (σ x)}
  one_mem' _ := rfl
  mul_mem' {σ τ} hσ hτ x := by rw [AlgEquiv.mul_apply, hτ x, hσ (τ x), AlgEquiv.mul_apply]
  inv_mem' {σ} hσ y := IsDifferentialAlgEquiv.symm hσ y

/-- Membership characterization for `diffGal F D_R`. -/
@[simp, grind =] theorem mem_diffGal_iff {F : Type*} [CommSemiring F] [Algebra F R]
    {D_R : Derivation k R R} {σ : R ≃ₐ[F] R} :
    σ ∈ diffGal F D_R ↔ ∀ x : R, σ (D_R x) = D_R (σ x) := Iff.rfl

end DiffGal

/-! ### Universal matrix differential coordinate algebra -/

/-- Over any nontrivial commutative ring `F`, `TauCeti.GeneralLinear.CoordinateRing F n` is
nontrivial via the identity-matrix counit `TauCeti.GeneralLinear.counit F n`. -/
instance instNontrivialCoordinateRing {F : Type*} [CommRing F] [Nontrivial F] (n : ℕ) :
    Nontrivial (TauCeti.GeneralLinear.CoordinateRing F n) :=
  (TauCeti.GeneralLinear.counit F n).toRingHom.domain_nontrivial

section UnivMatrix
variable (F : Type*) [CommRing F]

/-- The localized generic matrix `TauCeti.GeneralLinear.localizedGenericMatrix F n` bundled as an
element of `Matrix.GeneralLinearGroup (Fin n) (TauCeti.GeneralLinear.CoordinateRing F n)`. -/
noncomputable def univFundamentalMatrix (n : ℕ) :
    Matrix.GeneralLinearGroup (Fin n) (TauCeti.GeneralLinear.CoordinateRing F n) :=
  Matrix.GeneralLinearGroup.mk'' (TauCeti.GeneralLinear.localizedGenericMatrix F n)
    (TauCeti.GeneralLinear.isUnit_det_localizedGenericMatrix F n)

/-- Coercion of `univFundamentalMatrix F n` to a matrix equals `localizedGenericMatrix F n`. -/
theorem univFundamentalMatrix_def (n : ℕ) :
    (univFundamentalMatrix F n : Matrix (Fin n) (Fin n)
      (TauCeti.GeneralLinear.CoordinateRing F n)) =
      TauCeti.GeneralLinear.localizedGenericMatrix F n := rfl

/-- Entry `(i, j)` of `univFundamentalMatrix F n` is the coordinate image of `X (i, j)`. -/
@[simp, grind =] theorem univFundamentalMatrix_apply (n : ℕ) (i j : Fin n) :
    (univFundamentalMatrix F n : Matrix (Fin n) (Fin n)
      (TauCeti.GeneralLinear.CoordinateRing F n)) i j =
      TauCeti.GeneralLinear.coordinateRingMap F n (MvPolynomial.X (i, j)) :=
  TauCeti.GeneralLinear.localizedGenericMatrix_apply F n i j

/-- `TauCeti.GeneralLinear.CoordinateRing F n` is generated as an `F`-algebra by the entries of
`univFundamentalMatrix F n` together with `(↑(univFundamentalMatrix F n)⁻¹).det`. -/
theorem adjoin_univFundamentalMatrix (n : ℕ) :
    Algebra.adjoin F (Set.range (fun ij : Fin n × Fin n ↦
        (univFundamentalMatrix F n :
          Matrix (Fin n) (Fin n) (TauCeti.GeneralLinear.CoordinateRing F n)) ij.1 ij.2) ∪
      {(((univFundamentalMatrix F n)⁻¹ :
          Matrix.GeneralLinearGroup (Fin n) (TauCeti.GeneralLinear.CoordinateRing F n)) :
          Matrix (Fin n) (Fin n) (TauCeti.GeneralLinear.CoordinateRing F n)).det}) = ⊤ := by
  let U := TauCeti.GeneralLinear.CoordinateRing F n
  let Z : Matrix.GeneralLinearGroup (Fin n) U := univFundamentalMatrix F n
  let S : Subalgebra F U := Algebra.adjoin F
    (Set.range (fun ij : Fin n × Fin n ↦ (Z : Matrix (Fin n) (Fin n) U) ij.1 ij.2) ∪
      {(↑Z⁻¹ : Matrix (Fin n) (Fin n) U).det})
  have hpoly : (TauCeti.GeneralLinear.coordinateRingMap F n).range ≤ S := by
    rw [MvPolynomial.aeval_unique (TauCeti.GeneralLinear.coordinateRingMap F n),
      MvPolynomial.aeval_range]
    refine Algebra.adjoin_mono ?_
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact Set.mem_union_left _ ⟨(i, j), univFundamentalMatrix_apply F n i j⟩
  have hinv_mem : (↑Z⁻¹ : Matrix (Fin n) (Fin n) U).det ∈ S :=
    Algebra.subset_adjoin (Set.mem_union_right _ (Set.mem_singleton _))
  have hmul_det : TauCeti.GeneralLinear.coordinateRingMap F n
      (Matrix.det (Matrix.mvPolynomialX (Fin n) (Fin n) F)) *
      (↑Z⁻¹ : Matrix (Fin n) (Fin n) U).det = 1 := by
    rw [← TauCeti.GeneralLinear.det_localizedGenericMatrix]
    change (Z : Matrix (Fin n) (Fin n) U).det * (↑Z⁻¹ : Matrix (Fin n) (Fin n) U).det = 1
    rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
  rw [eq_top_iff]
  intro z _
  obtain ⟨m, p, hz⟩ :=
    IsLocalization.Away.surj (Matrix.det (Matrix.mvPolynomialX (Fin n) (Fin n) F)) z
  rw [← TauCeti.GeneralLinear.coordinateRingMap_apply,
    ← TauCeti.GeneralLinear.coordinateRingMap_apply] at hz
  have hpow : (TauCeti.GeneralLinear.coordinateRingMap F n
      (Matrix.det (Matrix.mvPolynomialX (Fin n) (Fin n) F))) ^ m *
      ((↑Z⁻¹ : Matrix (Fin n) (Fin n) U).det) ^ m = 1 := by rw [← mul_pow, hmul_det, one_pow]
  have hzeq : z = TauCeti.GeneralLinear.coordinateRingMap F n p *
      ((↑Z⁻¹ : Matrix (Fin n) (Fin n) U).det) ^ m := by
    calc
      z = z * ((TauCeti.GeneralLinear.coordinateRingMap F n
            (Matrix.det (Matrix.mvPolynomialX (Fin n) (Fin n) F))) ^ m *
            ((↑Z⁻¹ : Matrix (Fin n) (Fin n) U).det) ^ m) := by rw [hpow, mul_one]
      _ = (z * (TauCeti.GeneralLinear.coordinateRingMap F n
            (Matrix.det (Matrix.mvPolynomialX (Fin n) (Fin n) F))) ^ m) *
            ((↑Z⁻¹ : Matrix (Fin n) (Fin n) U).det) ^ m := by rw [mul_assoc]
      _ = TauCeti.GeneralLinear.coordinateRingMap F n p *
            ((↑Z⁻¹ : Matrix (Fin n) (Fin n) U).det) ^ m := by rw [hz]
  rw [hzeq]
  exact S.mul_mem (hpoly ⟨p, rfl⟩) (S.pow_mem hinv_mem m)

end UnivMatrix

section UnivLiftDef
variable (F : Type*) [CommRing F] {R : Type*} [CommRing R] [Algebra F R] {n : ℕ}

/-- The `F`-algebra homomorphism `CoordinateRing F n →ₐ[F] R` classifying an invertible matrix
`Z : Matrix.GeneralLinearGroup (Fin n) R`. -/
noncomputable def coordRingLift (Z : Matrix.GeneralLinearGroup (Fin n) R) :
    TauCeti.GeneralLinear.CoordinateRing F n →ₐ[F] R :=
  IsLocalization.Away.liftAlgHom (Matrix.det (Matrix.mvPolynomialX (Fin n) (Fin n) F))
    (f := MvPolynomial.aeval (R := F)
      fun ij : Fin n × Fin n ↦ (Z : Matrix (Fin n) (Fin n) R) ij.1 ij.2)
    (by
      rw [AlgHom.map_det, AlgHom.mapMatrix_apply]
      have hmat : (Matrix.mvPolynomialX (Fin n) (Fin n) F).map
          (MvPolynomial.aeval (R := F)
            fun ij : Fin n × Fin n ↦ (Z : Matrix (Fin n) (Fin n) R) ij.1 ij.2) =
          (Z : Matrix (Fin n) (Fin n) R) := by ext i j; simp
      rw [hmat]; exact (Matrix.isUnit_iff_isUnit_det _).mp Z.isUnit)

/-- Definitional formula for `coordRingLift F Z`. -/
theorem coordRingLift_def (Z : Matrix.GeneralLinearGroup (Fin n) R) :
    coordRingLift F Z = IsLocalization.Away.liftAlgHom
      (Matrix.det (Matrix.mvPolynomialX (Fin n) (Fin n) F))
      (f := MvPolynomial.aeval (R := F)
        fun ij : Fin n × Fin n ↦ (Z : Matrix (Fin n) (Fin n) R) ij.1 ij.2)
      (by
        rw [AlgHom.map_det, AlgHom.mapMatrix_apply]
        have hmat : (Matrix.mvPolynomialX (Fin n) (Fin n) F).map
            (MvPolynomial.aeval (R := F)
              fun ij : Fin n × Fin n ↦ (Z : Matrix (Fin n) (Fin n) R) ij.1 ij.2) =
            (Z : Matrix (Fin n) (Fin n) R) := by ext i j; simp
        rw [hmat]; exact (Matrix.isUnit_iff_isUnit_det _).mp Z.isUnit) := rfl

end UnivLiftDef

section UnivLift
variable {F R : Type*} [CommRing F] [CommRing R] [Algebra F R] {n : ℕ}

/-- Evaluating `coordRingLift F Z` on `coordinateRingMap F n p` evaluates `p` at the entries of
`Z`. -/
@[simp, grind =] theorem coordRingLift_coordinateRingMap
    (Z : Matrix.GeneralLinearGroup (Fin n) R) (p : MvPolynomial (Fin n × Fin n) F) :
    coordRingLift F Z (TauCeti.GeneralLinear.coordinateRingMap F n p) =
      MvPolynomial.aeval (fun ij : Fin n × Fin n ↦ (Z : Matrix (Fin n) (Fin n) R) ij.1 ij.2) p := by
  rw [TauCeti.GeneralLinear.coordinateRingMap_apply, coordRingLift_def,
    IsLocalization.Away.coe_liftAlgHom, IsLocalization.Away.lift_eq]
  rfl

/-- Evaluating `coordRingLift F Z` on entry `(i, j)` of `univFundamentalMatrix F n` recovers
`Z i j`. -/
@[grind =] theorem coordRingLift_univFundamentalMatrix_apply
    (Z : Matrix.GeneralLinearGroup (Fin n) R) (i j : Fin n) :
    coordRingLift F Z ((univFundamentalMatrix F n :
        Matrix (Fin n) (Fin n) (TauCeti.GeneralLinear.CoordinateRing F n)) i j) =
      (Z : Matrix (Fin n) (Fin n) R) i j := by
  rw [univFundamentalMatrix_apply, coordRingLift_coordinateRingMap, MvPolynomial.aeval_X]

/-- Image of `univFundamentalMatrix F n` in `Matrix.GeneralLinearGroup (Fin n) R` along an
`F`-algebra homomorphism `φ : CoordinateRing F n →ₐ[F] R`. -/
noncomputable def fundamentalMatrixOfAlgHom
    (φ : TauCeti.GeneralLinear.CoordinateRing F n →ₐ[F] R) :
    Matrix.GeneralLinearGroup (Fin n) R :=
  Matrix.GeneralLinearGroup.map φ.toRingHom (univFundamentalMatrix F n)

/-- Definitional formula for `fundamentalMatrixOfAlgHom φ`. -/
theorem fundamentalMatrixOfAlgHom_def
    (φ : TauCeti.GeneralLinear.CoordinateRing F n →ₐ[F] R) :
    fundamentalMatrixOfAlgHom φ =
      Matrix.GeneralLinearGroup.map φ.toRingHom (univFundamentalMatrix F n) := rfl

/-- Entry `(i, j)` of `fundamentalMatrixOfAlgHom φ`. -/
@[simp, grind =] theorem fundamentalMatrixOfAlgHom_apply
    (φ : TauCeti.GeneralLinear.CoordinateRing F n →ₐ[F] R) (i j : Fin n) :
    (fundamentalMatrixOfAlgHom φ : Matrix (Fin n) (Fin n) R) i j =
      φ ((univFundamentalMatrix F n :
        Matrix (Fin n) (Fin n) (TauCeti.GeneralLinear.CoordinateRing F n)) i j) := rfl

end UnivLift

section UnivCoordinate
variable {k F R : Type*} [CommRing k] [CommRing F] [CommRing R]
  [Algebra k F] [Algebra k R] [Algebra F R] {n : ℕ}

/-- Polynomial system derivation on `MvPolynomial (Fin n × Fin n) F` extending `D_F` on `F` and
sending the generic matrix `X` entrywise to `A * X`. -/
noncomputable def polySystemDerivation (D_F : Derivation k F F) (A : Matrix (Fin n) (Fin n) F) :
    Derivation k (MvPolynomial (Fin n × Fin n) F) (MvPolynomial (Fin n × Fin n) F) :=
  MvPolynomial.coeffDerivation (Fin n × Fin n) D_F +
    (MvPolynomial.mkDerivation F fun ij : Fin n × Fin n ↦
      (A.map (MvPolynomial.C (R := F) (σ := Fin n × Fin n)) *
        Matrix.mvPolynomialX (Fin n) (Fin n) F) ij.1 ij.2).restrictScalars k

/-- Definitional formula for `polySystemDerivation D_F A`. -/
theorem polySystemDerivation_def (D_F : Derivation k F F) (A : Matrix (Fin n) (Fin n) F) :
    polySystemDerivation D_F A =
      MvPolynomial.coeffDerivation (Fin n × Fin n) D_F +
        (MvPolynomial.mkDerivation F fun ij : Fin n × Fin n ↦
          (A.map (MvPolynomial.C (R := F) (σ := Fin n × Fin n)) *
            Matrix.mvPolynomialX (Fin n) (Fin n) F) ij.1 ij.2).restrictScalars k := rfl

/-- `polySystemDerivation D_F A` acts on constant polynomials `MvPolynomial.C f` via `D_F f`. -/
@[simp, grind =] theorem polySystemDerivation_C (D_F : Derivation k F F)
    (A : Matrix (Fin n) (Fin n) F) (f : F) :
    polySystemDerivation D_F A (MvPolynomial.C f) = MvPolynomial.C (D_F f) := by
  simp [polySystemDerivation_def]

/-- `polySystemDerivation D_F A` sends `MvPolynomial.X ij` to the `ij`-entry of `A * X`. -/
@[simp, grind =] theorem polySystemDerivation_X (D_F : Derivation k F F)
    (A : Matrix (Fin n) (Fin n) F) (ij : Fin n × Fin n) :
    polySystemDerivation D_F A (MvPolynomial.X ij) =
      (A.map (MvPolynomial.C (R := F) (σ := Fin n × Fin n)) *
        Matrix.mvPolynomialX (Fin n) (Fin n) F) ij.1 ij.2 := by
  simp [polySystemDerivation_def]

/-- Universal system derivation $D_A^{\mathrm{univ}}$ on `TauCeti.GeneralLinear.CoordinateRing F n`
obtained by localizing `Derivation.polySystemDerivation` away from $\det(X)$. -/
noncomputable def univSystemDerivation (D_F : Derivation k F F) (A : Matrix (Fin n) (Fin n) F) :
    Derivation k (TauCeti.GeneralLinear.CoordinateRing F n)
      (TauCeti.GeneralLinear.CoordinateRing F n) :=
  (polySystemDerivation D_F A).localization
    (Submonoid.powers (Matrix.det (Matrix.mvPolynomialX (Fin n) (Fin n) F)))
    (TauCeti.GeneralLinear.CoordinateRing F n)

/-- Definitional formula for `univSystemDerivation D_F A`. -/
theorem univSystemDerivation_def (D_F : Derivation k F F) (A : Matrix (Fin n) (Fin n) F) :
    univSystemDerivation D_F A =
      (polySystemDerivation D_F A).localization
        (Submonoid.powers (Matrix.det (Matrix.mvPolynomialX (Fin n) (Fin n) F)))
        (TauCeti.GeneralLinear.CoordinateRing F n) := rfl

/-- `univSystemDerivation D_F A` intertwines `coordinateRingMap F n` with
`polySystemDerivation D_F A`. -/
@[simp, grind =] theorem univSystemDerivation_coordinateRingMap (D_F : Derivation k F F)
    (A : Matrix (Fin n) (Fin n) F) (p : MvPolynomial (Fin n × Fin n) F) :
    univSystemDerivation D_F A (TauCeti.GeneralLinear.coordinateRingMap F n p) =
      TauCeti.GeneralLinear.coordinateRingMap F n (polySystemDerivation D_F A p) := by
  rw [TauCeti.GeneralLinear.coordinateRingMap_apply, TauCeti.GeneralLinear.coordinateRingMap_apply]
  exact (polySystemDerivation D_F A).localization_algebraMap _ _ p

/-- `univSystemDerivation D_F A` extends `D_F` along `algebraMap F (CoordinateRing F n)`. -/
@[simp, grind =] theorem univSystemDerivation_algebraMap (D_F : Derivation k F F)
    (A : Matrix (Fin n) (Fin n) F) (f : F) :
    univSystemDerivation D_F A (algebraMap F (TauCeti.GeneralLinear.CoordinateRing F n) f) =
      algebraMap F (TauCeti.GeneralLinear.CoordinateRing F n) (D_F f) := by
  have hmap : ∀ x : F, algebraMap F (TauCeti.GeneralLinear.CoordinateRing F n) x =
      TauCeti.GeneralLinear.coordinateRingMap F n (MvPolynomial.C x) := fun x ↦ by
    rw [TauCeti.GeneralLinear.coordinateRingMap_apply, ← MvPolynomial.algebraMap_eq]
    exact IsScalarTower.algebraMap_apply F (MvPolynomial (Fin n × Fin n) F) _ x
  rw [hmap f, univSystemDerivation_coordinateRingMap, polySystemDerivation_C, ← hmap (D_F f)]

/-- `Derivation.univFundamentalMatrix F n` is a fundamental solution matrix for `A` on
`TauCeti.GeneralLinear.CoordinateRing F n` under `Derivation.univSystemDerivation D_F A`. -/
theorem isFundamentalMatrix_univFundamentalMatrix (D_F : Derivation k F F)
    (A : Matrix (Fin n) (Fin n) F) :
    (univSystemDerivation D_F A).IsFundamentalMatrix
      (A.map (algebraMap F (TauCeti.GeneralLinear.CoordinateRing F n)))
      (univFundamentalMatrix F n) := by
  rw [isFundamentalMatrix_iff, isMatrixSolution_iff]
  ext i j
  simp only [Matrix.map_apply, univFundamentalMatrix_apply, univSystemDerivation_coordinateRingMap,
    polySystemDerivation_X, Matrix.mul_apply, map_sum, map_mul, Matrix.mvPolynomialX_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [TauCeti.GeneralLinear.coordinateRingMap_apply, ← MvPolynomial.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply F (MvPolynomial (Fin n × Fin n) F) _ (A i l)]

/-- An `F`-algebra homomorphism `φ : CoordinateRing F n →ₐ[F] R` intertwines
`univSystemDerivation D_F A` and `D_R` if and only if `fundamentalMatrixOfAlgHom φ` is a
fundamental solution matrix for `A.map (algebraMap F R)`. -/
theorem isDifferentialAlgHom_iff_isFundamentalMatrix
    {D_F : Derivation k F F} {D_R : Derivation k R R}
    (h_ext : ∀ f : F, D_R (algebraMap F R f) = algebraMap F R (D_F f))
    (A : Matrix (Fin n) (Fin n) F)
    (φ : TauCeti.GeneralLinear.CoordinateRing F n →ₐ[F] R) :
    IsDifferentialAlgHom (univSystemDerivation D_F A) D_R φ ↔
      D_R.IsFundamentalMatrix (A.map (algebraMap F R)) (fundamentalMatrixOfAlgHom φ) := by
  refine ⟨fun hφ ↦ hφ.isFundamentalMatrix_map (isFundamentalMatrix_univFundamentalMatrix D_F A),
    fun hZ ↦ ?_⟩
  rw [isFundamentalMatrix_iff, isMatrixSolution_iff] at hZ
  have hmap : ∀ x : F, φ (TauCeti.GeneralLinear.coordinateRingMap F n (MvPolynomial.C x)) =
      algebraMap F R x := fun x ↦ by
    rw [TauCeti.GeneralLinear.coordinateRingMap_apply, ← MvPolynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply F (MvPolynomial (Fin n × Fin n) F) _, AlgHom.commutes]
  have hpoly : ∀ p : MvPolynomial (Fin n × Fin n) F,
      φ (TauCeti.GeneralLinear.coordinateRingMap F n (polySystemDerivation D_F A p)) =
        D_R (φ (TauCeti.GeneralLinear.coordinateRingMap F n p)) := fun p ↦ by
    induction p using MvPolynomial.induction_on with
    | C f => rw [polySystemDerivation_C, hmap, hmap, h_ext]
    | add p₁ p₂ hp₁ hp₂ => simp [hp₁, hp₂]
    | mul_X p ij hp =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_add,
        map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, D_R.leibniz,
        smul_eq_mul, smul_eq_mul, hp]
      congr 1; congr 1
      have hX := congrFun (congrFun hZ ij.1) ij.2
      simp only [Matrix.map_apply, fundamentalMatrixOfAlgHom_apply, univFundamentalMatrix_apply,
        Matrix.mul_apply] at hX
      rw [hX, polySystemDerivation_X, Matrix.mul_apply, map_sum, map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_mul, map_mul, Matrix.map_apply, Matrix.mvPolynomialX_apply, hmap]
  let _ : Module (TauCeti.GeneralLinear.CoordinateRing F n) R := φ.toRingHom.toModule
  let δ₁ : TauCeti.GeneralLinear.CoordinateRing F n → R :=
    fun u ↦ φ (univSystemDerivation D_F A u)
  let δ₂ : TauCeti.GeneralLinear.CoordinateRing F n → R := fun u ↦ D_R (φ u)
  have h1 : ∀ x y, δ₁ (x * y) = x • δ₁ y + y • δ₁ x := fun x y ↦ by
    change φ (univSystemDerivation D_F A (x * y)) =
      φ x * φ (univSystemDerivation D_F A y) + φ y * φ (univSystemDerivation D_F A x)
    rw [(univSystemDerivation D_F A).leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul]
  have h2 : ∀ x y, δ₂ (x * y) = x • δ₂ y + y • δ₂ x := fun x y ↦ by
    change D_R (φ (x * y)) = φ x * D_R (φ y) + φ y * D_R (φ x)
    rw [map_mul, D_R.leibniz, smul_eq_mul, smul_eq_mul]
  exact congrFun <| IsLocalization.eq_of_leibniz
    (Submonoid.powers (Matrix.det (Matrix.mvPolynomialX (Fin n) (Fin n) F))) h1 h2 fun p ↦ by
      change φ (univSystemDerivation D_F A (algebraMap _ _ p)) = D_R (φ (algebraMap _ _ p))
      rw [← TauCeti.GeneralLinear.coordinateRingMap_apply, univSystemDerivation_coordinateRingMap,
        hpoly p]

/-- **Universal property of the differential coordinate algebra**: evaluation at
`univFundamentalMatrix F n` defines a bijection between differential `F`-algebra homomorphisms
`(CoordinateRing F n, univSystemDerivation D_F A) → (R, D_R)` and fundamental solution matrices for
`A` in `GL (Fin n) R`. -/
noncomputable def diffAlgHomEquivFundamentalMatrix
    {D_F : Derivation k F F} {D_R : Derivation k R R}
    (h_ext : ∀ f : F, D_R (algebraMap F R f) = algebraMap F R (D_F f))
    (A : Matrix (Fin n) (Fin n) F) :
    {φ : TauCeti.GeneralLinear.CoordinateRing F n →ₐ[F] R //
      IsDifferentialAlgHom (univSystemDerivation D_F A) D_R φ} ≃
    {Z : Matrix.GeneralLinearGroup (Fin n) R //
      D_R.IsFundamentalMatrix (A.map (algebraMap F R)) Z} where
  toFun φ := ⟨fundamentalMatrixOfAlgHom φ.1,
    (isDifferentialAlgHom_iff_isFundamentalMatrix h_ext A φ.1).mp φ.2⟩
  invFun Z := ⟨coordRingLift F Z.1,
    (isDifferentialAlgHom_iff_isFundamentalMatrix h_ext A (coordRingLift F Z.1)).mpr <| by
      have hZeq : fundamentalMatrixOfAlgHom (coordRingLift F Z.1) = Z.1 := by ext i j; simp
      rw [hZeq]; exact Z.2⟩
  left_inv φ := Subtype.ext <| TauCeti.GeneralLinear.algHom_ext_away F n <|
    MvPolynomial.algHom_ext fun ⟨i, j⟩ ↦ by
      simp only [AlgHom.comp_apply, coordRingLift_coordinateRingMap, MvPolynomial.aeval_X,
        fundamentalMatrixOfAlgHom_apply, univFundamentalMatrix_apply]
  right_inv Z := Subtype.ext <| by ext i j; simp

/-- Forward evaluation of `diffAlgHomEquivFundamentalMatrix h_ext A` coerced to a matrix. -/
@[simp, grind =] theorem diffAlgHomEquivFundamentalMatrix_apply_coe
    {D_F : Derivation k F F} {D_R : Derivation k R R}
    (h_ext : ∀ f : F, D_R (algebraMap F R f) = algebraMap F R (D_F f))
    (A : Matrix (Fin n) (Fin n) F)
    (φ : {φ : TauCeti.GeneralLinear.CoordinateRing F n →ₐ[F] R //
      IsDifferentialAlgHom (univSystemDerivation D_F A) D_R φ}) :
    ((diffAlgHomEquivFundamentalMatrix h_ext A φ).1 : Matrix (Fin n) (Fin n) R) =
      (univFundamentalMatrix F n : Matrix (Fin n) (Fin n) _).map φ.1 := rfl

/-- Inverse evaluation of `diffAlgHomEquivFundamentalMatrix h_ext A` recovers `coordRingLift F`. -/
@[simp, grind =] theorem diffAlgHomEquivFundamentalMatrix_symm_apply_coe
    {D_F : Derivation k F F} {D_R : Derivation k R R}
    (h_ext : ∀ f : F, D_R (algebraMap F R f) = algebraMap F R (D_F f))
    (A : Matrix (Fin n) (Fin n) F)
    (Z : {Z : Matrix.GeneralLinearGroup (Fin n) R //
      D_R.IsFundamentalMatrix (A.map (algebraMap F R)) Z}) :
    ((diffAlgHomEquivFundamentalMatrix h_ext A).symm Z).1 = coordRingLift F Z.1 := rfl

end UnivCoordinate

/-! ### Picard--Vessiot rings and extensions -/

section NoNewConstants
variable {k F R : Type*} [CommSemiring k] [Field F] [CommRing R]
  [Algebra k F] [Algebra k R] [Algebra F R]

/-- Predicate asserting that `(R, D_R)` introduces no new constants over `(F, D_F)`: every constant
in `D_R.constantSubring` is the image of an element of `D_F.constantSubfield`. -/
def HasNoNewConstants (D_F : Derivation k F F) (D_R : Derivation k R R) : Prop :=
  ∀ c ∈ D_R.constantSubring, ∃ c₀ ∈ D_F.constantSubfield, algebraMap F R c₀ = c

/-- Unfolding characterization of `HasNoNewConstants`. -/
@[simp, grind =] theorem hasNoNewConstants_iff {D_F : Derivation k F F} {D_R : Derivation k R R} :
    HasNoNewConstants D_F D_R ↔
      ∀ c ∈ D_R.constantSubring, ∃ c₀ ∈ D_F.constantSubfield, algebraMap F R c₀ = c := Iff.rfl

/-- Views `D_R : Derivation k R R` extending `D_F : Derivation k F F` as a derivation over
`D_F.constantSubfield`. -/
def toBaseConstantSubfield {D_F : Derivation k F F} {D_R : Derivation k R R}
    (h_ext : ∀ f : F, D_R (algebraMap F R f) = algebraMap F R (D_F f)) :
    Derivation D_F.constantSubfield R R where
  toFun := D_R; map_add' := D_R.map_add; map_one_eq_zero' := D_R.map_one_eq_zero
  leibniz' := D_R.leibniz
  map_smul' c x := by
    change D_R ((c : F) • x) = (c : F) • D_R x
    rw [Algebra.smul_def, D_R.leibniz, h_ext, mem_constantSubfield_iff.mp c.2, map_zero,
      smul_zero, add_zero, smul_eq_mul, ← Algebra.smul_def]

/-- Evaluating `toBaseConstantSubfield h_ext` agrees with `D_R`. -/
@[simp, grind =] theorem toBaseConstantSubfield_apply
    {D_F : Derivation k F F} {D_R : Derivation k R R}
    (h_ext : ∀ f : F, D_R (algebraMap F R f) = algebraMap F R (D_F f)) (x : R) :
    toBaseConstantSubfield h_ext x = D_R x := rfl

/-- Fundamental solution matrices for `toBaseConstantSubfield h_ext` coincide with those for
`D_R`. -/
theorem isFundamentalMatrix_toBaseConstantSubfield_iff {ι : Type*} [Fintype ι]
    [DecidableEq ι] {D_F : Derivation k F F} {D_R : Derivation k R R}
    (h_ext : ∀ f : F, D_R (algebraMap F R f) = algebraMap F R (D_F f))
    {A : Matrix ι ι R} {Z : Matrix.GeneralLinearGroup ι R} :
    (toBaseConstantSubfield h_ext).IsFundamentalMatrix A Z ↔ D_R.IsFundamentalMatrix A Z :=
  Iff.rfl

end NoNewConstants

/-- Fundamental solution matrices for `D.toConstantSubring` coincide with those for `D`. -/
theorem isFundamentalMatrix_toConstantSubring_iff {k R ι : Type*} [CommSemiring k]
    [CommRing R] [Algebra k R] [Fintype ι] [DecidableEq ι] {D : Derivation k R R}
    {A : Matrix ι ι R} {Z : Matrix.GeneralLinearGroup ι R} :
    D.toConstantSubring.IsFundamentalMatrix A Z ↔ D.IsFundamentalMatrix A Z :=
  Iff.rfl

section PicardVessiotDefs
variable {k F R E ι : Type*} [CommSemiring k] [Field F] [CommRing R] [Field E]
  [Algebra k F] [Algebra k R] [Algebra F R] [Algebra k E] [Algebra F E]
  [Fintype ι] [DecidableEq ι]

/-- `(R, D_R)` is a Picard--Vessiot ring over `(F, D_F)` for `A` with fundamental matrix `Z` if
`D_R` extends `D_F`, `(R, D_R)` is a simple differential ring, `Z` solves `D_R(Z) = A Z`, `R` is
generated over `F` by `Z_{ij}` and `(↑Z⁻¹).det`, and `(R, D_R)` has no new constants. -/
def IsPicardVessiotRingFor (D_F : Derivation k F F) (D_R : Derivation k R R)
    (A : Matrix ι ι F) (Z : Matrix.GeneralLinearGroup ι R) : Prop :=
  (∀ f : F, D_R (algebraMap F R f) = algebraMap F R (D_F f)) ∧ D_R.IsSimpleDifferentialRing ∧
  D_R.IsFundamentalMatrix (A.map (algebraMap F R)) Z ∧
  Algebra.adjoin F (Set.range (fun ij : ι × ι ↦ (Z : Matrix ι ι R) ij.1 ij.2) ∪
    {(↑Z⁻¹ : Matrix ι ι R).det}) = ⊤ ∧ HasNoNewConstants D_F D_R

/-- Unfolding characterization of `IsPicardVessiotRingFor`. -/
@[simp, grind =] theorem isPicardVessiotRingFor_iff {D_F : Derivation k F F}
    {D_R : Derivation k R R} {A : Matrix ι ι F} {Z : Matrix.GeneralLinearGroup ι R} :
    IsPicardVessiotRingFor D_F D_R A Z ↔
      (∀ f : F, D_R (algebraMap F R f) = algebraMap F R (D_F f)) ∧ D_R.IsSimpleDifferentialRing ∧
      D_R.IsFundamentalMatrix (A.map (algebraMap F R)) Z ∧
      Algebra.adjoin F (Set.range (fun ij : ι × ι ↦ (Z : Matrix ι ι R) ij.1 ij.2) ∪
        {(↑Z⁻¹ : Matrix ι ι R).det}) = ⊤ ∧ HasNoNewConstants D_F D_R := Iff.rfl

/-- `(R, D_R)` is a Picard--Vessiot ring over `(F, D_F)` for `A` if it admits a fundamental matrix
`Z : Matrix.GeneralLinearGroup ι R` satisfying `IsPicardVessiotRingFor D_F D_R A Z`. -/
def IsPicardVessiotRing (D_F : Derivation k F F) (D_R : Derivation k R R)
    (A : Matrix ι ι F) : Prop :=
  ∃ Z : Matrix.GeneralLinearGroup ι R, IsPicardVessiotRingFor D_F D_R A Z

/-- Unfolding characterization of `IsPicardVessiotRing`. -/
@[simp, grind =] theorem isPicardVessiotRing_iff {D_F : Derivation k F F}
    {D_R : Derivation k R R} {A : Matrix ι ι F} :
    IsPicardVessiotRing D_F D_R A ↔
      ∃ Z : Matrix.GeneralLinearGroup ι R, IsPicardVessiotRingFor D_F D_R A Z := Iff.rfl

/-- Every Picard--Vessiot ring over `F` is a finitely generated `F`-algebra. -/
theorem IsPicardVessiotRing.finiteType {D_F : Derivation k F F} {D_R : Derivation k R R}
    {A : Matrix ι ι F} (hPV : IsPicardVessiotRing D_F D_R A) : Algebra.FiniteType F R := by
  classical
  obtain ⟨Z, _, _, _, hgen, _⟩ := hPV
  refine ⟨⟨(Finset.univ : Finset (ι × ι)).image (fun ij ↦ (Z : Matrix ι ι R) ij.1 ij.2) ∪
    {(↑Z⁻¹ : Matrix ι ι R).det}, ?_⟩⟩
  simpa [Finset.coe_union, Finset.coe_image] using hgen

/-- `(E, D_E)` is a Picard--Vessiot field extension of `(F, D_F)` for `A` with fundamental matrix
`Z` if `D_E` extends `D_F`, `Z` solves `D_E(Z) = A Z`, the entries of `Z` generate `E` as an
intermediate field over `F`, and `(E, D_E)` has no new constants. -/
def IsPicardVessiotExtensionFor (D_F : Derivation k F F) (D_E : Derivation k E E)
    (A : Matrix ι ι F) (Z : Matrix.GeneralLinearGroup ι E) : Prop :=
  (∀ f : F, D_E (algebraMap F E f) = algebraMap F E (D_F f)) ∧
  D_E.IsFundamentalMatrix (A.map (algebraMap F E)) Z ∧
  IntermediateField.adjoin F (Set.range fun ij : ι × ι ↦ (Z : Matrix ι ι E) ij.1 ij.2) = ⊤ ∧
  HasNoNewConstants D_F D_E

/-- Unfolding characterization of `IsPicardVessiotExtensionFor`. -/
@[simp, grind =] theorem isPicardVessiotExtensionFor_iff {D_F : Derivation k F F}
    {D_E : Derivation k E E} {A : Matrix ι ι F} {Z : Matrix.GeneralLinearGroup ι E} :
    IsPicardVessiotExtensionFor D_F D_E A Z ↔
      (∀ f : F, D_E (algebraMap F E f) = algebraMap F E (D_F f)) ∧
      D_E.IsFundamentalMatrix (A.map (algebraMap F E)) Z ∧
      IntermediateField.adjoin F (Set.range fun ij : ι × ι ↦ (Z : Matrix ι ι E) ij.1 ij.2) = ⊤ ∧
      HasNoNewConstants D_F D_E := Iff.rfl

/-- `(E, D_E)` is a Picard--Vessiot field extension of `(F, D_F)` for `A` if it admits a
fundamental matrix `Z : Matrix.GeneralLinearGroup ι E` satisfying
`IsPicardVessiotExtensionFor D_F D_E A Z`. -/
def IsPicardVessiotExtension (D_F : Derivation k F F) (D_E : Derivation k E E)
    (A : Matrix ι ι F) : Prop :=
  ∃ Z : Matrix.GeneralLinearGroup ι E, IsPicardVessiotExtensionFor D_F D_E A Z

/-- Unfolding characterization of `IsPicardVessiotExtension`. -/
@[simp, grind =] theorem isPicardVessiotExtension_iff {D_F : Derivation k F F}
    {D_E : Derivation k E E} {A : Matrix ι ι F} :
    IsPicardVessiotExtension D_F D_E A ↔
      ∃ Z : Matrix.GeneralLinearGroup ι E, IsPicardVessiotExtensionFor D_F D_E A Z := Iff.rfl

end PicardVessiotDefs

/-! ### Tensor-product derivations -/

section TensorDerivation
variable {k F R₁ R₂ : Type*} [CommSemiring k] [CommSemiring F] [CommSemiring R₁] [CommSemiring R₂]
  [Algebra k F] [Algebra k R₁] [Algebra k R₂] [Algebra F R₁] [Algebra F R₂]
  [IsScalarTower k F R₁]

/-- The tensor-product `k`-derivation `D₁ ⊗ id + id ⊗ D₂` on `R₁ ⊗[F] R₂` associated to
derivations `D₁ : Derivation k R₁ R₁` and `D₂ : Derivation k R₂ R₂` both extending `D_F`. -/
def tensorDerivation {D_F : Derivation k F F}
    {D₁ : Derivation k R₁ R₁} {D₂ : Derivation k R₂ R₂}
    (h₁ : ∀ f : F, D₁ (algebraMap F R₁ f) = algebraMap F R₁ (D_F f))
    (h₂ : ∀ f : F, D₂ (algebraMap F R₂ f) = algebraMap F R₂ (D_F f)) :
    Derivation k (R₁ ⊗[F] R₂) (R₁ ⊗[F] R₂) :=
  let toAdd : (R₁ ⊗[F] R₂) →+ (R₁ ⊗[F] R₂) :=
    TensorProduct.liftAddHom
      { toFun := fun r₁ ↦
          { toFun := fun r₂ ↦ D₁ r₁ ⊗ₜ[F] r₂ + r₁ ⊗ₜ[F] D₂ r₂
            map_zero' := by simp
            map_add' := fun a b ↦ by
              simp only [map_add, TensorProduct.tmul_add]; exact add_add_add_comm _ _ _ _ }
        map_zero' := by ext r₂; simp
        map_add' := fun a b ↦ by
          ext r₂
          simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.add_apply, map_add,
            TensorProduct.add_tmul]
          exact add_add_add_comm _ _ _ _ }
      fun f r₁ r₂ ↦ by
        simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        have hd₁ : D₁ (f • r₁) = f • D₁ r₁ + D_F f • r₁ := by
          rw [Algebra.smul_def, D₁.leibniz, h₁, smul_eq_mul, smul_eq_mul,
            mul_comm r₁ (algebraMap F R₁ (D_F f)), ← Algebra.smul_def, ← Algebra.smul_def]
        have hd₂ : D₂ (f • r₂) = f • D₂ r₂ + D_F f • r₂ := by
          rw [Algebra.smul_def, D₂.leibniz, h₂, smul_eq_mul, smul_eq_mul,
            mul_comm r₂ (algebraMap F R₂ (D_F f)), ← Algebra.smul_def, ← Algebra.smul_def]
        rw [hd₁, hd₂, TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.smul_tmul,
          TensorProduct.smul_tmul, TensorProduct.smul_tmul]
        ac_rfl
  { toFun := toAdd
    map_add' := toAdd.map_add
    map_smul' := fun c x ↦ by
      induction x using TensorProduct.inductionOn with
      | add x y hx hy => simp only [smul_add, map_add, hx, hy]
      | tmul r₁ r₂ =>
        change toAdd ((c • r₁) ⊗ₜ[F] r₂) = c • toAdd (r₁ ⊗ₜ[F] r₂)
        simp [toAdd, TensorProduct.smul_tmul']
    map_one_eq_zero' := by
      change toAdd ((1 : R₁) ⊗ₜ[F] (1 : R₂)) = 0
      simp [toAdd]
    leibniz' := fun x y ↦ by
      induction x using TensorProduct.inductionOn with
      | add x₁ x₂ hx₁ hx₂ =>
        simp only [add_mul, map_add, hx₁, hx₂, smul_add, add_smul]
        exact add_add_add_comm _ _ _ _
      | tmul r₁ r₂ =>
        induction y using TensorProduct.inductionOn with
        | add y₁ y₂ hy₁ hy₂ =>
          simp only [mul_add, map_add, hy₁, hy₂, smul_add, add_smul]
          exact add_add_add_comm _ _ _ _
        | tmul s₁ s₂ =>
          rw [Algebra.TensorProduct.tmul_mul_tmul, smul_eq_mul, smul_eq_mul]
          change toAdd ((r₁ * s₁) ⊗ₜ[F] (r₂ * s₂)) =
            (r₁ ⊗ₜ[F] r₂) * toAdd (s₁ ⊗ₜ[F] s₂) + (s₁ ⊗ₜ[F] s₂) * toAdd (r₁ ⊗ₜ[F] r₂)
          simp only [toAdd, TensorProduct.liftAddHom_tmul, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
            D₁.leibniz, D₂.leibniz, smul_eq_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
            TensorProduct.add_tmul, TensorProduct.tmul_add, mul_comm s₁ r₁, mul_comm s₂ r₂]
          exact add_add_add_comm _ _ _ _ }

/-- Evaluation of `tensorDerivation h₁ h₂` on pure tensors `r₁ ⊗ₜ[F] r₂`. -/
@[simp, grind =] theorem tensorDerivation_tmul {D_F : Derivation k F F}
    {D₁ : Derivation k R₁ R₁} {D₂ : Derivation k R₂ R₂}
    (h₁ : ∀ f : F, D₁ (algebraMap F R₁ f) = algebraMap F R₁ (D_F f))
    (h₂ : ∀ f : F, D₂ (algebraMap F R₂ f) = algebraMap F R₂ (D_F f))
    (r₁ : R₁) (r₂ : R₂) :
    tensorDerivation h₁ h₂ (r₁ ⊗ₜ[F] r₂) = D₁ r₁ ⊗ₜ[F] r₂ + r₁ ⊗ₜ[F] D₂ r₂ := rfl

/-- The left inclusion `R₁ →ₐ[F] R₁ ⊗[F] R₂` intertwines `D₁` with `tensorDerivation h₁ h₂`. -/
theorem tensorDerivation_algebraMap_left {D_F : Derivation k F F}
    {D₁ : Derivation k R₁ R₁} {D₂ : Derivation k R₂ R₂}
    (h₁ : ∀ f : F, D₁ (algebraMap F R₁ f) = algebraMap F R₁ (D_F f))
    (h₂ : ∀ f : F, D₂ (algebraMap F R₂ f) = algebraMap F R₂ (D_F f)) (r₁ : R₁) :
    tensorDerivation h₁ h₂
        ((Algebra.TensorProduct.includeLeft : R₁ →ₐ[F] R₁ ⊗[F] R₂) r₁) =
      (Algebra.TensorProduct.includeLeft : R₁ →ₐ[F] R₁ ⊗[F] R₂) (D₁ r₁) := by
  simp

/-- The right inclusion `R₂ →ₐ[F] R₁ ⊗[F] R₂` intertwines `D₂` with `tensorDerivation h₁ h₂`. -/
theorem tensorDerivation_algebraMap_right {D_F : Derivation k F F}
    {D₁ : Derivation k R₁ R₁} {D₂ : Derivation k R₂ R₂}
    (h₁ : ∀ f : F, D₁ (algebraMap F R₁ f) = algebraMap F R₁ (D_F f))
    (h₂ : ∀ f : F, D₂ (algebraMap F R₂ f) = algebraMap F R₂ (D_F f)) (r₂ : R₂) :
    tensorDerivation h₁ h₂
        ((Algebra.TensorProduct.includeRight : R₂ →ₐ[F] R₁ ⊗[F] R₂) r₂) =
      (Algebra.TensorProduct.includeRight : R₂ →ₐ[F] R₁ ⊗[F] R₂) (D₂ r₂) := by
  simp

/-- `tensorDerivation h₁ h₂` extends `D_F` along `algebraMap F (R₁ ⊗[F] R₂)`. -/
@[grind =] theorem tensorDerivation_extends {D_F : Derivation k F F}
    {D₁ : Derivation k R₁ R₁} {D₂ : Derivation k R₂ R₂}
    (h₁ : ∀ f : F, D₁ (algebraMap F R₁ f) = algebraMap F R₁ (D_F f))
    (h₂ : ∀ f : F, D₂ (algebraMap F R₂ f) = algebraMap F R₂ (D_F f)) (f : F) :
    tensorDerivation h₁ h₂ (algebraMap F (R₁ ⊗[F] R₂) f) =
      algebraMap F (R₁ ⊗[F] R₂) (D_F f) := by
  rw [Algebra.TensorProduct.algebraMap_apply, tensorDerivation_tmul, h₁, D₂.map_one_eq_zero,
    TensorProduct.tmul_zero, add_zero, Algebra.TensorProduct.algebraMap_apply]

end TensorDerivation

/-! ### Concrete `[Nontrivial]` witnesses over `ℚ` and `ℚ[X]` -/

section Witnesses

/-- Base `2 × 2` nilpotent matrix over `ℚ` with `(0, 1)` entry `1` and `0` elsewhere. -/
def ratNilpotentMat : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.single (0 : Fin 2) 1 (1 : ℚ)

/-- Entry `(i, j)` of `ratNilpotentMat`. -/
@[simp, grind =] theorem ratNilpotentMat_apply (i j : Fin 2) :
    ratNilpotentMat i j = if i = 0 ∧ j = 1 then (1 : ℚ) else 0 := by
  simp [ratNilpotentMat, Matrix.single_apply, eq_comm]

/-- `[Nontrivial]` positive witness: `(ℚ[X], d/dX)` is a non-field Picard--Vessiot ring over
`(ℚ, 0)` for `Derivation.ratNilpotentMat` with fundamental matrix `Derivation.nilpotentFundMat`. -/
theorem isPicardVessiotRingFor_rat_polynomial :
    IsPicardVessiotRingFor (0 : Derivation ℚ ℚ ℚ)
      (Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X]) ratNilpotentMat nilpotentFundMat := by
  refine ⟨fun q ↦ by simp, Polynomial.isSimpleDifferentialRing_derivative', ?_, ?_, ?_⟩
  · have hmat : ratNilpotentMat.map (algebraMap ℚ ℚ[X]) = nilpotentCoeffMat := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    exact hmat ▸ isFundamentalMatrix_nilpotentFundMat
  · rw [eq_top_iff, ← Polynomial.adjoin_X (R := ℚ), Algebra.adjoin_le_iff]
    rintro _ rfl
    exact Algebra.subset_adjoin (Set.mem_union_left _ ⟨(0, 1), by simp⟩)
  · intro c hc
    have hmem : c ∈ Set.range (Polynomial.C : ℚ →+* ℚ[X]) := by
      rw [← Polynomial.constantSubring_derivative' ℚ]; exact hc
    obtain ⟨q, rfl⟩ := hmem
    exact ⟨q, by simp, rfl⟩

/-- `[Nontrivial]` positive witness for `Derivation.IsPicardVessiotRing`: `(ℚ[X], d/dX)` is a
Picard--Vessiot ring over `(ℚ, 0)` for `Derivation.ratNilpotentMat`. -/
theorem isPicardVessiotRing_rat_polynomial :
    IsPicardVessiotRing (0 : Derivation ℚ ℚ ℚ)
      (Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X]) ratNilpotentMat :=
  ⟨nilpotentFundMat, isPicardVessiotRingFor_rat_polynomial⟩

/-- `[Nontrivial]` negative witness: `(ℚ[X], d/dX)` is not a Picard--Vessiot ring over `(ℚ, 0)`
for the `2 × 2` identity matrix `1`. -/
theorem not_isPicardVessiotRing_rat_one :
    ¬ IsPicardVessiotRing (0 : Derivation ℚ ℚ ℚ)
      (Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X]) (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  rintro ⟨Z, _, _, hZ, _, _⟩
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℚ).map (algebraMap ℚ ℚ[X]) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [h1] at hZ
  exact not_exists_isFundamentalMatrix_one ⟨Z, hZ⟩

/-- `[Nontrivial]` positive witness for `Derivation.diffGal`: `Polynomial.algEquivAevalXAddC 1`
(`X ↦ X + 1`) is a non-identity element of
`diffGal ℚ (Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X])`. -/
theorem algEquivAevalXAddC_one_mem_diffGal :
    Polynomial.algEquivAevalXAddC (1 : ℚ) ∈
        diffGal ℚ (Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X]) ∧
      Polynomial.algEquivAevalXAddC (1 : ℚ) ≠ 1 := by
  refine ⟨?_, fun h1 ↦ ?_⟩
  · rw [mem_diffGal_iff, ← isDifferentialAlgEquiv_iff, isDifferentialAlgEquiv_iff_conjAlgEquiv_eq]
    refine Derivation.ext_of_adjoin_eq_top _ (Polynomial.adjoin_X (R := ℚ)) ?_
    rintro _ rfl
    simp [Polynomial.derivative'_apply]
  · have hX := congrArg (fun σ : ℚ[X] ≃ₐ[ℚ] ℚ[X] ↦ Polynomial.eval 0 (σ Polynomial.X)) h1
    simp at hX

/-- `[Nontrivial]` negative witness for `Derivation.diffGal`: `Polynomial.algEquivAevalNegX`
(`X ↦ -X`) does not belong to `diffGal ℚ (Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X])`. -/
theorem algEquivAevalNegX_notMem_diffGal :
    (Polynomial.algEquivAevalNegX : ℚ[X] ≃ₐ[ℚ] ℚ[X]) ∉
      diffGal ℚ (Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X]) := by
  intro hmem
  have hX := mem_diffGal_iff.mp hmem Polynomial.X
  simp [Polynomial.derivative'_apply] at hX
  norm_num at hX

end Witnesses

end Derivation
