module

public import PaperLib.FieldTheory.DifferentialGalois.UniversalCoordinate
public import Mathlib.FieldTheory.RatFunc.Basic

/-!
# Picard--Vessiot Extensions, Faithful Matrix Representations, and Uniqueness

This module proves the existence, faithful matrix Galois representation, fraction-field lifting,
and uniqueness up to differential `F`-algebra isomorphism of Picard--Vessiot rings and field
extensions over a differential field `(F, D_F)`.

## Main declarations

- `Derivation.exists_isMaximalDifferential_univSystemDerivation`,
  `Derivation.isPicardVessiotRing_quotient_of_isMaximalDifferential`,
  `Derivation.IsPicardVessiotRingFor.fractionRing`, `Derivation.IsPicardVessiotRing.fractionRing`,
  `Derivation.exists_isPicardVessiotRing_and_extension`: maximal differential ideals in
  `CoordinateRing F n`, Noetherian domain Picard--Vessiot quotients, and fraction-field extensions.
- `Derivation.existsUnique_const_gl_of_mem_diffGal`, `Derivation.diffGalToGL`,
  `Derivation.diffGalToGL_def`, `Derivation.map_fundamentalMatrix_eq_mul_diffGalToGL`,
  `Derivation.diffGalToGL_mul_const`, `Derivation.diffGalToGL_injective`,
  `Derivation.diffGalToGL_injective_of_field`: faithful matrix representation
  $\mathrm{Gal}_\partial(R/F) \hookrightarrow \mathrm{GL}_\iota(C_F)$ and conjugacy.
- `Derivation.diffGalFractionLift`, `Derivation.diffGalFractionLift_def`,
  `Derivation.diffGalFractionLift_algebraMap`, `Derivation.diffGalFractionLift_unique`,
  `Derivation.diffGalFractionLift_injective`: lifting differential automorphisms uniquely to
  fraction fields.
- `Derivation.exists_isDifferentialAlgEquiv_of_isPicardVessiotRing`,
  `Derivation.exists_isDifferentialAlgEquiv_of_isPicardVessiotExtension`: uniqueness of
  Picard--Vessiot rings and extensions up to differential `F`-algebra isomorphism.
- `Derivation.isPicardVessiotExtension_ratFunc`,
  `Derivation.not_isPicardVessiotExtension_ratFunc_one`: `[Nontrivial]` witnesses on `RatFunc ℚ`.
-/

@[expose] public section

open scoped Matrix Polynomial TensorProduct

namespace Derivation

section Existence

/-- Over any nontrivial commutative differential ring `(F, D_F)`, the universal differential
coordinate algebra `(CoordinateRing F n, univSystemDerivation D_F A)` possesses a maximal
differential ideal. -/
theorem exists_isMaximalDifferential_univSystemDerivation {k F : Type*} [CommRing k]
    [CommRing F] [Nontrivial F] [Algebra k F] {n : ℕ}
    (D_F : Derivation k F F) (A : Matrix (Fin n) (Fin n) F) :
    ∃ m : Ideal (TauCeti.GeneralLinear.CoordinateRing F n),
      m.IsMaximalDifferential (univSystemDerivation D_F A) :=
  Ideal.exists_isMaximalDifferential (univSystemDerivation D_F A)

/-- In characteristic zero over an algebraically closed constant field, the quotient of
`CoordinateRing F n` by any maximal differential ideal `m` of `univSystemDerivation D_F A` is a
Noetherian integral-domain Picard--Vessiot ring for `A`. -/
theorem isPicardVessiotRing_quotient_of_isMaximalDifferential {k F : Type*} [CommRing k]
    [Field F] [CharZero F] [Algebra k F] {n : ℕ} {D_F : Derivation k F F}
    [IsAlgClosed D_F.constantSubfield] {A : Matrix (Fin n) (Fin n) F}
    {m : Ideal (TauCeti.GeneralLinear.CoordinateRing F n)}
    (hm : m.IsMaximalDifferential (univSystemDerivation D_F A)) :
    IsNoetherianRing (TauCeti.GeneralLinear.CoordinateRing F n ⧸ m) ∧
      IsDomain (TauCeti.GeneralLinear.CoordinateRing F n ⧸ m) ∧
      IsPicardVessiotRing D_F ((univSystemDerivation D_F A).quotient m hm.isDifferential) A := by
  let U := TauCeti.GeneralLinear.CoordinateRing F n
  have hnoeth_U : IsNoetherianRing U := Algebra.FiniteType.isNoetherianRing F U
  let Q := U ⧸ m
  let D_Q : Derivation k Q Q := (univSystemDerivation D_F A).quotient m hm.isDifferential
  have hsimp : D_Q.IsSimpleDifferentialRing :=
    (Ideal.Quotient.isSimpleDifferentialRing_quotient_iff hm.isDifferential).mpr hm
  have hdom : IsDomain Q := hsimp.isDomain
  have h_ext : ∀ f : F, D_Q (algebraMap F Q f) = algebraMap F Q (D_F f) := fun f ↦
    ((univSystemDerivation D_F A).quotient_mk m hm.isDifferential _).trans
      (congrArg (Ideal.Quotient.mk m) (univSystemDerivation_algebraMap D_F A f))
  let π : U →ₐ[F] Q := Ideal.Quotient.mkₐ F m
  let Z : Matrix.GeneralLinearGroup (Fin n) Q := fundamentalMatrixOfAlgHom π
  have hZ_fund : D_Q.IsFundamentalMatrix (A.map (algebraMap F Q)) Z :=
    (isDifferentialAlgHom_iff_isFundamentalMatrix h_ext A π).mp fun u ↦
      ((univSystemDerivation D_F A).quotient_mk m hm.isDifferential u).symm
  have hgen : Algebra.adjoin F
      (Set.range (fun ij : Fin n × Fin n ↦ (Z : Matrix (Fin n) (Fin n) Q) ij.1 ij.2) ∪
        {(↑Z⁻¹ : Matrix (Fin n) (Fin n) Q).det}) = ⊤ := by
    have himg : Set.range (fun ij : Fin n × Fin n ↦ (Z : Matrix (Fin n) (Fin n) Q) ij.1 ij.2) ∪
        {(↑Z⁻¹ : Matrix (Fin n) (Fin n) Q).det} =
        π '' (Set.range (fun ij : Fin n × Fin n ↦
          (univFundamentalMatrix F n : Matrix (Fin n) (Fin n) U) ij.1 ij.2) ∪
          {(((univFundamentalMatrix F n)⁻¹ : Matrix.GeneralLinearGroup (Fin n) U) :
            Matrix (Fin n) (Fin n) U).det}) := by
      rw [Set.image_union, Set.image_singleton, ← Set.range_comp]
      congr 2; rw [AlgHom.map_det, AlgHom.mapMatrix_apply]; rfl
    rw [himg, ← AlgHom.map_adjoin, adjoin_univFundamentalMatrix F n, Algebra.map_top]
    exact (AlgHom.range_eq_top π).mpr Ideal.Quotient.mk_surjective
  have hFT_Q : Algebra.FiniteType F Q := Algebra.FiniteType.quotient F m
  exact ⟨Ideal.Quotient.isNoetherianRing m, hdom, Z, h_ext, hsimp, hZ_fund, hgen,
    fun _ hc ↦ hsimp.mem_range_constantSubfield_of_finiteType h_ext hc⟩

/-- Passing to any fraction field `E` (`[IsFractionRing R E]`) of an integral-domain Picard--Vessiot
ring `(R, D_R)` with fundamental matrix `Z` yields a Picard--Vessiot field extension
`(E, D_R.localization (nonZeroDivisors R) E)` with fundamental matrix
`Matrix.GeneralLinearGroup.map (algebraMap R E) Z`. -/
theorem IsPicardVessiotRingFor.fractionRing {k F R E ι : Type*} [CommRing k] [Field F]
    [CommRing R] [IsDomain R] [Field E] [Algebra k F] [Algebra k R] [Algebra k E]
    [Algebra F R] [Algebra F E] [Algebra R E] [IsScalarTower k R E] [IsScalarTower F R E]
    [IsFractionRing R E] [Fintype ι] [DecidableEq ι]
    {D_F : Derivation k F F} {D_R : Derivation k R R} {A : Matrix ι ι F}
    {Z : Matrix.GeneralLinearGroup ι R} (hPV : IsPicardVessiotRingFor D_F D_R A Z) :
    IsPicardVessiotExtensionFor D_F (D_R.localization (nonZeroDivisors R) E) A
      (Matrix.GeneralLinearGroup.map (algebraMap R E) Z) := by
  obtain ⟨h_ext, hsimp, hZ, hgen, h_nnc⟩ := hPV
  let D_E : Derivation k E E := D_R.localization (nonZeroDivisors R) E
  let Z_E : Matrix.GeneralLinearGroup ι E := Matrix.GeneralLinearGroup.map (algebraMap R E) Z
  have h_extE : ∀ f : F, D_E (algebraMap F E f) = algebraMap F E (D_F f) := fun f ↦ by
    rw [IsScalarTower.algebraMap_apply F R E f, D_R.localization_algebraMap (nonZeroDivisors R) E,
      h_ext, ← IsScalarTower.algebraMap_apply F R E (D_F f)]
  have hι_diff : IsDifferentialAlgHom D_R D_E (IsScalarTower.toAlgHom F R E) := fun r ↦
    (D_R.localization_algebraMap (nonZeroDivisors R) E r).symm
  have hZ_E : D_E.IsFundamentalMatrix (A.map (algebraMap F E)) Z_E :=
    hι_diff.isFundamentalMatrix_map hZ
  have hgenE : IntermediateField.adjoin F
      (Set.range fun ij : ι × ι ↦ (Z_E : Matrix ι ι E) ij.1 ij.2) = ⊤ := by
    let L := IntermediateField.adjoin F
      (Set.range fun ij : ι × ι ↦ (Z_E : Matrix ι ι E) ij.1 ij.2)
    have hZ_mem : ∀ i j, algebraMap R E ((Z : Matrix ι ι R) i j) ∈ L := fun i j ↦
      IntermediateField.subset_adjoin F _ ⟨(i, j), rfl⟩
    have hdetZ_mem : algebraMap R E (Z : Matrix ι ι R).det ∈ L := by
      rw [Matrix.det_apply, map_sum]; refine L.sum_mem fun σ _ ↦ ?_
      rw [Units.smul_def, map_zsmul, map_prod]
      exact L.zsmul_mem (L.prod_mem fun i _ ↦ hZ_mem (σ i) i) _
    have hinv_mem : algebraMap R E (↑Z⁻¹ : Matrix ι ι R).det ∈ L := by
      have hinv_eq : algebraMap R E (↑Z⁻¹ : Matrix ι ι R).det =
          (algebraMap R E (Z : Matrix ι ι R).det)⁻¹ := eq_inv_of_mul_eq_one_right <| by
        rw [← map_mul, ← Matrix.det_mul, Units.mul_inv, Matrix.det_one, map_one]
      rw [hinv_eq]; exact L.inv_mem hdetZ_mem
    have hR_mem : ∀ r : R, algebraMap R E r ∈ L := fun r ↦ by
      refine Algebra.adjoin_induction ?_
        (fun f ↦ by rw [← IsScalarTower.algebraMap_apply F R E f]; exact L.algebraMap_mem f)
        (fun u v _ _ hu hv ↦ by rw [map_add]; exact L.add_mem hu hv)
        (fun u v _ _ hu hv ↦ by rw [map_mul]; exact L.mul_mem hu hv)
        (hgen ▸ Algebra.mem_top : r ∈ _)
      rintro y (⟨⟨i, j⟩, rfl⟩ | rfl); exacts [hZ_mem i j, hinv_mem]
    rw [eq_top_iff]; intro x _
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors R) x
    have hs0 := IsLocalization.to_map_ne_zero_of_mem_nonZeroDivisors E (fun _ h ↦ h) s.2
    rw [((mul_inv_eq_iff_eq_mul₀ hs0).mpr hs.symm).symm]
    exact L.mul_mem (hR_mem a) (L.inv_mem (hR_mem s))
  have h_nncE : HasNoNewConstants D_F D_E := fun x hx ↦ by
    obtain ⟨c, hc, rfl⟩ :=
      hsimp.exists_mem_constantSubring_of_mem_constantSubfield (K := E)
        (mem_constantSubfield_iff.mpr (mem_constantSubring_iff.mp hx))
    obtain ⟨c₀, hc₀, rfl⟩ := h_nnc c hc
    exact ⟨c₀, hc₀, IsScalarTower.algebraMap_apply F R E c₀⟩
  exact ⟨h_extE, hZ_E, hgenE, h_nncE⟩

/-- Passing to any fraction field `E` (`[IsFractionRing R E]`) of an integral-domain Picard--Vessiot
ring `(R, D_R)` yields a Picard--Vessiot field extension
`(E, D_R.localization (nonZeroDivisors R) E)`. -/
theorem IsPicardVessiotRing.fractionRing {k F R E ι : Type*} [CommRing k] [Field F]
    [CommRing R] [IsDomain R] [Field E] [Algebra k F] [Algebra k R] [Algebra k E]
    [Algebra F R] [Algebra F E] [Algebra R E] [IsScalarTower k R E] [IsScalarTower F R E]
    [IsFractionRing R E] [Fintype ι] [DecidableEq ι]
    {D_F : Derivation k F F} {D_R : Derivation k R R} {A : Matrix ι ι F}
    (hPV : IsPicardVessiotRing D_F D_R A) :
    IsPicardVessiotExtension D_F (D_R.localization (nonZeroDivisors R) E) A :=
  let ⟨_, hZ⟩ := hPV; ⟨_, hZ.fractionRing (E := E)⟩

/-- **Existence of Picard--Vessiot rings and extensions**: over a characteristic-zero differential
field `(F, D_F)` with algebraically closed constant field, every `n × n` matrix `A` admits a
Noetherian integral-domain Picard--Vessiot ring and its fraction-field Picard--Vessiot extension. -/
theorem exists_isPicardVessiotRing_and_extension {k : Type*} (F : Type*) [CommRing k]
    [Field F] [CharZero F] [Algebra k F] {n : ℕ} (D_F : Derivation k F F)
    [IsAlgClosed D_F.constantSubfield] (A : Matrix (Fin n) (Fin n) F) :
    ∃ (m : Ideal (TauCeti.GeneralLinear.CoordinateRing F n))
      (hm : m.IsMaximalDifferential (univSystemDerivation D_F A)),
      IsNoetherianRing (TauCeti.GeneralLinear.CoordinateRing F n ⧸ m) ∧
      IsDomain (TauCeti.GeneralLinear.CoordinateRing F n ⧸ m) ∧
      IsPicardVessiotRing D_F ((univSystemDerivation D_F A).quotient m hm.isDifferential) A ∧
      let _ : IsDomain (TauCeti.GeneralLinear.CoordinateRing F n ⧸ m) :=
        (isPicardVessiotRing_quotient_of_isMaximalDifferential hm).2.1
      IsPicardVessiotExtension D_F
        (((univSystemDerivation D_F A).quotient m hm.isDifferential).localization
          (nonZeroDivisors (TauCeti.GeneralLinear.CoordinateRing F n ⧸ m))
          (FractionRing (TauCeti.GeneralLinear.CoordinateRing F n ⧸ m))) A := by
  obtain ⟨m, hm⟩ := exists_isMaximalDifferential_univSystemDerivation D_F A
  obtain ⟨hnoeth, hdom, hPV⟩ := isPicardVessiotRing_quotient_of_isMaximalDifferential hm
  exact ⟨m, hm, hnoeth, hdom, hPV,
    hPV.fractionRing (E := FractionRing (TauCeti.GeneralLinear.CoordinateRing F n ⧸ m))⟩

end Existence

section FaithfulRepHelpers
variable {k F R : Type*} [CommSemiring k] [Field F] [CommRing R]
  [Algebra k F] [Algebra k R] [Algebra F R]

private lemma const_exhaust {D_F : Derivation k F F} {D_R : Derivation k R R}
    (h_ext : ∀ f : F, D_R (algebraMap F R f) = algebraMap F R (D_F f))
    (h_nnc : HasNoNewConstants D_F D_R) :
    ∀ r : R, toBaseConstantSubfield h_ext r = 0 →
      ∃ c : D_F.constantSubfield, algebraMap D_F.constantSubfield R c = r := fun r hr ↦ by
  obtain ⟨c₀, hc₀, hc₀_eq⟩ := h_nnc r (mem_constantSubring_iff.mpr hr)
  exact ⟨⟨c₀, hc₀⟩, hc₀_eq⟩

omit [Algebra k F] [Algebra k R] in
private lemma map_mul_constMatrix {ι : Type*} [Fintype ι] {C₀ : Subfield F}
    (σ : R ≃ₐ[F] R) (Z : Matrix ι ι R) (M : Matrix ι ι C₀) :
    (Z * M.map (algebraMap C₀ R)).map σ = Z.map σ * M.map (algebraMap C₀ R) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
  exact Finset.sum_congr rfl fun l _ ↦ congrArg _ (σ.commutes (M l j : F))

end FaithfulRepHelpers

section FaithfulRep
variable {k F R ι : Type*} [CommSemiring k] [Field F] [CommRing R] [Nontrivial R]
  [Algebra k F] [Algebra k R] [Algebra F R] [Fintype ι] [DecidableEq ι]

/-- For every differential automorphism `σ ∈ diffGal F D_R` of a nontrivial differential
`F`-algebra `(R, D_R)` with no new constants and fundamental matrix `Z`, there exists a unique
invertible constant matrix `M ∈ GL ι D_F.constantSubfield` such that `σ(Z) = Z * ι(M)`. -/
theorem existsUnique_const_gl_of_mem_diffGal {D_F : Derivation k F F} {D_R : Derivation k R R}
    (h_ext : ∀ f : F, D_R (algebraMap F R f) = algebraMap F R (D_F f))
    (h_nnc : HasNoNewConstants D_F D_R)
    {A : Matrix ι ι F} {Z : Matrix.GeneralLinearGroup ι R}
    (hZ : D_R.IsFundamentalMatrix (A.map (algebraMap F R)) Z)
    (σ : diffGal F D_R) :
    ∃! M : Matrix.GeneralLinearGroup ι D_F.constantSubfield, (Z : Matrix ι ι R).map σ.1 =
      (Z : Matrix ι ι R) *
        (M : Matrix ι ι D_F.constantSubfield).map (algebraMap D_F.constantSubfield R) :=
  ((isFundamentalMatrix_toBaseConstantSubfield_iff h_ext).mpr hZ).existsUnique_const_gl_mul_eq
    (const_exhaust h_ext h_nnc)
    ((isFundamentalMatrix_toBaseConstantSubfield_iff h_ext).mpr
      (IsDifferentialAlgHom.isFundamentalMatrix_map (φ := (σ.1 : R →ₐ[F] R)) σ.2 hZ))

/-- The matrix representation `diffGal F D_R →* GL ι D_F.constantSubfield` sending `σ` to the
unique constant matrix `M` satisfying `σ(Z) = Z * ι(M)`. -/
noncomputable def diffGalToGL {D_F : Derivation k F F} {D_R : Derivation k R R}
    (h_ext : ∀ f : F, D_R (algebraMap F R f) = algebraMap F R (D_F f))
    (h_nnc : HasNoNewConstants D_F D_R)
    {A : Matrix ι ι F} {Z : Matrix.GeneralLinearGroup ι R}
    (hZ : D_R.IsFundamentalMatrix (A.map (algebraMap F R)) Z) :
    diffGal F D_R →* Matrix.GeneralLinearGroup ι D_F.constantSubfield where
  toFun σ := (existsUnique_const_gl_of_mem_diffGal h_ext h_nnc hZ σ).choose
  map_one' := (existsUnique_const_gl_of_mem_diffGal h_ext h_nnc hZ 1).unique
    (existsUnique_const_gl_of_mem_diffGal h_ext h_nnc hZ 1).choose_spec.1 <| by
      ext i j; simp [Matrix.mul_apply, Matrix.one_apply]
  map_mul' σ τ := by
    let ιC : Matrix ι ι D_F.constantSubfield →+* Matrix ι ι R :=
      (algebraMap D_F.constantSubfield R).mapMatrix
    set Mσ := (existsUnique_const_gl_of_mem_diffGal h_ext h_nnc hZ σ).choose
    have hMσ := (existsUnique_const_gl_of_mem_diffGal h_ext h_nnc hZ σ).choose_spec.1
    set Mτ := (existsUnique_const_gl_of_mem_diffGal h_ext h_nnc hZ τ).choose
    have hMτ := (existsUnique_const_gl_of_mem_diffGal h_ext h_nnc hZ τ).choose_spec.1
    refine (existsUnique_const_gl_of_mem_diffGal h_ext h_nnc hZ (σ * τ)).unique
      (existsUnique_const_gl_of_mem_diffGal h_ext h_nnc hZ (σ * τ)).choose_spec.1 ?_
    have hcomp : (Z : Matrix ι ι R).map (σ * τ).1 =
        ((Z : Matrix ι ι R).map τ.1).map σ.1 := Matrix.ext fun _ _ ↦ rfl
    rw [hcomp, hMτ, map_mul_constMatrix, hMσ, Matrix.mul_assoc]
    congr 1
    exact (ιC.map_mul (Mσ : Matrix ι ι _) (Mτ : Matrix ι ι _)).symm

/-- Definitional formula for `diffGalToGL` as the unique matrix chosen from
`existsUnique_const_gl_of_mem_diffGal`. -/
theorem diffGalToGL_def {D_F : Derivation k F F} {D_R : Derivation k R R}
    (h_ext : ∀ f : F, D_R (algebraMap F R f) = algebraMap F R (D_F f))
    (h_nnc : HasNoNewConstants D_F D_R) {A : Matrix ι ι F} {Z : Matrix.GeneralLinearGroup ι R}
    (hZ : D_R.IsFundamentalMatrix (A.map (algebraMap F R)) Z)
    (σ : diffGal F D_R) : diffGalToGL h_ext h_nnc hZ σ =
      (existsUnique_const_gl_of_mem_diffGal h_ext h_nnc hZ σ).choose := rfl

/-- Defining equivariance equation `(Z : Matrix ι ι R).map σ = Z * ι(diffGalToGL σ)`. -/
theorem map_fundamentalMatrix_eq_mul_diffGalToGL {D_F : Derivation k F F} {D_R : Derivation k R R}
    (h_ext : ∀ f : F, D_R (algebraMap F R f) = algebraMap F R (D_F f))
    (h_nnc : HasNoNewConstants D_F D_R) {A : Matrix ι ι F} {Z : Matrix.GeneralLinearGroup ι R}
    (hZ : D_R.IsFundamentalMatrix (A.map (algebraMap F R)) Z)
    (σ : diffGal F D_R) :
    (Z : Matrix ι ι R).map σ.1 =
      (Z : Matrix ι ι R) * (diffGalToGL h_ext h_nnc hZ σ :
        Matrix ι ι D_F.constantSubfield).map (algebraMap D_F.constantSubfield R) :=
  (existsUnique_const_gl_of_mem_diffGal h_ext h_nnc hZ σ).choose_spec.1

/-- Change-of-basis conjugacy law: right-multiplying `Z` by a constant matrix
`M : GL ι D_F.constantSubfield` conjugates `diffGalToGL` by `M⁻¹ * · * M`. -/
theorem diffGalToGL_mul_const {D_F : Derivation k F F} {D_R : Derivation k R R}
    (h_ext : ∀ f : F, D_R (algebraMap F R f) = algebraMap F R (D_F f))
    (h_nnc : HasNoNewConstants D_F D_R)
    {A : Matrix ι ι F} {Z : Matrix.GeneralLinearGroup ι R}
    (hZ : D_R.IsFundamentalMatrix (A.map (algebraMap F R)) Z)
    (M : Matrix.GeneralLinearGroup ι D_F.constantSubfield)
    (hZM : D_R.IsFundamentalMatrix (A.map (algebraMap F R))
      (Z * Matrix.GeneralLinearGroup.map (algebraMap D_F.constantSubfield R) M))
    (σ : diffGal F D_R) :
    diffGalToGL h_ext h_nnc hZM σ = M⁻¹ * diffGalToGL h_ext h_nnc hZ σ * M := by
  refine (existsUnique_const_gl_of_mem_diffGal h_ext h_nnc hZM σ).unique
    (map_fundamentalMatrix_eq_mul_diffGalToGL h_ext h_nnc hZM σ) ?_
  let ιC : Matrix ι ι D_F.constantSubfield →+* Matrix ι ι R :=
    (algebraMap D_F.constantSubfield R).mapMatrix
  have hMσ := map_fundamentalMatrix_eq_mul_diffGalToGL h_ext h_nnc hZ σ
  change ((Z : Matrix ι ι R) *
      (M : Matrix ι ι D_F.constantSubfield).map (algebraMap D_F.constantSubfield R)).map σ.1 =
    ((Z : Matrix ι ι R) * ιC (M : Matrix ι ι D_F.constantSubfield)) *
      ιC ((M⁻¹ * diffGalToGL h_ext h_nnc hZ σ * M :
        Matrix.GeneralLinearGroup ι D_F.constantSubfield) : Matrix ι ι D_F.constantSubfield)
  rw [map_mul_constMatrix, hMσ]
  change (Z : Matrix ι ι R) * ιC (diffGalToGL h_ext h_nnc hZ σ : Matrix ι ι _) *
      ιC (M : Matrix ι ι _) = _
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← map_mul, ← map_mul, ← Units.val_mul, ← Units.val_mul,
    ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]

/-- When `R` is generated over `F` by the entries of `Z` and `(↑Z⁻¹).det`, the matrix
representation `diffGalToGL` is injective. -/
theorem diffGalToGL_injective {D_F : Derivation k F F} {D_R : Derivation k R R}
    (h_ext : ∀ f : F, D_R (algebraMap F R f) = algebraMap F R (D_F f))
    (h_nnc : HasNoNewConstants D_F D_R)
    {A : Matrix ι ι F} {Z : Matrix.GeneralLinearGroup ι R}
    (hZ : D_R.IsFundamentalMatrix (A.map (algebraMap F R)) Z)
    (hgen : Algebra.adjoin F (Set.range (fun ij : ι × ι ↦ (Z : Matrix ι ι R) ij.1 ij.2) ∪
      {(↑Z⁻¹ : Matrix ι ι R).det}) = ⊤) :
    Function.Injective (diffGalToGL h_ext h_nnc hZ) := by
  refine (injective_iff_map_eq_one _).mpr fun σ hσ ↦ Subtype.ext <| AlgEquiv.ext fun x ↦ ?_
  change σ.1 x = x
  have hZfix : (Z : Matrix ι ι R).map σ.1 = (Z : Matrix ι ι R) :=
    (map_fundamentalMatrix_eq_mul_diffGalToGL h_ext h_nnc hZ σ).trans <|
      by rw [hσ]; ext i j; simp [Matrix.mul_apply, Matrix.one_apply]
  have hinv_det : σ.1 (↑Z⁻¹ : Matrix ι ι R).det = (↑Z⁻¹ : Matrix ι ι R).det := by
    have hmul : σ.1 (Z : Matrix ι ι R).det * σ.1 (↑Z⁻¹ : Matrix ι ι R).det =
        (Z : Matrix ι ι R).det * (↑Z⁻¹ : Matrix ι ι R).det := by
      rw [← map_mul, ← Matrix.det_mul, Units.mul_inv, Matrix.det_one, map_one]
    have h1 : σ.1 (Z : Matrix ι ι R).det = ((Z : Matrix ι ι R).map σ.1).det := by
      simpa [AlgHom.mapMatrix_apply] using
        AlgHom.map_det (σ.1 : R →ₐ[F] R) (Z : Matrix ι ι R)
    rw [h1.trans (congrArg Matrix.det hZfix)] at hmul
    exact ((Matrix.isUnit_iff_isUnit_det _).mp Z.isUnit).mul_left_cancel hmul
  refine Algebra.adjoin_induction ?_ (fun f ↦ σ.1.commutes f)
    (fun u v _ _ hu hv ↦ by rw [map_add, hu, hv])
    (fun u v _ _ hu hv ↦ by rw [map_mul, hu, hv]) (hgen ▸ Algebra.mem_top : x ∈ _)
  rintro y (⟨⟨i, j⟩, rfl⟩ | rfl); exacts [congrFun (congrFun hZfix i) j, hinv_det]

end FaithfulRep

section FaithfulRepField
variable {k F E ι : Type*} [CommSemiring k] [Field F] [Field E]
  [Algebra k F] [Algebra k E] [Algebra F E] [Fintype ι] [DecidableEq ι]

/-- Over a differential field extension `(E, D_E)` generated as an intermediate field over `F` by
the entries of `Z`, `diffGalToGL` is injective. -/
theorem diffGalToGL_injective_of_field {D_F : Derivation k F F} {D_E : Derivation k E E}
    (h_ext : ∀ f : F, D_E (algebraMap F E f) = algebraMap F E (D_F f))
    (h_nnc : HasNoNewConstants D_F D_E)
    {A : Matrix ι ι F} {Z : Matrix.GeneralLinearGroup ι E}
    (hZ : D_E.IsFundamentalMatrix (A.map (algebraMap F E)) Z)
    (hgen : IntermediateField.adjoin F
      (Set.range fun ij : ι × ι ↦ (Z : Matrix ι ι E) ij.1 ij.2) = ⊤) :
    Function.Injective (diffGalToGL h_ext h_nnc hZ) := by
  refine (injective_iff_map_eq_one _).mpr fun σ hσ ↦ Subtype.ext <| AlgEquiv.ext fun x ↦ ?_
  have hZfix : (Z : Matrix ι ι E).map σ.1 = (Z : Matrix ι ι E) :=
    (map_fundamentalMatrix_eq_mul_diffGalToGL h_ext h_nnc hZ σ).trans <|
      by rw [hσ]; ext i j; simp [Matrix.mul_apply, Matrix.one_apply]
  have hle : (IntermediateField.adjoin F
      (Set.range fun ij : ι × ι ↦ (Z : Matrix ι ι E) ij.1 ij.2)).toSubfield ≤
      (σ.1 : E →+* E).eqLocusField (RingHom.id E) :=
    IntermediateField.adjoin_le_subfield F _
      (by rintro _ ⟨f, rfl⟩; exact σ.1.commutes f)
      (by rintro _ ⟨⟨i, j⟩, rfl⟩; exact congrFun (congrFun hZfix i) j)
  exact hle (hgen ▸ (IntermediateField.mem_top : x ∈ (⊤ : IntermediateField F E)))

end FaithfulRepField

section FractionLift
variable {k F R E : Type*} [CommRing k] [Field F] [CommRing R] [Field E]
  [Algebra k R] [Algebra k E] [Algebra F R] [Algebra F E] [Algebra R E]
  [IsScalarTower k R E] [IsScalarTower F R E] [IsFractionRing R E]

/-- Group homomorphism lifting differential `F`-algebra automorphisms of `R` to differential
`F`-field automorphisms of a fraction field `E` (`[IsFractionRing R E]`). -/
noncomputable def diffGalFractionLift (D_R : Derivation k R R) :
    diffGal F D_R →* diffGal F (D_R.localization (nonZeroDivisors R) E) where
  toFun σ := ⟨IsFractionRing.fieldEquivOfAlgEquiv F E E σ.1, by
    rw [mem_diffGal_iff]
    let e : E ≃ₐ[F] E := IsFractionRing.fieldEquivOfAlgEquiv F E E σ.1
    let D_E : Derivation k E E := D_R.localization (nonZeroDivisors R) E
    have h1 : PaperLib.DifferentialGalois.conjAlgEquiv e.toRingEquiv.symm.toIntAlgEquiv
        (D_E.restrictScalars ℤ) =
        (D_R.restrictScalars ℤ).localization (nonZeroDivisors R) E :=
      (D_R.restrictScalars ℤ).localization_unique (nonZeroDivisors R) E fun r ↦ by
        apply e.injective
        simp [e, D_E, IsFractionRing.fieldEquivOfAlgEquiv_algebraMap, mem_diffGal_iff.mp σ.2 r]
    have h2 : D_E.restrictScalars ℤ =
        (D_R.restrictScalars ℤ).localization (nonZeroDivisors R) E :=
      (D_R.restrictScalars ℤ).localization_unique (nonZeroDivisors R) E fun r ↦
        D_R.localization_algebraMap (nonZeroDivisors R) E r
    intro x
    apply e.symm.injective
    rw [e.symm_apply_apply]
    simpa [PaperLib.DifferentialGalois.conjAlgEquiv_apply] using
      (congrArg (fun D : Derivation ℤ E E ↦ D x) (h1.trans h2.symm)).symm⟩
  map_one' := Subtype.ext (IsFractionRing.fieldEquivOfAlgEquiv_refl F R F E)
  map_mul' σ τ := Subtype.ext (IsFractionRing.fieldEquivOfAlgEquiv_trans F E E E τ.1 σ.1)

/-- Definitional formula for `diffGalFractionLift` as `IsFractionRing.fieldEquivOfAlgEquiv`. -/
theorem diffGalFractionLift_def (D_R : Derivation k R R) (σ : diffGal F D_R) :
    (diffGalFractionLift (F := F) (E := E) D_R σ : E ≃ₐ[F] E) =
      IsFractionRing.fieldEquivOfAlgEquiv F E E σ.1 := rfl

/-- `diffGalFractionLift D_R σ` intertwines `algebraMap R E` with `σ`. -/
@[simp, grind =] theorem diffGalFractionLift_algebraMap (D_R : Derivation k R R)
    (σ : diffGal F D_R) (r : R) :
    (diffGalFractionLift (F := F) (E := E) D_R σ : E ≃ₐ[F] E) (algebraMap R E r) =
      algebraMap R E (σ.1 r) :=
  IsFractionRing.fieldEquivOfAlgEquiv_algebraMap F E E σ.1 r

/-- Uniqueness of the fraction-field extension: any `τ ∈ diffGal F D_E` agreeing with `σ` along
`algebraMap R E` equals `diffGalFractionLift D_R σ`. -/
theorem diffGalFractionLift_unique (D_R : Derivation k R R) (σ : diffGal F D_R)
    (τ : diffGal F (D_R.localization (nonZeroDivisors R) E))
    (hτ : ∀ r : R, (τ : E ≃ₐ[F] E) (algebraMap R E r) = algebraMap R E (σ.1 r)) :
    τ = diffGalFractionLift (F := F) (E := E) D_R σ :=
  Subtype.ext <| AlgEquiv.coe_toAlgHom_injective <| AlgHom.toRingHom_injective <|
    IsLocalization.ringHom_ext (nonZeroDivisors R) <| RingHom.ext fun r ↦
      (hτ r).trans (diffGalFractionLift_algebraMap D_R σ r).symm

/-- Lifting differential automorphisms from `R` to its fraction field `E` is injective. -/
theorem diffGalFractionLift_injective (D_R : Derivation k R R) :
    Function.Injective (diffGalFractionLift (F := F) (E := E) D_R) := fun _ _ h ↦
  Subtype.ext <| IsFractionRing.fieldEquivOfAlgEquivHom_injective F R F E
    (congrArg Subtype.val h)

end FractionLift

section UniquenessHelpers
variable {F R : Type*} [Field F] [CommRing R] [Algebra F R]

private lemma adjoin_entries_mul_algebraMap_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Z : Matrix.GeneralLinearGroup ι R) (M : Matrix.GeneralLinearGroup ι F) :
    Algebra.adjoin F (Set.range (fun ij : ι × ι ↦
        ((Z * Matrix.GeneralLinearGroup.map (algebraMap F R) M : Matrix.GeneralLinearGroup ι R) :
          Matrix ι ι R) ij.1 ij.2) ∪
      {(↑(Z * Matrix.GeneralLinearGroup.map (algebraMap F R) M)⁻¹ : Matrix ι ι R).det}) =
    Algebra.adjoin F (Set.range (fun ij : ι × ι ↦ (Z : Matrix ι ι R) ij.1 ij.2) ∪
      {(↑Z⁻¹ : Matrix ι ι R).det}) := by
  have hle : ∀ (Z₀ : Matrix.GeneralLinearGroup ι R) (M₀ : Matrix.GeneralLinearGroup ι F),
      let ZM := Z₀ * Matrix.GeneralLinearGroup.map (algebraMap F R) M₀
      Algebra.adjoin F (Set.range (fun ij : ι × ι ↦ (ZM : Matrix ι ι R) ij.1 ij.2) ∪
        {(↑ZM⁻¹ : Matrix ι ι R).det}) ≤
      Algebra.adjoin F (Set.range (fun ij : ι × ι ↦ (Z₀ : Matrix ι ι R) ij.1 ij.2) ∪
        {(↑Z₀⁻¹ : Matrix ι ι R).det}) := fun Z₀ M₀ ↦ by
    let B := Algebra.adjoin F
      (Set.range (fun ij : ι × ι ↦ (Z₀ : Matrix ι ι R) ij.1 ij.2) ∪
      {(↑Z₀⁻¹ : Matrix ι ι R).det})
    rw [Algebra.adjoin_le_iff]; rintro y (⟨⟨i, j⟩, rfl⟩ | rfl)
    · change ((Z₀ : Matrix ι ι R) * (M₀ : Matrix ι ι F).map (algebraMap F R)) i j ∈ B
      rw [Matrix.mul_apply]
      exact B.sum_mem fun l _ ↦ B.mul_mem
        (Algebra.subset_adjoin (Set.mem_union_left _ ⟨(i, l), rfl⟩))
        (B.algebraMap_mem ((M₀ : Matrix ι ι F) l j))
    · rw [mul_inv_rev, Units.val_mul, Matrix.det_mul]
      refine B.mul_mem ?_ (Algebra.subset_adjoin (Set.mem_union_right _ (Set.mem_singleton _)))
      change ((↑M₀⁻¹ : Matrix ι ι F).map (algebraMap F R)).det ∈ B
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact B.algebraMap_mem (↑M₀⁻¹ : Matrix ι ι F).det
  have hcancel : (Z * Matrix.GeneralLinearGroup.map (algebraMap F R) M) *
      Matrix.GeneralLinearGroup.map (algebraMap F R) M⁻¹ = Z := by
    rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  refine le_antisymm (hle Z M) ?_
  simpa only [hcancel] using hle (Z * Matrix.GeneralLinearGroup.map (algebraMap F R) M) M⁻¹

private lemma diffHom_inj_of_simple {k S : Type*} [CommSemiring k] [CommRing S]
    [Nontrivial S] [Algebra k R] [Algebra k S] [Algebra F S]
    {D_R : Derivation k R R} {D_S : Derivation k S S}
    (hsimp : D_R.IsSimpleDifferentialRing) {φ : R →ₐ[F] S}
    (hφ : IsDifferentialAlgHom D_R D_S φ) : Function.Injective φ := by
  rw [RingHom.injective_iff_ker_eq_bot]
  exact hsimp.eq_bot_of_ne_top (Ideal.isDifferential_ker hφ) fun htop ↦
    zero_ne_one (α := S) <| by
      have h1 : (1 : R) ∈ RingHom.ker φ.toRingHom := htop ▸ Submodule.mem_top
      rw [RingHom.mem_ker, map_one] at h1; exact h1.symm

private lemma isAlgClosed_constantSubfield_of_hasNoNewConstants {k E : Type*} [CommSemiring k]
    [Field E] [Algebra k F] [Algebra k E] [Algebra F E]
    {D_F : Derivation k F F} {D_E : Derivation k E E} [IsAlgClosed D_F.constantSubfield]
    (h_ext : ∀ f : F, D_E (algebraMap F E f) = algebraMap F E (D_F f))
    (h_nnc : HasNoNewConstants D_F D_E) :
    IsAlgClosed D_E.constantSubfield := by
  let e : D_F.constantSubfield ≃+* D_E.constantSubfield := RingEquiv.ofBijective
    (((algebraMap F E).comp D_F.constantSubfield.subtype).codRestrict D_E.constantSubfield
      fun c ↦ by
        rw [mem_constantSubfield_iff, RingHom.comp_apply, Subfield.coe_subtype, h_ext,
          mem_constantSubfield_iff.mp c.2, map_zero])
    ⟨fun _ _ hab ↦ Subtype.ext <| (algebraMap F E).injective (congrArg Subtype.val hab),
     fun y ↦ by
       obtain ⟨c₀, hc₀, hc₀_eq⟩ :=
         h_nnc y.1 (mem_constantSubring_iff.mpr (mem_constantSubfield_iff.mp y.2))
       exact ⟨⟨c₀, hc₀⟩, Subtype.ext hc₀_eq⟩⟩
  exact ⟨fun p ↦ by
    simpa [Polynomial.map_map] using
      IsAlgClosed.splits_domain (f := e.toRingHom) (p.map e.symm.toRingHom)⟩

private lemma isFractionRing_of_adjoin_eq_top {E : Type*} [Field E] [Algebra F E]
    (ι_hom : R →ₐ[F] E) (hι : Function.Injective ι_hom)
    (S₀ : Set R) (hS₀ : IntermediateField.adjoin F (ι_hom '' S₀) = ⊤) :
    let _ : Algebra R E := ι_hom.toRingHom.toAlgebra
    IsFractionRing R E := by
  let _ : Algebra R E := ι_hom.toRingHom.toAlgebra
  have hnt : Nontrivial R := ι_hom.toRingHom.domain_nontrivial
  have hfaith : FaithfulSMul R E := (faithfulSMul_iff_algebraMap_injective R E).mpr hι
  refine IsFractionRing.of_field R E fun z ↦ ?_
  have hne : ∀ {y : R}, y ≠ 0 → ι_hom y ≠ 0 :=
    fun hy h ↦ hy (hι (h.trans (map_zero ι_hom).symm))
  let L : IntermediateField F E :=
    { carrier := {w : E | ∃ x y : R, y ≠ 0 ∧ w = ι_hom x / ι_hom y}
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩, one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      add_mem' := by
        rintro _ _ ⟨x₁, y₁, hy₁, rfl⟩ ⟨x₂, y₂, hy₂, rfl⟩
        exact ⟨x₁ * y₂ + y₁ * x₂, y₁ * y₂,
          fun h ↦ mul_ne_zero (hne hy₁) (hne hy₂) (by rw [← map_mul, h, map_zero]),
          by rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ (hne hy₁) (hne hy₂)]⟩
      mul_mem' := by
        rintro _ _ ⟨x₁, y₁, hy₁, rfl⟩ ⟨x₂, y₂, hy₂, rfl⟩
        exact ⟨x₁ * x₂, y₁ * y₂,
          fun h ↦ mul_ne_zero (hne hy₁) (hne hy₂) (by rw [← map_mul, h, map_zero]),
          by rw [map_mul, map_mul, div_mul_div_comm]⟩
      inv_mem' := by
        rintro _ ⟨x, y, _, rfl⟩
        by_cases hx : x = 0
        · exact ⟨0, 1, one_ne_zero, by simp [hx]⟩
        · exact ⟨y, x, hx, inv_div (ι_hom x) (ι_hom y)⟩
      algebraMap_mem' := fun f ↦ ⟨algebraMap F R f, 1, one_ne_zero, by simp⟩ }
  have hle : IntermediateField.adjoin F (ι_hom '' S₀) ≤ L :=
    IntermediateField.adjoin_le_iff.mpr fun _ ⟨r, _, hr⟩ ↦
      hr ▸ ⟨r, 1, one_ne_zero, by simp⟩
  obtain ⟨x, y, _, hz⟩ := hle (hS₀ ▸ IntermediateField.mem_top : z ∈ _)
  exact ⟨x, y, hz⟩

private lemma isPicardVessiotExtension_reindex {k E ι κ : Type*} [CommSemiring k] [Field E]
    [Algebra k F] [Algebra k E] [Algebra F E] [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {D_F : Derivation k F F} {D_E : Derivation k E E} {A : Matrix ι ι F}
    (σ : ι ≃ κ) (hPV : IsPicardVessiotExtension D_F D_E A) :
    IsPicardVessiotExtension D_F D_E (Matrix.reindex σ σ A) := by
  obtain ⟨Z, h_ext, hZ, hgen, h_nnc⟩ := hPV
  let Z' := σ.reindexGL E Z
  refine ⟨Z', h_ext, ?_, ?_, h_nnc⟩
  · rw [isFundamentalMatrix_iff, isMatrixSolution_iff]
    have hZ_mat := isMatrixSolution_iff.mp (isFundamentalMatrix_iff.mp hZ)
    ext i j
    simp only [Z', Equiv.coe_reindexGL, Matrix.map_apply, Matrix.submatrix_apply, Matrix.mul_apply,
      Matrix.reindex_apply]
    have hij := congrFun (congrFun hZ_mat (σ.symm i)) (σ.symm j)
    rw [Matrix.map_apply, Matrix.mul_apply] at hij
    rw [hij, ← σ.symm.sum_comp]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [Matrix.map_apply]
  · have hset : (Set.range fun ij : κ × κ ↦ (Z' : Matrix κ κ E) ij.1 ij.2) =
        Set.range fun ij : ι × ι ↦ (Z : Matrix ι ι E) ij.1 ij.2 := by
      ext x; constructor
      · rintro ⟨⟨i, j⟩, rfl⟩; exact ⟨(σ.symm i, σ.symm j), by simp [Z']⟩
      · rintro ⟨⟨i, j⟩, rfl⟩; exact ⟨(σ i, σ j), by simp [Z']⟩
    rw [hset, hgen]

private lemma map_mul_const_eq {S ι R₁ R₂ : Type*} [CommRing S] [Algebra F S]
    [Fintype ι] [DecidableEq ι] [CommRing R₁] [CommRing R₂]
    [Algebra F R₁] [Algebra F R₂] {ι₁ : R₁ →ₐ[F] S} {ι₂ : R₂ →ₐ[F] S}
    {Z₁ : Matrix.GeneralLinearGroup ι R₁} {Z₂ : Matrix.GeneralLinearGroup ι R₂}
    {C₀ : Subfield F} {M : Matrix.GeneralLinearGroup ι C₀}
    (hM : (Matrix.GeneralLinearGroup.map ι₂.toRingHom Z₂ : Matrix ι ι S) =
      (Matrix.GeneralLinearGroup.map ι₁.toRingHom Z₁ : Matrix ι ι S) *
        (M : Matrix ι ι C₀).map (algebraMap C₀ S)) :
    let MF := Matrix.GeneralLinearGroup.map C₀.subtype M
    Matrix.GeneralLinearGroup.map ι₁.toRingHom
        (Z₁ * Matrix.GeneralLinearGroup.map (algebraMap F R₁) MF) =
      Matrix.GeneralLinearGroup.map ι₂.toRingHom Z₂ := by
  intro MF; apply Units.ext
  have hM' : (Z₂ : Matrix ι ι R₂).map ι₂ =
      (Z₁ : Matrix ι ι R₁).map ι₁ * (M : Matrix ι ι C₀).map (algebraMap C₀ S) := hM
  change ((Z₁ : Matrix ι ι R₁) * (MF : Matrix ι ι F).map (algebraMap F R₁)).map ι₁ =
    (Z₂ : Matrix ι ι R₂).map ι₂
  rw [hM']; ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul, AlgHom.commutes]; rfl

private lemma range_le_of_adjoin_eq_top {S ι R₁ R₂ : Type*} [CommRing S] [Algebra F S]
    [Fintype ι] [DecidableEq ι] [CommRing R₁] [CommRing R₂]
    [Algebra F R₁] [Algebra F R₂] {ι₁ : R₁ →ₐ[F] S} {ι₂ : R₂ →ₐ[F] S}
    {W₁ : Matrix.GeneralLinearGroup ι R₁} {Z₂ : Matrix.GeneralLinearGroup ι R₂}
    (hgen : Algebra.adjoin F
      (Set.range (fun ij : ι × ι ↦ (W₁ : Matrix ι ι R₁) ij.1 ij.2) ∪
        {(↑W₁⁻¹ : Matrix ι ι R₁).det}) = ⊤)
    (hmap : Matrix.GeneralLinearGroup.map ι₁.toRingHom W₁ =
      Matrix.GeneralLinearGroup.map ι₂.toRingHom Z₂) : ι₁.range ≤ ι₂.range := by
  have hmat : (W₁ : Matrix ι ι R₁).map ι₁ = (Z₂ : Matrix ι ι R₂).map ι₂ :=
    congrArg Units.val hmap
  rw [← Algebra.map_top ι₁, ← hgen, AlgHom.map_adjoin, Algebra.adjoin_le_iff]
  rintro _ ⟨y, ⟨⟨i, j⟩, rfl⟩ | rfl, rfl⟩
  · exact ⟨(Z₂ : Matrix ι ι R₂) i j, (congrFun (congrFun hmat i) j).symm⟩
  · refine ⟨(↑Z₂⁻¹ : Matrix ι ι R₂).det, ?_⟩
    have hinv_eq := congrArg Inv.inv hmap
    rw [← map_inv, ← map_inv] at hinv_eq
    let MW : Matrix ι ι R₁ := ↑W₁⁻¹; let MZ : Matrix ι ι R₂ := ↑Z₂⁻¹
    change ι₂ MZ.det = ι₁ MW.det; rw [AlgHom.map_det, AlgHom.map_det]
    exact (congrArg Matrix.det (congrArg Units.val hinv_eq)).symm

private lemma tensorQuotient_inclusions_diff {k R₁ R₂ : Type*} [CommRing k]
    [CommRing R₁] [CommRing R₂] [Algebra k F] [Algebra k R₁] [Algebra k R₂]
    [Algebra F R₁] [Algebra F R₂] [IsScalarTower k F R₁]
    {D_F : Derivation k F F} {D₁ : Derivation k R₁ R₁} {D₂ : Derivation k R₂ R₂}
    (h₁ : ∀ f : F, D₁ (algebraMap F R₁ f) = algebraMap F R₁ (D_F f))
    (h₂ : ∀ f : F, D₂ (algebraMap F R₂ f) = algebraMap F R₂ (D_F f))
    {q : Ideal (R₁ ⊗[F] R₂)} (hq : q.IsDifferential (tensorDerivation h₁ h₂)) :
    IsDifferentialAlgHom D₁ ((tensorDerivation h₁ h₂).quotient q hq)
        ((Ideal.Quotient.mkₐ F q).comp Algebra.TensorProduct.includeLeft) ∧
      IsDifferentialAlgHom D₂ ((tensorDerivation h₁ h₂).quotient q hq)
        ((Ideal.Quotient.mkₐ F q).comp Algebra.TensorProduct.includeRight) := by
  refine ⟨fun r₁ ↦ ?_, fun r₂ ↦ ?_⟩
  · change Ideal.Quotient.mk q _ = (tensorDerivation h₁ h₂).quotient q hq (Ideal.Quotient.mk q _)
    rw [(tensorDerivation h₁ h₂).quotient_mk]
    exact congrArg (Ideal.Quotient.mk q) (tensorDerivation_algebraMap_left h₁ h₂ r₁).symm
  · change Ideal.Quotient.mk q _ = (tensorDerivation h₁ h₂).quotient q hq (Ideal.Quotient.mk q _)
    rw [(tensorDerivation h₁ h₂).quotient_mk]
    exact congrArg (Ideal.Quotient.mk q) (tensorDerivation_algebraMap_right h₁ h₂ r₂).symm

end UniquenessHelpers

section Uniqueness
variable {k F : Type*} [CommRing k] [Field F] [CharZero F] [Algebra k F]

private lemma exists_simple_domain_tensorQuotient {R₁ R₂ : Type*}
    [CommRing R₁] [CommRing R₂] [Algebra k R₁] [Algebra k R₂]
    [Algebra F R₁] [Algebra F R₂] [IsScalarTower k F R₁]
    {D_F : Derivation k F F} {D₁ : Derivation k R₁ R₁} {D₂ : Derivation k R₂ R₂}
    (h₁ : ∀ f : F, D₁ (algebraMap F R₁ f) = algebraMap F R₁ (D_F f))
    (h₂ : ∀ f : F, D₂ (algebraMap F R₂ f) = algebraMap F R₂ (D_F f))
    (hsimp₁ : D₁.IsSimpleDifferentialRing) (hsimp₂ : D₂.IsSimpleDifferentialRing) :
    ∃ (q : Ideal (R₁ ⊗[F] R₂)) (hq : q.IsDifferential (tensorDerivation h₁ h₂)),
      ((tensorDerivation h₁ h₂).quotient q hq).IsSimpleDifferentialRing ∧
      IsDomain ((R₁ ⊗[F] R₂) ⧸ q) ∧
      (∀ f : F, (tensorDerivation h₁ h₂).quotient q hq (algebraMap F _ f) =
        algebraMap F _ (D_F f)) ∧
      IsDifferentialAlgHom D₁ ((tensorDerivation h₁ h₂).quotient q hq)
        ((Ideal.Quotient.mkₐ F q).comp Algebra.TensorProduct.includeLeft) ∧
      IsDifferentialAlgHom D₂ ((tensorDerivation h₁ h₂).quotient q hq)
        ((Ideal.Quotient.mkₐ F q).comp Algebra.TensorProduct.includeRight) ∧
      Function.Injective ((Ideal.Quotient.mkₐ F q).comp Algebra.TensorProduct.includeLeft) ∧
      Function.Injective ((Ideal.Quotient.mkₐ F q).comp Algebra.TensorProduct.includeRight) := by
  have hnt₁ : Nontrivial R₁ := hsimp₁.nontrivial
  have hnt₂ : Nontrivial R₂ := hsimp₂.nontrivial
  have hfree₁ : Module.Free F R₁ := Module.Free.of_divisionRing F R₁
  have hntT : Nontrivial (R₁ ⊗[F] R₂) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left
      F R₁ R₂ (algebraMap F R₂).injective
  obtain ⟨q, hq⟩ := Ideal.exists_isMaximalDifferential (tensorDerivation h₁ h₂)
  have hsimpS : ((tensorDerivation h₁ h₂).quotient q hq.isDifferential).IsSimpleDifferentialRing :=
    (Ideal.Quotient.isSimpleDifferentialRing_quotient_iff hq.isDifferential).mpr hq
  have hntS : Nontrivial ((R₁ ⊗[F] R₂) ⧸ q) := hsimpS.nontrivial
  let _ : Algebra ℚ ((R₁ ⊗[F] R₂) ⧸ q) :=
    ((Ideal.Quotient.mk q).comp (algebraMap F _) |>.comp (algebraMap ℚ F)).toAlgebra
  have h_extS : ∀ f : F, (tensorDerivation h₁ h₂).quotient q hq.isDifferential (algebraMap F _ f) =
      algebraMap F _ (D_F f) := fun f ↦
    ((tensorDerivation h₁ h₂).quotient_mk q hq.isDifferential _).trans
      (congrArg (Ideal.Quotient.mk q) (tensorDerivation_extends h₁ h₂ f))
  obtain ⟨hι₁_diff, hι₂_diff⟩ :=
    tensorQuotient_inclusions_diff h₁ h₂ hq.isDifferential
  exact ⟨q, hq.isDifferential, hsimpS, hsimpS.isDomain, h_extS, hι₁_diff, hι₂_diff,
    diffHom_inj_of_simple hsimp₁ hι₁_diff, diffHom_inj_of_simple hsimp₂ hι₂_diff⟩

/-- **Uniqueness of Picard--Vessiot rings**: in characteristic zero over an algebraically closed
constant field, any two Picard--Vessiot rings `(R₁, D₁)` and `(R₂, D₂)` over `(F, D_F)` for
`A : Matrix ι ι F` admit a differential `F`-algebra isomorphism `e : R₁ ≃ₐ[F] R₂`. -/
theorem exists_isDifferentialAlgEquiv_of_isPicardVessiotRing {R₁ R₂ ι : Type*}
    [CommRing R₁] [CommRing R₂] [Algebra k R₁] [Algebra k R₂]
    [Algebra F R₁] [Algebra F R₂] [IsScalarTower k F R₁]
    [Fintype ι] [DecidableEq ι] {D_F : Derivation k F F} [IsAlgClosed D_F.constantSubfield]
    {D₁ : Derivation k R₁ R₁} {D₂ : Derivation k R₂ R₂} {A : Matrix ι ι F}
    (hPV₁ : IsPicardVessiotRing D_F D₁ A) (hPV₂ : IsPicardVessiotRing D_F D₂ A) :
    ∃ e : R₁ ≃ₐ[F] R₂, IsDifferentialAlgEquiv D₁ D₂ e := by
  have hFT₁ := hPV₁.finiteType; have hFT₂ := hPV₂.finiteType
  have hFT_T : Algebra.FiniteType F (R₁ ⊗[F] R₂) :=
    Algebra.FiniteType.trans (S := R₁) hFT₁ inferInstance
  obtain ⟨Z₁, h_ext₁, hsimp₁, hZ₁, hgen₁, _⟩ := hPV₁
  obtain ⟨Z₂, h_ext₂, hsimp₂, hZ₂, hgen₂, _⟩ := hPV₂
  obtain ⟨q, hq, hsimpS, hdomS, h_extS, hι₁_diff, hι₂_diff, hι₁_inj, hι₂_inj⟩ :=
    exists_simple_domain_tensorQuotient h_ext₁ h_ext₂ hsimp₁ hsimp₂
  have hntS : Nontrivial ((R₁ ⊗[F] R₂) ⧸ q) := hsimpS.nontrivial
  have hFT_FS := Algebra.FiniteType.quotient F q
  let ι₁ := (Ideal.Quotient.mkₐ F q).comp Algebra.TensorProduct.includeLeft
  let ι₂ := (Ideal.Quotient.mkₐ F q).comp Algebra.TensorProduct.includeRight
  have h_nncS : HasNoNewConstants D_F ((tensorDerivation h_ext₁ h_ext₂).quotient q hq) :=
    fun c hc ↦ hsimpS.mem_range_constantSubfield_of_finiteType h_extS hc
  obtain ⟨M, hM, _⟩ :=
    ((isFundamentalMatrix_toBaseConstantSubfield_iff h_extS).mpr
      (hι₁_diff.isFundamentalMatrix_map hZ₁)).existsUnique_const_gl_mul_eq
      (const_exhaust h_extS h_nncS)
      ((isFundamentalMatrix_toBaseConstantSubfield_iff h_extS).mpr
        (hι₂_diff.isFundamentalMatrix_map hZ₂))
  let MF := Matrix.GeneralLinearGroup.map D_F.constantSubfield.subtype M
  have hgenW₁ := (adjoin_entries_mul_algebraMap_eq Z₁ MF).trans hgen₁
  have hW₁_map := map_mul_const_eq hM
  have hrange : ι₁.range = ι₂.range :=
    le_antisymm (range_le_of_adjoin_eq_top hgenW₁ hW₁_map)
      (range_le_of_adjoin_eq_top hgen₂ hW₁_map.symm)
  let e : R₁ ≃ₐ[F] R₂ :=
    (AlgEquiv.ofInjective ι₁ hι₁_inj).trans
      ((Subalgebra.equivOfEq _ _ hrange).trans (AlgEquiv.ofInjective ι₂ hι₂_inj).symm)
  have he_comm : ∀ r₁ : R₁, ι₂ (e r₁) = ι₁ r₁ := fun r₁ ↦
    congrArg Subtype.val <| AlgEquiv.apply_symm_apply (AlgEquiv.ofInjective ι₂ hι₂_inj)
      (Subalgebra.equivOfEq _ _ hrange (AlgEquiv.ofInjective ι₁ hι₁_inj r₁))
  refine ⟨e, fun r₁ ↦ hι₂_inj ?_⟩
  rw [he_comm (D₁ r₁), hι₁_diff r₁, ← he_comm r₁, ← hι₂_diff (e r₁)]

private lemma exists_diffAlgEquiv_fractionRing_of_pvExtension {R₀ E₁ ι : Type*}
    [CommRing R₀] [Field E₁] [Algebra k R₀] [Algebra k E₁]
    [Algebra F R₀] [Algebra F E₁] [IsScalarTower k F R₀] [IsScalarTower k F E₁]
    [Fintype ι] [DecidableEq ι] {D_F : Derivation k F F} [IsAlgClosed D_F.constantSubfield]
    {D₀ : Derivation k R₀ R₀} {D₁ : Derivation k E₁ E₁} {A : Matrix ι ι F}
    {Z₀ : Matrix.GeneralLinearGroup ι R₀}
    (hPV₀ : IsPicardVessiotRingFor D_F D₀ A Z₀)
    (hPV₁ : IsPicardVessiotExtension D_F D₁ A) :
    ∃ e : FractionRing R₀ ≃ₐ[F] E₁,
      IsDifferentialAlgEquiv (D₀.localization (nonZeroDivisors R₀) (FractionRing R₀)) D₁ e := by
  have hFT₀ : Algebra.FiniteType F R₀ := IsPicardVessiotRing.finiteType ⟨Z₀, hPV₀⟩
  obtain ⟨h_ext₀, hsimp₀, hZ₀, hgen₀, _⟩ := hPV₀
  obtain ⟨Z₁, h_ext₁, hZ₁, hgen₁, h_nnc₁⟩ := hPV₁
  have halg₁ : IsAlgClosed D₁.constantSubfield :=
    isAlgClosed_constantSubfield_of_hasNoNewConstants h_ext₁ h_nnc₁
  obtain ⟨q, hq, hsimpS, hdomS, h_extFS, hι₀_diff, hι₁_diff, hι₀_inj, hι₁_inj⟩ :=
    exists_simple_domain_tensorQuotient h_ext₀ h_ext₁ hsimp₀
      (isSimpleDifferentialRing_of_field D₁)
  have hntS : Nontrivial ((R₀ ⊗[F] E₁) ⧸ q) := hsimpS.nontrivial
  let ι₀ := (Ideal.Quotient.mkₐ F q).comp Algebra.TensorProduct.includeLeft
  let ι₁ := (Ideal.Quotient.mkₐ F q).comp Algebra.TensorProduct.includeRight
  let _ : Algebra E₁ (R₀ ⊗[F] E₁) :=
    (Algebra.TensorProduct.includeRight : E₁ →ₐ[F] R₀ ⊗[F] E₁).toRingHom.toAlgebra
  have hFT_ET : Algebra.FiniteType E₁ (R₀ ⊗[F] E₁) :=
    Algebra.FiniteType.of_surjective
      ({ toRingHom := (Algebra.TensorProduct.comm F E₁ R₀).toAlgHom.toRingHom
         commutes' := fun _ ↦ rfl } : (E₁ ⊗[F] R₀) →ₐ[E₁] (R₀ ⊗[F] E₁))
      (Algebra.TensorProduct.comm F E₁ R₀).surjective
  have hFT_ES := Algebra.FiniteType.quotient E₁ q
  have h_extES (x : E₁) :
      (tensorDerivation h_ext₀ h_ext₁).quotient q hq (algebraMap E₁ _ x) =
        algebraMap E₁ _ (D₁ x) := (hι₁_diff x).symm
  have h_nncFS : HasNoNewConstants D_F ((tensorDerivation h_ext₀ h_ext₁).quotient q hq) :=
    fun c hc ↦ by
      obtain ⟨c₁, hc₁, hc₁_eq⟩ :=
        hsimpS.mem_range_constantSubfield_of_finiteType (F := E₁) h_extES hc
      obtain ⟨c₀, hc₀, hc₀_eq⟩ :=
        h_nnc₁ c₁ (mem_constantSubring_iff.mpr (mem_constantSubfield_iff.mp hc₁))
      exact ⟨c₀, hc₀, (ι₁.commutes c₀).symm.trans ((congrArg ι₁ hc₀_eq).trans hc₁_eq)⟩
  obtain ⟨M, hM, _⟩ :=
    ((isFundamentalMatrix_toBaseConstantSubfield_iff h_extFS).mpr
      (hι₀_diff.isFundamentalMatrix_map hZ₀)).existsUnique_const_gl_mul_eq
      (const_exhaust h_extFS h_nncFS)
      ((isFundamentalMatrix_toBaseConstantSubfield_iff h_extFS).mpr
        (hι₁_diff.isFundamentalMatrix_map hZ₁))
  let MF := Matrix.GeneralLinearGroup.map D_F.constantSubfield.subtype M
  let W₀ := Z₀ * Matrix.GeneralLinearGroup.map (algebraMap F R₀) MF
  have hgenW₀ := (adjoin_entries_mul_algebraMap_eq Z₀ MF).trans hgen₀
  have hW₀_map := map_mul_const_eq hM
  have hW₀_entry (i j : ι) :
      ι₀ ((W₀ : Matrix ι ι R₀) i j) = ι₁ ((Z₁ : Matrix ι ι E₁) i j) :=
    congrFun (congrFun (congrArg Units.val hW₀_map :
      (W₀ : Matrix ι ι R₀).map ι₀ = (Z₁ : Matrix ι ι E₁).map ι₁) i) j
  have hrange_le : ι₀.range ≤ ι₁.range := range_le_of_adjoin_eq_top hgenW₀ hW₀_map
  let ψ : R₀ →ₐ[F] E₁ :=
    (AlgEquiv.ofInjective ι₁ hι₁_inj).symm.toAlgHom.comp
      ((Subalgebra.inclusion hrange_le).comp ι₀.rangeRestrict)
  have hψ_comm : ∀ r₀ : R₀, ι₁ (ψ r₀) = ι₀ r₀ := fun r₀ ↦
    congrArg Subtype.val <| AlgEquiv.apply_symm_apply (AlgEquiv.ofInjective ι₁ hι₁_inj)
      (Subalgebra.inclusion hrange_le (ι₀.rangeRestrict r₀))
  have hψ_inj : Function.Injective ψ := fun a b hab ↦
    hι₀_inj (by rw [← hψ_comm a, ← hψ_comm b, hab])
  have hψ_diff : IsDifferentialAlgHom D₀ D₁ ψ := fun r₀ ↦ hι₁_inj <| by
    rw [hψ_comm (D₀ r₀), hι₀_diff r₀, ← hψ_comm r₀, ← hι₁_diff (ψ r₀)]
  let S₀ : Set R₀ := Set.range fun ij : ι × ι ↦ (W₀ : Matrix ι ι R₀) ij.1 ij.2
  have hψ_S₀ : ψ '' S₀ = Set.range fun ij : ι × ι ↦ (↑Z₁ : Matrix ι ι E₁) ij.1 ij.2 := by
    rw [← Set.range_comp]
    ext y; constructor <;> rintro ⟨⟨i, j⟩, rfl⟩ <;> refine ⟨(i, j), hι₁_inj ?_⟩
    · exact ((hψ_comm _).trans (hW₀_entry i j)).symm
    · exact (hψ_comm _).trans (hW₀_entry i j)
  let _ : Algebra R₀ E₁ := ψ.toRingHom.toAlgebra
  have _ := IsScalarTower.of_algebraMap_eq fun f ↦ (ψ.commutes f).symm
  have _ := isFractionRing_of_adjoin_eq_top ψ hψ_inj S₀ (hψ_S₀.symm ▸ hgen₁)
  let e : FractionRing R₀ ≃ₐ[F] E₁ :=
    IsFractionRing.algEquivOfAlgEquiv (AlgEquiv.refl : R₀ ≃ₐ[F] R₀)
  have he_alg : ∀ r : R₀, e (algebraMap R₀ (FractionRing R₀) r) = ψ r := fun r ↦
    IsLocalization.algEquivOfAlgEquiv_eq
      (MulEquivClass.map_nonZeroDivisors (AlgEquiv.refl : R₀ ≃ₐ[F] R₀)) r
  have hconj : PaperLib.DifferentialGalois.conjAlgEquiv (e.symm.restrictScalars k) D₁ =
      D₀.localization (nonZeroDivisors R₀) (FractionRing R₀) :=
    D₀.localization_unique (nonZeroDivisors R₀) (FractionRing R₀) fun r₀ ↦ by
      apply e.injective
      simpa [he_alg] using (hψ_diff r₀).symm
  refine ⟨e, fun x ↦ e.symm.injective ?_⟩
  simpa [PaperLib.DifferentialGalois.conjAlgEquiv_apply] using
    (congrArg (fun D : Derivation k (FractionRing R₀) (FractionRing R₀) ↦ D x) hconj).symm

/-- **Uniqueness of Picard--Vessiot field extensions**: in characteristic zero over an
algebraically closed constant field, any two Picard--Vessiot extensions `(E₁, D₁)`, `(E₂, D₂)`
of `(F, D_F)` for `A` admit a differential `F`-algebra isomorphism `E₁ ≃ₐ[F] E₂`. -/
theorem exists_isDifferentialAlgEquiv_of_isPicardVessiotExtension {E₁ E₂ ι : Type*}
    [Field E₁] [Field E₂] [Algebra k E₁] [Algebra k E₂] [Algebra F E₁] [Algebra F E₂]
    [IsScalarTower k F E₁] [IsScalarTower k F E₂] [Fintype ι] [DecidableEq ι]
    {D_F : Derivation k F F} [IsAlgClosed D_F.constantSubfield]
    {D₁ : Derivation k E₁ E₁} {D₂ : Derivation k E₂ E₂} {A : Matrix ι ι F}
    (hPV₁ : IsPicardVessiotExtension D_F D₁ A) (hPV₂ : IsPicardVessiotExtension D_F D₂ A) :
    ∃ e : E₁ ≃ₐ[F] E₂, IsDifferentialAlgEquiv D₁ D₂ e := by
  let σ : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  obtain ⟨m, hm⟩ :=
    exists_isMaximalDifferential_univSystemDerivation D_F (Matrix.reindex σ σ A)
  obtain ⟨_, hdom, Z₀, hPV₀⟩ := isPicardVessiotRing_quotient_of_isMaximalDifferential hm
  obtain ⟨e₁, he₁⟩ := exists_diffAlgEquiv_fractionRing_of_pvExtension hPV₀
    (isPicardVessiotExtension_reindex σ hPV₁)
  obtain ⟨e₂, he₂⟩ := exists_diffAlgEquiv_fractionRing_of_pvExtension hPV₀
    (isPicardVessiotExtension_reindex σ hPV₂)
  exact ⟨e₁.symm.trans e₂, he₁.symm.trans he₂⟩

end Uniqueness

section Witnesses

/-- `[Nontrivial]` positive witness for `Derivation.IsPicardVessiotExtension`: `(RatFunc ℚ, d/dX)`
is a Picard--Vessiot field extension of `(ℚ, 0)` for `Derivation.ratNilpotentMat`. -/
theorem isPicardVessiotExtension_ratFunc :
    IsPicardVessiotExtension (0 : Derivation ℚ ℚ ℚ)
      (Polynomial.derivative'.localization (nonZeroDivisors ℚ[X]) (RatFunc ℚ)) ratNilpotentMat :=
  isPicardVessiotRing_rat_polynomial.fractionRing (E := RatFunc ℚ)

/-- `[Nontrivial]` negative witness for `Derivation.IsPicardVessiotExtension`: `(RatFunc ℚ, d/dX)`
is not a Picard--Vessiot field extension of `(ℚ, 0)` for the `2 × 2` identity matrix `1`, because
`f' = f` admits no nonzero rational-function solution in `RatFunc ℚ`. -/
theorem not_isPicardVessiotExtension_ratFunc_one :
    ¬ IsPicardVessiotExtension (0 : Derivation ℚ ℚ ℚ)
      (Polynomial.derivative'.localization (nonZeroDivisors ℚ[X]) (RatFunc ℚ))
      (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  rintro ⟨Z, _, hZ, _, _⟩
  let D : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ) :=
    (Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X]).localization
      (nonZeroDivisors ℚ[X]) (RatFunc ℚ)
  let ιP : ℚ[X] →+* RatFunc ℚ := algebraMap ℚ[X] (RatFunc ℚ)
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℚ).map (algebraMap ℚ (RatFunc ℚ)) = 1 :=
    Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp
  have hZ_mat := isMatrixSolution_iff.mp (isFundamentalMatrix_iff.mp hZ)
  rw [h1, Matrix.one_mul] at hZ_mat
  have hzero (x : RatFunc ℚ) (hx : D x = x) : x = 0 := by
    obtain ⟨⟨p, s⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors ℚ[X]) x
    change x * ιP (s : ℚ[X]) = ιP p at hs
    have hs_ne : (s : ℚ[X]) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp s.2
    have hD := congrArg D hs
    rw [D.leibniz, hx, smul_eq_mul, smul_eq_mul,
      Polynomial.derivative'.localization_algebraMap (nonZeroDivisors ℚ[X]) (RatFunc ℚ),
      Polynomial.derivative'.localization_algebraMap (nonZeroDivisors ℚ[X]) (RatFunc ℚ),
      Polynomial.derivative'_apply, Polynomial.derivative'_apply] at hD
    have hmul := congrArg (· * ιP (s : ℚ[X])) hD
    have hcalc :
        (x * ιP (Polynomial.derivative (s : ℚ[X])) + ιP (s : ℚ[X]) * x) * ιP (s : ℚ[X]) =
          ιP (p * Polynomial.derivative (s : ℚ[X]) + (s : ℚ[X]) * p) := by
      calc (x * ιP (Polynomial.derivative (s : ℚ[X])) + ιP (s : ℚ[X]) * x) * ιP (s : ℚ[X])
          = (x * ιP (s : ℚ[X])) * ιP (Polynomial.derivative (s : ℚ[X])) +
              ιP (s : ℚ[X]) * (x * ιP (s : ℚ[X])) := by ring
        _ = ιP (p * Polynomial.derivative (s : ℚ[X]) + (s : ℚ[X]) * p) := by
              rw [hs, map_add, map_mul, map_mul]
    rw [hcalc, ← map_mul] at hmul
    have hp0 : p = 0 := by
      by_contra hp_ne
      have heq := eq_sub_of_add_eq' (IsFractionRing.injective ℚ[X] (RatFunc ℚ) hmul)
      have hlt₁ : (Polynomial.derivative p * ↑s).degree < ((s : ℚ[X]) * p).degree := by
        rw [Polynomial.degree_mul, Polynomial.degree_mul, add_comm ((s : ℚ[X])).degree p.degree]
        exact WithBot.add_lt_add_right (Polynomial.degree_ne_bot.mpr hs_ne)
          (Polynomial.degree_derivative_lt hp_ne)
      have hlt₂ : (p * Polynomial.derivative ↑s).degree < ((s : ℚ[X]) * p).degree := by
        rw [Polynomial.degree_mul, Polynomial.degree_mul, add_comm ((s : ℚ[X])).degree p.degree]
        exact WithBot.add_lt_add_left (Polynomial.degree_ne_bot.mpr hp_ne)
          (Polynomial.degree_derivative_lt hs_ne)
      exact lt_irrefl _ (heq ▸ (Polynomial.degree_sub_le _ _).trans_lt (max_lt hlt₁ hlt₂))
    rw [hp0, map_zero] at hs
    exact (mul_eq_zero.mp hs).resolve_right
      ((map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).mpr hs_ne)
  have hZ0 : (Z : Matrix (Fin 2) (Fin 2) (RatFunc ℚ)) = 0 := Matrix.ext fun i j ↦ hzero _ <|
    congrFun (congrFun hZ_mat i) j
  exact not_isUnit_zero (hZ0 ▸ Z.isUnit)

end Witnesses

end Derivation
