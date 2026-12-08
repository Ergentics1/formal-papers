module

public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import PaperLib.AlgebraicTopology.RationalHomotopy.Halperin.Kunneth
public import PaperLib.AlgebraicTopology.RationalHomotopy.SphereProjective

public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import TauCeti.LinearAlgebra.SignedSymmetricAlgebra.SymmetricExterior

/-!
# Odd-Sphere, Exterior, and Pure-Even Sullivan Algebras

This module computes the cohomology Hilbert–Poincaré polynomials of odd-sphere and finite exterior
Sullivan differential graded algebras over a field `K` with `Invertible (2 : K)`, and establishes
the weighted degree-preserving polynomial identification
`MvPolynomial (Fin p) K ≃ₐ[K] SignedSym (pureEvenGrading K a)` for purely even-degree generators.

## Main declarations

* `TauCeti.cohomologyGradingZeroLinearEquiv`: identification of the cohomology grading of a
  zero-differential graded algebra with its underlying grading.
* `TauCeti.cohomologyGrading_oddSphere_eq_bot_of_neg`,
  `TauCeti.hasFiniteGradedDim_cohomology_oddSphere`,
  `TauCeti.hilbertPoincarePoly_cohomology_oddSphere`,
  `TauCeti.gradedEulerChar_cohomology_oddSphere`: cohomology Hilbert–Poincaré polynomial
  `1 + X ^ (2 * m + 1)` and vanishing Euler characteristic of `SignedSym.isDGAlgebra_oddSphere`.
* `TauCeti.pureExtGrading`, `TauCeti.pureExtGrading_piece_eq_bot_of_nonpos`,
  `TauCeti.cohomologyGrading_pureExt_eq_bot_of_neg`,
  `TauCeti.nontrivial_cohomology_pureExt_zero`,
  `TauCeti.hasFiniteGradedDim_cohomology_pureExt`,
  `TauCeti.hilbertPoincarePoly_cohomology_pureExt`: cohomology Hilbert–Poincaré polynomial
  `∏ l, (1 + X ^ (2 * c l + 1))` of a finite exterior Sullivan DGA.
* `TauCeti.pureEvenGrading`, `TauCeti.pureRelGrading`, `TauCeti.pureEvenPolyEquiv`,
  `TauCeti.pureEvenPolyEquiv_X`, `TauCeti.pureEvenPolyEquiv_mem_signedSymPiece_iff`:
  polynomial-algebra identification `MvPolynomial (Fin p) K ≃ₐ[K] SignedSym (pureEvenGrading K a)`
  preserving weighted even degrees.
-/

open scoped DirectSum TensorProduct

@[expose] public section

namespace TauCeti

/-! ### Odd spheres and pure exterior Sullivan DGAs -/

section OddSphereAndExterior

/-- For the zero differential on a `ℤ`-graded algebra `𝒜`, each cohomology piece is linearly
isomorphic to `𝒜 p`. -/
noncomputable def cohomologyGradingZeroLinearEquiv {K A : Type*} [CommRing K] [Ring A]
    [Algebra K A] (𝒜 : ℤ → Submodule K A) [GradedAlgebra 𝒜] (p : ℤ) :
    (isDGAlgebra_zero 𝒜).cohomologyGrading p ≃ₗ[K] 𝒜 p :=
  (LinearEquiv.ofEq _ _ (map_algEquivCohomologyOfZero_eq_cohomologyGrading 𝒜 p).symm).trans
    ((algEquivCohomologyOfZero 𝒜).toLinearEquiv.submoduleMap (𝒜 p)).symm

private theorem eq_bot_of_subsingleton_piece {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    (𝒜 : ℤ → Submodule K A) {p : ℤ} (h : Subsingleton (𝒜 p)) : 𝒜 p = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  exact congrArg Subtype.val (h.elim ⟨x, hx⟩ 0)

private theorem oddSphere_signedSym_span {K : Type*} [CommRing K] [Invertible (2 : K)] (m : ℕ)
    (x : SignedSym (SignedSym.oddSphereGrading K m)) :
    ∃ a b : K, x = a • (1 : SignedSym (SignedSym.oddSphereGrading K m)) +
      b • SignedSym.oddSphereGenerator K m := by
  let G := SignedSym.oddSphereGrading K m
  let u := SignedSym.oddSphereGenerator K m
  have hu2 : u * u = 0 := by
    simpa [pow_two] using SignedSym.oddSphereGenerator_sq_eq_zero (R := K) m
  let S : Subalgebra K (SignedSym G) :=
    { carrier := {y | ∃ a b : K, y = a • (1 : SignedSym G) + b • u}
      mul_mem' := by
        rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
        refine ⟨a * c, a * d + b * c, ?_⟩
        simp only [add_mul, mul_add, smul_mul_smul_comm, mul_one, one_mul, hu2, smul_zero, add_zero]
        rw [add_smul, add_assoc, add_comm ((b * c) • u)]
      one_mem' := ⟨1, 0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
        exact ⟨a + c, b + d, by rw [add_smul, add_smul]; abel⟩
      zero_mem' := ⟨0, 0, by simp⟩
      algebraMap_mem' := fun r ↦ ⟨r, 0, by simp [Algebra.algebraMap_eq_smul_one]⟩ }
  have hmem : ∀ v : Unit →₀ K, SignedSym.generator G v ∈ S := fun v ↦
    ⟨0, v (), by
      have hv : v = v () • Finsupp.single () (1 : K) := by
        ext; simp [Finsupp.smul_single]
      rw [zero_smul, zero_add]
      conv_lhs => rw [hv]
      rw [map_smul]; rfl⟩
  let f : (Unit →₀ K) →ₗ[K] S :=
    (SignedSym.generator G).codRestrict S.toSubmodule hmem
  have hf_val : ∀ v : Unit →₀ K, (f v : SignedSym G) = SignedSym.generator G v := fun _ ↦ rfl
  let φ : SignedSym G →ₐ[K] S := SignedSym.lift G f fun p q v w hv hw ↦ by
    apply Subtype.ext
    simpa only [Subalgebra.coe_mul, Units.smul_def, AddSubgroupClass.coe_zsmul, hf_val] using
      SignedSym.generator_mul_generator G hv hw
  have hcomp : S.val.comp φ = AlgHom.id K (SignedSym G) := by
    apply SignedSym.hom_ext
    intro v
    simp only [AlgHom.comp_apply, AlgHom.id_apply, φ, SignedSym.lift_generator]
    exact hf_val v
  have hx : x = (φ x : SignedSym G) := by
    simpa using (AlgHom.congr_fun hcomp x).symm
  rw [hx]
  exact (φ x).2

private theorem oddSphereGenerator_ne_zero {K : Type*} [Field K] (m : ℕ) :
    SignedSym.oddSphereGenerator K m ≠ 0 := by
  intro h0
  apply SignedSym.oddSphereGenerator_cohomology_ne_zero (R := K) m
  have : (⟨SignedSym.oddSphereGenerator K m,
      (SignedSym.isDGAlgebra_oddSphere m).mem_cycles.mpr rfl⟩ :
      (SignedSym.isDGAlgebra_oddSphere (R := K) m).cycles) = 0 := Subtype.ext h0
  rw [this, map_zero]

private theorem signedSymPiece_oddSphere_eq_bot {K : Type*} [Field K] [Invertible (2 : K)]
    (m : ℕ) {p : ℤ} (hp0 : p ≠ 0) (hp1 : p ≠ 2 * (m : ℤ) + 1) :
    signedSymPiece (SignedSym.oddSphereGrading K m) p = ⊥ := by
  let G := SignedSym.oddSphereGrading K m
  rw [Submodule.eq_bot_iff]
  intro x hx
  obtain ⟨a, b, hab⟩ := oddSphere_signedSym_span m x
  have h0 : a • (1 : SignedSym G) ∈ signedSymPiece G 0 :=
    Submodule.smul_mem _ _ (SetLike.one_mem_graded _)
  have h1 : b • SignedSym.oddSphereGenerator K m ∈
      signedSymPiece G (2 * (m : ℤ) + 1) :=
    Submodule.smul_mem _ _ (SignedSym.oddSphereGenerator_mem_signedSymPiece m)
  have hdec := congrArg (fun z ↦ (DirectSum.decompose (signedSymPiece G) z p :
    SignedSym G)) hab
  rw [DirectSum.decompose_of_mem_same _ hx, DirectSum.decompose_add, DirectSum.add_apply,
    Submodule.coe_add, DirectSum.decompose_of_mem_ne _ h0 hp0.symm,
    DirectSum.decompose_of_mem_ne _ h1 hp1.symm] at hdec
  simpa using hdec

private theorem finrank_signedSymPiece_oddSphere_zero {K : Type*} [Field K] (m : ℕ) :
    Module.finrank K (signedSymPiece (SignedSym.oddSphereGrading K m) 0) = 1 := by
  let G := SignedSym.oddSphereGrading K m
  have hpos : ∀ p ≤ 0, G.piece p = ⊥ := fun p hp ↦
    SignedSym.oddSphereGrading_piece_eq_bot_of_nonpos m hp
  have hspan : signedSymPiece G 0 = Submodule.span K {(1 : SignedSym G)} := by
    rw [SignedSym.signedSymPiece_zero_eq_one hpos, Submodule.one_eq_span]
  rw [hspan]
  exact finrank_span_singleton (one_ne_zero : (1 : SignedSym G) ≠ 0)

private theorem finrank_signedSymPiece_oddSphere_top {K : Type*} [Field K] [Invertible (2 : K)]
    (m : ℕ) :
    Module.finrank K
      (signedSymPiece (SignedSym.oddSphereGrading K m) (2 * (m : ℤ) + 1)) = 1 := by
  let G := SignedSym.oddSphereGrading K m
  let u := SignedSym.oddSphereGenerator K m
  have hspan : signedSymPiece G (2 * (m : ℤ) + 1) = Submodule.span K {u} := by
    refine le_antisymm ?_ ?_
    · intro x hx
      obtain ⟨a, b, hab⟩ := oddSphere_signedSym_span m x
      have h0 : a • (1 : SignedSym G) ∈ signedSymPiece G 0 :=
        Submodule.smul_mem _ _ (SetLike.one_mem_graded _)
      have h1 : b • u ∈ signedSymPiece G (2 * (m : ℤ) + 1) :=
        Submodule.smul_mem _ _ (SignedSym.oddSphereGenerator_mem_signedSymPiece m)
      have hdec := congrArg (fun z ↦ (DirectSum.decompose (signedSymPiece G) z 0 :
        SignedSym G)) hab
      have hne : (2 * (m : ℤ) + 1) ≠ 0 := by omega
      rw [DirectSum.decompose_of_mem_ne _ hx hne, DirectSum.decompose_add, DirectSum.add_apply,
        Submodule.coe_add, DirectSum.decompose_of_mem_same _ h0,
        DirectSum.decompose_of_mem_ne _ h1 hne] at hdec
      simp only [add_zero] at hdec
      rw [hab, ← hdec, zero_add]
      exact Submodule.smul_mem _ b (Submodule.subset_span rfl)
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact SignedSym.oddSphereGenerator_mem_signedSymPiece m
  rw [hspan]
  exact finrank_span_singleton (oddSphereGenerator_ne_zero m)

/-- Negative-degree cohomology of the odd-sphere Sullivan DGA vanishes. -/
theorem cohomologyGrading_oddSphere_eq_bot_of_neg {K : Type*} [Field K] [Invertible (2 : K)]
    (m : ℕ) {p : ℤ} (hp : p < 0) :
    (SignedSym.isDGAlgebra_oddSphere (R := K) m).cohomologyGrading p = ⊥ := by
  have hpiece : signedSymPiece (SignedSym.oddSphereGrading K m) p = ⊥ :=
    signedSymPiece_oddSphere_eq_bot m (by omega) (by omega)
  have hsub : Subsingleton (signedSymPiece (SignedSym.oddSphereGrading K m) p) := by
    rw [hpiece]; infer_instance
  exact eq_bot_of_subsingleton_piece _
    ((cohomologyGradingZeroLinearEquiv _ p).toEquiv.subsingleton)

/-- The cohomology of the odd-sphere Sullivan DGA `SignedSym.isDGAlgebra_oddSphere` has finite
graded dimension over any field `K` with `Invertible (2 : K)`. -/
theorem hasFiniteGradedDim_cohomology_oddSphere {K : Type*} [Field K] [Invertible (2 : K)]
    (m : ℕ) :
    HasFiniteGradedDim K
      (fun n : ℕ ↦ (SignedSym.isDGAlgebra_oddSphere (R := K) m).cohomologyGrading (n : ℤ)) := by
  have hfin : ∀ n : ℕ,
      Module.Finite K ((SignedSym.isDGAlgebra_oddSphere (R := K) m).cohomologyGrading (n : ℤ)) :=
    fun n ↦ by
      have hpieceFin : Module.Finite K
          (signedSymPiece (SignedSym.oddSphereGrading K m) (n : ℤ)) := by
        by_cases h0 : n = 0
        · subst h0
          have hpos : ∀ p ≤ 0, (SignedSym.oddSphereGrading K m).piece p = ⊥ := fun p hp ↦
            SignedSym.oddSphereGrading_piece_eq_bot_of_nonpos m hp
          have h1 : signedSymPiece (SignedSym.oddSphereGrading K m) 0 =
              Submodule.span K {(1 : SignedSym (SignedSym.oddSphereGrading K m))} := by
            rw [SignedSym.signedSymPiece_zero_eq_one hpos, Submodule.one_eq_span]
          rw [Nat.cast_zero, h1]
          exact Module.Finite.span_singleton K _
        · by_cases h1 : n = 2 * m + 1
          · subst h1
            have hfin1 : Module.finrank K
                (signedSymPiece (SignedSym.oddSphereGrading K m) ((2 * m + 1 : ℕ) : ℤ)) =
                1 := by
              simpa [Nat.cast_add, Nat.cast_mul] using
                finrank_signedSymPiece_oddSphere_top (K := K) m
            exact Module.finite_of_finrank_pos (by omega)
          · have hbot : signedSymPiece (SignedSym.oddSphereGrading K m) (n : ℤ) = ⊥ :=
              signedSymPiece_oddSphere_eq_bot m (by omega) (by omega)
            rw [hbot]; infer_instance
      exact Module.Finite.equiv (cohomologyGradingZeroLinearEquiv _ (n : ℤ)).symm
  refine HasFiniteGradedDim.of_gt_subsingleton (N := 2 * m + 1) fun n hn ↦ ?_
  have hbot : signedSymPiece (SignedSym.oddSphereGrading K m) (n : ℤ) = ⊥ :=
    signedSymPiece_oddSphere_eq_bot m (by omega) (by omega)
  have : Subsingleton (signedSymPiece (SignedSym.oddSphereGrading K m) (n : ℤ)) := by
    rw [hbot]; infer_instance
  exact (cohomologyGradingZeroLinearEquiv _ (n : ℤ)).toEquiv.subsingleton

/-- The Hilbert–Poincaré polynomial of the cohomology of the odd-sphere Sullivan DGA
`SignedSym.isDGAlgebra_oddSphere` equals `1 + X ^ (2 * m + 1)`. -/
theorem hilbertPoincarePoly_cohomology_oddSphere {K : Type*} [Field K] [Invertible (2 : K)]
    (m : ℕ) :
    hilbertPoincarePoly K
      (fun n : ℕ ↦ (SignedSym.isDGAlgebra_oddSphere (R := K) m).cohomologyGrading (n : ℤ)) =
      1 + Polynomial.X ^ (2 * m + 1) := by
  have hfin := hasFiniteGradedDim_cohomology_oddSphere (K := K) m
  ext n
  rw [coeff_hilbertPoincarePoly hfin n,
    (cohomologyGradingZeroLinearEquiv _ (n : ℤ)).finrank_eq,
    Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X_pow]
  by_cases h0 : n = 0
  · subst h0
    rw [Nat.cast_zero, finrank_signedSymPiece_oddSphere_zero (K := K) m]
    simp
  · by_cases h1 : n = 2 * m + 1
    · subst h1
      have htop : Module.finrank K
          (signedSymPiece (SignedSym.oddSphereGrading K m) ((2 * m + 1 : ℕ) : ℤ)) = 1 := by
        simpa [Nat.cast_add, Nat.cast_mul] using finrank_signedSymPiece_oddSphere_top (K := K) m
      rw [htop]
      simp
    · have hbot : signedSymPiece (SignedSym.oddSphereGrading K m) (n : ℤ) = ⊥ :=
        signedSymPiece_oddSphere_eq_bot m (by omega) (by omega)
      rw [hbot, finrank_bot]
      simp [h0, h1]

/-- The graded Euler characteristic of the cohomology of `SignedSym.isDGAlgebra_oddSphere` is
`0`. -/
theorem gradedEulerChar_cohomology_oddSphere {K : Type*} [Field K] [Invertible (2 : K)] (m : ℕ) :
    gradedEulerChar K
      (fun n : ℕ ↦ (SignedSym.isDGAlgebra_oddSphere (R := K) m).cohomologyGrading (n : ℤ)) = 0 := by
  rw [gradedEulerChar_def, hilbertPoincarePoly_cohomology_oddSphere, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X,
    Odd.neg_one_pow ⟨m, rfl⟩]
  ring

variable (K : Type*) [CommRing K] in
/-- Internal grading on `Fin k →₀ K` placing generator `l` in odd degree `2 * c l + 1`. -/
noncomputable def pureExtGrading {k : ℕ} (c : Fin k → ℕ) :
    InternalGrading K (Fin k →₀ K) ℤ :=
  InternalGrading.finsupp K (fun l : Fin k ↦ 2 * (c l : ℤ) + 1)

/-- `pureExtGrading K c` is concentrated in strictly positive degrees. -/
theorem pureExtGrading_piece_eq_bot_of_nonpos {K : Type*} [CommRing K] {k : ℕ} (c : Fin k → ℕ)
    {p : ℤ} (hp : p ≤ 0) : (pureExtGrading K c).piece p = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  ext l
  by_contra hl
  have hdeg := (InternalGrading.mem_finsupp_piece_iff.1 hv) l hl
  omega

/-- Negative-degree cohomology of a pure exterior Sullivan DGA vanishes. -/
theorem cohomologyGrading_pureExt_eq_bot_of_neg {K : Type*} [CommRing K] {k : ℕ} (c : Fin k → ℕ)
    {p : ℤ} (hp : p < 0) :
    (isDGAlgebra_zero (signedSymPiece (pureExtGrading K c))).cohomologyGrading p = ⊥ := by
  have hpiece : signedSymPiece (pureExtGrading K c) p = ⊥ :=
    SignedSym.signedSymPiece_eq_bot_of_neg
      (fun q hq ↦ pureExtGrading_piece_eq_bot_of_nonpos c hq) hp
  have hsub : Subsingleton (signedSymPiece (pureExtGrading K c) p) := by
    rw [hpiece]; infer_instance
  exact eq_bot_of_subsingleton_piece _
    ((cohomologyGradingZeroLinearEquiv _ p).toEquiv.subsingleton)

/-- Degree-zero cohomology of a pure exterior Sullivan DGA over a nontrivial ring is nontrivial. -/
theorem nontrivial_cohomology_pureExt_zero {K : Type*} [CommRing K] [Nontrivial K] {k : ℕ}
    (c : Fin k → ℕ) :
    Nontrivial
      ((isDGAlgebra_zero (signedSymPiece (pureExtGrading K c))).cohomologyGrading 0) := by
  let e := cohomologyGradingZeroLinearEquiv (signedSymPiece (pureExtGrading K c)) 0
  have h1 : (⟨1, SetLike.one_mem_graded _⟩ :
      signedSymPiece (pureExtGrading K c) 0) ≠ 0 := by
    intro h
    exact one_ne_zero (congrArg Subtype.val h)
  exact ⟨⟨e.symm ⟨1, SetLike.one_mem_graded _⟩, 0,
    fun h ↦ h1 (e.symm.injective (h.trans (map_zero e.symm).symm))⟩⟩

private noncomputable def finSuccFinsuppEquiv (K : Type*) [CommRing K] (k : ℕ) :
    (Fin (k + 1) →₀ K) ≃ₗ[K] (Fin k →₀ K) × (Unit →₀ K) where
  toFun v :=
    (Finsupp.equivFunOnFinite.symm (fun j : Fin k ↦ v j.castSucc),
     Finsupp.single () (v (Fin.last k)))
  invFun p :=
    Finsupp.equivFunOnFinite.symm (Fin.lastCases (p.2 ()) (fun j : Fin k ↦ p.1 j))
  map_add' u v := by
    ext j
    · simp
    · simp [Finsupp.single_add]
  map_smul' r v := by
    ext j
    · simp
    · simp [Finsupp.smul_single]
  left_inv v := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j; simp
  right_inv p := by
    ext j
    · simp
    · simp

private theorem isHomogeneous_finSuccFinsuppEquiv {K : Type*} [CommRing K] {k : ℕ}
    (c : Fin (k + 1) → ℕ) :
    LinearMap.IsHomogeneous (finSuccFinsuppEquiv K k).toLinearMap
      (pureExtGrading K c).piece
      ((pureExtGrading K (fun j ↦ c j.castSucc)).prod
        (SignedSym.oddSphereGrading K (c (Fin.last k)))).piece 0 := by
  refine LinearMap.isHomogeneous_def.2 fun p v hv ↦ ?_
  rw [add_zero, InternalGrading.prod_piece, Submodule.mem_prod]
  have hmem := InternalGrading.mem_finsupp_piece_iff.1 hv
  constructor
  · unfold pureExtGrading
    rw [InternalGrading.mem_finsupp_piece_iff]
    intro j hj
    exact hmem j.castSucc (by simpa [finSuccFinsuppEquiv] using hj)
  · unfold SignedSym.oddSphereGrading
    rw [InternalGrading.mem_finsupp_piece_iff]
    intro u hu
    exact hmem (Fin.last k) (by simpa [finSuccFinsuppEquiv] using hu)

private theorem prodDifferential_zero_zero {K V W : Type*} [CommRing K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (G : InternalGrading K V ℤ) (H : InternalGrading K W ℤ) :
    SignedSym.prodDifferential G H 0 0 = 0 := by
  ext a
  simp only [SignedSym.prodDifferential_apply, LinearMap.zero_apply]
  suffices h : (dgTensorDifferential (signedSymPiece G) (signedSymPiece H) 0 0).comp
      (GradedTensorProduct.of K (signedSymPiece G) (signedSymPiece H)).toLinearMap = 0 by
    have hu := LinearMap.congr_fun h
      ((GradedTensorProduct.of K (signedSymPiece G) (signedSymPiece H)).symm
        (SignedSym.ofProd G H a))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      LinearMap.zero_apply] at hu
    rw [hu, map_zero]
  apply TensorProduct.ext'
  intro x y
  induction x using DirectSum.Decomposition.inductionOn (signedSymPiece G) with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ =>
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.zero_apply] at hx₁ hx₂ ⊢
    rw [TensorProduct.add_tmul, map_add, map_add, hx₁, hx₂, add_zero]
  | homogeneous x =>
    change dgTensorDifferential (signedSymPiece G) (signedSymPiece H) 0 0
      ((x : SignedSym G) ᵍ⊗ₜ[K] y) = 0
    rw [dgTensorDifferential_tmul_of_mem x.2]
    simp

private noncomputable def pureExtSuccDGAlgHom {K : Type*} [CommRing K] {k : ℕ}
    (c : Fin (k + 1) → ℕ) :
    DGAlgHom (isDGAlgebra_zero (signedSymPiece (pureExtGrading K c)))
      (SignedSym.isDGAlgebra_prodDifferential
        (isDGAlgebra_zero (signedSymPiece (pureExtGrading K (fun j ↦ c j.castSucc))))
        (SignedSym.isDGAlgebra_oddSphere (R := K) (c (Fin.last k)))) where
  toGradedAlgHom := SignedSym.gradedMap (pureExtGrading K c)
    ((pureExtGrading K (fun j ↦ c j.castSucc)).prod
      (SignedSym.oddSphereGrading K (c (Fin.last k))))
    (finSuccFinsuppEquiv K k).toLinearMap (isHomogeneous_finSuccFinsuppEquiv c)
  map_d' a := by simp [prodDifferential_zero_zero]

private noncomputable def pureExtSuccDGAlgHomInv {K : Type*} [CommRing K] {k : ℕ}
    (c : Fin (k + 1) → ℕ) :
    DGAlgHom
      (SignedSym.isDGAlgebra_prodDifferential
        (isDGAlgebra_zero (signedSymPiece (pureExtGrading K (fun j ↦ c j.castSucc))))
        (SignedSym.isDGAlgebra_oddSphere (R := K) (c (Fin.last k))))
      (isDGAlgebra_zero (signedSymPiece (pureExtGrading K c))) where
  toGradedAlgHom := SignedSym.gradedMap
    ((pureExtGrading K (fun j ↦ c j.castSucc)).prod
      (SignedSym.oddSphereGrading K (c (Fin.last k))))
    (pureExtGrading K c)
    (finSuccFinsuppEquiv K k).symm.toLinearMap
    (isHomogeneous_finSuccFinsuppEquiv c).linearEquiv_symm
  map_d' a := by simp [prodDifferential_zero_zero]

private theorem pureExtSuccDGAlgHom_comp_inv {K : Type*} [CommRing K] {k : ℕ}
    (c : Fin (k + 1) → ℕ) :
    (pureExtSuccDGAlgHom (K := K) c).comp (pureExtSuccDGAlgHomInv (K := K) c) = DGAlgHom.id _ := by
  apply DGAlgHom.ext
  have h : ((pureExtSuccDGAlgHom (K := K) c).toAlgHom.comp
      (pureExtSuccDGAlgHomInv (K := K) c).toAlgHom) = AlgHom.id K _ := by
    apply SignedSym.hom_ext
    intro v
    simp [pureExtSuccDGAlgHom, pureExtSuccDGAlgHomInv]
  intro a
  simpa [DGAlgHom.comp_apply, DGAlgHom.id_apply] using AlgHom.congr_fun h a

private theorem pureExtSuccDGAlgHomInv_comp {K : Type*} [CommRing K] {k : ℕ}
    (c : Fin (k + 1) → ℕ) :
    (pureExtSuccDGAlgHomInv (K := K) c).comp (pureExtSuccDGAlgHom (K := K) c) = DGAlgHom.id _ := by
  apply DGAlgHom.ext
  have h : ((pureExtSuccDGAlgHomInv (K := K) c).toAlgHom.comp
      (pureExtSuccDGAlgHom (K := K) c).toAlgHom) = AlgHom.id K _ := by
    apply SignedSym.hom_ext
    intro v
    simp [pureExtSuccDGAlgHom, pureExtSuccDGAlgHomInv]
  intro a
  simpa [DGAlgHom.comp_apply, DGAlgHom.id_apply] using AlgHom.congr_fun h a

private theorem pureExt_zero_signedSym_eq_span {K : Type*} [Field K] (c : Fin 0 → ℕ)
    (x : SignedSym (pureExtGrading K c)) :
    x ∈ Submodule.span K {(1 : SignedSym (pureExtGrading K c))} := by
  let G := pureExtGrading K c
  have h1 : ∀ a : SignedSym G, a = algebraMap K (SignedSym G) (SignedSym.augmentation G a) := by
    have hcomp : (Algebra.ofId K (SignedSym G)).comp (SignedSym.augmentation G) =
        AlgHom.id K (SignedSym G) := by
      apply SignedSym.hom_ext
      intro v
      have hv : v = 0 := Subsingleton.elim v 0
      subst hv
      simp
    intro a
    exact (AlgHom.congr_fun hcomp a).symm
  rw [h1 x, Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

private theorem hasFiniteGradedDim_and_hilbertPoincarePoly_pureExt {K : Type*} [Field K]
    [Invertible (2 : K)] :
    ∀ {k : ℕ} (c : Fin k → ℕ),
      HasFiniteGradedDim K (fun n : ℕ ↦
        (isDGAlgebra_zero (signedSymPiece (pureExtGrading K c))).cohomologyGrading
          (n : ℤ)) ∧
      hilbertPoincarePoly K (fun n : ℕ ↦
        (isDGAlgebra_zero (signedSymPiece (pureExtGrading K c))).cohomologyGrading
          (n : ℤ)) =
        ∏ l : Fin k, (1 + Polynomial.X ^ (2 * c l + 1)) := by
  intro k
  induction k with
  | zero =>
    intro c
    have hbot : ∀ n : ℕ, 0 < n →
        signedSymPiece (pureExtGrading K c) (n : ℤ) = ⊥ := fun n hn ↦ by
      rw [Submodule.eq_bot_iff]
      intro x hx
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 (pureExt_zero_signedSym_eq_span c x)
      have h0 : r • (1 : SignedSym (pureExtGrading K c)) ∈
          signedSymPiece (pureExtGrading K c) 0 :=
        Submodule.smul_mem _ _ (SetLike.one_mem_graded _)
      have hne : (0 : ℤ) ≠ (n : ℤ) := by omega
      have hdec : (DirectSum.decompose (signedSymPiece (pureExtGrading K c))
          (r • (1 : SignedSym (pureExtGrading K c))) (n : ℤ) :
          SignedSym (pureExtGrading K c)) = 0 := by
        rw [DirectSum.decompose_of_mem_ne _ h0 hne]
      rw [DirectSum.decompose_of_mem_same _ hx] at hdec
      exact hdec
    have hfin : HasFiniteGradedDim K (fun n : ℕ ↦
        (isDGAlgebra_zero (signedSymPiece (pureExtGrading K c))).cohomologyGrading
          (n : ℤ)) := by
      have hmf : ∀ n : ℕ, Module.Finite K
          ((isDGAlgebra_zero (signedSymPiece (pureExtGrading K c))).cohomologyGrading
            (n : ℤ)) := fun n ↦ by
        have hpieceFin : Module.Finite K (signedSymPiece (pureExtGrading K c) (n : ℤ)) := by
          rcases n with _ | n
          · rw [Nat.cast_zero, SignedSym.signedSymPiece_zero_eq_one
              (fun q hq ↦ pureExtGrading_piece_eq_bot_of_nonpos c hq), Submodule.one_eq_span]
            exact Module.Finite.span_singleton K _
          · rw [hbot (n + 1) (Nat.succ_pos n)]; infer_instance
        exact Module.Finite.equiv (cohomologyGradingZeroLinearEquiv _ (n : ℤ)).symm
      refine HasFiniteGradedDim.of_gt_subsingleton (N := 0) fun n hn ↦ ?_
      have : Subsingleton (signedSymPiece (pureExtGrading K c) (n : ℤ)) := by
        rw [hbot n hn]; infer_instance
      exact (cohomologyGradingZeroLinearEquiv _ (n : ℤ)).toEquiv.subsingleton
    refine ⟨hfin, ?_⟩
    rw [Fin.prod_univ_zero]
    ext n
    rw [coeff_hilbertPoincarePoly hfin n,
      (cohomologyGradingZeroLinearEquiv _ (n : ℤ)).finrank_eq, Polynomial.coeff_one]
    rcases n with _ | n
    · rw [Nat.cast_zero, SignedSym.signedSymPiece_zero_eq_one
        (fun q hq ↦ pureExtGrading_piece_eq_bot_of_nonpos c hq), Submodule.one_eq_span,
        finrank_span_singleton (one_ne_zero : (1 : SignedSym _) ≠ 0)]
      simp
    · rw [hbot (n + 1) (Nat.succ_pos n), finrank_bot]
      simp
  | succ k ih =>
    intro c
    let c' : Fin k → ℕ := fun j ↦ c j.castSucc
    have hfin' := (ih c').1
    have hpoly' := (ih c').2
    have hV := isDGAlgebra_zero (signedSymPiece (pureExtGrading K c'))
    have hW := SignedSym.isDGAlgebra_oddSphere (R := K) (c (Fin.last k))
    have hVneg : ∀ p : ℤ, p < 0 → hV.cohomologyGrading p = ⊥ :=
      fun _ hp ↦ cohomologyGrading_pureExt_eq_bot_of_neg (K := K) c' hp
    have hWneg : ∀ q : ℤ, q < 0 → hW.cohomologyGrading q = ⊥ :=
      fun _ hq ↦ cohomologyGrading_oddSphere_eq_bot_of_neg (K := K) (c (Fin.last k)) hq
    have hWfin := hasFiniteGradedDim_cohomology_oddSphere (K := K) (c (Fin.last k))
    have heq : ∀ n : ℕ,
        (isDGAlgebra_zero (signedSymPiece (pureExtGrading K c))).cohomologyGrading
          (n : ℤ) ≃ₗ[K]
        (SignedSym.isDGAlgebra_prodDifferential hV hW).cohomologyGrading (n : ℤ) := fun n ↦
      cohomologyGradingLinearEquivOfDGAlgEquiv
        (pureExtSuccDGAlgHom c) (pureExtSuccDGAlgHomInv c)
        (pureExtSuccDGAlgHom_comp_inv c) (pureExtSuccDGAlgHomInv_comp c) (n : ℤ)
    have hfinProd := hasFiniteGradedDim_cohomology_prodDifferential hV hW hVneg hWneg hfin' hWfin
    have hfin : HasFiniteGradedDim K (fun n : ℕ ↦
        (isDGAlgebra_zero (signedSymPiece (pureExtGrading K c))).cohomologyGrading
          (n : ℤ)) := (HasFiniteGradedDim.congr heq).mpr hfinProd
    refine ⟨hfin, ?_⟩
    rw [hilbertPoincarePoly_congr_equiv heq,
      hilbertPoincarePoly_cohomology_prodDifferential hV hW hVneg hWneg hfin' hWfin,
      hpoly', hilbertPoincarePoly_cohomology_oddSphere, Fin.prod_univ_castSucc]

/-- Every pure exterior Sullivan DGA on finitely many odd generators has finite graded cohomology
dimension over a field `K` with `Invertible (2 : K)`. -/
theorem hasFiniteGradedDim_cohomology_pureExt {K : Type*} [Field K] [Invertible (2 : K)]
    {k : ℕ} (c : Fin k → ℕ) :
    HasFiniteGradedDim K (fun n : ℕ ↦
      (isDGAlgebra_zero (signedSymPiece (pureExtGrading K c))).cohomologyGrading
        (n : ℤ)) :=
  (hasFiniteGradedDim_and_hilbertPoincarePoly_pureExt (K := K) c).1

/-- The Hilbert–Poincaré polynomial of the cohomology of a pure exterior Sullivan DGA on `k` odd
generators of degrees `2 * c l + 1` equals `∏ l, (1 + X ^ (2 * c l + 1))`. -/
theorem hilbertPoincarePoly_cohomology_pureExt {K : Type*} [Field K] [Invertible (2 : K)]
    {k : ℕ} (c : Fin k → ℕ) :
    hilbertPoincarePoly K (fun n : ℕ ↦
      (isDGAlgebra_zero (signedSymPiece (pureExtGrading K c))).cohomologyGrading
        (n : ℤ)) =
      ∏ l : Fin k, (1 + Polynomial.X ^ (2 * c l + 1)) :=
  (hasFiniteGradedDim_and_hilbertPoincarePoly_pureExt (K := K) c).2

end OddSphereAndExterior

/-! ### Even polynomial algebras -/

section PureEvenPolynomial

variable (K : Type*) [CommRing K] in
/-- Internal grading on `Fin p →₀ K` placing even generator `i` in degree `2 * a i`. -/
noncomputable def pureEvenGrading {p : ℕ} (a : Fin p → ℕ) :
    InternalGrading K (Fin p →₀ K) ℤ :=
  InternalGrading.finsupp K (fun i : Fin p ↦ 2 * (a i : ℤ))

variable (K : Type*) [CommRing K] in
/-- Internal grading on `Fin r →₀ K` placing odd relation generator `j` in degree `2 * b j - 1`. -/
noncomputable def pureRelGrading {r : ℕ} (b : Fin r → ℕ) :
    InternalGrading K (Fin r →₀ K) ℤ :=
  InternalGrading.finsupp K (fun j : Fin r ↦ 2 * (b j : ℤ) - 1)

/-- `pureEvenGrading K a` vanishes in all odd degrees. -/
theorem pureEvenGrading_piece_uzpow_neg_one_eq_bot {K : Type*} [CommRing K] {p : ℕ}
    (a : Fin p → ℕ) (q : ℤ) (hq : (-1 : ℤˣ) ^ q = -1) :
    (pureEvenGrading K a).piece q = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  ext i
  by_contra hi
  have hdeg := (InternalGrading.mem_finsupp_piece_iff.1 hv) i hi
  rw [← hdeg, ← Int.negOnePow_def, Int.negOnePow_two_mul] at hq
  exact absurd hq (by decide)

variable (K : Type*) [CommRing K] in
/-- Canonical algebra isomorphism identifying `MvPolynomial (Fin p) K` with the evenly graded
signed symmetric algebra `SignedSym (pureEvenGrading K a)`. -/
noncomputable def pureEvenPolyEquiv {p : ℕ} (a : Fin p → ℕ) :
    MvPolynomial (Fin p) K ≃ₐ[K] SignedSym (pureEvenGrading K a) :=
  (SymmetricAlgebra.equivMvPolynomial
      (Finsupp.basisSingleOne : Module.Basis (Fin p) K (Fin p →₀ K))).symm.trans
    (SignedSym.symmetricAlgebraEquiv (pureEvenGrading_piece_uzpow_neg_one_eq_bot a)).symm

/-- `pureEvenPolyEquiv K a` sends the polynomial indeterminate `X i` to the `i`-th generator. -/
@[simp]
theorem pureEvenPolyEquiv_X {K : Type*} [CommRing K] {p : ℕ} (a : Fin p → ℕ) (i : Fin p) :
    pureEvenPolyEquiv K a (MvPolynomial.X i) =
      SignedSym.generator (pureEvenGrading K a) (Finsupp.single i 1) := by
  simp [pureEvenPolyEquiv, SymmetricAlgebra.equivMvPolynomial_symm_X]

/-- `pureEvenPolyEquiv K a` maps weighted homogeneous polynomials of degree `n` into
`signedSymPiece (pureEvenGrading K a) (n : ℤ)`. -/
theorem pureEvenPolyEquiv_mem_signedSymPiece {K : Type*} [CommRing K] {p : ℕ}
    (a : Fin p → ℕ) {n : ℕ} {f : MvPolynomial (Fin p) K}
    (hf : f ∈ MvPolynomial.weightedHomogeneousSubmodule K (fun i ↦ 2 * a i) n) :
    pureEvenPolyEquiv K a f ∈ signedSymPiece (pureEvenGrading K a) (n : ℤ) := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd ↦ ?_
  have hd_wt : Finsupp.weight (fun i ↦ 2 * a i) d = n := by
    have hcoeff : f.coeff d ≠ 0 := MvPolynomial.mem_support_iff.1 hd
    exact (MvPolynomial.mem_weightedHomogeneousSubmodule _ _ _ _).1 hf hcoeff
  rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  refine Submodule.smul_mem _ _ ?_
  rw [Finsupp.prod]
  have hprod : ∀ s : Finset (Fin p),
      pureEvenPolyEquiv K a (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin p) K) ^ d i) ∈
        signedSymPiece (pureEvenGrading K a) (∑ i ∈ s, (d i : ℤ) * (2 * (a i : ℤ))) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, map_one, Finset.sum_empty]
      exact SetLike.one_mem_graded _
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, map_mul, Finset.sum_insert hi]
      have hgen : SignedSym.generator (pureEvenGrading K a) (Finsupp.single i 1) ∈
          signedSymPiece (pureEvenGrading K a) (2 * (a i : ℤ)) :=
        generator_mem_signedSymPiece _ (InternalGrading.single_mem_finsupp_piece i 1)
      have hpow : pureEvenPolyEquiv K a ((MvPolynomial.X i : MvPolynomial (Fin p) K) ^ d i) ∈
          signedSymPiece (pureEvenGrading K a) ((d i : ℤ) * (2 * (a i : ℤ))) := by
        rw [map_pow, pureEvenPolyEquiv_X]
        simpa [nsmul_eq_mul] using SetLike.pow_mem_graded (d i) hgen
      exact SetLike.mul_mem_graded hpow ih
  have hdeg : (∑ i ∈ d.support, (d i : ℤ) * (2 * (a i : ℤ))) = (n : ℤ) := by
    rw [← hd_wt, Finsupp.weight_apply, Finsupp.sum]
    push_cast
    exact Finset.sum_congr rfl fun i _ ↦ by simp [smul_eq_mul]
  exact hdeg ▸ hprod d.support

/-- `pureEvenPolyEquiv K a` identifies weighted homogeneous polynomials of degree `n` with the
degree-`(n : ℤ)` piece of `SignedSym (pureEvenGrading K a)`. -/
theorem pureEvenPolyEquiv_mem_signedSymPiece_iff {K : Type*} [CommRing K] {p : ℕ} (a : Fin p → ℕ)
    {n : ℕ} {f : MvPolynomial (Fin p) K} :
    pureEvenPolyEquiv K a f ∈ signedSymPiece (pureEvenGrading K a) (n : ℤ) ↔
      f ∈ MvPolynomial.weightedHomogeneousSubmodule K (fun i ↦ 2 * a i) n := by
  classical
  refine ⟨fun hmem ↦ ?_, pureEvenPolyEquiv_mem_signedSymPiece a⟩
  let 𝒲 := MvPolynomial.weightedHomogeneousSubmodule K (fun i ↦ 2 * a i)
  let : GradedAlgebra 𝒲 := MvPolynomial.weightedGradedAlgebra K (fun i ↦ 2 * a i)
  have hsum : f = ∑ m ∈ (DirectSum.decompose 𝒲 f).support,
      ((DirectSum.decompose 𝒲 f m : 𝒲 m) : MvPolynomial (Fin p) K) :=
    (DirectSum.sum_support_decompose 𝒲 f).symm
  have hdec_sum : ∀ (s : Finset ℕ) (g : ℕ → SignedSym (pureEvenGrading K a)) (q : ℤ),
      (DirectSum.decompose (signedSymPiece (pureEvenGrading K a)) (∑ j ∈ s, g j) q :
        SignedSym (pureEvenGrading K a)) =
      ∑ j ∈ s, (DirectSum.decompose (signedSymPiece (pureEvenGrading K a)) (g j) q :
        SignedSym (pureEvenGrading K a)) := by
    intro s g q
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, DirectSum.decompose_add,
        DirectSum.add_apply, Submodule.coe_add, ih]
  have hcomp : ∀ m ∈ (DirectSum.decompose 𝒲 f).support, m ≠ n →
      (DirectSum.decompose 𝒲 f m : MvPolynomial (Fin p) K) = 0 := by
    intro m hm hmn
    have hmap : pureEvenPolyEquiv K a f = ∑ j ∈ (DirectSum.decompose 𝒲 f).support,
        pureEvenPolyEquiv K a (DirectSum.decompose 𝒲 f j : MvPolynomial (Fin p) K) := by
      conv_lhs => rw [hsum]
      exact map_sum _ _ _
    have hdec := congrArg (fun z ↦ (DirectSum.decompose
      (signedSymPiece (pureEvenGrading K a)) z (m : ℤ) :
      SignedSym (pureEvenGrading K a))) hmap
    rw [DirectSum.decompose_of_mem_ne _ hmem (by omega), hdec_sum,
      Finset.sum_eq_single m] at hdec
    · rw [DirectSum.decompose_of_mem_same _
        (pureEvenPolyEquiv_mem_signedSymPiece a (DirectSum.decompose 𝒲 f m).2)] at hdec
      exact (pureEvenPolyEquiv K a).injective (by simpa using hdec.symm)
    · intro j _ hjm
      rw [DirectSum.decompose_of_mem_ne _
        (pureEvenPolyEquiv_mem_signedSymPiece a (DirectSum.decompose 𝒲 f j).2) (by omega)]
    · intro hm'; exact absurd hm hm'
  rw [hsum]
  refine Submodule.sum_mem _ fun m hm ↦ ?_
  by_cases hmn : m = n
  · subst hmn; exact (DirectSum.decompose 𝒲 f m).2
  · rw [hcomp m hm hmn]; exact zero_mem _

end PureEvenPolynomial

end TauCeti
