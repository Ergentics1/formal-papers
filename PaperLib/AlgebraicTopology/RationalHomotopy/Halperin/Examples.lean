module

public import PaperLib.AlgebraicTopology.RationalHomotopy.Halperin.PureSullivan

/-!
# Pure Sullivan Models for Spheres, Complex Projective Spaces, and Finite Tensor Products

This module connects the explicit Sullivan differential graded algebras of odd spheres `S^(2m+1)`,
even spheres `S^(2m)`, and complex projective spaces `ℂP^n` from
`PaperLib.AlgebraicTopology.RationalHomotopy.SphereProjective` to `TauCeti.PureSullivanData` via
explicit DGA isomorphisms, proves their cohomology has finite graded dimension, and constructs the
iterated Sullivan tensor-product DGA `TauCeti.PureSullivanData.tensorFin` for any finite family
`M : Fin m → PureSullivanData K` together with Künneth multiplicativity of its cohomology
Hilbert–Poincaré polynomial and Euler characteristic and additivity of its generator dimensions.

## Main declarations

* `TauCeti.oddSpherePureSullivanData`, `TauCeti.oddSphereGenGradingLinearEquiv`:
  `PureSullivanData` presentation and generator equivalence for `SignedSym.oddSphereGrading`.
* `TauCeti.evenSpherePureSullivanData`, `TauCeti.evenSphereCohomologyLinearEquiv`,
  `TauCeti.evenSphereGenGradingLinearEquiv`, `TauCeti.hasFiniteGradedDim_cohomology_evenSphere`:
  `PureSullivanData` presentation and DGA isomorphism for
  `SignedSym.isDGAlgebra_evenSphereDifferential`.
* `TauCeti.complexProjPureSullivanData`, `TauCeti.complexProjCohomologyLinearEquiv`,
  `TauCeti.complexProjGenGradingLinearEquiv`,
  `TauCeti.hasFiniteGradedDim_cohomology_complexProj`: `PureSullivanData` presentation and DGA
  isomorphism for `SignedSym.isDGAlgebra_complexProjDifferential`.
* `TauCeti.SignedSymDGAData`, `TauCeti.PureSullivanData.toSignedSymDGAData`,
  `TauCeti.PureSullivanData.tensorFin`, `TauCeti.PureSullivanData.hasFiniteGradedDim_tensorFin`,
  `TauCeti.PureSullivanData.hilbertPoincarePoly_cohomology_tensorFin`,
  `TauCeti.PureSullivanData.gradedEulerChar_cohomology_tensorFin`,
  `TauCeti.PureSullivanData.evenGradedDim_tensorFin`,
  `TauCeti.PureSullivanData.oddGradedDim_tensorFin`,
  `TauCeti.PureSullivanData.gradedEulerChar_tensorFin`:
  finite iterated Sullivan tensor-product DGA and its cohomological and homotopical invariants.
-/

open scoped DirectSum TensorProduct

universe u

public section

namespace TauCeti

/-! ### Finite graded dimension of one-variable weighted polynomial quotients -/

section OneVarQuotient

private theorem hasFiniteGradedDim_quotientPiece_oneVar {K : Type*} [Field K] {w d : ℕ}
    (hw : 1 ≤ w) :
    HasFiniteGradedDim K (fun n : ℕ ↦
      GradedAlgebra.quotientPiece
        (MvPolynomial.weightedHomogeneousSubmodule K (fun _ : Fin 1 ↦ w))
        (Ideal.ofList [(MvPolynomial.X 0 : MvPolynomial (Fin 1) K) ^ d]) n) := by
  let 𝒲 := MvPolynomial.weightedHomogeneousSubmodule K (fun _ : Fin 1 ↦ w)
  let I : Ideal (MvPolynomial (Fin 1) K) :=
    Ideal.ofList [(MvPolynomial.X 0 : MvPolynomial (Fin 1) K) ^ d]
  have hle : ∀ n : ℕ, 𝒲 n ≤
      Submodule.span K ({(MvPolynomial.X 0 : MvPolynomial (Fin 1) K) ^ (n / w)} : Set _) := by
    intro n f hf
    rw [f.as_sum]
    refine Submodule.sum_mem _ fun s hs ↦ ?_
    have hs_wt : Finsupp.weight (fun _ : Fin 1 ↦ w) s = n :=
      (MvPolynomial.mem_weightedHomogeneousSubmodule _ _ _ _).1 hf
        (MvPolynomial.mem_support_iff.1 hs)
    have hs0 : s = Finsupp.single 0 (s 0) := Finsupp.unique_single s
    have hmul : s 0 * w = n := by
      rw [hs0, Finsupp.weight_apply, Finsupp.sum_single_index (by simp), smul_eq_mul] at hs_wt
      exact hs_wt
    have hdiv : s 0 = n / w := by rw [← hmul, Nat.mul_div_cancel _ (by omega)]
    have hmon : MvPolynomial.monomial s (f.coeff s) =
        f.coeff s • (MvPolynomial.X 0 : MvPolynomial (Fin 1) K) ^ (n / w) := by
      rw [hs0, hdiv, MvPolynomial.monomial_eq, Finsupp.prod_single_index (by simp),
        MvPolynomial.C_mul']
    rw [hmon]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hfinW : ∀ n : ℕ, Module.Finite K (𝒲 n) := fun n ↦ by
    have : Module.Finite K
        (Submodule.span K ({(MvPolynomial.X 0 : MvPolynomial (Fin 1) K) ^ (n / w)} : Set _)) :=
      Module.Finite.span_singleton K _
    exact Module.Finite.of_injective (Submodule.inclusion (hle n))
      (Submodule.inclusion_injective (hle n))
  have hfinQ : ∀ n : ℕ, Module.Finite K (GradedAlgebra.quotientPiece 𝒲 I n) := fun n ↦ by
    let φ : 𝒲 n →ₗ[K] GradedAlgebra.quotientPiece 𝒲 I n :=
      ((Ideal.Quotient.mkₐ K I).toLinearMap.comp (𝒲 n).subtype).codRestrict
        (GradedAlgebra.quotientPiece 𝒲 I n) (fun x ↦ GradedAlgebra.mk_mem_quotientPiece 𝒲 I x.2)
    exact Module.Finite.of_surjective φ fun y ↦ by
      obtain ⟨x, hx, hxy⟩ := (GradedAlgebra.mem_quotientPiece_iff 𝒲 I).1 y.2
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  refine HasFiniteGradedDim.of_gt_subsingleton (N := d * w) fun n hn ↦ ?_
  have hbot : GradedAlgebra.quotientPiece 𝒲 I n = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    obtain ⟨f, hf, rfl⟩ := (GradedAlgebra.mem_quotientPiece_iff 𝒲 I).1 hy
    rw [Ideal.Quotient.eq_zero_iff_mem]
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (hle n hf)
    have hdle : d ≤ n / w := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    have hxpow : (MvPolynomial.X 0 : MvPolynomial (Fin 1) K) ^ (n / w) =
        MvPolynomial.X 0 ^ d * MvPolynomial.X 0 ^ (n / w - d) := by
      rw [← pow_add, Nat.add_sub_cancel' hdle]
    have hmemI : (MvPolynomial.X 0 : MvPolynomial (Fin 1) K) ^ d ∈ I :=
      Ideal.subset_span (by simp)
    rw [hxpow, ← MvPolynomial.C_mul']
    exact I.mul_mem_left (MvPolynomial.C c) (I.mul_mem_right _ hmemI)
  rw [hbot]; infer_instance

end OneVarQuotient

/-! ### Reindexing `Unit →₀ K ≃ₗ[K] Fin 1 →₀ K` and pure-Sullivan factor reductions -/

section UnitFinOne

private noncomputable def unitToFinOne (K : Type*) [Semiring K] :
    (Unit →₀ K) ≃ₗ[K] (Fin 1 →₀ K) where
  toFun v := Finsupp.single 0 (v ())
  invFun v := Finsupp.single () (v 0)
  map_add' u v := by simp [Finsupp.single_add]
  map_smul' r v := by simp [Finsupp.smul_single]
  left_inv v := Finsupp.ext fun u ↦ by cases u; simp
  right_inv v := Finsupp.ext fun i ↦ by fin_cases i; simp

private theorem unitToFinOne_apply {K : Type*} [Semiring K] (v : Unit →₀ K) :
    unitToFinOne K v = Finsupp.single 0 (v ()) := rfl

private theorem unitToFinOne_symm_apply {K : Type*} [Semiring K] (v : Fin 1 →₀ K) :
    (unitToFinOne K).symm v = Finsupp.single () (v 0) := rfl

private theorem isHomogeneous_unitToFinOne {K : Type*} [Field K] {d₁ d₂ : ℤ} (hd : d₁ = d₂) :
    LinearMap.IsHomogeneous (unitToFinOne K).toLinearMap
      (InternalGrading.finsupp K (fun _ : Unit ↦ d₁)).piece
      (InternalGrading.finsupp K (fun _ : Fin 1 ↦ d₂)).piece 0 := by
  refine LinearMap.isHomogeneous_def.2 fun p v hv ↦ ?_
  rw [add_zero, InternalGrading.mem_finsupp_piece_iff]
  intro i hi
  fin_cases i
  have hv0 : v () ≠ 0 := by
    intro h; apply hi
    change (unitToFinOne K v) 0 = 0
    rw [unitToFinOne_apply, h, Finsupp.single_zero, Finsupp.zero_apply]
  rw [← hd]
  exact (InternalGrading.mem_finsupp_piece_iff.1 hv) () hv0

private theorem isHomogeneous_unitToFinOne_symm {K : Type*} [Field K] {d₁ d₂ : ℤ} (hd : d₁ = d₂) :
    LinearMap.IsHomogeneous (unitToFinOne K).symm.toLinearMap
      (InternalGrading.finsupp K (fun _ : Fin 1 ↦ d₂)).piece
      (InternalGrading.finsupp K (fun _ : Unit ↦ d₁)).piece 0 := by
  refine LinearMap.isHomogeneous_def.2 fun p v hv ↦ ?_
  rw [add_zero, InternalGrading.mem_finsupp_piece_iff]
  intro u hu
  cases u
  have hv0 : v 0 ≠ 0 := by
    intro h; apply hu
    change ((unitToFinOne K).symm v) () = 0
    rw [unitToFinOne_symm_apply, h, Finsupp.single_zero, Finsupp.zero_apply]
  rw [hd]
  exact (InternalGrading.mem_finsupp_piece_iff.1 hv) 0 hv0

private theorem isHomogeneous_prodCongr {K V₁ V₂ W₁ W₂ : Type*} [Field K]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    [AddCommGroup W₁] [Module K W₁] [AddCommGroup W₂] [Module K W₂]
    {G₁ : InternalGrading K V₁ ℤ} {G₂ : InternalGrading K V₂ ℤ}
    {H₁ : InternalGrading K W₁ ℤ} {H₂ : InternalGrading K W₂ ℤ}
    {f₁ : V₁ →ₗ[K] W₁} {f₂ : V₂ →ₗ[K] W₂}
    (hf₁ : LinearMap.IsHomogeneous f₁ G₁.piece H₁.piece 0)
    (hf₂ : LinearMap.IsHomogeneous f₂ G₂.piece H₂.piece 0) :
    LinearMap.IsHomogeneous (LinearMap.prodMap f₁ f₂)
      (G₁.prod G₂).piece (H₁.prod H₂).piece 0 := by
  refine LinearMap.isHomogeneous_def.2 fun p z hz ↦ ?_
  rw [InternalGrading.prod_piece, Submodule.mem_prod] at hz ⊢
  exact ⟨hf₁.map_mem hz.1, hf₂.map_mem hz.2⟩

private noncomputable def singleEquivPiece {K : Type*} [Field K] {d₁ e₁ : ℤ} (h₁ : d₁ = e₁)
    (q : ℤ) :
    (InternalGrading.finsupp K (fun _ : Unit ↦ d₁)).piece q ≃ₗ[K]
      (InternalGrading.finsupp K (fun _ : Fin 1 ↦ e₁)).piece q :=
  let e := unitToFinOne K
  { toFun := fun z ↦ ⟨e z.1, by
      have h := (isHomogeneous_unitToFinOne (K := K) h₁).map_mem z.2
      rwa [add_zero] at h⟩
    invFun := fun z ↦ ⟨e.symm z.1, by
      have h := (isHomogeneous_unitToFinOne_symm (K := K) h₁).map_mem z.2
      rwa [add_zero] at h⟩
    map_add' := fun x y ↦ Subtype.ext (e.map_add x.1 y.1)
    map_smul' := fun r x ↦ Subtype.ext (e.map_smul r x.1)
    left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
    right_inv := fun x ↦ Subtype.ext (e.apply_symm_apply x.1) }

private noncomputable def pairEquivPiece {K : Type*} [Field K] {d₁ d₂ e₁ e₂ : ℤ}
    (h₁ : d₁ = e₁) (h₂ : d₂ = e₂) (q : ℤ) :
    ((InternalGrading.finsupp K (fun _ : Unit ↦ d₁)).prod
      (InternalGrading.finsupp K (fun _ : Unit ↦ d₂))).piece q ≃ₗ[K]
    ((InternalGrading.finsupp K (fun _ : Fin 1 ↦ e₁)).prod
      (InternalGrading.finsupp K (fun _ : Fin 1 ↦ e₂))).piece q :=
  let e := (unitToFinOne K).prodCongr (unitToFinOne K)
  { toFun := fun z ↦ ⟨e z.1, by
      have h := (isHomogeneous_prodCongr
        (isHomogeneous_unitToFinOne (K := K) h₁)
        (isHomogeneous_unitToFinOne (K := K) h₂)).map_mem z.2
      rwa [add_zero] at h⟩
    invFun := fun z ↦ ⟨e.symm z.1, by
      have h := (isHomogeneous_prodCongr
        (isHomogeneous_unitToFinOne_symm (K := K) h₁)
        (isHomogeneous_unitToFinOne_symm (K := K) h₂)).map_mem z.2
      rwa [add_zero] at h⟩
    map_add' := fun x y ↦ Subtype.ext (e.map_add x.1 y.1)
    map_smul' := fun r x ↦ Subtype.ext (e.map_smul r x.1)
    left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
    right_inv := fun x ↦ Subtype.ext (e.apply_symm_apply x.1) }

private noncomputable def baseToFullOfKZero_cohomology {K : Type*} [Field K] [Invertible (2 : K)]
    (M : PureSullivanData K) (hk : M.k = 0) (q : ℤ) :
    M.isDGAlgebra_base.cohomologyGrading q ≃ₗ[K] M.isDGAlgebra.cohomologyGrading q := by
  let f : signedSymPiece M.baseGrading →ₐᵍ[K] signedSymPiece (M.baseGrading.prod M.extGrading) :=
    SignedSym.inl M.baseGrading M.extGrading
  have hfst : LinearMap.IsHomogeneous
      (LinearMap.fst K ((Fin M.p →₀ K) × (Fin M.r →₀ K)) (Fin M.k →₀ K))
      (M.baseGrading.prod M.extGrading).piece M.baseGrading.piece 0 := by
    refine LinearMap.isHomogeneous_def.2 fun p z hz ↦ ?_
    rw [InternalGrading.prod_piece, Submodule.mem_prod] at hz
    simpa only [add_zero, LinearMap.fst_apply] using hz.1
  let g : signedSymPiece (M.baseGrading.prod M.extGrading) →ₐᵍ[K] signedSymPiece M.baseGrading :=
    SignedSym.gradedMap (M.baseGrading.prod M.extGrading) M.baseGrading (LinearMap.fst K _ _) hfst
  have hgf : ∀ a, g (f a) = a := fun a ↦ by
    have hcomp : g.toAlgHom.comp f.toAlgHom = AlgHom.id K _ := by
      apply SignedSym.hom_ext
      intro v
      change g (f (SignedSym.generator M.baseGrading v)) = SignedSym.generator M.baseGrading v
      dsimp only [f, g]
      rw [SignedSym.inl_generator, SignedSym.gradedMap_apply, SignedSym.map_generator,
        LinearMap.fst_apply]
    exact AlgHom.congr_fun hcomp a
  have hfg : ∀ a, f (g a) = a := fun a ↦ by
    have hcomp : f.toAlgHom.comp g.toAlgHom = AlgHom.id K _ := by
      apply SignedSym.hom_ext
      rintro ⟨v, w⟩
      have hw0 : w = 0 := Finsupp.ext fun i ↦ (hk ▸ i).elim0
      subst hw0
      change f (g (SignedSym.generator (M.baseGrading.prod M.extGrading) (v, 0))) =
        SignedSym.generator (M.baseGrading.prod M.extGrading) (v, 0)
      dsimp only [f, g]
      rw [SignedSym.gradedMap_apply, SignedSym.map_generator, LinearMap.fst_apply,
        SignedSym.inl_generator]
    exact AlgHom.congr_fun hcomp a
  have hbase1 : M.baseDifferential 1 = 0 := by
    simpa only [map_one] using M.isDGAlgebra_base.map_algebraMap 1
  let φ : DGAlgHom M.isDGAlgebra_base M.isDGAlgebra :=
    { toGradedAlgHom := f
      map_d' := fun a ↦ by
        refine SignedSym.apply_map_eq_map_apply_of_leibniz
          (fun ha b ↦ M.isDGAlgebra_base.leibniz ha b)
          (fun ha b ↦ M.isDGAlgebra.leibniz ha b) f (fun v ↦ ?_) a
        change SignedSym.prodDifferential M.baseGrading M.extGrading M.baseDifferential 0
            (SignedSym.inl M.baseGrading M.extGrading (SignedSym.generator M.baseGrading v)) =
          SignedSym.inl M.baseGrading M.extGrading
            (M.baseDifferential (SignedSym.generator M.baseGrading v))
        rw [SignedSym.inl_generator, SignedSym.prodDifferential_generator hbase1 rfl]
        simp }
  let ψ : DGAlgHom M.isDGAlgebra M.isDGAlgebra_base :=
    { toGradedAlgHom := g
      map_d' := fun a ↦ by
        refine SignedSym.apply_map_eq_map_apply_of_leibniz
          (fun ha b ↦ M.isDGAlgebra.leibniz ha b)
          (fun ha b ↦ M.isDGAlgebra_base.leibniz ha b) g (fun z ↦ ?_) a
        obtain ⟨v, w⟩ := z
        have hw0 : w = 0 := Finsupp.ext fun i ↦ (hk ▸ i).elim0
        subst hw0
        change M.baseDifferential
            (g (SignedSym.generator (M.baseGrading.prod M.extGrading) (v, 0))) =
          g (SignedSym.prodDifferential M.baseGrading M.extGrading M.baseDifferential 0
            (SignedSym.generator (M.baseGrading.prod M.extGrading) (v, 0)))
        rw [SignedSym.prodDifferential_generator hbase1 rfl]
        simp only [map_zero, add_zero]
        have hl : g (SignedSym.generator (M.baseGrading.prod M.extGrading) (v, 0)) =
            SignedSym.generator M.baseGrading v := by
          dsimp only [g]
          rw [SignedSym.gradedMap_apply, SignedSym.map_generator, LinearMap.fst_apply]
        rw [hl]
        exact (hgf (M.baseDifferential (SignedSym.generator M.baseGrading v))).symm }
  exact cohomologyGradingLinearEquivOfDGAlgEquiv φ ψ
    (DGAlgHom.ext fun a ↦ by rw [DGAlgHom.comp_apply, DGAlgHom.id_apply]; exact hfg a)
    (DGAlgHom.ext fun a ↦ by rw [DGAlgHom.comp_apply, DGAlgHom.id_apply]; exact hgf a) q

private noncomputable def baseToFullOfKZero_genGrading {K : Type*} [Field K] [Invertible (2 : K)]
    (M : PureSullivanData K) (hk : M.k = 0) (q : ℤ) :
    M.baseGrading.piece q ≃ₗ[K] M.genGrading.piece q where
  toFun z := ⟨(z.1, 0), by
    change (z.1, (0 : Fin M.k →₀ K)) ∈ (M.baseGrading.prod M.extGrading).piece q
    rw [InternalGrading.prod_piece, Submodule.mem_prod]
    exact ⟨z.2, zero_mem _⟩⟩
  invFun z := ⟨z.1.1, by
    have hz : z.1 ∈ (M.baseGrading.prod M.extGrading).piece q := z.2
    rw [InternalGrading.prod_piece, Submodule.mem_prod] at hz
    exact hz.1⟩
  map_add' _ _ := Subtype.ext (Prod.ext rfl (add_zero _).symm)
  map_smul' r _ := Subtype.ext (Prod.ext rfl (smul_zero r).symm)
  left_inv _ := rfl
  right_inv z := by
    apply Subtype.ext
    change (z.1.1, (0 : Fin M.k →₀ K)) = z.1
    exact Prod.ext rfl (Finsupp.ext fun i ↦ (hk ▸ i).elim0).symm

private noncomputable def extToFullOfPRZero_genGrading {K : Type*} [Field K] [Invertible (2 : K)]
    (M : PureSullivanData K) (hp : M.p = 0) (hr : M.r = 0) (q : ℤ) :
    M.extGrading.piece q ≃ₗ[K] M.genGrading.piece q where
  toFun z := ⟨((0, 0), z.1), by
    change ((0, 0), z.1) ∈ (M.baseGrading.prod M.extGrading).piece q
    rw [InternalGrading.prod_piece, Submodule.mem_prod]
    exact ⟨zero_mem _, z.2⟩⟩
  invFun z := ⟨z.1.2, by
    have hz : z.1 ∈ (M.baseGrading.prod M.extGrading).piece q := z.2
    rw [InternalGrading.prod_piece, Submodule.mem_prod] at hz
    exact hz.2⟩
  map_add' _ _ := Subtype.ext (Prod.ext (Prod.ext (add_zero _).symm (add_zero _).symm) rfl)
  map_smul' r _ := Subtype.ext (Prod.ext (Prod.ext (smul_zero r).symm (smul_zero r).symm) rfl)
  left_inv _ := rfl
  right_inv z := by
    apply Subtype.ext
    change (((0 : Fin M.p →₀ K), (0 : Fin M.r →₀ K)), z.1.2) = z.1
    exact Prod.ext
      (Prod.ext (Finsupp.ext fun i ↦ (hp ▸ i).elim0).symm
        (Finsupp.ext fun i ↦ (hr ▸ i).elim0).symm) rfl

end UnitFinOne

/-! ### Odd sphere `S^(2m+1)` pure Sullivan model -/

section OddSphereModel

variable (K : Type*) [Field K] [Invertible (2 : K)]

/-- Pure regular Sullivan DGA data for the odd sphere `S^(2m+1)`:
`p = 0`, `r = 0`, `k = 1` (`deg u = 2m + 1`, `d(u) = 0`). -/
@[expose]
noncomputable def oddSpherePureSullivanData (m : ℕ) : PureSullivanData K where
  p := 0
  r := 0
  k := 1
  a := Fin.elim0
  b := Fin.elim0
  c := fun _ ↦ m
  ha := fun i ↦ i.elim0
  hb := fun j ↦ j.elim0
  g := Fin.elim0
  hg := fun j ↦ j.elim0
  hreg := by simp

/-- Degreewise linear equivalence between the generator space of the odd-sphere Sullivan algebra
and `(oddSpherePureSullivanData K m).genGrading`. -/
noncomputable def oddSphereGenGradingLinearEquiv (m : ℕ) (q : ℤ) :
    (SignedSym.oddSphereGrading K m).piece q ≃ₗ[K]
      (oddSpherePureSullivanData K m).genGrading.piece q :=
  let e1 : (SignedSym.oddSphereGrading K m).piece q ≃ₗ[K]
      (oddSpherePureSullivanData K m).extGrading.piece q :=
    singleEquivPiece (K := K) (d₁ := 2 * (m : ℤ) + 1) (e₁ := 2 * (m : ℤ) + 1) rfl q
  e1.trans (extToFullOfPRZero_genGrading (oddSpherePureSullivanData K m) rfl rfl q)

/-- Generator dimension and homotopy Euler invariants of `SignedSym.oddSphereGrading K m`. -/
theorem oddSphere_genGrading_invariants (m : ℕ) :
    evenGradedDim K (fun n : ℕ ↦ (SignedSym.oddSphereGrading K m).piece (n : ℤ)) = 0 ∧
      oddGradedDim K (fun n : ℕ ↦ (SignedSym.oddSphereGrading K m).piece (n : ℤ)) = 1 ∧
      gradedEulerChar K (fun n : ℕ ↦ (SignedSym.oddSphereGrading K m).piece (n : ℤ)) = -1 := by
  let M := oddSpherePureSullivanData K m
  refine ⟨?_, ?_, ?_⟩
  · rw [PureSullivanData.evenGradedDim_congr_equiv
        fun n ↦ oddSphereGenGradingLinearEquiv K m (n : ℤ),
      M.evenGradedDim_genGrading]
    rfl
  · rw [PureSullivanData.oddGradedDim_congr_equiv
        fun n ↦ oddSphereGenGradingLinearEquiv K m (n : ℤ),
      M.oddGradedDim_genGrading]
    rfl
  · rw [gradedEulerChar_def,
      hilbertPoincarePoly_congr_equiv fun n ↦ oddSphereGenGradingLinearEquiv K m (n : ℤ),
      ← gradedEulerChar_def, M.gradedEulerChar_genGrading]
    norm_num [M, oddSpherePureSullivanData]

end OddSphereModel

/-! ### Even sphere `S^(2m)` pure Sullivan model -/

section EvenSphereModel

variable (K : Type*) [Field K] [Invertible (2 : K)]

/-- Pure regular Sullivan DGA data for the even sphere `S^(2m)` (`m ≥ 1`):
`p = 1` (`deg x = 2m`), `r = 1` (`deg y = 4m - 1`, `d(y) = x^2`), `k = 0`. -/
@[expose]
noncomputable def evenSpherePureSullivanData {m : ℕ} (hm : 1 ≤ m) : PureSullivanData K where
  p := 1
  r := 1
  k := 0
  a := fun _ ↦ m
  b := fun _ ↦ 2 * m
  c := Fin.elim0
  ha := fun _ ↦ hm
  hb := fun _ ↦ by omega
  g := fun _ ↦ MvPolynomial.X 0 ^ 2
  hg := fun _ ↦ by
    have h := (MvPolynomial.isWeightedHomogeneous_X K (fun _ : Fin 1 ↦ 2 * m) 0).pow 2
    simpa [smul_eq_mul] using h
  hreg := by
    have hof : List.ofFn (fun _ : Fin 1 ↦ (MvPolynomial.X 0 : MvPolynomial (Fin 1) K) ^ 2) =
        [MvPolynomial.X 0 ^ 2] := by simp [List.ofFn_succ]
    rw [hof, RingTheory.Sequence.isWeaklyRegular_singleton_iff]
    intro x y hxy
    exact mul_left_cancel₀ (pow_ne_zero 2 (MvPolynomial.X_ne_zero 0)) hxy

/-- Degreewise linear equivalence between the cohomology of
`SignedSym.isDGAlgebra_evenSphereDifferential` and the cohomology of
`(evenSpherePureSullivanData K hm).isDGAlgebra`. -/
noncomputable def evenSphereCohomologyLinearEquiv {m : ℕ} (hm : 1 ≤ m) (q : ℤ) :
    (SignedSym.isDGAlgebra_evenSphereDifferential (R := K) m).cohomologyGrading q ≃ₗ[K]
      (evenSpherePureSullivanData K hm).isDGAlgebra.cohomologyGrading q := by
  let Gev := SignedSym.evenSphereEvenGrading K m
  let Godd := SignedSym.evenSphereOddGrading K m
  let Gbase : InternalGrading K ((Fin 1 →₀ K) × (Fin 1 →₀ K)) ℤ :=
    (evenSpherePureSullivanData K hm).baseGrading
  have hdeg_odd : (4 * (m : ℤ) - 1) = 2 * ((2 * m : ℕ) : ℤ) - 1 := by push_cast; ring
  have hf_hom : LinearMap.IsHomogeneous
      ((unitToFinOne K).prodCongr (unitToFinOne K)).toLinearMap
      (Gev.prod Godd).piece Gbase.piece 0 :=
    isHomogeneous_prodCongr
      (isHomogeneous_unitToFinOne (K := K) (d₁ := 2 * (m : ℤ)) rfl)
      (isHomogeneous_unitToFinOne (K := K) hdeg_odd)
  have hg_hom : LinearMap.IsHomogeneous
      ((unitToFinOne K).prodCongr (unitToFinOne K)).symm.toLinearMap
      Gbase.piece (Gev.prod Godd).piece 0 :=
    isHomogeneous_prodCongr
      (isHomogeneous_unitToFinOne_symm (K := K) (d₁ := 2 * (m : ℤ)) rfl)
      (isHomogeneous_unitToFinOne_symm (K := K) hdeg_odd)
  let f : signedSymPiece (Gev.prod Godd) →ₐᵍ[K] signedSymPiece Gbase :=
    SignedSym.gradedMap (Gev.prod Godd) Gbase _ hf_hom
  let g : signedSymPiece Gbase →ₐᵍ[K] signedSymPiece (Gev.prod Godd) :=
    SignedSym.gradedMap Gbase (Gev.prod Godd) _ hg_hom
  have hgf : ∀ a, g (f a) = a := fun a ↦ by
    have hc : g.toAlgHom.comp f.toAlgHom = AlgHom.id K _ := by
      apply SignedSym.hom_ext
      intro z
      change g (f (SignedSym.generator (Gev.prod Godd) z)) =
        SignedSym.generator (Gev.prod Godd) z
      dsimp only [f, g]
      rw [SignedSym.gradedMap_apply, SignedSym.gradedMap_apply,
        SignedSym.map_generator, SignedSym.map_generator]
      exact congrArg (SignedSym.generator (Gev.prod Godd))
        (((unitToFinOne K).prodCongr (unitToFinOne K)).symm_apply_apply z)
    exact AlgHom.congr_fun hc a
  have hfg : ∀ a, f (g a) = a := fun a ↦ by
    have hc : f.toAlgHom.comp g.toAlgHom = AlgHom.id K _ := by
      apply SignedSym.hom_ext
      intro z
      change f (g (SignedSym.generator Gbase z)) = SignedSym.generator Gbase z
      dsimp only [f, g]
      rw [SignedSym.gradedMap_apply, SignedSym.gradedMap_apply,
        SignedSym.map_generator, SignedSym.map_generator]
      exact congrArg (SignedSym.generator Gbase)
        (((unitToFinOne K).prodCongr (unitToFinOne K)).apply_symm_apply z)
    exact AlgHom.congr_fun hc a
  have hf_gen : ∀ z : (Unit →₀ K) × (Unit →₀ K),
      (evenSpherePureSullivanData K hm).baseDifferential
          (f (SignedSym.generator (Gev.prod Godd) z)) =
        f (SignedSym.liftDerivation (SignedSym.evenSphereDifferential K m)
          (SignedSym.isHomogeneous_evenSphereDifferential m) (uzpow_one (-1))
          (SignedSym.generator (Gev.prod Godd) z)) := by
    rintro ⟨u, v⟩
    have hv : v = Finsupp.single () (v ()) := Finsupp.unique_single v
    have hfl : f (SignedSym.generator (Gev.prod Godd) (u, v)) =
        SignedSym.generator Gbase (unitToFinOne K u, unitToFinOne K v) := by
      dsimp only [f]
      rw [SignedSym.gradedMap_apply, SignedSym.map_generator]
      rfl
    have hfr : f (SignedSym.generator (Gev.prod Godd) (Finsupp.single () 1, 0)) =
        SignedSym.generator Gbase (Finsupp.single 0 1, 0) := by
      dsimp only [f]
      rw [SignedSym.gradedMap_apply, SignedSym.map_generator]
      congr 1
      apply Prod.ext <;> simp [unitToFinOne_apply]
    rw [hfl, SignedSym.liftDerivation_generator, SignedSym.evenSphereDifferential_apply, hv,
      SignedSym.evenSphereOddMap_single]
    have hrhs : f (SignedSym.inl Gev Godd
        (v () • SignedSym.generator Gev (Finsupp.single () 1) ^ 2)) =
        v () • SignedSym.generator Gbase (Finsupp.single 0 1, 0) ^ 2 := by
      simp only [map_smul, map_pow, SignedSym.inl_generator, hfr]
    rw [hrhs]
    change SignedSym.liftDerivation (evenSpherePureSullivanData K hm).baseGeneratorDiff
        (evenSpherePureSullivanData K hm).isHomogeneous_baseGeneratorDiff (uzpow_one (-1))
        (SignedSym.generator (evenSpherePureSullivanData K hm).baseGrading
          (unitToFinOne K u, unitToFinOne K (Finsupp.single () (v ())))) =
      v () • SignedSym.generator Gbase (Finsupp.single 0 1, 0) ^ 2
    rw [SignedSym.liftDerivation_generator]
    change SignedSym.inl (evenSpherePureSullivanData K hm).evenGrading
        (evenSpherePureSullivanData K hm).relGrading
        ((evenSpherePureSullivanData K hm).baseRelMap
          (unitToFinOne K (Finsupp.single () (v ())))) =
      v () • SignedSym.generator Gbase (Finsupp.single 0 1, 0) ^ 2
    have hunit : unitToFinOne K (Finsupp.single () (v ())) = Finsupp.single 0 (v ()) := by
      simp [unitToFinOne_apply]
    rw [hunit]
    change SignedSym.inl (evenSpherePureSullivanData K hm).evenGrading
        (evenSpherePureSullivanData K hm).relGrading
        (Finsupp.linearCombination K
          (fun j : Fin 1 ↦ pureEvenPolyEquiv K (evenSpherePureSullivanData K hm).a
            ((evenSpherePureSullivanData K hm).g j))
          (Finsupp.single 0 (v ()))) = _
    rw [Finsupp.linearCombination_single]
    change SignedSym.inl (pureEvenGrading K (fun _ : Fin 1 ↦ m))
        (pureRelGrading K (fun _ : Fin 1 ↦ 2 * m))
        (v () • pureEvenPolyEquiv K (fun _ : Fin 1 ↦ m)
          ((MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) K) ^ 2)) =
      v () • SignedSym.generator Gbase (Finsupp.single 0 1, 0) ^ 2
    simp only [map_smul, map_pow, pureEvenPolyEquiv_X, SignedSym.inl_generator]
    rfl
  let φ : DGAlgHom (SignedSym.isDGAlgebra_evenSphereDifferential (R := K) m)
      (evenSpherePureSullivanData K hm).isDGAlgebra_base :=
    { toGradedAlgHom := f
      map_d' := fun a ↦ SignedSym.apply_map_eq_map_apply_of_leibniz
        (fun ha b ↦ (SignedSym.isDGAlgebra_evenSphereDifferential (R := K) m).leibniz ha b)
        (fun ha b ↦ (evenSpherePureSullivanData K hm).isDGAlgebra_base.leibniz ha b) f hf_gen a }
  let ψ : DGAlgHom (evenSpherePureSullivanData K hm).isDGAlgebra_base
      (SignedSym.isDGAlgebra_evenSphereDifferential (R := K) m) :=
    { toGradedAlgHom := g
      map_d' := fun a ↦ by
        have h := φ.map_d (g a)
        change (evenSpherePureSullivanData K hm).baseDifferential (f (g a)) =
          f (SignedSym.liftDerivation (SignedSym.evenSphereDifferential K m)
            (SignedSym.isHomogeneous_evenSphereDifferential m) (uzpow_one (-1)) (g a)) at h
        rw [hfg a] at h
        have hg_eq := congrArg g h
        rw [hgf] at hg_eq
        exact hg_eq.symm }
  exact (cohomologyGradingLinearEquivOfDGAlgEquiv φ ψ
    (DGAlgHom.ext fun a ↦ by rw [DGAlgHom.comp_apply, DGAlgHom.id_apply]; exact hfg a)
    (DGAlgHom.ext fun a ↦ by rw [DGAlgHom.comp_apply, DGAlgHom.id_apply]; exact hgf a) q).trans
      (baseToFullOfKZero_cohomology (evenSpherePureSullivanData K hm) rfl q)

/-- Degreewise linear equivalence between the generator space of the even-sphere Sullivan algebra
and `(evenSpherePureSullivanData K hm).genGrading`. -/
noncomputable def evenSphereGenGradingLinearEquiv {m : ℕ} (hm : 1 ≤ m) (q : ℤ) :
    ((SignedSym.evenSphereEvenGrading K m).prod
      (SignedSym.evenSphereOddGrading K m)).piece q ≃ₗ[K]
      (evenSpherePureSullivanData K hm).genGrading.piece q := by
  let M := evenSpherePureSullivanData K hm
  have hdeg_odd : (4 * (m : ℤ) - 1) = 2 * ((2 * m : ℕ) : ℤ) - 1 := by push_cast; ring
  exact (pairEquivPiece (K := K) (d₁ := 2 * (m : ℤ)) (d₂ := 4 * (m : ℤ) - 1)
    (e₁ := 2 * (m : ℤ)) (e₂ := 2 * ((2 * m : ℕ) : ℤ) - 1) rfl hdeg_odd q).trans
      (baseToFullOfKZero_genGrading M rfl q)

/-- The cohomology of the even-sphere Sullivan algebra
`SignedSym.isDGAlgebra_evenSphereDifferential` has finite graded dimension over `K`. -/
theorem hasFiniteGradedDim_cohomology_evenSphere {m : ℕ} (hm : 1 ≤ m) :
    HasFiniteGradedDim K (fun n : ℕ ↦
      (SignedSym.isDGAlgebra_evenSphereDifferential (R := K) m).cohomologyGrading (n : ℤ)) := by
  let M := evenSpherePureSullivanData K hm
  have hfin_q : HasFiniteGradedDim K (fun n : ℕ ↦
      GradedAlgebra.quotientPiece
        (MvPolynomial.weightedHomogeneousSubmodule K (fun i ↦ 2 * M.a i))
        (Ideal.ofList (List.ofFn M.g)) n) := by
    have hof : List.ofFn M.g = [(MvPolynomial.X 0 : MvPolynomial (Fin 1) K) ^ 2] := by
      simp [M, evenSpherePureSullivanData, List.ofFn_succ]
    rw [hof]
    exact hasFiniteGradedDim_quotientPiece_oneVar (w := 2 * m) (d := 2) (by omega)
  have hfin_base :
      HasFiniteGradedDim K (fun n : ℕ ↦ M.isDGAlgebra_base.cohomologyGrading (n : ℤ)) :=
    (HasFiniteGradedDim.congr fun n ↦ M.baseCohomologyLinearEquivQuotientPiece n).mp hfin_q
  have hfin_full : HasFiniteGradedDim K (fun n : ℕ ↦ M.isDGAlgebra.cohomologyGrading (n : ℤ)) :=
    (HasFiniteGradedDim.congr fun n ↦ baseToFullOfKZero_cohomology M rfl (n : ℤ)).mp hfin_base
  exact (HasFiniteGradedDim.congr fun n ↦ evenSphereCohomologyLinearEquiv K hm (n : ℤ)).mpr
    hfin_full

/-- Generator dimension and homotopy Euler invariants of the even-sphere Sullivan grading. -/
theorem evenSphere_genGrading_invariants {m : ℕ} (hm : 1 ≤ m) :
    evenGradedDim K (fun n : ℕ ↦
        ((SignedSym.evenSphereEvenGrading K m).prod
          (SignedSym.evenSphereOddGrading K m)).piece (n : ℤ)) = 1 ∧
      oddGradedDim K (fun n : ℕ ↦
        ((SignedSym.evenSphereEvenGrading K m).prod
          (SignedSym.evenSphereOddGrading K m)).piece (n : ℤ)) = 1 ∧
      gradedEulerChar K (fun n : ℕ ↦
        ((SignedSym.evenSphereEvenGrading K m).prod
          (SignedSym.evenSphereOddGrading K m)).piece (n : ℤ)) = 0 := by
  let M := evenSpherePureSullivanData K hm
  refine ⟨?_, ?_, ?_⟩
  · rw [PureSullivanData.evenGradedDim_congr_equiv
        fun n ↦ evenSphereGenGradingLinearEquiv K hm (n : ℤ),
      M.evenGradedDim_genGrading]
    rfl
  · rw [PureSullivanData.oddGradedDim_congr_equiv
        fun n ↦ evenSphereGenGradingLinearEquiv K hm (n : ℤ),
      M.oddGradedDim_genGrading]
    rfl
  · rw [gradedEulerChar_def,
      hilbertPoincarePoly_congr_equiv fun n ↦ evenSphereGenGradingLinearEquiv K hm (n : ℤ),
      ← gradedEulerChar_def, M.gradedEulerChar_genGrading]
    norm_num [M, evenSpherePureSullivanData]

end EvenSphereModel

/-! ### Complex projective space `ℂP^n` pure Sullivan model -/

section ComplexProjModel

variable (K : Type*) [Field K] [Invertible (2 : K)]

/-- Pure regular Sullivan DGA data for complex projective space `ℂP^n`:
`p = 1` (`deg x = 2`), `r = 1` (`deg y = 2n + 1`, `d(y) = x^(n+1)`), `k = 0`. -/
@[expose]
noncomputable def complexProjPureSullivanData (n : ℕ) : PureSullivanData K where
  p := 1
  r := 1
  k := 0
  a := fun _ ↦ 1
  b := fun _ ↦ n + 1
  c := Fin.elim0
  ha := fun _ ↦ le_rfl
  hb := fun _ ↦ by omega
  g := fun _ ↦ MvPolynomial.X 0 ^ (n + 1)
  hg := fun _ ↦ by
    have h := (MvPolynomial.isWeightedHomogeneous_X K (fun _ : Fin 1 ↦ 2 * (1 : ℕ)) 0).pow (n + 1)
    simp only [smul_eq_mul, mul_one] at h
    simpa [mul_comm] using h
  hreg := by
    have hof : List.ofFn (fun _ : Fin 1 ↦ (MvPolynomial.X 0 : MvPolynomial (Fin 1) K) ^ (n + 1)) =
        [MvPolynomial.X 0 ^ (n + 1)] := by simp [List.ofFn_succ]
    rw [hof, RingTheory.Sequence.isWeaklyRegular_singleton_iff]
    intro x y hxy
    exact mul_left_cancel₀ (pow_ne_zero (n + 1) (MvPolynomial.X_ne_zero 0)) hxy

/-- Degreewise linear equivalence between the cohomology of
`SignedSym.isDGAlgebra_complexProjDifferential` and the cohomology of
`(complexProjPureSullivanData K n).isDGAlgebra`. -/
noncomputable def complexProjCohomologyLinearEquiv (n : ℕ) (q : ℤ) :
    (SignedSym.isDGAlgebra_complexProjDifferential (R := K) n).cohomologyGrading q ≃ₗ[K]
      (complexProjPureSullivanData K n).isDGAlgebra.cohomologyGrading q := by
  let Gev := SignedSym.complexProjEvenGrading K
  let Godd := SignedSym.complexProjOddGrading K n
  let Gbase : InternalGrading K ((Fin 1 →₀ K) × (Fin 1 →₀ K)) ℤ :=
    (complexProjPureSullivanData K n).baseGrading
  have hdeg_ev : (2 : ℤ) = 2 * ((1 : ℕ) : ℤ) := by norm_num
  have hdeg_odd : (2 * (n : ℤ) + 1) = 2 * ((n + 1 : ℕ) : ℤ) - 1 := by push_cast; ring
  have hf_hom : LinearMap.IsHomogeneous
      ((unitToFinOne K).prodCongr (unitToFinOne K)).toLinearMap
      (Gev.prod Godd).piece Gbase.piece 0 :=
    isHomogeneous_prodCongr
      (isHomogeneous_unitToFinOne (K := K) hdeg_ev)
      (isHomogeneous_unitToFinOne (K := K) hdeg_odd)
  have hg_hom : LinearMap.IsHomogeneous
      ((unitToFinOne K).prodCongr (unitToFinOne K)).symm.toLinearMap
      Gbase.piece (Gev.prod Godd).piece 0 :=
    isHomogeneous_prodCongr
      (isHomogeneous_unitToFinOne_symm (K := K) hdeg_ev)
      (isHomogeneous_unitToFinOne_symm (K := K) hdeg_odd)
  let f : signedSymPiece (Gev.prod Godd) →ₐᵍ[K] signedSymPiece Gbase :=
    SignedSym.gradedMap (Gev.prod Godd) Gbase _ hf_hom
  let g : signedSymPiece Gbase →ₐᵍ[K] signedSymPiece (Gev.prod Godd) :=
    SignedSym.gradedMap Gbase (Gev.prod Godd) _ hg_hom
  have hgf : ∀ a, g (f a) = a := fun a ↦ by
    have hc : g.toAlgHom.comp f.toAlgHom = AlgHom.id K _ := by
      apply SignedSym.hom_ext
      intro z
      change g (f (SignedSym.generator (Gev.prod Godd) z)) =
        SignedSym.generator (Gev.prod Godd) z
      dsimp only [f, g]
      rw [SignedSym.gradedMap_apply, SignedSym.gradedMap_apply,
        SignedSym.map_generator, SignedSym.map_generator]
      exact congrArg (SignedSym.generator (Gev.prod Godd))
        (((unitToFinOne K).prodCongr (unitToFinOne K)).symm_apply_apply z)
    exact AlgHom.congr_fun hc a
  have hfg : ∀ a, f (g a) = a := fun a ↦ by
    have hc : f.toAlgHom.comp g.toAlgHom = AlgHom.id K _ := by
      apply SignedSym.hom_ext
      intro z
      change f (g (SignedSym.generator Gbase z)) = SignedSym.generator Gbase z
      dsimp only [f, g]
      rw [SignedSym.gradedMap_apply, SignedSym.gradedMap_apply,
        SignedSym.map_generator, SignedSym.map_generator]
      exact congrArg (SignedSym.generator Gbase)
        (((unitToFinOne K).prodCongr (unitToFinOne K)).apply_symm_apply z)
    exact AlgHom.congr_fun hc a
  have hf_gen : ∀ z : (Unit →₀ K) × (Unit →₀ K),
      (complexProjPureSullivanData K n).baseDifferential
          (f (SignedSym.generator (Gev.prod Godd) z)) =
        f (SignedSym.liftDerivation (SignedSym.complexProjDifferential K n)
          (SignedSym.isHomogeneous_complexProjDifferential n) (uzpow_one (-1))
          (SignedSym.generator (Gev.prod Godd) z)) := by
    rintro ⟨u, v⟩
    have hv : v = Finsupp.single () (v ()) := Finsupp.unique_single v
    have hfl : f (SignedSym.generator (Gev.prod Godd) (u, v)) =
        SignedSym.generator Gbase (unitToFinOne K u, unitToFinOne K v) := by
      dsimp only [f]
      rw [SignedSym.gradedMap_apply, SignedSym.map_generator]
      rfl
    have hfr : f (SignedSym.generator (Gev.prod Godd) (Finsupp.single () 1, 0)) =
        SignedSym.generator Gbase (Finsupp.single 0 1, 0) := by
      dsimp only [f]
      rw [SignedSym.gradedMap_apply, SignedSym.map_generator]
      congr 1
      apply Prod.ext <;> simp [unitToFinOne_apply]
    rw [hfl, SignedSym.liftDerivation_generator, SignedSym.complexProjDifferential_apply, hv,
      SignedSym.complexProjOddMap_single]
    have hrhs : f (SignedSym.inl Gev Godd
        (v () • SignedSym.generator Gev (Finsupp.single () 1) ^ (n + 1))) =
        v () • SignedSym.generator Gbase (Finsupp.single 0 1, 0) ^ (n + 1) := by
      simp only [map_smul, map_pow, SignedSym.inl_generator, hfr]
    rw [hrhs]
    change SignedSym.liftDerivation (complexProjPureSullivanData K n).baseGeneratorDiff
        (complexProjPureSullivanData K n).isHomogeneous_baseGeneratorDiff (uzpow_one (-1))
        (SignedSym.generator (complexProjPureSullivanData K n).baseGrading
          (unitToFinOne K u, unitToFinOne K (Finsupp.single () (v ())))) =
      v () • SignedSym.generator Gbase (Finsupp.single 0 1, 0) ^ (n + 1)
    rw [SignedSym.liftDerivation_generator]
    change SignedSym.inl (complexProjPureSullivanData K n).evenGrading
        (complexProjPureSullivanData K n).relGrading
        ((complexProjPureSullivanData K n).baseRelMap
          (unitToFinOne K (Finsupp.single () (v ())))) =
      v () • SignedSym.generator Gbase (Finsupp.single 0 1, 0) ^ (n + 1)
    have hunit : unitToFinOne K (Finsupp.single () (v ())) = Finsupp.single 0 (v ()) := by
      simp [unitToFinOne_apply]
    rw [hunit]
    change SignedSym.inl (complexProjPureSullivanData K n).evenGrading
        (complexProjPureSullivanData K n).relGrading
        (Finsupp.linearCombination K
          (fun j : Fin 1 ↦ pureEvenPolyEquiv K (complexProjPureSullivanData K n).a
            ((complexProjPureSullivanData K n).g j))
          (Finsupp.single 0 (v ()))) = _
    rw [Finsupp.linearCombination_single]
    change SignedSym.inl (pureEvenGrading K (fun _ : Fin 1 ↦ 1))
        (pureRelGrading K (fun _ : Fin 1 ↦ n + 1))
        (v () • pureEvenPolyEquiv K (fun _ : Fin 1 ↦ 1)
          ((MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) K) ^ (n + 1))) =
      v () • SignedSym.generator Gbase (Finsupp.single 0 1, 0) ^ (n + 1)
    simp only [map_smul, map_pow, pureEvenPolyEquiv_X, SignedSym.inl_generator]
    rfl
  let φ : DGAlgHom (SignedSym.isDGAlgebra_complexProjDifferential (R := K) n)
      (complexProjPureSullivanData K n).isDGAlgebra_base :=
    { toGradedAlgHom := f
      map_d' := fun a ↦ SignedSym.apply_map_eq_map_apply_of_leibniz
        (fun ha b ↦ (SignedSym.isDGAlgebra_complexProjDifferential (R := K) n).leibniz ha b)
        (fun ha b ↦ (complexProjPureSullivanData K n).isDGAlgebra_base.leibniz ha b) f hf_gen a }
  let ψ : DGAlgHom (complexProjPureSullivanData K n).isDGAlgebra_base
      (SignedSym.isDGAlgebra_complexProjDifferential (R := K) n) :=
    { toGradedAlgHom := g
      map_d' := fun a ↦ by
        have h := φ.map_d (g a)
        change (complexProjPureSullivanData K n).baseDifferential (f (g a)) =
          f (SignedSym.liftDerivation (SignedSym.complexProjDifferential K n)
            (SignedSym.isHomogeneous_complexProjDifferential n) (uzpow_one (-1)) (g a)) at h
        rw [hfg a] at h
        have hg_eq := congrArg g h
        rw [hgf] at hg_eq
        exact hg_eq.symm }
  exact (cohomologyGradingLinearEquivOfDGAlgEquiv φ ψ
    (DGAlgHom.ext fun a ↦ by rw [DGAlgHom.comp_apply, DGAlgHom.id_apply]; exact hfg a)
    (DGAlgHom.ext fun a ↦ by rw [DGAlgHom.comp_apply, DGAlgHom.id_apply]; exact hgf a) q).trans
      (baseToFullOfKZero_cohomology (complexProjPureSullivanData K n) rfl q)

/-- Degreewise linear equivalence between the generator space of the `ℂP^n` Sullivan algebra and
`(complexProjPureSullivanData K n).genGrading`. -/
noncomputable def complexProjGenGradingLinearEquiv (n : ℕ) (q : ℤ) :
    ((SignedSym.complexProjEvenGrading K).prod
      (SignedSym.complexProjOddGrading K n)).piece q ≃ₗ[K]
      (complexProjPureSullivanData K n).genGrading.piece q := by
  let M := complexProjPureSullivanData K n
  have hdeg_ev : (2 : ℤ) = 2 * ((1 : ℕ) : ℤ) := by norm_num
  have hdeg_odd : (2 * (n : ℤ) + 1) = 2 * ((n + 1 : ℕ) : ℤ) - 1 := by push_cast; ring
  exact (pairEquivPiece (K := K) (d₁ := (2 : ℤ)) (d₂ := 2 * (n : ℤ) + 1)
    (e₁ := 2 * ((1 : ℕ) : ℤ)) (e₂ := 2 * ((n + 1 : ℕ) : ℤ) - 1) hdeg_ev hdeg_odd q).trans
      (baseToFullOfKZero_genGrading M rfl q)

/-- The cohomology of the `ℂP^n` Sullivan algebra `SignedSym.isDGAlgebra_complexProjDifferential`
has finite graded dimension over `K`. -/
theorem hasFiniteGradedDim_cohomology_complexProj (n : ℕ) :
    HasFiniteGradedDim K (fun d : ℕ ↦
      (SignedSym.isDGAlgebra_complexProjDifferential (R := K) n).cohomologyGrading (d : ℤ)) := by
  let M := complexProjPureSullivanData K n
  have hfin_q : HasFiniteGradedDim K (fun d : ℕ ↦
      GradedAlgebra.quotientPiece
        (MvPolynomial.weightedHomogeneousSubmodule K (fun i ↦ 2 * M.a i))
        (Ideal.ofList (List.ofFn M.g)) d) := by
    have hof : List.ofFn M.g = [(MvPolynomial.X 0 : MvPolynomial (Fin 1) K) ^ (n + 1)] := by
      simp [M, complexProjPureSullivanData, List.ofFn_succ]
    rw [hof]
    exact hasFiniteGradedDim_quotientPiece_oneVar (w := 2 * 1) (d := n + 1) (by omega)
  have hfin_base :
      HasFiniteGradedDim K (fun d : ℕ ↦ M.isDGAlgebra_base.cohomologyGrading (d : ℤ)) :=
    (HasFiniteGradedDim.congr fun d ↦ M.baseCohomologyLinearEquivQuotientPiece d).mp hfin_q
  have hfin_full : HasFiniteGradedDim K (fun d : ℕ ↦ M.isDGAlgebra.cohomologyGrading (d : ℤ)) :=
    (HasFiniteGradedDim.congr fun d ↦ baseToFullOfKZero_cohomology M rfl (d : ℤ)).mp hfin_base
  exact (HasFiniteGradedDim.congr fun d ↦ complexProjCohomologyLinearEquiv K n (d : ℤ)).mpr
    hfin_full

/-- Generator dimension and homotopy Euler invariants of the `ℂP^n` Sullivan grading. -/
theorem complexProj_genGrading_invariants (n : ℕ) :
    evenGradedDim K (fun d : ℕ ↦
        ((SignedSym.complexProjEvenGrading K).prod
          (SignedSym.complexProjOddGrading K n)).piece (d : ℤ)) = 1 ∧
      oddGradedDim K (fun d : ℕ ↦
        ((SignedSym.complexProjEvenGrading K).prod
          (SignedSym.complexProjOddGrading K n)).piece (d : ℤ)) = 1 ∧
      gradedEulerChar K (fun d : ℕ ↦
        ((SignedSym.complexProjEvenGrading K).prod
          (SignedSym.complexProjOddGrading K n)).piece (d : ℤ)) = 0 := by
  let M := complexProjPureSullivanData K n
  refine ⟨?_, ?_, ?_⟩
  · rw [PureSullivanData.evenGradedDim_congr_equiv
        fun d ↦ complexProjGenGradingLinearEquiv K n (d : ℤ),
      M.evenGradedDim_genGrading]
    rfl
  · rw [PureSullivanData.oddGradedDim_congr_equiv
        fun d ↦ complexProjGenGradingLinearEquiv K n (d : ℤ),
      M.oddGradedDim_genGrading]
    rfl
  · rw [gradedEulerChar_def,
      hilbertPoincarePoly_congr_equiv fun d ↦ complexProjGenGradingLinearEquiv K n (d : ℤ),
      ← gradedEulerChar_def, M.gradedEulerChar_genGrading]
    norm_num [M, complexProjPureSullivanData]

end ComplexProjModel

/-! ### Bundled free CDGAs and finite iterated Sullivan tensor products -/

/-- A bundled differential graded algebra `(SignedSym grading, diff)` on an internally `ℤ`-graded
`K`-module `Space`. -/
structure SignedSymDGAData (K : Type u) [CommRing K] where
  /-- Underlying generator module `V`. -/
  Space : Type u
  /-- Additive group structure on `V`. -/
  instAddCommGroup : AddCommGroup Space
  /-- `K`-module structure on `V`. -/
  instModule : Module K Space
  /-- Internal `ℤ`-grading on `V`. -/
  grading : InternalGrading K Space ℤ
  /-- Differential on `SignedSym grading`. -/
  diff : SignedSym grading →ₗ[K] SignedSym grading
  /-- Proof that `(signedSymPiece grading, diff)` is a differential graded algebra. -/
  isDGAlgebra : IsDGAlgebra (signedSymPiece grading) diff

attribute [instance] SignedSymDGAData.instAddCommGroup SignedSymDGAData.instModule

namespace SignedSymDGAData

/-- Trivial (unit) free CDGA `Λ(0) ≅ K` with zero differential. -/
@[expose]
noncomputable def unit (K : Type u) [CommRing K] : SignedSymDGAData K where
  Space := Fin 0 →₀ K
  instAddCommGroup := inferInstance
  instModule := inferInstance
  grading := pureExtGrading K Fin.elim0
  diff := 0
  isDGAlgebra := isDGAlgebra_zero _

/-- Binary Sullivan tensor product `(SignedSym (D₁.grading.prod D₂.grading), d₁ ⊗ 1 + 1 ⊗ d₂)`. -/
@[expose]
noncomputable def prod {K : Type u} [CommRing K]
    (D₁ D₂ : SignedSymDGAData K) : SignedSymDGAData K where
  Space := D₁.Space × D₂.Space
  instAddCommGroup := inferInstance
  instModule := inferInstance
  grading := D₁.grading.prod D₂.grading
  diff := SignedSym.prodDifferential D₁.grading D₂.grading D₁.diff D₂.diff
  isDGAlgebra := SignedSym.isDGAlgebra_prodDifferential D₁.isDGAlgebra D₂.isDGAlgebra

variable {K : Type u} [Field K]

theorem cohomology_prod_eq_bot_of_neg (D₁ D₂ : SignedSymDGAData K)
    (h₁ : ∀ q : ℤ, q < 0 → D₁.isDGAlgebra.cohomologyGrading q = ⊥)
    (h₂ : ∀ q : ℤ, q < 0 → D₂.isDGAlgebra.cohomologyGrading q = ⊥)
    {q : ℤ} (hq : q < 0) :
    (D₁.prod D₂).isDGAlgebra.cohomologyGrading q = ⊥ :=
  cohomologyGrading_prodDifferential_eq_bot_of_neg D₁.isDGAlgebra D₂.isDGAlgebra h₁ h₂ hq

theorem hasFiniteGradedDim_cohomology_prod (D₁ D₂ : SignedSymDGAData K)
    (h₁ : ∀ q : ℤ, q < 0 → D₁.isDGAlgebra.cohomologyGrading q = ⊥)
    (h₂ : ∀ q : ℤ, q < 0 → D₂.isDGAlgebra.cohomologyGrading q = ⊥)
    (hf₁ : HasFiniteGradedDim K (fun n : ℕ ↦ D₁.isDGAlgebra.cohomologyGrading (n : ℤ)))
    (hf₂ : HasFiniteGradedDim K (fun n : ℕ ↦ D₂.isDGAlgebra.cohomologyGrading (n : ℤ))) :
    HasFiniteGradedDim K (fun n : ℕ ↦ (D₁.prod D₂).isDGAlgebra.cohomologyGrading (n : ℤ)) :=
  hasFiniteGradedDim_cohomology_prodDifferential D₁.isDGAlgebra D₂.isDGAlgebra h₁ h₂ hf₁ hf₂

theorem hilbertPoincarePoly_cohomology_prod (D₁ D₂ : SignedSymDGAData K)
    (h₁ : ∀ q : ℤ, q < 0 → D₁.isDGAlgebra.cohomologyGrading q = ⊥)
    (h₂ : ∀ q : ℤ, q < 0 → D₂.isDGAlgebra.cohomologyGrading q = ⊥)
    (hf₁ : HasFiniteGradedDim K (fun n : ℕ ↦ D₁.isDGAlgebra.cohomologyGrading (n : ℤ)))
    (hf₂ : HasFiniteGradedDim K (fun n : ℕ ↦ D₂.isDGAlgebra.cohomologyGrading (n : ℤ))) :
    hilbertPoincarePoly K (fun n : ℕ ↦ (D₁.prod D₂).isDGAlgebra.cohomologyGrading (n : ℤ)) =
      hilbertPoincarePoly K (fun n : ℕ ↦ D₁.isDGAlgebra.cohomologyGrading (n : ℤ)) *
        hilbertPoincarePoly K (fun n : ℕ ↦ D₂.isDGAlgebra.cohomologyGrading (n : ℤ)) :=
  hilbertPoincarePoly_cohomology_prodDifferential D₁.isDGAlgebra D₂.isDGAlgebra h₁ h₂ hf₁ hf₂

theorem hasFiniteGradedDim_grading_prod (D₁ D₂ : SignedSymDGAData K)
    (hf₁ : HasFiniteGradedDim K (fun n : ℕ ↦ D₁.grading.piece (n : ℤ)))
    (hf₂ : HasFiniteGradedDim K (fun n : ℕ ↦ D₂.grading.piece (n : ℤ))) :
    HasFiniteGradedDim K (fun n : ℕ ↦ (D₁.prod D₂).grading.piece (n : ℤ)) :=
  (HasFiniteGradedDim.congr fun n ↦
    PureSullivanData.prodPieceLinearEquiv D₁.grading D₂.grading (n : ℤ)).mpr
      (HasFiniteGradedDim.prod hf₁ hf₂)

theorem evenGradedDim_grading_prod (D₁ D₂ : SignedSymDGAData K)
    (hf₁ : HasFiniteGradedDim K (fun n : ℕ ↦ D₁.grading.piece (n : ℤ)))
    (hf₂ : HasFiniteGradedDim K (fun n : ℕ ↦ D₂.grading.piece (n : ℤ))) :
    evenGradedDim K (fun n : ℕ ↦ (D₁.prod D₂).grading.piece (n : ℤ)) =
      evenGradedDim K (fun n : ℕ ↦ D₁.grading.piece (n : ℤ)) +
        evenGradedDim K (fun n : ℕ ↦ D₂.grading.piece (n : ℤ)) :=
  (PureSullivanData.evenGradedDim_congr_equiv
      (fun n ↦ PureSullivanData.prodPieceLinearEquiv D₁.grading D₂.grading (n : ℤ))).trans
    (evenGradedDim_prod hf₁ hf₂)

theorem oddGradedDim_grading_prod (D₁ D₂ : SignedSymDGAData K)
    (hf₁ : HasFiniteGradedDim K (fun n : ℕ ↦ D₁.grading.piece (n : ℤ)))
    (hf₂ : HasFiniteGradedDim K (fun n : ℕ ↦ D₂.grading.piece (n : ℤ))) :
    oddGradedDim K (fun n : ℕ ↦ (D₁.prod D₂).grading.piece (n : ℤ)) =
      oddGradedDim K (fun n : ℕ ↦ D₁.grading.piece (n : ℤ)) +
        oddGradedDim K (fun n : ℕ ↦ D₂.grading.piece (n : ℤ)) :=
  (PureSullivanData.oddGradedDim_congr_equiv
      (fun n ↦ PureSullivanData.prodPieceLinearEquiv D₁.grading D₂.grading (n : ℤ))).trans
    (oddGradedDim_prod hf₁ hf₂)

private theorem subsingleton_unit_piece (n : ℕ) :
    Subsingleton ((SignedSymDGAData.unit K).grading.piece (n : ℤ)) := by
  dsimp [SignedSymDGAData.unit]
  infer_instance

theorem hasFiniteGradedDim_grading_unit :
    HasFiniteGradedDim K (fun n : ℕ ↦ (SignedSymDGAData.unit K).grading.piece (n : ℤ)) := by
  have : ∀ n : ℕ, Module.Finite K ((SignedSymDGAData.unit K).grading.piece (n : ℤ)) :=
    fun n ↦ have := subsingleton_unit_piece (K := K) n; inferInstance
  exact HasFiniteGradedDim.of_gt_subsingleton (N := 0)
    (fun n _ ↦ subsingleton_unit_piece (K := K) n)

theorem evenGradedDim_grading_unit :
    evenGradedDim K (fun n : ℕ ↦ (SignedSymDGAData.unit K).grading.piece (n : ℤ)) = 0 := by
  have hzero : ∀ n : ℕ,
      Module.finrank K ((SignedSymDGAData.unit K).grading.piece (n : ℤ)) = 0 :=
    fun n ↦ have := subsingleton_unit_piece (K := K) n; Module.finrank_zero_of_subsingleton
  rw [evenGradedDim_eq_sum_range (N := 0) (fun n _ ↦ hzero n)]
  simp [hzero]

theorem oddGradedDim_grading_unit :
    oddGradedDim K (fun n : ℕ ↦ (SignedSymDGAData.unit K).grading.piece (n : ℤ)) = 0 := by
  have hzero : ∀ n : ℕ,
      Module.finrank K ((SignedSymDGAData.unit K).grading.piece (n : ℤ)) = 0 :=
    fun n ↦ have := subsingleton_unit_piece (K := K) n; Module.finrank_zero_of_subsingleton
  rw [oddGradedDim_eq_sum_range (N := 0) (fun n _ ↦ hzero n)]
  simp [hzero]

end SignedSymDGAData

namespace PureSullivanData

variable {K : Type u} [Field K] [Invertible (2 : K)]

/-- View a pure regular Sullivan DGA `M : PureSullivanData K` as a `SignedSymDGAData K`. -/
@[expose]
noncomputable def toSignedSymDGAData (M : PureSullivanData K) : SignedSymDGAData K where
  Space := ((Fin M.p →₀ K) × (Fin M.r →₀ K)) × (Fin M.k →₀ K)
  instAddCommGroup := inferInstance
  instModule := inferInstance
  grading := M.genGrading
  diff := M.differential
  isDGAlgebra := M.isDGAlgebra

/-- Finite iterated Sullivan tensor-product DGA `⨂_{s : Fin m} M s` of a finite family of pure
regular Sullivan DGAs. -/
@[expose]
noncomputable def tensorFin : ∀ {m : ℕ}, (Fin m → PureSullivanData K) → SignedSymDGAData K
  | 0, _ => SignedSymDGAData.unit K
  | m + 1, M =>
      (tensorFin (fun i : Fin m ↦ M i.castSucc)).prod (M (Fin.last m)).toSignedSymDGAData

/-- Negative-degree cohomology of `tensorFin M` vanishes. -/
theorem cohomology_tensorFin_eq_bot_of_neg :
    ∀ {m : ℕ} (M : Fin m → PureSullivanData K) {q : ℤ}, q < 0 →
      (tensorFin M).isDGAlgebra.cohomologyGrading q = ⊥
  | 0, _, _, hq => cohomologyGrading_pureExt_eq_bot_of_neg Fin.elim0 hq
  | m + 1, M, _, hq =>
      SignedSymDGAData.cohomology_prod_eq_bot_of_neg
        (tensorFin (fun i : Fin m ↦ M i.castSucc)) (M (Fin.last m)).toSignedSymDGAData
        (fun _ hp ↦ cohomology_tensorFin_eq_bot_of_neg (fun i : Fin m ↦ M i.castSucc) hp)
        (fun _ hp ↦ (M (Fin.last m)).cohomology_eq_bot_of_neg hp) hq

/-- If each pure Sullivan factor has finite graded cohomology dimension, so does `tensorFin M`. -/
theorem hasFiniteGradedDim_cohomology_tensorFin :
    ∀ {m : ℕ} (M : Fin m → PureSullivanData K),
      (∀ s, HasFiniteGradedDim K (fun n : ℕ ↦ (M s).isDGAlgebra.cohomologyGrading (n : ℤ))) →
      HasFiniteGradedDim K (fun n : ℕ ↦ (tensorFin M).isDGAlgebra.cohomologyGrading (n : ℤ))
  | 0, _, _ => hasFiniteGradedDim_cohomology_pureExt Fin.elim0
  | m + 1, M, hfin =>
      SignedSymDGAData.hasFiniteGradedDim_cohomology_prod
        (tensorFin (fun i : Fin m ↦ M i.castSucc)) (M (Fin.last m)).toSignedSymDGAData
        (fun _ hp ↦ cohomology_tensorFin_eq_bot_of_neg (fun i : Fin m ↦ M i.castSucc) hp)
        (fun _ hp ↦ (M (Fin.last m)).cohomology_eq_bot_of_neg hp)
        (hasFiniteGradedDim_cohomology_tensorFin (fun i : Fin m ↦ M i.castSucc)
          (fun i ↦ hfin i.castSucc))
        (hfin (Fin.last m))

/-- Künneth multiplicativity of the cohomology Hilbert–Poincaré polynomial of `tensorFin M`. -/
theorem hilbertPoincarePoly_cohomology_tensorFin :
    ∀ {m : ℕ} (M : Fin m → PureSullivanData K),
      (∀ s, HasFiniteGradedDim K (fun n : ℕ ↦ (M s).isDGAlgebra.cohomologyGrading (n : ℤ))) →
      hilbertPoincarePoly K (fun n : ℕ ↦ (tensorFin M).isDGAlgebra.cohomologyGrading (n : ℤ)) =
        ∏ s : Fin m, hilbertPoincarePoly K
          (fun n : ℕ ↦ (M s).isDGAlgebra.cohomologyGrading (n : ℤ))
  | 0, _, _ =>
      (hilbertPoincarePoly_cohomology_pureExt (K := K) Fin.elim0).trans (by simp)
  | m + 1, M, hfin => by
      have hprev := hasFiniteGradedDim_cohomology_tensorFin (fun i : Fin m ↦ M i.castSucc)
        (fun i ↦ hfin i.castSucc)
      have hstep :
          hilbertPoincarePoly K
              (fun n : ℕ ↦ (tensorFin M).isDGAlgebra.cohomologyGrading (n : ℤ)) =
            hilbertPoincarePoly K (fun n : ℕ ↦
                (tensorFin (fun i : Fin m ↦ M i.castSucc)).isDGAlgebra.cohomologyGrading (n : ℤ)) *
              hilbertPoincarePoly K
                (fun n : ℕ ↦ (M (Fin.last m)).isDGAlgebra.cohomologyGrading (n : ℤ)) :=
        SignedSymDGAData.hilbertPoincarePoly_cohomology_prod
          (tensorFin (fun i : Fin m ↦ M i.castSucc)) (M (Fin.last m)).toSignedSymDGAData
          (fun _ hp ↦ cohomology_tensorFin_eq_bot_of_neg (fun i : Fin m ↦ M i.castSucc) hp)
          (fun _ hp ↦ (M (Fin.last m)).cohomology_eq_bot_of_neg hp) hprev (hfin (Fin.last m))
      have hih := hilbertPoincarePoly_cohomology_tensorFin (fun i : Fin m ↦ M i.castSucc)
        (fun i ↦ hfin i.castSucc)
      exact hstep.trans
        ((congrArg (· * _) hih).trans
          (Fin.prod_univ_castSucc (fun s : Fin (m + 1) ↦
            hilbertPoincarePoly K
              (fun n : ℕ ↦ (M s).isDGAlgebra.cohomologyGrading (n : ℤ)))).symm)

/-- Multiplicativity of the cohomological Euler characteristic on `tensorFin M`. -/
theorem gradedEulerChar_cohomology_tensorFin {m : ℕ} (M : Fin m → PureSullivanData K)
    (hfin : ∀ s, HasFiniteGradedDim K (fun n : ℕ ↦ (M s).isDGAlgebra.cohomologyGrading (n : ℤ))) :
    gradedEulerChar K (fun n : ℕ ↦ (tensorFin M).isDGAlgebra.cohomologyGrading (n : ℤ)) =
      ∏ s : Fin m, gradedEulerChar K
        (fun n : ℕ ↦ (M s).isDGAlgebra.cohomologyGrading (n : ℤ)) := by
  simp only [gradedEulerChar_def]
  rw [hilbertPoincarePoly_cohomology_tensorFin M hfin, Polynomial.eval_prod]

/-- The generator space of `tensorFin M` has finite graded dimension. -/
theorem hasFiniteGradedDim_tensorFin :
    ∀ {m : ℕ} (M : Fin m → PureSullivanData K),
      HasFiniteGradedDim K (fun n : ℕ ↦ (tensorFin M).grading.piece (n : ℤ))
  | 0, _ => SignedSymDGAData.hasFiniteGradedDim_grading_unit
  | m + 1, M =>
      SignedSymDGAData.hasFiniteGradedDim_grading_prod
        (tensorFin (fun i : Fin m ↦ M i.castSucc)) (M (Fin.last m)).toSignedSymDGAData
        (hasFiniteGradedDim_tensorFin (fun i : Fin m ↦ M i.castSucc))
        (M (Fin.last m)).hasFiniteGradedDim_genGrading

/-- Additivity of the even-degree generator dimension on `tensorFin M`. -/
theorem evenGradedDim_tensorFin :
    ∀ {m : ℕ} (M : Fin m → PureSullivanData K),
      evenGradedDim K (fun n : ℕ ↦ (tensorFin M).grading.piece (n : ℤ)) =
        ∑ s : Fin m, evenGradedDim K (fun n : ℕ ↦ (M s).genGrading.piece (n : ℤ))
  | 0, _ => SignedSymDGAData.evenGradedDim_grading_unit.trans (by simp)
  | m + 1, M => by
      have hstep :
          evenGradedDim K (fun n : ℕ ↦ (tensorFin M).grading.piece (n : ℤ)) =
            evenGradedDim K
                (fun n : ℕ ↦ (tensorFin (fun i : Fin m ↦ M i.castSucc)).grading.piece (n : ℤ)) +
              evenGradedDim K (fun n : ℕ ↦ (M (Fin.last m)).genGrading.piece (n : ℤ)) :=
        SignedSymDGAData.evenGradedDim_grading_prod
          (tensorFin (fun i : Fin m ↦ M i.castSucc)) (M (Fin.last m)).toSignedSymDGAData
          (hasFiniteGradedDim_tensorFin (fun i : Fin m ↦ M i.castSucc))
          (M (Fin.last m)).hasFiniteGradedDim_genGrading
      have hih := evenGradedDim_tensorFin (fun i : Fin m ↦ M i.castSucc)
      exact hstep.trans (by rw [hih, Fin.sum_univ_castSucc])

/-- Additivity of the odd-degree generator dimension on `tensorFin M`. -/
theorem oddGradedDim_tensorFin :
    ∀ {m : ℕ} (M : Fin m → PureSullivanData K),
      oddGradedDim K (fun n : ℕ ↦ (tensorFin M).grading.piece (n : ℤ)) =
        ∑ s : Fin m, oddGradedDim K (fun n : ℕ ↦ (M s).genGrading.piece (n : ℤ))
  | 0, _ => SignedSymDGAData.oddGradedDim_grading_unit.trans (by simp)
  | m + 1, M => by
      have hstep :
          oddGradedDim K (fun n : ℕ ↦ (tensorFin M).grading.piece (n : ℤ)) =
            oddGradedDim K
                (fun n : ℕ ↦ (tensorFin (fun i : Fin m ↦ M i.castSucc)).grading.piece (n : ℤ)) +
              oddGradedDim K (fun n : ℕ ↦ (M (Fin.last m)).genGrading.piece (n : ℤ)) :=
        SignedSymDGAData.oddGradedDim_grading_prod
          (tensorFin (fun i : Fin m ↦ M i.castSucc)) (M (Fin.last m)).toSignedSymDGAData
          (hasFiniteGradedDim_tensorFin (fun i : Fin m ↦ M i.castSucc))
          (M (Fin.last m)).hasFiniteGradedDim_genGrading
      have hih := oddGradedDim_tensorFin (fun i : Fin m ↦ M i.castSucc)
      exact hstep.trans (by rw [hih, Fin.sum_univ_castSucc])

/-- Additivity of the homotopy Euler characteristic on `tensorFin M`. -/
theorem gradedEulerChar_tensorFin {m : ℕ} (M : Fin m → PureSullivanData K) :
    gradedEulerChar K (fun n : ℕ ↦ (tensorFin M).grading.piece (n : ℤ)) =
      ∑ s : Fin m, gradedEulerChar K (fun n : ℕ ↦ (M s).genGrading.piece (n : ℤ)) := by
  rw [gradedEulerChar_eq_evenGradedDim_sub_oddGradedDim (hasFiniteGradedDim_tensorFin M),
    evenGradedDim_tensorFin, oddGradedDim_tensorFin,
    Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [gradedEulerChar_eq_evenGradedDim_sub_oddGradedDim (M s).hasFiniteGradedDim_genGrading]

end PureSullivanData

end TauCeti
