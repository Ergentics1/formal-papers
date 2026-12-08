module

public import PaperLib.RingTheory.Derivation.Simple
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import TauCeti.RingTheory.Spectrum.Prime.GenericFreeness

/-!
# Constant Subrings, Conjugation, Linear Disjointness, and Constant Rigidity

Constant-field and differential-algebra infrastructure building on
`PaperLib.RingTheory.Derivation.Simple`: viewing a derivation as a derivation over its constant
subring, conjugating derivations along algebra isomorphisms, simplicity of differential fields,
linear disjointness of constants over a differential base field, generic-freeness constant rigidity
(Seidenberg's no-new-constants theorem for finitely generated simple differential domains over an
algebraically closed constant field), and the polynomial constant subring characterization.

## Main declarations

* `Derivation.toConstantSubring`, `PaperLib.DifferentialGalois.conjAlgEquiv`,
  `Derivation.isSimpleDifferentialRing_of_field`.
* `Derivation.constantRingHom`, `Derivation.constantAlgebra`, `Derivation.constantToRingLinearMap`,
  `Derivation.constantTensorMul`, `Derivation.linearIndependent_constants_of_extends`,
  `Derivation.constantTensorMul_injective`.
* `Derivation.IsSimpleDifferentialRing.mem_range_constantSubfield_of_finiteType`.
* `Polynomial.constantSubring_derivative'`.
-/

@[expose] public section

namespace Derivation

section ConstantRing
variable {k R : Type*} [CommSemiring k] [CommRing R] [Algebra k R]

/-- Views `D : Derivation k R R` as a `D.constantSubring`-derivation on `R`. -/
def toConstantSubring (D : Derivation k R R) : Derivation D.constantSubring R R where
  toFun := D
  map_add' := D.map_add
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' := D.leibniz
  map_smul' c x := by
    change D ((c : R) * x) = (c : R) • D x
    rw [D.leibniz, mem_constantSubring_iff.mp c.2, smul_zero, add_zero]

/-- Evaluating `D.toConstantSubring` agrees with `D`. -/
@[simp, grind =] theorem toConstantSubring_apply (D : Derivation k R R) (x : R) :
    D.toConstantSubring x = D x := rfl

end ConstantRing

end Derivation

namespace PaperLib.DifferentialGalois

section ConjAlgEquiv
variable {k R₁ R₂ R₃ : Type*} [CommSemiring k] [CommSemiring R₁] [CommSemiring R₂]
  [CommSemiring R₃] [Algebra k R₁] [Algebra k R₂] [Algebra k R₃]

/-- Conjugates a `k`-derivation `D` on `R₁` along a `k`-algebra isomorphism `e : R₁ ≃ₐ[k] R₂`
to obtain the transported derivation `x ↦ e (D (e.symm x))` on `R₂`. -/
def conjAlgEquiv (e : R₁ ≃ₐ[k] R₂) (D : Derivation k R₁ R₁) : Derivation k R₂ R₂ where
  __ := e.toLinearMap.comp (D.toLinearMap.comp e.symm.toLinearMap)
  map_one_eq_zero' := by simp
  leibniz' x y := by
    change e (D (e.symm (x * y))) = x * e (D (e.symm y)) + y * e (D (e.symm x))
    rw [map_mul, D.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
      e.apply_symm_apply, e.apply_symm_apply]

/-- Evaluation formula for `conjAlgEquiv e D` at `x : R₂`. -/
@[simp, grind =] theorem conjAlgEquiv_apply (e : R₁ ≃ₐ[k] R₂) (D : Derivation k R₁ R₁) (x : R₂) :
    conjAlgEquiv e D x = e (D (e.symm x)) := rfl

/-- Conjugating a derivation by `AlgEquiv.refl` returns the same derivation. -/
@[simp] theorem conjAlgEquiv_refl (D : Derivation k R₁ R₁) :
    conjAlgEquiv (AlgEquiv.refl : R₁ ≃ₐ[k] R₁) D = D := by
  ext x; rfl

/-- Conjugating along a composite equivalence `e₁.trans e₂` composes the two conjugations. -/
theorem conjAlgEquiv_trans (e₁ : R₁ ≃ₐ[k] R₂) (e₂ : R₂ ≃ₐ[k] R₃) (D : Derivation k R₁ R₁) :
    conjAlgEquiv (e₁.trans e₂) D = conjAlgEquiv e₂ (conjAlgEquiv e₁ D) := by
  ext x; rfl

end ConjAlgEquiv

end PaperLib.DifferentialGalois

namespace Derivation

/-- Every field `K` equipped with any derivation `D : Derivation k K K` is simple differential. -/
theorem isSimpleDifferentialRing_of_field {k K : Type*} [CommSemiring k] [Field K] [Algebra k K]
    (D : Derivation k K K) : D.IsSimpleDifferentialRing :=
  isSimpleDifferentialRing_iff.mpr ⟨inferInstance, fun _ _ ↦ Ideal.eq_bot_or_top _⟩

section LinearDisjointness
open scoped TensorProduct
variable {k F R : Type*} [CommSemiring k] [Field F] [CommRing R] [Algebra k F] [Algebra k R]
  [Algebra F R]

/-- Canonical ring map `D_F.constantSubfield →+* D_R.constantSubring` when `D_R` extends `D_F`. -/
def constantRingHom {D_F : Derivation k F F} {D_R : Derivation k R R}
    (h_ext : ∀ f : F, D_R (algebraMap F R f) = algebraMap F R (D_F f)) :
    D_F.constantSubfield →+* D_R.constantSubring :=
  ((algebraMap F R).comp D_F.constantSubfield.subtype).codRestrict D_R.constantSubring fun c ↦ by
    rw [mem_constantSubring_iff, RingHom.comp_apply, Subfield.coe_subtype, h_ext,
      mem_constantSubfield_iff.mp c.2, map_zero]

/-- Coercion of `constantRingHom h_ext c` to `R` equals `algebraMap F R (c : F)`. -/
@[simp, grind =] theorem coe_constantRingHom_apply {D_F : Derivation k F F} {D_R : Derivation k R R}
    (h_ext : ∀ f : F, D_R (algebraMap F R f) = algebraMap F R (D_F f)) (c : D_F.constantSubfield) :
    (constantRingHom h_ext c : R) = algebraMap F R (c : F) := rfl

/-- `D_R.constantSubring` as an algebra over `D_F.constantSubfield` via `constantRingHom h_ext`. -/
@[instance_reducible]
def constantAlgebra {D_F : Derivation k F F} {D_R : Derivation k R R}
    (h_ext : ∀ f : F, D_R (algebraMap F R f) = algebraMap F R (D_F f)) :
    Algebra D_F.constantSubfield D_R.constantSubring := (constantRingHom h_ext).toAlgebra

/-- The `D_F.constantSubfield`-linear inclusion `D_R.constantSubring →ₗ[D_F.constantSubfield] R`. -/
def constantToRingLinearMap {D_F : Derivation k F F} {D_R : Derivation k R R}
    (h_ext : ∀ f : F, D_R (algebraMap F R f) = algebraMap F R (D_F f)) :
    let _ : Algebra D_F.constantSubfield D_R.constantSubring := constantAlgebra h_ext
    D_R.constantSubring →ₗ[D_F.constantSubfield] R :=
  let _ : Algebra D_F.constantSubfield D_R.constantSubring := constantAlgebra h_ext
  { toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun c₀ x ↦ by
      change (constantRingHom h_ext c₀ * x : D_R.constantSubring).1 = (c₀ : F) • (x : R)
      rw [Subring.coe_mul, coe_constantRingHom_apply, Algebra.smul_def] }

/-- Applying `constantToRingLinearMap h_ext` to `c` returns `(c : R)`. -/
@[simp] theorem constantToRingLinearMap_apply {D_F : Derivation k F F} {D_R : Derivation k R R}
    (h_ext : ∀ f : F, D_R (algebraMap F R f) = algebraMap F R (D_F f)) (c : D_R.constantSubring) :
    let _ : Algebra D_F.constantSubfield D_R.constantSubring := constantAlgebra h_ext
    constantToRingLinearMap h_ext c = (c : R) := rfl

/-- The `F`-linear multiplication map `F ⊗[D_F.constantSubfield] D_R.constantSubring →ₗ[F] R`. -/
def constantTensorMul {D_F : Derivation k F F} {D_R : Derivation k R R}
    (h_ext : ∀ f : F, D_R (algebraMap F R f) = algebraMap F R (D_F f)) :
    let _ : Algebra D_F.constantSubfield D_R.constantSubring := constantAlgebra h_ext
    (F ⊗[D_F.constantSubfield] D_R.constantSubring) →ₗ[F] R :=
  let _ : Algebra D_F.constantSubfield D_R.constantSubring := constantAlgebra h_ext
  (constantToRingLinearMap h_ext).liftBaseChange F

/-- Evaluation of `constantTensorMul h_ext` on pure tensors `f ⊗ₜ c`. -/
@[simp] theorem constantTensorMul_tmul {D_F : Derivation k F F} {D_R : Derivation k R R}
    (h_ext : ∀ f : F, D_R (algebraMap F R f) = algebraMap F R (D_F f))
    (f : F) (c : D_R.constantSubring) :
    let _ : Algebra D_F.constantSubfield D_R.constantSubring := constantAlgebra h_ext
    constantTensorMul h_ext (f ⊗ₜ[D_F.constantSubfield] c) = f • (c : R) := by
  let _ : Algebra D_F.constantSubfield D_R.constantSubring := constantAlgebra h_ext
  exact LinearMap.liftBaseChange_tmul F (constantToRingLinearMap h_ext) f c

/-- Over `(F, D_F)` and `(R, D_R)` extending `D_F`, `D_F.constantSubfield`-linearly
independent constants in `D_R.constantSubring` are `F`-linearly independent in `R`. -/
theorem linearIndependent_constants_of_extends
    {D_F : Derivation k F F} {D_R : Derivation k R R}
    (h_ext : ∀ f : F, D_R (algebraMap F R f) = algebraMap F R (D_F f))
    {ι : Type*} {c : ι → D_R.constantSubring}
    (hc : let _ : Algebra D_F.constantSubfield D_R.constantSubring := constantAlgebra h_ext
      LinearIndependent D_F.constantSubfield c) :
    LinearIndependent F (fun i ↦ (c i : R)) := by
  let _ : Algebra D_F.constantSubfield D_R.constantSubring := constantAlgebra h_ext
  classical
  refine linearIndependent_iff'.mpr fun s ↦ ?_
  induction s using Finset.induction_on with
  | empty => intro _ _ _ hj; exact (Finset.notMem_empty _ hj).elim
  | insert i₀ s hi₀ ih =>
    intro g hg j hj
    by_cases hi₀0 : g i₀ = 0
    · rw [Finset.sum_insert hi₀, hi₀0, zero_smul, zero_add] at hg
      exact (Finset.mem_insert.mp hj).elim (fun h ↦ h ▸ hi₀0) (ih g hg j)
    · exfalso
      have hnorm : (c i₀ : R) + ∑ i ∈ s, ((g i₀)⁻¹ * g i) • (c i : R) = 0 := by
        have hmul : (g i₀)⁻¹ • ∑ i ∈ insert i₀ s, g i • (c i : R) = 0 := by rw [hg, smul_zero]
        rw [Finset.sum_insert hi₀, smul_add, smul_smul, inv_mul_cancel₀ hi₀0, one_smul,
          Finset.smul_sum] at hmul
        simpa only [smul_smul] using hmul
      have hder : ∑ i ∈ s, D_F ((g i₀)⁻¹ * g i) • (c i : R) = 0 := by
        have hd := congrArg D_R hnorm
        rw [map_add, mem_constantSubring_iff.mp (c i₀).2, zero_add, map_sum, map_zero] at hd
        have hterm : ∀ i ∈ s,
            D_R (((g i₀)⁻¹ * g i) • (c i : R)) = D_F ((g i₀)⁻¹ * g i) • (c i : R) := fun i _ ↦ by
          rw [Algebra.smul_def, D_R.leibniz, mem_constantSubring_iff.mp (c i).2, smul_zero,
            zero_add, h_ext, smul_eq_mul, mul_comm, ← Algebra.smul_def]
        rwa [Finset.sum_congr rfl hterm] at hd
      have hd0 : ∀ i ∈ s, D_F ((g i₀)⁻¹ * g i) = 0 := ih _ hder
      let f : ι → D_F.constantSubfield := fun i ↦
        if i = i₀ then 1
        else if h : i ∈ s then ⟨(g i₀)⁻¹ * g i, mem_constantSubfield_iff.mpr (hd0 i h)⟩ else 0
      have hf_sum : ∑ i ∈ insert i₀ s, f i • c i = 0 := by
        apply Subtype.ext; push_cast; rw [Finset.sum_insert hi₀]
        have hf0 : (f i₀ • c i₀ : D_R.constantSubring).1 = (c i₀ : R) := by simp [f]
        have hfs : ∀ i ∈ s, (f i • c i : D_R.constantSubring).1 =
            ((g i₀)⁻¹ * g i) • (c i : R) := fun i his ↦ by
          have hne : i ≠ i₀ := fun h ↦ hi₀ (h ▸ his)
          have his' := mem_constantSubfield_iff.mpr (hd0 i his)
          have hfi : f i = ⟨(g i₀)⁻¹ * g i, his'⟩ := by simp [f, hne, his]
          rw [hfi]
          change (constantRingHom h_ext ⟨(g i₀)⁻¹ * g i, his'⟩ * c i : D_R.constantSubring).1
            = ((g i₀)⁻¹ * g i) • (c i : R)
          rw [Subring.coe_mul, coe_constantRingHom_apply, Algebra.smul_def]
        simpa [hf0, Finset.sum_congr rfl hfs] using hnorm
      have hf_i0 := linearIndependent_iff'.mp hc (insert i₀ s) f hf_sum i₀
        (Finset.mem_insert_self i₀ s)
      simp [f] at hf_i0

/-- Injectivity of `F ⊗[D_F.constantSubfield] D_R.constantSubring →ₗ[F] R`. -/
theorem constantTensorMul_injective {D_F : Derivation k F F}
    {D_R : Derivation k R R} (h_ext : ∀ f : F, D_R (algebraMap F R f) = algebraMap F R (D_F f)) :
    let _ : Algebra D_F.constantSubfield D_R.constantSubring := constantAlgebra h_ext
    Function.Injective (constantTensorMul h_ext) := by
  let _ : Algebra D_F.constantSubfield D_R.constantSubring := constantAlgebra h_ext
  let b := Module.Basis.ofVectorSpace D_F.constantSubfield D_R.constantSubring
  exact (LinearMap.liftBaseChange_injective_iff (constantToRingLinearMap h_ext) b).mpr
    (linearIndependent_constants_of_extends h_ext b.linearIndependent)

end LinearDisjointness

section ConstantRigidity
open Polynomial Topology

private lemma isAlgebraic_of_forall_sub_isUnit {F R : Type*} [Field F] [CommRing R]
    [Algebra F R] [Algebra.FiniteType F R] {K₀ : Subfield F} [IsAlgClosed K₀] {c : R}
    (hunit : ∀ α : K₀, c - algebraMap F R (α : F) ≠ 0 → IsUnit (c - algebraMap F R (α : F))) :
    IsAlgebraic F c := by
  classical
  by_contra htrans
  let φ : F[X] →ₐ[F] R := aeval c
  have hφ_inj : Function.Injective φ :=
    (injective_iff_map_eq_zero φ).mpr fun p hp ↦ by by_contra hp0; exact htrans ⟨p, hp0, hp⟩
  let _ : Algebra F[X] R := φ.toRingHom.toAlgebra
  have hsmul_eq : ∀ (q : F[X]) (r : R), q • r = φ q * r := fun _ _ ↦ rfl
  have hFT : Algebra.FiniteType F[X] R := by
    have : IsScalarTower F F[X] R := IsScalarTower.of_algebraMap_eq fun x ↦ by
      change algebraMap F R x = φ (algebraMap F F[X] x); simp [φ]
    exact Algebra.FiniteType.of_restrictScalars_finiteType F F[X] R
  have hbot_prime : (⊥ : Ideal F[X]).IsPrime := inferInstance
  have hbot_min : (⊥ : Ideal F[X]) ∈ minimalPrimes F[X] := by
    change (⊥ : Ideal F[X]) ∈ (⊥ : Ideal F[X]).minimalPrimes
    rw [Ideal.minimalPrimes_eq_subsingleton_self]; exact Set.mem_singleton _
  obtain ⟨U, hU_sub, hU_open, hbot_U⟩ := mem_nhds_iff.mp
    (Module.freeLocus_mem_nhds_of_mem_minimalPrimes (A := F[X]) (B := R) R hbot_min)
  obtain ⟨V, ⟨f, rfl⟩, hbot_V, hV_sub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp hU_open ⟨⊥, hbot_prime⟩ hbot_U
  have hf0 : f ≠ 0 := by rintro rfl; exact hbot_V (Ideal.zero_mem ⊥)
  have hinf : Infinite K₀ := IsAlgClosed.instInfinite
  obtain ⟨α, hα_eval⟩ : ∃ α : K₀, f.eval (α : F) ≠ 0 := by
    by_contra! hall
    obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq K₀ (f.natDegree + 1)
    let t : Finset F := s.map ⟨Subtype.val, Subtype.val_injective⟩
    have ht_roots : ∀ x ∈ t, x ∈ f.roots := fun x hx ↦ by
      obtain ⟨α, _, rfl⟩ := Finset.mem_map.mp hx; exact (mem_roots hf0).mpr (hall α)
    have hle : t.card ≤ f.roots.card :=
      Multiset.card_le_card (Finset.val_le_iff_val_subset.mpr fun x hx ↦ ht_roots x hx)
    have hdeg := hle.trans (card_roots' f); rw [Finset.card_map, hs] at hdeg; omega
  let a : F := (α : F); let p : Ideal F[X] := Ideal.span {X - C a}
  have hp_irr : Irreducible (X - C a) := irreducible_X_sub_C a
  have hp_prime : p.IsPrime := (PrincipalIdealRing.isMaximal_of_irreducible hp_irr).isPrime
  have hf_notMem : f ∉ p := fun hfp ↦ hα_eval (dvd_iff_isRoot.mp (Ideal.mem_span_singleton.mp hfp))
  have hfree_loc : Module.Free (Localization.AtPrime p) (LocalizedModule p.primeCompl R) :=
    (hU_sub (hV_sub hf_notMem) : (⟨p, hp_prime⟩ : PrimeSpectrum F[X]) ∈ Module.freeLocus F[X] R)
  have hnt_loc : Nontrivial (LocalizedModule p.primeCompl R) := by
    refine ⟨LocalizedModule.mk 1 1, 0, fun h0 ↦ ?_⟩
    rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq] at h0; obtain ⟨s, hs_zero⟩ := h0
    simp only [Submonoid.smul_def, one_smul, smul_zero, hsmul_eq, mul_one] at hs_zero
    exact s.2 (hφ_inj (hs_zero.trans (map_zero φ).symm) ▸ p.zero_mem)
  let b := Module.Free.chooseBasis (Localization.AtPrime p) (LocalizedModule p.primeCompl R)
  obtain ⟨i₀⟩ := b.index_nonempty
  obtain ⟨u, hu⟩ := hunit α fun hsub ↦ hp_irr.ne_zero
    (hφ_inj ((by simpa [φ, map_sub] using hsub : φ (X - C a) = 0).trans (map_zero φ).symm))
  let x_loc : Localization.AtPrime p := algebraMap F[X] (Localization.AtPrime p) (X - C a)
  let m : LocalizedModule p.primeCompl R :=
    LocalizedModule.map p.primeCompl (LinearMap.mulLeft F[X] (↑u⁻¹ : R)) (b i₀)
  have hxm : x_loc • m = b i₀ := by
    have hcomp : ∀ z : LocalizedModule p.primeCompl R,
        x_loc • LocalizedModule.map p.primeCompl (LinearMap.mulLeft F[X] (↑u⁻¹ : R)) z = z := by
      intro z; induction z using LocalizedModule.induction_on with
      | h r s =>
        rw [LocalizedModule.map_mk, LinearMap.mulLeft_apply]
        change algebraMap F[X] (Localization.AtPrime p) (X - C a) •
          LocalizedModule.mk (↑u⁻¹ * r) s = LocalizedModule.mk r s
        rw [algebraMap_smul (Localization.AtPrime p) (X - C a) (LocalizedModule.mk (↑u⁻¹ * r) s),
          LocalizedModule.smul'_mk, hsmul_eq, show φ (X - C a) = (u : R) by simpa [φ] using hu.symm,
          ← mul_assoc, u.mul_inv, one_mul]
    exact hcomp (b i₀)
  have hcoord : x_loc * b.repr m i₀ = 1 := by
    simpa [map_smul, smul_eq_mul] using congrArg (fun v ↦ b.repr v i₀) hxm
  have hx_max : x_loc ∈ IsLocalRing.maximalIdeal (Localization.AtPrime p) :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime p) p (X - C a)).mpr
      (Ideal.subset_span (Set.mem_singleton _))
  exact ((IsLocalRing.mem_maximalIdeal x_loc).mp hx_max) (.of_mul_eq_one (b.repr m i₀) hcoord)

/-- Over `(F, D_F)` with `IsAlgClosed D_F.constantSubfield`, a finitely generated simple
differential integral domain `(R, D_R)` extending `D_F` has no new constants. -/
theorem IsSimpleDifferentialRing.mem_range_constantSubfield_of_finiteType {k F R : Type*}
    [CommSemiring k] [Field F] [CommRing R] [IsDomain R] [Algebra k F] [Algebra k R] [Algebra F R]
    [Algebra.FiniteType F R] {D_F : Derivation k F F} {D_R : Derivation k R R}
    [IsAlgClosed D_F.constantSubfield]
    (h_ext : ∀ f : F, D_R (algebraMap F R f) = algebraMap F R (D_F f))
    (hsimp : D_R.IsSimpleDifferentialRing) {c : R} (hc : c ∈ D_R.constantSubring) :
    ∃ c₀ ∈ D_F.constantSubfield, algebraMap F R c₀ = c := by
  classical
  have hunit : ∀ α : D_F.constantSubfield,
      c - algebraMap F R (α : F) ≠ 0 → IsUnit (c - algebraMap F R (α : F)) := fun α hne ↦ by
    refine hsimp.isUnit_of_apply_eq_zero ?_ hne
    rw [map_sub, mem_constantSubring_iff.mp hc, h_ext, mem_constantSubfield_iff.mp α.2, map_zero,
      sub_self]
  have hc_int : IsIntegral F c := (isAlgebraic_of_forall_sub_isUnit hunit).isIntegral
  have hc_const : D_R c = 0 := mem_constantSubring_iff.mp hc
  let P : F[X] := minpoly F c; let d : ℕ := P.natDegree
  have hP_monic : P.Monic := minpoly.monic hc_int
  have hP_irr : Irreducible P := minpoly.irreducible hc_int
  have hP_aeval : aeval c P = 0 := minpoly.aeval F c
  let P_der : F[X] := ∑ j ∈ Finset.range d, monomial j (D_F (P.coeff j))
  have hP_eq : P = X ^ d + ∑ j ∈ Finset.range d, monomial j (P.coeff j) := by
    conv_lhs => rw [P.as_sum_range' (d + 1) (Nat.lt_succ_self d)]
    rw [Finset.sum_range_succ, add_comm, show P.coeff d = 1 from hP_monic.leadingCoeff,
      monomial_one_right_eq_X_pow]
  have hDP_aeval : aeval c P_der = 0 := by
    have h1 := congrArg D_R hP_aeval
    have haeval_P : aeval c P = c ^ d + ∑ j ∈ Finset.range d, aeval c (monomial j (P.coeff j)) := by
      conv_lhs => rw [hP_eq]; rw [map_add, map_pow, aeval_X, map_sum]
    rw [map_zero, haeval_P, map_add, D_R.leibniz_pow, hc_const, smul_zero, smul_zero, zero_add,
      map_sum] at h1
    have hterm : ∀ j ∈ Finset.range d,
        D_R (aeval c (monomial j (P.coeff j))) = aeval c (monomial j (D_F (P.coeff j))) :=
      fun j _ ↦ by
        rw [aeval_monomial, aeval_monomial, D_R.leibniz, D_R.leibniz_pow, hc_const, smul_zero,
          smul_zero, smul_zero, zero_add, h_ext, smul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl hterm] at h1; simpa [P_der, map_sum] using h1
  have hP_der_zero : P_der = 0 := by
    by_contra hne; refine not_lt_of_ge (natDegree_le_of_dvd (minpoly.dvd F c hDP_aeval) hne) ?_
    refine (natDegree_sum_le (Finset.range d) _).trans_lt ?_; rw [Finset.fold_max_lt]
    exact ⟨minpoly.natDegree_pos hc_int, fun j hj ↦ lt_of_le_of_lt
      (natDegree_monomial_le (a := D_F (P.coeff j)) (m := j)) (Finset.mem_range.mp hj)⟩
  have hcoeff_const : ∀ j : ℕ, D_F (P.coeff j) = 0 := fun j ↦ by
    rcases lt_trichotomy j d with hlt | rfl | hgt
    · simpa [P_der, Finsupp.single_apply, Finset.mem_range.mpr hlt] using
        congrArg (fun q : F[X] ↦ q.coeff j) hP_der_zero
    · have hc1 : P.coeff d = 1 := hP_monic.leadingCoeff; rw [hc1, D_F.map_one_eq_zero]
    · rw [coeff_eq_zero_of_natDegree_lt hgt, map_zero]
  let Q : D_F.constantSubfield[X] := ∑ j ∈ Finset.range (d + 1),
      monomial j (⟨P.coeff j, mem_constantSubfield_iff.mpr (hcoeff_const j)⟩ : D_F.constantSubfield)
  have hQ_map : Q.map D_F.constantSubfield.subtype = P :=
    (by simp [Q, Polynomial.map_sum] : Q.map D_F.constantSubfield.subtype = _).trans
      (P.as_sum_range' (d + 1) (Nat.lt_succ_self d)).symm
  have hQ_deg : Q.degree ≠ 0 := by
    rw [← degree_map_eq_of_injective D_F.constantSubfield.subtype_injective, hQ_map]
    exact (minpoly.degree_pos hc_int).ne'
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root Q hQ_deg
  have hr_map : P.eval (r : F) = 0 := by
    rw [← hQ_map, eval_map, ← Subfield.coe_subtype, eval₂_at_apply, Subfield.coe_subtype,
      hr.eq_zero, ZeroMemClass.coe_zero]
  have hP_lin : P = X - C (r : F) := by
    have hlin := eq_X_add_C_of_degree_eq_one (degree_eq_one_of_irreducible_of_root hP_irr hr_map)
    rw [hP_monic.leadingCoeff, C_1, one_mul] at hlin
    have hev := hr_map; rw [hlin, eval_add, eval_X, eval_C] at hev
    rw [hlin, eq_neg_of_add_eq_zero_right hev, map_neg, sub_eq_add_neg]
  have haev := hP_aeval; rw [hP_lin, map_sub, aeval_X, aeval_C, sub_eq_zero] at haev
  exact ⟨(r : F), r.2, haev.symm⟩

end ConstantRigidity

end Derivation

namespace Polynomial

/-- Over a characteristic-zero field `K`, constants of `d/dX` on `K[X]` equal `Set.range C`. -/
theorem constantSubring_derivative' (K : Type*) [Field K] [CharZero K] :
    ((Polynomial.derivative' : Derivation K K[X] K[X]).constantSubring : Set K[X]) =
      Set.range (C : K →+* K[X]) := by
  ext p
  simp only [SetLike.mem_coe, Derivation.mem_constantSubring_iff, derivative'_apply, Set.mem_range]
  refine ⟨fun hp ↦ ⟨p.coeff 0, (eq_C_of_natDegree_eq_zero (derivative_eq_zero.mp hp)).symm⟩, ?_⟩
  rintro ⟨c, rfl⟩; exact derivative_C

end Polynomial
