module

public import PaperLib.RingTheory.FinitisticDimension.RaynaudGrusonDevissage
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.MvPowerSeries.Order
public import Mathlib.RingTheory.Regular.RegularSequence

import PaperLib.RingTheory.RegularLocalRing.PowerSeries
import Mathlib.Data.Finsupp.Weight
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.RingTheory.RingHom.Flat
import TauCeti.RingTheory.AdicCompletion.Pow
import TauCeti.RingTheory.Flat.LocalCriterion
import TauCeti.RingTheory.MvPowerSeries.Order

/-!
# Flatness, Adic Completeness, and Product-Tensor Injectivity for Power Series

This module develops regularity of coordinate sequences, flatness of finite-variable multivariate
formal power series extensions under arbitrary field extensions, cofinal adic completeness
transfer, flatness of arbitrary products over Noetherian rings and of degree-wise finitely
supported families, and injectivity of the canonical product-tensor map `Module.tensorPiMap`
for `MvPowerSeries σ K` over `MvPowerSeries σ F`:

1. **Regular coordinate sequences and field-extension flatness**: every coordinate variable
   `MvPowerSeries.X i` is regular on `MvPowerSeries σ R` (`MvPowerSeries.isSMulRegular_X`),
   the finite list `List.ofFn (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) R)` is weakly
   regular (`MvPowerSeries.isWeaklyRegular_listOfFn_X`), and the local criterion for flatness
   along regular sequences implies `Module.Flat (MvPowerSeries σ F) (MvPowerSeries σ K)` for
   any field extension `K / F` and finite `σ` (`MvPowerSeries.flat_of_field_extension`).
2. **Ideal powers, homogeneous components, and adic completeness**: over finite `σ`, membership
   in `(X_i : i ∈ σ)^d` and `maximalIdeal (MvPowerSeries σ F)^d` is characterized by total-degree
   vanishing (`MvPowerSeries.mem_span_range_X_pow_iff`,
   `MvPowerSeries.mem_maximalIdeal_pow_iff_homogeneousComponent`), `MvPowerSeries σ F` is
   `maximalIdeal`-adically complete (`MvPowerSeries.isAdicComplete_maximalIdeal_of_field`), and
   `IsAdicComplete` transfers along cofinal ideals `I^k ≤ J ≤ I`
   (`IsAdicComplete.of_pow_le_of_le`).
3. **Products over Noetherian rings**: over any commutative Noetherian ring `R`, every direct
   product `Λ → R` is flat (`Module.Flat.pi_of_isNoetherianRing`) and satisfies injectivity of
   `Module.tensorPiMap (R := R) (Λ → R) Q`
   (`Module.tensorPiMap_injective_of_pi_of_isNoetherianRing`).
4. **Degree-wise finitely supported families and field-extension Mittag-Leffler injectivity**:
   families `(f_λ)_{λ ∈ Λ}` in `Λ → MvPowerSeries σ R` whose degree-`d` homogeneous components
   vanish for all but finitely many `λ` form an `MvPowerSeries σ R`-submodule
   `MvPowerSeries.degreeWiseFinSuppSubmodule Λ σ R`, which over `[Field F] [Finite σ]` coincides
   with `(∀ d, {λ | f λ ∉ 𝔪^d}.Finite)`. The quotient
   `(Λ → MvPowerSeries σ F) ⧸ degreeWiseFinSuppSubmodule Λ σ F` is flat
   (`MvPowerSeries.flat_quotient_degreeWiseFinSuppSubmodule`), whence `Module.tensorPiMap` is
   injective for `degreeWiseFinSuppSubmodule Λ σ F`
   (`MvPowerSeries.tensorPiMap_injective_degreeWiseFinSuppSubmodule`). Identifying
   `MvPowerSeries σ K` with `degreeWiseFinSuppSubmodule Λ σ F` via an `F`-basis of `K`
   (`MvPowerSeries.fieldExtensionLinearEquivDegreeWiseFinSupp`) establishes injectivity of
   `Module.tensorPiMap (R := MvPowerSeries σ F) (MvPowerSeries σ K) Q` for every field extension
   `K / F` (`MvPowerSeries.tensorPiMap_injective_of_field_extension`).

## Main declarations

* `MvPowerSeries.isSMulRegular_X`, `MvPowerSeries.isWeaklyRegular_listOfFn_X`,
  `MvPowerSeries.flat_of_field_extension`
* `MvPowerSeries.mem_span_range_X_pow_iff`,
  `MvPowerSeries.mem_maximalIdeal_pow_iff_homogeneousComponent`,
  `MvPowerSeries.isAdicComplete_maximalIdeal_of_field`, `IsAdicComplete.of_pow_le_of_le`
* `Module.Flat.pi_of_isNoetherianRing`,
  `Module.tensorPiMap_injective_of_pi_of_isNoetherianRing`
* `MvPowerSeries.degreeWiseFinSuppSubmodule`, `MvPowerSeries.degreeWiseFinSuppSubmodule_def`,
  `MvPowerSeries.mem_degreeWiseFinSuppSubmodule_iff`,
  `MvPowerSeries.mem_degreeWiseFinSuppSubmodule_iff_maximalIdeal`,
  `MvPowerSeries.flat_quotient_degreeWiseFinSuppSubmodule`,
  `MvPowerSeries.tensorPiMap_injective_degreeWiseFinSuppSubmodule`,
  `MvPowerSeries.fieldExtensionLinearEquivDegreeWiseFinSupp`,
  `MvPowerSeries.fieldExtensionLinearEquivDegreeWiseFinSupp_def`,
  `MvPowerSeries.coeff_fieldExtensionLinearEquivDegreeWiseFinSupp_apply`,
  `MvPowerSeries.coeff_fieldExtensionLinearEquivDegreeWiseFinSupp_symm_apply`,
  `MvPowerSeries.tensorPiMap_injective_of_field_extension`
-/

noncomputable section

open scoped TensorProduct

namespace MvPowerSeries

/-! ### 1. Regularity of coordinate variables and flatness of field extensions -/

section RegularSequenceAndFieldExt

/-- Every coordinate indeterminate `X i` is a regular element (non-zero-divisor) on
`MvPowerSeries σ R` over any commutative ring `R`. -/
public theorem isSMulRegular_X {R σ : Type*} [CommRing R] (i : σ) :
    IsSMulRegular (MvPowerSeries σ R) (X i : MvPowerSeries σ R) := by
  intro f g hfg
  ext d
  have hcoeff := congrArg (coeff (Finsupp.single i 1 + d)) hfg
  change coeff (Finsupp.single i 1 + d) ((X i : MvPowerSeries σ R) * f) =
    coeff (Finsupp.single i 1 + d) ((X i : MvPowerSeries σ R) * g) at hcoeff
  rw [X, coeff_add_monomial_mul, coeff_add_monomial_mul, one_mul, one_mul] at hcoeff
  exact hcoeff

private lemma isSMulRegular_powerSeries_X {S : Type*} [CommRing S] :
    IsSMulRegular (PowerSeries S) (PowerSeries.X : PowerSeries S) := by
  intro f g hfg
  have heq : (PowerSeries.X : PowerSeries S) * f = PowerSeries.X * g := hfg
  exact isSMulRegular_X (R := S) (σ := Unit) () heq

/-- Over any commutative ring `R` and `n : ℕ`, the coordinate sequence
`[X 0, ..., X (n - 1)]` is weakly regular on `MvPowerSeries (Fin n) R`. -/
public theorem isWeaklyRegular_listOfFn_X (R : Type*) [CommRing R] (n : ℕ) :
    RingTheory.Sequence.IsWeaklyRegular (MvPowerSeries (Fin n) R)
      (List.ofFn (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) R)) := by
  induction n generalizing R with
  | zero =>
    rw [List.ofFn_zero]
    exact RingTheory.Sequence.IsWeaklyRegular.nil _ _
  | succ n ih =>
    let S := MvPowerSeries (Fin n) R
    let e := (finSuccEquiv R n).toRingEquiv
    have hmap : (List.ofFn (X : Fin (n + 1) → MvPowerSeries (Fin (n + 1)) R)).map e =
        (PowerSeries.X : PowerSeries S) ::
          (List.ofFn (X : Fin n → S)).map (PowerSeries.C (R := S)) := by
      rw [List.ofFn_succ, List.map_cons]
      congr 1
      · exact finSuccEquiv_X_zero (R := R)
      · rw [List.map_ofFn, List.map_ofFn]
        congr 1
        funext j
        exact finSuccEquiv_X_succ (R := R) j
    have he_congr :
        RingTheory.Sequence.IsWeaklyRegular (MvPowerSeries (Fin (n + 1)) R)
            (List.ofFn (X : Fin (n + 1) → MvPowerSeries (Fin (n + 1)) R)) ↔
          RingTheory.Sequence.IsWeaklyRegular (PowerSeries S)
            ((List.ofFn (X : Fin (n + 1) → MvPowerSeries (Fin (n + 1)) R)).map e) := by
      refine e.toAddEquiv.isWeaklyRegular_congr ?_
      rw [List.forall₂_map_right_iff]
      exact List.forall₂_same.mpr fun r _ x ↦ map_mul e r x
    rw [he_congr, hmap, RingTheory.Sequence.isWeaklyRegular_cons_iff]
    refine ⟨isSMulRegular_powerSeries_X, ?_⟩
    let q : (PowerSeries S ⧸ Ideal.span {(PowerSeries.X : PowerSeries S)}) ≃+* S :=
      PowerSeries.quotientSpanXRingEquiv S
    let eSub : QuotSMulTop (PowerSeries.X : PowerSeries S) (PowerSeries S) ≃+
        (PowerSeries S ⧸ Ideal.span {(PowerSeries.X : PowerSeries S)}) :=
      (Submodule.quotEquivOfEq _ _ (by
        rw [← Submodule.ideal_span_singleton_smul, smul_eq_mul, Ideal.mul_top])).toAddEquiv
    let eQuot : QuotSMulTop (PowerSeries.X : PowerSeries S) (PowerSeries S) ≃+ S :=
      eSub.trans q.toAddEquiv
    have hquot :
        RingTheory.Sequence.IsWeaklyRegular
            (QuotSMulTop (PowerSeries.X : PowerSeries S) (PowerSeries S))
            ((List.ofFn (X : Fin n → S)).map (PowerSeries.C (R := S))) ↔
          RingTheory.Sequence.IsWeaklyRegular S (List.ofFn (X : Fin n → S)) := by
      refine eQuot.isWeaklyRegular_congr ?_
      rw [List.forall₂_map_left_iff]
      refine List.forall₂_same.mpr fun r _ x ↦ ?_
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      change q (Ideal.Quotient.mk _ (PowerSeries.C r * y)) =
        r * q (Ideal.Quotient.mk _ y)
      rw [map_mul, map_mul]
      simp [q]
    exact hquot.mpr (ih R)

private lemma flat_of_field_extension_fin {F K : Type*} [Field F] [Field K] [Algebra F K]
    (n : ℕ) :
    Module.Flat (MvPowerSeries (Fin n) F) (MvPowerSeries (Fin n) K) := by
  let rs : List (MvPowerSeries (Fin n) F) :=
    List.ofFn (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) F)
  have hrs : Ideal.ofList rs = IsLocalRing.maximalIdeal (MvPowerSeries (Fin n) F) := by
    rw [MvPowerSeries.maximalIdeal_eq_span_range_X]
    exact congrArg Ideal.span (Set.ext fun _ ↦ List.mem_ofFn)
  have hreg : RingTheory.Sequence.IsWeaklyRegular (MvPowerSeries (Fin n) K)
      (rs.map (algebraMap (MvPowerSeries (Fin n) F) (MvPowerSeries (Fin n) K))) := by
    have hmap :
        rs.map (algebraMap (MvPowerSeries (Fin n) F) (MvPowerSeries (Fin n) K)) =
          List.ofFn (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) K) := by
      simp only [rs, List.map_ofFn]
      congr 1
      funext i
      rw [Function.comp_apply, algebraMap_apply'', map_X]
    rw [hmap]
    exact isWeaklyRegular_listOfFn_X K n
  have _ : IsLocalHom (algebraMap (MvPowerSeries (Fin n) F) (MvPowerSeries (Fin n) K)) :=
    MvPowerSeries.map.isLocalHom (algebraMap F K)
  exact Module.Flat.of_isWeaklyRegular_map_algebraMap hrs hreg

/-- For any field extension `K / F` and finite variable set `σ`, `MvPowerSeries σ K` is a flat
`MvPowerSeries σ F`-module. -/
public theorem flat_of_field_extension {F K : Type*} [Field F] [Field K] [Algebra F K]
    (σ : Type*) [Finite σ] :
    Module.Flat (MvPowerSeries σ F) (MvPowerSeries σ K) := by
  cases nonempty_fintype σ
  let n := Fintype.card σ
  let e := Fintype.equivFin σ
  let eF := (MvPowerSeries.renameEquiv F e).toRingEquiv
  let eK := (MvPowerSeries.renameEquiv K e).toRingEquiv
  have hflat_fin : (algebraMap (MvPowerSeries (Fin n) F) (MvPowerSeries (Fin n) K)).Flat :=
    RingHom.flat_algebraMap_iff.mpr (flat_of_field_extension_fin n)
  have hcomp : algebraMap (MvPowerSeries σ F) (MvPowerSeries σ K) =
      eK.symm.toRingHom.comp
        ((algebraMap (MvPowerSeries (Fin n) F) (MvPowerSeries (Fin n) K)).comp eF.toRingHom) := by
    ext1 f
    apply eK.injective
    change eK (algebraMap (MvPowerSeries σ F) (MvPowerSeries σ K) f) =
      eK (eK.symm (algebraMap (MvPowerSeries (Fin n) F) (MvPowerSeries (Fin n) K) (eF f)))
    rw [eK.apply_symm_apply, algebraMap_apply'', algebraMap_apply'']
    exact rename_map e (algebraMap F K) f
  rw [← RingHom.flat_algebraMap_iff, hcomp]
  exact RingHom.Flat.comp
    (RingHom.Flat.comp (RingHom.Flat.of_bijective eF.bijective) hflat_fin)
    (RingHom.Flat.of_bijective eK.symm.bijective)

end RegularSequenceAndFieldExt

/-! ### 2. Ideal powers, homogeneous components, and adic completeness -/

section IdealPowersAndCompleteness

private lemma decompose_X_of_constantCoeff_eq_zero {R σ : Type*} [CommRing R] [Fintype σ]
    {f : MvPowerSeries σ R} (hf : constantCoeff f = 0) :
    ∃ g : σ → MvPowerSeries σ R,
      f = ∑ i : σ, X i * g i ∧
      ∀ (i : σ) (α : σ →₀ ℕ),
        coeff (α + Finsupp.single i 1) f = 0 → coeff α (g i) = 0 := by
  classical
  let e := Fintype.equivFin σ
  let _ : LinearOrder σ := LinearOrder.lift' e e.injective
  let firstVar : (σ →₀ ℕ) → Option σ := fun d ↦
    if h : d.support.Nonempty then some (d.support.min' h) else none
  let g : σ → MvPowerSeries σ R := fun i α ↦
    if firstVar (α + Finsupp.single i 1) = some i then
      coeff (α + Finsupp.single i 1) f
    else 0
  refine ⟨g, ?_, ?_⟩
  · ext d
    rw [map_sum]
    by_cases hd0 : d = 0
    · subst hd0
      simp only [coeff_zero_eq_constantCoeff_apply, hf]
      symm
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [map_mul, constantCoeff_X, zero_mul]
    · have hne : d.support.Nonempty := Finsupp.support_nonempty_iff.mpr hd0
      let i₀ : σ := d.support.min' hne
      have hfp : firstVar d = some i₀ := by simp only [firstVar, i₀, hne, ↓reduceDIte]
      have hi₀_mem : i₀ ∈ d.support := Finset.min'_mem d.support hne
      have hi₀_pos : 1 ≤ d i₀ := Nat.succ_le_of_lt (Nat.pos_of_ne_zero
        (Finsupp.mem_support_iff.mp hi₀_mem))
      symm
      rw [Finset.sum_eq_single i₀]
      · have hle : Finsupp.single i₀ 1 ≤ d := Finsupp.single_le_iff.mpr hi₀_pos
        have hsub_add : d - Finsupp.single i₀ 1 + Finsupp.single i₀ 1 = d :=
          tsub_add_cancel_of_le hle
        rw [X, coeff_monomial_mul, ite_eq_left hle, one_mul]
        change g i₀ (d - Finsupp.single i₀ 1) = coeff d f
        simp [g, hsub_add, hfp]
      · intro i _ hne_i
        rw [X, coeff_monomial_mul]
        split_ifs with hle
        · have hsub_add : d - Finsupp.single i 1 + Finsupp.single i 1 = d :=
            tsub_add_cancel_of_le hle
          rw [one_mul]
          change g i (d - Finsupp.single i 1) = 0
          simp only [g, hsub_add, hfp, Option.some.injEq, ite_eq_right_iff]
          intro heq
          exact absurd heq.symm hne_i
        · rfl
      · intro hnot
        exact absurd (Finset.mem_univ i₀) hnot
  · intro i α hα
    change g i α = 0
    simp only [g, hα, ite_self]

/-- Over a commutative ring `R` and finite variable set `σ`, a power series `f` belongs to
`(Ideal.span (Set.range X)) ^ d` if and only if all coefficients of total degree `< d` vanish. -/
public theorem mem_span_range_X_pow_iff {R σ : Type*} [CommRing R] [Finite σ]
    (d : ℕ) (f : MvPowerSeries σ R) :
    f ∈ Ideal.span (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ R)) ^ d ↔
      ∀ α : σ →₀ ℕ, α.degree < d → MvPowerSeries.coeff α f = 0 := by
  cases nonempty_fintype σ
  constructor
  · intro hf
    have hord : (d : ℕ∞) ≤ f.order := by
      induction d generalizing f with
      | zero => simp
      | succ d ih =>
        rw [pow_succ'] at hf
        refine Submodule.mul_induction_on hf (fun a ha b hb ↦ ?_) (fun x y hx hy ↦ ?_)
        · have ha1 : (1 : ℕ∞) ≤ a.order := by
            rw [one_le_order_iff_constCoeff_eq_zero]
            have hsub : Ideal.span (Set.range (X : σ → MvPowerSeries σ R)) ≤
                RingHom.ker (constantCoeff (σ := σ) (R := R)) := by
              rw [Ideal.span_le]
              rintro _ ⟨i, rfl⟩
              simp [RingHom.mem_ker]
            exact RingHom.mem_ker.mp (hsub ha)
          have hb_ord : (d : ℕ∞) ≤ b.order := ih b hb
          have hadd : ((d + 1 : ℕ) : ℕ∞) = 1 + (d : ℕ∞) := by push_cast; ring
          rw [hadd]
          exact (add_le_add ha1 hb_ord).trans le_order_mul
        · exact le_order_add hx hy
    intro α hα
    exact coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr hα) hord)
  · intro hf
    induction d generalizing f with
    | zero => simp
    | succ d ih =>
      have hf0 : constantCoeff f = 0 := by
        rw [← coeff_zero_eq_constantCoeff_apply]
        exact hf 0 (by simp)
      obtain ⟨g, hsum, hg⟩ := decompose_X_of_constantCoeff_eq_zero hf0
      rw [hsum, pow_succ']
      refine Ideal.sum_mem _ fun i _ ↦
        Ideal.mul_mem_mul (Ideal.subset_span ⟨i, rfl⟩) (ih (g i) ?_)
      intro β hβ
      exact hg i β (hf (β + Finsupp.single i 1)
        (by simpa [map_add, Finsupp.degree_single] using hβ))

/-- Over a field `F` and finite variable set `σ`, a power series `f` lies in `𝔪 ^ d` if and only
if its homogeneous components of degree `< d` all vanish. -/
public theorem mem_maximalIdeal_pow_iff_homogeneousComponent {F σ : Type*} [Field F] [Finite σ]
    (d : ℕ) (f : MvPowerSeries σ F) :
    f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ F) ^ d ↔
      ∀ k < d, MvPowerSeries.homogeneousComponent k f = 0 := by
  rw [MvPowerSeries.maximalIdeal_eq_span_range_X, mem_span_range_X_pow_iff]
  constructor
  · intro hf k hk
    ext α
    rw [coeff_homogeneousComponent, coeff_zero]
    split_ifs with hdeg
    · exact hf α (hdeg ▸ hk)
    · rfl
  · intro hf α hα
    have hc := congrArg (coeff α) (hf α.degree hα)
    simpa [coeff_homogeneousComponent] using hc

/-- Over a field `F` and finite variable set `σ`, `MvPowerSeries σ F` is complete for its maximal
ideal. -/
public theorem isAdicComplete_maximalIdeal_of_field {F σ : Type*} [Field F] [Finite σ] :
    IsAdicComplete (IsLocalRing.maximalIdeal (MvPowerSeries σ F)) (MvPowerSeries σ F) := by
  rw [MvPowerSeries.maximalIdeal_eq_span_range_X]
  infer_instance

end IdealPowersAndCompleteness

/-- If `I ^ k ≤ J` for some `0 < k` and `J ≤ I`, then any `I`-adically complete `R`-module is
also `J`-adically complete. -/
public theorem _root_.IsAdicComplete.of_pow_le_of_le {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {I J : Ideal R} (hIJ : ∃ k : ℕ, 0 < k ∧ I ^ k ≤ J) (hJI : J ≤ I)
    [IsAdicComplete I M] : IsAdicComplete J M := by
  rcases hIJ with ⟨k, _, hk⟩
  exact IsAdicComplete.of_pow_le_of_pow_le ((pow_one J).trans_le hJI) hk

/-! ### 3. Flatness and `tensorPiMap`-injectivity for products over Noetherian rings -/

section NoetherianPi

/-- Over a commutative Noetherian ring `R`, any direct product `Λ → R` is flat as an `R`-module
(Chase–Bass theorem). -/
public theorem _root_.Module.Flat.pi_of_isNoetherianRing {R : Type*} [CommRing R]
    [IsNoetherianRing R] (Λ : Type*) : Module.Flat R (Λ → R) := by
  classical
  refine Module.Flat.of_forall_isTrivialRelation fun {l} {f} {x} hfx ↦ ?_
  let φ : (Fin l → R) →ₗ[R] R :=
    { toFun := fun v ↦ ∑ i, f i * v i
      map_add' := fun v w ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ mul_left_comm (f i) r (v i) }
  let K : Submodule R (Fin l → R) := LinearMap.ker φ
  have hKfg : K.FG := IsNoetherian.noetherian K
  obtain ⟨k, v, hv⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hKfg
  have hx_mem : ∀ lam : Λ, (fun i : Fin l ↦ x i lam) ∈ K := fun lam ↦ by
    change ∑ i : Fin l, f i * x i lam = 0
    have hlam := congrFun hfx lam
    simpa [smul_eq_mul] using hlam
  have hx_span : ∀ lam : Λ,
      ∃ c : Fin k → R, (fun i : Fin l ↦ x i lam) = ∑ j : Fin k, c j • (v j : Fin l → R) := by
    intro lam
    have hmem : (⟨fun i ↦ x i lam, hx_mem lam⟩ : K) ∈ (⊤ : Submodule R K) := Submodule.mem_top
    have hspan : (⊤ : Submodule R K) = Submodule.span R (Set.range (fun j ↦ (⟨v j, by
        have : v j ∈ K := by rw [← hv]; exact Submodule.subset_span ⟨j, rfl⟩
        exact this⟩ : K))) := by
      apply Submodule.map_injective_of_injective K.injective_subtype
      rw [Submodule.map_top, Submodule.range_subtype, Submodule.map_span, ← Set.range_comp]
      exact hv.symm
    rw [hspan, Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    refine ⟨c, ?_⟩
    have hc' := congrArg Subtype.val hc
    simpa using hc'.symm
  choose c hc using hx_span
  refine ⟨k, fun i j ↦ v j i, fun j lam ↦ c lam j, fun i ↦ ?_, fun j ↦ ?_⟩
  · ext lam
    have hci := congrFun (hc lam) i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hci ⊢
    rw [hci]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm (c lam j) (v j i)
  · have hvj : v j ∈ K := by
      rw [← hv]
      exact Submodule.subset_span ⟨j, rfl⟩
    exact hvj

/-- Over a commutative Noetherian ring `R`, the canonical product-tensor map
`Module.tensorPiMap (R := R) (Λ → R) Q` is injective for every index type `Λ` and family of
`R`-modules `Q : ι → Type*`. -/
public theorem _root_.Module.tensorPiMap_injective_of_pi_of_isNoetherianRing {R : Type*}
    [CommRing R] [IsNoetherianRing R] (Λ : Type*) {ι : Type*} (Q : ι → Type*)
    [∀ i, AddCommGroup (Q i)] [∀ i, Module R (Q i)] :
    Function.Injective (Module.tensorPiMap (R := R) (Λ → R) Q) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨s, rfl⟩ := TensorProduct.exists_finset z
  let m := Fintype.card s
  let e : s ≃ Fin m := Fintype.equivFin s
  let f : Fin m → (Λ → R) := fun r ↦ ((e.symm r).1).1
  let q : Fin m → (∀ i, Q i) := fun r ↦ ((e.symm r).1).2
  have hsum : ∑ x ∈ s, x.1 ⊗ₜ[R] x.2 = ∑ r : Fin m, f r ⊗ₜ[R] q r := by
    rw [← Finset.sum_attach s]
    exact (Equiv.sum_comp e.symm (fun x : s ↦ x.1.1 ⊗ₜ[R] x.1.2)).symm
  rw [hsum] at hz ⊢
  let v : Λ → (Fin m → R) := fun lam r ↦ f r lam
  let U : Submodule R (Fin m → R) := Submodule.span R (Set.range v)
  have hUfg : U.FG := IsNoetherian.noetherian U
  obtain ⟨k, u, hu⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hUfg
  have hu_mem : ∀ j : Fin k, u j ∈ U := fun j ↦ by
    rw [← hu]
    exact Submodule.subset_span ⟨j, rfl⟩
  have hv_span : ∀ lam : Λ, ∃ c : Fin k → R, v lam = ∑ j : Fin k, c j • u j := fun lam ↦ by
    have hmem : v lam ∈ Submodule.span R (Set.range u) := by
      rw [hu]
      exact Submodule.subset_span ⟨lam, rfl⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    exact ⟨c, hc.symm⟩
  choose c hc using hv_span
  let g : Fin k → (Λ → R) := fun j lam ↦ c lam j
  have hf_eq : ∀ r : Fin m, f r = ∑ j : Fin k, u j r • g j := fun r ↦ by
    ext lam
    have hcr := congrFun (hc lam) r
    dsimp only [v] at hcr
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hcr ⊢
    rw [hcr]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm (c lam j) (u j r)
  have hu_repr : ∀ j : Fin k, ∃ d : Λ →₀ R, d.sum (fun lam a ↦ a • v lam) = u j := fun j ↦
    Finsupp.mem_span_range_iff_exists_finsupp.mp (hu_mem j)
  choose d hd using hu_repr
  have hev : ∀ (i : ι) (lam : Λ), ∑ r : Fin m, f r lam • q r i = 0 := fun i lam ↦ by
    have hzi : Module.tensorPiMap (R := R) (Λ → R) Q (∑ r : Fin m, f r ⊗ₜ[R] q r) i = 0 :=
      congrFun hz i
    rw [map_sum, Finset.sum_apply] at hzi
    simp only [Module.tensorPiMap_tmul] at hzi
    let ev : ((Λ → R) ⊗[R] Q i) →ₗ[R] Q i :=
      (TensorProduct.lid R (Q i)).toLinearMap.comp ((LinearMap.proj lam).rTensor (Q i))
    have hzi' := congrArg ev hzi
    simpa [ev] using hzi'
  have hq_zero : ∀ j : Fin k, ∑ r : Fin m, u j r • q r = 0 := fun j ↦ by
    ext i
    rw [Finset.sum_apply, Pi.zero_apply]
    have hdj : ∀ r : Fin m, u j r = (d j).sum fun lam a ↦ a * f r lam := fun r ↦ by
      have h := congrFun (hd j) r
      dsimp only [v] at h
      simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
      exact h.symm
    simp_rw [hdj, Finsupp.sum, Finset.sum_smul, Finset.sum_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun lam _ ↦ ?_
    simp_rw [Pi.smul_apply, mul_smul, ← Finset.smul_sum, hev i lam, smul_zero]
  calc
    ∑ r : Fin m, f r ⊗ₜ[R] q r
      = ∑ r : Fin m, (∑ j : Fin k, u j r • g j) ⊗ₜ[R] q r := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [hf_eq r]
    _ = ∑ r : Fin m, ∑ j : Fin k, g j ⊗ₜ[R] (u j r • q r) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [TensorProduct.sum_tmul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [TensorProduct.smul_tmul]
    _ = ∑ j : Fin k, g j ⊗ₜ[R] (∑ r : Fin m, u j r • q r) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [TensorProduct.tmul_sum]
    _ = 0 := by
          simp_rw [hq_zero, TensorProduct.tmul_zero, Finset.sum_const_zero]

end NoetherianPi

/-! ### 4. Degree-wise finite support, flatness of quotient, and `tensorPiMap` -/

section DegreeWiseFinSupp

private lemma homogeneousComponent_mul_eq_zero_of_forall_le {σ R : Type*} [CommRing R]
    {c f : MvPowerSeries σ R} {d : ℕ} (hf : ∀ k ≤ d, homogeneousComponent k f = 0) :
    homogeneousComponent d (c * f) = 0 := by
  classical
  ext α
  rw [coeff_homogeneousComponent, coeff_zero]
  split_ifs with hdeg
  · rw [coeff_mul]
    refine Finset.sum_eq_zero fun uv huv ↦ ?_
    rw [Finset.mem_antidiagonal] at huv
    have huv_deg : uv.1.degree + uv.2.degree = d := by rw [← map_add, huv, hdeg]
    have hle : uv.2.degree ≤ d := by omega
    have hzero := congrArg (coeff uv.2) (hf uv.2.degree hle)
    simp only [coeff_homogeneousComponent, ite_true, coeff_zero] at hzero
    rw [hzero, mul_zero]
  · rfl

/-- The `MvPowerSeries σ R`-submodule of `Λ → MvPowerSeries σ R` consisting of families
`(f_λ)_{λ ∈ Λ}` with degree-wise finite support: for every `d : ℕ`, only finitely many `λ`
have nonzero degree-`d` homogeneous component. -/
@[expose] public def degreeWiseFinSuppSubmodule (Λ σ R : Type*) [CommRing R] :
    Submodule (MvPowerSeries σ R) (Λ → MvPowerSeries σ R) where
  carrier := {f : Λ → MvPowerSeries σ R |
    ∀ d : ℕ, {l : Λ | MvPowerSeries.homogeneousComponent d (f l) ≠ 0}.Finite}
  zero_mem' d := by simp
  add_mem' {f g} hf hg d := by
    refine ((hf d).union (hg d)).subset fun l hl ↦ ?_
    simp only [Set.mem_ofPred_eq, Pi.add_apply, map_add, ne_eq] at hl
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
    exact hl (by rw [hnot.1, hnot.2, add_zero])
  smul_mem' c {f} hf d := by
    have hfin : (⋃ k ∈ Finset.range (d + 1),
        {l : Λ | MvPowerSeries.homogeneousComponent k (f l) ≠ 0}).Finite :=
      (Finset.finite_toSet _).biUnion fun k _ ↦ hf k
    refine hfin.subset fun l hl ↦ ?_
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, ne_eq] at hl
    by_contra hnot
    simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq, ne_eq, not_exists,
      not_not] at hnot
    exact hl (homogeneousComponent_mul_eq_zero_of_forall_le fun k hk ↦
      hnot k (Nat.lt_succ_of_le hk))

/-- Defining formula for `MvPowerSeries.degreeWiseFinSuppSubmodule`. -/
public theorem degreeWiseFinSuppSubmodule_def (Λ σ R : Type*) [CommRing R] :
    (degreeWiseFinSuppSubmodule Λ σ R : Set (Λ → MvPowerSeries σ R)) =
      {f : Λ → MvPowerSeries σ R |
        ∀ d : ℕ, {l : Λ | MvPowerSeries.homogeneousComponent d (f l) ≠ 0}.Finite} :=
  rfl

/-- Membership characterization for `MvPowerSeries.degreeWiseFinSuppSubmodule`. -/
@[grind =]
public theorem mem_degreeWiseFinSuppSubmodule_iff {Λ σ R : Type*} [CommRing R]
    {f : Λ → MvPowerSeries σ R} :
    f ∈ degreeWiseFinSuppSubmodule Λ σ R ↔
      ∀ d : ℕ, {l : Λ | MvPowerSeries.homogeneousComponent d (f l) ≠ 0}.Finite :=
  Iff.rfl

/-- Over a field `F` and finite variable set `σ`, a family `f : Λ → MvPowerSeries σ F` has
degree-wise finite support if and only if for every `d : ℕ`, only finitely many entries lie
outside `maximalIdeal (MvPowerSeries σ F) ^ d`. -/
public theorem mem_degreeWiseFinSuppSubmodule_iff_maximalIdeal {F σ Λ : Type*} [Field F]
    [Finite σ] {f : Λ → MvPowerSeries σ F} :
    f ∈ degreeWiseFinSuppSubmodule Λ σ F ↔
      ∀ d : ℕ, {l : Λ | f l ∉ IsLocalRing.maximalIdeal (MvPowerSeries σ F) ^ d}.Finite := by
  rw [mem_degreeWiseFinSuppSubmodule_iff]
  constructor
  · intro hf d
    have hfin : (⋃ k ∈ Finset.range d,
        {l : Λ | MvPowerSeries.homogeneousComponent k (f l) ≠ 0}).Finite :=
      (Finset.finite_toSet _).biUnion fun k _ ↦ hf k
    refine hfin.subset fun l hl ↦ ?_
    simp only [Set.mem_ofPred_eq] at hl
    rw [mem_maximalIdeal_pow_iff_homogeneousComponent] at hl
    push Not at hl
    simpa [Set.mem_iUnion, Finset.mem_range] using hl
  · intro hf k
    refine (hf (k + 1)).subset fun l hl ↦ ?_
    simp only [Set.mem_ofPred_eq, ne_eq] at hl ⊢
    rw [mem_maximalIdeal_pow_iff_homogeneousComponent]
    push Not
    exact ⟨k, Nat.lt_succ_self k, hl⟩

private lemma mem_ideal_of_mem_ideal_smul_top_pi {R : Type*} [CommRing R] {l : ℕ}
    {I : Ideal R} {δ : Fin l → R} (hδ : δ ∈ I • (⊤ : Submodule R (Fin l → R))) (i : Fin l) :
    δ i ∈ I := by
  have hmem := Submodule.mem_map_of_mem (f := LinearMap.proj i) hδ
  have hle : Submodule.map (LinearMap.proj (R := R) (φ := fun _ : Fin l ↦ R) i)
      (I • (⊤ : Submodule R (Fin l → R))) ≤ I := by
    rw [Submodule.map_smul'', Submodule.map_top]
    exact Submodule.smul_le.mpr fun r hr x _ ↦ I.mul_mem_right x hr
  exact hle hmem

/-- Over a field `F` and finite variable set `σ`, the quotient
`(Λ → MvPowerSeries σ F) ⧸ degreeWiseFinSuppSubmodule Λ σ F` is flat over `MvPowerSeries σ F`. -/
public theorem flat_quotient_degreeWiseFinSuppSubmodule {F σ : Type*} [Field F] [Finite σ]
    (Λ : Type*) :
    Module.Flat (MvPowerSeries σ F)
      ((Λ → MvPowerSeries σ F) ⧸ degreeWiseFinSuppSubmodule Λ σ F) := by
  classical
  let R := MvPowerSeries σ F
  let 𝔪 := IsLocalRing.maximalIdeal R
  let M := degreeWiseFinSuppSubmodule Λ σ F
  have hcomp : IsAdicComplete 𝔪 R := isAdicComplete_maximalIdeal_of_field
  have hhaus : IsHausdorff 𝔪 R := hcomp.toIsHausdorff
  have hflatP : Module.Flat R (Λ → R) := Module.Flat.pi_of_isNoetherianRing Λ
  refine Module.Flat.of_forall_isTrivialRelation fun {l} {a} {qbar} hsum ↦ ?_
  choose q hq using fun i ↦ M.mkQ_surjective (qbar i)
  let w : Λ → R := ∑ i : Fin l, a i • q i
  have hw_mem : w ∈ M := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change M.mkQ (∑ i : Fin l, a i • q i) = 0
    simpa only [map_sum, map_smul, Submodule.mkQ_apply, hq] using hsum
  have hw_fin : ∀ d : ℕ, {lam : Λ | w lam ∉ 𝔪 ^ d}.Finite :=
    (mem_degreeWiseFinSuppSubmodule_iff_maximalIdeal).mp hw_mem
  let φ : (Fin l → R) →ₗ[R] R :=
    { toFun := fun v ↦ ∑ i : Fin l, a i * v i
      map_add' := fun u v ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ mul_left_comm (a i) r (v i) }
  let J : Ideal R := LinearMap.range φ
  obtain ⟨c, hc⟩ := 𝔪.exists_pow_inf_eq_pow_smul (M := R) J
  have hAR : ∀ (m : ℕ) {y : R}, y ∈ 𝔪 ^ (m + c) → y ∈ J →
      ∃ δ : Fin l → R, (∀ i, δ i ∈ 𝔪 ^ m) ∧ φ δ = y := by
    intro m y hym hyJ
    have hy_inf : y ∈ (𝔪 ^ (m + c) • (⊤ : Submodule R R)) ⊓ J :=
      ⟨by simpa [smul_eq_mul, Ideal.mul_top] using hym, hyJ⟩
    rw [hc (m + c) (Nat.le_add_left c m), Nat.add_sub_cancel] at hy_inf
    have hy_smul : y ∈ 𝔪 ^ m • J := Submodule.smul_mono le_rfl inf_le_right hy_inf
    have hJ_top : J = Submodule.map φ ⊤ := by rw [← LinearMap.range_eq_map]
    rw [hJ_top, ← Submodule.map_smul''] at hy_smul
    obtain ⟨δ, hδ_mem, hδ_eq⟩ := Submodule.mem_map.mp hy_smul
    exact ⟨δ, fun i ↦ mem_ideal_of_mem_ideal_smul_top_pi hδ_mem i, hδ_eq⟩
  have hchoose_δ : ∀ lam : Λ,
      ∃ δ : Fin l → R, φ δ = w lam ∧
        (w lam ≠ 0 → w lam ∈ 𝔪 ^ c →
          ∃ m : ℕ, w lam ∈ 𝔪 ^ (m + c) ∧ w lam ∉ 𝔪 ^ (m + 1 + c) ∧ ∀ i, δ i ∈ 𝔪 ^ m) ∧
        (w lam = 0 → δ = 0) := by
    intro lam
    by_cases hw0 : w lam = 0
    · exact ⟨0, by simp [hw0], fun h ↦ absurd hw0 h, fun _ ↦ rfl⟩
    · by_cases hwc : w lam ∈ 𝔪 ^ c
      · have hex_n : ∃ n : ℕ, w lam ∉ 𝔪 ^ n := by
          by_contra hall
          push Not at hall
          exact hw0 (hhaus.haus' (w lam) fun n ↦ by
            simpa [SModEq.zero, smul_eq_mul, Ideal.mul_top] using hall n)
        let n₀ : ℕ := Nat.find hex_n
        have hn₀_not : w lam ∉ 𝔪 ^ n₀ := Nat.find_spec hex_n
        have hc_lt : c < n₀ := by
          by_contra hle
          push Not at hle
          exact hn₀_not (Ideal.pow_le_pow_right hle hwc)
        let m : ℕ := n₀ - 1 - c
        have hmc : m + c = n₀ - 1 := by omega
        have hm1c : m + 1 + c = n₀ := by omega
        have hwm : w lam ∈ 𝔪 ^ (m + c) := by
          rw [hmc]
          exact of_not_not (Nat.find_min hex_n (by omega : n₀ - 1 < n₀))
        have hwJ : w lam ∈ J := ⟨fun i ↦ q i lam, by
          change ∑ i : Fin l, a i * q i lam = w lam
          simp [w, smul_eq_mul]⟩
        obtain ⟨δ, hδm, hδφ⟩ := hAR m hwm hwJ
        exact ⟨δ, hδφ, fun _ _ ↦ ⟨m, hwm, hm1c ▸ hn₀_not, hδm⟩, fun h ↦ absurd h hw0⟩
      · refine ⟨fun i ↦ q i lam, by simp [w, φ, smul_eq_mul], fun _ h ↦ absurd h hwc,
          fun h ↦ absurd h hw0⟩
  choose δ hδ_eq hδ_prop hδ_zero using hchoose_δ
  let δfun : Fin l → (Λ → R) := fun i lam ↦ δ lam i
  have hδ_mem : ∀ i : Fin l, δfun i ∈ M := fun i ↦ by
    rw [mem_degreeWiseFinSuppSubmodule_iff_maximalIdeal]
    intro d
    refine ((hw_fin c).union (hw_fin (d + c))).subset fun lam hlam ↦ ?_
    simp only [Set.mem_ofPred_eq, δfun] at hlam
    by_cases hw0 : w lam = 0
    · exact absurd (by rw [hδ_zero lam hw0]; exact zero_mem _) hlam
    · by_cases hwc : w lam ∈ 𝔪 ^ c
      · obtain ⟨m, _, hnot, hδm⟩ := hδ_prop lam hw0 hwc
        have hlt : m < d := by
          by_contra hle
          push Not at hle
          exact hlam (Ideal.pow_le_pow_right hle (hδm i))
        have hle_dc : m + 1 + c ≤ d + c := by omega
        exact Set.mem_union_right _ (fun hdc ↦ hnot (Ideal.pow_le_pow_right hle_dc hdc))
      · exact Set.mem_union_left _ hwc
  let q' : Fin l → (Λ → R) := fun i ↦ q i - δfun i
  have hq'sum : ∑ i : Fin l, a i • q' i = 0 := by
    funext lam
    simp only [q', Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib, Pi.zero_apply]
    rw [show (∑ i : Fin l, a i * δfun i lam) = φ (δ lam) from rfl, hδ_eq lam]
    simp [w, smul_eq_mul]
  obtain ⟨r, b, y, hqy, hba⟩ :=
    Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := R) (M := Λ → R) hq'sum
  refine ⟨r, b, fun j ↦ M.mkQ (y j), fun i ↦ ?_, hba⟩
  have hqi_mk : M.mkQ (q' i) = qbar i := by
    rw [← hq i]
    change M.mkQ (q i - δfun i) = M.mkQ (q i)
    simp only [map_sub, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero M).mpr (hδ_mem i),
      sub_zero]
  rw [← hqi_mk, hqy i, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ map_smul M.mkQ (b i j) (y j)

private lemma rTensor_injective_of_exact_of_flat {R M P N T : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]
    [AddCommGroup N] [Module R N] [AddCommGroup T] [Module R T]
    {i : M →ₗ[R] P} {π : P →ₗ[R] N} (hi : Function.Injective i) (hex : Function.Exact i π)
    (hπ : Function.Surjective π) [Module.Flat R N] :
    Function.Injective (i.rTensor T) := by
  let F := T →₀ R
  let p : F →ₗ[R] T := Finsupp.linearCombination R id
  have hp : Function.Surjective p := fun t ↦
    ⟨Finsupp.single t 1, by rw [show p = Finsupp.linearCombination R id from rfl,
      Finsupp.linearCombination_single, one_smul, id_eq]⟩
  let K := LinearMap.ker p
  let j : K →ₗ[R] F := K.subtype
  have hjp : Function.Exact j p := LinearMap.exact_subtype_ker_map p
  have hiF : Function.Injective (i.rTensor F) :=
    Module.Flat.rTensor_preserves_injective_linearMap i hi
  have hjN : Function.Injective (j.lTensor N) :=
    Module.Flat.lTensor_preserves_injective_linearMap j K.injective_subtype
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y, rfl⟩ := LinearMap.lTensor_surjective M hp x
  have hpy : (p.lTensor P) (i.rTensor F y) = 0 := by
    rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
      ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply, hx]
  obtain ⟨z, hz⟩ := (_root_.lTensor_exact P hjp hp _).mp hpy
  have hπz : (j.lTensor N) (π.rTensor K z) = 0 := by
    rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
      ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply, hz,
      ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hex.linearMap_comp_eq_zero,
      LinearMap.rTensor_zero, LinearMap.zero_apply]
  have hπz0 : π.rTensor K z = 0 := hjN (hπz.trans (map_zero _).symm)
  obtain ⟨w, hw⟩ := (_root_.rTensor_exact K hex hπ _).mp hπz0
  have hy_eq : y = j.lTensor M w := hiF <| by
    rw [← hz, ← hw, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
      LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]
  rw [hy_eq, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hjp.linearMap_comp_eq_zero,
    LinearMap.lTensor_zero, LinearMap.zero_apply]

/-- Over a field `F` and finite variable set `σ`, the canonical product-tensor map
`Module.tensorPiMap (degreeWiseFinSuppSubmodule Λ σ F) Q` is injective for every `Λ` and family
of `MvPowerSeries σ F`-modules `Q`. -/
public theorem tensorPiMap_injective_degreeWiseFinSuppSubmodule {F σ : Type*} [Field F] [Finite σ]
    (Λ : Type*) {ι : Type*} (Q : ι → Type*) [∀ i, AddCommGroup (Q i)]
    [∀ i, Module (MvPowerSeries σ F) (Q i)] :
    Function.Injective
      (Module.tensorPiMap (R := MvPowerSeries σ F) (degreeWiseFinSuppSubmodule Λ σ F) Q) := by
  let R := MvPowerSeries σ F
  let M := degreeWiseFinSuppSubmodule Λ σ F
  have _ : Module.Flat R ((Λ → R) ⧸ M) := flat_quotient_degreeWiseFinSuppSubmodule Λ
  have hsub : Function.Injective (M.subtype.rTensor (∀ i, Q i)) :=
    rTensor_injective_of_exact_of_flat M.injective_subtype (LinearMap.exact_subtype_mkQ M)
      M.mkQ_surjective
  have hpi : Function.Injective (Module.tensorPiMap (R := R) (Λ → R) Q) :=
    Module.tensorPiMap_injective_of_pi_of_isNoetherianRing Λ Q
  intro z₁ z₂ hz
  apply hsub
  apply hpi
  ext i
  rw [Module.tensorPiMap_rTensor, Module.tensorPiMap_rTensor, hz]

/-- Given an `F`-vector-space basis `b : Module.Basis Λ F K` of a field extension `K / F` and
finite variable set `σ`, `MvPowerSeries σ K` is `MvPowerSeries σ F`-linearly isomorphic to
`degreeWiseFinSuppSubmodule Λ σ F`. -/
@[expose] public def fieldExtensionLinearEquivDegreeWiseFinSupp {F K σ Λ : Type*} [Field F]
    [Field K] [Algebra F K] [Finite σ] (b : Module.Basis Λ F K) :
    MvPowerSeries σ K ≃ₗ[MvPowerSeries σ F] degreeWiseFinSuppSubmodule Λ σ F where
  toFun f :=
    ⟨fun lam α ↦ b.repr (coeff α f) lam, fun d ↦ by
      classical
      have hfin : (⋃ α ∈ (Finsupp.finite_of_degree_eq (σ := σ) d).toFinset,
          ((b.repr (coeff α f)).support : Set Λ)).Finite :=
        (Finset.finite_toSet _).biUnion fun α _ ↦ Finset.finite_toSet _
      refine hfin.subset fun lam hlam ↦ ?_
      let g : MvPowerSeries σ F := fun α ↦ b.repr (coeff α f) lam
      have hlam' : homogeneousComponent d g ≠ 0 := hlam
      have hex : ∃ α : σ →₀ ℕ, coeff α (homogeneousComponent d g) ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hlam' (ext fun α ↦ by simpa using hall α)
      obtain ⟨α, hα⟩ := hex
      rw [coeff_homogeneousComponent] at hα
      split_ifs at hα with hdeg
      · simp only [Set.mem_iUnion, Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
          Finsupp.mem_support_iff, ne_eq]
        exact ⟨α, hdeg, hα⟩
      · exact absurd rfl hα⟩
  invFun g := fun α ↦
    b.repr.symm <| Finsupp.ofSupportFinite (fun lam ↦ coeff α (g.1 lam)) <| by
      refine (g.2 α.degree).subset fun lam hlam ↦ ?_
      simp only [Function.mem_support, ne_eq] at hlam
      simp only [Set.mem_ofPred_eq, ne_eq]
      intro hzero
      have hc := congrArg (coeff α) hzero
      simp only [coeff_homogeneousComponent, ite_true, coeff_zero] at hc
      exact hlam hc
  left_inv f := by
    ext α
    have key : ∀ (hs : (fun lam ↦ b.repr (coeff α f) lam).support.Finite),
        b.repr.symm (Finsupp.ofSupportFinite (fun lam ↦ b.repr (coeff α f) lam) hs) =
          coeff α f := fun hs ↦ by
      have heq : Finsupp.ofSupportFinite (fun lam ↦ b.repr (coeff α f) lam) hs =
          b.repr (coeff α f) :=
        Finsupp.ext fun lam ↦ congrFun Finsupp.ofSupportFinite_coe lam
      rw [heq, b.repr.symm_apply_apply]
    exact key _
  right_inv g := by
    refine Subtype.ext (funext fun lam ↦ MvPowerSeries.ext fun α ↦ ?_)
    have key : ∀ (s : Λ → F) (hs : s.support.Finite),
        b.repr (b.repr.symm (Finsupp.ofSupportFinite s hs)) lam = s lam := fun s hs ↦ by
      rw [b.repr.apply_symm_apply, Finsupp.ofSupportFinite_coe]
    exact key (fun l ↦ coeff α (g.1 l)) _
  map_add' f₁ f₂ := by
    refine Subtype.ext (funext fun lam ↦ MvPowerSeries.ext fun α ↦ ?_)
    have key : b.repr (coeff α (f₁ + f₂)) lam =
        b.repr (coeff α f₁) lam + b.repr (coeff α f₂) lam := by
      rw [map_add, map_add, Finsupp.coe_add, Pi.add_apply]
    exact key
  map_smul' r f := by
    refine Subtype.ext (funext fun lam ↦ MvPowerSeries.ext fun α ↦ ?_)
    let g : MvPowerSeries σ F := fun β ↦ b.repr (coeff β f) lam
    have key : b.repr (coeff α (r • f)) lam = coeff α (r * g) := by
      have hsmul : r • f = map (algebraMap F K) r * f := rfl
      classical
      rw [hsmul, coeff_mul, coeff_mul, map_sum, ← Finsupp.lapply_apply (R := F) lam, map_sum]
      refine Finset.sum_congr rfl fun uv _ ↦ ?_
      simp only [Finsupp.lapply_apply, coeff_map]
      have halg : algebraMap F K (coeff uv.1 r) * coeff uv.2 f =
          coeff uv.1 r • coeff uv.2 f := (Algebra.smul_def _ _).symm
      rw [halg, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      rfl
    exact key

/-- Defining formula for `MvPowerSeries.fieldExtensionLinearEquivDegreeWiseFinSupp`. -/
public theorem fieldExtensionLinearEquivDegreeWiseFinSupp_def {F K σ Λ : Type*} [Field F]
    [Field K] [Algebra F K] [Finite σ] (b : Module.Basis Λ F K) (f : MvPowerSeries σ K)
    (lam : Λ) :
    (fieldExtensionLinearEquivDegreeWiseFinSupp (σ := σ) b f : Λ → MvPowerSeries σ F) lam =
      fun α ↦ b.repr (coeff α f) lam :=
  rfl

/-- Coefficient evaluation of `fieldExtensionLinearEquivDegreeWiseFinSupp`. -/
@[simp, grind =]
public theorem coeff_fieldExtensionLinearEquivDegreeWiseFinSupp_apply {F K σ Λ : Type*} [Field F]
    [Field K] [Algebra F K] [Finite σ] (b : Module.Basis Λ F K) (f : MvPowerSeries σ K)
    (lam : Λ) (α : σ →₀ ℕ) :
    coeff α ((fieldExtensionLinearEquivDegreeWiseFinSupp (σ := σ) b f :
      Λ → MvPowerSeries σ F) lam) = b.repr (coeff α f) lam :=
  rfl

/-- Coefficient evaluation of the inverse of `fieldExtensionLinearEquivDegreeWiseFinSupp`. -/
@[simp, grind =]
public theorem coeff_fieldExtensionLinearEquivDegreeWiseFinSupp_symm_apply {F K σ Λ : Type*}
    [Field F] [Field K] [Algebra F K] [Finite σ] (b : Module.Basis Λ F K)
    (g : degreeWiseFinSuppSubmodule Λ σ F) (α : σ →₀ ℕ) :
    coeff α ((fieldExtensionLinearEquivDegreeWiseFinSupp (σ := σ) b).symm g) =
      ∑ᶠ lam : Λ, coeff α (g.1 lam) • b lam := by
  have key : ∀ (hs : (fun lam : Λ ↦ coeff α (g.1 lam)).support.Finite),
      b.repr.symm (Finsupp.ofSupportFinite (fun lam ↦ coeff α (g.1 lam)) hs) =
        ∑ᶠ lam : Λ, coeff α (g.1 lam) • b lam := fun hs ↦ by
    rw [Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply, Finsupp.sum]
    symm
    refine finsum_eq_sum_of_support_subset _
        (s := (Finsupp.ofSupportFinite (fun lam ↦ coeff α (g.1 lam)) hs).support)
        fun lam hlam ↦ ?_
    simp only [Function.mem_support, ne_eq, Finset.mem_coe, Finsupp.mem_support_iff,
      Finsupp.ofSupportFinite_coe] at hlam ⊢
    intro h0
    exact hlam (by rw [h0, zero_smul])
  exact key _

/-- For any field extension `K / F` and finite variable set `σ`, the canonical product-tensor map
`Module.tensorPiMap (R := MvPowerSeries σ F) (MvPowerSeries σ K) Q` is injective for every
family of `MvPowerSeries σ F`-modules `Q`. -/
public theorem tensorPiMap_injective_of_field_extension {F K σ : Type*} [Field F] [Field K]
    [Algebra F K] [Finite σ] {ι : Type*} (Q : ι → Type*) [∀ i, AddCommGroup (Q i)]
    [∀ i, Module (MvPowerSeries σ F) (Q i)] :
    Function.Injective (Module.tensorPiMap (R := MvPowerSeries σ F) (MvPowerSeries σ K) Q) := by
  let b := Module.Basis.ofVectorSpace F K
  let e := fieldExtensionLinearEquivDegreeWiseFinSupp (σ := σ) b
  have hinj_sub : Function.Injective (Module.tensorPiMap (R := MvPowerSeries σ F)
      (degreeWiseFinSuppSubmodule (Module.Basis.ofVectorSpaceIndex F K) σ F) Q) :=
    tensorPiMap_injective_degreeWiseFinSuppSubmodule _ Q
  have hinj_rTensor : Function.Injective (e.toLinearMap.rTensor (∀ i, Q i)) :=
    (LinearEquiv.rTensor (∀ i, Q i) e).injective
  intro z₁ z₂ hz
  apply hinj_rTensor
  apply hinj_sub
  ext i
  rw [Module.tensorPiMap_rTensor, Module.tensorPiMap_rTensor, hz]

end DegreeWiseFinSupp

end MvPowerSeries
