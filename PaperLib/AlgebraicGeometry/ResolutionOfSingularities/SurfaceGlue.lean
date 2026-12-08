module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Excellence
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.TensorProduct.Basic
import TauCeti.RingTheory.AdicCompletion.AlgHom
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.AdicCompletion.Flat.Basic
import TauCeti.RingTheory.AdicCompletion.LocalRing
import TauCeti.RingTheory.AdicCompletion.Pow
import TauCeti.RingTheory.CohenMacaulay.Flat
import TauCeti.RingTheory.CohenMacaulay.Ring
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.Henselian.Idempotent
import TauCeti.RingTheory.Henselian.Ideal
import TauCeti.RingTheory.Henselian.Integral
import TauCeti.RingTheory.LocalRing.Monogenic
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
import TauCeti.RingTheory.RegularLocalRing.Descent
import TauCeti.RingTheory.RegularLocalRing.Flat
import TauCeti.RingTheory.SerreCondition.Basic
import TauCeti.RingTheory.SerreCondition.Normal

/-!
# Finite Excellence Permanence and Analytic Normality for Surfaces

This module supplies the commutative-algebraic excellence permanence and analytic normality layer
for Lipman's resolution of excellent surfaces:

1. Permanence of `TauCeti.Excellence.GeometricallyRegular` under localization
   (`AlgebraicGeometry.geometricallyRegular_of_isLocalization`) and arbitrary finite base-field
   extensions (`AlgebraicGeometry.geometricallyRegular_baseChange_finite`), and permanence of
   `TauCeti.Excellence.IsGRing`, `TauCeti.Excellence.IsExcellentRing`, and
   `AlgebraicGeometry.IsExcellentScheme` under finite algebras and finite morphisms
   (`TauCeti.Excellence.IsGRing.of_finite`, `TauCeti.Excellence.IsExcellentRing.of_finite`,
   `AlgebraicGeometry.IsExcellentScheme.of_isFinite`).
2. Analytic normality of two-dimensional normal local G-rings
   (`AlgebraicGeometry.isDomain_and_isIntegrallyClosed_adicCompletion_of_regularAlgebraMap`):
   the maximal-ideal completion `Â` of a Noetherian normal local domain `(A, 𝔪)` of Krull
   dimension at most `2` with regular completion map `A → Â` is an integrally closed domain.

The companion scheme-theoretic gluing steps—flat descent of blowup regularity from the completion,
global single-blowup strong resolution of integral normal excellent surfaces, and disjoint-union
normalization reduction from general reduced excellent surfaces—are formalized in
`PaperLib.AlgebraicGeometry.ResolutionOfSingularities.SurfaceComponents`.
-/

public section

universe u v w

open CategoryTheory IsLocalRing Polynomial TensorProduct
open scoped Polynomial
open TauCeti TauCeti.Excellence

namespace AlgebraicGeometry

/-! ### 1. Permanence of Geometric Regularity, G-rings, and Excellence under Finite Maps -/

section FiniteExcellence

/-- Localization preserves geometric regularity over a field `k`. -/
theorem geometricallyRegular_of_isLocalization {k : Type u} {B : Type v} {C : Type w}
    [Field k] [CommRing B] [Algebra k B] [CommRing C] [Algebra k C] [Algebra B C]
    [IsScalarTower k B C] [GeometricallyRegular k B] (M : Submonoid B) [IsLocalization M C] :
    GeometricallyRegular k C where
  isNoetherianRing :=
    have := ‹GeometricallyRegular k B›.isNoetherianRing
    IsLocalization.isNoetherianRing M C inferInstance
  isRegularRing_tensorProduct L _ _ _ _ := by
    let φ₀ : L ⊗[k] B →ₐ[k] L ⊗[k] C :=
      Algebra.TensorProduct.map (AlgHom.id k L) (IsScalarTower.toAlgHom k B C)
    let φ : L ⊗[k] B →ₐ[L] L ⊗[k] C :=
      { φ₀ with commutes' := fun l ↦ by change φ₀ (l ⊗ₜ 1) = l ⊗ₜ 1; simp [φ₀] }
    let : Algebra (L ⊗[k] B) (L ⊗[k] C) := φ.toRingHom.toAlgebra
    have : IsScalarTower L (L ⊗[k] B) (L ⊗[k] C) := .of_algebraMap_eq fun l ↦ (φ.commutes l).symm
    have hH : (algebraMap (L ⊗[k] B) (L ⊗[k] C)).comp
        (Algebra.TensorProduct.includeRight (R := k) (A := L) (B := B)).toRingHom =
        (Algebra.TensorProduct.includeRight (R := k) (A := L) (B := C)).toRingHom.comp
          (algebraMap B C) := by
      ext b
      change φ (1 ⊗ₜ b) = 1 ⊗ₜ algebraMap B C b
      simp [φ, φ₀]
    have hloc : IsLocalization
        (M.map (Algebra.TensorProduct.includeRight (R := k) (A := L) (B := B))) (L ⊗[k] C) :=
      IsLocalization.tensorProduct_tensorProduct_right k L M C hH
    have hreg : IsRegularRing (L ⊗[k] B) := inferInstance
    exact IsRegularRing.of_isLocalization
      (M.map (Algebra.TensorProduct.includeRight (R := k) (A := L) (B := B))) (L ⊗[k] C)

/-- In positive characteristic `p ≠ 0`, for any finite field extension `L / k`, there exist
intermediate fields `k' ≤ L'` inside `AlgebraicClosure L` with `k' / k` finite purely inseparable,
`L ⊆ L'`, and `L' / k'` finite separable. -/
private lemma exists_purelyInseparable_separable_cover (k : Type u) (L : Type v) (p : ℕ)
    [Field k] [CharP k p] (hp0 : p ≠ 0) [Field L] [Algebra k L] [Module.Finite k L] :
    ∃ (k' : IntermediateField k (AlgebraicClosure L))
      (L' : IntermediateField k (AlgebraicClosure L))
      (hle : k' ≤ L'),
      Module.Finite k k' ∧ IsPurelyInseparable k k' ∧
        (∀ x : L, algebraMap L (AlgebraicClosure L) x ∈ L') ∧
        (let : Algebra k' L' := (IntermediateField.inclusion hle).toAlgebra;
          Module.Finite k' L' ∧ Algebra.IsSeparable k' L') := by
  classical
  let Ω := AlgebraicClosure L
  have hpPrime : p.Prime := (CharP.char_is_prime_or_zero k p).resolve_right hp0
  have : Fact p.Prime := ⟨hpPrime⟩
  have : ExpChar k p := ExpChar.prime hpPrime
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  let b := Module.finBasis k L
  -- For each basis vector `b i`, write `minpoly k (b i) = expand k (p ^ n_i) g_i` with `g_i` sep.
  have hex : ∀ i, ∃ (n : ℕ) (g : k[X]), g.Separable ∧
      Polynomial.expand k (p ^ n) g = minpoly k (b i) := fun i ↦
    exists_separable_of_irreducible p
      (minpoly.irreducible (Algebra.IsIntegral.isIntegral (b i))) hp0
  choose n g hg_sep hg_exp using hex
  -- In the algebraically closed field `Ω`, extract `p^(n i)`-th roots of every coeff of `g i`.
  have hroot : ∀ (i) (j : ℕ), ∃ r : Ω, r ^ (p ^ n i) = algebraMap k Ω ((g i).coeff j) := by
    intro i j
    let qpoly : Polynomial Ω :=
      Polynomial.X ^ (p ^ n i) - Polynomial.C (algebraMap k Ω ((g i).coeff j))
    have hdeg : qpoly.degree ≠ 0 := by
      have hpos : 0 < p ^ n i := pow_pos hpPrime.pos (n i)
      have hdeg_eq : qpoly.degree = (p ^ n i : ℕ) := by
        rw [Polynomial.degree_sub_eq_left_of_degree_lt]
        · simp
        · calc (Polynomial.C (algebraMap k Ω ((g i).coeff j))).degree
              ≤ 0 := Polynomial.degree_C_le
            _ < (p ^ n i : ℕ) := by exact_mod_cast hpos
            _ = (Polynomial.X ^ (p ^ n i) : Polynomial Ω).degree := by simp
      rw [hdeg_eq]
      exact_mod_cast hpos.ne'
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root qpoly hdeg
    refine ⟨r, ?_⟩
    simpa [qpoly, Polynomial.IsRoot, sub_eq_zero] using hr
  choose r hr using hroot
  let S : Finset Ω :=
    Finset.univ.biUnion fun i ↦ (g i).support.image (fun j ↦ r i j)
  let k' : IntermediateField k Ω := IntermediateField.adjoin k (S : Set Ω)
  have hk'_fin : Module.Finite k k' := by
    refine IntermediateField.finiteDimensional_adjoin fun y hy ↦ ?_
    have hyS : y ∈ S := hy
    rcases Finset.mem_biUnion.mp hyS with ⟨i, -, hyi⟩
    rcases Finset.mem_image.mp hyi with ⟨j, -, rfl⟩
    refine ⟨Polynomial.X ^ (p ^ n i) - Polynomial.C ((g i).coeff j), ?_, ?_⟩
    · exact Polynomial.monic_X_pow_sub_C _ (pow_pos hpPrime.pos (n i)).ne'
    · simp [hr i j]
  have hk'_pi : IsPurelyInseparable k k' := by
    rw [IntermediateField.isPurelyInseparable_adjoin_iff_pow_mem k Ω p]
    intro y hy
    have hyS : y ∈ S := hy
    rcases Finset.mem_biUnion.mp hyS with ⟨i, -, hyi⟩
    rcases Finset.mem_image.mp hyi with ⟨j, -, rfl⟩
    exact ⟨n i, (g i).coeff j, (hr i j).symm⟩
  let L' : IntermediateField k Ω :=
    IntermediateField.adjoin k ((S : Set Ω) ∪ Set.range (fun i ↦ algebraMap L Ω (b i)))
  have hk'le : k' ≤ L' := IntermediateField.adjoin.mono _ _ _ Set.subset_union_left
  have hLsub : ∀ x : L, algebraMap L Ω x ∈ L' := fun x ↦ by
    have hx : x = ∑ i, b.repr x i • b i := (b.sum_repr x).symm
    rw [hx, map_sum]
    refine sum_mem fun i _ ↦ ?_
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
    exact mul_mem (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.subset_adjoin k _ (Or.inr ⟨i, rfl⟩))
  refine ⟨k', L', hk'le, hk'_fin, hk'_pi, hLsub, ?_⟩
  -- Prove `L'` is finite and separable over `k'`.
  let : Algebra k' L' := (IntermediateField.inclusion hk'le).toAlgebra
  have : IsScalarTower k k' L' := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k' L' Ω := .of_algebraMap_eq fun _ ↦ rfl
  have : CharP k' p := charP_of_injective_algebraMap (algebraMap k k').injective p
  have hL'_fin_k : Module.Finite k L' := by
    have hfinSet : ((S : Set Ω) ∪ Set.range (fun i ↦ algebraMap L Ω (b i))).Finite :=
      S.finite_toSet.union (Set.finite_range _)
    have : Finite ↑((S : Set Ω) ∪ Set.range (fun i ↦ algebraMap L Ω (b i))) :=
      hfinSet.to_subtype
    refine IntermediateField.finiteDimensional_adjoin fun y hy ↦ ?_
    rcases hy with hyS | ⟨i, rfl⟩
    · rcases Finset.mem_biUnion.mp (show y ∈ S from hyS) with ⟨i, -, hyi⟩
      rcases Finset.mem_image.mp hyi with ⟨j, -, rfl⟩
      exact ⟨Polynomial.X ^ (p ^ n i) - Polynomial.C ((g i).coeff j),
        Polynomial.monic_X_pow_sub_C _ (pow_pos hpPrime.pos (n i)).ne', by simp [hr i j]⟩
    · exact (Algebra.IsIntegral.isIntegral (R := k) (b i)).map
        (IsScalarTower.toAlgHom k L Ω)
  have hL'_fin_k' : Module.Finite k' L' := Module.Finite.of_restrictScalars_finite k k' L'
  have hbi_sep : ∀ i, IsSeparable k' (⟨algebraMap L Ω (b i), hLsub (b i)⟩ : L') := by
    intro i
    have hrmem : ∀ j ∈ (g i).support, r i j ∈ k' := fun j hj ↦
      IntermediateField.subset_adjoin k _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨j, hj, rfl⟩⟩)
    let hi : Polynomial k' :=
      ∑ j ∈ (g i).support.attach,
        Polynomial.C (⟨r i j.1, hrmem j.1 j.2⟩ : k') * Polynomial.X ^ j.1
    have hmap : hi.map (iterateFrobenius k' p (n i)) = (g i).map (algebraMap k k') := by
      ext j
      rw [Polynomial.coeff_map, Polynomial.coeff_map]
      have hcoeff : hi.coeff j =
          ∑ x ∈ (g i).support.attach,
            if j = x.1 then (⟨r i x.1, hrmem x.1 x.2⟩ : k') else 0 := by
        change (Polynomial.lcoeff k' j) hi = _
        dsimp only [hi]
        rw [map_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        exact Polynomial.coeff_C_mul_X_pow _ _ _
      rw [hcoeff]
      by_cases hj : j ∈ (g i).support
      · rw [Finset.sum_eq_single ⟨j, hj⟩]
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
          change (r i j) ^ (p ^ n i) = algebraMap k Ω ((g i).coeff j)
          exact hr i j
        · intro b _ hb
          exact ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext h.symm) hb
        · intro hmem; exact absurd (Finset.mem_attach _ _) hmem
      · rw [Finset.sum_eq_zero]
        · rw [Polynomial.notMem_support_iff.mp hj, map_zero, map_zero]
        · intro b _
          exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ b.2) hj
    have hhi_sep : hi.Separable := by
      have h1 : (hi.map (iterateFrobenius k' p (n i))).Separable := by
        rw [hmap]
        exact (Polynomial.separable_map (algebraMap k k')).mpr (hg_sep i)
      exact (Polynomial.separable_map (iterateFrobenius k' p (n i))).mp h1
    let xi : L' := ⟨algebraMap L Ω (b i), hLsub (b i)⟩
    have haeval_zero : Polynomial.aeval xi hi = 0 := by
      have hpow : (Polynomial.aeval xi hi) ^ (p ^ n i) = 0 := by
        apply Subtype.ext
        change (IsScalarTower.toAlgHom k' L' Ω) ((Polynomial.aeval xi hi) ^ (p ^ n i)) = 0
        rw [map_pow, ← Polynomial.aeval_algHom_apply]
        have hxi_coe : (IsScalarTower.toAlgHom k' L' Ω) xi = algebraMap L Ω (b i) := rfl
        rw [hxi_coe, ← Polynomial.aeval_map_algebraMap Ω]
        have hfr : (Polynomial.aeval (algebraMap L Ω (b i)) (hi.map (algebraMap k' Ω))) ^
            (p ^ n i) =
            Polynomial.aeval ((algebraMap L Ω (b i)) ^ (p ^ n i))
              ((g i).map (algebraMap k Ω)) := by
          simp only [hi, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
            Polynomial.map_pow, Polynomial.map_X, map_sum, map_mul, Polynomial.aeval_C,
            Polynomial.aeval_X_pow]
          rw [← iterateFrobenius_def (R := Ω) p (n i), map_sum]
          have hsum_g : (g i).map (algebraMap k Ω) =
              ∑ j ∈ (g i).support.attach,
                Polynomial.C (algebraMap k Ω ((g i).coeff j.1)) * Polynomial.X ^ j.1 := by
            conv_lhs => rw [(g i).as_sum_support_C_mul_X_pow]
            rw [Polynomial.map_sum, ← Finset.sum_attach (g i).support]
            refine Finset.sum_congr rfl fun j _ ↦ by simp
          rw [hsum_g, map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_mul, map_pow, iterateFrobenius_def, iterateFrobenius_def,
            ← pow_mul, mul_comm, pow_mul]
          simp only [Algebra.algebraMap_self, RingHom.id_apply, Polynomial.aeval_mul,
            Polynomial.aeval_C, Polynomial.aeval_X_pow]
          rw [mul_comm]
          change r i j.1 ^ p ^ n i * ((algebraMap L Ω) (b i) ^ p ^ n i) ^ j.1 = _
          rw [hr i j.1]
        rw [hfr]
        have hmin : Polynomial.aeval (algebraMap L Ω (b i)) (minpoly k (b i)) = 0 := by
          change Polynomial.aeval ((IsScalarTower.toAlgHom k L Ω) (b i)) (minpoly k (b i)) = 0
          rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
        rw [← hg_exp i, Polynomial.expand_aeval] at hmin
        simpa [Polynomial.aeval_map_algebraMap] using hmin
      exact eq_zero_of_pow_eq_zero hpow
    have hdvd : minpoly k' xi ∣ hi := minpoly.dvd k' xi haeval_zero
    exact hhi_sep.of_dvd hdvd
  have hL'_eq : (⊤ : IntermediateField k' L') =
      IntermediateField.adjoin k'
        (Set.range fun i ↦ (⟨algebraMap L Ω (b i), hLsub (b i)⟩ : L')) := by
    refine le_antisymm ?_ le_top
    intro x _
    have hxmem : x.1 ∈ IntermediateField.adjoin k
        ((S : Set Ω) ∪ Set.range (fun i ↦ algebraMap L Ω (b i))) := x.2
    let A : IntermediateField k' L' :=
      IntermediateField.adjoin k'
        (Set.range fun i ↦ (⟨algebraMap L Ω (b i), hLsub (b i)⟩ : L'))
    let M : IntermediateField k Ω :=
      (A.restrictScalars k).map (IsScalarTower.toAlgHom k L' Ω)
    have hle : L' ≤ M := by
      rw [IntermediateField.adjoin_le_iff]
      rintro y (hyS | ⟨i, rfl⟩)
      · refine ⟨⟨y, hk'le (IntermediateField.subset_adjoin k _ hyS)⟩, ?_, rfl⟩
        exact IntermediateField.algebraMap_mem A ⟨y, IntermediateField.subset_adjoin k _ hyS⟩
      · refine ⟨⟨algebraMap L Ω (b i), hLsub (b i)⟩, ?_, rfl⟩
        exact IntermediateField.subset_adjoin k' _ ⟨i, rfl⟩
    rcases hle hxmem with ⟨z, hz, hzx⟩
    have : z = x := Subtype.ext hzx
    exact this ▸ hz
  have hsep_adjoin : Algebra.IsSeparable k'
      (IntermediateField.adjoin k'
        (Set.range fun i ↦ (⟨algebraMap L Ω (b i), hLsub (b i)⟩ : L'))) := by
    rw [IntermediateField.isSeparable_adjoin_iff_isSeparable]
    rintro _ ⟨i, rfl⟩
    exact hbi_sep i
  have hsep_top : Algebra.IsSeparable k' (⊤ : IntermediateField k' L') := hL'_eq ▸ hsep_adjoin
  exact ⟨hL'_fin_k', AlgEquiv.Algebra.isSeparable IntermediateField.topEquiv⟩

/-- Base change of a geometrically regular `k`-algebra to ANY finite field extension `K / k` is
geometrically regular over `K`. -/
theorem geometricallyRegular_baseChange_finite {k : Type u} {K : Type v} {B : Type w}
    [Field k] [Field K] [Algebra k K] [Module.Finite k K]
    [CommRing B] [Algebra k B] [GeometricallyRegular k B] :
    GeometricallyRegular K (K ⊗[k] B) where
  isNoetherianRing := by
    have : IsNoetherianRing B := ‹GeometricallyRegular k B›.isNoetherianRing
    have : IsNoetherianRing (B ⊗[k] K) := Algebra.FiniteType.isNoetherianRing B (B ⊗[k] K)
    exact isNoetherianRing_of_ringEquiv (B ⊗[k] K) (Algebra.TensorProduct.comm k B K).toRingEquiv
  isRegularRing_tensorProduct L _ _ _ _ := by
    let : Algebra k L := ((algebraMap K L).comp (algebraMap k K)).toAlgebra
    have : IsScalarTower k K L := .of_algebraMap_eq fun _ ↦ rfl
    have : Module.Finite k L := Module.Finite.trans K L
    -- Cancel `L ⊗[K] (K ⊗[k] B) ≃ L ⊗[k] B`.
    suffices hLB : IsRegularRing (L ⊗[k] B) from
      IsRegularRing.of_ringEquiv
        (Algebra.TensorProduct.cancelBaseChange k K K L B).symm.toRingEquiv
    have : IsNoetherianRing B := ‹GeometricallyRegular k B›.isNoetherianRing
    obtain ⟨p, hp⟩ := CharP.exists k
    by_cases hp0 : p = 0
    · subst hp0
      have : CharZero k := CharP.charP_to_charZero k
      have : Algebra.IsSeparable k L := inferInstance
      have : Algebra.Etale k L :=
        ⟨Algebra.FormallyEtale.of_isSeparable k L,
          Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
      have : IsRegularRing B := GeometricallyRegular.isRegularRing k
      have : Algebra.Smooth B (B ⊗[k] L) := inferInstance
      have : IsRegularRing (B ⊗[k] L) := IsRegularRing.of_smooth (R := B)
      exact IsRegularRing.of_ringEquiv (Algebra.TensorProduct.comm k B L).toRingEquiv
    · obtain ⟨k', L', hk'le, hk'_fin, hk'_pi, hLsub, hL'_prop⟩ :=
        exists_purelyInseparable_separable_cover k L p hp0
      -- Step 1 & 2: `L' ⊗[k] B` is regular (keep `Algebra k' L'` local to this block).
      have hL'B_reg : IsRegularRing (L' ⊗[k] B) := by
        let : Algebra k' L' := (IntermediateField.inclusion hk'le).toAlgebra
        have : IsScalarTower k k' L' := .of_algebraMap_eq fun _ ↦ rfl
        have ⟨hL'_fin, hL'_sep⟩ := hL'_prop
        have hk'B_reg : IsRegularRing (k' ⊗[k] B) :=
          GeometricallyRegular.isRegularRing_tensorProduct' k'
        have hL'k'_et : Algebra.Etale k' L' :=
          ⟨Algebra.FormallyEtale.of_isSeparable k' L',
            Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
        have : IsNoetherianRing (k' ⊗[k] B) :=
          have : IsNoetherianRing (B ⊗[k] k') := Algebra.FiniteType.isNoetherianRing B (B ⊗[k] k')
          isNoetherianRing_of_ringEquiv (B ⊗[k] k') (Algebra.TensorProduct.comm k B k').toRingEquiv
        have hsm_base : Algebra.Smooth (k' ⊗[k] B) ((k' ⊗[k] B) ⊗[k'] L') := inferInstance
        have hreg' : IsRegularRing ((k' ⊗[k] B) ⊗[k'] L') :=
          IsRegularRing.of_smooth (R := k' ⊗[k] B)
        have heq : ((k' ⊗[k] B) ⊗[k'] L') ≃ₐ[k'] L' ⊗[k] B :=
          (Algebra.TensorProduct.comm k' (k' ⊗[k] B) L').trans
            (Algebra.TensorProduct.cancelBaseChange k k' k' L' B)
        exact IsRegularRing.of_ringEquiv heq.toRingEquiv
      -- Step 3: `L ⊗[k] B → (L ⊗[k] B) ⊗[L] L' ≃ L' ⊗[k] B` is faithfully flat.
      let ιL : L →ₐ[k] L' :=
        { toFun := fun x ↦ ⟨algebraMap L (AlgebraicClosure L) x, hLsub x⟩
          map_one' := Subtype.ext (map_one _)
          map_mul' := fun x y ↦ Subtype.ext (map_mul _ x y)
          map_zero' := Subtype.ext (map_zero _)
          map_add' := fun x y ↦ Subtype.ext (map_add _ x y)
          commutes' := fun c ↦ Subtype.ext (IsScalarTower.algebraMap_apply k L _ c).symm }
      let : Algebra L L' := ιL.toRingHom.toAlgebra
      have : IsScalarTower k L L' := .of_algebraMap_eq fun c ↦ (ιL.commutes c).symm
      have : Module.Free L L' := Module.Free.of_divisionRing L L'
      have : Module.FaithfullyFlat L L' :=
        Module.FaithfullyFlat.of_linearEquiv L _ (Module.Free.chooseBasis L L').repr
      have hff : Module.FaithfullyFlat (L ⊗[k] B) ((L ⊗[k] B) ⊗[L] L') := inferInstance
      have heq2 : L' ⊗[k] B ≃ₐ[L] (L ⊗[k] B) ⊗[L] L' :=
        (Algebra.TensorProduct.cancelBaseChange k L L L' B).symm.trans
          (Algebra.TensorProduct.comm L L' (L ⊗[k] B))
      have hreg_ff : IsRegularRing ((L ⊗[k] B) ⊗[L] L') :=
        IsRegularRing.of_ringEquiv heq2.toRingEquiv
      exact IsRegularRing.of_faithfullyFlat (R := L ⊗[k] B) (S := (L ⊗[k] B) ⊗[L] L')

/-- For a finite `A`-algebra `B` and a prime `pB` of `B` lying over `pA` of `A`, the residue field
extension `κ(pA) → κ(pB)` is finite. -/
private theorem module_finite_residueField_of_finite {A : Type u} {B : Type v}
    [CommRing A] [CommRing B] [Algebra A B] [Module.Finite A B]
    (pA : Ideal A) [pA.IsPrime] (pB : Ideal B) [pB.IsPrime]
    (hcomap : pA = pB.comap (algebraMap A B)) :
    let : Algebra pA.ResidueField pB.ResidueField :=
      (Ideal.ResidueField.map pA pB (algebraMap A B) hcomap).toAlgebra
    Module.Finite pA.ResidueField pB.ResidueField := by
  let : Algebra pA.ResidueField pB.ResidueField :=
    (Ideal.ResidueField.map pA pB (algebraMap A B) hcomap).toAlgebra
  have : IsScalarTower A pA.ResidueField pB.ResidueField := .of_algebraMap_eq fun a ↦ by
    change algebraMap B pB.ResidueField (algebraMap A B a) =
      Ideal.ResidueField.map pA pB (algebraMap A B) hcomap (algebraMap A pA.ResidueField a)
    exact (Ideal.ResidueField.map_algebraMap pA pB (algebraMap A B) hcomap a).symm
  let : Algebra B pB.ResidueField := inferInstance
  have : IsScalarTower A B pB.ResidueField := .of_algebraMap_eq fun _ ↦ rfl
  let φ : pA.ResidueField ⊗[A] B →ₐ[pA.ResidueField] pB.ResidueField :=
    Algebra.TensorProduct.lift (Algebra.ofId pA.ResidueField pB.ResidueField)
      (IsScalarTower.toAlgHom A B pB.ResidueField) (fun _ _ ↦ Commute.all _ _)
  have hfin_range : Module.Finite pA.ResidueField φ.range :=
    Module.Finite.of_surjective φ.rangeRestrict.toLinearMap φ.rangeRestrict_surjective
  have : Algebra.IsIntegral pA.ResidueField φ.range := Algebra.IsIntegral.of_finite _ _
  have hfield_range : IsField φ.range :=
    (Algebra.IsIntegral.isField_iff_isField (R := pA.ResidueField) (S := φ.range)
      (algebraMap pA.ResidueField φ.range).injective).mp (Field.toIsField pA.ResidueField)
  have hmem_B : ∀ b : B, algebraMap B pB.ResidueField b ∈ φ.range := fun b ↦
    ⟨1 ⊗ₜ[A] b, by
      change φ (1 ⊗ₜ[A] b) = algebraMap B pB.ResidueField b
      dsimp only [φ]
      rw [Algebra.TensorProduct.lift_tmul]
      simp⟩
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective (R := Localization.AtPrime pB) y
    obtain ⟨⟨b, s⟩, hsx⟩ := IsLocalization.surj pB.primeCompl x
    have hsb : algebraMap B pB.ResidueField s ≠ 0 := by
      intro h0
      have hmem : algebraMap B (Localization.AtPrime pB) s ∈
          maximalIdeal (Localization.AtPrime pB) :=
        Ideal.Quotient.eq_zero_iff_mem.mp h0
      exact IsLocalRing.notMem_maximalIdeal.mpr
        (IsLocalization.map_units (Localization.AtPrime pB) s) hmem
    have hs_mem : algebraMap B pB.ResidueField s ∈ φ.range := hmem_B s
    have hinv_mem : (algebraMap B pB.ResidueField s)⁻¹ ∈ φ.range := by
      obtain ⟨u, hu⟩ := hfield_range.mul_inv_cancel (a := ⟨_, hs_mem⟩) (by
        intro h0
        exact hsb (congrArg Subtype.val h0))
      have hval : algebraMap B pB.ResidueField s * u.1 = 1 := congrArg Subtype.val hu
      have hu_eq : u.1 = (algebraMap B pB.ResidueField s)⁻¹ :=
        inv_eq_of_mul_eq_one_right hval |>.symm
      exact hu_eq ▸ u.2
    have hy_eq : IsLocalRing.residue (Localization.AtPrime pB) x =
        algebraMap B pB.ResidueField b * (algebraMap B pB.ResidueField s)⁻¹ := by
      apply mul_right_cancel₀ hsb
      rw [mul_assoc, inv_mul_cancel₀ hsb, mul_one]
      have h1 := congrArg (IsLocalRing.residue (Localization.AtPrime pB)) hsx
      rw [map_mul] at h1
      exact h1
    rw [hy_eq]
    exact φ.range.mul_mem (hmem_B b) hinv_mem
  exact Module.Finite.of_surjective φ.toLinearMap hsurj

/-- Base change of `B ⧸ qB^n` along the completion `A → Â` of a Noetherian local ring `A` is
bijective whenever `𝔪_A ≤ qB ∩ A`. -/
private theorem tensorQuotient_bijective {A : Type u} {B : Type v}
    [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [CommRing B] [Algebra A B]
    (qB : Ideal B) (hq : maximalIdeal A ≤ qB.comap (algebraMap A B)) (n : ℕ) :
    let Ahat := AdicCompletion (maximalIdeal A) A
    let T := B ⊗[A] Ahat
    let qT := qB.map (algebraMap B T)
    Function.Bijective (Ideal.quotientMap (I := qB ^ n) (qT ^ n) (algebraMap B T)
      (by rw [← Ideal.map_pow]; exact Ideal.le_comap_map)) := by
  intro Ahat T qT
  let φ := Ideal.quotientMap (I := qB ^ n) (qT ^ n) (algebraMap B T)
    (by rw [← Ideal.map_pow]; exact Ideal.le_comap_map)
  have hm_le : maximalIdeal A ^ n ≤ RingHom.ker (algebraMap A (B ⧸ qB ^ n)) := by
    intro a ha
    rw [RingHom.mem_ker, IsScalarTower.algebraMap_apply A B (B ⧸ qB ^ n),
      Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem]
    exact (Ideal.pow_right_mono hq n |>.trans (Ideal.le_comap_pow _ n)) ha
  let ψ₁ : Ahat →ₐ[A] B ⧸ qB ^ n :=
    (Ideal.Quotient.liftₐ (maximalIdeal A ^ n) (Algebra.ofId A (B ⧸ qB ^ n)) fun a ha ↦
      hm_le ha).comp (AdicCompletion.evalₐ (maximalIdeal A) n)
  let ψ₂ : B →ₐ[A] B ⧸ qB ^ n := Ideal.Quotient.mkₐ A (qB ^ n)
  let ψ : T →ₐ[A] B ⧸ qB ^ n :=
    Algebra.TensorProduct.lift ψ₂ ψ₁ (fun _ _ ↦ Commute.all _ _)
  have hker : qT ^ n ≤ RingHom.ker ψ.toRingHom := by
    change (qB.map (algebraMap B T)) ^ n ≤ _
    rw [← Ideal.map_pow, Ideal.map_le_iff_le_comap]
    intro b hb
    change ψ (b ⊗ₜ[A] 1) = 0
    dsimp only [ψ]
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hb
  let ψbar : T ⧸ qT ^ n →ₐ[A] B ⧸ qB ^ n := Ideal.Quotient.liftₐ (qT ^ n) ψ fun t ht ↦ hker ht
  have hleft : Function.LeftInverse ψbar φ := fun x ↦ by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    change ψ (b ⊗ₜ[A] 1) = Ideal.Quotient.mk (qB ^ n) b
    dsimp only [ψ]
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    rfl
  have hright : Function.RightInverse ψbar φ := fun y ↦ by
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective y
    have ht : ∃ b : B, Ideal.Quotient.mk (qT ^ n) t = φ (Ideal.Quotient.mk (qB ^ n) b) := by
      induction t using TensorProduct.inductionOn with
      | add t₁ t₂ h₁ h₂ =>
        rcases h₁ with ⟨b₁, hb₁⟩
        rcases h₂ with ⟨b₂, hb₂⟩
        exact ⟨b₁ + b₂, by simp [map_add, hb₁, hb₂]⟩
      | tmul b a =>
        obtain ⟨r, hr⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow
          (maximalIdeal A).fg_of_isNoetherianRing n a
        have hz : b ⊗ₜ[A] (a - algebraMap A Ahat r) ∈ qT ^ n := by
          have h1 : (1 : B) ⊗ₜ[A] (a - algebraMap A Ahat r) ∈ qT ^ n := by
            have hmap : ((maximalIdeal A ^ n).map (algebraMap A Ahat)).map
                (Algebra.TensorProduct.includeRight (R := A) (A := B)
                  (B := Ahat)).toRingHom ≤ qT ^ n := by
              rw [Ideal.map_map]
              have hcomp : (Algebra.TensorProduct.includeRight (R := A) (A := B)
                  (B := Ahat)).toRingHom.comp (algebraMap A Ahat) =
                  (algebraMap B T).comp (algebraMap A B) := by
                ext c
                change (1 : B) ⊗ₜ[A] algebraMap A Ahat c = (algebraMap A B c) ⊗ₜ[A] 1
                rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
                  TensorProduct.tmul_smul, TensorProduct.smul_tmul']
              rw [hcomp, ← Ideal.map_map]
              have hle : (maximalIdeal A ^ n).map (algebraMap A B) ≤ qB ^ n :=
                Ideal.map_le_iff_le_comap.mpr
                  ((Ideal.pow_right_mono hq n).trans (Ideal.le_comap_pow _ n))
              calc ((maximalIdeal A ^ n).map (algebraMap A B)).map (algebraMap B T)
                  ≤ (qB ^ n).map (algebraMap B T) := Ideal.map_mono hle
                _ = qT ^ n := Ideal.map_pow _ _ _
            exact hmap (Ideal.mem_map_of_mem _ hr)
          have hmul : (b ⊗ₜ[A] (1 : Ahat)) * ((1 : B) ⊗ₜ[A] (a - algebraMap A Ahat r)) =
              b ⊗ₜ[A] (a - algebraMap A Ahat r) := by
            simp [Algebra.TensorProduct.tmul_mul_tmul]
          rw [← hmul]
          exact Ideal.mul_mem_left _ _ h1
        refine ⟨r • b, ?_⟩
        have heq : (b ⊗ₜ[A] a) - ((r • b) ⊗ₜ[A] (1 : Ahat)) =
            b ⊗ₜ[A] (a - algebraMap A Ahat r) := by
          rw [TensorProduct.tmul_sub, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
            TensorProduct.smul_tmul']
        exact Ideal.Quotient.eq.mpr (heq ▸ hz)
    rcases ht with ⟨b, hb⟩
    rw [hb, hleft]
  exact ⟨hleft.injective, hright.surjective⟩

/-- Properties of localizing at an idempotent element `e` of a commutative ring `T`. -/
private theorem idempotent_away_quotient_bijective {T : Type u} [CommRing T]
    {e : T} (he : IsIdempotentElem e) (qT : Ideal T) (h1e : 1 - e ∈ qT) (n : ℕ) :
    let Te := Localization.Away e
    Function.Bijective (Ideal.quotientMap (I := qT ^ n)
      ((qT.map (algebraMap T Te)) ^ n) (algebraMap T Te)
      (by rw [← Ideal.map_pow]; exact Ideal.le_comap_map)) := by
  intro Te
  have he_pow : ∀ k : ℕ, e ^ (k + 1) = e := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, he.eq]
  have hmap_e : algebraMap T Te e = 1 := by
    have hu : IsUnit (algebraMap T Te e) :=
      IsLocalization.map_units Te (⟨e, Submonoid.mem_powers e⟩ : Submonoid.powers e)
    obtain ⟨u, hu⟩ := hu
    have hsq : (u : Te) * (u : Te) = (u : Te) := by
      rw [hu, ← map_mul, he.eq]
    have := congrArg (fun x : Te ↦ (u⁻¹ : Teˣ) * x) hsq
    simpa [← mul_assoc, ← hu] using this
  have hsurj : Function.Surjective (algebraMap T Te) := fun x ↦ by
    obtain ⟨⟨t, ⟨_, k, rfl⟩⟩, htx⟩ := IsLocalization.surj (.powers e) x
    refine ⟨t, ?_⟩
    have hpow1 : algebraMap T Te (e ^ k) = 1 := by rw [map_pow, hmap_e, one_pow]
    simpa [hpow1] using htx.symm
  have hker : RingHom.ker (algebraMap T Te) ≤ qT ^ n := by
    intro t ht
    rw [RingHom.mem_ker] at ht
    obtain ⟨⟨_, k, rfl⟩, hkt⟩ := (IsLocalization.map_eq_zero_iff (.powers e) Te t).mp ht
    cases n with
    | zero => rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | succ m =>
      have h1e_pow : (1 - e) ^ (m + 1) = 1 - e := by
        have h1 : IsIdempotentElem (1 - e) := he.one_sub
        induction m with
        | zero => simp
        | succ m ih => rw [pow_succ, ih, h1.eq]
      have h1e_mem : 1 - e ∈ qT ^ (m + 1) := h1e_pow ▸ Ideal.pow_mem_pow h1e (m + 1)
      cases k with
      | zero =>
        change e ^ 0 * t = 0 at hkt
        simp only [pow_zero, one_mul] at hkt
        rw [hkt]; exact zero_mem _
      | succ j =>
        change e ^ (j + 1) * t = 0 at hkt
        rw [he_pow j] at hkt
        have ht_eq : t = t * (1 - e) := by
          rw [mul_sub, mul_one, mul_comm, hkt, sub_zero]
        rw [ht_eq]
        exact Ideal.mul_mem_left _ t h1e_mem
  refine ⟨?_, ?_⟩
  · intro x y hxy
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.Quotient.eq] at hxy
    rw [← Ideal.map_pow, ← map_sub] at hxy
    have hsub : a - b ∈ ((qT ^ n).map (algebraMap T Te)).comap (algebraMap T Te) := hxy
    have hcomap : ((qT ^ n).map (algebraMap T Te)).comap (algebraMap T Te) = qT ^ n := by
      apply le_antisymm _ Ideal.le_comap_map
      intro z hz
      rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective _ hsurj] at hz
      rcases hz with ⟨w, hw, hwz⟩
      have hkw : z - w ∈ RingHom.ker (algebraMap T Te) := by
        rw [RingHom.mem_ker, map_sub, hwz, sub_self]
      have hmem : z - w ∈ qT ^ n := hker hkw
      simpa using add_mem hmem hw
    exact Ideal.Quotient.eq.mpr (hcomap ▸ hsub)
  · intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨t, rfl⟩ := hsurj x
    exact ⟨Ideal.Quotient.mk (qT ^ n) t, rfl⟩

/-- For any maximal ideal `qB` of a commutative ring `B` and `n : ℕ`, the canonical map
`B ⧸ qB^n → B_{qB} ⧸ (𝔪_{B_{qB}})^n` is bijective. -/
private theorem localizationAtPrime_quotient_bijective {B : Type u} [CommRing B]
    (qB : Ideal B) [qB.IsMaximal] (n : ℕ) :
    Function.Bijective (Ideal.quotientMap (I := qB ^ n)
      (maximalIdeal (Localization.AtPrime qB) ^ n) (algebraMap B (Localization.AtPrime qB))
      (by
        rw [← IsLocalization.AtPrime.map_eq_maximalIdeal qB, ← Ideal.map_pow]
        exact Ideal.le_comap_map)) := by
  have hinv : ∀ s : B, s ∉ qB → ∃ c : B, c * s - 1 ∈ qB ^ n := fun s hs ↦ by
    obtain ⟨c₀, r, hr, hcr⟩ := ‹qB.IsMaximal›.exists_inv hs
    let u : B := c₀ * ∑ k ∈ Finset.range n, r ^ k
    refine ⟨u, ?_⟩
    have hgeom : (1 - r) * ∑ k ∈ Finset.range n, r ^ k = 1 - r ^ n := by
      have := geom_sum_mul r n
      linear_combination -this
    have h1r : 1 - r = c₀ * s := (eq_sub_of_add_eq hcr).symm
    have hus : u * s - 1 = -(r ^ n) := by
      have hprod : u * s = (1 - r) * ∑ k ∈ Finset.range n, r ^ k := by
        dsimp only [u]; rw [h1r]; ring
      rw [hprod, hgeom]; ring
    rw [hus]
    exact neg_mem (Ideal.pow_mem_pow hr n)
  refine ⟨?_, ?_⟩
  · intro x y hxy
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.Quotient.eq,
      ← IsLocalization.AtPrime.map_eq_maximalIdeal qB, ← Ideal.map_pow, ← map_sub] at hxy
    obtain ⟨⟨z, ⟨s, hs⟩⟩, hz⟩ :=
      (IsLocalization.mem_map_algebraMap_iff qB.primeCompl (Localization.AtPrime qB)).mp hxy
    have hsb : ∃ t : qB.primeCompl, t.1 * (s * (a - b) - z.1) = 0 := by
      have : algebraMap B (Localization.AtPrime qB) (s * (a - b) - z.1) = 0 := by
        rw [map_sub, map_mul, mul_comm, hz, sub_self]
      exact (IsLocalization.map_eq_zero_iff qB.primeCompl _ _).mp this
    rcases hsb with ⟨⟨t, ht⟩, hts⟩
    have hts_not : t * s ∉ qB := qB.primeCompl.mul_mem ht hs
    have hmem_ts : (t * s) * (a - b) ∈ qB ^ n := by
      have h1 : (t * s) * (a - b) = t * z.1 :=
        sub_eq_zero.mp (by simpa [mul_sub, mul_assoc] using hts)
      rw [h1]
      exact Ideal.mul_mem_left _ t z.2
    obtain ⟨c, hc⟩ := hinv (t * s) hts_not
    have hab : a - b = c * ((t * s) * (a - b)) - (c * (t * s) - 1) * (a - b) := by ring
    rw [Ideal.Quotient.eq, hab]
    exact sub_mem (Ideal.mul_mem_left _ c hmem_ts) (Ideal.mul_mem_right (a - b) _ hc)
  · intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨⟨b, ⟨s, hs⟩⟩, hbx⟩ := IsLocalization.surj qB.primeCompl x
    obtain ⟨c, hc⟩ := hinv s hs
    refine ⟨Ideal.Quotient.mk (qB ^ n) (c * b), ?_⟩
    rw [Ideal.quotientMap_mk, Ideal.Quotient.eq,
      ← IsLocalization.AtPrime.map_eq_maximalIdeal qB, ← Ideal.map_pow]
    obtain ⟨u, hu⟩ := IsLocalization.map_units (Localization.AtPrime qB) (⟨s, hs⟩ : qB.primeCompl)
    have h1 : (u : Localization.AtPrime qB) *
        (algebraMap B (Localization.AtPrime qB) (c * b) - x) =
        algebraMap B (Localization.AtPrime qB) ((c * s - 1) * b) := by
      rw [mul_sub, hu, ← map_mul, mul_comm (algebraMap B (Localization.AtPrime qB) s) x,
        hbx, ← map_sub]
      congr 1; ring
    have hdiff : algebraMap B (Localization.AtPrime qB) (c * b) - x =
        (u⁻¹ : (Localization.AtPrime qB)ˣ) *
          algebraMap B (Localization.AtPrime qB) ((c * s - 1) * b) := by
      rw [← h1, ← mul_assoc, Units.inv_mul, one_mul]
    rw [hdiff]
    exact Ideal.mul_mem_left _ _
      (Ideal.mem_map_of_mem _ (Ideal.mul_mem_right b _ hc))

/-- Lift the indicator idempotent of a maximal ideal `qT` of `T = B ⊗[A] Â` modulo
`rad(𝔪_{Â} T)` via Hensel's lemma. -/
private theorem exists_local_idempotent_tensorCompletion {A : Type u} {B : Type v}
    [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [CommRing B] [Algebra A B] [Module.Finite A B]
    (qT : Ideal (B ⊗[A] AdicCompletion (maximalIdeal A) A)) [hqT_max : qT.IsMaximal] :
    ∃ e : B ⊗[A] AdicCompletion (maximalIdeal A) A,
      IsIdempotentElem e ∧ e ∉ qT ∧ 1 - e ∈ qT ∧
      ∀ m : Ideal (B ⊗[A] AdicCompletion (maximalIdeal A) A), m.IsMaximal → m ≠ qT → e ∈ m := by
  let Ahat := AdicCompletion (maximalIdeal A) A
  let T := B ⊗[A] Ahat
  let : Algebra Ahat T := Algebra.TensorProduct.includeRight.toRingHom.toAlgebra
  have : IsScalarTower A Ahat T := .of_algebraMap_eq fun a ↦ by
    change (algebraMap A B a) ⊗ₜ[A] (1 : Ahat) = (1 : B) ⊗ₜ[A] algebraMap A Ahat a
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  have hT_fin : Module.Finite Ahat T := by
    let ecomm : Ahat ⊗[A] B ≃ₗ[Ahat] T :=
      { (Algebra.TensorProduct.comm A Ahat B).toLinearEquiv with
        map_smul' := fun r x ↦ by
          induction x using TensorProduct.inductionOn with
          | tmul a b =>
            change b ⊗ₜ[A] (r * a) = (1 : B) ⊗ₜ[A] r * (b ⊗ₜ[A] a)
            simp [Algebra.TensorProduct.tmul_mul_tmul]
          | add x y hx hy =>
            change (Algebra.TensorProduct.comm A Ahat B) (r • (x + y)) =
              r • (Algebra.TensorProduct.comm A Ahat B) (x + y)
            rw [smul_add, map_add, map_add, smul_add]
            exact congrArg₂ (· + ·) hx hy }
    exact Module.Finite.equiv ecomm
  have : Algebra.IsIntegral Ahat T := Algebra.IsIntegral.of_finite Ahat T
  have : IsAdicComplete (maximalIdeal Ahat) Ahat :=
    AdicCompletion.isAdicComplete_of_fg (maximalIdeal A).fg_of_isNoetherianRing
  have : HenselianRing Ahat (maximalIdeal Ahat) := inferInstance
  let I : Ideal T := (maximalIdeal Ahat).map (algebraMap Ahat T)
  have : HenselianRing T I := Ideal.henselianRing_map_of_isIntegral (maximalIdeal Ahat)
  have : HenselianRing T I.radical :=
    (Ideal.henselianRing_radical_iff (R := T) (I := I)).mpr inferInstance
  have hI_le_max : ∀ m : Ideal T, m.IsMaximal → I.radical ≤ m := fun m hm ↦ by
    refine (Ideal.IsPrime.radical_le_iff hm.isPrime).mpr ?_
    rw [Ideal.map_le_iff_le_comap]
    exact (Ideal.comap_eq_maximalIdeal_of_isIntegral (R := Ahat) m).ge
  let Q := T ⧸ I.radical
  have : _root_.IsReduced Q := ⟨fun x ⟨k, hk⟩ ↦ by
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hk
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.radical_isRadical I ⟨k, hk⟩)⟩
  have hQ_art : IsArtinianRing Q := by
    let := Ideal.Quotient.field (maximalIdeal Ahat)
    have hle : maximalIdeal Ahat ≤ I.radical.comap (algebraMap Ahat T) :=
      Ideal.map_le_iff_le_comap.mp Ideal.le_radical
    let := Ideal.Quotient.algebraQuotientOfLEComap (R := Ahat) (P := I.radical) hle
    have : IsScalarTower Ahat (Ahat ⧸ maximalIdeal Ahat) Q := .of_algebraMap_eq' rfl
    have : Module.Finite Ahat Q :=
      Module.Finite.of_surjective (Ideal.Quotient.mkₐ Ahat I.radical).toLinearMap
        Ideal.Quotient.mk_surjective
    have : Module.Finite (Ahat ⧸ maximalIdeal Ahat) Q :=
      Module.Finite.of_restrictScalars_finite Ahat _ _
    exact IsArtinianRing.of_finite (Ahat ⧸ maximalIdeal Ahat) Q
  have hmap_max : ∀ m : Ideal T, m.IsMaximal →
      (m.map (Ideal.Quotient.mk I.radical)).IsMaximal := fun m hm ↦ by
    rcases Ideal.map_eq_top_or_isMaximal_of_surjective (Ideal.Quotient.mk I.radical)
        Ideal.Quotient.mk_surjective hm with htop | hmax
    · exfalso
      have h1 : (1 : Q) ∈ m.map (Ideal.Quotient.mk I.radical) := htop ▸ Submodule.mem_top
      rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at h1
      rcases h1 with ⟨z, hz, hz1⟩
      have hdiff : 1 - z ∈ I.radical := Ideal.Quotient.eq.mp (by simpa using hz1.symm)
      have h1m : (1 : T) ∈ m := by
        have : (1 : T) = (1 - z) + z := by ring
        rw [this]; exact add_mem (hI_le_max m hm hdiff) hz
      exact hm.ne_top ((Ideal.eq_top_iff_one m).mpr h1m)
    · exact hmax
  let qbar : Ideal Q := qT.map (Ideal.Quotient.mk I.radical)
  have hqbar_max : qbar.IsMaximal := hmap_max qT hqT_max
  let : DecidableEq (MaximalSpectrum Q) := Classical.decEq _
  let qpt : MaximalSpectrum Q := ⟨qbar, hqbar_max⟩
  let ebar : Q := (IsArtinianRing.equivPi Q).symm (Pi.single qpt 1)
  have hebar_idemp : IsIdempotentElem ebar := by
    change ebar * ebar = ebar
    apply (IsArtinianRing.equivPi Q).injective
    rw [map_mul, AlgEquiv.apply_symm_apply]
    ext m
    by_cases hm : m = qpt
    · subst hm; simp
    · simp [hm]
  obtain ⟨e, he_idemp, he_mk⟩ :=
    (TauCeti.HenselianRing.bijOn_quotient_mk_isIdempotentElem I.radical).surjOn hebar_idemp
  have he_not_qT : e ∉ qT := by
    intro hmem
    have h1 : Ideal.Quotient.mk qbar ebar = 0 := by
      rw [← he_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_map_of_mem _ hmem
    have h2 : Ideal.Quotient.mk qbar ebar = 1 := by
      have := congrFun ((IsArtinianRing.equivPi Q).apply_symm_apply (Pi.single qpt 1)) qpt
      simpa [IsArtinianRing.equivPi_apply, qpt] using this
    have : Nontrivial (Q ⧸ qbar) := Ideal.Quotient.nontrivial_iff.mpr hqbar_max.ne_top
    exact zero_ne_one (h1.symm.trans h2)
  have h1e_qT : 1 - e ∈ qT := by
    have h1 : Ideal.Quotient.mk qbar (1 - ebar) = 0 := by
      have := congrFun ((IsArtinianRing.equivPi Q).apply_symm_apply (Pi.single qpt 1)) qpt
      have h2 : Ideal.Quotient.mk qbar ebar = 1 := by
        simpa [IsArtinianRing.equivPi_apply, qpt] using this
      rw [map_sub, map_one, h2, sub_self]
    have hmem : Ideal.Quotient.mk I.radical (1 - e) ∈ qbar := by
      rw [map_sub, map_one, he_mk]
      exact Ideal.Quotient.eq_zero_iff_mem.mp h1
    rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hmem
    rcases hmem with ⟨z, hz, hze⟩
    have hdiff : 1 - e - z ∈ I.radical := Ideal.Quotient.eq.mp hze.symm
    have : 1 - e = (1 - e - z) + z := by ring
    rw [this]
    exact add_mem (hI_le_max qT hqT_max hdiff) hz
  refine ⟨e, he_idemp, he_not_qT, h1e_qT, fun m hm hmq ↦ ?_⟩
  let mbar : Ideal Q := m.map (Ideal.Quotient.mk I.radical)
  have hmbar_max : mbar.IsMaximal := hmap_max m hm
  have hm_ne : (⟨mbar, hmbar_max⟩ : MaximalSpectrum Q) ≠ qpt := by
    intro heq
    have hmbar_eq : mbar = qbar := congrArg MaximalSpectrum.asIdeal heq
    apply hmq
    have hcomap_eq : ∀ J : Ideal T, I.radical ≤ J →
        (J.map (Ideal.Quotient.mk I.radical)).comap (Ideal.Quotient.mk I.radical) = J :=
      fun J hJ ↦ by
        apply le_antisymm _ Ideal.le_comap_map
        intro z hz
        rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hz
        rcases hz with ⟨w, hw, hzw⟩
        have hdiff : z - w ∈ I.radical := Ideal.Quotient.eq.mp hzw.symm
        have : z = (z - w) + w := by ring
        rw [this]; exact add_mem (hJ hdiff) hw
    rw [← hcomap_eq m (hI_le_max m hm), ← hcomap_eq qT (hI_le_max qT hqT_max)]
    change mbar.comap (Ideal.Quotient.mk I.radical) = qbar.comap (Ideal.Quotient.mk I.radical)
    rw [hmbar_eq]
  have h0 : Ideal.Quotient.mk mbar ebar = 0 := by
    have := congrFun ((IsArtinianRing.equivPi Q).apply_symm_apply (Pi.single qpt 1))
      ⟨mbar, hmbar_max⟩
    simpa [IsArtinianRing.equivPi_apply, hm_ne] using this
  have hmem : Ideal.Quotient.mk I.radical e ∈ mbar := by
    rw [he_mk]; exact Ideal.Quotient.eq_zero_iff_mem.mp h0
  rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hmem
  rcases hmem with ⟨z, hz, hze⟩
  have hdiff : e - z ∈ I.radical := Ideal.Quotient.eq.mp hze.symm
  have : e = (e - z) + z := by ring
  rw [this]
  exact add_mem (hI_le_max m hm hdiff) hz

/-- Base change of a regular homomorphism `A → C` along a finite `A`-algebra `B` is regular. -/
private theorem regularAlgebraMap_baseChange_finite {A : Type u} {B : Type v} {C : Type w}
    [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra A C]
    [Module.Finite A B] [RegularAlgebraMap A C] :
    RegularAlgebraMap B (B ⊗[A] C) := by
  refine ⟨inferInstance, fun pB _ ↦ ?_⟩
  let pA : Ideal A := pB.comap (algebraMap A B)
  let : Algebra pA.ResidueField pB.ResidueField :=
    (Ideal.ResidueField.map pA pB (algebraMap A B) rfl).toAlgebra
  have : IsScalarTower A pA.ResidueField pB.ResidueField := .of_algebraMap_eq fun a ↦
    (Ideal.ResidueField.map_algebraMap pA pB (algebraMap A B) rfl a).symm
  have : Module.Finite pA.ResidueField pB.ResidueField :=
    module_finite_residueField_of_finite pA pB rfl
  have hGR_base : GeometricallyRegular pB.ResidueField (pB.ResidueField ⊗[pA.ResidueField]
      (pA.Fiber C)) := geometricallyRegular_baseChange_finite
  let e1 : pB.ResidueField ⊗[pA.ResidueField] (pA.Fiber C) ≃ₐ[pB.ResidueField]
      pB.ResidueField ⊗[A] C :=
    Algebra.TensorProduct.cancelBaseChange A pA.ResidueField pB.ResidueField pB.ResidueField C
  let e2 : pB.Fiber (B ⊗[A] C) ≃ₐ[pB.ResidueField] pB.ResidueField ⊗[A] C :=
    Algebra.TensorProduct.cancelBaseChange A B pB.ResidueField pB.ResidueField C
  exact (e1.trans e2.symm).geometricallyRegular

/-- Post-composing a regular homomorphism `B → T` with localization away from `e : T` is
regular. -/
private theorem regularAlgebraMap_localization_away {B : Type u} {T : Type v}
    [CommRing B] [CommRing T] [Algebra B T] [RegularAlgebraMap B T] (e : T) :
    RegularAlgebraMap B (Localization.Away e) := by
  let Te := Localization.Away e
  refine ⟨Module.Flat.trans B T Te, fun pB _ ↦ ?_⟩
  have : GeometricallyRegular pB.ResidueField (pB.Fiber T) :=
    RegularAlgebraMap.geometricallyRegular_fiber pB
  let : Algebra (pB.Fiber T) (pB.Fiber Te) :=
    (Algebra.TensorProduct.map (AlgHom.id pB.ResidueField pB.ResidueField)
      (IsScalarTower.toAlgHom B T Te)).toRingHom.toAlgebra
  have : IsScalarTower pB.ResidueField (pB.Fiber T) (pB.Fiber Te) := .of_algebraMap_eq fun x ↦ by
    change x ⊗ₜ[B] (1 : Te) = (Algebra.TensorProduct.map (AlgHom.id _ _)
      (IsScalarTower.toAlgHom B T Te)) (x ⊗ₜ[B] 1)
    simp
  have hH : (algebraMap (pB.Fiber T) (pB.Fiber Te)).comp
      (Algebra.TensorProduct.includeRight (R := B) (A := pB.ResidueField) (B := T)).toRingHom =
      (Algebra.TensorProduct.includeRight (R := B) (A := pB.ResidueField) (B := Te)).toRingHom.comp
        (algebraMap T Te) := by
    ext t
    change (Algebra.TensorProduct.map (AlgHom.id pB.ResidueField pB.ResidueField)
      (IsScalarTower.toAlgHom B T Te)) ((1 : pB.ResidueField) ⊗ₜ[B] t) =
      (1 : pB.ResidueField) ⊗ₜ[B] algebraMap T Te t
    simp
  have hloc : IsLocalization
      ((Submonoid.powers e).map
        (Algebra.TensorProduct.includeRight (R := B) (A := pB.ResidueField) (B := T)))
      (pB.Fiber Te) :=
    IsLocalization.tensorProduct_tensorProduct_right B pB.ResidueField (Submonoid.powers e) Te hH
  exact geometricallyRegular_of_isLocalization
    ((Submonoid.powers e).map
      (Algebra.TensorProduct.includeRight (R := B) (A := pB.ResidueField) (B := T)))

/-- Core local step for `IsGRing.of_finite`: if `(A, 𝔪_A)` is a Noetherian local ring with regular
completion map `A → Â`, `B` is a finite `A`-algebra, and `qB` is a maximal ideal of `B`, then the
completion map `B_{qB} → (B_{qB})^∧` is regular. -/
private theorem regularAlgebraMap_adicCompletion_of_finite_local {A : Type u} {B : Type v}
    [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [RegularAlgebraMap A (AdicCompletion (maximalIdeal A) A)]
    [CommRing B] [Algebra A B] [Module.Finite A B]
    (qB : Ideal B) [qB.IsMaximal] :
    RegularAlgebraMap (Localization.AtPrime qB)
      (AdicCompletion (maximalIdeal (Localization.AtPrime qB)) (Localization.AtPrime qB)) := by
  let Ahat := AdicCompletion (maximalIdeal A) A
  let T := B ⊗[A] Ahat
  let qT : Ideal T := qB.map (algebraMap B T)
  have hqB_comap : qB.comap (algebraMap A B) = maximalIdeal A :=
    Ideal.comap_eq_maximalIdeal_of_isIntegral qB
  have hqT_bij : ∀ n, Function.Bijective (Ideal.quotientMap (I := qB ^ n) (qT ^ n) (algebraMap B T)
      (by rw [← Ideal.map_pow]; exact Ideal.le_comap_map)) :=
    tensorQuotient_bijective qB hqB_comap.ge
  have hqT_max : qT.IsMaximal := by
    have h1 := hqT_bij 1
    let e1 : B ⧸ qB ≃+* T ⧸ qT :=
      (Ideal.quotEquivOfEq (pow_one qB).symm).trans <|
        (RingEquiv.ofBijective _ h1).trans (Ideal.quotEquivOfEq (pow_one qT))
    have : IsField (B ⧸ qB) := (Ideal.Quotient.field qB).toIsField
    exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient qT).mpr
      (e1.symm.toMulEquiv.isField this)
  obtain ⟨e, he_idemp, he_not_qT, h1e_qT, he_other⟩ :=
    exists_local_idempotent_tensorCompletion qT
  let Te := Localization.Away e
  let qTe : Ideal Te := qT.map (algebraMap T Te)
  have hmap_e : algebraMap T Te e = 1 := by
    obtain ⟨u, hu⟩ := IsLocalization.map_units Te
      (⟨e, Submonoid.mem_powers e⟩ : Submonoid.powers e)
    have hsq : (u : Te) * (u : Te) = (u : Te) := by rw [hu, ← map_mul, he_idemp.eq]
    have hmul := congrArg (fun z : Te ↦ (u⁻¹ : Teˣ) * z) hsq
    rw [← mul_assoc, Units.inv_mul, one_mul, hu] at hmul
    exact hmul
  have hsurj_T_Te : Function.Surjective (algebraMap T Te) := fun x ↦ by
    obtain ⟨⟨t, ⟨_, k, rfl⟩⟩, htx⟩ := IsLocalization.surj (.powers e) x
    refine ⟨t, ?_⟩
    change x * (algebraMap T Te) (e ^ k) = (algebraMap T Te) t at htx
    rw [map_pow, hmap_e, one_pow, mul_one] at htx
    exact htx.symm
  have hdisj : Disjoint (Submonoid.powers e : Set T) (qT : Set T) := by
    rw [Set.disjoint_left]
    rintro _ ⟨k, rfl⟩ hmem
    exact he_not_qT (hqT_max.isPrime.mem_of_pow_mem k hmem)
  have hqTe_prime : qTe.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (.powers e) Te qT hqT_max.isPrime hdisj
  have hmax_le_qTe : ∀ M : Ideal Te, M.IsMaximal → M ≤ qTe := fun M hM ↦ by
    have h1e_mem : 1 - e ∈ M.comap (algebraMap T Te) := by
      rw [Ideal.mem_comap, map_sub, map_one, hmap_e, sub_self]
      exact zero_mem M
    obtain ⟨m, hm, hMm⟩ := Ideal.exists_le_maximal (M.comap (algebraMap T Te))
      (hM.isPrime.comap _).ne_top
    have hm_eq : m = qT := by
      by_contra hne
      have he_m : e ∈ m := he_other m hm hne
      have h1e_m : 1 - e ∈ m := hMm h1e_mem
      have h1m : (1 : T) ∈ m := by
        have : (1 : T) = e + (1 - e) := by ring
        rw [this]; exact add_mem he_m h1e_m
      exact hm.ne_top ((Ideal.eq_top_iff_one m).mpr h1m)
    rw [← Ideal.map_comap_of_surjective (algebraMap T Te) hsurj_T_Te M]
    exact Ideal.map_mono (hm_eq ▸ hMm)
  have hqTe_max : qTe.IsMaximal := by
    refine ⟨hqTe_prime.ne_top, fun J hqJ ↦ ?_⟩
    by_contra hJtop
    obtain ⟨M, hM, hJM⟩ := Ideal.exists_le_maximal J hJtop
    exact (lt_of_lt_of_le hqJ (hJM.trans (hmax_le_qTe M hM))).ne rfl
  have hTe_local : IsLocalRing Te :=
    IsLocalRing.of_unique_max_ideal ⟨qTe, hqTe_max, fun M hM ↦
      hM.eq_of_le hqTe_prime.ne_top (hmax_le_qTe M hM)⟩
  have hqTe_eq_max : qTe = maximalIdeal Te := IsLocalRing.eq_maximalIdeal hqTe_max
  have hTe_complete : IsAdicComplete (maximalIdeal Te) Te := by
    let : Algebra Ahat T := Algebra.TensorProduct.includeRight.toRingHom.toAlgebra
    have hT_fin : Module.Finite Ahat T := by
      let ecomm : Ahat ⊗[A] B ≃ₗ[Ahat] T :=
        { (Algebra.TensorProduct.comm A Ahat B).toLinearEquiv with
          map_smul' := fun r x ↦ by
            induction x using TensorProduct.inductionOn with
            | tmul a b =>
              change b ⊗ₜ[A] (r * a) = (1 : B) ⊗ₜ[A] r * (b ⊗ₜ[A] a)
              simp [Algebra.TensorProduct.tmul_mul_tmul]
            | add x y hx hy =>
              change (Algebra.TensorProduct.comm A Ahat B) (r • (x + y)) =
                r • (Algebra.TensorProduct.comm A Ahat B) (x + y)
              rw [smul_add, map_add, map_add, smul_add]
              exact congrArg₂ (· + ·) hx hy }
      exact Module.Finite.equiv ecomm
    have hTe_fin : Module.Finite Ahat Te :=
      Module.Finite.of_surjective (IsScalarTower.toAlgHom Ahat T Te).toLinearMap hsurj_T_Te
    have : IsAdicComplete (maximalIdeal Ahat) Ahat :=
      AdicCompletion.isAdicComplete_of_fg (maximalIdeal A).fg_of_isNoetherianRing
    have hcomp_mA : IsAdicComplete (maximalIdeal Ahat) Te :=
      IsAdicComplete.of_finite (maximalIdeal Ahat) Te
    have hcomp_map : IsAdicComplete ((maximalIdeal Ahat).map (algebraMap Ahat Te)) Te :=
      (IsAdicComplete.map_algebraMap_iff (maximalIdeal Ahat) Te).mpr hcomp_mA
    obtain ⟨k, hk⟩ := IsLocalRing.exists_maximalIdeal_pow_le_map (R := Ahat) (S := Te)
    have hle : ((maximalIdeal Ahat).map (algebraMap Ahat Te)) ^ 1 ≤ maximalIdeal Te := by
      rw [pow_one, Ideal.map_le_iff_le_comap]
      exact (Ideal.comap_eq_maximalIdeal_of_isIntegral (R := Ahat) (maximalIdeal Te)).ge
    exact IsAdicComplete.of_pow_le_of_pow_le (I := (maximalIdeal Ahat).map (algebraMap Ahat Te))
      (J := maximalIdeal Te) (M := Te) hk hle
  have hcomap_qB : (maximalIdeal Te).comap (algebraMap B Te) = qB := by
    refine (‹qB.IsMaximal›.eq_of_le (Ideal.IsPrime.comap _).ne_top ?_).symm
    rw [← hqTe_eq_max, ← Ideal.map_le_iff_le_comap]
    change qB.map (algebraMap B Te) ≤ (qB.map (algebraMap B T)).map (algebraMap T Te)
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq B T Te]
  have hunits : ∀ s : qB.primeCompl, IsUnit (algebraMap B Te s.1) := fun s ↦ by
    rw [← IsLocalRing.notMem_maximalIdeal]
    intro hmem
    exact s.2 (hcomap_qB ▸ hmem)
  let φ : Localization.AtPrime qB →+* Te := IsLocalization.lift hunits
  let : Algebra (Localization.AtPrime qB) Te := φ.toAlgebra
  have : IsScalarTower B (Localization.AtPrime qB) Te := .of_algebraMap_eq fun b ↦ by
    rw [RingHom.algebraMap_toAlgebra]
    exact (IsLocalization.lift_eq hunits b).symm
  have hφ_le : maximalIdeal (Localization.AtPrime qB) ≤
      (maximalIdeal Te).comap (Algebra.ofId (Localization.AtPrime qB) Te) := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal qB, Ideal.map_le_iff_le_comap]
    intro b hb
    change algebraMap (Localization.AtPrime qB) Te (algebraMap B (Localization.AtPrime qB) b) ∈
      maximalIdeal Te
    rw [← IsScalarTower.algebraMap_apply B (Localization.AtPrime qB) Te]
    exact hcomap_qB.ge hb
  have hφ_bij : ∀ n, Function.Bijective (Ideal.quotientMap
      (I := maximalIdeal (Localization.AtPrime qB) ^ n) (maximalIdeal Te ^ n)
      (Algebra.ofId (Localization.AtPrime qB) Te).toRingHom
      ((Ideal.pow_right_mono hφ_le n).trans (Ideal.le_comap_pow _ n))) := fun n ↦ by
    have hqTe_le : qT ^ n ≤ (qTe ^ n).comap (algebraMap T Te) := by
      have heq : qTe ^ n = (qT ^ n).map (algebraMap T Te) := (Ideal.map_pow _ _ _).symm
      rw [heq]
      exact Ideal.le_comap_map
    have hqT_le : qB ^ n ≤ (qT ^ n).comap (algebraMap B T) := by
      have heq : qT ^ n = (qB ^ n).map (algebraMap B T) := (Ideal.map_pow _ _ _).symm
      rw [heq]
      exact Ideal.le_comap_map
    let f_loc := Ideal.quotientMap (I := qB ^ n) (maximalIdeal (Localization.AtPrime qB) ^ n)
      (algebraMap B (Localization.AtPrime qB))
      (by
        rw [← IsLocalization.AtPrime.map_eq_maximalIdeal qB, ← Ideal.map_pow]
        exact Ideal.le_comap_map)
    let f_phi := Ideal.quotientMap (I := maximalIdeal (Localization.AtPrime qB) ^ n)
      (maximalIdeal Te ^ n) (Algebra.ofId (Localization.AtPrime qB) Te).toRingHom
      ((Ideal.pow_right_mono hφ_le n).trans (Ideal.le_comap_pow _ n))
    let f_BT := Ideal.quotientMap (I := qB ^ n) (qT ^ n) (algebraMap B T) hqT_le
    let f_TTe := Ideal.quotientMap (I := qT ^ n) (qTe ^ n) (algebraMap T Te) hqTe_le
    let f_eq := (Ideal.quotEquivOfEq (congrArg (· ^ n) hqTe_eq_max)).toRingHom
    have hcomp_eq : f_phi.comp f_loc = f_eq.comp (f_TTe.comp f_BT) := by
      ext b
      change Ideal.Quotient.mk (maximalIdeal Te ^ n)
          (algebraMap (Localization.AtPrime qB) Te (algebraMap B (Localization.AtPrime qB) b)) =
        Ideal.Quotient.mk (maximalIdeal Te ^ n) (algebraMap T Te (algebraMap B T b))
      rw [← IsScalarTower.algebraMap_apply B (Localization.AtPrime qB) Te,
        ← IsScalarTower.algebraMap_apply B T Te]
    have hRHS : Function.Bijective (f_eq.comp (f_TTe.comp f_BT)) :=
      (Ideal.quotEquivOfEq (congrArg (· ^ n) hqTe_eq_max)).bijective.comp
        ((idempotent_away_quotient_bijective he_idemp qT h1e_qT n).comp (hqT_bij n))
    rw [← hcomp_eq, RingHom.coe_comp] at hRHS
    exact (Function.Bijective.of_comp_iff _ (localizationAtPrime_quotient_bijective qB n)).mp hRHS
  let eCompl : AdicCompletion (maximalIdeal (Localization.AtPrime qB)) (Localization.AtPrime qB) ≃ₐ[
      Localization.AtPrime qB] Te :=
    (AlgEquiv.ofBijective (AdicCompletion.mapₐ (Algebra.ofId (Localization.AtPrime qB) Te) hφ_le)
      (AdicCompletion.mapₐ_bijective (Algebra.ofId (Localization.AtPrime qB) Te)
        hφ_le hφ_bij)).trans
      ((AdicCompletion.ofAlgEquiv (maximalIdeal Te)).restrictScalars (Localization.AtPrime qB)).symm
  have hReg_BT : RegularAlgebraMap B T := regularAlgebraMap_baseChange_finite
  have hReg_BTe : RegularAlgebraMap B Te := regularAlgebraMap_localization_away e
  have hReg_loc : RegularAlgebraMap (Localization.AtPrime qB) Te :=
    RegularAlgebraMap.localization_base (R := B) qB.primeCompl
  exact eCompl.symm.regularAlgebraMap

/-- **Permanence of G-rings under finite algebras**: every module-finite algebra over a G-ring is a
G-ring. -/
theorem _root_.TauCeti.Excellence.IsGRing.of_finite {R : Type u} {S : Type v}
    [CommRing R] [IsGRing R] [CommRing S] [Algebra R S] [Module.Finite R S] :
    IsGRing S where
  isNoetherianRing := isNoetherian_of_tower R (M := S) inferInstance
  regularAlgebraMap_adicCompletion q _ := by
    let p : Ideal R := q.comap (algebraMap R S)
    let A := Localization.AtPrime p
    let B := A ⊗[R] S
    let : Algebra S B := Algebra.TensorProduct.rightAlgebra
    have hlocB : IsLocalization (Algebra.algebraMapSubmonoid S p.primeCompl) B :=
      IsLocalization.tensorRight (R := R) (S := S) (A := A) p.primeCompl
    have hdisj : Disjoint (Algebra.algebraMapSubmonoid S p.primeCompl : Set S) (q : Set S) := by
      rw [Set.disjoint_left]
      rintro _ ⟨r, hr, rfl⟩ hq
      exact hr hq
    let qB : Ideal B := q.map (algebraMap S B)
    have hqB_prime : qB.IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint (Algebra.algebraMapSubmonoid S p.primeCompl)
        B q ‹_› hdisj
    have hqB_comapS : qB.comap (algebraMap S B) = q :=
      IsLocalization.under_map_of_isPrime_disjoint (Algebra.algebraMapSubmonoid S p.primeCompl)
        B ‹_› hdisj
    have hqB_comapA : qB.comap (algebraMap A B) = maximalIdeal A := by
      apply le_antisymm (IsLocalRing.le_maximalIdeal (hqB_prime.comap _).ne_top)
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p, Ideal.map_le_iff_le_comap,
        Ideal.comap_comap]
      intro r hr
      have hcomm : (algebraMap A B).comp (algebraMap R A) =
          (algebraMap S B).comp (algebraMap R S) := by
        ext c
        change (algebraMap R A c) ⊗ₜ[R] (1 : S) = (1 : A) ⊗ₜ[R] algebraMap R S c
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          TensorProduct.smul_tmul]
      rw [Ideal.mem_comap, hcomm, RingHom.comp_apply]
      exact Ideal.mem_map_of_mem _ hr
    have hqB_max : qB.IsMaximal := by
      have : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
      exact Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (algebraMap A B)
        (Algebra.IsIntegral.isIntegral (R := A)) qB (hqB_comapA.symm ▸ maximalIdeal.isMaximal A)
    have hReg_qB : RegularAlgebraMap (Localization.AtPrime qB)
        (AdicCompletion (maximalIdeal (Localization.AtPrime qB)) (Localization.AtPrime qB)) :=
      regularAlgebraMap_adicCompletion_of_finite_local (A := A) (B := B) qB
    have hloc_qB := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      (Algebra.algebraMapSubmonoid S p.primeCompl) (Localization.AtPrime qB) qB
    let e₁ : Localization.AtPrime qB ≃+* Localization.AtPrime (qB.comap (algebraMap S B)) :=
      (IsLocalization.algEquiv (qB.comap (algebraMap S B)).primeCompl
        (Localization.AtPrime qB) (Localization.AtPrime (qB.comap (algebraMap S B)))).toRingEquiv
    let e₂ : Localization.AtPrime (qB.comap (algebraMap S B)) ≃+* Localization.AtPrime q :=
      IsLocalization.ringEquivOfRingEquiv
        (M := (qB.comap (algebraMap S B)).primeCompl) (T := q.primeCompl) _ _
        (RingEquiv.refl S) (by ext x; simp [Ideal.mem_primeCompl_iff, hqB_comapS])
    exact (e₁.trans e₂).regularAlgebraMap_adicCompletion
      (IsLocalRing.map_ringEquiv_maximalIdeal (e₁.trans e₂))

/-- **Permanence of excellent rings under finite algebras**: every module-finite algebra over an
excellent ring is an excellent ring. -/
theorem _root_.TauCeti.Excellence.IsExcellentRing.of_finite {R : Type u} {S : Type v}
    [CommRing R] [IsExcellentRing R] [CommRing S] [Algebra R S] [Module.Finite R S] :
    IsExcellentRing S := by
  have : Algebra.FiniteType R S := inferInstance
  have : Algebra.EssFiniteType R S := inferInstance
  exact (isExcellentRing_iff S).mpr
    ⟨isNoetherian_of_tower R (M := S) inferInstance,
      IsUniversallyCatenary.of_essFiniteType (R := R) (B := S),
      IsGRing.of_finite (R := R), IsJ2.of_finiteType (R := R)⟩

/-- **Permanence of excellent schemes under finite morphisms**: if `f : X ⟶ Y` is a finite
morphism and `Y` is an excellent scheme, then `X` is an excellent scheme. -/
theorem IsExcellentScheme.of_isFinite {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f]
    [IsExcellentScheme Y] : IsExcellentScheme X := by
  let 𝒰 : X.OpenCover :=
    { I₀ := Y.affineOpens
      X := fun U ↦ (f ⁻¹ᵁ U.1 : Scheme)
      f := fun U ↦ (f ⁻¹ᵁ U.1).ι
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨fun x ↦ ?_, inferInstance⟩
        obtain ⟨_, ⟨U, hU, rfl⟩, hfxU, -⟩ :=
          Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
        exact ⟨⟨U, hU⟩, ⟨x, hfxU⟩, rfl⟩ }
  refine (isExcellentScheme_iff_openCover 𝒰).mpr fun U ↦ ?_
  have hAffX : IsAffineOpen (f ⁻¹ᵁ U.1) := U.2.preimage f
  have hExcY : IsExcellentRing Γ(Y, U) := IsExcellentScheme.isExcellentRing_affineOpens U
  let : Algebra Γ(Y, U) Γ(X, f ⁻¹ᵁ U.1) := (f.app U.1).hom.toAlgebra
  have : Module.Finite Γ(Y, U) Γ(X, f ⁻¹ᵁ U.1) :=
    RingHom.finite_algebraMap.mp (f.finite_app U.1 U.2)
  have hExcX : IsExcellentRing Γ(X, f ⁻¹ᵁ U.1) := IsExcellentRing.of_finite (R := Γ(Y, U))
  have : IsExcellentScheme (Spec Γ(X, f ⁻¹ᵁ U.1)) := inferInstance
  exact IsExcellentScheme.of_isOpenImmersion hAffX.isoSpec.hom

end FiniteExcellence

/-! ### Section 2: Analytic Normality of Two-Dimensional Normal Local G-Rings -/

section AnalyticNormality

open TauCeti TauCeti.Excellence

/-- **Analytic normality of 2-dimensional normal local G-rings**: if `(A, 𝔪)` is a Noetherian
normal local domain of Krull dimension at most `2` whose completion map `A → Â` is regular (for
instance when `A` is a G-ring or excellent), then `Â` is an integrally closed domain. -/
theorem isDomain_and_isIntegrallyClosed_adicCompletion_of_regularAlgebraMap
    (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [IsDomain A] [IsIntegrallyClosed A]
    [RegularAlgebraMap A (AdicCompletion (maximalIdeal A) A)]
    (hdim : ringKrullDim A ≤ 2) :
    IsDomain (AdicCompletion (maximalIdeal A) A) ∧
      IsIntegrallyClosed (AdicCompletion (maximalIdeal A) A) := by
  let Ahat := AdicCompletion (maximalIdeal A) A
  have hnormA : ∀ (p : Ideal A) [p.IsPrime],
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p) :=
    fun p _ ↦ ⟨inferInstance,
      isIntegrallyClosed_of_isLocalization (Localization.AtPrime p) p.primeCompl
        p.primeCompl_le_nonZeroDivisors⟩
  have hR1_A : Ring.SatisfiesSerreR 1 A :=
    satisfiesSerreR_one_of_forall_isIntegrallyClosed hnormA
  have hS2_A : Module.SatisfiesSerreS 2 A A :=
    satisfiesSerreS_two_of_forall_isIntegrallyClosed hnormA
  -- Step 1: `A` has `dim ≤ 2` and satisfies `(S₂)`, hence `A` is Cohen–Macaulay.
  have hCM_A : TauCeti.Ring.IsCohenMacaulay A := by
    rw [TauCeti.Ring.isCohenMacaulay_iff_forall_localization]
    intro p _
    have hdim_p : ringKrullDim (Localization.AtPrime p) ≤ 2 := by
      rw [IsLocalization.AtPrime.ringKrullDim_eq_height p]
      exact (Ideal.height_le_ringKrullDim_of_ne_top (Ideal.IsPrime.ne_top ‹_›)).trans hdim
    have hdep := (Module.satisfiesSerreS_self_iff.mp hS2_A) p
    have hmin : min ((2 : ℕ) : WithBot ℕ∞) (ringKrullDim (Localization.AtPrime p)) =
        ringKrullDim (Localization.AtPrime p) := min_eq_right (by simpa using hdim_p)
    rw [hmin, ← Module.supportDim_self_eq_ringKrullDim] at hdep
    exact Module.isCohenMacaulay_iff_supportDim_le_depth.mpr hdep
  -- Step 2: All formal fibers are regular, hence Cohen–Macaulay, so `Ahat` is Cohen–Macaulay.
  have hCM_Ahat : TauCeti.Ring.IsCohenMacaulay Ahat := by
    refine TauCeti.Ring.IsCohenMacaulay.of_flat (R := A) fun p _ ↦ ?_
    have : IsRegularRing (p.Fiber Ahat) := GeometricallyRegular.isRegularRing p.ResidueField
    rw [TauCeti.Ring.isCohenMacaulay_iff_forall_localization]
    intro Q _
    exact TauCeti.IsRegularLocalRing.isCohenMacaulay
  have hS2_Ahat : Module.SatisfiesSerreS 2 Ahat Ahat :=
    Module.forall_satisfiesSerreS_iff_forall_isCohenMacaulay.mpr
      (fun Q _ ↦ hCM_Ahat.isCohenMacaulay_localization Q) 2
  -- Step 3: `Ahat` satisfies `(R₁)` by going-down + regularity of formal fibers.
  have hR1_Ahat : Ring.SatisfiesSerreR 1 Ahat := by
    refine Ring.satisfiesSerreR_iff.mpr fun Q _ hQ ↦ ?_
    obtain ⟨P, _, _⟩ : ∃ P : Ideal A, P.IsPrime ∧ Q.LiesOver P :=
      ⟨Q.under A, inferInstance, ⟨rfl⟩⟩
    obtain ⟨q, rfl⟩ : ∃ q : PrimeSpectrum (P.Fiber Ahat),
        q.asIdeal.comap Algebra.TensorProduct.includeRight = Q :=
      ⟨_, congr($((PrimeSpectrum.primesOverOrderIsoFiber A Ahat P).symm_apply_apply
        ⟨Q, ‹_›, ‹_›⟩).1)⟩
    set Q := q.asIdeal.comap Algebra.TensorProduct.includeRight
    let : Algebra (Localization.AtPrime P) (Localization.AtPrime Q) :=
      Localization.AtPrime.algebraOfLiesOver P Q
    have : IsLocalHom (algebraMap (Localization.AtPrime P) (Localization.AtPrime Q)) := by
      rw [RingHom.algebraMap_toAlgebra]
      exact Localization.isLocalHom_localRingHom P Q (algebraMap A Ahat) Ideal.LiesOver.over
    have hmap_ne_top : (maximalIdeal (Localization.AtPrime P)).map
        (algebraMap (Localization.AtPrime P) (Localization.AtPrime Q)) ≠ ⊤ :=
      ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top
        (Ideal.map_le_iff_le_comap.mpr
          (IsLocalRing.local_hom_tfae (algebraMap (Localization.AtPrime P)
            (Localization.AtPrime Q)) |>.out 1 4 |>.mp ‹_›))
    have : Nontrivial (Localization.AtPrime Q ⧸
        (maximalIdeal (Localization.AtPrime P)).map
          (algebraMap (Localization.AtPrime P) (Localization.AtPrime Q))) :=
      Ideal.Quotient.nontrivial_iff.mpr hmap_ne_top
    have hdim_le : ringKrullDim (Localization.AtPrime P) ≤
        ringKrullDim (Localization.AtPrime Q) := by
      have hadd :=
        ringKrullDim_eq_ringKrullDim_add_ringKrullDim_quotient_map_maximalIdeal
          (Localization.AtPrime P) (S := Localization.AtPrime Q)
      have hnn : (0 : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime Q ⧸
          (maximalIdeal (Localization.AtPrime P)).map
            (algebraMap (Localization.AtPrime P) (Localization.AtPrime Q))) :=
        ringKrullDim_nonneg_of_nontrivial
      rw [hadd]
      exact le_add_of_nonneg_right hnn
    have hP_ht : P.height ≤ 1 := by
      rw [IsLocalization.AtPrime.ringKrullDim_eq_height P,
        IsLocalization.AtPrime.ringKrullDim_eq_height Q] at hdim_le
      exact_mod_cast (WithBot.coe_le_coe.mp hdim_le).trans hQ
    have hP_reg : IsRegularLocalRing (Localization.AtPrime P) :=
      Ring.satisfiesSerreR_iff.mp hR1_A P hP_ht
    have hfib_reg : IsRegularRing (P.Fiber Ahat) :=
      GeometricallyRegular.isRegularRing P.ResidueField
    have hq_reg : IsRegularLocalRing (Localization.AtPrime q.asIdeal) := inferInstance
    have hI_eq : P.map (algebraMap A (Localization.AtPrime Q)) =
        (maximalIdeal (Localization.AtPrime P)).map
          (algebraMap (Localization.AtPrime P) (Localization.AtPrime Q)) := by
      have hPmax : P.map (algebraMap A (Localization.AtPrime P)) =
          maximalIdeal (Localization.AtPrime P) :=
        IsLocalization.AtPrime.map_eq_maximalIdeal (Rₚ := Localization.AtPrime P) P
      rw [← hPmax, Ideal.map_map]
      congr 1
      exact IsScalarTower.algebraMap_eq A (Localization.AtPrime P) (Localization.AtPrime Q)
    let eFib : Localization.AtPrime q.asIdeal ≃+* Localization.AtPrime Q ⧸
        (maximalIdeal (Localization.AtPrime P)).map
          (algebraMap (Localization.AtPrime P) (Localization.AtPrime Q)) :=
      (Ideal.Fiber.localizationAlgEquivQuotient P q.asIdeal).toRingEquiv.trans
        (Ideal.quotEquivOfEq hI_eq)
    have : IsRegularLocalRing (Localization.AtPrime Q ⧸
        (maximalIdeal (Localization.AtPrime P)).map
          (algebraMap (Localization.AtPrime P) (Localization.AtPrime Q))) :=
      IsRegularLocalRing.of_ringEquiv eFib
    exact IsRegularLocalRing.of_hasGoingDown_of_quotient_map_maximalIdeal
      (R := Localization.AtPrime P) (S := Localization.AtPrime Q)
  -- Step 4: Conclude normality of `Ahat` from `(R₁)` + `(S₂)` at its maximal ideal.
  have hnorm_Ahat :=
    forall_isDomain_and_isIntegrallyClosed_iff_satisfiesSerreR_one_and_satisfiesSerreS_two.mpr
      ⟨hR1_Ahat, hS2_Ahat⟩ (maximalIdeal Ahat)
  let eSelf : Localization.AtPrime (maximalIdeal Ahat) ≃+* Ahat :=
    (IsLocalization.atUnits Ahat (maximalIdeal Ahat).primeCompl
      (fun x hx ↦ IsLocalRing.notMem_maximalIdeal.mp hx)).symm.toRingEquiv
  have : IsDomain (Localization.AtPrime (maximalIdeal Ahat)) := hnorm_Ahat.1
  have : IsIntegrallyClosed (Localization.AtPrime (maximalIdeal Ahat)) := hnorm_Ahat.2
  exact ⟨eSelf.isDomain_iff.mp inferInstance, IsIntegrallyClosed.of_equiv eSelf⟩

end AnalyticNormality

end AlgebraicGeometry
