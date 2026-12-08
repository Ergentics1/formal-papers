/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Filtration.HilbertCoeff
public import PaperLib.RingTheory.Filtration.IntegralClosure
public import Mathlib.Algebra.DualNumber
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.ZMod.LocalRing
public import TauCeti.RingTheory.TrivSqZeroExt

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Minimal Reductions, Artinian Flat Base Change, and Uniform Closure Properties

This module develops minimal Northcott–Rees reductions and the minimal reduction number
`Ideal.minReductionNumber`, establishes unconditional existence of minimal reductions inside any
reduction over a Noetherian local ring, proves the Artinian local reduction-number formula and
flat local base-change monotonicity, proves Valabrega–Valla / regular initial-form invariance of
reduction numbers modulo `(x)`, establishes localization commutation of
`Ideal.integralClosureIdeal`, and develops `Ring.HasUniformBrianconSkoda` and
`Ring.HasUniformLocalEmbeddingDim` together with concrete separation witnesses.

## Main declarations

* Minimal reductions & existence (`Ideal`): `IsMinimalReduction`, `minReductionNumber`,
  `reductionNumberOn_ring_eq`, `reductionNumberOn_le_of_le`, `isMinimalReduction_bot_iff`,
  `isMinimalReduction_top_iff`, `minReductionNumber_bot`, `minReductionNumber_top`,
  `isReductionOn_map_equiv`, `reductionNumberOn_map_equiv`, `isMinimalReduction_map_equiv`,
  `minReductionNumber_map_equiv`, `minReductionNumber_le_of_isMinimalReduction`,
  `exists_isMinimalReduction_reductionNumberOn_eq`,
  `minReductionNumber_eq_zero_of_forall_not_isMinimalReduction`,
  `exists_isMinimalReduction_le_of_isReductionOn`, `exists_isMinimalReduction_of_isNoetherianRing`,
  `exists_isMinimalReduction_reductionNumberOn_eq_of_isNoetherianRing`.
* Artinian local rings & flat local base change (`Ideal`):
  `isMinimalReduction_maximalIdeal_iff_eq_bot_of_isArtinianRing`,
  `minReductionNumber_maximalIdeal_eq_sInf_of_isArtinianRing`,
  `pow_succ_minReductionNumber_maximalIdeal_eq_bot`,
  `minReductionNumber_maximalIdeal_le_iff_pow_succ_eq_bot`,
  `pow_minReductionNumber_maximalIdeal_ne_bot`, `map_eq_bot_iff_of_flat_of_isLocalHom`,
  `minReductionNumber_maximalIdeal_le_of_flat_of_isLocalHom`,
  `minReductionNumber_maximalIdeal_eq_of_flat_of_map_maximalIdeal_eq`.
* Valabrega–Valla & associated-graded invariance (`Ideal`):
  `mul_pow_eq_iff_map_quotient_span_singleton`, `isReductionOn_map_quotient_span_singleton_iff`,
  `reductionNumberOn_map_quotient_span_singleton`,
  `inf_span_singleton_eq_mul_pow_of_isLeftRegular_associatedGraded`,
  `reductionNumberOn_map_quotient_of_isLeftRegular_associatedGraded`.
* Localization of ideal integral closure (`Ideal`): `integralClosureIdeal_map_of_isLocalization`.
* Uniform closure properties (`Ring`): `HasUniformBrianconSkoda`, `hasUniformBrianconSkoda_congr`,
  `HasUniformBrianconSkoda.of_isLocalization`, `HasUniformBrianconSkoda.isReduced`,
  `hasUniformBrianconSkoda_of_isPrincipalIdealRing`, `hasUniformBrianconSkoda_of_field`,
  `HasUniformLocalEmbeddingDim`, `hasUniformLocalEmbeddingDim_iff_finrank`,
  `hasUniformLocalEmbeddingDim_congr`, `HasUniformLocalEmbeddingDim.of_isLocalization`,
  `HasUniformLocalEmbeddingDim.of_surjective`, `HasUniformLocalEmbeddingDim.quotient`,
  `hasUniformLocalEmbeddingDim_of_isArtinianRing`, `hasUniformLocalEmbeddingDim_of_field`,
  `hasUniformLocalEmbeddingDim_of_isPrincipalIdealRing`.
* Separation & sharpness witnesses: `Ideal.isMinimalReduction_maximalIdeal_zmod_eight_iff`,
  `Ideal.minReductionNumber_maximalIdeal_zmod_eight`,
  `Ideal.minReductionNumber_maximalIdeal_zmod_four`,
  `Ideal.minReductionNumber_maximalIdeal_dualNumber_zmod_four`,
  `Ideal.minReductionNumber_maximalIdeal_zmod_four_lt_dualNumber`,
  `Ring.hasUniformBrianconSkoda_rat`, `Ring.hasUniformBrianconSkoda_int`,
  `Ring.not_hasUniformBrianconSkoda_zmod_four`, `Ring.hasUniformLocalEmbeddingDim_rat`,
  `Ring.hasUniformLocalEmbeddingDim_int`, `Ring.not_hasUniformLocalEmbeddingDim_pi_trivSqZeroExt`,
  `Ring.not_hasUniformLocalEmbeddingDim_trivSqZeroExt_nat`.
-/

public section

open Polynomial

/-! ### Minimal reductions, minimal reduction numbers, and existence -/

section MinimalReductions

namespace Ideal

variable {R S : Type*} [CommRing R] [CommRing S]

/-- On `R` as a module over itself, `J.reductionNumberOn I R` equals
`sInf {n : ℕ | J * I ^ n = I ^ (n + 1)}`. -/
theorem reductionNumberOn_ring_eq (J I : Ideal R) :
    J.reductionNumberOn I R = sInf {n : ℕ | J * I ^ n = I ^ (n + 1)} := by
  simp only [reductionNumberOn_def, smul_eq_mul, Ideal.mul_top]

/-- Enlarging a reduction `J₁ ≤ J₂ ≤ I` can only decrease the reduction number on any module `M`. -/
theorem reductionNumberOn_le_of_le {J₁ J₂ I : Ideal R} {M : Type*} [AddCommGroup M] [Module R M]
    (hJ₁ : J₁.IsReductionOn I M) (h12 : J₁ ≤ J₂) (h2I : J₂ ≤ I) :
    J₂.reductionNumberOn I M ≤ J₁.reductionNumberOn I M := by
  rw [(hJ₁.of_le_of_le h12 h2I).reductionNumberOn_le_iff]
  refine le_antisymm ?_ (hJ₁.reductionNumberOn_spec ▸ Submodule.smul_mono_left h12)
  exact (Submodule.smul_mono_left h2I).trans_eq (by rw [← mul_smul, ← pow_succ'])

/-- An ideal `J` is a minimal reduction of `I` in `R` if `J` is a reduction of `I` on `R` and no
strictly smaller ideal is a reduction of `I` on `R`. -/
def IsMinimalReduction (J I : Ideal R) : Prop :=
  J.IsReductionOn I R ∧ ∀ K : Ideal R, K.IsReductionOn I R → K ≤ J → K = J

/-- Definitional unfolding of `Ideal.IsMinimalReduction`. -/
lemma isMinimalReduction_def (J I : Ideal R) :
    J.IsMinimalReduction I =
      (J.IsReductionOn I R ∧ ∀ K : Ideal R, K.IsReductionOn I R → K ≤ J → K = J) := (rfl)

/-- Unfolding characterization of `Ideal.IsMinimalReduction`. -/
@[grind =]
lemma isMinimalReduction_iff (J I : Ideal R) :
    J.IsMinimalReduction I ↔
      J.IsReductionOn I R ∧ ∀ K : Ideal R, K.IsReductionOn I R → K ≤ J → K = J := Iff.rfl

/-- Every minimal reduction of `I` is a reduction of `I` on `R`. -/
lemma IsMinimalReduction.isReductionOn {J I : Ideal R} (h : J.IsMinimalReduction I) :
    J.IsReductionOn I R := h.1

/-- Every minimal reduction of `I` is contained in `I`. -/
lemma IsMinimalReduction.le {J I : Ideal R} (h : J.IsMinimalReduction I) : J ≤ I := h.1.le

/-- Any reduction of `I` contained in a minimal reduction `J` coincides with `J`. -/
lemma IsMinimalReduction.eq_of_le {J K I : Ideal R} (hJ : J.IsMinimalReduction I)
    (hK : K.IsReductionOn I R) (hKJ : K ≤ J) : K = J := hJ.2 K hK hKJ

/-- When the zero ideal `⊥` is a reduction of `I`, `⊥` is the unique minimal reduction of `I`. -/
theorem isMinimalReduction_iff_eq_bot_of_isReductionOn_bot {I : Ideal R}
    (hbot : (⊥ : Ideal R).IsReductionOn I R) (J : Ideal R) : J.IsMinimalReduction I ↔ J = ⊥ :=
  ⟨fun hJ ↦ (hJ.eq_of_le hbot bot_le).symm, fun hJ ↦ hJ ▸ ⟨hbot, fun _ _ hK ↦ le_bot_iff.mp hK⟩⟩

/-- The zero ideal `⊥` is the unique minimal reduction of `⊥`. -/
@[simp]
theorem isMinimalReduction_bot_iff (J : Ideal R) : J.IsMinimalReduction ⊥ ↔ J = ⊥ :=
  isMinimalReduction_iff_eq_bot_of_isReductionOn_bot (isReductionOn_self ⊥ R) J

/-- The unit ideal `⊤` is the unique minimal reduction of `⊤`. -/
@[simp]
theorem isMinimalReduction_top_iff (J : Ideal R) : J.IsMinimalReduction ⊤ ↔ J = ⊤ := by
  have htop : ∀ K : Ideal R, K.IsReductionOn ⊤ R → K = ⊤ := fun K hK ↦ by
    obtain ⟨_, n, hn⟩ := (isReductionOn_ring_iff K ⊤).mp hK
    rwa [← Ideal.one_eq_top, one_pow, one_pow, mul_one, Ideal.one_eq_top] at hn
  exact ⟨fun hJ ↦ htop J hJ.isReductionOn,
    fun hJ ↦ by subst hJ; exact ⟨isReductionOn_self ⊤ R, fun K hK _ ↦ htop K hK⟩⟩

/-- The minimal reduction number `r(I)` of an ideal `I : Ideal R`, defined as the infimum of
`J.reductionNumberOn I R` over all minimal reductions `J` of `I` (defaulting to `0` if `I` has no
minimal reduction). -/
noncomputable def minReductionNumber (I : Ideal R) : ℕ :=
  sInf {n : ℕ | ∃ J : Ideal R, J.IsMinimalReduction I ∧ J.reductionNumberOn I R = n}

/-- Definitional unfolding of `Ideal.minReductionNumber`. -/
lemma minReductionNumber_def (I : Ideal R) :
    I.minReductionNumber =
      sInf {n : ℕ | ∃ J : Ideal R, J.IsMinimalReduction I ∧ J.reductionNumberOn I R = n} := (rfl)

/-- For every minimal reduction `J` of `I`, `I.minReductionNumber ≤ J.reductionNumberOn I R`. -/
theorem minReductionNumber_le_of_isMinimalReduction {J I : Ideal R} (hJ : J.IsMinimalReduction I) :
    I.minReductionNumber ≤ J.reductionNumberOn I R := Nat.sInf_le ⟨J, hJ, rfl⟩

/-- The minimal reduction number of the zero ideal `⊥` is `0`. -/
@[simp]
theorem minReductionNumber_bot : (⊥ : Ideal R).minReductionNumber = 0 :=
  Nat.le_zero.mp <| (minReductionNumber_le_of_isMinimalReduction
    ((isMinimalReduction_bot_iff ⊥).mpr rfl)).trans_eq (reductionNumberOn_self ⊥ R)

/-- The minimal reduction number of the unit ideal `⊤` is `0`. -/
@[simp]
theorem minReductionNumber_top : (⊤ : Ideal R).minReductionNumber = 0 :=
  Nat.le_zero.mp <| (minReductionNumber_le_of_isMinimalReduction
    ((isMinimalReduction_top_iff ⊤).mpr rfl)).trans_eq (reductionNumberOn_self ⊤ R)

/-- Whenever `I` admits at least one minimal reduction, `I.minReductionNumber` is attained by some
minimal reduction `J` of `I`. -/
theorem exists_isMinimalReduction_reductionNumberOn_eq {I : Ideal R}
    (h : ∃ J : Ideal R, J.IsMinimalReduction I) :
    ∃ J : Ideal R, J.IsMinimalReduction I ∧ J.reductionNumberOn I R = I.minReductionNumber :=
  let ⟨J₀, hJ₀⟩ := h
  Nat.sInf_mem (s := {n : ℕ | ∃ J : Ideal R, J.IsMinimalReduction I ∧ J.reductionNumberOn I R = n})
    ⟨J₀.reductionNumberOn I R, J₀, hJ₀, rfl⟩

/-- Fallback characterization of `Ideal.minReductionNumber`: when `I` has no minimal reduction, the
defining set is empty and `I.minReductionNumber = 0`. -/
theorem minReductionNumber_eq_zero_of_forall_not_isMinimalReduction {I : Ideal R}
    (h : ∀ J : Ideal R, ¬ J.IsMinimalReduction I) : I.minReductionNumber = 0 := by
  have hemp : {n : ℕ | ∃ J : Ideal R, J.IsMinimalReduction I ∧ J.reductionNumberOn I R = n} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨J, hJ, _⟩ ↦ h J hJ
  rw [minReductionNumber_def, hemp, Nat.sInf_empty]

private lemma map_symm_map_eq (e : R ≃+* S) (I : Ideal R) :
    (I.map e.toRingHom).map e.symm.toRingHom = I := by rw [Ideal.map_map]; simp

private lemma map_le_map_iff_equiv (e : R ≃+* S) (I J : Ideal R) :
    I.map e.toRingHom ≤ J.map e.toRingHom ↔ I ≤ J :=
  ⟨fun h ↦ by simpa only [map_symm_map_eq] using Ideal.map_mono (f := e.symm.toRingHom) h,
    Ideal.map_mono⟩

private lemma map_eq_map_iff_equiv (e : R ≃+* S) (I J : Ideal R) :
    I.map e.toRingHom = J.map e.toRingHom ↔ I = J :=
  ⟨fun h ↦ by simpa only [map_symm_map_eq] using congrArg (Ideal.map e.symm.toRingHom) h,
    congrArg (Ideal.map e.toRingHom)⟩

/-- Ring-equivalence invariance of `Ideal.IsReductionOn` on the base ring. -/
theorem isReductionOn_map_equiv (e : R ≃+* S) (J I : Ideal R) :
    (J.map e.toRingHom).IsReductionOn (I.map e.toRingHom) S ↔ J.IsReductionOn I R := by
  simp only [isReductionOn_ring_iff, map_le_map_iff_equiv, ← Ideal.map_pow, ← Ideal.map_mul,
    map_eq_map_iff_equiv]

/-- Ring-equivalence invariance of `Ideal.reductionNumberOn` on the base ring. -/
theorem reductionNumberOn_map_equiv (e : R ≃+* S) (J I : Ideal R) :
    (J.map e.toRingHom).reductionNumberOn (I.map e.toRingHom) S = J.reductionNumberOn I R := by
  simp only [reductionNumberOn_ring_eq, ← Ideal.map_pow, ← Ideal.map_mul, map_eq_map_iff_equiv]

/-- Ring-equivalence invariance of `Ideal.IsMinimalReduction`. -/
theorem isMinimalReduction_map_equiv (e : R ≃+* S) (J I : Ideal R) :
    (J.map e.toRingHom).IsMinimalReduction (I.map e.toRingHom) ↔ J.IsMinimalReduction I := by
  rw [isMinimalReduction_iff, isMinimalReduction_iff, isReductionOn_map_equiv]
  refine and_congr_right fun _ ↦ ⟨fun h K hK hKJ ↦ (map_eq_map_iff_equiv e K J).mp <|
    h (K.map e.toRingHom) ((isReductionOn_map_equiv e K I).mpr hK) (Ideal.map_mono hKJ),
    fun h K hK hKJ ↦ ?_⟩
  let K' := K.map e.symm.toRingHom
  have hK'map : K'.map e.toRingHom = K := map_symm_map_eq e.symm K
  rw [← hK'map, h K' ((isReductionOn_map_equiv e K' I).mp (hK'map.symm ▸ hK))
    ((map_le_map_iff_equiv e K' J).mp (hK'map.symm ▸ hKJ))]

/-- Ring-equivalence invariance of `Ideal.minReductionNumber`. -/
theorem minReductionNumber_map_equiv (e : R ≃+* S) (I : Ideal R) :
    (I.map e.toRingHom).minReductionNumber = I.minReductionNumber := by
  rw [minReductionNumber_def, minReductionNumber_def]; congr 1; ext n; simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨K, hK, hn⟩ ↦ ?_, fun ⟨J, hJ, hn⟩ ↦
    ⟨J.map e.toRingHom, (isMinimalReduction_map_equiv e J I).mpr hJ,
      by rw [reductionNumberOn_map_equiv, hn]⟩⟩
  let K' := K.map e.symm.toRingHom
  have hK'map : K'.map e.toRingHom = K := map_symm_map_eq e.symm K
  exact ⟨K', (isMinimalReduction_map_equiv e K' I).mp (hK'map.symm ▸ hK),
    by rw [← reductionNumberOn_map_equiv e K' I, hK'map, hn]⟩

private lemma mem_smul_top_subtype_iff {m I : Ideal R} (x : I) :
    x ∈ (m • ⊤ : Submodule R I) ↔ (x : R) ∈ m * I := by
  have hmap : (m • (⊤ : Submodule R I)).map I.subtype = m * I := by
    rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype, Ideal.smul_eq_mul]
  rw [← hmap, Submodule.mem_map]
  exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ Subtype.ext hyx ▸ hy⟩

private noncomputable def quotImageSubmodule [IsLocalRing R] (I J : Ideal R) :
    Submodule (R ⧸ IsLocalRing.maximalIdeal R)
      (I ⧸ (IsLocalRing.maximalIdeal R • ⊤ : Submodule R I)) where
  carrier := ((Submodule.comap I.subtype J).map
    (Submodule.mkQ (IsLocalRing.maximalIdeal R • ⊤ : Submodule R I)) : Set _)
  add_mem' := Submodule.add_mem _
  zero_mem' := Submodule.zero_mem _
  smul_mem' c v hv := by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
    change (algebraMap R (R ⧸ IsLocalRing.maximalIdeal R) r) • v ∈ _
    rw [algebraMap_smul]; exact Submodule.smul_mem _ r hv

private lemma mem_quotImageSubmodule_mk_iff [IsLocalRing R] {I J : Ideal R} (hJI : J ≤ I) (x : I) :
    Submodule.mkQ (IsLocalRing.maximalIdeal R • ⊤ : Submodule R I) x ∈ quotImageSubmodule I J ↔
      (x : R) ∈ J ⊔ IsLocalRing.maximalIdeal R * I := by
  change Submodule.mkQ _ x ∈ (Submodule.comap I.subtype J).map (Submodule.mkQ _) ↔ _
  rw [Submodule.mem_map]
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ?_⟩
  · have hsub : (x : R) - (y : R) ∈ IsLocalRing.maximalIdeal R * I :=
      (mem_smul_top_subtype_iff (x - y)).mp ((Submodule.Quotient.eq _).mp hyx.symm)
    rw [show (x : R) = (y : R) + ((x : R) - (y : R)) by ring]; exact Submodule.add_mem_sup hy hsub
  · obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hx
    refine ⟨⟨a, hJI ha⟩, ha, ?_⟩
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    refine (mem_smul_top_subtype_iff _).mpr ?_
    change a - (x : R) ∈ IsLocalRing.maximalIdeal R * I
    rw [← hab, show a - (a + b) = -b by ring]; exact (IsLocalRing.maximalIdeal R * I).neg_mem hb

private lemma sup_maximalIdeal_mul_eq_of_quotImageSubmodule_eq [IsLocalRing R] {I J K : Ideal R}
    (hJI : J ≤ I) (hKI : K ≤ I) (heq : quotImageSubmodule I K = quotImageSubmodule I J) :
    K ⊔ IsLocalRing.maximalIdeal R * I = J ⊔ IsLocalRing.maximalIdeal R * I := by
  ext z
  by_cases hzI : z ∈ I
  · rw [← mem_quotImageSubmodule_mk_iff hKI ⟨z, hzI⟩, ← mem_quotImageSubmodule_mk_iff hJI ⟨z, hzI⟩,
      heq]
  · exact ⟨fun h ↦ False.elim (hzI (sup_le hKI Ideal.mul_le_right h)),
      fun h ↦ False.elim (hzI (sup_le hJI Ideal.mul_le_right h))⟩

/-- In a Noetherian local ring, every reduction `J₀` of an ideal `I` contains a minimal reduction
`Q ≤ J₀` of `I` (with no assumption on the cardinality of the residue field). -/
theorem exists_isMinimalReduction_le_of_isReductionOn [IsLocalRing R] [IsNoetherianRing R]
    {J₀ I : Ideal R} (hJ₀ : J₀.IsReductionOn I R) :
    ∃ Q : Ideal R, Q.IsMinimalReduction I ∧ Q ≤ J₀ := by
  classical
  let m := IsLocalRing.maximalIdeal R
  let k := R ⧸ m
  let instField : Field k := Ideal.Quotient.field m
  let V := I ⧸ (m • ⊤ : Submodule R I)
  let π : I →ₗ[R] V := Submodule.mkQ (m • ⊤ : Submodule R I)
  have : Module.Finite R I := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian I)
  have : Module.Finite R V := Module.Finite.of_surjective π (Submodule.mkQ_surjective _)
  have : Module.Finite k V := Module.Finite.of_restrictScalars_finite R k V
  let S : Set ℕ := {d : ℕ | ∃ J : Ideal R, J.IsReductionOn I R ∧ J ≤ J₀ ∧
    Module.finrank k (quotImageSubmodule I J) = d}
  let s := sInf S
  obtain ⟨J, hJred, hJJ₀, hJdim⟩ := Nat.sInf_mem (s := S)
    ⟨Module.finrank k (quotImageSubmodule I J₀), J₀, hJ₀, le_rfl, rfl⟩
  let WJ : Submodule k V := quotImageSubmodule I J
  have : Module.Finite k WJ := Module.Finite.of_injective WJ.subtype Subtype.val_injective
  let b : Module.Basis (Fin s) k WJ := (Module.finBasis k WJ).reindex (finCongr hJdim)
  choose y hyJ hyπ using fun i : Fin s ↦
    Submodule.mem_map.mp (show (b i : V) ∈ (Submodule.comap I.subtype J).map π from (b i).2)
  let Q : Ideal R := Ideal.span (Set.range fun i : Fin s ↦ (y i : R))
  have hQJ : Q ≤ J := Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hyJ i)
  have hQI : Q ≤ I := hQJ.trans hJred.le
  have hWQ_eq : quotImageSubmodule I Q = WJ := by
    refine le_antisymm (fun _ hv ↦ Submodule.map_mono (Submodule.comap_mono hQJ) hv) fun v hv ↦ ?_
    refine Submodule.span_induction (p := fun (w : WJ) _ ↦ (w : V) ∈ quotImageSubmodule I Q)
      ?_ (Submodule.zero_mem _) (fun _ _ _ _ ↦ Submodule.add_mem _)
      (fun c _ _ ↦ Submodule.smul_mem _ c) (show (⟨v, hv⟩ : WJ) ∈ Submodule.span k (Set.range b)
        from b.span_eq.symm ▸ trivial)
    rintro _ ⟨i, rfl⟩
    exact ⟨y i, Ideal.subset_span ⟨i, rfl⟩, hyπ i⟩
  have hJ_le_sup : J ≤ Q ⊔ m * I :=
    le_sup_left.trans (sup_maximalIdeal_mul_eq_of_quotImageSubmodule_eq hJred.le hQI hWQ_eq).symm.le
  have hQred : Q.IsReductionOn I R := by
    rw [isReductionOn_ring_iff] at hJred ⊢
    obtain ⟨_, a, ha⟩ := hJred
    refine ⟨hQI, a, le_antisymm ((Ideal.mul_mono_left hQI).trans_eq (pow_succ' I a).symm) ?_⟩
    refine Submodule.le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian _)
      (IsLocalRing.ringJacobson_eq_maximalIdeal R).ge ?_
    calc I ^ (a + 1) = J * I ^ a := ha.symm
      _ ≤ (Q ⊔ m * I) * I ^ a := Ideal.mul_mono_left hJ_le_sup
      _ = Q * I ^ a ⊔ m • (I ^ (a + 1)) := by
        rw [Submodule.sup_mul, mul_assoc, ← pow_succ', Ideal.smul_eq_mul]
  have hQinf : Q ⊓ m * I ≤ m * Q := by
    intro z ⟨hzQ, hzmI⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hzQ
    have hsumWJ : ∑ i : Fin s, (Ideal.Quotient.mk m (c i)) • b i = 0 := by
      apply Subtype.ext
      have h0 : π ⟨z, hQI hzQ⟩ = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr ((mem_smul_top_subtype_iff ⟨z, hQI hzQ⟩).mpr hzmI)
      have hz_eq : (⟨z, hQI hzQ⟩ : I) = ∑ i : Fin s, c i • y i :=
        Subtype.ext (by simpa only [Submodule.coe_sum, SetLike.val_smul, smul_eq_mul] using hc.symm)
      rw [hz_eq, map_sum] at h0
      simpa only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero, ← h0] using
        Finset.sum_congr rfl fun i _ ↦ (by rw [map_smul, ← hyπ i]; rfl)
    rw [← hc]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [smul_eq_mul]
    exact Ideal.mul_mem_mul (Ideal.Quotient.eq_zero_iff_mem.mp <|
      Fintype.linearIndependent_iff.mp b.linearIndependent _ hsumWJ i) (Ideal.subset_span ⟨i, rfl⟩)
  refine ⟨Q, ⟨hQred, fun K hKred hKQ ↦ ?_⟩, hQJ.trans hJJ₀⟩
  have hWK_le : quotImageSubmodule I K ≤ quotImageSubmodule I Q :=
    fun _ hv ↦ Submodule.map_mono (Submodule.comap_mono hKQ) hv
  have hWK_eq : quotImageSubmodule I K = quotImageSubmodule I Q :=
    Submodule.eq_of_le_of_finrank_eq hWK_le <| le_antisymm (Submodule.finrank_mono hWK_le) (by
      rw [hWQ_eq, hJdim]; exact Nat.sInf_le ⟨K, hKred, hKQ.trans (hQJ.trans hJJ₀), rfl⟩)
  have hQ_le_supK : Q ≤ K ⊔ m * I :=
    le_sup_left.trans (sup_maximalIdeal_mul_eq_of_quotImageSubmodule_eq hQI hKred.le hWK_eq).symm.le
  refine le_antisymm hKQ (Submodule.le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian Q)
    (IsLocalRing.ringJacobson_eq_maximalIdeal R).ge ?_)
  calc Q = Q ⊓ (K ⊔ m * I) := (inf_eq_left.mpr hQ_le_supK).symm
    _ = K ⊔ (Q ⊓ m * I) := by rw [inf_comm, sup_inf_assoc_of_le (m * I) hKQ, inf_comm]
    _ ≤ K ⊔ m • Q := by rw [Ideal.smul_eq_mul]; exact sup_le_sup_left hQinf K

/-- Every ideal in a Noetherian local ring admits a minimal reduction. -/
theorem exists_isMinimalReduction_of_isNoetherianRing [IsLocalRing R] [IsNoetherianRing R]
    (I : Ideal R) : ∃ Q : Ideal R, Q.IsMinimalReduction I :=
  let ⟨Q, hQ, _⟩ := exists_isMinimalReduction_le_of_isReductionOn (I.isReductionOn_self R)
  ⟨Q, hQ⟩

/-- In a Noetherian local ring, every ideal `I` admits a minimal reduction achieving
`I.minReductionNumber`. -/
theorem exists_isMinimalReduction_reductionNumberOn_eq_of_isNoetherianRing [IsLocalRing R]
    [IsNoetherianRing R] (I : Ideal R) :
    ∃ Q : Ideal R, Q.IsMinimalReduction I ∧ Q.reductionNumberOn I R = I.minReductionNumber :=
  exists_isMinimalReduction_reductionNumberOn_eq (exists_isMinimalReduction_of_isNoetherianRing I)

end Ideal

end MinimalReductions

/-! ### Artinian local rings and flat local base change -/

section ArtinianFlatBaseChange

namespace Ideal

variable {R S : Type*} [CommRing R] [CommRing S]

private lemma isReductionOn_bot_maximalIdeal_of_isArtinianRing [IsLocalRing R] [IsArtinianRing R] :
    (⊥ : Ideal R).IsReductionOn (IsLocalRing.maximalIdeal R) R := by
  rw [isReductionOn_ring_iff]
  obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_jacobson R
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal R] at hn
  exact ⟨bot_le, n, by rw [bot_mul, pow_succ, hn, zero_eq_bot, bot_mul]⟩

/-- In an Artinian local ring, the zero ideal `⊥` is the unique minimal reduction of the maximal
ideal. -/
theorem isMinimalReduction_maximalIdeal_iff_eq_bot_of_isArtinianRing [IsLocalRing R]
    [IsArtinianRing R] (J : Ideal R) :
    J.IsMinimalReduction (IsLocalRing.maximalIdeal R) ↔ J = ⊥ :=
  isMinimalReduction_iff_eq_bot_of_isReductionOn_bot
    isReductionOn_bot_maximalIdeal_of_isArtinianRing J

/-- In an Artinian local ring `(R, m)`, `m.minReductionNumber` equals
`sInf {n : ℕ | m ^ (n + 1) = ⊥}`. -/
theorem minReductionNumber_maximalIdeal_eq_sInf_of_isArtinianRing [IsLocalRing R]
    [IsArtinianRing R] :
    (IsLocalRing.maximalIdeal R).minReductionNumber =
      sInf {n : ℕ | (IsLocalRing.maximalIdeal R) ^ (n + 1) = ⊥} := by
  have hset :
      {n : ℕ | ∃ J : Ideal R, J.IsMinimalReduction (IsLocalRing.maximalIdeal R) ∧
        J.reductionNumberOn (IsLocalRing.maximalIdeal R) R = n} =
      {(⊥ : Ideal R).reductionNumberOn (IsLocalRing.maximalIdeal R) R} := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff,
      isMinimalReduction_maximalIdeal_iff_eq_bot_of_isArtinianRing]
    exact ⟨fun ⟨J, hJ, hn⟩ ↦ by rw [← hn, hJ], fun hn ↦ ⟨⊥, rfl, hn.symm⟩⟩
  rw [minReductionNumber_def, hset, csInf_singleton, reductionNumberOn_ring_eq]
  congr 1; ext n; simp only [Set.mem_ofPred_eq, bot_mul, eq_comm]

/-- In an Artinian local ring `(R, m)`, `m ^ (m.minReductionNumber + 1) = ⊥`. -/
theorem pow_succ_minReductionNumber_maximalIdeal_eq_bot [IsLocalRing R] [IsArtinianRing R] :
    (IsLocalRing.maximalIdeal R) ^ ((IsLocalRing.maximalIdeal R).minReductionNumber + 1) = ⊥ := by
  rw [minReductionNumber_maximalIdeal_eq_sInf_of_isArtinianRing]
  obtain ⟨_, n, hn⟩ := (isReductionOn_ring_iff _ _).mp
    (isReductionOn_bot_maximalIdeal_of_isArtinianRing (R := R))
  rw [bot_mul] at hn
  exact Nat.sInf_mem (s := {n : ℕ | (IsLocalRing.maximalIdeal R) ^ (n + 1) = ⊥}) ⟨n, hn.symm⟩

/-- In an Artinian local ring `(R, m)`, `m.minReductionNumber ≤ n` holds if and only if
`m ^ (n + 1) = ⊥`. -/
theorem minReductionNumber_maximalIdeal_le_iff_pow_succ_eq_bot [IsLocalRing R] [IsArtinianRing R]
    (n : ℕ) :
    (IsLocalRing.maximalIdeal R).minReductionNumber ≤ n ↔
      (IsLocalRing.maximalIdeal R) ^ (n + 1) = ⊥ := by
  refine ⟨fun hle ↦ ?_, fun hn ↦ ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [show (IsLocalRing.maximalIdeal R).minReductionNumber + k + 1 =
      (IsLocalRing.maximalIdeal R).minReductionNumber + 1 + k by omega, pow_add,
      pow_succ_minReductionNumber_maximalIdeal_eq_bot, bot_mul]
  · rw [minReductionNumber_maximalIdeal_eq_sInf_of_isArtinianRing]
    exact Nat.sInf_le hn

/-- In an Artinian local ring `(R, m)`, `m ^ m.minReductionNumber ≠ ⊥`. -/
theorem pow_minReductionNumber_maximalIdeal_ne_bot [IsLocalRing R] [IsArtinianRing R] :
    (IsLocalRing.maximalIdeal R) ^ (IsLocalRing.maximalIdeal R).minReductionNumber ≠ ⊥ := by
  cases hr : (IsLocalRing.maximalIdeal R).minReductionNumber with
  | zero => rw [pow_zero, Ideal.one_eq_top]; exact top_ne_bot
  | succ k =>
    intro hbot
    have hle := (minReductionNumber_maximalIdeal_le_iff_pow_succ_eq_bot k).mpr hbot
    omega

/-- A flat local homomorphism `algebraMap R S` between commutative local rings is faithfully flat,
so an ideal `I : Ideal R` extends to `⊥` in `S` if and only if `I = ⊥`. -/
theorem map_eq_bot_iff_of_flat_of_isLocalHom [IsLocalRing R] [IsLocalRing S] [Algebra R S]
    [Module.Flat R S] [IsLocalHom (algebraMap R S)] (I : Ideal R) :
    I.map (algebraMap R S) = ⊥ ↔ I = ⊥ := by
  have : Module.FaithfullyFlat R S := Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact ⟨fun h ↦ Ideal.map_injective_of_faithfullyFlat (A := R) (B := S) (by rw [h, Ideal.map_bot]),
    fun h ↦ by rw [h, Ideal.map_bot]⟩

/-- Monotonicity of minimal reduction numbers of maximal ideals under flat local homomorphisms
between Artinian local rings. -/
theorem minReductionNumber_maximalIdeal_le_of_flat_of_isLocalHom [IsLocalRing R] [IsArtinianRing R]
    [IsLocalRing S] [IsArtinianRing S] [Algebra R S] [Module.Flat R S]
    [IsLocalHom (algebraMap R S)] :
    (IsLocalRing.maximalIdeal R).minReductionNumber ≤
      (IsLocalRing.maximalIdeal S).minReductionNumber := by
  rw [minReductionNumber_maximalIdeal_le_iff_pow_succ_eq_bot,
    ← map_eq_bot_iff_of_flat_of_isLocalHom (S := S), Ideal.map_pow]
  refine le_bot_iff.mp ?_
  exact (Ideal.pow_right_mono (IsLocalRing.map_maximalIdeal_le (algebraMap R S)) _).trans_eq
    pow_succ_minReductionNumber_maximalIdeal_eq_bot

/-- Equality of minimal reduction numbers of maximal ideals under a flat local homomorphism of
Artinian local rings whose maximal ideal extends to the target maximal ideal. -/
theorem minReductionNumber_maximalIdeal_eq_of_flat_of_map_maximalIdeal_eq [IsLocalRing R]
    [IsArtinianRing R] [IsLocalRing S] [IsArtinianRing S] [Algebra R S] [Module.Flat R S]
    [IsLocalHom (algebraMap R S)]
    (hm : (IsLocalRing.maximalIdeal R).map (algebraMap R S) = IsLocalRing.maximalIdeal S) :
    (IsLocalRing.maximalIdeal R).minReductionNumber =
      (IsLocalRing.maximalIdeal S).minReductionNumber := by
  refine le_antisymm minReductionNumber_maximalIdeal_le_of_flat_of_isLocalHom ?_
  rw [minReductionNumber_maximalIdeal_le_iff_pow_succ_eq_bot, ← hm, ← Ideal.map_pow,
    pow_succ_minReductionNumber_maximalIdeal_eq_bot, Ideal.map_bot]

end Ideal

end ArtinianFlatBaseChange

/-! ### Valabrega–Valla and associated-graded regular initial-form invariance -/

section ValabregaVallaInvariance

namespace Ideal

variable {R : Type*} [CommRing R]

/-- Under the Valabrega–Valla intersection identity `I ^ (k + 1) ⊓ (x) = (x) * I ^ k` for `x ∈ J`
with `J ≤ I`, the reduction equality `J * I ^ k = I ^ (k + 1)` holds in `R` if and only if it holds
after passing to the quotient `R ⧸ Ideal.span {x}`. -/
theorem mul_pow_eq_iff_map_quotient_span_singleton {J I : Ideal R} {x : R} (hJI : J ≤ I)
    (hx : x ∈ J) {k : ℕ} (hvv : I ^ (k + 1) ⊓ Ideal.span {x} = Ideal.span {x} * I ^ k) :
    (J.map (Ideal.Quotient.mk (Ideal.span {x}))) *
        (I.map (Ideal.Quotient.mk (Ideal.span {x}))) ^ k =
      (I.map (Ideal.Quotient.mk (Ideal.span {x}))) ^ (k + 1) ↔ J * I ^ k = I ^ (k + 1) := by
  let π := Ideal.Quotient.mk (Ideal.span {x})
  refine ⟨fun hq ↦ ?_, fun h ↦ by rw [← Ideal.map_pow, ← Ideal.map_mul, h, Ideal.map_pow]⟩
  have hsup : J * I ^ k ⊔ Ideal.span {x} = I ^ (k + 1) ⊔ Ideal.span {x} := by
    have hcomap := congrArg (Ideal.comap π) (by simpa only [Ideal.map_mul, Ideal.map_pow] using hq :
      (J * I ^ k).map π = (I ^ (k + 1)).map π)
    rwa [Ideal.comap_map_of_surjective π Ideal.Quotient.mk_surjective,
      Ideal.comap_map_of_surjective π Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker] at hcomap
  have hJIpow : J * I ^ k ≤ I ^ (k + 1) := (Ideal.mul_mono_left hJI).trans_eq (pow_succ' I k).symm
  refine le_antisymm hJIpow ?_
  calc I ^ (k + 1) = I ^ (k + 1) ⊓ (J * I ^ k ⊔ Ideal.span {x}) :=
        (inf_eq_left.mpr (le_sup_left.trans hsup.symm.le)).symm
    _ = J * I ^ k ⊔ (I ^ (k + 1) ⊓ Ideal.span {x}) := by
        rw [inf_comm, sup_inf_assoc_of_le (Ideal.span {x}) hJIpow, inf_comm]
    _ = J * I ^ k ⊔ Ideal.span {x} * I ^ k := by rw [hvv]
    _ ≤ J * I ^ k := sup_le le_rfl (Ideal.mul_mono_left (Ideal.span_le.mpr (by simpa)))

/-- Under the Valabrega–Valla condition `∀ k, I ^ (k + 1) ⊓ (x) = (x) * I ^ k` for `x ∈ J` with
`J ≤ I`, `J` is a reduction of `I` in `R` iff `J.map π` is a reduction of `I.map π` in
`R ⧸ Ideal.span {x}`. -/
theorem isReductionOn_map_quotient_span_singleton_iff {J I : Ideal R} {x : R} (hJI : J ≤ I)
    (hx : x ∈ J) (hvv : ∀ k : ℕ, I ^ (k + 1) ⊓ Ideal.span {x} = Ideal.span {x} * I ^ k) :
    (J.map (Ideal.Quotient.mk (Ideal.span {x}))).IsReductionOn
        (I.map (Ideal.Quotient.mk (Ideal.span {x}))) (R ⧸ Ideal.span {x}) ↔
      J.IsReductionOn I R := by
  simp only [isReductionOn_ring_iff, Ideal.map_mono hJI, hJI, true_and]
  exact exists_congr fun k ↦ mul_pow_eq_iff_map_quotient_span_singleton hJI hx (hvv k)

/-- Valabrega–Valla invariance of reduction numbers: if `J ≤ I`, `x ∈ J`, and
`I ^ (k + 1) ⊓ (x) = (x) * I ^ k` for all `k : ℕ`, then passing to `R ⧸ Ideal.span {x}` preserves
the reduction number `J.reductionNumberOn I R`. -/
theorem reductionNumberOn_map_quotient_span_singleton {J I : Ideal R} {x : R} (hJI : J ≤ I)
    (hx : x ∈ J) (hvv : ∀ k : ℕ, I ^ (k + 1) ⊓ Ideal.span {x} = Ideal.span {x} * I ^ k) :
    (J.map (Ideal.Quotient.mk (Ideal.span {x}))).reductionNumberOn
        (I.map (Ideal.Quotient.mk (Ideal.span {x}))) (R ⧸ Ideal.span {x}) =
      J.reductionNumberOn I R := by
  rw [reductionNumberOn_ring_eq, reductionNumberOn_ring_eq]; congr 1; ext k
  exact mul_pow_eq_iff_map_quotient_span_singleton hJI hx (hvv k)

/-- If the degree-`1` initial form of `x ∈ I` is left-regular in the associated graded ring
`I.AssociatedGraded`, then the Valabrega–Valla intersection identity
`I ^ (k + 1) ⊓ Ideal.span {x} = Ideal.span {x} * I ^ k` holds for every `k : ℕ`. -/
theorem inf_span_singleton_eq_mul_pow_of_isLeftRegular_associatedGraded {I : Ideal R} {x : R}
    (hx : x ∈ I)
    (hreg : IsLeftRegular (Ideal.AssociatedGraded.mk I 1 ⟨x, (pow_one I).symm ▸ hx⟩)) (k : ℕ) :
    I ^ (k + 1) ⊓ Ideal.span {x} = Ideal.span {x} * I ^ k := by
  refine le_antisymm ?_ (le_inf
    ((Ideal.mul_mono_left (Ideal.span_le.mpr (by simpa))).trans_eq (pow_succ' I k).symm)
    Ideal.mul_le_left)
  have hstep : ∀ n : ℕ, ∀ r : R, r * x ∈ I ^ (n + 1) → r ∈ I ^ n := fun n ↦ by
    induction n with
    | zero => intro r _; rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | succ n ih =>
      intro r hr
      have hrn : r ∈ I ^ n := ih r (Ideal.pow_le_pow_right (Nat.le_succ (n + 1)) hr)
      have hmul0 : Ideal.AssociatedGraded.mk I 1 ⟨x, (pow_one I).symm ▸ hx⟩ *
          Ideal.AssociatedGraded.mk I n ⟨r, hrn⟩ = 0 := by
        rw [Ideal.AssociatedGraded.mk_mul_mk, Ideal.AssociatedGraded.mk_eq_zero_iff]
        change x * r ∈ I ^ (1 + n + 1); rwa [mul_comm, show 1 + n + 1 = n + 1 + 1 by omega]
      exact (Ideal.AssociatedGraded.mk_eq_zero_iff ⟨r, hrn⟩).mp
        (hreg (by simpa only [mul_zero] using hmul0))
  intro y ⟨hyI, hyx⟩
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hyx
  exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton x)) (hstep k r (by rwa [mul_comm]))

/-- If `J ≤ I`, `x ∈ J`, and the degree-`1` initial form of `x` is left-regular in
`I.AssociatedGraded`, then modulo `(x)` the reduction number of `I` with respect to `J` is
preserved. -/
theorem reductionNumberOn_map_quotient_of_isLeftRegular_associatedGraded {J I : Ideal R} {x : R}
    (hJI : J ≤ I) (hx : x ∈ J)
    (hreg : IsLeftRegular (Ideal.AssociatedGraded.mk I 1 ⟨x, (pow_one I).symm ▸ hJI hx⟩)) :
    (J.map (Ideal.Quotient.mk (Ideal.span {x}))).reductionNumberOn
        (I.map (Ideal.Quotient.mk (Ideal.span {x}))) (R ⧸ Ideal.span {x}) =
      J.reductionNumberOn I R :=
  reductionNumberOn_map_quotient_span_singleton hJI hx
    (inf_span_singleton_eq_mul_pow_of_isLeftRegular_associatedGraded (hJI hx) hreg)

end Ideal

end ValabregaVallaInvariance

/-! ### Localization of ideal integral closure -/

section IntegralClosureLocalization

namespace Ideal

variable {R : Type*} [CommRing R]

private lemma map_integralClosureIdeal_le_of_ringHom {S : Type*} [CommRing S] (φ : R →+* S)
    (I : Ideal R) : I.integralClosureIdeal.map φ ≤ (I.map φ).integralClosureIdeal := by
  refine Ideal.map_le_iff_le_comap.mpr fun x hx ↦ ?_
  obtain ⟨P, hPmonic, hPeval⟩ := (mem_integralClosureIdeal_iff I x).mp hx
  let pφ : R[X] →+* S[X] := Polynomial.mapRingHom φ
  let ψ : reesAlgebra I →+* reesAlgebra (I.map φ) :=
    { toFun := fun f ↦ ⟨pφ f.1, fun n ↦ by
        change (Polynomial.map φ f.1).coeff n ∈ (I.map φ) ^ n
        rw [Polynomial.coeff_map, ← Ideal.map_pow]; exact Ideal.mem_map_of_mem φ (f.2 n)⟩
      map_one' := Subtype.ext pφ.map_one, map_mul' := fun f g ↦ Subtype.ext (pφ.map_mul f.1 g.1)
      map_zero' := Subtype.ext pφ.map_zero, map_add' := fun f g ↦ Subtype.ext (pφ.map_add f.1 g.1) }
  refine (mem_integralClosureIdeal_iff (I.map φ) (φ x)).mpr ⟨P.map ψ, hPmonic.map ψ, ?_⟩
  have hcomm : (algebraMap (reesAlgebra (I.map φ)) S[X]).comp ψ =
      pφ.comp (algebraMap (reesAlgebra I) R[X]) := by ext; rfl
  have hmon : Polynomial.monomial 1 (φ x) = pφ (Polynomial.monomial 1 x) :=
    (Polynomial.map_monomial φ).symm
  rw [Polynomial.eval₂_map, hcomm, hmon, ← Polynomial.hom_eval₂, hPeval, map_zero]

private lemma exists_homog_eq_of_mem_integralClosureIdeal {A : Type*} [CommRing A] {J : Ideal A}
    {y : A} (hy : y ∈ J.integralClosureIdeal) :
    ∃ (n : ℕ) (a : ℕ → A), (∀ k ≤ n, a k ∈ J ^ (k + 1)) ∧
      y ^ (n + 1) + ∑ k ∈ Finset.range (n + 1), a k * y ^ (n - k) = 0 := by
  by_cases hsub : Subsingleton A
  · exact ⟨0, 0, fun _ _ ↦ zero_mem _, Subsingleton.elim _ 0⟩
  · have : Nontrivial A := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨P, hPmonic, hPeval⟩ := (mem_integralClosureIdeal_iff J y).mp hy
    let m := P.natDegree
    have h0 := congrArg (fun f : A[X] ↦ f.coeff m) hPeval
    rw [Polynomial.coeff_zero, Polynomial.eval₂_eq_sum_range, Polynomial.finsetSum_coeff,
      Finset.sum_range_succ] at h0
    have hlead : ((algebraMap (reesAlgebra J) A[X] (P.coeff m)) *
        (Polynomial.monomial 1 y) ^ m).coeff m = y ^ m := by
      rw [Subalgebra.algebraMap_apply, hPmonic.coeff_natDegree, OneMemClass.coe_one, one_mul,
        Polynomial.monomial_pow, one_mul, Polynomial.coeff_monomial_same]
    have hsum : ∑ i ∈ Finset.range m, ((algebraMap (reesAlgebra J) A[X] (P.coeff i)) *
        (Polynomial.monomial 1 y) ^ i).coeff m =
        ∑ i ∈ Finset.range m, ((P.coeff i : A[X]).coeff (m - i)) * y ^ i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      conv_lhs => rw [← Nat.sub_add_cancel (Finset.mem_range.mp hi).le]
      rw [Subalgebra.algebraMap_apply, Polynomial.monomial_pow, one_mul,
        ← Polynomial.C_mul_X_pow_eq_monomial, ← mul_assoc, Polynomial.coeff_mul_X_pow,
        Polynomial.coeff_mul_C]
    rw [hlead, hsum] at h0
    have hm0 : m ≠ 0 := fun hm ↦ by
      rw [hm, Finset.range_zero, Finset.sum_empty, pow_zero, zero_add] at h0; exact one_ne_zero h0
    obtain ⟨n, hm⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    refine ⟨n, fun k ↦ (P.coeff (n - k) : A[X]).coeff (k + 1), fun k _ ↦ (P.coeff (n - k)).2 _, ?_⟩
    rw [hm] at h0; rw [add_comm, ← h0]; congr 1
    rw [← Finset.sum_range_reflect (fun i ↦ ((P.coeff i : A[X]).coeff (n + 1 - i)) * y ^ i) (n + 1)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show n + 1 - 1 - k = n - k from rfl, show n + 1 - (n - k) = k + 1 by omega]

private lemma mem_integralClosureIdeal_of_homog_eq {I : Ideal R} {x : R} {n : ℕ} {a : ℕ → R}
    (ha : ∀ k ≤ n, a k ∈ I ^ (k + 1))
    (heq : x ^ (n + 1) + ∑ k ∈ Finset.range (n + 1), a k * x ^ (n - k) = 0) :
    x ∈ I.integralClosureIdeal := by
  rw [mem_integralClosureIdeal_iff]
  let b : Fin (n + 1) → reesAlgebra I := fun j ↦
    ⟨Polynomial.monomial (n - j.val + 1) (a (n - j.val)),
      reesAlgebra.monomial_mem.mpr (ha (n - j.val) (Nat.sub_le n j.val))⟩
  refine ⟨X ^ (n + 1) + ∑ j : Fin (n + 1), C (b j) * X ^ (j : ℕ),
    Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt b), ?_⟩
  have hfinsum := Fin.sum_univ_eq_sum_range
    (fun j ↦ Polynomial.eval₂ (algebraMap (reesAlgebra I) R[X]) (Polynomial.monomial 1 x)
      (C ⟨Polynomial.monomial (n - j + 1) (a (n - j)),
        reesAlgebra.monomial_mem.mpr (ha (n - j) (Nat.sub_le n j))⟩ * X ^ j)) (n + 1)
  rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum]
  change (Polynomial.monomial 1 x) ^ (n + 1) + _ = 0
  rw [hfinsum, Polynomial.monomial_pow, one_mul]
  have hsum : ∑ j ∈ Finset.range (n + 1), Polynomial.eval₂ (algebraMap (reesAlgebra I) R[X])
      (Polynomial.monomial 1 x) (C ⟨Polynomial.monomial (n - j + 1) (a (n - j)),
        reesAlgebra.monomial_mem.mpr (ha (n - j) (Nat.sub_le n j))⟩ * X ^ j) =
      Polynomial.monomial (n + 1) (∑ k ∈ Finset.range (n + 1), a k * x ^ (n - k)) := by
    rw [map_sum,
      ← Finset.sum_range_reflect (fun k ↦ Polynomial.monomial (n + 1) (a k * x ^ (n - k))) (n + 1)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
      Subalgebra.algebraMap_apply, Polynomial.monomial_pow, one_mul,
      Polynomial.monomial_mul_monomial, show n - j + 1 + j = n + 1 by omega,
      show n + 1 - 1 - j = n - j from rfl, show n - (n - j) = j by omega]
  rw [hsum, ← map_add, heq, map_zero]

/-- Ideal integral closure commutes with localization at any submonoid `S : Submonoid R`. -/
theorem integralClosureIdeal_map_of_isLocalization (S : Submonoid R) {A : Type*} [CommRing A]
    [Algebra R A] [IsLocalization S A] (I : Ideal R) :
    (I.map (algebraMap R A)).integralClosureIdeal =
      I.integralClosureIdeal.map (algebraMap R A) := by
  classical
  refine le_antisymm (fun y hy ↦ ?_) (map_integralClosureIdeal_le_of_ringHom (algebraMap R A) I)
  obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective S y
  obtain ⟨n, a, ha, heq⟩ := exists_homog_eq_of_mem_integralClosureIdeal hy
  have hrep : ∀ k ≤ n, ∃ b : R, b ∈ I ^ (k + 1) ∧ ∃ t : S, algebraMap R A t * a k = algebraMap R A b
    := fun k hk ↦ by
      obtain ⟨⟨⟨b, hb⟩, t⟩, hbt⟩ := (IsLocalization.mem_map_algebraMap_iff S A).mp
        (Ideal.map_pow (algebraMap R A) I (k + 1) ▸ ha k hk)
      exact ⟨b, hb, t, by rwa [mul_comm]⟩
  let b : ℕ → R := fun k ↦ if hk : k ≤ n then (hrep k hk).choose else 0
  let t : ℕ → S := fun k ↦ if hk : k ≤ n then (hrep k hk).choose_spec.2.choose else 1
  have hb_mem : ∀ k ≤ n, b k ∈ I ^ (k + 1) := fun k hk ↦ by
    simp only [b, hk, ↓reduceDIte]; exact (hrep k hk).choose_spec.1
  have ht_eq : ∀ k ≤ n, algebraMap R A (t k) * a k = algebraMap R A (b k) := fun k hk ↦ by
    simp only [b, t, hk, ↓reduceDIte]; exact (hrep k hk).choose_spec.2.choose_spec
  let P : S := ∏ k ∈ Finset.range (n + 1), t k
  let q : ℕ → R := fun k ↦ ∏ j ∈ (Finset.range (n + 1)).erase k, (t j : R)
  have hq_eq : ∀ k ∈ Finset.range (n + 1), (P : R) = q k * (t k : R) := fun k hk ↦ by
    change S.subtype (∏ j ∈ Finset.range (n + 1), t j) = q k * (t k : R)
    rw [map_prod, mul_comm]
    exact (Finset.mul_prod_erase (Finset.range (n + 1)) (fun j ↦ (t j : R)) hk).symm
  let c : ℕ → R := fun k ↦ (s : R) ^ (k + 1) * (P : R) ^ k * (q k * b k)
  have hc_mem : ∀ k ≤ n, c k ∈ I ^ (k + 1) := fun k hk ↦
    (I ^ (k + 1)).mul_mem_left _ ((I ^ (k + 1)).mul_mem_left _ (hb_mem k hk))
  have hsy : algebraMap R A s * IsLocalization.mk' A r s = algebraMap R A r :=
    IsLocalization.mk'_spec' A r s
  have hmap_zero : algebraMap R A (((P : R) * r) ^ (n + 1) +
      ∑ k ∈ Finset.range (n + 1), c k * ((P : R) * r) ^ (n - k)) = 0 := by
    have hmul := congrArg (fun z : A ↦ (algebraMap R A ((s : R) * (P : R))) ^ (n + 1) * z) heq
    rw [mul_zero, mul_add, Finset.mul_sum] at hmul
    rw [← hmul, map_add, map_pow, map_mul, map_sum]
    refine congrArg₂ (· + ·)
      (by rw [← mul_pow, map_mul, mul_comm (algebraMap R A s), mul_assoc, hsy])
      (Finset.sum_congr rfl fun k hk ↦ ?_)
    have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hexp : n + 1 = (k + 1) + (n - k) := by omega
    have hP_ak : algebraMap R A P * a k = algebraMap R A (q k * b k) := by
      rw [hq_eq k hk, map_mul, mul_assoc, ht_eq k hkle, ← map_mul]
    rw [hexp, pow_add, show c k * ((P : R) * r) ^ (n - k) =
      (s : R) ^ (k + 1) * (P : R) ^ k * (q k * b k) * ((P : R) * r) ^ (n - k) from rfl]
    simp only [map_mul, map_pow, ← hP_ak, ← hsy, mul_pow, pow_succ]; ring
  obtain ⟨u, hu⟩ := (IsLocalization.map_eq_zero_iff S A _).mp hmap_zero
  have hint : (u : R) * (P : R) * r ∈ I.integralClosureIdeal := by
    refine mem_integralClosureIdeal_of_homog_eq (n := n) (a := fun k ↦ (u : R) ^ (k + 1) * c k)
      (fun k hk ↦ (I ^ (k + 1)).mul_mem_left _ (hc_mem k hk)) ?_
    have hu' := congrArg (fun z : R ↦ (u : R) ^ n * z) hu
    rw [mul_zero, mul_add, Finset.mul_sum, mul_add, Finset.mul_sum] at hu'
    rw [← hu']
    refine congrArg₂ (· + ·) (by rw [mul_assoc (u : R), mul_pow, pow_succ]; ring)
      (Finset.sum_congr rfl fun k hk ↦ ?_)
    have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hexp : n + 1 = (k + 1) + (n - k) := by omega
    calc (u : R) ^ (k + 1) * c k * ((u : R) * (P : R) * r) ^ (n - k)
        = (u : R) ^ (k + 1) * (u : R) ^ (n - k) * (c k * ((P : R) * r) ^ (n - k)) := by
          rw [mul_assoc (u : R), mul_pow]; ring
      _ = (u : R) ^ n * ((u : R) * (c k * ((P : R) * r) ^ (n - k))) := by
          rw [← pow_add, ← hexp, pow_succ]; ring
  rw [IsLocalization.mem_map_algebraMap_iff S A]
  refine ⟨⟨⟨(u : R) * (P : R) * r, hint⟩, u * P * s⟩, ?_⟩
  simp only [Submonoid.coe_mul, map_mul]
  calc IsLocalization.mk' A r s * ((algebraMap R A u * algebraMap R A P) * algebraMap R A s)
      = (algebraMap R A u * algebraMap R A P) * (algebraMap R A s * IsLocalization.mk' A r s) := by
        ring
    _ = algebraMap R A u * algebraMap R A P * algebraMap R A r := by rw [hsy]

end Ideal

end IntegralClosureLocalization

/-! ### Uniform Briançon–Skoda and uniform local embedding dimension -/

section UniformClosureProperties

namespace Ring

/-- A commutative ring `U` has the uniform Briançon–Skoda property if there exists a single exponent
`b : ℕ` such that `(I ^ (b + 1)).integralClosureIdeal ≤ I` for every ideal `I : Ideal U`. -/
def HasUniformBrianconSkoda (U : Type*) [CommRing U] : Prop :=
  ∃ b : ℕ, ∀ I : Ideal U, (I ^ (b + 1)).integralClosureIdeal ≤ I

/-- Definitional unfolding of `Ring.HasUniformBrianconSkoda`. -/
lemma hasUniformBrianconSkoda_def (U : Type*) [CommRing U] :
    HasUniformBrianconSkoda U =
      (∃ b : ℕ, ∀ I : Ideal U, (I ^ (b + 1)).integralClosureIdeal ≤ I) := (rfl)

/-- Unfolding characterization of `Ring.HasUniformBrianconSkoda`. -/
@[grind =]
lemma hasUniformBrianconSkoda_iff (U : Type*) [CommRing U] :
    HasUniformBrianconSkoda U ↔
      ∃ b : ℕ, ∀ I : Ideal U, (I ^ (b + 1)).integralClosureIdeal ≤ I := Iff.rfl

/-- A commutative ring `U` has uniformly bounded local embedding dimension if there exists `v : ℕ`
such that `Module.rank (ResidueField (Localization.AtPrime p))
(CotangentSpace (Localization.AtPrime p)) ≤ v` for every prime ideal `p : Ideal U`. -/
def HasUniformLocalEmbeddingDim (U : Type*) [CommRing U] : Prop :=
  ∃ v : ℕ, ∀ (p : Ideal U) [p.IsPrime],
    Module.rank (IsLocalRing.ResidueField (Localization.AtPrime p))
      (IsLocalRing.CotangentSpace (Localization.AtPrime p)) ≤ v

/-- Definitional unfolding of `Ring.HasUniformLocalEmbeddingDim`. -/
lemma hasUniformLocalEmbeddingDim_def (U : Type*) [CommRing U] :
    HasUniformLocalEmbeddingDim U =
      (∃ v : ℕ, ∀ (p : Ideal U) [p.IsPrime],
        Module.rank (IsLocalRing.ResidueField (Localization.AtPrime p))
          (IsLocalRing.CotangentSpace (Localization.AtPrime p)) ≤ v) := (rfl)

/-- Unfolding characterization of `Ring.HasUniformLocalEmbeddingDim`. -/
@[grind =]
lemma hasUniformLocalEmbeddingDim_iff (U : Type*) [CommRing U] :
    HasUniformLocalEmbeddingDim U ↔
      ∃ v : ℕ, ∀ (p : Ideal U) [p.IsPrime],
        Module.rank (IsLocalRing.ResidueField (Localization.AtPrime p))
          (IsLocalRing.CotangentSpace (Localization.AtPrime p)) ≤ v := Iff.rfl

/-- Equivalent characterization of `Ring.HasUniformLocalEmbeddingDim` in terms of finite
dimensionality and `Module.finrank` of each local cotangent space. -/
theorem hasUniformLocalEmbeddingDim_iff_finrank (U : Type*) [CommRing U] :
    HasUniformLocalEmbeddingDim U ↔
      ∃ v : ℕ, ∀ (p : Ideal U) [p.IsPrime],
        Module.Finite (IsLocalRing.ResidueField (Localization.AtPrime p))
          (IsLocalRing.CotangentSpace (Localization.AtPrime p)) ∧
        Module.finrank (IsLocalRing.ResidueField (Localization.AtPrime p))
          (IsLocalRing.CotangentSpace (Localization.AtPrime p)) ≤ v := by
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨v, fun p _ ↦ ?_⟩
    have hle := hv p
    exact ⟨Module.rank_lt_aleph0_iff.mp (hle.trans_lt (Cardinal.natCast_lt_aleph0)),
      Module.finrank_le_of_rank_le hle⟩
  · rintro ⟨v, hv⟩
    refine ⟨v, fun p _ ↦ ?_⟩
    obtain ⟨hfin, hle⟩ := hv p
    rw [← Module.finrank_eq_rank]
    exact Nat.cast_le.mpr hle

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Transport of `Ring.HasUniformBrianconSkoda` along a ring equivalence `e : R ≃+* S`. -/
theorem HasUniformBrianconSkoda.of_ringEquiv (e : R ≃+* S) (h : HasUniformBrianconSkoda R) :
    HasUniformBrianconSkoda S := by
  obtain ⟨b, hb⟩ := h
  refine ⟨b, fun J ↦ ?_⟩
  let I := J.map e.symm
  have hImap : I.map e = J := by
    refine le_antisymm ?_ (fun x hx ↦ ?_)
    · rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
      intro x hx; simpa only [Ideal.mem_comap, RingEquiv.apply_symm_apply] using hx
    · simpa only [RingEquiv.apply_symm_apply] using
        Ideal.mem_map_of_mem e (Ideal.mem_map_of_mem e.symm hx)
  rw [← hImap, ← Ideal.map_pow, Ideal.integralClosureIdeal_map e]
  exact Ideal.map_mono (hb I)

/-- Ring-equivalence invariance of `Ring.HasUniformBrianconSkoda`. -/
theorem hasUniformBrianconSkoda_congr (e : R ≃+* S) :
    HasUniformBrianconSkoda R ↔ HasUniformBrianconSkoda S :=
  ⟨HasUniformBrianconSkoda.of_ringEquiv e, HasUniformBrianconSkoda.of_ringEquiv e.symm⟩

/-- Localization permanence of `Ring.HasUniformBrianconSkoda`. -/
theorem HasUniformBrianconSkoda.of_isLocalization (S : Submonoid R) {A : Type*} [CommRing A]
    [Algebra R A] [IsLocalization S A] (h : HasUniformBrianconSkoda R) :
    HasUniformBrianconSkoda A := by
  obtain ⟨b, hb⟩ := h
  refine ⟨b, fun J ↦ ?_⟩
  have hImap : (J.under R).map (algebraMap R A) = J := IsLocalization.map_under S A J
  rw [← hImap, ← Ideal.map_pow, Ideal.integralClosureIdeal_map_of_isLocalization S]
  exact Ideal.map_mono (hb (J.under R))

/-- Every ring with the uniform Briançon–Skoda property is reduced. -/
theorem HasUniformBrianconSkoda.isReduced (h : HasUniformBrianconSkoda R) : IsReduced R := by
  obtain ⟨b, hb⟩ := h
  have hbot := hb ⊥
  rw [Ideal.bot_pow (Nat.succ_ne_zero b), Ideal.integralClosureIdeal_bot] at hbot
  exact ⟨fun x hx ↦ Ideal.mem_bot.mp (hbot (mem_nilradical.mpr hx))⟩

/-- Every integrally closed principal ideal domain has the uniform Briançon–Skoda property (with
exponent `b = 0`). -/
theorem hasUniformBrianconSkoda_of_isPrincipalIdealRing [IsDomain R] [IsIntegrallyClosed R]
    [IsPrincipalIdealRing R] : HasUniformBrianconSkoda R := by
  refine ⟨0, fun I ↦ ?_⟩
  obtain ⟨a, rfl⟩ := IsPrincipalIdealRing.principal I
  rw [pow_one, (Ideal.isIntegrallyClosedIdeal_span_singleton a).integralClosureIdeal_eq]

/-- Every field has the uniform Briançon–Skoda property. -/
theorem hasUniformBrianconSkoda_of_field (K : Type*) [Field K] : HasUniformBrianconSkoda K :=
  hasUniformBrianconSkoda_of_isPrincipalIdealRing

private lemma map_mem_maximalIdeal {A B : Type*} [CommRing A] [IsLocalRing A] [CommRing B]
    [IsLocalRing B] (f : A →+* B) [IsLocalHom f] {a : A} (ha : a ∈ IsLocalRing.maximalIdeal A) :
    f a ∈ IsLocalRing.maximalIdeal B :=
  IsLocalRing.map_maximalIdeal_le f (Ideal.mem_map_of_mem f ha)

private noncomputable def cotangentMap {A B : Type*} [CommRing A] [IsLocalRing A]
    [CommRing B] [IsLocalRing B] (f : A →+* B) [IsLocalHom f] :
    IsLocalRing.CotangentSpace A →ₛₗ[IsLocalRing.ResidueField.map f]
      IsLocalRing.CotangentSpace B :=
  let liftHom : IsLocalRing.CotangentSpace A →+ IsLocalRing.CotangentSpace B :=
    QuotientAddGroup.lift
      ((IsLocalRing.maximalIdeal A • ⊤ : Submodule A (IsLocalRing.maximalIdeal A)).toAddSubgroup)
      ((IsLocalRing.toCotangentSpace B).toAddMonoidHom.comp
        { toFun := fun x ↦ ⟨f x.1, map_mem_maximalIdeal f x.2⟩
          map_zero' := Subtype.ext (map_zero f)
          map_add' := fun x y ↦ Subtype.ext (map_add f x.1 y.1) })
      (fun x hx ↦ by
        simp only [Submodule.mem_toAddSubgroup, AddMonoidHom.mem_ker, AddMonoidHom.coe_comp,
          AddMonoidHom.coe_mk, ZeroHom.coe_mk, Function.comp_apply, LinearMap.toAddMonoidHom_coe,
          IsLocalRing.toCotangentSpace_apply, Ideal.toCotangent_eq_zero] at hx ⊢
        rw [Submodule.mem_smul_top_iff, Ideal.smul_eq_mul, ← pow_two] at hx
        exact Ideal.pow_right_mono (IsLocalRing.map_maximalIdeal_le f) 2
          (Ideal.map_pow f (IsLocalRing.maximalIdeal A) 2 ▸ Ideal.mem_map_of_mem f hx))
  { toAddHom := liftHom.toAddHom
    map_smul' := fun c v ↦ by
      obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective c
      obtain ⟨x, rfl⟩ := (IsLocalRing.maximalIdeal A).toCotangent_surjective v
      have hl : liftHom (IsLocalRing.residue A r • (IsLocalRing.maximalIdeal A).toCotangent x) =
          IsLocalRing.toCotangentSpace B ⟨f (r * x.1), map_mem_maximalIdeal f (r • x).2⟩ := by
        rw [← IsLocalRing.ResidueField.algebraMap_eq, algebraMap_smul, ← map_smul]; rfl
      have hr : IsLocalRing.ResidueField.map f (IsLocalRing.residue A r) •
            liftHom ((IsLocalRing.maximalIdeal A).toCotangent x) =
          f r • IsLocalRing.toCotangentSpace B ⟨f x.1, map_mem_maximalIdeal f x.2⟩ := by
        change IsLocalRing.ResidueField.map f (IsLocalRing.residue A r) •
          IsLocalRing.toCotangentSpace B ⟨f x.1, map_mem_maximalIdeal f x.2⟩ = _
        rw [IsLocalRing.ResidueField.map_residue]
        exact algebraMap_smul (IsLocalRing.ResidueField B) (f r) _
      have hsub : (⟨f (r * x.1), map_mem_maximalIdeal f (r • x).2⟩ : IsLocalRing.maximalIdeal B) =
          f r • ⟨f x.1, map_mem_maximalIdeal f x.2⟩ := Subtype.ext (map_mul f r x.1)
      change liftHom _ = IsLocalRing.ResidueField.map f _ • liftHom _
      rw [hl, hr, hsub, IsLocalRing.toCotangentSpace_apply, IsLocalRing.toCotangentSpace_apply,
        map_smul] }

private lemma lift_rank_cotangentSpace_eq_of_ringEquiv.{u, v} {A : Type u} {B : Type v}
    [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B] (e : A ≃+* B) :
    Cardinal.lift.{v}
        (Module.rank (IsLocalRing.ResidueField A) (IsLocalRing.CotangentSpace A)) =
      Cardinal.lift.{u}
        (Module.rank (IsLocalRing.ResidueField B) (IsLocalRing.CotangentSpace B)) := by
  have : IsLocalHom e.toRingHom := inferInstanceAs (IsLocalHom (e : A →+* B))
  have : IsLocalHom e.symm.toRingHom := inferInstanceAs (IsLocalHom (e.symm : B →+* A))
  let f := cotangentMap e.toRingHom
  let g := cotangentMap e.symm.toRingHom
  let eAdd : IsLocalRing.CotangentSpace A ≃+ IsLocalRing.CotangentSpace B :=
    { toFun := f, invFun := g, map_add' := f.map_add
      left_inv := fun v ↦ by
        obtain ⟨x, rfl⟩ := (IsLocalRing.maximalIdeal A).toCotangent_surjective v
        change IsLocalRing.toCotangentSpace A ⟨e.symm (e x.1), _⟩ = IsLocalRing.toCotangentSpace A x
        congr 1; ext; simp
      right_inv := fun w ↦ by
        obtain ⟨x, rfl⟩ := (IsLocalRing.maximalIdeal B).toCotangent_surjective w
        change IsLocalRing.toCotangentSpace B ⟨e (e.symm x.1), _⟩ = IsLocalRing.toCotangentSpace B x
        congr 1; ext; simp }
  let σ := IsLocalRing.ResidueField.map e.toRingHom
  have hσ_bij : Function.Bijective σ := ⟨σ.injective, fun y ↦ by
    obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective y
    exact ⟨IsLocalRing.residue A (e.symm b), by simp [σ, IsLocalRing.ResidueField.map_residue]⟩⟩
  exact lift_rank_eq_of_equiv_equiv (R := IsLocalRing.ResidueField A)
    (R' := IsLocalRing.ResidueField B) (M := IsLocalRing.CotangentSpace A)
    (M' := IsLocalRing.CotangentSpace B) σ eAdd hσ_bij (fun c v ↦ f.map_smulₛₗ c v)

private lemma lift_rank_cotangentSpace_le_of_surjective_localHom.{u, v} {A : Type u} {B : Type v}
    [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B]
    (g : A →+* B) [IsLocalHom g] (hg : Function.Surjective g) :
    Cardinal.lift.{u}
        (Module.rank (IsLocalRing.ResidueField B) (IsLocalRing.CotangentSpace B)) ≤
      Cardinal.lift.{v}
        (Module.rank (IsLocalRing.ResidueField A) (IsLocalRing.CotangentSpace A)) := by
  let σ := IsLocalRing.ResidueField.map g
  have hσ_bij : Function.Bijective σ := ⟨σ.injective, fun y ↦ by
    obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective y
    obtain ⟨a, rfl⟩ := hg b
    exact ⟨IsLocalRing.residue A a, IsLocalRing.ResidueField.map_residue g a⟩⟩
  let φ := cotangentMap g
  have hφ_surj : Function.Surjective φ := fun w ↦ by
    obtain ⟨⟨b, hb⟩, rfl⟩ := (IsLocalRing.maximalIdeal B).toCotangent_surjective w
    obtain ⟨a, rfl⟩ := hg b
    have ha : a ∈ IsLocalRing.maximalIdeal A := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hb ⊢; exact fun hu ↦ hb (hu.map g)
    exact ⟨IsLocalRing.toCotangentSpace A ⟨a, ha⟩, rfl⟩
  let instMod : Module (IsLocalRing.ResidueField A) (IsLocalRing.CotangentSpace B) :=
    Module.compHom (IsLocalRing.CotangentSpace B) σ
  let φlin : IsLocalRing.CotangentSpace A →ₗ[IsLocalRing.ResidueField A]
      IsLocalRing.CotangentSpace B :=
    { toFun := φ, map_add' := φ.map_add, map_smul' := fun c v ↦ φ.map_smulₛₗ c v }
  have hrank_eq :
      Module.rank (IsLocalRing.ResidueField A) (IsLocalRing.CotangentSpace B) =
        Module.rank (IsLocalRing.ResidueField B) (IsLocalRing.CotangentSpace B) :=
    rank_eq_of_equiv_equiv (R := IsLocalRing.ResidueField A)
      (R' := IsLocalRing.ResidueField B) (M := IsLocalRing.CotangentSpace B)
      (M₁ := IsLocalRing.CotangentSpace B) σ (AddEquiv.refl _) hσ_bij (fun _ _ ↦ rfl)
  rw [← hrank_eq]
  exact LinearMap.lift_rank_le_of_surjective φlin hφ_surj

private lemma rank_le_natCast_of_lift_le.{u, v} {a : Cardinal.{u}} {b : Cardinal.{v}} {n : ℕ}
    (h : Cardinal.lift.{v} a ≤ Cardinal.lift.{u} b) (hb : b ≤ n) : a ≤ n := by
  have h1 : Cardinal.lift.{v} a ≤ Cardinal.lift.{u} (n : Cardinal.{v}) :=
    h.trans (Cardinal.lift_le.mpr hb)
  rw [Cardinal.lift_natCast, ← Cardinal.lift_natCast.{v, u}] at h1
  exact Cardinal.lift_le.mp h1

/-- Transport of `Ring.HasUniformLocalEmbeddingDim` along a ring equivalence `e : R ≃+* S`. -/
theorem HasUniformLocalEmbeddingDim.of_ringEquiv (e : R ≃+* S)
    (h : HasUniformLocalEmbeddingDim R) : HasUniformLocalEmbeddingDim S := by
  obtain ⟨v, hv⟩ := h
  refine ⟨v, fun q _ ↦ ?_⟩
  let p := q.comap e.toRingHom
  have : p.IsPrime := Ideal.IsPrime.comap e.toRingHom
  exact rank_le_natCast_of_lift_le
    (lift_rank_cotangentSpace_eq_of_ringEquiv (Localization.localRingEquiv p q e rfl)).ge (hv p)

/-- Ring-equivalence invariance of `Ring.HasUniformLocalEmbeddingDim`. -/
theorem hasUniformLocalEmbeddingDim_congr (e : R ≃+* S) :
    HasUniformLocalEmbeddingDim R ↔ HasUniformLocalEmbeddingDim S :=
  ⟨HasUniformLocalEmbeddingDim.of_ringEquiv e, HasUniformLocalEmbeddingDim.of_ringEquiv e.symm⟩

/-- Localization permanence of `Ring.HasUniformLocalEmbeddingDim`. -/
theorem HasUniformLocalEmbeddingDim.of_isLocalization (S : Submonoid R) {A : Type*} [CommRing A]
    [Algebra R A] [IsLocalization S A] (h : HasUniformLocalEmbeddingDim R) :
    HasUniformLocalEmbeddingDim A := by
  obtain ⟨v, hv⟩ := h
  refine ⟨v, fun q hq ↦ ?_⟩
  let p := q.comap (algebraMap R A)
  have : p.IsPrime := Ideal.IsPrime.comap (algebraMap R A)
  let g := Localization.localRingHom p q (algebraMap R A) rfl
  have hS_le : S ≤ p.primeCompl := fun s hs hsp ↦
    hq.ne_top (Ideal.eq_top_of_isUnit_mem q hsp (IsLocalization.map_units A ⟨s, hs⟩))
  have hnot_q : ∀ {a : A} {r : R} {u : S},
      IsLocalization.mk' A r u = a → a ∉ q → r ∈ p.primeCompl :=
    fun {a r u} hru ha hrp ↦ ha <| (hq.mem_or_mem (by
      have hspec := IsLocalization.mk'_spec' A r u
      rw [hru] at hspec; exact hspec.symm ▸ hrp)).resolve_left
      fun huq ↦ hq.ne_top (Ideal.eq_top_of_isUnit_mem q huq (IsLocalization.map_units A u))
  have hg_bij : Function.Bijective g := by
    refine ⟨fun x y hxy ↦ ?_, fun z ↦ ?_⟩
    · obtain ⟨⟨r₁, s₁⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl x
      obtain ⟨⟨r₂, s₂⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl y
      rw [Localization.localRingHom_mk', Localization.localRingHom_mk',
        IsLocalization.mk'_eq_iff_eq', IsLocalization.eq_iff_exists q.primeCompl] at hxy
      obtain ⟨⟨tA, htA⟩, ht⟩ := hxy
      obtain ⟨⟨tR, u⟩, htu⟩ := IsLocalization.mk'_surjective S tA
      dsimp only at htu
      have hmulA : algebraMap R A (tR * ((s₂ : R) * r₁ - (s₁ : R) * r₂)) = 0 := by
        have hsub : tA * (algebraMap R A s₂ * algebraMap R A r₁ -
            algebraMap R A s₁ * algebraMap R A r₂) = 0 := by
          rw [mul_sub, sub_eq_zero]; simpa only [mul_assoc, mul_comm, mul_left_comm] using ht
        simpa only [map_mul, map_sub] using (show algebraMap R A tR * (algebraMap R A s₂ *
          algebraMap R A r₁ - algebraMap R A s₁ * algebraMap R A r₂) = 0 by
            rw [← IsLocalization.mk'_spec' A tR u, htu, mul_assoc, hsub, mul_zero])
      obtain ⟨w, hw⟩ := (IsLocalization.map_eq_zero_iff S A _).mp hmulA
      rw [IsLocalization.mk'_eq_iff_eq', IsLocalization.eq_iff_exists p.primeCompl]
      refine ⟨⟨(w : R) * tR, Submonoid.mul_mem _ (hS_le w.2) (hnot_q htu htA)⟩, ?_⟩
      have hw' : (w : R) * tR * ((s₂ : R) * r₁ - (s₁ : R) * r₂) = 0 := by rwa [mul_assoc]
      rw [mul_sub, sub_eq_zero] at hw'
      simpa only [mul_assoc, mul_comm, mul_left_comm] using hw'
    · obtain ⟨⟨a, t⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl z
      obtain ⟨⟨r₁, u₁⟩, hr₁⟩ := IsLocalization.mk'_surjective S a
      obtain ⟨⟨r₂, u₂⟩, hr₂⟩ := IsLocalization.mk'_surjective S (t : A)
      dsimp only at hr₁ hr₂
      refine ⟨IsLocalization.mk' (Localization.AtPrime p) ((u₂ : R) * r₁)
        ⟨(u₁ : R) * r₂, Submonoid.mul_mem _ (hS_le u₁.2) (hnot_q hr₂ t.2)⟩, ?_⟩
      rw [Localization.localRingHom_mk', IsLocalization.mk'_eq_iff_eq']
      have hAeq : algebraMap R A ((u₂ : R) * r₁) * (t : A) =
          a * algebraMap R A ((u₁ : R) * r₂) := by
        rw [map_mul, map_mul]
        calc algebraMap R A u₂ * algebraMap R A r₁ * (t : A)
            = (algebraMap R A u₂ * (t : A)) * algebraMap R A r₁ := by ring
          _ = algebraMap R A r₂ * (algebraMap R A u₁ * a) := by
            rw [← hr₂, IsLocalization.mk'_spec' A r₂ u₂, ← hr₁, IsLocalization.mk'_spec' A r₁ u₁]
          _ = a * (algebraMap R A u₁ * algebraMap R A r₂) := by ring
      simpa only [map_mul] using congrArg (algebraMap A (Localization.AtPrime q)) hAeq
  exact rank_le_natCast_of_lift_le
    (lift_rank_cotangentSpace_eq_of_ringEquiv (RingEquiv.ofBijective g hg_bij)).ge (hv p)

/-- Permanence of `Ring.HasUniformLocalEmbeddingDim` under surjective ring homomorphisms. -/
theorem HasUniformLocalEmbeddingDim.of_surjective {f : R →+* S}
    (hf : Function.Surjective f) (h : HasUniformLocalEmbeddingDim R) :
    HasUniformLocalEmbeddingDim S := by
  obtain ⟨v, hv⟩ := h
  refine ⟨v, fun q _ ↦ ?_⟩
  let p := q.comap f
  have : p.IsPrime := Ideal.IsPrime.comap f
  let g := Localization.localRingHom p q f rfl
  have : IsLocalHom g := Localization.isLocalHom_localRingHom p q f rfl
  have hg_surj : Function.Surjective g := fun z ↦ by
    obtain ⟨⟨b, t⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl z
    obtain ⟨a, rfl⟩ := hf b
    obtain ⟨s, hs⟩ := hf t.1
    refine ⟨IsLocalization.mk' (Localization.AtPrime p) a
      ⟨s, show s ∈ p.primeCompl from fun hmem ↦ t.2 (hs ▸ hmem)⟩, ?_⟩
    rw [Localization.localRingHom_mk']; congr 1; exact Subtype.ext hs
  exact rank_le_natCast_of_lift_le
    (lift_rank_cotangentSpace_le_of_surjective_localHom g hg_surj) (hv p)

/-- Permanence of `Ring.HasUniformLocalEmbeddingDim` under quotients. -/
theorem HasUniformLocalEmbeddingDim.quotient (I : Ideal R)
    (h : HasUniformLocalEmbeddingDim R) : HasUniformLocalEmbeddingDim (R ⧸ I) :=
  h.of_surjective Ideal.Quotient.mk_surjective

/-- Every commutative Artinian ring has uniformly bounded local embedding dimension (as its prime
spectrum is finite and each localization is Noetherian). -/
theorem hasUniformLocalEmbeddingDim_of_isArtinianRing [IsArtinianRing R] :
    HasUniformLocalEmbeddingDim R := by
  obtain ⟨v, hv⟩ := (Set.finite_range fun P : PrimeSpectrum R ↦
    Module.finrank (IsLocalRing.ResidueField (Localization.AtPrime P.asIdeal))
      (IsLocalRing.CotangentSpace (Localization.AtPrime P.asIdeal))).bddAbove
  refine ⟨v, fun p hp ↦ ?_⟩
  have : IsNoetherianRing (Localization.AtPrime p) :=
    IsLocalization.isNoetherianRing p.primeCompl _ inferInstance
  have : Module.Finite (Localization.AtPrime p)
      (IsLocalRing.maximalIdeal (Localization.AtPrime p)) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  have : Module.Finite (Localization.AtPrime p)
      (IsLocalRing.CotangentSpace (Localization.AtPrime p)) :=
    Module.Finite.of_surjective
      ((IsLocalRing.maximalIdeal (Localization.AtPrime p)).toCotangent.restrictScalars _)
      (IsLocalRing.maximalIdeal (Localization.AtPrime p)).toCotangent_surjective
  have : Module.Finite (IsLocalRing.ResidueField (Localization.AtPrime p))
      (IsLocalRing.CotangentSpace (Localization.AtPrime p)) :=
    Module.Finite.of_restrictScalars_finite (Localization.AtPrime p)
      (IsLocalRing.ResidueField (Localization.AtPrime p)) _
  rw [← Module.finrank_eq_rank]
  exact Nat.cast_le.mpr (hv ⟨⟨p, hp⟩, rfl⟩)

/-- Every field has uniformly bounded local embedding dimension (equal to `0`). -/
theorem hasUniformLocalEmbeddingDim_of_field (K : Type*) [Field K] :
    HasUniformLocalEmbeddingDim K :=
  hasUniformLocalEmbeddingDim_of_isArtinianRing

/-- Every principal ideal ring has uniformly bounded local embedding dimension (at most `1`). -/
theorem hasUniformLocalEmbeddingDim_of_isPrincipalIdealRing [IsPrincipalIdealRing R] :
    HasUniformLocalEmbeddingDim R := by
  refine ⟨1, fun p _ ↦ ?_⟩
  obtain ⟨a, ha⟩ := IsPrincipalIdealRing.principal p
  let A := Localization.AtPrime p
  let x : IsLocalRing.maximalIdeal A := ⟨algebraMap R A a, by
    change algebraMap R A a ∈ IsLocalRing.maximalIdeal (Localization.AtPrime p)
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ (ha ▸ Ideal.subset_span (Set.mem_singleton a))⟩
  have hspan : Submodule.span (IsLocalRing.ResidueField A) {IsLocalRing.toCotangentSpace A x} = ⊤ :=
    eq_top_iff.mpr fun v _ ↦ by
      obtain ⟨y, rfl⟩ := (IsLocalRing.maximalIdeal A).toCotangent_surjective v
      have hle : p.map (algebraMap R A) ≤ Ideal.span {(x : A)} :=
        Ideal.map_le_iff_le_comap.mpr fun r hr ↦ by
          obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton.mp (ha ▸ hr)
          rw [Ideal.mem_comap, map_mul]
          exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
      have hym : (y : A) ∈ p.map (algebraMap R A) := by
        have hy2 : (y : A) ∈ IsLocalRing.maximalIdeal (Localization.AtPrime p) := y.2
        generalize (y : A) = z at hy2 ⊢; rwa [Localization.AtPrime.map_eq_maximalIdeal]
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (hle hym)
      have hyx : y = c • x := Subtype.ext (by rw [SetLike.val_smul, smul_eq_mul, mul_comm, hc])
      rw [hyx, (IsLocalRing.maximalIdeal A).toCotangent.map_smul,
        ← IsLocalRing.toCotangentSpace_apply, ← algebraMap_smul (IsLocalRing.ResidueField A)]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  have hle : Module.rank (IsLocalRing.ResidueField A)
      (Submodule.span (IsLocalRing.ResidueField A) {IsLocalRing.toCotangentSpace A x}) ≤ 1 := by
    simpa only [Cardinal.mk_singleton] using
      rank_span_le (R := IsLocalRing.ResidueField A)
        ({IsLocalRing.toCotangentSpace A x} : Set (IsLocalRing.CotangentSpace A))
  rw [hspan, rank_top] at hle
  simpa only [Nat.cast_one] using hle

end Ring

end UniformClosureProperties

/-! ### Separation and sharpness witnesses -/

section SeparationWitnesses

namespace Ideal

private instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private lemma maximalIdeal_zmod_two_pow {k : ℕ} [NeZero k] :
    IsLocalRing.maximalIdeal (ZMod (2 ^ k)) = Ideal.span {(2 : ZMod (2 ^ k))} := by
  refine le_antisymm (fun x hx ↦ ?_) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
  · have hnc : ¬ Nat.Coprime x.val (2 ^ k) :=
      mt (ZMod.isUnit_iff_coprime x.val (2 ^ k)).mpr (by simpa [ZMod.natCast_zmod_val] using hx)
    have hdvd : 2 ∣ x.val := by
      by_contra hndvd
      exact hnc ((Nat.prime_two.coprime_iff_not_dvd.mpr hndvd).symm.pow_right k)
    obtain ⟨q, hq⟩ := hdvd
    refine Ideal.mem_span_singleton.mpr ⟨q, ?_⟩
    simpa [ZMod.natCast_zmod_val] using congrArg (Nat.cast (R := ZMod (2 ^ k))) hq
  · intro hu
    have hcop : Nat.Coprime 2 (2 ^ k) := (ZMod.isUnit_iff_coprime 2 (2 ^ k)).mp (by simpa using hu)
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp hcop (dvd_pow_self 2 (NeZero.ne k))

/-- Over the Artinian local ring `ZMod (2 ^ 3)` (`ZMod 8`), the zero ideal `⊥` is the unique
minimal reduction of the maximal ideal `(2)`. -/
theorem isMinimalReduction_maximalIdeal_zmod_eight_iff (J : Ideal (ZMod (2 ^ 3))) :
    J.IsMinimalReduction (IsLocalRing.maximalIdeal (ZMod (2 ^ 3))) ↔ J = ⊥ :=
  isMinimalReduction_maximalIdeal_iff_eq_bot_of_isArtinianRing J

private lemma minReductionNumber_maximalIdeal_zmod_two_pow {k : ℕ} (hk : 0 < k) :
    have : NeZero k := ⟨hk.ne'⟩
    (IsLocalRing.maximalIdeal (ZMod (2 ^ k))).minReductionNumber = k - 1 := by
  have : NeZero k := ⟨hk.ne'⟩
  have hpow : ∀ n : ℕ, (IsLocalRing.maximalIdeal (ZMod (2 ^ k))) ^ n = ⊥ ↔ k ≤ n := fun n ↦ by
    rw [maximalIdeal_zmod_two_pow, Ideal.span_singleton_pow, Ideal.span_singleton_eq_bot,
      show (2 : ZMod (2 ^ k)) ^ n = ((2 ^ n : ℕ) : ZMod (2 ^ k)) by norm_cast,
      ZMod.natCast_eq_zero_iff]
    exact Nat.pow_dvd_pow_iff_le_right (by omega : 1 < 2)
  refine le_antisymm ?_ ?_
  · rw [minReductionNumber_maximalIdeal_le_iff_pow_succ_eq_bot, hpow]; omega
  · by_contra! hlt
    have hle := (hpow _).mp <|
      (minReductionNumber_maximalIdeal_le_iff_pow_succ_eq_bot (k - 2)).mp (by omega)
    omega

/-- Over `ZMod (2 ^ 3)` (`ZMod 8`), the minimal reduction number of the maximal ideal equals `2`. -/
theorem minReductionNumber_maximalIdeal_zmod_eight :
    (IsLocalRing.maximalIdeal (ZMod (2 ^ 3))).minReductionNumber = 2 :=
  minReductionNumber_maximalIdeal_zmod_two_pow (by omega : 0 < 3)

/-- Over `ZMod (2 ^ 2)` (`ZMod 4`), the minimal reduction number of the maximal ideal equals `1`. -/
theorem minReductionNumber_maximalIdeal_zmod_four :
    (IsLocalRing.maximalIdeal (ZMod (2 ^ 2))).minReductionNumber = 1 :=
  minReductionNumber_maximalIdeal_zmod_two_pow (by omega : 0 < 2)

/-- Over the Artinian local ring `DualNumber (ZMod (2 ^ 2))`, the minimal reduction number of the
maximal ideal equals `2`. -/
theorem minReductionNumber_maximalIdeal_dualNumber_zmod_four :
    (IsLocalRing.maximalIdeal (DualNumber (ZMod (2 ^ 2)))).minReductionNumber = 2 := by
  have : Finite (DualNumber (ZMod (2 ^ 2))) :=
    inferInstanceAs (Finite (ZMod (2 ^ 2) × ZMod (2 ^ 2)))
  let M := IsLocalRing.maximalIdeal (DualNumber (ZMod (2 ^ 2)))
  have hmul0 : ∀ a ∈ M, ∀ b ∈ M, a.fst * b.fst = 0 := fun a ha b hb ↦ by
    obtain ⟨r₁, hr₁⟩ := Ideal.mem_span_singleton.mp
      (maximalIdeal_zmod_two_pow (k := 2) ▸ TrivSqZeroExt.mem_maximalIdeal_iff.mp ha)
    obtain ⟨r₂, hr₂⟩ := Ideal.mem_span_singleton.mp
      (maximalIdeal_zmod_two_pow (k := 2) ▸ TrivSqZeroExt.mem_maximalIdeal_iff.mp hb)
    have h4 : (2 : ZMod (2 ^ 2)) * 2 = 0 := by decide
    rw [hr₁, hr₂, show 2 * r₁ * (2 * r₂) = (2 * 2) * (r₁ * r₂) by ring, h4, zero_mul]
  refine le_antisymm ?_ ?_
  · rw [minReductionNumber_maximalIdeal_le_iff_pow_succ_eq_bot, eq_bot_iff]
    change M ^ 3 ≤ ⊥
    rw [pow_succ M 2, pow_two M, Ideal.mul_le]
    intro u hu c hc
    have hle : M * M ≤ Submodule.comap (LinearMap.mulRight (DualNumber (ZMod (2 ^ 2))) c) ⊥ :=
      Ideal.mul_le.mpr fun a ha b hb ↦ by
        rw [Submodule.mem_comap, LinearMap.mulRight_apply, Submodule.mem_bot]
        ext
        · simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_zero, hmul0 a ha b hb, zero_mul]
        · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_zero,
            smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
          rw [hmul0 a ha b hb, zero_mul, zero_add]
          linear_combination b.snd * hmul0 a ha c hc + a.snd * hmul0 b hb c hc
    exact hle hu
  · by_contra! hlt
    have hbot : M ^ 2 = ⊥ :=
      (minReductionNumber_maximalIdeal_le_iff_pow_succ_eq_bot 1).mp (Nat.lt_succ_iff.mp hlt)
    have hmem : TrivSqZeroExt.inl (2 : ZMod (2 ^ 2)) *
        (DualNumber.eps : DualNumber (ZMod (2 ^ 2))) ∈ M ^ 2 :=
      pow_two M ▸ Ideal.mul_mem_mul
        (by rw [TrivSqZeroExt.mem_maximalIdeal_iff, TrivSqZeroExt.fst_inl,
            maximalIdeal_zmod_two_pow]; exact Ideal.subset_span (Set.mem_singleton _))
        (by rw [TrivSqZeroExt.mem_maximalIdeal_iff, DualNumber.fst_eps]; exact zero_mem _)
    have hsnd := congrArg TrivSqZeroExt.snd (Ideal.mem_bot.mp (hbot ▸ hmem))
    simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
      DualNumber.fst_eps, DualNumber.snd_eps, smul_eq_mul, mul_one,
      TrivSqZeroExt.snd_zero] at hsnd
    exact absurd hsnd (by decide)

/-- The flat local algebra map `ZMod (2 ^ 2) →+* DualNumber (ZMod (2 ^ 2))` of Artinian local
rings exhibits strict increase of minimal reduction numbers (`1 < 2`). -/
theorem minReductionNumber_maximalIdeal_zmod_four_lt_dualNumber :
    Module.Flat (ZMod (2 ^ 2)) (DualNumber (ZMod (2 ^ 2))) ∧
      IsLocalHom (algebraMap (ZMod (2 ^ 2)) (DualNumber (ZMod (2 ^ 2)))) ∧
      (IsLocalRing.maximalIdeal (ZMod (2 ^ 2))).minReductionNumber <
        (IsLocalRing.maximalIdeal (DualNumber (ZMod (2 ^ 2)))).minReductionNumber := by
  have : Module.Free (ZMod (2 ^ 2)) (DualNumber (ZMod (2 ^ 2))) :=
    inferInstanceAs (Module.Free (ZMod (2 ^ 2)) (ZMod (2 ^ 2) × ZMod (2 ^ 2)))
  refine ⟨inferInstance, inferInstance, ?_⟩
  rw [minReductionNumber_maximalIdeal_zmod_four,
    minReductionNumber_maximalIdeal_dualNumber_zmod_four]
  omega

end Ideal

namespace Ring

/-- The field `ℚ` satisfies `Ring.HasUniformBrianconSkoda`. -/
theorem hasUniformBrianconSkoda_rat : HasUniformBrianconSkoda ℚ :=
  hasUniformBrianconSkoda_of_field ℚ

/-- The principal ideal domain `ℤ` satisfies `Ring.HasUniformBrianconSkoda`. -/
theorem hasUniformBrianconSkoda_int : HasUniformBrianconSkoda ℤ :=
  hasUniformBrianconSkoda_of_isPrincipalIdealRing

/-- The non-reduced Artinian local ring `ZMod 4` fails `Ring.HasUniformBrianconSkoda`. -/
theorem not_hasUniformBrianconSkoda_zmod_four : ¬ HasUniformBrianconSkoda (ZMod 4) := fun h ↦
  absurd (h.isReduced.eq_zero 2 ⟨2, by decide⟩) (by decide)

/-- The field `ℚ` satisfies `Ring.HasUniformLocalEmbeddingDim`. -/
theorem hasUniformLocalEmbeddingDim_rat : HasUniformLocalEmbeddingDim ℚ :=
  hasUniformLocalEmbeddingDim_of_field ℚ

/-- The principal ideal domain `ℤ` satisfies `Ring.HasUniformLocalEmbeddingDim`. -/
theorem hasUniformLocalEmbeddingDim_int : HasUniformLocalEmbeddingDim ℤ :=
  hasUniformLocalEmbeddingDim_of_isPrincipalIdealRing

private lemma rank_cotangentSpace_trivSqZeroExt_rat (ι : Type) :
    Module.rank (IsLocalRing.ResidueField (TrivSqZeroExt ℚ (ι → ℚ)))
      (IsLocalRing.CotangentSpace (TrivSqZeroExt ℚ (ι → ℚ))) = Module.rank ℚ (ι → ℚ) := by
  let A := TrivSqZeroExt ℚ (ι → ℚ)
  let m := IsLocalRing.maximalIdeal A
  have hfst0 : ∀ a ∈ m, a.fst = 0 := fun a ha ↦
    Ideal.mem_bot.mp (IsLocalRing.maximalIdeal_eq_bot (R := ℚ) ▸
      (TrivSqZeroExt.mem_maximalIdeal_iff.mp ha))
  have hm_sq : m ^ 2 = ⊥ := by
    rw [pow_two, eq_bot_iff, Ideal.mul_le]
    intro a ha b hb; rw [Ideal.mem_bot]; ext : 1
    · change a.fst * b.fst = 0; rw [hfst0 a ha, zero_mul]
    · rw [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_zero, hfst0 a ha, hfst0 b hb, zero_smul,
        MulOpposite.op_zero, zero_smul, add_zero]
  let f : (ι → ℚ) →+ IsLocalRing.CotangentSpace A :=
    { toFun := fun v ↦ IsLocalRing.toCotangentSpace A
        ⟨TrivSqZeroExt.inr v, by
          rw [TrivSqZeroExt.mem_maximalIdeal_iff, TrivSqZeroExt.fst_inr]; exact zero_mem _⟩
      map_zero' := by change IsLocalRing.toCotangentSpace A 0 = 0; exact map_zero _
      map_add' := fun u v ↦ by
        rw [← map_add]; congr 1; exact Subtype.ext (TrivSqZeroExt.inr_add ℚ u v) }
  have hf_bij : Function.Bijective f := ⟨fun u v huv ↦ by
    have hmem : (TrivSqZeroExt.inr (u - v) : A) ∈ m ^ 2 :=
      (Ideal.toCotangent_eq_zero m _).mp (by change f (u - v) = 0; rw [map_sub, huv, sub_self])
    rw [hm_sq, Ideal.mem_bot] at hmem
    exact sub_eq_zero.mp (TrivSqZeroExt.inr_injective hmem), fun w ↦ by
    obtain ⟨⟨a, ha⟩, rfl⟩ := m.toCotangent_surjective w
    refine ⟨a.snd, ?_⟩
    change IsLocalRing.toCotangentSpace A ⟨TrivSqZeroExt.inr a.snd, _⟩ =
      IsLocalRing.toCotangentSpace A ⟨a, ha⟩
    congr 1; apply Subtype.ext; ext <;> simp [hfst0 a ha]⟩
  let σ : ℚ →+* IsLocalRing.ResidueField A := (IsLocalRing.residue A).comp (algebraMap ℚ A)
  have hσ_bij : Function.Bijective σ := ⟨σ.injective, fun y ↦ by
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective y
    refine ⟨a.fst, ?_⟩
    change IsLocalRing.residue A (TrivSqZeroExt.inl a.fst) = IsLocalRing.residue A a
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
      TrivSqZeroExt.mem_maximalIdeal_iff, IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]
    exact sub_self a.fst⟩
  have hf_smul : ∀ (c : ℚ) (v : ι → ℚ), f (c • v) = σ c • f v := fun c v ↦ by
    have hc : (⟨TrivSqZeroExt.inr (c • v), by
        rw [TrivSqZeroExt.mem_maximalIdeal_iff, TrivSqZeroExt.fst_inr]; exact zero_mem _⟩ : m) =
        TrivSqZeroExt.inl c • ⟨TrivSqZeroExt.inr v, by
          rw [TrivSqZeroExt.mem_maximalIdeal_iff, TrivSqZeroExt.fst_inr]; exact zero_mem _⟩ :=
      Subtype.ext (by rw [SetLike.val_smul, smul_eq_mul, TrivSqZeroExt.inl_mul_inr])
    change IsLocalRing.toCotangentSpace A _ =
      IsLocalRing.residue A (TrivSqZeroExt.inl c) • IsLocalRing.toCotangentSpace A _
    rw [hc, IsLocalRing.toCotangentSpace_apply, IsLocalRing.toCotangentSpace_apply,
      m.toCotangent.map_smul, ← IsLocalRing.ResidueField.algebraMap_eq, algebraMap_smul]
  exact (rank_eq_of_equiv_equiv (R := ℚ) (R' := IsLocalRing.ResidueField A)
    (M := ι → ℚ) (M₁ := IsLocalRing.CotangentSpace A) σ
    (AddEquiv.ofBijective f hf_bij) hσ_bij hf_smul).symm

/-- The infinite product `∀ n : ℕ, TrivSqZeroExt ℚ (Fin n → ℚ)` fails
`Ring.HasUniformLocalEmbeddingDim`, as the localization at the `n`-th coordinate maximal ideal has
embedding dimension `n`. -/
theorem not_hasUniformLocalEmbeddingDim_pi_trivSqZeroExt :
    ¬ HasUniformLocalEmbeddingDim (∀ n : ℕ, TrivSqZeroExt ℚ (Fin n → ℚ)) := by
  classical
  rintro ⟨v, hv⟩
  let A : ℕ → Type := fun n ↦ TrivSqZeroExt ℚ (Fin n → ℚ)
  let R := ∀ n : ℕ, A n
  let n := v + 1
  let π : R →+* A n := Pi.evalRingHom A n
  let p : Ideal R := (IsLocalRing.maximalIdeal (A n)).comap π
  have : p.IsPrime := Ideal.IsPrime.comap π
  let instAlg : Algebra R (A n) := π.toAlgebra
  have hloc : IsLocalization p.primeCompl (A n) :=
    { map_units := fun s ↦ IsLocalRing.notMem_maximalIdeal.mp s.2
      surj := fun y ↦ ⟨⟨Function.update 0 n y, 1⟩, by
        change y * π 1 = π (Function.update 0 n y)
        rw [map_one, mul_one, Pi.evalRingHom_apply, Function.update_self]⟩
      exists_of_eq := fun {x y} hxy ↦ ⟨⟨Function.update 0 n 1, by
        change π (Function.update 0 n 1) ∉ IsLocalRing.maximalIdeal (A n)
        rw [Pi.evalRingHom_apply, Function.update_self]
        exact IsLocalRing.notMem_maximalIdeal.mpr isUnit_one⟩, by
        funext k
        change Function.update (0 : R) n 1 k * x k = Function.update (0 : R) n 1 k * y k
        by_cases hk : k = n
        · subst hk; rw [Function.update_self, one_mul, one_mul]; exact hxy
        · rw [Function.update_of_ne hk, Pi.zero_apply, zero_mul, zero_mul]⟩ }
  let e : Localization.AtPrime p ≃+* A n :=
    (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p) (A n)).toRingEquiv
  have hdim : Module.rank (IsLocalRing.ResidueField (A n)) (IsLocalRing.CotangentSpace (A n)) ≤ v :=
    rank_le_natCast_of_lift_le (lift_rank_cotangentSpace_eq_of_ringEquiv e).ge (hv p)
  rw [rank_cotangentSpace_trivSqZeroExt_rat (Fin n), rank_fun', Fintype.card_fin] at hdim
  exact absurd (Nat.cast_le.mp hdim) (by omega)

/-- The local ring `TrivSqZeroExt ℚ (ℕ → ℚ)` has infinite-dimensional cotangent space and therefore
fails `Ring.HasUniformLocalEmbeddingDim`. -/
theorem not_hasUniformLocalEmbeddingDim_trivSqZeroExt_nat :
    ¬ HasUniformLocalEmbeddingDim (TrivSqZeroExt ℚ (ℕ → ℚ)) := by
  rintro ⟨v, hv⟩
  let A := TrivSqZeroExt ℚ (ℕ → ℚ)
  let m := IsLocalRing.maximalIdeal A
  let e : Localization.AtPrime m ≃+* A :=
    (IsLocalization.atUnits A m.primeCompl
      (fun x hx ↦ IsLocalRing.notMem_maximalIdeal.mp hx)).symm.toRingEquiv
  have hdim : Module.rank (IsLocalRing.ResidueField A) (IsLocalRing.CotangentSpace A) ≤ v :=
    rank_le_natCast_of_lift_le (lift_rank_cotangentSpace_eq_of_ringEquiv e).ge (hv m)
  rw [rank_cotangentSpace_trivSqZeroExt_rat ℕ] at hdim
  have haleph0 : Cardinal.aleph0 ≤ Module.rank ℚ (ℕ → ℚ) := by
    have h1 : Module.rank ℚ (ℕ →₀ ℚ) ≤ Module.rank ℚ (ℕ → ℚ) :=
      Finsupp.lcoeFun.rank_le_of_injective DFunLike.coe_injective
    simpa only [rank_finsupp_self', Cardinal.mk_nat] using h1
  exact not_lt_of_ge (haleph0.trans hdim) Cardinal.natCast_lt_aleph0

end Ring

end SeparationWitnesses
