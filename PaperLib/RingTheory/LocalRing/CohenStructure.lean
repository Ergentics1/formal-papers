/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.ZMod.LocalRing
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology

import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.AdicCompletion.Topology
import PaperLib.RingTheory.KrullDimension.DimensionDrop
import PaperLib.RingTheory.RegularLocalRing.PowerSeries
import TauCeti.RingTheory.KrullDimension.Integral
import TauCeti.RingTheory.LocalRing.CoefficientField
import TauCeti.RingTheory.MvPowerSeries.Evaluation
import TauCeti.RingTheory.PowerSeries.AdicComplete

/-!
# Cohen Structure Theorem for Equicharacteristic Complete Local Rings

This module formalizes equicharacteristic local rings, Zariski closedness of ideals in
Noetherian local rings for the maximal-ideal adic topology, and the classical structural results of
the Cohen structure theorem for complete Noetherian equicharacteristic local rings, all proved
unconditionally under standard Lean axioms.

## Main definitions

* `IsLocalRing.IsEquicharacteristic`: a local ring `R` is equicharacteristic when
  `ringChar R = ringChar (ResidueField R)`.

## Main results

* `IsLocalRing.isEquicharacteristic_def`,
  `IsLocalRing.isEquicharacteristic_iff_exists_field_ringHom`,
  `IsLocalRing.isEquicharacteristic_iff_exists_isField_subring`,
  `IsLocalRing.isEquicharacteristic_of_field`: unfolding lemma and field-homomorphism /
  field-subring characterizations of equicharacteristic local rings.
* `IsLocalRing.isClosed_ideal_of_isAdic`: every ideal of a Noetherian local ring is closed in the
  maximal-ideal adic topology.
* `IsLocalRing.exists_residueFieldSection_of_isEquicharacteristic`,
  `IsLocalRing.exists_coefficientField_subring_of_isEquicharacteristic`: existence of a coefficient
  field for every complete equicharacteristic local ring.
* `IsLocalRing.exists_quotient_mvPowerSeries_algEquiv_of_section`,
  `IsLocalRing.exists_section_and_quotient_mvPowerSeries_algEquiv_of_isEquicharacteristic`:
  presentation of a complete Noetherian equicharacteristic local ring as a quotient of formal power
  series in embedding-dimension many variables.
* `IsLocalRing.exists_finite_mvPowerSeries_subalgebra_of_section`: Cohen–Noether normalization
  expressing a complete Noetherian local ring with a coefficient field as a finite module over a
  regular power-series subalgebra `k⟦X₁, …, X_d⟧` with `d = dim R`.
* `IsRegularLocalRing.nonempty_mvPowerSeries_algEquiv_of_section`: isomorphism of a complete
  regular local ring with a coefficient field to `k⟦X₁, …, X_d⟧`.
* `IsLocalRing.cohen_structure_equicharacteristic`: bundled statement combining all parts,
  together with positive witnesses for `PowerSeries ℚ` and `MvPowerSeries (Fin 2) (ZMod 3)` and the
  mixed-characteristic negative witness `ZMod 4`.

## References

* I. S. Cohen, *On the structure and ideal theory of complete local rings*, Trans. Amer. Math.
  Soc. 59 (1946), 54–106, doi:10.1090/S0002-9947-1946-0016094-3.
* H. Matsumura, *Commutative Ring Theory*, Cambridge University Press, Cambridge, 1987, §§8, 28–29,
  doi:10.1017/CBO9781139171762, ISBN 978-0-521-36764-6.
* D. Eisenbud, *Commutative Algebra*, Graduate Texts in Mathematics 150, Springer, New York, 1995,
  §7.4, doi:10.1007/978-1-4612-5350-1, ISBN 978-0-387-94268-1.
* N. Bourbaki, *Algèbre Commutative*, Ch. IX, §4, no. 3, Théorème 2.
* O. Zariski and P. Samuel, *Commutative Algebra*, Vol. II, Ch. VIII, §§4, 12.

## Tags

local ring, complete local ring, equicharacteristic, coefficient field, Cohen structure theorem,
regular local ring, formal power series
-/

public section

universe u

namespace IsLocalRing

/-! ### 1. Equicharacteristic local rings -/

section Equicharacteristic

/-- A local ring `R` is **equicharacteristic** if it has the same characteristic as its residue
field, i.e., `ringChar R = ringChar (ResidueField R)`. -/
@[expose]
def IsEquicharacteristic (R : Type u) [CommRing R] [IsLocalRing R] : Prop :=
  ringChar R = ringChar (ResidueField R)

/-- Unfolding lemma for `IsLocalRing.IsEquicharacteristic`. -/
theorem isEquicharacteristic_def (R : Type u) [CommRing R] [IsLocalRing R] :
    IsEquicharacteristic R = (ringChar R = ringChar (ResidueField R)) :=
  rfl

private lemma isEquicharacteristic_of_field_ringHom {k : Type*} [Field k]
    {R : Type u} [CommRing R] [IsLocalRing R] (f : k →+* R) :
    IsEquicharacteristic R := by
  have hR : CharP R (ringChar k) :=
    (RingHom.charP_iff_charP f (ringChar k)).mp (ringChar.charP k)
  have hres : CharP (ResidueField R) (ringChar k) :=
    (RingHom.charP_iff_charP ((residue R).comp f) (ringChar k)).mp (ringChar.charP k)
  rw [isEquicharacteristic_def,
    ringChar.eq (R := R) (ringChar k), ringChar.eq (R := ResidueField R) (ringChar k)]

private lemma isField_range {k : Type*} [Field k] {R : Type u} [CommRing R] [Nontrivial R]
    (f : k →+* R) : IsField f.range :=
  (RingEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h ↦ f.injective (congrArg Subtype.val h),
      f.rangeRestrict_surjective⟩).symm.toMulEquiv.isField (Field.toIsField k)

/-- Characterization of equicharacteristic local rings via the existence of a ring homomorphism
from a field (in `Type`). -/
theorem isEquicharacteristic_iff_exists_field_ringHom (R : Type u) [CommRing R] [IsLocalRing R] :
    IsEquicharacteristic R ↔ ∃ (k : Type) (_ : Field k), Nonempty (k →+* R) := by
  constructor
  · intro heq
    rw [isEquicharacteristic_def] at heq
    rcases CharP.exists' (ResidueField R) with h0 | ⟨p, hp, hchar⟩
    · have hunits : ∀ n : ℕ, n ≠ 0 → IsUnit (n : R) := by
        intro n hn
        rw [← residue_ne_zero_iff_isUnit, map_natCast]
        exact Nat.cast_ne_zero.mpr hn
      have hunitsInt : ∀ y : nonZeroDivisors ℤ, IsUnit (Int.castRingHom R y) := by
        rintro ⟨z, hz⟩
        have hnz : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hz)
        change IsUnit (z : R)
        rcases Int.natAbs_eq z with h | h <;> rw [h]
        · simpa using hunits z.natAbs hnz
        · simpa using (hunits z.natAbs hnz).neg
      exact ⟨ℚ, inferInstance,
        ⟨IsLocalization.lift (M := nonZeroDivisors ℤ) (S := ℚ) hunitsInt⟩⟩
    · have hres : ringChar (ResidueField R) = p := ringChar.eq (R := ResidueField R) p
      have hR : CharP R p := ringChar.of_eq (heq.trans hres)
      exact ⟨ZMod p, inferInstance, ⟨ZMod.castHom dvd_rfl R⟩⟩
  · rintro ⟨k, _, ⟨f⟩⟩
    exact isEquicharacteristic_of_field_ringHom f

/-- A local ring is equicharacteristic if and only if it contains a subring that is a field. -/
theorem isEquicharacteristic_iff_exists_isField_subring (R : Type u) [CommRing R] [IsLocalRing R] :
    IsEquicharacteristic R ↔ ∃ S : Subring R, IsField S := by
  constructor
  · intro heq
    obtain ⟨k, _, ⟨f⟩⟩ := (isEquicharacteristic_iff_exists_field_ringHom R).mp heq
    exact ⟨f.range, isField_range f⟩
  · rintro ⟨S, hS⟩
    let _ : Field S := hS.toField
    exact isEquicharacteristic_of_field_ringHom S.subtype

/-- Every field is an equicharacteristic local ring. -/
theorem isEquicharacteristic_of_field (k : Type u) [Field k] : IsEquicharacteristic k :=
  isEquicharacteristic_of_field_ringHom (RingHom.id k)

end Equicharacteristic

/-! ### 2. Zariski closedness of ideals in Noetherian local rings -/

section ZariskiClosedness

/-- **Zariski closedness of ideals in a Noetherian local ring.** Every ideal `J` of a Noetherian
local ring `R` is closed for the maximal-ideal adic topology. -/
theorem isClosed_ideal_of_isAdic {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [TopologicalSpace R] (hI : IsAdic (maximalIdeal R)) (J : Ideal R) :
    IsClosed (J : Set R) := by
  by_cases hJ : J = ⊤
  · subst hJ
    simp
  · have : Nontrivial (R ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ
    have : IsLocalRing (R ⧸ J) := IsLocalRing.of_surjective' (Ideal.Quotient.mk J)
      Ideal.Quotient.mk_surjective
    have hmax_ne_top : maximalIdeal (R ⧸ J) ≠ ⊤ := Ideal.IsMaximal.ne_top inferInstance
    have : IsLocalHom (Ideal.Quotient.mk J) :=
      IsLocalHom.of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
    have hmap_le : (maximalIdeal R).map (Ideal.Quotient.mk J) ≤ maximalIdeal (R ⧸ J) :=
      map_maximalIdeal_le (Ideal.Quotient.mk J)
    rw [← closure_subset_iff_isClosed]
    intro x hx
    rw [mem_closure_iff_nhds_basis (hI.hasBasis_nhds x)] at hx
    have hmk_mem : Ideal.Quotient.mk J x ∈ ⨅ n : ℕ, maximalIdeal (R ⧸ J) ^ n := by
      rw [Ideal.mem_iInf]
      intro n
      obtain ⟨y, hyJ_set, hy_nhds⟩ := hx n trivial
      rw [Set.mem_image] at hy_nhds
      obtain ⟨z, hz, rfl⟩ := hy_nhds
      have hdiff : Ideal.Quotient.mk J x = Ideal.Quotient.mk J (-z) := by
        rw [Ideal.Quotient.eq, sub_neg_eq_add]
        exact hyJ_set
      rw [hdiff]
      have hneg : -z ∈ maximalIdeal R ^ n := neg_mem hz
      have hpow : (maximalIdeal R ^ n).map (Ideal.Quotient.mk J) ≤ maximalIdeal (R ⧸ J) ^ n := by
        rw [Ideal.map_pow]
        exact Ideal.pow_right_mono hmap_le n
      exact hpow (Ideal.mem_map_of_mem _ hneg)
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal (R ⧸ J)) hmax_ne_top, Ideal.mem_bot,
      Ideal.Quotient.eq_zero_iff_mem] at hmk_mem
    exact hmk_mem

end ZariskiClosedness

/-! ### 3. Cohen structure theorem for equicharacteristic complete local rings -/

section CohenStructure

/-- **Cohen structure theorem (Part 1: existence of a coefficient field).** Every complete
equicharacteristic local ring admits a ring homomorphism section `s : ResidueField R →+* R` of the
residue map `residue R : R →+* ResidueField R`. -/
theorem exists_residueFieldSection_of_isEquicharacteristic {R : Type u} [CommRing R]
    [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R] (heq : IsEquicharacteristic R) :
    ∃ s : ResidueField R →+* R, ∀ a, residue R (s a) = a := by
  obtain ⟨k, _, ⟨f⟩⟩ := (isEquicharacteristic_iff_exists_field_ringHom R).mp heq
  let _ : Algebra k R := f.toAlgebra
  exact TauCeti.exists_residueFieldSection k R

/-- **Cohen structure theorem (Part 1, subring form).** Every complete equicharacteristic local
ring contains a subring `S` that is a field and maps bijectively onto `ResidueField R` under
`residue R`. -/
theorem exists_coefficientField_subring_of_isEquicharacteristic {R : Type u} [CommRing R]
    [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R] (heq : IsEquicharacteristic R) :
    ∃ S : Subring R, IsField S ∧ Function.Bijective ((residue R).comp S.subtype) := by
  obtain ⟨s, hs⟩ := exists_residueFieldSection_of_isEquicharacteristic heq
  refine ⟨s.range, isField_range s, ?_, ?_⟩
  · rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩ hxy
    simp only [RingHom.coe_comp, Function.comp_apply, Subring.coe_subtype, hs] at hxy
    subst hxy
    rfl
  · intro a
    exact ⟨⟨s a, a, rfl⟩, hs a⟩

private lemma exists_surjective_mvPowerSeries_algHom_of_section_aux {R : Type u} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    [Algebra (ResidueField R) R] (hs : ∀ a, residue R (algebraMap (ResidueField R) R a) = a) :
    ∃ φ : MvPowerSeries (Fin (Module.finrank (ResidueField R) (CotangentSpace R)))
        (ResidueField R) →ₐ[ResidueField R] R, Function.Surjective φ := by
  have hfg : (maximalIdeal R).FG := (maximalIdeal R).fg_of_isNoetherianRing
  have hrank : (maximalIdeal R).spanFinrank =
      Module.finrank (ResidueField R) (CotangentSpace R) :=
    spanFinrank_maximalIdeal_eq_finrank_cotangentSpace R
  obtain ⟨x, hx⟩ :=
    (Submodule.FG.spanFinrank_le_iff_exists_fin_generating_family hfg _).mp hrank.le
  have hsurj : Function.Surjective
      ((Ideal.Quotient.mk (maximalIdeal R)).comp (algebraMap (ResidueField R) R)) :=
    fun a ↦ ⟨a, hs a⟩
  obtain ⟨φ₀, hφ₀_surj, hφ₀_C, _⟩ :=
    MvPowerSeries.exists_surjective_ringHom_of_isAdicComplete (algebraMap (ResidueField R) R)
      hsurj x hx
  let φ : MvPowerSeries (Fin (Module.finrank (ResidueField R) (CotangentSpace R)))
      (ResidueField R) →ₐ[ResidueField R] R :=
    { φ₀ with
      commutes' := fun a ↦ by
        change φ₀ (MvPowerSeries.C a) = algebraMap (ResidueField R) R a
        exact RingHom.congr_fun hφ₀_C a }
  exact ⟨φ, hφ₀_surj⟩

/-- **Cohen structure theorem (Parts 2 & 3: quotient of a power series ring in embedding-dimension
many variables).** Let `R` be a complete Noetherian local ring equipped with a coefficient field
`ResidueField R →+* R` (given as an `Algebra (ResidueField R) R` splitting `residue R`). Then
`R` is isomorphic as a `ResidueField R`-algebra to a quotient of
`MvPowerSeries (Fin m) (ResidueField R)`, where `m = finrank (CotangentSpace R)`. -/
theorem exists_quotient_mvPowerSeries_algEquiv_of_section {R : Type u} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    [Algebra (ResidueField R) R] (hs : ∀ a, residue R (algebraMap (ResidueField R) R a) = a) :
    ∃ I : Ideal (MvPowerSeries (Fin (Module.finrank (ResidueField R) (CotangentSpace R)))
        (ResidueField R)),
      Nonempty ((MvPowerSeries (Fin (Module.finrank (ResidueField R) (CotangentSpace R)))
        (ResidueField R) ⧸ I) ≃ₐ[ResidueField R] R) := by
  obtain ⟨φ, hφ⟩ := exists_surjective_mvPowerSeries_algHom_of_section_aux hs
  exact ⟨RingHom.ker φ.toRingHom, ⟨Ideal.quotientKerAlgEquivOfSurjective hφ⟩⟩

/-- **Cohen structure theorem (Parts 1–3, existential form).** Every complete Noetherian
equicharacteristic local ring admits a coefficient field `s : ResidueField R →+* R` making `R`
isomorphic as a `ResidueField R`-algebra to a quotient of
`MvPowerSeries (Fin m) (ResidueField R)` with `m = finrank (CotangentSpace R)`. -/
theorem exists_section_and_quotient_mvPowerSeries_algEquiv_of_isEquicharacteristic
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] (heq : IsEquicharacteristic R) :
    ∃ s : ResidueField R →+* R, (∀ a, residue R (s a) = a) ∧
      let _ : Algebra (ResidueField R) R := s.toAlgebra
      ∃ I : Ideal (MvPowerSeries (Fin (Module.finrank (ResidueField R) (CotangentSpace R)))
          (ResidueField R)),
        Nonempty ((MvPowerSeries (Fin (Module.finrank (ResidueField R) (CotangentSpace R)))
          (ResidueField R) ⧸ I) ≃ₐ[ResidueField R] R) := by
  obtain ⟨s, hs⟩ := exists_residueFieldSection_of_isEquicharacteristic heq
  let _ : Algebra (ResidueField R) R := s.toAlgebra
  exact ⟨s, hs, exists_quotient_mvPowerSeries_algEquiv_of_section hs⟩

/-! #### Private helpers for Cohen–Noether normalization (Part 4) and regularity (Part 5) -/

/-- If `M` is a finitely generated `R`-module annihilated by `maximalIdeal R` and `R` has a
coefficient field `k = ResidueField R`, then `M` is finite over `k`. -/
private lemma module_finite_residueField_of_annihilated {R : Type u} [CommRing R] [IsLocalRing R]
    [Algebra (ResidueField R) R] (hs : ∀ a, residue R (algebraMap (ResidueField R) R a) = a)
    {M : Type u} [AddCommGroup M] [Module R M] [Module (ResidueField R) M]
    [IsScalarTower (ResidueField R) R M] [Module.Finite R M]
    (hann : ∀ r ∈ maximalIdeal R, ∀ m : M, r • m = 0) :
    Module.Finite (ResidueField R) M := by
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := R) (M := M)
  refine (Module.finite_def (R := ResidueField R) (M := M)).mpr ⟨S, ?_⟩
  rw [eq_top_iff]
  intro m _
  have hm : m ∈ Submodule.span R (S : Set M) := by rw [hS]; trivial
  refine Submodule.span_induction ?_ (zero_mem _) (fun _ _ _ _ hx hy ↦ add_mem hx hy) ?_ hm
  · intro x hx
    exact Submodule.subset_span hx
  · intro r x _ hx
    have hsub : r - algebraMap (ResidueField R) R (residue R r) ∈ maximalIdeal R := by
      rw [← residue_eq_zero_iff, map_sub, hs, sub_self]
    have hzero : (r - algebraMap (ResidueField R) R (residue R r)) • x = 0 :=
      hann _ hsub x
    rw [sub_smul, sub_eq_zero] at hzero
    rw [hzero, algebraMap_smul]
    exact Submodule.smul_mem _ (residue R r) hx

/-- For every `n : ℕ`, `R ⧸ maximalIdeal R ^ n` is finite-dimensional over a coefficient field. -/
private lemma module_finite_residueField_quotient_maximalIdeal_pow {R : Type u} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] [Algebra (ResidueField R) R]
    (hs : ∀ a, residue R (algebraMap (ResidueField R) R a) = a) :
    ∀ n : ℕ, Module.Finite (ResidueField R) (R ⧸ maximalIdeal R ^ n)
  | 0 => by
    have : Subsingleton (R ⧸ maximalIdeal R ^ 0) := by
      rw [pow_zero, Ideal.one_eq_top]
      infer_instance
    infer_instance
  | n + 1 => by
    have hprev : Module.Finite (ResidueField R) (R ⧸ maximalIdeal R ^ n) :=
      module_finite_residueField_quotient_maximalIdeal_pow hs n
    let f : (R ⧸ maximalIdeal R ^ (n + 1)) →ₗ[ResidueField R] (R ⧸ maximalIdeal R ^ n) :=
      (Ideal.Quotient.factorₐ (ResidueField R)
        (Ideal.pow_le_pow_right (Nat.le_succ n))).toLinearMap
    let K : Submodule (ResidueField R) (R ⧸ maximalIdeal R ^ (n + 1)) := LinearMap.ker f
    -- Show `K` is finite over `ResidueField R` via the surjection `maximalIdeal R ^ n → K`.
    let g : (maximalIdeal R ^ n : Ideal R) →ₗ[R] (R ⧸ maximalIdeal R ^ (n + 1)) :=
      (Submodule.mkQ (maximalIdeal R ^ (n + 1))).comp (maximalIdeal R ^ n).subtype
    have hK_eq : (K : Set (R ⧸ maximalIdeal R ^ (n + 1))) = (LinearMap.range g : Set _) := by
      ext y
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
      simp only [K, f, g, SetLike.mem_coe, LinearMap.mem_ker, AlgHom.toLinearMap_apply,
        Ideal.Quotient.factorₐ_apply_mk, Ideal.Quotient.eq_zero_iff_mem, LinearMap.mem_range,
        LinearMap.comp_apply, Submodule.coe_subtype, Submodule.mkQ_apply]
      constructor
      · intro hr
        exact ⟨⟨r, hr⟩, rfl⟩
      · rintro ⟨⟨a, ha⟩, heq⟩
        have hdiff : a - r ∈ maximalIdeal R ^ (n + 1) :=
          Ideal.Quotient.eq.mp heq
        have hsub : a - r ∈ maximalIdeal R ^ n :=
          Ideal.pow_le_pow_right (Nat.le_succ n) hdiff
        have : r = a - (a - r) := by ring
        rw [this]
        exact sub_mem ha hsub
    have hfg_pow : Module.Finite R (maximalIdeal R ^ n : Ideal R) :=
      Module.Finite.iff_fg.mpr ((maximalIdeal R ^ n).fg_of_isNoetherianRing)
    have hfin_range_R : Module.Finite R (LinearMap.range g) := Module.Finite.range g
    have hann : ∀ r ∈ maximalIdeal R, ∀ x : LinearMap.range g, r • x = 0 := by
      intro r hr ⟨y, ⟨a, ha⟩, hy⟩
      apply Subtype.ext
      change r • y = 0
      rw [← hy]
      change r • Submodule.Quotient.mk a = 0
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul]
      change Ideal.Quotient.mk (maximalIdeal R ^ (n + 1)) (r * a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, pow_succ']
      exact Ideal.mul_mem_mul hr ha
    have hfin_range_k : Module.Finite (ResidueField R) (LinearMap.range g) :=
      module_finite_residueField_of_annihilated hs hann
    have heq_sub : K = (LinearMap.range g).restrictScalars (ResidueField R) :=
      SetLike.coe_injective hK_eq
    have hfin_K : Module.Finite (ResidueField R) K := by
      rw [heq_sub]
      exact hfin_range_k
    have hsurj : Function.Surjective f :=
      Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (Nat.le_succ n))
    have hfin_quot : Module.Finite (ResidueField R) ((R ⧸ maximalIdeal R ^ (n + 1)) ⧸ K) :=
      Module.Finite.equiv (LinearMap.quotKerEquivOfSurjective f hsurj).symm
    exact Module.Finite.of_submodule_quotient K

/-- A finite `Fin t → A` power of an `I`-precomplete ring `A` is `I`-precomplete. -/
private lemma isPrecomplete_fin_pi {A : Type u} [CommRing A] (I : Ideal A) (t : ℕ)
    [IsPrecomplete I A] : IsPrecomplete I (Fin t → A) := by
  refine ⟨fun f hf ↦ ?_⟩
  have hcoord : ∀ j : Fin t, ∃ L : A, ∀ n, f n j ≡ L [SMOD (I ^ n • ⊤ : Submodule A A)] := by
    intro j
    refine IsPrecomplete.prec (I := I) (M := A) inferInstance (f := fun n ↦ f n j) ?_
    intro m n hmn
    have hmn' := hf hmn
    rw [SModEq.sub_mem] at hmn' ⊢
    have hle : (I ^ m • ⊤ : Submodule A (Fin t → A)) ≤ Submodule.pi Set.univ
        (fun _ : Fin t ↦ (I ^ m • ⊤ : Submodule A A)) := by
      rw [Submodule.smul_le]
      intro a ha g _ k _
      exact Submodule.smul_mem_smul ha trivial
    exact hle hmn' j trivial
  choose L hL using hcoord
  refine ⟨L, fun n ↦ ?_⟩
  rw [SModEq.sub_mem]
  have hsum : (f n - L) = ∑ j : Fin t, (f n j - L j) • Pi.single j (1 : A) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hsum]
  refine sum_mem fun j _ ↦ ?_
  have hj := hL j n
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hj
  exact Submodule.smul_mem_smul hj trivial

/-- If `A` is an integral domain of finite Krull dimension `d` and `ψ : A →+* R` makes `R` a
finite `A`-module with `ringKrullDim R = d`, then `ψ` is injective. -/
private lemma injective_of_finite_of_ringKrullDim_eq {A R : Type u} [CommRing A] [IsDomain A]
    [CommRing R] [Algebra A R] [Module.Finite A R] {d : ℕ}
    (hA : ringKrullDim A = d) (hR : ringKrullDim R = d) :
    Function.Injective (algebraMap A R) := by
  let J : Ideal A := RingHom.ker (algebraMap A R)
  rw [RingHom.injective_iff_ker_eq_bot]
  by_contra hJ
  let φ : A ⧸ J →+* R := Ideal.Quotient.lift J (algebraMap A R) (fun _ h ↦ h)
  have hφ_inj : Function.Injective φ :=
    RingHom.lift_injective_of_ker_le_ideal J (fun _ h ↦ h) le_rfl
  let _ : Algebra (A ⧸ J) R := φ.toAlgebra
  have htower : IsScalarTower A (A ⧸ J) R :=
    IsScalarTower.of_algebraMap_eq' (by ext a; rfl)
  have hfin : Module.Finite (A ⧸ J) R := Module.Finite.of_restrictScalars_finite A (A ⧸ J) R
  have hint : Algebra.IsIntegral (A ⧸ J) R := Algebra.IsIntegral.of_finite (A ⧸ J) R
  have hfaith : FaithfulSMul (A ⧸ J) R := (faithfulSMul_iff_algebraMap_injective _ _).mpr hφ_inj
  have hdim_eq : ringKrullDim (A ⧸ J) = ringKrullDim R :=
    (TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul (R := A ⧸ J) (S := R)).symm
  have hlt : (⊥ : Ideal A) < J := bot_lt_iff_ne_bot.mpr hJ
  have hbot_prime : (⊥ : Ideal A).IsPrime := inferInstance
  have hdrop : ringKrullDim (A ⧸ J) + 1 ≤ ringKrullDim (A ⧸ (⊥ : Ideal A)) :=
    TauCeti.ringKrullDim_quotient_add_one_le_of_lt hlt
  have hbot_dim : ringKrullDim (A ⧸ (⊥ : Ideal A)) = ringKrullDim A :=
    ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot A)
  rw [hdim_eq, hR, hbot_dim, hA] at hdrop
  have hle : (d + 1 : ℕ) ≤ (d : ℕ) := by
    exact_mod_cast hdrop
  omega

/-- **Cohen structure theorem (Part 4: Cohen–Noether normalization).** Let `R` be a complete
Noetherian local ring of Krull dimension `d` equipped with a coefficient field
`ResidueField R →+* R` (given as an `Algebra (ResidueField R) R` splitting `residue R`). Then
there exists a `ResidueField R`-subalgebra `K₀` of `R` isomorphic to
`MvPowerSeries (Fin d) (ResidueField R)` over which `R` is a finitely generated module. -/
theorem exists_finite_mvPowerSeries_subalgebra_of_section {R : Type u} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    [Algebra (ResidueField R) R] (hs : ∀ a, residue R (algebraMap (ResidueField R) R a) = a)
    {d : ℕ} (hd : ringKrullDim R = d) :
    ∃ K₀ : Subalgebra (ResidueField R) R,
      Nonempty (MvPowerSeries (Fin d) (ResidueField R) ≃ₐ[ResidueField R] K₀) ∧
        Module.Finite K₀ R := by
  -- Step 1: Extract a system of parameters `x : Fin d → R` of length `d`.
  obtain ⟨rs, hlen, hrs, _⟩ := exists_isListSystemOfParameters_of_ringKrullDim_eq hd
  let x : Fin d → R := fun i ↦ rs.get (i.cast hlen.symm)
  have hx_mem : ∀ i : Fin d, x i ∈ maximalIdeal R := fun i ↦
    hrs.mem_maximalIdeal (List.get_mem _ _)
  let q : Ideal R := Ideal.span (Set.range x)
  have hq_eq : q = Ideal.ofList rs := by
    have hrange : Set.range x = {r : R | r ∈ rs} := by
      ext r
      simp only [Set.mem_range, Set.mem_ofPred_eq, x]
      constructor
      · rintro ⟨i, rfl⟩
        exact List.get_mem _ _
      · intro hr
        obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hr
        exact ⟨j.cast hlen, by simp⟩
    rw [show q = Ideal.span (Set.range x) from rfl, hrange, Ideal.ofList]
  have hq_prim : IsMaximalPrimary q := by
    rw [hq_eq]
    exact hrs.isMaximalPrimary_ofList
  obtain ⟨N, hN_le⟩ := (isMaximalPrimary_iff_exists_maximalIdeal_pow_le hq_prim.ne_top).mp hq_prim
  -- Step 2: `R ⧸ q` is finite-dimensional over `ResidueField R`.
  have hfin_pow : Module.Finite (ResidueField R) (R ⧸ maximalIdeal R ^ N) :=
    module_finite_residueField_quotient_maximalIdeal_pow hs N
  have hfin_q : Module.Finite (ResidueField R) (R ⧸ q) :=
    Module.Finite.of_surjective
      (Ideal.Quotient.factorₐ (ResidueField R) hN_le).toLinearMap
      (Ideal.Quotient.factor_surjective hN_le)
  -- Step 3: Pick a finite `ResidueField R`-spanning family `e : Fin t → R` modulo `q`.
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := ResidueField R) (M := R ⧸ q)
  let t : ℕ := S.card
  let e_quot : Fin t ≃ S :=
    ((Fintype.equivFin S).trans (Equiv.cast (congrArg Fin (Fintype.card_coe S)))).symm
  have hlift : ∀ j : Fin t, ∃ r : R, Ideal.Quotient.mk q r = (e_quot j : R ⧸ q) :=
    fun j ↦ Ideal.Quotient.mk_surjective (e_quot j : R ⧸ q)
  choose e he using hlift
  -- Step 4: Construct the continuous `ResidueField R`-algebra homomorphism
  -- `ψ : MvPowerSeries (Fin d) (ResidueField R) →ₐ[ResidueField R] R` sending `X i ↦ x i`.
  let A := MvPowerSeries (Fin d) (ResidueField R)
  let _ : WithIdeal R := ⟨maximalIdeal R⟩
  let _ : UniformSpace (ResidueField R) := ⊥
  have hI : IsAdic (maximalIdeal R) := rfl
  obtain ⟨_, _⟩ := hI.isAdicComplete_iff.mp ‹IsAdicComplete (maximalIdeal R) R›
  have : IsTopologicalRing R := hI ▸ (maximalIdeal R).nonarchimedean.toIsTopologicalRing
  have : IsLinearTopology R R := hI.isLinearTopology
  have hcont : Continuous (algebraMap (ResidueField R) R) := continuous_of_discreteTopology
  have hax : MvPowerSeries.HasEval x := MvPowerSeries.hasEval_of_mem hI hx_mem
  let ψ : A →ₐ[ResidueField R] R :=
    { MvPowerSeries.eval₂Hom hcont hax with
      commutes' := fun a ↦ by
        change MvPowerSeries.eval₂Hom hcont hax (MvPowerSeries.C a) =
          algebraMap (ResidueField R) R a
        rw [MvPowerSeries.coe_eval₂Hom, MvPowerSeries.eval₂_C] }
  have hψX : ∀ i : Fin d, ψ (MvPowerSeries.X i) = x i := fun i ↦ by
    change MvPowerSeries.eval₂Hom hcont hax (MvPowerSeries.X i) = x i
    rw [MvPowerSeries.coe_eval₂Hom, MvPowerSeries.eval₂_X]
  -- Step 5: Show `R` is a finite `A`-module via `surjective_of_mkQ_comp_surjective`.
  let _ : Algebra A R := ψ.toRingHom.toAlgebra
  have hA_comp : IsAdicComplete (maximalIdeal A) A := MvPowerSeries.isAdicComplete_maximalIdeal
  have hA_prec : IsPrecomplete (maximalIdeal A) (Fin t → A) :=
    isPrecomplete_fin_pi (maximalIdeal A) t
  have hmap_q : (maximalIdeal A).map (algebraMap A R) = q := by
    rw [MvPowerSeries.maximalIdeal_eq_span_range_X, Ideal.map_span, ← Set.range_comp]
    have hcomp : ((algebraMap A R) ∘ MvPowerSeries.X) = x := funext hψX
    rw [hcomp]
  have hq_le_max : q ≤ maximalIdeal R := hq_prim.le_maximalIdeal
  have hhaus_R : IsHausdorff (maximalIdeal A) R :=
    IsHausdorff.of_map (I := maximalIdeal A) (J := maximalIdeal R) (hmap_q ▸ hq_le_max)
  let Φ : (Fin t → A) →ₗ[A] R :=
    { toFun := fun f ↦ ∑ j : Fin t, f j • e j
      map_add' := fun f g ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a f ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc] }
  have hΦ_mod_surj :
      Function.Surjective ((Submodule.mkQ (maximalIdeal A • (⊤ : Submodule A R))).comp Φ) := by
    intro ybar
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ ybar
    have hy : Ideal.Quotient.mk q y ∈ Submodule.span (ResidueField R) (S : Set (R ⧸ q)) := by
      rw [hS]; trivial
    rw [Submodule.mem_span_finset] at hy
    obtain ⟨c, hc⟩ := hy
    let f : Fin t → A := fun j ↦ MvPowerSeries.C (c (e_quot j))
    refine ⟨f, ?_⟩
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    have hsmul_top : (maximalIdeal A • (⊤ : Submodule A R) : Submodule A R) =
        q.restrictScalars A := by
      rw [Ideal.smul_top_eq_map, hmap_q]
    rw [hsmul_top]
    change Φ f - y ∈ q
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, f, map_sum]
    have hterm : ∀ j : Fin t,
        Ideal.Quotient.mk q ((MvPowerSeries.C (σ := Fin d) (c (e_quot j)) : A) • e j) =
          c (e_quot j) • (e_quot j : R ⧸ q) := by
      intro j
      change Ideal.Quotient.mk q (ψ (MvPowerSeries.C (c (e_quot j))) * e j) = _
      have hccomm : ψ (MvPowerSeries.C (c (e_quot j))) =
          algebraMap (ResidueField R) R (c (e_quot j)) :=
        ψ.commutes (c (e_quot j))
      rw [hccomm, ← Algebra.smul_def]
      change Submodule.Quotient.mk (p := (q : Submodule R R)) (c (e_quot j) • e j) = _
      rw [Submodule.Quotient.mk_smul]
      change c (e_quot j) • Ideal.Quotient.mk q (e j) = _
      rw [he j]
    simp_rw [hterm]
    rw [← hc.2, ← Finset.sum_coe_sort S (fun a ↦ c a • a)]
    exact Fintype.sum_equiv e_quot _ _ (fun j ↦ rfl)
  have hΦ_surj : Function.Surjective Φ :=
    surjective_of_mkQ_comp_surjective (I := maximalIdeal A) hΦ_mod_surj
  have hfin_AR : Module.Finite A R := Module.Finite.of_surjective Φ hΦ_surj
  -- Step 6: Prove `ψ` is injective via Krull dimension + integrality.
  have hA_dim : ringKrullDim A = d := MvPowerSeries.ringKrullDim_fin_of_field (ResidueField R) d
  have hψ_inj : Function.Injective ψ :=
    injective_of_finite_of_ringKrullDim_eq (A := A) (R := R) hA_dim hd
  -- Step 7: Package `K₀ := ψ.range`.
  let K₀ : Subalgebra (ResidueField R) R := ψ.range
  let eK : A ≃ₐ[ResidueField R] K₀ := AlgEquiv.ofInjective ψ hψ_inj
  have hfin_K₀ : Module.Finite K₀ R := by
    let _ : Algebra A K₀ := eK.toAlgHom.toRingHom.toAlgebra
    have htower : IsScalarTower A K₀ R :=
      IsScalarTower.of_algebraMap_eq fun a ↦ rfl
    exact Module.Finite.of_restrictScalars_finite A K₀ R
  exact ⟨K₀, ⟨eK⟩, hfin_K₀⟩

end CohenStructure

end IsLocalRing

namespace IsRegularLocalRing

/-- **Cohen structure theorem (Part 5: regular complete local rings).** Let `R` be a regular
complete Noetherian local ring of Krull dimension `d` equipped with a coefficient field
`ResidueField R →+* R` (given as an `Algebra (ResidueField R) R` splitting `residue R`). Then
`R` is isomorphic as a `ResidueField R`-algebra to `MvPowerSeries (Fin d) (ResidueField R)`. -/
theorem nonempty_mvPowerSeries_algEquiv_of_section {R : Type u} [CommRing R]
    [IsRegularLocalRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [Algebra (IsLocalRing.ResidueField R) R]
    (hs : ∀ a, IsLocalRing.residue R (algebraMap (IsLocalRing.ResidueField R) R a) = a)
    {d : ℕ} (hd : ringKrullDim R = d) :
    Nonempty
      (MvPowerSeries (Fin d) (IsLocalRing.ResidueField R) ≃ₐ[IsLocalRing.ResidueField R] R) := by
  have hm_eq : Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.CotangentSpace R) = d := by
    have hreg := (IsRegularLocalRing.iff_finrank_cotangentSpace (R := R)).mp inferInstance
    rw [hd] at hreg
    exact_mod_cast hreg
  obtain ⟨I, ⟨eI⟩⟩ := IsLocalRing.exists_quotient_mvPowerSeries_algEquiv_of_section hs
  subst hm_eq
  let A := MvPowerSeries (Fin (Module.finrank (IsLocalRing.ResidueField R)
      (IsLocalRing.CotangentSpace R))) (IsLocalRing.ResidueField R)
  let φ : A →ₐ[IsLocalRing.ResidueField R] R :=
    eI.toAlgHom.comp (Ideal.Quotient.mkₐ (IsLocalRing.ResidueField R) I)
  have hφ_surj : Function.Surjective φ := eI.surjective.comp Ideal.Quotient.mk_surjective
  let _ : Algebra A R := φ.toRingHom.toAlgebra
  have hfin : Module.Finite A R :=
    Module.Finite.of_surjective (Algebra.linearMap A R) hφ_surj
  have hA_dim : ringKrullDim A =
      Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.CotangentSpace R) :=
    MvPowerSeries.ringKrullDim_fin_of_field (IsLocalRing.ResidueField R) _
  have hφ_inj : Function.Injective φ :=
    IsLocalRing.injective_of_finite_of_ringKrullDim_eq (A := A) (R := R) hA_dim hd
  exact ⟨AlgEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩⟩

end IsRegularLocalRing

namespace IsLocalRing

section BundledAndWitnesses

/-- **Bundled Cohen structure theorem for complete Noetherian equicharacteristic local rings.**
Let `R` be a complete Noetherian equicharacteristic local ring of Krull dimension `d`. Then `R`
admits a coefficient field `s : ResidueField R →+* R` such that, with the resulting
`ResidueField R`-algebra structure:
1. `R` is isomorphic to a quotient of `MvPowerSeries (Fin m) (ResidueField R)` with
   `m = finrank (CotangentSpace R)`;
2. `R` is a finite module over a subalgebra isomorphic to `MvPowerSeries (Fin d) (ResidueField R)`;
3. if moreover `R` is regular, then `R` is isomorphic to `MvPowerSeries (Fin d) (ResidueField R)`.
-/
theorem cohen_structure_equicharacteristic {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R] (heq : IsEquicharacteristic R)
    {d : ℕ} (hd : ringKrullDim R = d) :
    ∃ s : ResidueField R →+* R, (∀ a, residue R (s a) = a) ∧
      let _ : Algebra (ResidueField R) R := s.toAlgebra
      (∃ I : Ideal (MvPowerSeries (Fin (Module.finrank (ResidueField R) (CotangentSpace R)))
          (ResidueField R)),
        Nonempty ((MvPowerSeries (Fin (Module.finrank (ResidueField R) (CotangentSpace R)))
          (ResidueField R) ⧸ I) ≃ₐ[ResidueField R] R)) ∧
      (∃ K₀ : Subalgebra (ResidueField R) R,
        Nonempty (MvPowerSeries (Fin d) (ResidueField R) ≃ₐ[ResidueField R] K₀) ∧
          Module.Finite K₀ R) ∧
      (IsRegularLocalRing R →
        Nonempty (MvPowerSeries (Fin d) (ResidueField R) ≃ₐ[ResidueField R] R)) := by
  obtain ⟨s, hs⟩ := exists_residueFieldSection_of_isEquicharacteristic heq
  let _ : Algebra (ResidueField R) R := s.toAlgebra
  refine ⟨s, hs, exists_quotient_mvPowerSeries_algEquiv_of_section hs,
    exists_finite_mvPowerSeries_subalgebra_of_section hs hd, fun hreg ↦ ?_⟩
  exact IsRegularLocalRing.nonempty_mvPowerSeries_algEquiv_of_section hs hd

/-- Positive witness: `PowerSeries ℚ` is an equicharacteristic complete regular local Noetherian
ring of Krull dimension `1`. -/
theorem isEquicharacteristic_powerSeries_rat :
    IsEquicharacteristic (PowerSeries ℚ) ∧
      IsRegularLocalRing (PowerSeries ℚ) ∧
      IsAdicComplete (maximalIdeal (PowerSeries ℚ)) (PowerSeries ℚ) := by
  refine ⟨?_, PowerSeries.isRegularLocalRing_field ℚ, inferInstance⟩
  exact (isEquicharacteristic_iff_exists_field_ringHom (PowerSeries ℚ)).mpr
    ⟨ℚ, inferInstance, ⟨PowerSeries.C⟩⟩

/-- Positive witness: `MvPowerSeries (Fin 2) (ZMod 3)` is an equicharacteristic complete regular
local Noetherian ring of positive characteristic `3`. -/
theorem isEquicharacteristic_mvPowerSeries_finTwo_zmodThree :
    IsEquicharacteristic (MvPowerSeries (Fin 2) (ZMod 3)) ∧
      IsRegularLocalRing (MvPowerSeries (Fin 2) (ZMod 3)) ∧
      IsAdicComplete (maximalIdeal (MvPowerSeries (Fin 2) (ZMod 3)))
        (MvPowerSeries (Fin 2) (ZMod 3)) := by
  refine ⟨?_, MvPowerSeries.isRegularLocalRing_of_field (ZMod 3) (Fin 2),
    MvPowerSeries.isAdicComplete_maximalIdeal⟩
  exact (isEquicharacteristic_iff_exists_field_ringHom _).mpr
    ⟨ZMod 3, inferInstance, ⟨MvPowerSeries.C⟩⟩

/-- Negative witness: `ZMod 4` is a complete Noetherian local ring that is not equicharacteristic
(it has characteristic `4`, whereas its residue field has characteristic `2`). -/
theorem not_isEquicharacteristic_zmodFour :
    IsLocalRing (ZMod (2 ^ 2)) ∧
      IsNoetherianRing (ZMod (2 ^ 2)) ∧
      IsAdicComplete (maximalIdeal (ZMod (2 ^ 2))) (ZMod (2 ^ 2)) ∧
      ¬ IsEquicharacteristic (ZMod (2 ^ 2)) := by
  refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
  rw [isEquicharacteristic_def]
  have hchar4 : ringChar (ZMod (2 ^ 2)) = 4 := ZMod.ringChar_zmod_n (2 ^ 2)
  have h2_zero : (2 : ResidueField (ZMod (2 ^ 2))) = 0 := by
    change residue (ZMod (2 ^ 2)) (2 : ZMod (2 ^ 2)) = 0
    rw [residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff]
    exact IsNilpotent.not_isUnit ⟨2, by decide⟩
  have hres2 : ringChar (ResidueField (ZMod (2 ^ 2))) = 2 :=
    CharP.ringChar_of_prime_eq_zero Nat.prime_two h2_zero
  change ringChar (ZMod (2 ^ 2)) ≠ ringChar (ResidueField (ZMod (2 ^ 2)))
  rw [hchar4, hres2]
  decide

end BundledAndWitnesses

end IsLocalRing
