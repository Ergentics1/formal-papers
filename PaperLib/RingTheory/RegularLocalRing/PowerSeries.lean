module

public import PaperLib.RingTheory.KrullDimension.PowerSeries
public import PaperLib.RingTheory.RegularLocalRing.UniqueFactorization
public import TauCeti.RingTheory.MvPowerSeries.Ideal
public import TauCeti.RingTheory.RegularLocalRing.PowerSeries

import Mathlib.RingTheory.MvPowerSeries.Equiv
import TauCeti.RingTheory.RegularLocalRing.Basic

/-!
# Regularity, Krull Dimension, and Unique Factorization for Formal Power Series

This module establishes constant-coefficient maximal-ideal characterizations, explicit maximal-ideal
generators, Krull dimension additivity, regularity, unique factorization, coordinate-variable
primality, and monomial-power ideal membership for univariate and multivariate formal power series
over Noetherian and regular local rings, building on
`TauCeti.RingTheory.RegularLocalRing.PowerSeries` and
`PaperLib.RingTheory.RegularLocalRing.UniqueFactorization`:

1. **Constant-coefficient kernels and maximal ideals**: maximal-ideal membership via constant
   coefficients (`MvPowerSeries.mem_maximalIdeal_iff_constantCoeff`,
   `PowerSeries.mem_maximalIdeal_iff_constantCoeff`), the explicit quotient ring isomorphism
   `PowerSeries.quotientSpanXRingEquiv` identifying `R⟦X⟧ ⧸ (X)` with `R`, finite-variable
   constant-coefficient kernels (`MvPowerSeries.ker_constantCoeff_eq_span_range_X`), and maximal
   ideal generators (`MvPowerSeries.maximalIdeal_eq_map_C_sup_span_X`,
   `PowerSeries.maximalIdeal_eq_map_C_sup_span_X`).
2. **Krull dimension, regularity, and unique factorization**: multivariate Krull dimension formulas
   (`MvPowerSeries.ringKrullDim_fin_eq_add`, `MvPowerSeries.ringKrullDim_eq_add_natCard`,
   `MvPowerSeries.ringKrullDim_field`, `MvPowerSeries.ringKrullDim_fin_of_field`), multivariate
   regularity (`MvPowerSeries.isRegularLocalRing_fin`,
   `MvPowerSeries.isRegularLocalRing_of_finite`, `MvPowerSeries.instIsRegularLocalRing`),
   Auslander–Buchsbaum factoriality for formal power series
   (`MvPowerSeries.uniqueFactorizationMonoid`,
   `PowerSeries.uniqueFactorizationMonoid_of_isRegularLocalRing`), and positive and negative
   rational witnesses (`MvPowerSeries.isRegularLocalRing_rat`,
   `MvPowerSeries.uniqueFactorizationMonoid_rat`,
   `MvPowerSeries.ringKrullDim_rat`, `MvPowerSeries.not_isRegularLocalRing_trivSqZeroExt_rat`).
3. **Coordinate primes and monomial-power ideal membership**: linear-term vanishing on `𝔪²`
   (`MvPowerSeries.coeff_single_eq_zero_of_mem_maximalIdeal_sq`), `X_i ∈ 𝔪 \ 𝔪²` and coordinate
   prime ideals (`MvPowerSeries.X_mem_maximalIdeal`, `MvPowerSeries.X_notMem_maximalIdeal_sq`,
   `MvPowerSeries.prime_X`, `MvPowerSeries.isPrime_span_X`, `MvPowerSeries.X_notMem_span_X_of_ne`),
   and coefficient/regularity/decomposition criteria for coordinate ideals
   (`MvPowerSeries.mem_span_X_X_pow_iff`, `MvPowerSeries.mem_span_X_X_pow_of_X_mul_mem`,
   `MvPowerSeries.exists_mem_span_X_ne_sub_mem_span_X_of_constantCoeff_eq_zero`,
   `MvPowerSeries.exists_mem_span_X_ne_sub_mem_span_X`,
   `MvPowerSeries.exists_mem_span_X_X_sub_mem_span_X`).

## Main declarations

- `PowerSeries.quotientSpanXRingEquiv`, `MvPowerSeries.ker_constantCoeff_eq_span_range_X`,
  `MvPowerSeries.maximalIdeal_eq_map_C_sup_span_X`, `PowerSeries.maximalIdeal_eq_map_C_sup_span_X`
- `MvPowerSeries.ringKrullDim_fin_eq_add`, `MvPowerSeries.ringKrullDim_eq_add_natCard`,
  `MvPowerSeries.ringKrullDim_field`, `MvPowerSeries.ringKrullDim_fin_of_field`
- `MvPowerSeries.isRegularLocalRing_fin`, `MvPowerSeries.isRegularLocalRing_of_finite`,
  `MvPowerSeries.instIsRegularLocalRing`, `MvPowerSeries.uniqueFactorizationMonoid`,
  `PowerSeries.uniqueFactorizationMonoid_of_isRegularLocalRing`
- `MvPowerSeries.isRegularLocalRing_rat`, `MvPowerSeries.uniqueFactorizationMonoid_rat`,
  `MvPowerSeries.ringKrullDim_rat`, `MvPowerSeries.not_isRegularLocalRing_trivSqZeroExt_rat`
- `MvPowerSeries.X_mem_maximalIdeal`, `MvPowerSeries.X_notMem_maximalIdeal_sq`,
  `MvPowerSeries.prime_X`, `MvPowerSeries.isPrime_span_X`, `MvPowerSeries.X_notMem_span_X_of_ne`,
  `MvPowerSeries.mem_span_X_X_pow_iff`, `MvPowerSeries.mem_span_X_X_pow_of_X_mul_mem`,
  `MvPowerSeries.exists_mem_span_X_ne_sub_mem_span_X`,
  `MvPowerSeries.exists_mem_span_X_X_sub_mem_span_X`
-/

public section

/-! ### 1. Constant-coefficient kernels and maximal ideals -/

section PowerSeriesMaximalIdeal

open IsLocalRing

/-- Over a local ring $R$, a multivariate formal power series
$\varphi \in R\llbracket X_i \rrbracket_{i \in \sigma}$ lies in the maximal ideal if and only if
its constant coefficient lies in $\mathfrak{m}_R$. -/
theorem MvPowerSeries.mem_maximalIdeal_iff_constantCoeff {R σ : Type*} [CommRing R] [IsLocalRing R]
    {φ : MvPowerSeries σ R} :
    φ ∈ maximalIdeal (MvPowerSeries σ R) ↔ MvPowerSeries.constantCoeff φ ∈ maximalIdeal R := by
  rw [mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
    ← mem_nonunits_iff, ← mem_maximalIdeal]

/-- Over a local ring $R$, a univariate formal power series $f \in R\llbracket X \rrbracket$ lies
in the maximal ideal if and only if its constant coefficient lies in $\mathfrak{m}_R$. -/
theorem PowerSeries.mem_maximalIdeal_iff_constantCoeff {R : Type*} [CommRing R] [IsLocalRing R]
    {f : PowerSeries R} :
    f ∈ maximalIdeal (PowerSeries R) ↔ PowerSeries.constantCoeff f ∈ maximalIdeal R := by
  rw [TauCeti.PowerSeries.maximalIdeal_eq_comap_constantCoeff, Ideal.mem_comap]

/-- For any commutative ring $R$, quotienting $R\llbracket X \rrbracket$ by $(X)$ recovers $R$ via
the constant-coefficient homomorphism with explicit inverse `PowerSeries.C`. -/
@[expose]
noncomputable def PowerSeries.quotientSpanXRingEquiv (R : Type*) [CommRing R] :
    (PowerSeries R ⧸ Ideal.span {(PowerSeries.X : PowerSeries R)}) ≃+* R :=
  (Ideal.quotEquivOfEq (PowerSeries.ker_constantCoeff (R := R)).symm).trans
    (RingHom.quotientKerEquivOfRightInverse (f := PowerSeries.constantCoeff (R := R))
      (g := PowerSeries.C) PowerSeries.constantCoeff_C)

/-- Explicit definition of `PowerSeries.quotientSpanXRingEquiv` via
`TauCeti.PowerSeries.ker_constantCoeff` and `RingHom.quotientKerEquivOfRightInverse`. -/
theorem PowerSeries.quotientSpanXRingEquiv_def (R : Type*) [CommRing R] :
    PowerSeries.quotientSpanXRingEquiv R =
      (Ideal.quotEquivOfEq (PowerSeries.ker_constantCoeff (R := R)).symm).trans
        (RingHom.quotientKerEquivOfRightInverse (f := PowerSeries.constantCoeff (R := R))
          (g := PowerSeries.C) PowerSeries.constantCoeff_C) :=
  rfl

/-- For any commutative ring $R$ and $f \in R\llbracket X \rrbracket$,
`PowerSeries.quotientSpanXRingEquiv` maps the residue class of $f$ modulo $(X)$ to its constant
coefficient. -/
@[simp, grind =]
theorem PowerSeries.quotientSpanXRingEquiv_mk (R : Type*) [CommRing R] (f : PowerSeries R) :
    PowerSeries.quotientSpanXRingEquiv R
      (Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries R)}) f) =
      PowerSeries.constantCoeff f :=
  rfl

/-- For any commutative ring $R$ and $r \in R$, the inverse of
`PowerSeries.quotientSpanXRingEquiv` sends $r$ to the residue class of `PowerSeries.C r` modulo
$(X)$. -/
@[simp, grind =]
theorem PowerSeries.quotientSpanXRingEquiv_symm_apply (R : Type*) [CommRing R] (r : R) :
    (PowerSeries.quotientSpanXRingEquiv R).symm r =
      Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries R)}) (PowerSeries.C r) :=
  rfl

/-- For any commutative ring $R$ and $n \in \mathbb{N}$, the kernel of
`MvPowerSeries.constantCoeff` $: R\llbracket X_0, \dots, X_{n-1} \rrbracket \to R$ is the ideal
generated by the coordinate variables $\{X_i \mid i < n\}$. -/
theorem MvPowerSeries.ker_constantCoeff_fin_eq_span_range_X (n : ℕ) (R : Type*) [CommRing R] :
    RingHom.ker (MvPowerSeries.constantCoeff (σ := Fin n) (R := R)) =
      Ideal.span (Set.range (MvPowerSeries.X (R := R) (σ := Fin n))) := by
  induction n generalizing R with
  | zero =>
    refine le_antisymm (fun φ hφ ↦ ?_) (Ideal.span_le.mpr fun _ ⟨i, _⟩ ↦ Fin.elim0 i)
    rw [RingHom.mem_ker] at hφ
    have h0 : φ = 0 := (MvPowerSeries.isEmptyEquiv (Fin 0) R).injective (by simpa using hφ)
    exact h0 ▸ zero_mem _
  | succ n ih =>
    refine le_antisymm (fun φ hφ ↦ ?_) (Ideal.span_le.mpr ?_)
    · rw [RingHom.mem_ker] at hφ
      let e := MvPowerSeries.finSuccEquiv R n
      let f : PowerSeries (MvPowerSeries (Fin n) R) := e φ
      let f0 : MvPowerSeries (Fin n) R := PowerSeries.constantCoeff f
      have hf_ker : f - PowerSeries.C f0 ∈ RingHom.ker PowerSeries.constantCoeff := by
        rw [RingHom.mem_ker, map_sub, PowerSeries.constantCoeff_C, sub_self]
      rw [PowerSeries.ker_constantCoeff, Ideal.mem_span_singleton] at hf_ker
      obtain ⟨g, hg⟩ := hf_ker
      have hf0_eq : f0 = PowerSeries.coeff 0 (e φ) :=
        congrFun PowerSeries.coeff_zero_eq_constantCoeff.symm (e φ)
      have hf0_const : MvPowerSeries.constantCoeff f0 = 0 := by
        rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, hf0_eq,
          MvPowerSeries.coeff_coeff_finSuccEquiv, Finsupp.cons_zero_zero,
          MvPowerSeries.coeff_zero_eq_constantCoeff, hφ]
      have hf0_mem : f0 ∈ Ideal.span (Set.range (MvPowerSeries.X (R := R) (σ := Fin n))) :=
        ih R ▸ RingHom.mem_ker.mpr hf0_const
      have hφ_decomp : φ = MvPowerSeries.X 0 * e.symm g + e.symm (PowerSeries.C f0) := by
        apply e.injective
        rw [map_add, map_mul, MvPowerSeries.finSuccEquiv_X_zero, e.apply_symm_apply,
          e.apply_symm_apply]
        exact eq_add_of_sub_eq hg
      rw [hφ_decomp]
      refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨0, rfl⟩)) ?_
      have hC_mem : e.symm (PowerSeries.C f0) ∈
          (Ideal.span (Set.range (MvPowerSeries.X (R := R) (σ := Fin n)))).map
            (e.symm.toRingHom.comp PowerSeries.C) :=
        Ideal.mem_map_of_mem _ hf0_mem
      rw [Ideal.map_span] at hC_mem
      refine Ideal.span_mono ?_ hC_mem
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      refine ⟨j.succ, ?_⟩
      apply e.injective
      simp [e]
    · rintro _ ⟨i, rfl⟩
      simp [RingHom.mem_ker]

/-- For any commutative ring $R$ and finite variable set $\sigma$, the kernel of
`MvPowerSeries.constantCoeff` $: R\llbracket X_i \rrbracket_{i \in \sigma} \to R$ is the ideal
generated by the coordinate variables $\{X_i \mid i \in \sigma\}$. -/
theorem MvPowerSeries.ker_constantCoeff_eq_span_range_X (R σ : Type*) [CommRing R] [Finite σ] :
    RingHom.ker (MvPowerSeries.constantCoeff (σ := σ) (R := R)) =
      Ideal.span (Set.range (MvPowerSeries.X (R := R) (σ := σ))) := by
  cases nonempty_fintype σ
  let e := Fintype.equivFin σ
  refine le_antisymm (fun φ hφ ↦ ?_)
    (Ideal.span_le.mpr fun _ hx ↦ by rcases hx with ⟨i, rfl⟩; simp [RingHom.mem_ker])
  rw [RingHom.mem_ker] at hφ
  let eqv := MvPowerSeries.renameEquiv R e
  have hφ' : eqv φ ∈ RingHom.ker
      (MvPowerSeries.constantCoeff (σ := Fin (Fintype.card σ)) (R := R)) := by
    rw [RingHom.mem_ker]
    simpa [eqv] using hφ
  rw [MvPowerSeries.ker_constantCoeff_fin_eq_span_range_X] at hφ'
  have hmap : φ ∈ (Ideal.span
      (Set.range (MvPowerSeries.X (R := R) (σ := Fin (Fintype.card σ))))).map
      eqv.symm.toRingHom :=
    eqv.symm_apply_apply φ ▸ Ideal.mem_map_of_mem eqv.symm.toRingHom hφ'
  rw [Ideal.map_span] at hmap
  refine Ideal.span_mono ?_ hmap
  rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
  exact ⟨e.symm j, by simp [eqv]⟩

/-- Over any local ring $R$ and finite variable set $\sigma$, the maximal ideal of
$R\llbracket X_i \rrbracket_{i \in \sigma}$ is generated by the image of $\mathfrak{m}_R$ and the
coordinate variables $X_i$. -/
theorem MvPowerSeries.maximalIdeal_eq_map_C_sup_span_X (R σ : Type*) [CommRing R] [IsLocalRing R]
    [Finite σ] :
    maximalIdeal (MvPowerSeries σ R) =
      (maximalIdeal R).map (MvPowerSeries.C (σ := σ) (R := R)) ⊔
        Ideal.span (Set.range (MvPowerSeries.X (R := R) (σ := σ))) := by
  refine le_antisymm (fun φ hφ ↦ ?_) (sup_le ?_ ?_)
  · have hc : MvPowerSeries.constantCoeff φ ∈ maximalIdeal R :=
      MvPowerSeries.mem_maximalIdeal_iff_constantCoeff.mp hφ
    have h1 : MvPowerSeries.C (σ := σ) (MvPowerSeries.constantCoeff φ) ∈
        (maximalIdeal R).map (MvPowerSeries.C (σ := σ) (R := R)) :=
      Ideal.mem_map_of_mem _ hc
    have h2 : φ - MvPowerSeries.C (σ := σ) (MvPowerSeries.constantCoeff φ) ∈
        Ideal.span (Set.range (MvPowerSeries.X (R := R) (σ := σ))) := by
      rw [← MvPowerSeries.ker_constantCoeff_eq_span_range_X, RingHom.mem_ker, map_sub,
        MvPowerSeries.constantCoeff_C, sub_self]
    rw [(add_sub_cancel (MvPowerSeries.C (σ := σ) (MvPowerSeries.constantCoeff φ)) φ).symm]
    exact Submodule.add_mem_sup h1 h2
  · rw [Ideal.map_le_iff_le_comap]
    intro r hr
    rw [Ideal.mem_comap, MvPowerSeries.mem_maximalIdeal_iff_constantCoeff,
      MvPowerSeries.constantCoeff_C]
    exact hr
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    refine SetLike.mem_coe.mpr ?_
    rw [MvPowerSeries.mem_maximalIdeal_iff_constantCoeff, MvPowerSeries.constantCoeff_X]
    exact zero_mem _

/-- Over any local ring $R$, the maximal ideal of $R\llbracket X \rrbracket$ is
$\mathfrak{m}_R R\llbracket X \rrbracket \sqcup (X)$. -/
theorem PowerSeries.maximalIdeal_eq_map_C_sup_span_X (R : Type*) [CommRing R] [IsLocalRing R] :
    maximalIdeal (PowerSeries R) =
      (maximalIdeal R).map PowerSeries.C ⊔ Ideal.span {(PowerSeries.X : PowerSeries R)} := by
  rw [MvPowerSeries.maximalIdeal_eq_map_C_sup_span_X]
  congr 2
  ext f
  exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ congrArg MvPowerSeries.X (Subsingleton.elim y ()),
    fun hf ↦ ⟨(), hf.symm⟩⟩

end PowerSeriesMaximalIdeal

/-! ### 2. Krull dimension, regularity, and unique factorization -/

section PowerSeriesRegularity

open IsLocalRing

/-- Over a Noetherian local ring $R$ and $n \in \mathbb{N}$, the Krull dimension of
$R\llbracket X_0, \dots, X_{n-1} \rrbracket$ equals $\dim R + n$. -/
theorem MvPowerSeries.ringKrullDim_fin_eq_add (n : ℕ) (R : Type*) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] :
    ringKrullDim (MvPowerSeries (Fin n) R) = ringKrullDim R + n := by
  induction n generalizing R with
  | zero =>
    rw [ringKrullDim_eq_of_ringEquiv (MvPowerSeries.isEmptyEquiv (Fin 0) R).toRingEquiv,
      Nat.cast_zero, add_zero]
  | succ n ih =>
    rw [ringKrullDim_eq_of_ringEquiv (MvPowerSeries.finSuccEquiv R n).toRingEquiv,
      PowerSeries.ringKrullDim_of_isNoetherianRing, ih, Nat.cast_add,
      Nat.cast_one, add_assoc]

/-- Over a Noetherian local ring $R$ and finite index type $\sigma$, the Krull dimension of
$R\llbracket X_i \rrbracket_{i \in \sigma}$ equals $\dim R + |\sigma|$. -/
theorem MvPowerSeries.ringKrullDim_eq_add_natCard (R σ : Type*) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [Finite σ] :
    ringKrullDim (MvPowerSeries σ R) = ringKrullDim R + Nat.card σ := by
  cases nonempty_fintype σ
  rw [ringKrullDim_eq_of_ringEquiv (MvPowerSeries.renameEquiv R (Fintype.equivFin σ)).toRingEquiv,
    MvPowerSeries.ringKrullDim_fin_eq_add, Nat.card_eq_fintype_card]

/-- Over a field $k$ and finite index type $\sigma$, the Krull dimension of
$k\llbracket X_i \rrbracket_{i \in \sigma}$ equals $|\sigma|$. -/
theorem MvPowerSeries.ringKrullDim_field (k σ : Type*) [Field k] [Finite σ] :
    ringKrullDim (MvPowerSeries σ k) = Nat.card σ := by
  rw [MvPowerSeries.ringKrullDim_eq_add_natCard, ringKrullDim_eq_zero_of_field, zero_add]

/-- Over a field $k$ and $n \in \mathbb{N}$, the formal power series ring
$k\llbracket X_0, \dots, X_{n-1} \rrbracket$ has Krull dimension $n$. -/
theorem MvPowerSeries.ringKrullDim_fin_of_field (k : Type*) [Field k] (n : ℕ) :
    ringKrullDim (MvPowerSeries (Fin n) k) = n := by
  rw [MvPowerSeries.ringKrullDim_field, Nat.card_fin]

/-- Over a regular local ring $R$ and $n \in \mathbb{N}$, the multivariate formal power series
ring $R\llbracket X_0, \dots, X_{n-1} \rrbracket$ is a regular local ring. -/
theorem MvPowerSeries.isRegularLocalRing_fin (n : ℕ) (R : Type*) [CommRing R]
    [IsRegularLocalRing R] :
    IsRegularLocalRing (MvPowerSeries (Fin n) R) := by
  induction n generalizing R with
  | zero =>
    exact IsRegularLocalRing.of_ringEquiv (MvPowerSeries.isEmptyEquiv (Fin 0) R).toRingEquiv.symm
  | succ n ih =>
    have := ih R
    exact IsRegularLocalRing.of_ringEquiv (MvPowerSeries.finSuccEquiv R n).toRingEquiv.symm

/-- Over a regular local ring $R$ and finite index type $\sigma$, the multivariate formal power
series ring $R\llbracket X_i \rrbracket_{i \in \sigma}$ is a regular local ring. -/
theorem MvPowerSeries.isRegularLocalRing_of_finite (R σ : Type*) [CommRing R]
    [IsRegularLocalRing R] [Finite σ] :
    IsRegularLocalRing (MvPowerSeries σ R) := by
  cases nonempty_fintype σ
  have := MvPowerSeries.isRegularLocalRing_fin (Fintype.card σ) R
  exact IsRegularLocalRing.of_ringEquiv
    (MvPowerSeries.renameEquiv R (Fintype.equivFin σ)).toRingEquiv.symm

/-- Over a regular local ring $R$ and finite index type $\sigma$, `MvPowerSeries σ R` is a unique
factorization domain (`UniqueFactorizationMonoid`). -/
theorem MvPowerSeries.uniqueFactorizationMonoid (R σ : Type*) [CommRing R] [IsRegularLocalRing R]
    [Finite σ] :
    UniqueFactorizationMonoid (MvPowerSeries σ R) :=
  IsRegularLocalRing.uniqueFactorizationMonoid (MvPowerSeries σ R)

/-- Over a regular local ring $R$, `PowerSeries R` is a unique factorization domain
(`UniqueFactorizationMonoid`). -/
theorem PowerSeries.uniqueFactorizationMonoid_of_isRegularLocalRing (R : Type*) [CommRing R]
    [IsRegularLocalRing R] :
    UniqueFactorizationMonoid (PowerSeries R) :=
  MvPowerSeries.uniqueFactorizationMonoid R Unit

/-- Over a field $k$ and finite index type $\sigma$, `MvPowerSeries σ k` is a regular local ring. -/
theorem MvPowerSeries.isRegularLocalRing_of_field (k σ : Type*) [Field k] [Finite σ] :
    IsRegularLocalRing (MvPowerSeries σ k) :=
  inferInstance

/-- Over a field $k$, `PowerSeries k` is a regular local ring. -/
theorem PowerSeries.isRegularLocalRing_field (k : Type*) [Field k] :
    IsRegularLocalRing (PowerSeries k) :=
  inferInstance

/-- Over a field $k$ and finite index type $\sigma$, `MvPowerSeries σ k` is a unique factorization
domain (`UniqueFactorizationMonoid`). -/
theorem MvPowerSeries.uniqueFactorizationMonoid_field (k σ : Type*) [Field k] [Finite σ] :
    UniqueFactorizationMonoid (MvPowerSeries σ k) :=
  MvPowerSeries.uniqueFactorizationMonoid k σ

/-- Over a field $k$, `PowerSeries k` is a unique factorization domain
(`UniqueFactorizationMonoid`). -/
theorem PowerSeries.uniqueFactorizationMonoid_field (k : Type*) [Field k] :
    UniqueFactorizationMonoid (PowerSeries k) :=
  PowerSeries.uniqueFactorizationMonoid_of_isRegularLocalRing k

/-- For every $n \in \mathbb{N}$, the formal power series ring
$\mathbb{Q}\llbracket X_0, \dots, X_{n-1} \rrbracket$ is a regular local ring. -/
theorem MvPowerSeries.isRegularLocalRing_rat (n : ℕ) :
    IsRegularLocalRing (MvPowerSeries (Fin n) ℚ) :=
  inferInstance

/-- For every $n \in \mathbb{N}$, the formal power series ring
$\mathbb{Q}\llbracket X_0, \dots, X_{n-1} \rrbracket$ is a unique factorization domain
(`UniqueFactorizationMonoid`). -/
theorem MvPowerSeries.uniqueFactorizationMonoid_rat (n : ℕ) :
    UniqueFactorizationMonoid (MvPowerSeries (Fin n) ℚ) :=
  MvPowerSeries.uniqueFactorizationMonoid_field ℚ (Fin n)

/-- For every $n \in \mathbb{N}$, the formal power series ring
$\mathbb{Q}\llbracket X_0, \dots, X_{n-1} \rrbracket$ has Krull dimension $n$. -/
theorem MvPowerSeries.ringKrullDim_rat (n : ℕ) :
    ringKrullDim (MvPowerSeries (Fin n) ℚ) = n :=
  MvPowerSeries.ringKrullDim_fin_of_field ℚ n

/-- Concrete negative witness: for every $n \in \mathbb{N}$, the formal power series ring in $n$
variables over the rational dual numbers `TrivSqZeroExt ℚ ℚ` is a nontrivial Noetherian local ring
that is not a regular local ring. -/
theorem MvPowerSeries.not_isRegularLocalRing_trivSqZeroExt_rat (n : ℕ) :
    Nontrivial (MvPowerSeries (Fin n) (TrivSqZeroExt ℚ ℚ)) ∧
      IsLocalRing (MvPowerSeries (Fin n) (TrivSqZeroExt ℚ ℚ)) ∧
      IsNoetherianRing (MvPowerSeries (Fin n) (TrivSqZeroExt ℚ ℚ)) ∧
      ¬ IsRegularLocalRing (MvPowerSeries (Fin n) (TrivSqZeroExt ℚ ℚ)) := by
  obtain ⟨_, hloc, hnoeth, _⟩ := TrivSqZeroExt.not_isRegularLocalRing_rat
  refine ⟨inferInstance, inferInstance, inferInstance, fun hreg ↦ ?_⟩
  have : IsDomain (MvPowerSeries (Fin n) (TrivSqZeroExt ℚ ℚ)) :=
    @TauCeti.IsRegularLocalRing.isDomain _ _ hreg
  let ε : MvPowerSeries (Fin n) (TrivSqZeroExt ℚ ℚ) :=
    MvPowerSeries.C (TrivSqZeroExt.inr (1 : ℚ))
  have hsq : ε * ε = 0 := by
    rw [← map_mul, TrivSqZeroExt.inr_mul_inr, map_zero]
  have hne : ε ≠ 0 := fun h0 ↦ by
    have hc : TrivSqZeroExt.inr (1 : ℚ) = (0 : TrivSqZeroExt ℚ ℚ) := by
      simpa [ε] using congrArg MvPowerSeries.constantCoeff h0
    exact one_ne_zero (α := ℚ) (by simpa using congrArg TrivSqZeroExt.snd hc)
  exact hne (mul_self_eq_zero.mp hsq)

end PowerSeriesRegularity

/-! ### 3. Coordinate variable primes -/

section MvPowerSeriesCoordinatePrimes

open IsLocalRing

private lemma eq_zero_of_add_eq_single_one_of_apply_eq_zero {σ : Type*} {a b : σ →₀ ℕ} {i : σ}
    (hsum : a + b = Finsupp.single i 1) (ha : a i = 0) : a = 0 := by
  classical
  ext j
  rw [Finsupp.coe_zero, Pi.zero_apply]
  have hj := DFunLike.congr_fun hsum j
  rw [Finsupp.add_apply] at hj
  by_cases hji : j = i
  · exact hji ▸ ha
  · rw [Finsupp.single_eq_of_ne hji] at hj
    exact Nat.eq_zero_of_add_eq_zero_right hj

/-- Over any commutative local ring $R$ and index type $\sigma$, every coordinate variable
$X_i \in R\llbracket X_j \rrbracket_{j \in \sigma}$ belongs to the maximal ideal. -/
theorem MvPowerSeries.X_mem_maximalIdeal (R : Type*) [CommRing R] [IsLocalRing R] {σ : Type*}
    (i : σ) :
    (MvPowerSeries.X i : MvPowerSeries σ R) ∈ maximalIdeal (MvPowerSeries σ R) := by
  rw [MvPowerSeries.mem_maximalIdeal_iff_constantCoeff, MvPowerSeries.constantCoeff_X]
  exact zero_mem _

/-- Over a field $k$ and index type $\sigma$, every power series in
$\mathfrak{m}^2 \subseteq k\llbracket X_j \rrbracket_{j \in \sigma}$ has vanishing linear
coefficient along $X_i$. -/
theorem MvPowerSeries.coeff_single_eq_zero_of_mem_maximalIdeal_sq {k σ : Type*} [Field k]
    {φ : MvPowerSeries σ k} (hφ : φ ∈ maximalIdeal (MvPowerSeries σ k) ^ 2) (i : σ) :
    MvPowerSeries.coeff (Finsupp.single i 1) φ = 0 := by
  classical
  rw [sq] at hφ
  refine Submodule.mul_induction_on hφ (fun f hf g hg ↦ ?_)
    (fun a b ha hb ↦ by rw [map_add, ha, hb, add_zero])
  have hf0 : MvPowerSeries.coeff 0 f = 0 := by
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff]
    have hmem := MvPowerSeries.mem_maximalIdeal_iff_constantCoeff.mp hf
    rwa [maximalIdeal_eq_bot, Ideal.mem_bot] at hmem
  have hg0 : MvPowerSeries.coeff 0 g = 0 := by
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff]
    have hmem := MvPowerSeries.mem_maximalIdeal_iff_constantCoeff.mp hg
    rwa [maximalIdeal_eq_bot, Ideal.mem_bot] at hmem
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ab hab ↦ ?_
  have hsum : ab.1 + ab.2 = Finsupp.single i 1 := Finset.mem_antidiagonal.mp hab
  by_cases h1 : ab.1 i = 0
  · rw [eq_zero_of_add_eq_single_one_of_apply_eq_zero hsum h1, hf0, zero_mul]
  · have h2 : ab.2 i = 0 := by
      have hi := DFunLike.congr_fun hsum i
      rw [Finsupp.add_apply, Finsupp.single_eq_same] at hi
      omega
    rw [eq_zero_of_add_eq_single_one_of_apply_eq_zero ((add_comm ab.2 ab.1).trans hsum) h2, hg0,
      mul_zero]

/-- Over a commutative local ring $R$ and index type $\sigma$, no coordinate variable
$X_i \in R\llbracket X_j \rrbracket_{j \in \sigma}$ belongs to $\mathfrak{m}^2$. -/
theorem MvPowerSeries.X_notMem_maximalIdeal_sq (R : Type*) [CommRing R] [IsLocalRing R]
    {σ : Type*} (i : σ) :
    (MvPowerSeries.X i : MvPowerSeries σ R) ∉ maximalIdeal (MvPowerSeries σ R) ^ 2 := by
  classical
  intro hX
  let π : MvPowerSeries σ R →+* MvPowerSeries σ (ResidueField R) :=
    MvPowerSeries.map (residue R)
  have hπ_max : (maximalIdeal (MvPowerSeries σ R)).map π ≤
      maximalIdeal (MvPowerSeries σ (ResidueField R)) := by
    rw [Ideal.map_le_iff_le_comap]
    intro φ hφ
    rw [Ideal.mem_comap, MvPowerSeries.mem_maximalIdeal_iff_constantCoeff,
      MvPowerSeries.constantCoeff_map, maximalIdeal_eq_bot, Ideal.mem_bot, residue_eq_zero_iff]
    exact MvPowerSeries.mem_maximalIdeal_iff_constantCoeff.mp hφ
  have hmem : (MvPowerSeries.X i : MvPowerSeries σ (ResidueField R)) ∈
      maximalIdeal (MvPowerSeries σ (ResidueField R)) ^ 2 := by
    have hmap : π (MvPowerSeries.X i) ∈ (maximalIdeal (MvPowerSeries σ R) ^ 2).map π :=
      Ideal.mem_map_of_mem π hX
    rw [Ideal.map_pow, MvPowerSeries.map_X] at hmap
    exact Ideal.pow_right_mono hπ_max 2 hmap
  have h0 := MvPowerSeries.coeff_single_eq_zero_of_mem_maximalIdeal_sq hmem i
  simp [MvPowerSeries.coeff_X] at h0

/-- Over a regular local ring $R$ and finite index type $\sigma$, every coordinate variable
$X_i \in R\llbracket X_j \rrbracket_{j \in \sigma}$ is a prime element. -/
theorem MvPowerSeries.prime_X (R : Type*) [CommRing R] [IsRegularLocalRing R] {σ : Type*}
    [Finite σ] (i : σ) :
    Prime (MvPowerSeries.X i : MvPowerSeries σ R) :=
  IsRegularLocalRing.prime_of_mem_maximalIdeal_notMem_sq
    (MvPowerSeries.X_mem_maximalIdeal R i)
    (MvPowerSeries.X_notMem_maximalIdeal_sq R i)

/-- Over a regular local ring $R$ and finite index type $\sigma$, every principal coordinate
ideal $(X_i) \trianglelefteq R\llbracket X_j \rrbracket_{j \in \sigma}$ is prime. -/
theorem MvPowerSeries.isPrime_span_X (R : Type*) [CommRing R] [IsRegularLocalRing R] {σ : Type*}
    [Finite σ] (i : σ) :
    (Ideal.span {(MvPowerSeries.X i : MvPowerSeries σ R)}).IsPrime :=
  (Ideal.span_singleton_prime (MvPowerSeries.prime_X R i).ne_zero).mpr
    (MvPowerSeries.prime_X R i)

/-- Over any nontrivial commutative ring $R$ and index type $\sigma$, distinct coordinate
variables satisfy $X_i \notin (X_j)$ whenever $i \ne j$. -/
theorem MvPowerSeries.X_notMem_span_X_of_ne {R σ : Type*} [CommRing R] [Nontrivial R]
    {i j : σ} (hij : i ≠ j) :
    (MvPowerSeries.X i : MvPowerSeries σ R) ∉
      Ideal.span {(MvPowerSeries.X j : MvPowerSeries σ R)} := by
  classical
  intro hmem
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hmem
  have hc := congrArg (MvPowerSeries.coeff (Finsupp.single i 1)) hg
  rw [MvPowerSeries.coeff_X (Finsupp.single i 1) i, ite_eq_left rfl, MvPowerSeries.coeff_mul] at hc
  have h0 : ∑ ab ∈ Finset.antidiagonal (Finsupp.single i 1),
      (MvPowerSeries.coeff ab.1) (MvPowerSeries.X j : MvPowerSeries σ R) *
        (MvPowerSeries.coeff ab.2) g = 0 := by
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    have hsum : ab.1 + ab.2 = Finsupp.single i 1 := Finset.mem_antidiagonal.mp hab
    have hneq : ab.1 ≠ Finsupp.single j 1 := fun hEq ↦ by
      have hj := DFunLike.congr_fun hsum j
      rw [hEq, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hij.symm] at hj
      omega
    simp [MvPowerSeries.coeff_X, hneq]
  rw [h0] at hc
  exact one_ne_zero hc

end MvPowerSeriesCoordinatePrimes

/-! ### 4. Coordinate-power ideal membership, regularity, and decomposition -/

section MvPowerSeriesCoordinateIdealMembership

open IsLocalRing

/-- Over any commutative ring $R$ and index type $\sigma$, for distinct coordinates $i_0 \ne i_2$
and $m \in \mathbb{N}$, a power series $\varphi \in R\llbracket X_j \rrbracket_{j \in \sigma}$
belongs to $(X_{i_0}, X_{i_2}^m)$ if and only if $\mathrm{coeff}_d(\varphi) = 0$ for every
multi-index $d$ with $d(i_0) = 0$ and $d(i_2) < m$. -/
theorem MvPowerSeries.mem_span_X_X_pow_iff {R σ : Type*} [CommRing R] {i₀ i₂ : σ}
    (h02 : i₀ ≠ i₂) (m : ℕ) (φ : MvPowerSeries σ R) :
    φ ∈ Ideal.span {(MvPowerSeries.X i₀ : MvPowerSeries σ R), MvPowerSeries.X i₂ ^ m} ↔
      ∀ d : σ →₀ ℕ, d i₀ = 0 → d i₂ < m → MvPowerSeries.coeff d φ = 0 := by
  classical
  refine ⟨fun hφ d hd0 hdm ↦ ?_, fun hvan ↦ ?_⟩
  · rw [Ideal.span_insert, Submodule.mem_sup] at hφ
    obtain ⟨u, hu, v, hv, rfl⟩ := hφ
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hu
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hv
    rw [map_add, MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul,
      MvPowerSeries.X_pow_eq i₂ m, MvPowerSeries.coeff_monomial_mul]
    have hn1 : ¬ (Finsupp.single i₀ 1 ≤ d) := by
      rw [Finsupp.single_le_iff, hd0]
      exact Nat.not_succ_le_zero 0
    have hn2 : ¬ (Finsupp.single i₂ m ≤ d) := by
      rw [Finsupp.single_le_iff]
      exact not_le_of_gt hdm
    rw [ite_eq_right hn1, ite_eq_right hn2, add_zero]
  · let a : MvPowerSeries σ R :=
      fun e ↦ MvPowerSeries.coeff (e + Finsupp.single i₀ 1) φ
    let b : MvPowerSeries σ R :=
      fun e ↦ if e i₀ = 0 then MvPowerSeries.coeff (e + Finsupp.single i₂ m) φ else 0
    have hEq : φ = MvPowerSeries.X i₀ * a + MvPowerSeries.X i₂ ^ m * b := by
      ext d
      rw [map_add, MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul,
        MvPowerSeries.X_pow_eq i₂ m, MvPowerSeries.coeff_monomial_mul, one_mul, one_mul]
      by_cases hd0 : d i₀ = 0
      · have hn1 : ¬ (Finsupp.single i₀ 1 ≤ d) := by
          rw [Finsupp.single_le_iff, hd0]
          exact Nat.not_succ_le_zero 0
        rw [ite_eq_right hn1, zero_add]
        by_cases hdm : m ≤ d i₂
        · have hle2 : Finsupp.single i₂ m ≤ d := Finsupp.single_le_iff.mpr hdm
          rw [ite_eq_left hle2]
          have hcoeff_b : MvPowerSeries.coeff (d - Finsupp.single i₂ m) b =
              if (d - Finsupp.single i₂ m) i₀ = 0 then
                MvPowerSeries.coeff (d - Finsupp.single i₂ m + Finsupp.single i₂ m) φ
              else 0 := rfl
          have hsub0 : (d - Finsupp.single i₂ m) i₀ = 0 := by
            simp [hd0, h02]
          rw [hcoeff_b, ite_eq_left hsub0, tsub_add_cancel_of_le hle2]
        · have hn2 : ¬ (Finsupp.single i₂ m ≤ d) :=
            fun hle ↦ hdm (Finsupp.single_le_iff.mp hle)
          rw [ite_eq_right hn2]
          exact hvan d hd0 (Nat.lt_of_not_ge hdm)
      · have hle1 : Finsupp.single i₀ 1 ≤ d :=
          Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hd0)
        rw [ite_eq_left hle1]
        have hcoeff_a : MvPowerSeries.coeff (d - Finsupp.single i₀ 1) a =
            MvPowerSeries.coeff (d - Finsupp.single i₀ 1 + Finsupp.single i₀ 1) φ := rfl
        rw [hcoeff_a, tsub_add_cancel_of_le hle1]
        by_cases hle2 : Finsupp.single i₂ m ≤ d
        · rw [ite_eq_left hle2]
          have hcoeff_b : MvPowerSeries.coeff (d - Finsupp.single i₂ m) b =
              if (d - Finsupp.single i₂ m) i₀ = 0 then
                MvPowerSeries.coeff (d - Finsupp.single i₂ m + Finsupp.single i₂ m) φ
              else 0 := rfl
          have hsub_ne : (d - Finsupp.single i₂ m) i₀ ≠ 0 := by
            simpa [h02] using hd0
          rw [hcoeff_b, ite_eq_right hsub_ne, add_zero]
        · rw [ite_eq_right hle2, add_zero]
    rw [hEq, Ideal.span_insert]
    exact Submodule.add_mem_sup (Ideal.mem_span_singleton.mpr ⟨a, rfl⟩)
      (Ideal.mem_span_singleton.mpr ⟨b, rfl⟩)

/-- Over any commutative ring $R$ and pairwise distinct coordinates $i_0, i_1, i_2 \in \sigma$,
multiplication by $X_{i_1}$ is regular modulo $(X_{i_0}, X_{i_2}^m)$: if
$X_{i_1} \varphi \in (X_{i_0}, X_{i_2}^m)$, then $\varphi \in (X_{i_0}, X_{i_2}^m)$. -/
theorem MvPowerSeries.mem_span_X_X_pow_of_X_mul_mem {R σ : Type*} [CommRing R] {i₀ i₁ i₂ : σ}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) (m : ℕ) {φ : MvPowerSeries σ R}
    (h : MvPowerSeries.X i₁ * φ ∈
      Ideal.span {(MvPowerSeries.X i₀ : MvPowerSeries σ R), MvPowerSeries.X i₂ ^ m}) :
    φ ∈ Ideal.span {(MvPowerSeries.X i₀ : MvPowerSeries σ R), MvPowerSeries.X i₂ ^ m} := by
  classical
  rw [MvPowerSeries.mem_span_X_X_pow_iff h02] at h ⊢
  intro d hd0 hdm
  have hd'0 : ((Finsupp.single i₁ 1 : σ →₀ ℕ) + d) i₀ = 0 := by
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne h01, hd0, zero_add]
  have hd'm : ((Finsupp.single i₁ 1 : σ →₀ ℕ) + d) i₂ < m := by
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm h12), zero_add]
    exact hdm
  have h0 := h (Finsupp.single i₁ 1 + d) hd'0 hd'm
  rwa [MvPowerSeries.X, MvPowerSeries.coeff_add_monomial_mul, one_mul] at h0

/-- Over any commutative ring $R$ and finite variable set $\sigma$, any power series
$\varphi \in R\llbracket X_j \rrbracket_{j \in \sigma}$ with vanishing constant coefficient
decomposes as $\varphi = (\varphi - \varphi_1) + \varphi_1$ with
$\varphi_1 \in (\{X_j \mid j \ne i_0\})$ and $\varphi - \varphi_1 \in (X_{i_0})$. -/
theorem MvPowerSeries.exists_mem_span_X_ne_sub_mem_span_X_of_constantCoeff_eq_zero {R σ : Type*}
    [CommRing R] [Finite σ] (i₀ : σ) {φ : MvPowerSeries σ R}
    (hφ : MvPowerSeries.constantCoeff φ = 0) :
    ∃ φ₁ ∈ Ideal.span {ψ : MvPowerSeries σ R | ∃ j : σ, j ≠ i₀ ∧ ψ = MvPowerSeries.X j},
      φ - φ₁ ∈ Ideal.span {(MvPowerSeries.X i₀ : MvPowerSeries σ R)} := by
  have hmem : φ ∈ Ideal.span (Set.range (MvPowerSeries.X (R := R) (σ := σ))) := by
    rwa [← MvPowerSeries.ker_constantCoeff_eq_span_range_X, RingHom.mem_ker]
  have hset : Set.range (MvPowerSeries.X (R := R) (σ := σ)) =
      insert (MvPowerSeries.X i₀)
        {ψ : MvPowerSeries σ R | ∃ j : σ, j ≠ i₀ ∧ ψ = MvPowerSeries.X j} := by
    ext ψ
    constructor
    · rintro ⟨j, rfl⟩
      by_cases hj : j = i₀
      · exact Or.inl (hj ▸ rfl)
      · exact Or.inr ⟨j, hj, rfl⟩
    · rintro (rfl | ⟨j, _, rfl⟩)
      · exact ⟨i₀, rfl⟩
      · exact ⟨j, rfl⟩
  rw [hset, Ideal.span_insert, Submodule.mem_sup] at hmem
  rcases hmem with ⟨u, hu, φ₁, hφ₁, hsum⟩
  exact ⟨φ₁, hφ₁, by rwa [← hsum, add_sub_cancel_right]⟩

/-- Over a field $k$ and finite variable set $\sigma$, any
$\varphi \in \mathfrak{m} \subseteq k\llbracket X_j \rrbracket_{j \in \sigma}$ decomposes as
$\varphi = (\varphi - \varphi_1) + \varphi_1$ with $\varphi_1 \in (\{X_j \mid j \ne i_0\})$ and
$\varphi - \varphi_1 \in (X_{i_0})$. -/
theorem MvPowerSeries.exists_mem_span_X_ne_sub_mem_span_X {k σ : Type*} [Field k] [Finite σ]
    (i₀ : σ) {φ : MvPowerSeries σ k} (hφ : φ ∈ maximalIdeal (MvPowerSeries σ k)) :
    ∃ φ₁ ∈ Ideal.span {ψ : MvPowerSeries σ k | ∃ j : σ, j ≠ i₀ ∧ ψ = MvPowerSeries.X j},
      φ - φ₁ ∈ Ideal.span {(MvPowerSeries.X i₀ : MvPowerSeries σ k)} := by
  refine MvPowerSeries.exists_mem_span_X_ne_sub_mem_span_X_of_constantCoeff_eq_zero i₀ ?_
  have hm := MvPowerSeries.mem_maximalIdeal_iff_constantCoeff.mp hφ
  rwa [maximalIdeal_eq_bot, Ideal.mem_bot] at hm

/-- Over a field $k$, if $i_0, i_1, i_2 \in \sigma$ cover $\sigma$, then any
$\varphi \in \mathfrak{m} \subseteq k\llbracket X_j \rrbracket_{j \in \sigma}$ admits
$\varphi_1 \in (X_{i_1}, X_{i_2})$ with $\varphi - \varphi_1 \in (X_{i_0})$. -/
theorem MvPowerSeries.exists_mem_span_X_X_sub_mem_span_X {k σ : Type*} [Field k]
    {i₀ i₁ i₂ : σ} (hcov : ∀ j : σ, j = i₀ ∨ j = i₁ ∨ j = i₂)
    {φ : MvPowerSeries σ k} (hφ : φ ∈ maximalIdeal (MvPowerSeries σ k)) :
    ∃ φ₁ ∈ Ideal.span {(MvPowerSeries.X i₁ : MvPowerSeries σ k), MvPowerSeries.X i₂},
      φ - φ₁ ∈ Ideal.span {(MvPowerSeries.X i₀ : MvPowerSeries σ k)} := by
  have hfin : Finite σ := by
    refine Finite.of_surjective (fun t : Fin 3 ↦ match t with | 0 => i₀ | 1 => i₁ | 2 => i₂) ?_
    intro j
    rcases hcov j with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  rcases MvPowerSeries.exists_mem_span_X_ne_sub_mem_span_X i₀ hφ with ⟨φ₁, hφ₁, hsub⟩
  refine ⟨φ₁, Ideal.span_mono ?_ hφ₁, hsub⟩
  rintro _ ⟨j, hj0, rfl⟩
  rcases hcov j with rfl | rfl | rfl
  · exact absurd rfl hj0
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ rfl

end MvPowerSeriesCoordinateIdealMembership

end
