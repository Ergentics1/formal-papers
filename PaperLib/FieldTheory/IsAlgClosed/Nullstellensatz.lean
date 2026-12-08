module

public import PaperLib.AlgebraicGeometry.Variety.AffineZariski
public import PaperLib.RingTheory.Nullstellensatz.Rabinowitsch
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Topology.Irreducible
public import TauCeti.RingTheory.MvPolynomial.ZariskiClosure

import PaperLib.RingTheory.Jacobian.ZariskiTangent
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.Jacobson.Artinian
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# Affine Nullstellensatz, Zariski Topology, Maximal Spectrum, and Zero-Dimensional Quotients

This module develops Hilbert's affine Nullstellensatz, the Zariski topology, the maximal-spectrum
bijection, irreducible decompositions, and zero-dimensional quotient point counts on `σ → K` over
a field extension `K / k`, building on `Mathlib.RingTheory.Nullstellensatz`,
`TauCeti.RingTheory.Nullstellensatz`, `TauCeti.RingTheory.MvPolynomial.ZariskiClosure`, and
`PaperLib.RingTheory.Jacobian.ZariskiTangent`.

1. **Weak and strong Nullstellensatz, Rabinowitsch criterion, and characterization of
   `IsAlgClosed`**: nonemptiness of zero loci of proper ideals, algebraic and geometric
   Rabinowitsch criteria, generator-set consistency, finite linear-combination / Bézout
   certificates, and the characterization of `IsAlgClosed` via nonemptiness of zero loci.
2. **Point vanishing ideals and maximal-spectrum bijection**: coordinate-shift generators
   `vanishingIdeal K {x} = Ideal.span {X i - C (x i)}` (reusing
   `PaperLib.RingTheory.Jacobian.ZariskiTangent`) and the canonical bijection
   `MvPolynomial.maximalSpectrumEquiv : (σ → K) ≃ MaximalSpectrum (MvPolynomial σ K)`.
3. **Ideal–variety lattice rules and explicit Zariski topology**: arbitrary-field laws for
   `MvPolynomial.zeroLocus`, `MvPolynomial.vanishingIdeal`, and `MvPolynomial.zariskiClosure`, the
   non-instance topology `MvPolynomial.relZariskiTopology` bridged to `MvPolynomial.zariskiClosure`,
   and the equivalence between Zariski irreducibility of `S` and primality of
   `vanishingIdeal k S`.
4. **Strong Nullstellensatz correspondence and minimal-prime decomposition**: radical comparisons,
   pointwise radical membership, the order isomorphism `radicalIdealOrderIsoZariskiClosed`,
   finiteness of `I.minimalPrimes`, and finite decomposition into Zariski-closed irreducible
   components.
5. **Zero-dimensional quotients and exact radical point count**: `zeroLocusEquivAlgHom`,
   Dedekind's bound `ncard_zeroLocus_le_finrank`, Zariski's lemma
   `IsMaximal.finiteDimensional_quotient`, `finiteDimensional_quotient_iff_finite_zeroLocus`, and
   exact equality `ncard_zeroLocus_eq_finrank_of_isRadical`.
6. **Non-vacuity and separating witnesses**: non-closedness of `{x | x i₀ ≠ 0}` over infinite
   fields, exact radical count over `ℂ[X₀, X₁]`, multiplicity gap for `(X₀ ^ 2)` over `ℂ`, and
   real counterexamples over `ℝ`.

## Main declarations

- `MvPolynomial.mem_radical_iff_one_mem_map_rename_some_sup`,
  `MvPolynomial.zeroLocus_nonempty_iff`, `MvPolynomial.mem_radical_iff_forall_aeval_eq_zero`,
  `MvPolynomial.mem_radical_iff_forall_eval_eq_zero`,
  `MvPolynomial.mem_radical_iff_zeroLocus_map_rename_some_sup_eq_empty`,
  `MvPolynomial.exists_aeval_eq_zero_iff_one_notMem_span`,
  `MvPolynomial.forall_exists_aeval_ne_zero_iff_one_mem_span`,
  `MvPolynomial.not_exists_aeval_eq_zero_iff_exists_linearCombination_eq_one`,
  `MvPolynomial.forall_exists_eval_ne_zero_iff_exists_finset_sum_eq_one`,
  `IsAlgClosed.iff_forall_zeroLocus_nonempty_fin_one`,
  `IsAlgClosed.iff_forall_zeroLocus_nonempty`.
- `MvPolynomial.vanishingIdeal_singleton_eq_ker_eval`,
  `MvPolynomial.vanishingIdeal_singleton_eq_span`,
  `MvPolynomial.vanishingIdeal_singleton_injective`,
  `MvPolynomial.maximalSpectrumEquiv`,
  `MvPolynomial.maximalSpectrumEquiv_apply_asIdeal`,
  `MvPolynomial.maximalSpectrumEquiv_apply_asIdeal_eq_span`,
  `MvPolynomial.vanishingIdeal_singleton_maximalSpectrumEquiv_symm`,
  `MvPolynomial.maximalSpectrumEquiv_symm_apply_eq_iff`,
  `MvPolynomial.zeroLocus_asIdeal_eq_singleton`,
  `MvPolynomial.mem_asIdeal_iff_eval_symm_eq_zero`, `MvPolynomial.X_sub_C_mem_asIdeal_iff`
  (reusing `zeroLocus_vanishingIdeal_singleton` from
  `PaperLib.RingTheory.Nullstellensatz.Rabinowitsch`).
- `MvPolynomial.vanishingIdeal_zeroLocus_vanishingIdeal`,
  `MvPolynomial.zeroLocus_vanishingIdeal_union`,
  `MvPolynomial.zeroLocus_eq_biUnion_minimalPrimes` (reusing `zeroLocus_{sup,iSup,sSup,inf,mul}`,
  `vanishingIdeal_{union,iUnion}`, and `zariskiClosure_union` from
  `PaperLib.AlgebraicGeometry.Variety.AffineZariski`, and `zeroLocus_{pow,radical}`,
  `vanishingIdeal_isRadical`, and `zeroLocus_vanishingIdeal_zeroLocus` from
  `PaperLib.RingTheory.Nullstellensatz.Rabinowitsch`).
- `MvPolynomial.relZariskiTopology`, `MvPolynomial.isClosed_relZariskiTopology_iff`,
  `MvPolynomial.isClosed_zeroLocus_relZariskiTopology`,
  `MvPolynomial.isClosed_relZariskiTopology_iff_exists_zeroLocus`,
  `MvPolynomial.isOpen_relZariskiTopology_iff`, `MvPolynomial.closure_relZariskiTopology_eq`,
  `MvPolynomial.isClosed_relZariskiTopology_iff_isClosed_zariskiClosure`,
  `MvPolynomial.closure_relZariskiTopology_eq_zariskiClosure`,
  `MvPolynomial.dense_relZariskiTopology_iff_zariskiClosure_eq_univ`,
  `MvPolynomial.isIrreducible_relZariskiTopology_iff_isPrime_vanishingIdeal`.
- `MvPolynomial.finite_minimalPrimes`, `MvPolynomial.radical_le_radical_iff_zeroLocus_subset`,
  `MvPolynomial.radical_eq_radical_iff_zeroLocus_eq`,
  `MvPolynomial.vanishingIdeal_zeroLocus_eq_self_iff`,
  `MvPolynomial.zeroLocus_eq_univ_iff_eq_bot`, `MvPolynomial.radicalIdealOrderIsoZariskiClosed`,
  `MvPolynomial.radicalIdealOrderIsoZariskiClosed_apply`,
  `MvPolynomial.radicalIdealOrderIsoZariskiClosed_symm_apply`,
  `MvPolynomial.coe_ofDual_radicalIdealOrderIsoZariskiClosed_apply`,
  `MvPolynomial.coe_radicalIdealOrderIsoZariskiClosed_symm_apply`,
  `MvPolynomial.isIrreducible_zeroLocus_iff_isPrime_radical`,
  `MvPolynomial.IsPrime.isIrreducible_zeroLocus`,
  `MvPolynomial.isClosed_and_isIrreducible_zeroLocus_of_mem_minimalPrimes`.
- `MvPolynomial.zeroLocusEquivAlgHom`, `MvPolynomial.zeroLocusEquivAlgHom_apply_coe`,
  `MvPolynomial.zeroLocusEquivAlgHom_symm_comp_mkₐ`,
  `MvPolynomial.zeroLocusEquivAlgHom_symm_apply_mk`,
  `MvPolynomial.finite_zeroLocus_of_finiteDimensional`, `MvPolynomial.ncard_zeroLocus_le_finrank`,
  `MvPolynomial.IsMaximal.finiteDimensional_quotient`,
  `MvPolynomial.finiteDimensional_quotient_iff_finite_zeroLocus`,
  `MvPolynomial.ncard_zeroLocus_eq_finrank_of_isRadical`.
- `MvPolynomial.not_isClosed_relZariskiTopology_coord_ne_zero`,
  `MvPolynomial.complex_fin2_radical_zeroLocus_ncard_eq_finrank`,
  `MvPolynomial.complex_fin1_sq_zeroLocus_ncard_lt_finrank`,
  `MvPolynomial.real_sum_sq_add_one_zeroLocus_empty`.
-/

@[expose] public section

open Ideal
open scoped Topology

noncomputable section

namespace MvPolynomial

/-! ### Weak & Strong Nullstellensatz and Rabinowitsch criterion -/

section RabinowitschRing

variable {R σ : Type*} [CommRing R]

/-- **Algebraic Rabinowitsch criterion**: a polynomial `f : MvPolynomial σ R` belongs to the
radical of an ideal `I` if and only if `1` belongs to
`I.map (rename some) ⊔ Ideal.span {rename some f * X none - 1}` in `MvPolynomial (Option σ) R`. -/
theorem mem_radical_iff_one_mem_map_rename_some_sup (I : Ideal (MvPolynomial σ R))
    (f : MvPolynomial σ R) :
    f ∈ I.radical ↔
      (1 : MvPolynomial (Option σ) R) ∈
        I.map (rename some) ⊔ Ideal.span {rename some f * X none - 1} := by
  have h1 :
      (1 : MvPolynomial σ R) ∈
        (I.map (rename some) ⊔ Ideal.span {rename some f * X none - 1}).comap
          (rename (R := R) some) ↔
      (1 : MvPolynomial (Option σ) R) ∈
        I.map (rename some) ⊔ Ideal.span {rename some f * X none - 1} := by
    simp [Ideal.mem_comap]
  rw [← h1, Ideal.mem_comap_rename_some_map_rename_some_sup_span_iff, Ideal.mem_radical_iff]
  simp only [mul_one]

end RabinowitschRing

section WeakStrongNullstellensatz

variable {k K σ : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed K] [Finite σ]

/-- **Weak Nullstellensatz (nonemptiness form)**: for an algebraically closed extension `K / k`
and finite `σ`, the affine zero locus in `σ → K` of an ideal `I` of `MvPolynomial σ k` is
nonempty if and only if `I ≠ ⊤`. -/
theorem zeroLocus_nonempty_iff (I : Ideal (MvPolynomial σ k)) :
    (zeroLocus K I).Nonempty ↔ I ≠ ⊤ := by
  rw [Set.nonempty_iff_ne_empty, ne_eq, zeroLocus_eq_empty_iff]

/-- **Strong Nullstellensatz (pointwise radical membership over extensions)**: for algebraically
closed `K / k` and finite `σ`, `p ∈ I.radical` iff `aeval x p = 0` for all `x ∈ zeroLocus K I`. -/
theorem mem_radical_iff_forall_aeval_eq_zero (I : Ideal (MvPolynomial σ k))
    (p : MvPolynomial σ k) :
    p ∈ I.radical ↔ ∀ x ∈ zeroLocus K I, aeval x p = 0 := by
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := K) I, mem_vanishingIdeal_iff]

/-- **Geometric Rabinowitsch criterion**: `f ∈ I.radical` if and only if the lifted ideal
`I.map (rename some) ⊔ Ideal.span {rename some f * X none - 1}` has empty zero locus in
`Option σ → K`. -/
theorem mem_radical_iff_zeroLocus_map_rename_some_sup_eq_empty (I : Ideal (MvPolynomial σ k))
    (f : MvPolynomial σ k) :
    f ∈ I.radical ↔
      zeroLocus K (I.map (rename some) ⊔ Ideal.span {rename some f * X none - 1}) = ∅ := by
  rw [zeroLocus_eq_empty_iff, Ideal.eq_top_iff_one, mem_radical_iff_one_mem_map_rename_some_sup]

/-- **Weak Nullstellensatz (consistency criterion)**: `S ⊆ MvPolynomial σ k` admits a common zero
in `σ → K` if and only if `1 ∉ Ideal.span S`. -/
theorem exists_aeval_eq_zero_iff_one_notMem_span (S : Set (MvPolynomial σ k)) :
    (∃ x : σ → K, ∀ p ∈ S, aeval x p = 0) ↔ (1 : MvPolynomial σ k) ∉ Ideal.span S := by
  rw [← Ideal.eq_top_iff_one, ← ne_eq, ← zeroLocus_nonempty_iff (K := K), zeroLocus_span]
  rfl

/-- **Weak Nullstellensatz (inconsistency certificate)**: `S ⊆ MvPolynomial σ k` has no common
zero in `σ → K` if and only if `1 ∈ Ideal.span S`. -/
theorem forall_exists_aeval_ne_zero_iff_one_mem_span (S : Set (MvPolynomial σ k)) :
    (∀ x : σ → K, ∃ p ∈ S, aeval x p ≠ 0) ↔ (1 : MvPolynomial σ k) ∈ Ideal.span S := by
  rw [← Ideal.eq_top_iff_one, span_eq_top_iff_forall_exists_aeval_ne_zero (K := K)]

/-- **Nullstellensatz linear-combination criterion**: a finite family `f : ι → MvPolynomial σ k`
has no common zero in `σ → K` if and only if there exist `g : ι → MvPolynomial σ k` satisfying
`∑ i, g i * f i = 1`. -/
theorem not_exists_aeval_eq_zero_iff_exists_linearCombination_eq_one {ι : Type*} [Fintype ι]
    (f : ι → MvPolynomial σ k) :
    (¬ ∃ x : σ → K, ∀ i, aeval x (f i) = 0) ↔
      ∃ g : ι → MvPolynomial σ k, ∑ i, g i * f i = 1 := by
  have hrange :
      (∃ x : σ → K, ∀ p ∈ Set.range f, aeval x p = 0) ↔
        ∃ x : σ → K, ∀ i, aeval x (f i) = 0 := by
    simp only [Set.forall_mem_range]
  rw [← hrange, exists_aeval_eq_zero_iff_one_notMem_span (K := K), not_not,
    Ideal.mem_span_range_iff_exists_fun]

end WeakStrongNullstellensatz

section WeakStrongSameField

variable {K σ : Type*} [Field K] [IsAlgClosed K] [Finite σ]

/-- **Strong Nullstellensatz (pointwise radical membership)**: over an algebraically closed field
`K` with finite `σ`, `p ∈ I.radical` iff `eval x p = 0` for every `x ∈ zeroLocus K I`. -/
theorem mem_radical_iff_forall_eval_eq_zero (I : Ideal (MvPolynomial σ K)) (p : MvPolynomial σ K) :
    p ∈ I.radical ↔ ∀ x ∈ zeroLocus K I, eval x p = 0 := by
  simpa only [aeval_eq_eval] using
    mem_radical_iff_forall_aeval_eq_zero (k := K) (K := K) I p

/-- **Weak Nullstellensatz (explicit Bézout certificate)**: over an algebraically closed field `K`
with finite `σ`, `S ⊆ MvPolynomial σ K` has no common zero in `σ → K` iff `1` is a finite
`MvPolynomial σ K`-linear combination of elements of `S`. -/
theorem forall_exists_eval_ne_zero_iff_exists_finset_sum_eq_one {S : Set (MvPolynomial σ K)} :
    (∀ x : σ → K, ∃ p ∈ S, eval x p ≠ 0) ↔
      ∃ (t : Finset S) (c : S → MvPolynomial σ K), ∑ p ∈ t, c p * p.1 = 1 := by
  have hmem : (∀ x : σ → K, ∃ p ∈ S, eval x p ≠ 0) ↔ (1 : MvPolynomial σ K) ∈ Ideal.span S := by
    simpa only [aeval_eq_eval] using
      forall_exists_aeval_ne_zero_iff_one_mem_span (k := K) (K := K) S
  rw [hmem]
  constructor
  · intro h1
    obtain ⟨n, f, g, hsum⟩ := Submodule.mem_span_set'.mp h1
    classical
    refine ⟨Finset.univ.image g, fun p ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ g i = p), f i, ?_⟩
    have hcongr :
        ∑ p ∈ Finset.univ.image g, (∑ i ∈ Finset.univ.filter (fun i ↦ g i = p), f i) * p.1 =
          ∑ p ∈ Finset.univ.image g,
            ∑ i ∈ Finset.univ.filter (fun i ↦ g i = p), f i * (g i).1 := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [(Finset.mem_filter.mp hi).2]
    rw [hcongr,
      Finset.sum_fiberwise_of_maps_to (fun i _ ↦ Finset.mem_image_of_mem g (Finset.mem_univ i))]
    simpa only [smul_eq_mul] using hsum
  · rintro ⟨t, c, hsum⟩
    rw [← hsum]
    exact Ideal.sum_mem _ fun p _ ↦ Ideal.mul_mem_left _ (c p) (Ideal.subset_span p.2)

end WeakStrongSameField

end MvPolynomial

namespace IsAlgClosed

/-- **Nullstellensatz characterization of algebraically closed fields (univariate form)**: a field
`K` is algebraically closed iff every proper ideal of `MvPolynomial (Fin 1) K` has a nonempty zero
locus in `Fin 1 → K`. -/
theorem iff_forall_zeroLocus_nonempty_fin_one (K : Type*) [Field K] :
    IsAlgClosed K ↔
      ∀ (I : Ideal (MvPolynomial (Fin 1) K)), I ≠ ⊤ → (MvPolynomial.zeroLocus K I).Nonempty := by
  refine ⟨fun _ I hI ↦ (MvPolynomial.zeroLocus_nonempty_iff I).mpr hI, fun h ↦ ?_⟩
  refine IsAlgClosed.of_exists_root K fun p _ hp ↦ ?_
  let φ : Polynomial K →ₐ[K] MvPolynomial (Fin 1) K :=
    Polynomial.aeval (MvPolynomial.X (0 : Fin 1))
  let ψ : MvPolynomial (Fin 1) K →ₐ[K] Polynomial K :=
    MvPolynomial.aeval (fun _ : Fin 1 ↦ Polynomial.X)
  have hψφ : ψ.comp φ = AlgHom.id K (Polynomial K) := by
    apply Polynomial.algHom_ext; simp [φ, ψ]
  have hI_ne_top : Ideal.span ({φ p} : Set (MvPolynomial (Fin 1) K)) ≠ ⊤ := by
    intro htop
    have hunit : IsUnit (φ p) := Ideal.span_singleton_eq_top.mp htop
    have hpunit : IsUnit p := by
      have hmap : IsUnit (ψ (φ p)) := hunit.map ψ
      rwa [show ψ (φ p) = p from DFunLike.congr_fun hψφ p] at hmap
    exact hp.not_isUnit hpunit
  obtain ⟨x, hx⟩ := h _ hI_ne_top
  refine ⟨x 0, ?_⟩
  have hx0 : MvPolynomial.aeval x (φ p) = 0 :=
    (MvPolynomial.mem_zeroLocus_iff.mp hx) (φ p) (Ideal.subset_span (Set.mem_singleton _))
  have hcomp : (MvPolynomial.aeval x).comp φ = Polynomial.aeval (x 0) := by
    apply Polynomial.algHom_ext; simp [φ]
  have heval : Polynomial.aeval (x 0) p = 0 := by rw [← hcomp]; exact hx0
  rwa [Polynomial.coe_aeval_eq_eval] at heval

/-- **Nullstellensatz characterization of algebraically closed fields**: a field `K` is
algebraically closed iff for every `n : ℕ` and every proper ideal `I` of `MvPolynomial (Fin n) K`,
the zero locus `MvPolynomial.zeroLocus K I` is nonempty. -/
theorem iff_forall_zeroLocus_nonempty (K : Type*) [Field K] :
    IsAlgClosed K ↔
      ∀ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) K)),
        I ≠ ⊤ → (MvPolynomial.zeroLocus K I).Nonempty :=
  ⟨fun _ _ I hI ↦ (MvPolynomial.zeroLocus_nonempty_iff I).mpr hI,
    fun h ↦ (iff_forall_zeroLocus_nonempty_fin_one K).mpr (h 1)⟩

end IsAlgClosed

namespace MvPolynomial

/-! ### Point vanishing ideals and maximal-spectrum bijection -/

section PointIdeal

variable {K σ : Type*} [Field K]

/-- The vanishing ideal of a singleton `{x}` in `MvPolynomial σ K` equals `RingHom.ker (eval x)`.
-/
theorem vanishingIdeal_singleton_eq_ker_eval (x : σ → K) :
    vanishingIdeal K ({x} : Set (σ → K)) = RingHom.ker (eval x) := by
  ext f
  rw [mem_vanishingIdeal_singleton_iff, RingHom.mem_ker, aeval_eq_eval]

/-- The vanishing ideal of a singleton `{x}` in `MvPolynomial σ K` is generated by the linear
coordinate shifts `X i - C (x i)`. -/
theorem vanishingIdeal_singleton_eq_span (x : σ → K) :
    vanishingIdeal K ({x} : Set (σ → K)) = Ideal.span (Set.range fun i : σ ↦ X i - C (x i)) := by
  rw [vanishingIdeal_singleton_eq_ker_eval, ← pointVanishingIdeal_def,
    pointVanishingIdeal_eq_span_X_sub_C]

/-- Distinct points in `σ → K` have distinct vanishing ideals. -/
theorem vanishingIdeal_singleton_injective :
    Function.Injective (fun x : σ → K ↦ vanishingIdeal K {x}) := by
  intro x y hxy
  dsimp only at hxy
  ext i
  have hmem : X i - C (x i) ∈ vanishingIdeal K {y} := by
    rw [← hxy, mem_vanishingIdeal_singleton_iff]; simp
  have h0 := (mem_vanishingIdeal_singleton_iff y _).mp hmem
  simp only [map_sub, aeval_X, aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
    sub_eq_zero] at h0
  exact h0.symm

end PointIdeal

section MaximalSpectrumEquiv

variable {K σ : Type*} [Field K] [IsAlgClosed K] [Finite σ]

variable (K σ) in
/-- **Maximal spectrum bijection**: over an algebraically closed field `K` and finite `σ`, affine
points `x : σ → K` correspond bijectively to maximal ideals of `MvPolynomial σ K` via
`x ↦ vanishingIdeal K {x} = Ideal.span {X i - C (x i) | i : σ}`. -/
def maximalSpectrumEquiv : (σ → K) ≃ MaximalSpectrum (MvPolynomial σ K) :=
  Equiv.ofBijective
    (fun x : σ → K ↦ ⟨vanishingIdeal K {x}, inferInstance⟩)
    ⟨fun _ _ h ↦ vanishingIdeal_singleton_injective (congrArg MaximalSpectrum.asIdeal h),
      fun M ↦ by
        obtain ⟨x, hx⟩ := eq_vanishingIdeal_singleton_of_isMaximal K M.isMaximal
        exact ⟨x, MaximalSpectrum.ext hx.symm⟩⟩

/-- The underlying ideal of `maximalSpectrumEquiv K σ x` is the point vanishing ideal
`vanishingIdeal K {x}`. -/
@[simp]
theorem maximalSpectrumEquiv_apply_asIdeal (x : σ → K) :
    (maximalSpectrumEquiv K σ x).asIdeal = vanishingIdeal K {x} :=
  rfl

/-- The maximal ideal associated to `x : σ → K` is generated by `X i - C (x i)`. -/
theorem maximalSpectrumEquiv_apply_asIdeal_eq_span (x : σ → K) :
    (maximalSpectrumEquiv K σ x).asIdeal =
      Ideal.span (Set.range fun i : σ ↦ X i - C (x i)) :=
  vanishingIdeal_singleton_eq_span x

/-- The point vanishing ideal of `(maximalSpectrumEquiv K σ).symm M` equals `M.asIdeal`. -/
@[simp]
theorem vanishingIdeal_singleton_maximalSpectrumEquiv_symm
    (M : MaximalSpectrum (MvPolynomial σ K)) :
    vanishingIdeal K {(maximalSpectrumEquiv K σ).symm M} = M.asIdeal :=
  congrArg MaximalSpectrum.asIdeal ((maximalSpectrumEquiv K σ).apply_symm_apply M)

/-- A maximal ideal `M` corresponds to `x : σ → K` under `maximalSpectrumEquiv` if and only if
`M.asIdeal = vanishingIdeal K {x}`. -/
theorem maximalSpectrumEquiv_symm_apply_eq_iff
    {M : MaximalSpectrum (MvPolynomial σ K)} {x : σ → K} :
    (maximalSpectrumEquiv K σ).symm M = x ↔ M.asIdeal = vanishingIdeal K {x} := by
  rw [Equiv.symm_apply_eq, MaximalSpectrum.ext_iff, maximalSpectrumEquiv_apply_asIdeal]

/-- The zero locus of a maximal ideal `M` of `MvPolynomial σ K` is the singleton of its
corresponding affine point `(maximalSpectrumEquiv K σ).symm M`. -/
theorem zeroLocus_asIdeal_eq_singleton (M : MaximalSpectrum (MvPolynomial σ K)) :
    zeroLocus K M.asIdeal = {(maximalSpectrumEquiv K σ).symm M} := by
  rw [← vanishingIdeal_singleton_maximalSpectrumEquiv_symm M, zeroLocus_vanishingIdeal_singleton]

/-- Membership in a maximal ideal `M` is equivalent to vanishing at the corresponding affine point
`(maximalSpectrumEquiv K σ).symm M`. -/
theorem mem_asIdeal_iff_eval_symm_eq_zero (M : MaximalSpectrum (MvPolynomial σ K))
    (p : MvPolynomial σ K) :
    p ∈ M.asIdeal ↔ eval ((maximalSpectrumEquiv K σ).symm M) p = 0 := by
  rw [← vanishingIdeal_singleton_maximalSpectrumEquiv_symm M, mem_vanishingIdeal_singleton_iff,
    aeval_eq_eval]

/-- The linear shift `X i - C c` belongs to a maximal ideal `M` if and only if the `i`-th
coordinate of `(maximalSpectrumEquiv K σ).symm M` equals `c`. -/
theorem X_sub_C_mem_asIdeal_iff (M : MaximalSpectrum (MvPolynomial σ K)) (i : σ) (c : K) :
    X i - C c ∈ M.asIdeal ↔ (maximalSpectrumEquiv K σ).symm M i = c := by
  rw [mem_asIdeal_iff_eval_symm_eq_zero]; simp [sub_eq_zero]

end MaximalSpectrumEquiv

/-! ### Ideal–variety lattice rules and explicit Zariski topology -/

section IdealAndZariski

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {σ : Type*}

/-- Applying `vanishingIdeal k ∘ zeroLocus K` twice collapses to once. -/
@[simp]
theorem vanishingIdeal_zeroLocus_vanishingIdeal (S : Set (σ → K)) :
    vanishingIdeal k (zeroLocus K (vanishingIdeal k S)) = vanishingIdeal k S := by
  rw [← zariskiClosure_apply, vanishingIdeal_zariskiClosure]

/-- The Zariski closure operator distributes over binary unions without assuming algebraic
closedness of `K` or finiteness of `σ`. -/
theorem zeroLocus_vanishingIdeal_union (S T : Set (σ → K)) :
    zeroLocus K (vanishingIdeal k (S ∪ T)) =
      zeroLocus K (vanishingIdeal k S) ∪ zeroLocus K (vanishingIdeal k T) := by
  rw [vanishingIdeal_union, zeroLocus_inf]

/-- Every affine zero locus decomposes as the union of zero loci of its minimal prime ideals. -/
theorem zeroLocus_eq_biUnion_minimalPrimes (I : Ideal (MvPolynomial σ k)) :
    zeroLocus K I = ⋃ P ∈ I.minimalPrimes, zeroLocus K P := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (Set.iUnion₂_subset fun P hP ↦ ?_)
  · have hle : I ≤ vanishingIdeal k {x} :=
      le_zeroLocus_iff_le_vanishingIdeal.mp (Set.singleton_subset_iff.mpr hx)
    obtain ⟨P, hP, hPx⟩ := Ideal.exists_minimalPrimes_le hle
    exact Set.mem_biUnion hP <|
      Set.singleton_subset_iff.mp (le_zeroLocus_iff_le_vanishingIdeal.mpr hPx)
  · exact zeroLocus_anti_mono hP.1.2

end IdealAndZariski

section ZariskiTopology

/-- The Zariski topology on `σ → K` relative to `k`-polynomials, given explicitly as a
`TopologicalSpace` via the closed sets `{V : Set (σ → K) | zeroLocus K (vanishingIdeal k V) = V}`.
Kept as a non-instance `def` so it never conflicts with product topologies on `σ → K`. -/
@[instance_reducible]
def relZariskiTopology (k K σ : Type*) [Field k] [Field K] [Algebra k K] :
    TopologicalSpace (σ → K) :=
  TopologicalSpace.ofClosed {V : Set (σ → K) | zeroLocus K (vanishingIdeal k V) = V}
    (by rw [Set.mem_ofPred_eq, vanishingIdeal_empty (k := k), zeroLocus_top (K := K)]; rfl)
    (fun A hA ↦ by
      rw [Set.mem_ofPred_eq]
      refine Set.Subset.antisymm ?_ (zeroLocus_vanishingIdeal_le _)
      refine Set.subset_sInter fun U hU ↦ ?_
      have hZU := zeroLocus_anti_mono (K := K)
        (vanishingIdeal_anti_mono (k := k) (Set.sInter_subset_of_mem hU))
      exact hZU.trans_eq (hA hU))
    (fun A hA B hB ↦ by
      rw [Set.mem_ofPred_eq] at hA hB ⊢
      rw [zeroLocus_vanishingIdeal_union, hA, hB])

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {σ : Type*}

/-- A subset `V ⊆ (σ → K)` is closed in `relZariskiTopology k K σ` if and only if
`zeroLocus K (vanishingIdeal k V) = V`. -/
theorem isClosed_relZariskiTopology_iff {V : Set (σ → K)} :
    IsClosed[relZariskiTopology k K σ] V ↔ zeroLocus K (vanishingIdeal k V) = V := by
  let instTop : TopologicalSpace (σ → K) := relZariskiTopology k K σ
  rw [← isOpen_compl_iff]
  change Vᶜᶜ ∈ {W : Set (σ → K) | zeroLocus K (vanishingIdeal k W) = W} ↔ _
  rw [compl_compl, Set.mem_ofPred_eq]

/-- Every affine zero locus `zeroLocus K I` is closed in `relZariskiTopology k K σ`. -/
@[simp]
theorem isClosed_zeroLocus_relZariskiTopology (I : Ideal (MvPolynomial σ k)) :
    IsClosed[relZariskiTopology k K σ] (zeroLocus K I) :=
  isClosed_relZariskiTopology_iff.mpr (zeroLocus_vanishingIdeal_zeroLocus I)

/-- A subset `V ⊆ (σ → K)` is closed in `relZariskiTopology k K σ` if and only if it is the affine
zero locus of some ideal in `MvPolynomial σ k`. -/
theorem isClosed_relZariskiTopology_iff_exists_zeroLocus {V : Set (σ → K)} :
    IsClosed[relZariskiTopology k K σ] V ↔ ∃ I : Ideal (MvPolynomial σ k), V = zeroLocus K I :=
  ⟨fun hV ↦ ⟨vanishingIdeal k V, (isClosed_relZariskiTopology_iff.mp hV).symm⟩,
    fun ⟨I, hI⟩ ↦ hI ▸ isClosed_zeroLocus_relZariskiTopology I⟩

/-- A subset `U ⊆ (σ → K)` is open in `relZariskiTopology k K σ` if and only if it is the complement
of an affine zero locus `zeroLocus K I`. -/
theorem isOpen_relZariskiTopology_iff {U : Set (σ → K)} :
    IsOpen[relZariskiTopology k K σ] U ↔ ∃ I : Ideal (MvPolynomial σ k), U = (zeroLocus K I)ᶜ := by
  rw [← @isClosed_compl_iff _ (relZariskiTopology k K σ),
    isClosed_relZariskiTopology_iff_exists_zeroLocus]
  exact ⟨fun ⟨I, hI⟩ ↦ ⟨I, compl_inj_iff.mp (by simp [hI])⟩,
    fun ⟨I, hI⟩ ↦ ⟨I, by simp [hI]⟩⟩

/-- Topological closure in `relZariskiTopology k K σ` equals `zeroLocus K (vanishingIdeal k S)`. -/
@[simp]
theorem closure_relZariskiTopology_eq (S : Set (σ → K)) :
    closure[relZariskiTopology k K σ] S = zeroLocus K (vanishingIdeal k S) := by
  let instTop : TopologicalSpace (σ → K) := relZariskiTopology k K σ
  refine Set.Subset.antisymm ?_ ?_
  · exact (isClosed_zeroLocus_relZariskiTopology (K := K)
        (vanishingIdeal k S)).closure_subset_iff.mpr
      (zeroLocus_vanishingIdeal_le S)
  · rw [← isClosed_relZariskiTopology_iff.mp isClosed_closure]
    exact zeroLocus_anti_mono (vanishingIdeal_anti_mono subset_closure)

/-- A subset `V ⊆ (σ → K)` is closed in `relZariskiTopology k K σ` if and only if it is closed
for `MvPolynomial.zariskiClosure k`. -/
theorem isClosed_relZariskiTopology_iff_isClosed_zariskiClosure {V : Set (σ → K)} :
    IsClosed[relZariskiTopology k K σ] V ↔ (zariskiClosure k).IsClosed V := by
  rw [isClosed_relZariskiTopology_iff_exists_zeroLocus, zariskiClosure_isClosed_iff]
  exact ⟨fun ⟨I, hI⟩ ↦ ⟨I, hI.symm⟩, fun ⟨I, hI⟩ ↦ ⟨I, hI.symm⟩⟩

/-- Topological closure in `relZariskiTopology k K σ` equals `MvPolynomial.zariskiClosure k`. -/
theorem closure_relZariskiTopology_eq_zariskiClosure (S : Set (σ → K)) :
    closure[relZariskiTopology k K σ] S = zariskiClosure k S := by
  rw [closure_relZariskiTopology_eq, zariskiClosure_apply]

/-- A subset `S ⊆ (σ → K)` is dense in `relZariskiTopology k K σ` if and only if its Zariski
closure `MvPolynomial.zariskiClosure k S` equals `Set.univ`. -/
theorem dense_relZariskiTopology_iff_zariskiClosure_eq_univ {S : Set (σ → K)} :
    @Dense (σ → K) (relZariskiTopology k K σ) S ↔ zariskiClosure k S = Set.univ := by
  let instTop : TopologicalSpace (σ → K) := relZariskiTopology k K σ
  rw [dense_iff_closure_eq, closure_relZariskiTopology_eq_zariskiClosure]

/-- A subset `S ⊆ (σ → K)` is Zariski-irreducible if and only if `vanishingIdeal k S` is prime
in `MvPolynomial σ k`, without assuming `[IsAlgClosed K]` or `[Finite σ]`. -/
theorem isIrreducible_relZariskiTopology_iff_isPrime_vanishingIdeal {S : Set (σ → K)} :
    @IsIrreducible (σ → K) (relZariskiTopology k K σ) S ↔ (vanishingIdeal k S).IsPrime := by
  let instTop : TopologicalSpace (σ → K) := relZariskiTopology k K σ
  rw [Ideal.isPrime_iff, IsIrreducible, Set.nonempty_iff_ne_empty]
  refine and_congr ?_ ?_
  · constructor
    · intro hne htop
      apply hne
      rw [Set.eq_empty_iff_forall_notMem]
      intro x hx
      have h1 : (1 : MvPolynomial σ k) ∈ vanishingIdeal k S := htop.symm ▸ Submodule.mem_top
      exact one_ne_zero (map_one (aeval (R := k) x) ▸ h1 x hx)
    · intro hnt hempty; exact hnt (hempty.symm ▸ vanishingIdeal_empty)
  · rw [isPreirreducible_iff_isClosed_union_isClosed]
    constructor
    · intro h p q hpq
      have hz1 : IsClosed[relZariskiTopology k K σ] (zeroLocus K (Ideal.span {p})) :=
        isClosed_zeroLocus_relZariskiTopology _
      have hz2 : IsClosed[relZariskiTopology k K σ] (zeroLocus K (Ideal.span {q})) :=
        isClosed_zeroLocus_relZariskiTopology _
      have hsub : S ⊆ zeroLocus K (Ideal.span {p}) ∪ zeroLocus K (Ideal.span {q}) := by
        intro x hx
        have hmul : aeval x p * aeval x q = 0 := by simpa [map_mul] using hpq x hx
        rcases mul_eq_zero.mp hmul with hp0 | hq0
        · exact Or.inl (by simp [zeroLocus_span, hp0])
        · exact Or.inr (by simp [zeroLocus_span, hq0])
      rcases h _ _ hz1 hz2 hsub with hS1 | hS2
      · exact Or.inl (fun x hx ↦ by simpa [zeroLocus_span] using hS1 hx)
      · exact Or.inr (fun x hx ↦ by simpa [zeroLocus_span] using hS2 hx)
    · intro h z₁ z₂ hz₁ hz₂ hsub
      rw [isClosed_relZariskiTopology_iff] at hz₁ hz₂
      rw [← hz₁, ← hz₂, ← zeroLocus_mul, le_zeroLocus_iff_le_vanishingIdeal] at hsub
      have hsub' : vanishingIdeal k z₁ * vanishingIdeal k z₂ ≤ vanishingIdeal k S := hsub
      by_contra hnot
      rw [not_or] at hnot
      have h1 : ¬ vanishingIdeal k z₁ ≤ vanishingIdeal k S := fun hle ↦
        hnot.1 (hz₁ ▸ le_zeroLocus_iff_le_vanishingIdeal.mpr hle)
      have h2 : ¬ vanishingIdeal k z₂ ≤ vanishingIdeal k S := fun hle ↦
        hnot.2 (hz₂ ▸ le_zeroLocus_iff_le_vanishingIdeal.mpr hle)
      rw [IsConcreteLE.not_le_iff_exists] at h1 h2
      obtain ⟨p, hp1, hpS⟩ := h1
      obtain ⟨q, hq2, hqS⟩ := h2
      rcases h (hsub' (Ideal.mul_mem_mul hp1 hq2)) with hp | hq
      · exact hpS hp
      · exact hqS hq

end ZariskiTopology

/-! ### Strong Nullstellensatz correspondence and minimal-prime decomposition -/

section StrongNullstellensatz

section MinimalPrimes

variable {k : Type*} [Field k] {σ : Type*} [Finite σ]

/-- Every ideal of `MvPolynomial σ k` has only finitely many minimal prime ideals when `σ` is
finite. -/
theorem finite_minimalPrimes (I : Ideal (MvPolynomial σ k)) : I.minimalPrimes.Finite :=
  Ideal.finite_minimalPrimes_of_isNoetherianRing (MvPolynomial σ k) I

end MinimalPrimes

section Comparisons

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed K]
variable {σ : Type*} [Finite σ]

/-- Inclusion of radicals of ideals in `MvPolynomial σ k` corresponds contravariantly to
inclusion of their affine zero loci over an algebraically closed extension `K`. -/
theorem radical_le_radical_iff_zeroLocus_subset (I J : Ideal (MvPolynomial σ k)) :
    I.radical ≤ J.radical ↔ zeroLocus K J ⊆ zeroLocus K I := by
  constructor
  · intro hle
    rw [← zeroLocus_radical I, ← zeroLocus_radical J]
    exact zeroLocus_anti_mono hle
  · intro hsub
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K) I,
      ← vanishingIdeal_zeroLocus_eq_radical (K := K) J]
    exact vanishingIdeal_anti_mono hsub

/-- Equality of radicals corresponds to equality of affine zero loci over an algebraically closed
extension `K`. -/
theorem radical_eq_radical_iff_zeroLocus_eq (I J : Ideal (MvPolynomial σ k)) :
    I.radical = J.radical ↔ zeroLocus K I = zeroLocus K J := by
  simp only [le_antisymm_iff, radical_le_radical_iff_zeroLocus_subset (K := K), and_comm]

/-- Over an algebraically closed extension `K / k` with finite `σ`,
`vanishingIdeal k (zeroLocus K I) = I` if and only if `I` is a radical ideal. -/
theorem vanishingIdeal_zeroLocus_eq_self_iff (I : Ideal (MvPolynomial σ k)) :
    vanishingIdeal k (zeroLocus K I) = I ↔ I.IsRadical := by
  rw [vanishingIdeal_zeroLocus_eq_radical (K := K), Ideal.radical_eq_iff]

/-- An ideal of `MvPolynomial σ k` vanishes identically on `σ → K` if and only if it is `⊥`. -/
theorem zeroLocus_eq_univ_iff_eq_bot (I : Ideal (MvPolynomial σ k)) :
    zeroLocus K I = Set.univ ↔ I = ⊥ := by
  rw [← Set.top_eq_univ, ← zeroLocus_bot (k := k) (K := K),
    ← radical_eq_radical_iff_zeroLocus_eq (K := K) I ⊥,
    radical_bot_of_isReduced (R := MvPolynomial σ k)]
  exact ⟨fun h ↦ eq_bot_iff.mpr (Ideal.le_radical.trans_eq h), fun h ↦ by simp [h]⟩

/-- An affine zero locus `zeroLocus K I` is Zariski-irreducible if and only if `I.radical` is a
prime ideal. -/
theorem isIrreducible_zeroLocus_iff_isPrime_radical (I : Ideal (MvPolynomial σ k)) :
    @IsIrreducible (σ → K) (relZariskiTopology k K σ) (zeroLocus K I) ↔ I.radical.IsPrime := by
  rw [isIrreducible_relZariskiTopology_iff_isPrime_vanishingIdeal,
    vanishingIdeal_zeroLocus_eq_radical]

/-- The affine zero locus of any prime ideal is Zariski-irreducible over an algebraically closed
extension `K` when `σ` is finite. -/
theorem IsPrime.isIrreducible_zeroLocus (P : Ideal (MvPolynomial σ k)) [hP : P.IsPrime] :
    @IsIrreducible (σ → K) (relZariskiTopology k K σ) (zeroLocus K P) := by
  rw [isIrreducible_zeroLocus_iff_isPrime_radical, hP.radical]; exact hP

/-- Every minimal prime over `I` defines a Zariski-closed and Zariski-irreducible component of
`zeroLocus K I`. -/
theorem isClosed_and_isIrreducible_zeroLocus_of_mem_minimalPrimes (I : Ideal (MvPolynomial σ k))
    {P : Ideal (MvPolynomial σ k)} (hP : P ∈ I.minimalPrimes) :
    IsClosed[relZariskiTopology k K σ] (zeroLocus K P) ∧
      @IsIrreducible (σ → K) (relZariskiTopology k K σ) (zeroLocus K P) :=
  ⟨isClosed_zeroLocus_relZariskiTopology P, by
    have : P.IsPrime := hP.1.1
    exact IsPrime.isIrreducible_zeroLocus P⟩

end Comparisons

/-- The Nullstellensatz order isomorphism between radical ideals of `MvPolynomial σ k` and the
order dual of Zariski-closed subsets of `σ → K`. -/
def radicalIdealOrderIsoZariskiClosed (k K σ : Type*) [Field k] [Field K] [Algebra k K]
    [IsAlgClosed K] [Finite σ] :
    {I : Ideal (MvPolynomial σ k) // I.IsRadical} ≃o
      ({V : Set (σ → K) // zeroLocus K (vanishingIdeal k V) = V})ᵒᵈ where
  toFun I := OrderDual.toDual ⟨zeroLocus K I.1, zeroLocus_vanishingIdeal_zeroLocus I.1⟩
  invFun V := ⟨vanishingIdeal k (OrderDual.ofDual V).1, vanishingIdeal_isRadical _⟩
  left_inv I := Subtype.ext ((vanishingIdeal_zeroLocus_eq_radical I.1).trans I.2.radical)
  right_inv V := OrderDual.ofDual.injective (Subtype.ext (OrderDual.ofDual V).2)
  map_rel_iff' {I J} := by
    change zeroLocus K J.1 ≤ zeroLocus K I.1 ↔ I.1 ≤ J.1
    rw [← radical_le_radical_iff_zeroLocus_subset (K := K) I.1 J.1, I.2.radical, J.2.radical]

section OrderIsoAPI

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed K]
variable {σ : Type*} [Finite σ]

/-- Forward map of `radicalIdealOrderIsoZariskiClosed` sends a radical ideal `I` to its affine
zero locus in the dual order. -/
@[simp]
theorem radicalIdealOrderIsoZariskiClosed_apply
    (I : {I : Ideal (MvPolynomial σ k) // I.IsRadical}) :
    radicalIdealOrderIsoZariskiClosed k K σ I =
      OrderDual.toDual ⟨zeroLocus K I.1, zeroLocus_vanishingIdeal_zeroLocus I.1⟩ :=
  rfl

/-- Inverse map of `radicalIdealOrderIsoZariskiClosed` sends a Zariski-closed set `V` to its
vanishing ideal `vanishingIdeal k V`. -/
@[simp]
theorem radicalIdealOrderIsoZariskiClosed_symm_apply
    (V : ({V : Set (σ → K) // zeroLocus K (vanishingIdeal k V) = V})ᵒᵈ) :
    (radicalIdealOrderIsoZariskiClosed k K σ).symm V =
      ⟨vanishingIdeal k (OrderDual.ofDual V).1, vanishingIdeal_isRadical _⟩ :=
  rfl

/-- The underlying set of `radicalIdealOrderIsoZariskiClosed k K σ I` is `zeroLocus K I.1`. -/
theorem coe_ofDual_radicalIdealOrderIsoZariskiClosed_apply
    (I : {I : Ideal (MvPolynomial σ k) // I.IsRadical}) :
    (OrderDual.ofDual (radicalIdealOrderIsoZariskiClosed k K σ I)).1 = zeroLocus K I.1 :=
  rfl

/-- The underlying ideal of `(radicalIdealOrderIsoZariskiClosed k K σ).symm V` is
`vanishingIdeal k (OrderDual.ofDual V).1`. -/
theorem coe_radicalIdealOrderIsoZariskiClosed_symm_apply
    (V : ({V : Set (σ → K) // zeroLocus K (vanishingIdeal k V) = V})ᵒᵈ) :
    ((radicalIdealOrderIsoZariskiClosed k K σ).symm V : Ideal (MvPolynomial σ k)) =
      vanishingIdeal k (OrderDual.ofDual V).1 :=
  rfl

end OrderIsoAPI

end StrongNullstellensatz

/-! ### Zero-dimensional quotients and exact radical point count -/

section ZeroDimQuotient

section General

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {σ : Type*}

variable (K) in
/-- Canonical bijection between `k`-algebra homomorphisms `(MvPolynomial σ k ⧸ I →ₐ[k] K)` and
the affine zero locus `zeroLocus K I`. -/
def zeroLocusEquivAlgHom (I : Ideal (MvPolynomial σ k)) :
    (MvPolynomial σ k ⧸ I →ₐ[k] K) ≃ zeroLocus K I where
  toFun φ := ⟨fun i ↦ φ (Ideal.Quotient.mk I (X i)), fun p hp ↦ by
    have hcomp : aeval (fun i ↦ φ (Ideal.Quotient.mk I (X i))) =
        φ.comp (Ideal.Quotient.mkₐ k I) := by ext i; simp [Ideal.Quotient.mkₐ_eq_mk]
    rw [hcomp, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      (Ideal.Quotient.eq_zero_iff_mem).2 hp, map_zero]⟩
  invFun x := Ideal.Quotient.liftₐ I (aeval x.1) (fun p hp ↦ x.2 p hp)
  left_inv φ := by
    apply Ideal.Quotient.algHom_ext
    ext i
    have hcomp := Ideal.Quotient.liftₐ_comp I (aeval fun j ↦ φ (Ideal.Quotient.mk I (X j)))
      (fun p hp ↦ by
        have ha : aeval (fun j ↦ φ (Ideal.Quotient.mk I (X j))) =
            φ.comp (Ideal.Quotient.mkₐ k I) := by ext j; simp [Ideal.Quotient.mkₐ_eq_mk]
        rw [ha, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
          (Ideal.Quotient.eq_zero_iff_mem).2 hp, map_zero])
    exact (AlgHom.congr_fun hcomp (X i)).trans (by simp [Ideal.Quotient.mkₐ_eq_mk])
  right_inv x := by
    ext i
    have hcomp := Ideal.Quotient.liftₐ_comp I (aeval x.1) (fun p hp ↦ x.2 p hp)
    simpa [Ideal.Quotient.mkₐ_eq_mk] using AlgHom.congr_fun hcomp (X i)

/-- The `i`-th coordinate of `zeroLocusEquivAlgHom K I φ` is `φ (Ideal.Quotient.mk I (X i))`. -/
@[simp]
theorem zeroLocusEquivAlgHom_apply_coe (I : Ideal (MvPolynomial σ k))
    (φ : MvPolynomial σ k ⧸ I →ₐ[k] K) (i : σ) :
    (zeroLocusEquivAlgHom K I φ : σ → K) i = φ (Ideal.Quotient.mk I (X i)) :=
  rfl

/-- Precomposing `(zeroLocusEquivAlgHom K I).symm x` with `Ideal.Quotient.mkₐ k I` recovers
polynomial evaluation `aeval x.1`. -/
theorem zeroLocusEquivAlgHom_symm_comp_mkₐ (I : Ideal (MvPolynomial σ k)) (x : zeroLocus K I) :
    ((zeroLocusEquivAlgHom K I).symm x).comp (Ideal.Quotient.mkₐ k I) = aeval x.1 :=
  Ideal.Quotient.liftₐ_comp I (aeval x.1) (fun p hp ↦ x.2 p hp)

/-- Evaluating `(zeroLocusEquivAlgHom K I).symm x` on the quotient class of `p` equals
`aeval x.1 p`. -/
@[simp]
theorem zeroLocusEquivAlgHom_symm_apply_mk (I : Ideal (MvPolynomial σ k)) (x : zeroLocus K I)
    (p : MvPolynomial σ k) :
    (zeroLocusEquivAlgHom K I).symm x (Ideal.Quotient.mk I p) = aeval x.1 p :=
  AlgHom.congr_fun (zeroLocusEquivAlgHom_symm_comp_mkₐ I x) p

/-- Whenever `MvPolynomial σ k ⧸ I` is finite-dimensional over `k`, its affine zero locus
`zeroLocus K I` is finite. -/
theorem finite_zeroLocus_of_finiteDimensional (I : Ideal (MvPolynomial σ k))
    [FiniteDimensional k (MvPolynomial σ k ⧸ I)] :
    (zeroLocus K I).Finite := by
  have : Finite ((MvPolynomial σ k ⧸ I) →ₐ[k] K) := inferInstance
  exact Finite.of_equiv _ (zeroLocusEquivAlgHom K I)

/-- Dedekind's bound: when `MvPolynomial σ k ⧸ I` is finite-dimensional over `k`, the cardinality
of `zeroLocus K I` is at most `Module.finrank k (MvPolynomial σ k ⧸ I)`. -/
theorem ncard_zeroLocus_le_finrank (I : Ideal (MvPolynomial σ k))
    [FiniteDimensional k (MvPolynomial σ k ⧸ I)] :
    (zeroLocus K I).ncard ≤ Module.finrank k (MvPolynomial σ k ⧸ I) := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (zeroLocusEquivAlgHom K I).symm]
  exact card_algHom_le_finrank k (MvPolynomial σ k ⧸ I) K

end General

section FiniteVariables

variable {k : Type*} [Field k] {σ : Type*} [Finite σ]

/-- Zariski's lemma for multivariate polynomial quotients: the quotient by any maximal ideal
`m ⊆ MvPolynomial σ k` is finite-dimensional over `k` when `σ` is finite. -/
theorem IsMaximal.finiteDimensional_quotient {m : Ideal (MvPolynomial σ k)} [m.IsMaximal] :
    FiniteDimensional k (MvPolynomial σ k ⧸ m) := by
  let instField : Field (MvPolynomial σ k ⧸ m) := Ideal.Quotient.field m
  exact finite_of_finite_type_of_isJacobsonRing k (MvPolynomial σ k ⧸ m)

end FiniteVariables

section FiniteCriterion

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed K]
variable {σ : Type*} [Finite σ]

/-- Nullstellensatz finiteness characterization: when `K` is algebraically closed and `σ` is
finite, `MvPolynomial σ k ⧸ I` is finite-dimensional over `k` if and only if `zeroLocus K I` is
finite. -/
theorem finiteDimensional_quotient_iff_finite_zeroLocus (I : Ideal (MvPolynomial σ k)) :
    FiniteDimensional k (MvPolynomial σ k ⧸ I) ↔ (zeroLocus K I).Finite := by
  refine ⟨fun _ ↦ finite_zeroLocus_of_finiteDimensional I, fun hfin ↦ ?_⟩
  let A := MvPolynomial σ k ⧸ I
  have hex : ∀ m : {m : Ideal A // m.IsMaximal},
      ∃ φ : A →ₐ[k] K, ∀ a : A, φ a = 0 ↔ a ∈ m.1 := by
    rintro ⟨m, hm⟩
    let instField : Field (A ⧸ m) := Ideal.Quotient.field m
    have hfinm : Module.Finite k (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
    have : Algebra.IsAlgebraic k (A ⧸ m) := Algebra.IsAlgebraic.of_finite k (A ⧸ m)
    let ι : (A ⧸ m) →ₐ[k] K := IsAlgClosed.lift
    refine ⟨ι.comp (Ideal.Quotient.mkₐ k m), fun a ↦ ?_⟩
    rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
    refine ⟨fun h ↦ (Ideal.Quotient.eq_zero_iff_mem).1 (ι.injective (h.trans (map_zero ι).symm)),
      fun ha ↦ by rw [(Ideal.Quotient.eq_zero_iff_mem).2 ha, map_zero]⟩
  choose φ hφ using hex
  let injMax : {m : Ideal A // m.IsMaximal} → zeroLocus K I :=
    fun m ↦ zeroLocusEquivAlgHom K I (φ m)
  have hinj : Function.Injective injMax := by
    intro m₁ m₂ heq
    have hφeq : φ m₁ = φ m₂ := (zeroLocusEquivAlgHom K I).injective heq
    apply Subtype.ext; ext a; rw [← hφ m₁ a, ← hφ m₂ a, hφeq]
  have hfinMax : ({m : Ideal A | m.IsMaximal}).Finite := by
    have : Finite (zeroLocus K I) := hfin
    exact Finite.of_injective injMax hinj
  have hkrull : Ring.KrullDimLE 0 A := by
    rw [Ring.krullDimLE_zero_iff]
    intro p hp
    let S : Set (Ideal A) := {m : Ideal A | p ≤ m ∧ m.IsMaximal}
    have hSfin : S.Finite := hfinMax.subset fun m hm ↦ hm.2
    have hjac : sInf S = p := p.radical_eq_jacobson.symm.trans hp.radical
    obtain ⟨m, hm, hmp⟩ := (hp.inf_le' (s := hSfin.toFinset) (f := id)).mp
      (by simpa only [Finset.inf_id_eq_sInf, Set.Finite.coe_toFinset] using hjac.le)
    rw [Set.Finite.mem_toFinset] at hm
    exact (le_antisymm hm.1 hmp) ▸ hm.2
  exact (Module.finite_iff_krullDimLE_zero k A).mpr hkrull

end FiniteCriterion

section RadicalPointCount

variable {k : Type*} [Field k] [IsAlgClosed k] {σ : Type*} [Finite σ]

/-- For a radical ideal `I ⊆ MvPolynomial σ k` with finite zero locus over an algebraically closed
field `k`, the cardinality of `zeroLocus k I` equals `Module.finrank k (MvPolynomial σ k ⧸ I)`. -/
theorem ncard_zeroLocus_eq_finrank_of_isRadical (I : Ideal (MvPolynomial σ k)) (hI : I.IsRadical)
    (hfin : (zeroLocus k I).Finite) :
    (zeroLocus k I).ncard = Module.finrank k (MvPolynomial σ k ⧸ I) := by
  have : FiniteDimensional k (MvPolynomial σ k ⧸ I) :=
    (finiteDimensional_quotient_iff_finite_zeroLocus (K := k) I).2 hfin
  refine le_antisymm (ncard_zeroLocus_le_finrank I) ?_
  let ev : (MvPolynomial σ k ⧸ I) →ₗ[k] (zeroLocus k I → k) :=
    { toFun := fun a x ↦ (zeroLocusEquivAlgHom k I).symm x a
      map_add' := fun a b ↦ by ext x; exact map_add _ a b
      map_smul' := fun c a ↦ by ext x; exact map_smul _ c a }
  have hev : Function.Injective ev := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hpvan : p ∈ vanishingIdeal k (zeroLocus k I) := by
      intro x hx
      simpa [ev, zeroLocusEquivAlgHom_symm_apply_mk] using congr_fun ha ⟨x, hx⟩
    rw [vanishingIdeal_zeroLocus_eq_radical, hI.radical] at hpvan
    exact (Ideal.Quotient.eq_zero_iff_mem).2 hpvan
  let instFintype : Fintype (zeroLocus k I) := hfin.fintype
  have hle : Module.finrank k (MvPolynomial σ k ⧸ I) ≤ Module.finrank k (zeroLocus k I → k) :=
    LinearMap.finrank_le_finrank_of_injective hev
  rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at hle
  exact hle

end RadicalPointCount

end ZeroDimQuotient

/-! ### Non-vacuity and separating witnesses -/

section Witnesses

/-- Over any infinite field `K`, the open coordinate complement `{x : σ → K | x i₀ ≠ 0}` is not
Zariski-closed. -/
theorem not_isClosed_relZariskiTopology_coord_ne_zero {K σ : Type*} [Field K] [Infinite K]
    (i₀ : σ) :
    ¬ IsClosed[relZariskiTopology K K σ] {x : σ → K | x i₀ ≠ 0} := by
  classical
  intro hV
  have hmem : (0 : σ → K) ∈ zeroLocus K (vanishingIdeal K {x : σ → K | x i₀ ≠ 0}) :=
    mem_zeroLocus_vanishingIdeal_of_forall_add_smul_mem (v := Pi.single i₀ (1 : K)) fun t ht ↦ by
      simpa [Pi.single_eq_same] using ht
  rw [isClosed_relZariskiTopology_iff.mp hV] at hmem
  exact hmem rfl

private lemma quotient_mk_eq_C_add_C_mul_X_zero {R : Type*} [CommRing R] {n : ℕ}
    {I : Ideal (MvPolynomial (Fin (n + 1)) R)} {c : R}
    (hX : ∀ i : Fin (n + 1), Ideal.Quotient.mk I (X i) = Ideal.Quotient.mk I (X 0))
    (hsq : Ideal.Quotient.mk I (X 0 ^ 2) = Ideal.Quotient.mk I (C c))
    (p : MvPolynomial (Fin (n + 1)) R) :
    ∃ u v : R, Ideal.Quotient.mk I p = Ideal.Quotient.mk I (C u + C v * X 0) := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨a, 0, by simp [C_0]⟩
  | add p q hp hq =>
      obtain ⟨u₁, v₁, hp'⟩ := hp; obtain ⟨u₂, v₂, hq'⟩ := hq
      refine ⟨u₁ + u₂, v₁ + v₂, ?_⟩
      rw [map_add, hp', hq', ← map_add]
      exact congrArg (Ideal.Quotient.mk I) (by simp only [map_add]; ring)
  | mul_X p i hp =>
      obtain ⟨u, v, hp'⟩ := hp
      refine ⟨v * c, u, ?_⟩
      calc Ideal.Quotient.mk I (p * X i)
        _ = Ideal.Quotient.mk I p * Ideal.Quotient.mk I (X i) := map_mul _ _ _
        _ = Ideal.Quotient.mk I (C u + C v * X 0) * Ideal.Quotient.mk I (X 0) := by rw [hp', hX]
        _ = Ideal.Quotient.mk I (C u * X 0 + C v * X 0 ^ 2) := by
            rw [← map_mul]; exact congrArg (Ideal.Quotient.mk I) (by ring)
        _ = Ideal.Quotient.mk I (C u * X 0) +
              Ideal.Quotient.mk I (C v) * Ideal.Quotient.mk I (X 0 ^ 2) := by
            rw [map_add]; rfl
        _ = Ideal.Quotient.mk I (C u * X 0) +
              Ideal.Quotient.mk I (C v) * Ideal.Quotient.mk I (C c) := by rw [hsq]
        _ = Ideal.Quotient.mk I (C (v * c) + C u * X 0) := by
            rw [← map_mul, ← map_add]
            exact congrArg (Ideal.Quotient.mk I) (by rw [← C_mul]; ring)

private noncomputable def twoDimQuotientAlgEquiv {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] {n : ℕ} {I : Ideal (MvPolynomial (Fin (n + 1)) R)} {c : R}
    (e₀ : A) (f₁ f₂ : A → R)
    (hrecomp : ∀ x : A, algebraMap R A (f₁ x) + algebraMap R A (f₂ x) * e₀ = x)
    (hf₁ : ∀ u v : R, f₁ (algebraMap R A u + algebraMap R A v * e₀) = u)
    (hf₂ : ∀ u v : R, f₂ (algebraMap R A u + algebraMap R A v * e₀) = v)
    (hX : ∀ i : Fin (n + 1), Ideal.Quotient.mk I (X i) = Ideal.Quotient.mk I (X 0))
    (hsq : Ideal.Quotient.mk I (X 0 ^ 2) = Ideal.Quotient.mk I (C c))
    (hIΦ : ∀ p ∈ I, aeval (R := R) (fun _ : Fin (n + 1) ↦ e₀) p = 0) :
    (MvPolynomial (Fin (n + 1)) R ⧸ I) ≃ₐ[R] A := by
  let Φ : MvPolynomial (Fin (n + 1)) R →ₐ[R] A := aeval fun _ ↦ e₀
  let φ : (MvPolynomial (Fin (n + 1)) R ⧸ I) →ₐ[R] A := Ideal.Quotient.liftₐ I Φ hIΦ
  let ψ : A → MvPolynomial (Fin (n + 1)) R ⧸ I :=
    fun x ↦ Ideal.Quotient.mk I (C (f₁ x) + C (f₂ x) * X 0)
  have hleft : Function.LeftInverse ψ φ := by
    intro a
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨u, v, huv⟩ := quotient_mk_eq_C_add_C_mul_X_zero hX hsq p
    rw [huv]
    have hval : φ (Ideal.Quotient.mk I (C u + C v * X 0)) =
        algebraMap R A u + algebraMap R A v * e₀ :=
      (AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp I Φ hIΦ) _).trans (by simp [Φ])
    dsimp [ψ]; rw [hval, hf₁ u v, hf₂ u v]
  have hright : Function.RightInverse ψ φ := by
    intro x
    have hval : φ (ψ x) = algebraMap R A (f₁ x) + algebraMap R A (f₂ x) * e₀ :=
      (AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp I Φ hIΦ) _).trans (by simp [Φ])
    rw [hval, hrecomp]
  exact AlgEquiv.ofBijective φ ⟨hleft.injective, hright.surjective⟩

/-- Over `ℂ[X₀, X₁]`, `I = (X₀ ^ 2 - 1, X₁ - X₀)` is radical, has zero locus
`{![1, 1], ![-1, -1]}`, and satisfies `(zeroLocus ℂ I).ncard = 2 = finrank ℂ (ℂ[X₀, X₁] ⧸ I)`. -/
theorem complex_fin2_radical_zeroLocus_ncard_eq_finrank :
    let I : Ideal (MvPolynomial (Fin 2) ℂ) := Ideal.span {X 0 ^ 2 - 1, X 1 - X 0}
    I.IsRadical ∧ zeroLocus ℂ I = {![(1 : ℂ), 1], ![(-1 : ℂ), -1]} ∧
      (zeroLocus ℂ I).ncard = 2 ∧
      Module.finrank ℂ (MvPolynomial (Fin 2) ℂ ⧸ I) = 2 := by
  intro I
  have hZ : zeroLocus ℂ I = {![(1 : ℂ), 1], ![(-1 : ℂ), -1]} := by
    ext x
    simp only [I, zeroLocus_span, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      forall_eq_or_imp, forall_eq, map_sub, map_pow, aeval_X, map_one, sub_eq_zero]
    constructor
    · rintro ⟨hx0, hx1⟩
      rcases sq_eq_one_iff.mp hx0 with h1 | hm1
      · exact Or.inl (funext fun i ↦ by fin_cases i <;> simp [h1, hx1])
      · exact Or.inr (funext fun i ↦ by fin_cases i <;> simp [hm1, hx1])
    · rintro (rfl | rfl) <;> refine ⟨?_, ?_⟩ <;> simp
  have hcard : (zeroLocus ℂ I).ncard = 2 := by
    rw [hZ, Set.ncard_pair]; intro h; have h0 := congr_fun h 0; norm_num at h0
  have hX : ∀ i : Fin 2, Ideal.Quotient.mk I (X i) = Ideal.Quotient.mk I (X 0) := by
    intro i; fin_cases i
    · rfl
    · have hmem : X 1 - X 0 ∈ I := Ideal.subset_span (by simp)
      exact sub_eq_zero.mp (by simpa [map_sub] using (Ideal.Quotient.eq_zero_iff_mem).2 hmem)
  have hsq : Ideal.Quotient.mk I (X 0 ^ 2) = Ideal.Quotient.mk I (C 1) := by
    have hmem : X 0 ^ 2 - 1 ∈ I := Ideal.subset_span (by simp)
    simpa [map_sub, map_one, C_1] using sub_eq_zero.mp ((Ideal.Quotient.eq_zero_iff_mem).2 hmem)
  have hIΦ : ∀ p ∈ I, aeval (R := ℂ) (fun _ : Fin 2 ↦ ((1 : ℂ), (-1 : ℂ))) p = 0 := by
    intro p hp
    have hle : I ≤ RingHom.ker ((aeval (R := ℂ) (fun _ : Fin 2 ↦ ((1 : ℂ), (-1 : ℂ))) :
        MvPolynomial (Fin 2) ℂ →ₐ[ℂ] ℂ × ℂ).toRingHom) := by
      refine Ideal.span_le.mpr ?_; rintro q (rfl | rfl) <;> ext <;> norm_num
    exact hle hp
  let e : (MvPolynomial (Fin 2) ℂ ⧸ I) ≃ₐ[ℂ] ℂ × ℂ :=
    twoDimQuotientAlgEquiv ((1 : ℂ), (-1 : ℂ))
      (fun p ↦ (p.1 + p.2) / 2) (fun p ↦ (p.1 - p.2) / 2)
      (fun x ↦ Prod.ext (by simp; ring) (by simp; ring))
      (fun u v ↦ by simp; ring) (fun u v ↦ by simp) hX hsq hIΦ
  have hrad : I.IsRadical := by
    rw [Ideal.isRadical_iff_quotient_reduced]
    refine ⟨fun a ⟨n, hn⟩ ↦ ?_⟩
    have hn' : (e a) ^ n = 0 := by rw [← map_pow, hn, map_zero]
    apply e.injective; rw [map_zero]
    exact Prod.ext (eq_zero_of_pow_eq_zero (congrArg Prod.fst hn'))
      (eq_zero_of_pow_eq_zero (congrArg Prod.snd hn'))
  have hfinrank : Module.finrank ℂ (MvPolynomial (Fin 2) ℂ ⧸ I) = 2 := by
    rw [e.toLinearEquiv.finrank_eq, Module.finrank_prod, Module.finrank_self]
  exact ⟨hrad, hZ, hcard, hfinrank⟩

/-- Over `ℂ[X₀]`, `I = (X₀ ^ 2)` is non-radical with `zeroLocus ℂ I = {0}`,
`(zeroLocus ℂ I).ncard = 1`, and `Module.finrank ℂ (ℂ[X₀] ⧸ I) = 2`. -/
theorem complex_fin1_sq_zeroLocus_ncard_lt_finrank :
    let I : Ideal (MvPolynomial (Fin 1) ℂ) := Ideal.span {X 0 ^ 2}
    ¬ I.IsRadical ∧ zeroLocus ℂ I = {0} ∧ (zeroLocus ℂ I).ncard = 1 ∧
      Module.finrank ℂ (MvPolynomial (Fin 1) ℂ ⧸ I) = 2 := by
  intro I
  have hZ : zeroLocus ℂ I = {0} := by
    ext x
    simp only [I, zeroLocus_span, Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq,
      map_pow, aeval_X, sq_eq_zero_iff]
    exact ⟨fun hx ↦ funext fun i ↦ by fin_cases i; exact hx, fun h ↦ congr_fun h 0⟩
  have hcard : (zeroLocus ℂ I).ncard = 1 := by rw [hZ, Set.ncard_singleton]
  have hIΦ : ∀ p ∈ I,
      aeval (R := ℂ) (fun _ : Fin 1 ↦ (TrivSqZeroExt.inr (R := ℂ) (1 : ℂ))) p = 0 := by
    intro p hp
    have hle : I ≤ RingHom.ker
        ((aeval (R := ℂ) (fun _ : Fin 1 ↦ (TrivSqZeroExt.inr (R := ℂ) (1 : ℂ))) :
          MvPolynomial (Fin 1) ℂ →ₐ[ℂ] TrivSqZeroExt ℂ ℂ).toRingHom) := by
      refine Ideal.span_le.mpr ?_; rintro q rfl; simp [pow_two]
    exact hle hp
  have hnotrad : ¬ I.IsRadical := by
    intro hrad
    have hmem : X 0 ∈ I := hrad ⟨2, Ideal.subset_span rfl⟩
    have h0 : (TrivSqZeroExt.inr (R := ℂ) (1 : ℂ)) = 0 := by simpa using hIΦ (X 0) hmem
    have h1 := congrArg TrivSqZeroExt.snd h0; norm_num at h1
  have hX : ∀ i : Fin 1, Ideal.Quotient.mk I (X i) = Ideal.Quotient.mk I (X 0) := by
    intro i; fin_cases i; rfl
  have hsq : Ideal.Quotient.mk I (X 0 ^ 2) = Ideal.Quotient.mk I (C 0) := by
    rw [C_0, map_zero]; exact (Ideal.Quotient.eq_zero_iff_mem).2 (Ideal.subset_span rfl)
  let e : (MvPolynomial (Fin 1) ℂ ⧸ I) ≃ₐ[ℂ] TrivSqZeroExt ℂ ℂ :=
    twoDimQuotientAlgEquiv (TrivSqZeroExt.inr (R := ℂ) (1 : ℂ))
      TrivSqZeroExt.fst TrivSqZeroExt.snd
      (fun x ↦ by
        rw [TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.inl_mul_inr,
          smul_eq_mul, mul_one, TrivSqZeroExt.inl_fst_add_inr_snd_eq])
      (fun u v ↦ by simp [TrivSqZeroExt.algebraMap_eq_inl])
      (fun u v ↦ by simp [TrivSqZeroExt.algebraMap_eq_inl]) hX hsq hIΦ
  let eLin : TrivSqZeroExt ℂ ℂ ≃ₗ[ℂ] ℂ × ℂ :=
    { toFun := fun p ↦ (p.fst, p.snd)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun p ↦ TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2
      left_inv := fun p ↦ TrivSqZeroExt.inl_fst_add_inr_snd_eq p
      right_inv := fun p ↦ Prod.ext (by simp) (by simp) }
  have hfinrank : Module.finrank ℂ (MvPolynomial (Fin 1) ℂ ⧸ I) = 2 := by
    rw [(e.toLinearEquiv.trans eLin).finrank_eq, Module.finrank_prod, Module.finrank_self]
  exact ⟨hnotrad, hZ, hcard, hfinrank⟩

/-- Over `ℝ`, Nullstellensatz and the radical point count fail: `I = (X₀ ^ 2 + X₁ ^ 2 + 1)` has
`zeroLocus ℝ I = ∅` with `1 ∉ I.radical`, while `J = (X₀ ^ 2 + 1)` is maximal and radical with
`zeroLocus ℝ J = ∅` finite yet `(zeroLocus ℝ J).ncard = 0 < 2 = finrank ℝ (ℝ[X₀] ⧸ J)`. -/
theorem real_sum_sq_add_one_zeroLocus_empty :
    let I : Ideal (MvPolynomial (Fin 2) ℝ) := Ideal.span {X 0 ^ 2 + X 1 ^ 2 + 1}
    let J : Ideal (MvPolynomial (Fin 1) ℝ) := Ideal.span {X 0 ^ 2 + 1}
    zeroLocus ℝ I = ∅ ∧ (1 : MvPolynomial (Fin 2) ℝ) ∉ I.radical ∧
      J.IsMaximal ∧ J.IsRadical ∧ zeroLocus ℝ J = ∅ ∧
      (zeroLocus ℝ J).Finite ∧ (zeroLocus ℝ J).ncard = 0 ∧
      Module.finrank ℝ (MvPolynomial (Fin 1) ℝ ⧸ J) = 2 := by
  intro I J
  have hIempty : zeroLocus ℝ I = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    have hval : x 0 ^ 2 + x 1 ^ 2 + 1 = 0 := by simpa [I, zeroLocus_span] using hx
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have h1notMem : (1 : MvPolynomial (Fin 2) ℝ) ∉ I.radical := by
    rintro ⟨n, hn⟩
    rw [one_pow] at hn
    have hle : I ≤ RingHom.ker
        ((aeval (R := ℝ) ![0, Complex.I] : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] ℂ).toRingHom) := by
      refine Ideal.span_le.mpr ?_; rintro q rfl; simp
    have h0 : aeval (R := ℝ) ![0, Complex.I] (1 : MvPolynomial (Fin 2) ℝ) = 0 := hle hn
    simp at h0
  have hJempty : zeroLocus ℝ J = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    have hval : x 0 ^ 2 + 1 = 0 := by simpa [J, zeroLocus_span] using hx
    nlinarith [sq_nonneg (x 0)]
  have hJfin : (zeroLocus ℝ J).Finite := by rw [hJempty]; exact Set.finite_empty
  have hJcard : (zeroLocus ℝ J).ncard = 0 := by rw [hJempty, Set.ncard_empty]
  have hX : ∀ i : Fin 1, Ideal.Quotient.mk J (X i) = Ideal.Quotient.mk J (X 0) := by
    intro i; fin_cases i; rfl
  have hsq : Ideal.Quotient.mk J (X 0 ^ 2) = Ideal.Quotient.mk J (C (-1)) := by
    have heq := (Ideal.Quotient.eq_zero_iff_mem).2 (Ideal.subset_span rfl : X 0 ^ 2 + 1 ∈ J)
    rw [map_add, map_one] at heq; rw [map_neg, C_1]
    exact eq_neg_of_add_eq_zero_left heq
  have hJΦ : ∀ p ∈ J, aeval (R := ℝ) (fun _ : Fin 1 ↦ Complex.I) p = 0 := by
    intro p hp
    have hle : J ≤ RingHom.ker
        ((aeval (R := ℝ) (fun _ : Fin 1 ↦ Complex.I) :
          MvPolynomial (Fin 1) ℝ →ₐ[ℝ] ℂ).toRingHom) := by
      refine Ideal.span_le.mpr ?_; rintro q rfl; simp
    exact hle hp
  let e : (MvPolynomial (Fin 1) ℝ ⧸ J) ≃ₐ[ℝ] ℂ :=
    twoDimQuotientAlgEquiv Complex.I Complex.re Complex.im
      (fun z ↦ by simp [Complex.re_add_im]) (fun u v ↦ by simp) (fun u v ↦ by simp)
      hX hsq hJΦ
  have hJker : J = RingHom.ker
      ((aeval (R := ℝ) (fun _ : Fin 1 ↦ Complex.I) :
        MvPolynomial (Fin 1) ℝ →ₐ[ℝ] ℂ).toRingHom) := by
    apply le_antisymm (fun p hp ↦ hJΦ p hp)
    intro p hp
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    apply e.injective; rw [map_zero]
    change Ideal.Quotient.liftₐ J _ hJΦ (Ideal.Quotient.mk J p) = 0
    exact (AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp J _ hJΦ) p).trans hp
  have hΦsurj : Function.Surjective
      ((aeval (R := ℝ) (fun _ : Fin 1 ↦ Complex.I) :
        MvPolynomial (Fin 1) ℝ →ₐ[ℝ] ℂ).toRingHom) :=
    fun z ↦ ⟨C z.re + C z.im * X 0, by simp [Complex.re_add_im]⟩
  have hJmax : J.IsMaximal := hJker ▸ RingHom.ker_isMaximal_of_surjective _ hΦsurj
  have hJrad : J.IsRadical := hJmax.isPrime.isRadical
  have hfinrank : Module.finrank ℝ (MvPolynomial (Fin 1) ℝ ⧸ J) = 2 := by
    rw [e.toLinearEquiv.finrank_eq, Complex.finrank_real_complex]
  exact ⟨hIempty, h1notMem, hJmax, hJrad, hJempty, hJfin, hJcard, hfinrank⟩

end Witnesses

end MvPolynomial

end
