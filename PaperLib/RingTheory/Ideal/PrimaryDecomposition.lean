module

public import PaperLib.RingTheory.Ideal.Colon
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Lasker
public import Mathlib.RingTheory.Localization.AtPrime.Basic

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# P-Primary Ideals, Minimal Primary Decomposition, and Isolated-Component Uniqueness

Over a commutative semiring `R`, an ideal `Q` is `P`-primary (`Ideal.IsPPrimary Q P`) when `Q` is
primary and `Q.radical = P`. Every `P`-primary ideal is proper, has prime radical `P`, is saturated
with respect to `P.primeCompl` (`Ideal.IsPPrimary.isSaturatedBy_primeCompl`), and is closed under
finite nonempty intersections, preimages, and ring equivalences; positive powers of a maximal ideal
are primary for that maximal ideal (`Ideal.isPPrimary_pow_of_isMaximal`).

Specializing `Submodule.IsMinimalPrimaryDecomposition` (`Mathlib.RingTheory.Lasker`) to `Ideal R`
eliminates the ambient module colon via `Submodule.colon_univ`
(`Ideal.isMinimalPrimaryDecomposition_iff_ideal`) and partitions primary components into isolated
components (`Ideal.IsIsolatedComponent`) and embedded components (`Ideal.IsEmbeddedComponent`).

Constructive colon division of a `P`-primary ideal `Q` by an ideal `J` yields the tripartite
primary colon calculus (`Ideal.colon_set_eq_top_of_le`, `Ideal.IsPPrimary.colon_set_of_not_le`,
`Ideal.IsPPrimary.colon_set_eq_self_of_not_le_radical`,
`Ideal.IsPPrimary.idealSaturation_eq_self_of_not_le_radical`). Over a Noetherian commutative ring,
every ideal admits a minimal primary decomposition (`Ideal.exists_isMinimalPrimaryDecomposition`)
with `I.associatedPrimes = associatedPrimes R (R ⧸ I)`
(`Ideal.ideal_associatedPrimes_eq_quotient`). Over any commutative semiring, the radicals of any
minimal primary decomposition equal `I.associatedPrimes`
(`Ideal.image_radical_eq_associatedPrimes_ideal`), and each isolated component `Q ∈ t` attached to
`p ∈ I.minimalPrimes` equals `I.saturationBy p.primeCompl` and
`(I.map (algebraMap R S)).comap (algebraMap R S)`
(`Ideal.eq_saturationBy_primeCompl_of_mem_minimalPrimes`,
`Ideal.eq_comap_map_atPrime_of_mem_minimalPrimes`), whereas `(X^2, X Y)` in `ℚ[X, Y]` admits
distinct embedded primary components `(X^2, Y) ≠ (X^2, X + Y)`.

## Main declarations

* `Ideal.IsPPrimary`, `Ideal.IsPrime.isPPrimary_self`, `Ideal.isPPrimary_pow_of_isMaximal`,
  `Ideal.IsPPrimary.inf`, `Ideal.isPPrimary_finsetInf`, `Ideal.IsPPrimary.isSaturatedBy_primeCompl`.
* `Ideal.isMinimalPrimaryDecomposition_iff_ideal`, `Ideal.IsIsolatedComponent`,
  `Ideal.IsEmbeddedComponent`, `Ideal.IsEmbeddedComponent.exists_minimalPrimes_lt`.
* `Ideal.colon_set_eq_top_of_le`, `Ideal.IsPPrimary.colon_set_of_not_le`,
  `Ideal.IsPPrimary.colon_set_eq_self_of_not_le_radical`,
  `Ideal.IsPPrimary.idealSaturation_eq_self_of_not_le_radical`,
  `Ideal.IsPPrimary.elemSaturation_eq_self_of_notMem_radical`.
* `Ideal.exists_isMinimalPrimaryDecomposition`, `Ideal.image_radical_eq_associatedPrimes_ideal`,
  `Ideal.ideal_associatedPrimes_eq_quotient`, `Ideal.existsUnique_mem_of_mem_minimalPrimes`,
  `Ideal.eq_saturationBy_primeCompl_of_mem_minimalPrimes`,
  `Ideal.eq_comap_map_atPrime_of_mem_minimalPrimes`,
  `Ideal.eq_of_mem_isMinimalPrimaryDecomposition_of_mem_minimalPrimes`.
* `Ideal.embIdeal`, `Ideal.compIso`, `Ideal.compEmb₁`, `Ideal.compEmb₂`,
  `Ideal.exists_distinct_isMinimalPrimaryDecomposition_mvPolynomial`.
-/

@[expose] public section

namespace Ideal

/-! ### `P`-primary ideals and permanence properties -/

section PPrimary

variable {R : Type*} [CommSemiring R]

/-- An ideal `Q` of a commutative semiring `R` is `P`-primary if `Q` is primary and
`Q.radical = P`. -/
def IsPPrimary (Q P : Ideal R) : Prop := Q.IsPrimary ∧ Q.radical = P

/-- Definitional expansion of `Ideal.IsPPrimary` as `Q.IsPrimary ∧ Q.radical = P`. -/
theorem isPPrimary_def (Q P : Ideal R) : Q.IsPPrimary P = (Q.IsPrimary ∧ Q.radical = P) := rfl

/-- Simplification characterization of `Ideal.IsPPrimary`: `Q` is `P`-primary iff `Q` is primary
and `Q.radical = P`. -/
@[simp, grind =]
theorem isPPrimary_iff {Q P : Ideal R} : Q.IsPPrimary P ↔ Q.IsPrimary ∧ Q.radical = P := Iff.rfl

/-- Every `P`-primary ideal is primary. -/
theorem IsPPrimary.isPrimary {Q P : Ideal R} (h : Q.IsPPrimary P) : Q.IsPrimary := h.1

/-- The radical of a `P`-primary ideal `Q` equals `P`. -/
theorem IsPPrimary.radical_eq {Q P : Ideal R} (h : Q.IsPPrimary P) : Q.radical = P := h.2

/-- If `Q` is `P`-primary, then `P` is a prime ideal. -/
theorem IsPPrimary.isPrime {Q P : Ideal R} (h : Q.IsPPrimary P) : P.IsPrime :=
  h.2 ▸ isPrime_radical h.1

/-- Every `P`-primary ideal `Q` is contained in `P`. -/
theorem IsPPrimary.le {Q P : Ideal R} (h : Q.IsPPrimary P) : Q ≤ P := h.2 ▸ le_radical

/-- Every `P`-primary ideal is a proper ideal. -/
theorem IsPPrimary.ne_top {Q P : Ideal R} (h : Q.IsPPrimary P) : Q ≠ ⊤ := h.1.ne_top

/-- Multiplicative dichotomy for a `P`-primary ideal `Q`: `x * y ∈ Q → x ∈ Q ∨ y ∈ P`. -/
theorem IsPPrimary.mem_or_mem {Q P : Ideal R} (h : Q.IsPPrimary P) {x y : R} (hxy : x * y ∈ Q) :
    x ∈ Q ∨ y ∈ P := h.2 ▸ (isPrimary_iff.mp h.1).2 hxy

/-- Every prime ideal `P` is `P`-primary. -/
theorem IsPrime.isPPrimary_self {P : Ideal R} (hP : P.IsPrime) : P.IsPPrimary P :=
  ⟨hP.isPrimary, hP.radical⟩

/-- An ideal `P` is `P`-primary if and only if `P` is prime. -/
theorem isPPrimary_self_iff {P : Ideal R} : P.IsPPrimary P ↔ P.IsPrime :=
  ⟨IsPPrimary.isPrime, IsPrime.isPPrimary_self⟩

/-- Any ideal `Q` whose radical is a maximal ideal `P` is `P`-primary. -/
theorem isPPrimary_of_isMaximal_radical {Q P : Ideal R} (hP : P.IsMaximal) (hrad : Q.radical = P) :
    Q.IsPPrimary P := ⟨isPrimary_of_isMaximal_radical (hrad.symm ▸ hP), hrad⟩

/-- Every positive power `P ^ n` (`n ≠ 0`) of a maximal ideal `P` is `P`-primary. -/
theorem isPPrimary_pow_of_isMaximal {P : Ideal R} (hP : P.IsMaximal) {n : ℕ} (hn : n ≠ 0) :
    (P ^ n).IsPPrimary P :=
  isPPrimary_of_isMaximal_radical hP ((radical_pow P hn).trans hP.isPrime.radical)

/-- The intersection of two `P`-primary ideals is `P`-primary. -/
theorem IsPPrimary.inf {Q₁ Q₂ P : Ideal R} (h₁ : Q₁.IsPPrimary P)
    (h₂ : Q₂.IsPPrimary P) : (Q₁ ⊓ Q₂).IsPPrimary P :=
  ⟨h₁.1.inf h₂.1 (h₁.2.trans h₂.2.symm),
    (radical_inf Q₁ Q₂).trans (by rw [h₁.2, h₂.2, inf_idem])⟩

/-- The `Finset.inf` of any nonempty finite family of `P`-primary ideals is `P`-primary. -/
theorem isPPrimary_finsetInf {ι : Type*} {s : Finset ι} {f : ι → Ideal R} {P : Ideal R}
    (hs : s.Nonempty) (hf : ∀ ⦃i⦄, i ∈ s → (f i).IsPPrimary P) :
    (s.inf f).IsPPrimary P := by
  obtain ⟨i₀, hi₀⟩ := hs
  have hrad : ∀ ⦃y⦄, y ∈ s → (f y).radical = (f i₀).radical :=
    fun y hy ↦ (hf hy).2.trans (hf hi₀).2.symm
  exact ⟨isPrimary_finsetInf hi₀ (fun y hy ↦ (hf hy).1) hrad,
    (radical_finset_inf hi₀ hrad).trans (hf hi₀).2⟩

/-- Contraction of a `P`-primary ideal along a ring homomorphism `φ` is `(P.comap φ)`-primary. -/
theorem IsPPrimary.comap {S : Type*} [CommSemiring S] {Q P : Ideal S} (h : Q.IsPPrimary P)
    (φ : R →+* S) : (Q.comap φ).IsPPrimary (P.comap φ) :=
  ⟨h.1.comap φ, by rw [← comap_radical, h.2]⟩

private lemma map_ringEquiv_eq_comap_symm {S : Type*} [CommSemiring S] (e : R ≃+* S)
    (I : Ideal R) : I.map e.toRingHom = I.comap e.symm.toRingHom := (comap_symm e).symm

private lemma map_ringEquiv_inf {S : Type*} [CommSemiring S] (e : R ≃+* S) (I J : Ideal R) :
    (I ⊓ J).map e.toRingHom = I.map e.toRingHom ⊓ J.map e.toRingHom := by
  simp only [map_ringEquiv_eq_comap_symm, comap_inf]

private lemma map_ringEquiv_radical {S : Type*} [CommSemiring S] (e : R ≃+* S) (I : Ideal R) :
    (I.map e.toRingHom).radical = I.radical.map e.toRingHom := by
  simp only [map_ringEquiv_eq_comap_symm, comap_radical]

/-- Ring equivalences transport `P`-primary ideals to `(P.map e)`-primary ideals. -/
theorem IsPPrimary.map_ringEquiv {S : Type*} [CommSemiring S] {Q P : Ideal R} (h : Q.IsPPrimary P)
    (e : R ≃+* S) : (Q.map e.toRingHom).IsPPrimary (P.map e.toRingHom) := by
  rw [map_ringEquiv_eq_comap_symm, map_ringEquiv_eq_comap_symm]
  exact h.comap e.symm.toRingHom

/-- Every `P`-primary ideal `Q` is saturated with respect to `P.primeCompl`. -/
theorem IsPPrimary.isSaturatedBy_primeCompl {Q P : Ideal R} [P.IsPrime] (h : Q.IsPPrimary P) :
    Q.IsSaturatedBy P.primeCompl := by
  rw [Submodule.isSaturatedBy_def]
  intro s hs r hsr
  rw [smul_eq_mul, mul_comm] at hsr
  exact (h.mem_or_mem hsr).resolve_right hs

end PPrimary

/-! ### Ideal minimal primary decomposition and isolated vs. embedded components -/

section DecompositionDefs

variable {R : Type*} [CommSemiring R]

/-- Ideal-level characterization of `Submodule.IsMinimalPrimaryDecomposition`: `t` is a minimal
primary decomposition of `I` iff `t` intersects to `I`, every `Q ∈ t` is primary, the radicals
`Q.radical` for `Q ∈ t` are pairwise distinct, and no `Q ∈ t` contains `(t.erase Q).inf id`. -/
theorem isMinimalPrimaryDecomposition_iff_ideal {I : Ideal R} {t : Finset (Ideal R)} :
    I.IsMinimalPrimaryDecomposition t ↔
      t.inf id = I ∧ (∀ ⦃Q⦄, Q ∈ t → Q.IsPrimary) ∧
        (t : Set (Ideal R)).Pairwise (Function.onFun (· ≠ ·) Ideal.radical) ∧
        (∀ ⦃Q⦄, Q ∈ t → ¬ (t.erase Q).inf id ≤ Q) := by
  have hfun : (fun J : Ideal R ↦ (J.colon Set.univ).radical) = Ideal.radical :=
    funext fun J ↦ by rw [Submodule.colon_univ]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, hfun ▸ h3, h4⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, hfun.symm ▸ h3, h4⟩⟩

private lemma injOn_radical_of_isMinimalPrimaryDecomposition {I : Ideal R} {t : Finset (Ideal R)}
    (ht : I.IsMinimalPrimaryDecomposition t) : Set.InjOn Ideal.radical (t : Set (Ideal R)) :=
  Set.injOn_iff_pairwise_ne.mpr (isMinimalPrimaryDecomposition_iff_ideal.mp ht).2.2.1

/-- `Q` is an isolated primary component of `I` when `Q` belongs to some minimal primary
decomposition of `I` and `Q.radical ∈ I.minimalPrimes`. -/
def IsIsolatedComponent (I Q : Ideal R) : Prop :=
  (∃ t : Finset (Ideal R), I.IsMinimalPrimaryDecomposition t ∧ Q ∈ t) ∧
    Q.radical ∈ I.minimalPrimes

/-- Definitional expansion of `Ideal.IsIsolatedComponent`. -/
theorem isIsolatedComponent_def (I Q : Ideal R) :
    I.IsIsolatedComponent Q =
      ((∃ t : Finset (Ideal R), I.IsMinimalPrimaryDecomposition t ∧ Q ∈ t) ∧
        Q.radical ∈ I.minimalPrimes) := rfl

/-- Simplification characterization of `Ideal.IsIsolatedComponent`: `Q` is an isolated component of
`I` iff `Q` appears in some minimal primary decomposition of `I` and
`Q.radical ∈ I.minimalPrimes`. -/
@[simp, grind =]
theorem isIsolatedComponent_iff {I Q : Ideal R} :
    I.IsIsolatedComponent Q ↔
      (∃ t : Finset (Ideal R), I.IsMinimalPrimaryDecomposition t ∧ Q ∈ t) ∧
        Q.radical ∈ I.minimalPrimes := Iff.rfl

/-- Every isolated component of `I` appears in some minimal primary decomposition of `I`. -/
theorem IsIsolatedComponent.exists_isMinimalPrimaryDecomposition {I Q : Ideal R}
    (h : I.IsIsolatedComponent Q) :
    ∃ t : Finset (Ideal R), I.IsMinimalPrimaryDecomposition t ∧ Q ∈ t := h.1

/-- Every isolated component of `I` is primary. -/
theorem IsIsolatedComponent.isPrimary {I Q : Ideal R} (h : I.IsIsolatedComponent Q) :
    Q.IsPrimary := by
  obtain ⟨⟨_, ht, hQt⟩, _⟩ := h
  exact ht.primary hQt

/-- Every isolated component of `I` contains `I`. -/
theorem IsIsolatedComponent.le {I Q : Ideal R} (h : I.IsIsolatedComponent Q) : I ≤ Q := by
  obtain ⟨⟨_, ht, hQt⟩, _⟩ := h
  exact ht.inf_eq.symm.trans_le (Finset.inf_le hQt)

/-- The radical of an isolated component of `I` belongs to `I.minimalPrimes`. -/
theorem IsIsolatedComponent.radical_mem_minimalPrimes {I Q : Ideal R}
    (h : I.IsIsolatedComponent Q) : Q.radical ∈ I.minimalPrimes := h.2

/-- `Q` is an embedded primary component of `I` when `Q` belongs to some minimal primary
decomposition of `I` and `Q.radical ∉ I.minimalPrimes`. -/
def IsEmbeddedComponent (I Q : Ideal R) : Prop :=
  (∃ t : Finset (Ideal R), I.IsMinimalPrimaryDecomposition t ∧ Q ∈ t) ∧
    Q.radical ∉ I.minimalPrimes

/-- Definitional expansion of `Ideal.IsEmbeddedComponent`. -/
theorem isEmbeddedComponent_def (I Q : Ideal R) :
    I.IsEmbeddedComponent Q =
      ((∃ t : Finset (Ideal R), I.IsMinimalPrimaryDecomposition t ∧ Q ∈ t) ∧
        Q.radical ∉ I.minimalPrimes) := rfl

/-- Simplification characterization of `Ideal.IsEmbeddedComponent`: `Q` is an embedded component of
`I` iff `Q` appears in some minimal primary decomposition of `I` and
`Q.radical ∉ I.minimalPrimes`. -/
@[simp, grind =]
theorem isEmbeddedComponent_iff {I Q : Ideal R} :
    I.IsEmbeddedComponent Q ↔
      (∃ t : Finset (Ideal R), I.IsMinimalPrimaryDecomposition t ∧ Q ∈ t) ∧
        Q.radical ∉ I.minimalPrimes := Iff.rfl

/-- Every embedded component of `I` appears in some minimal primary decomposition of `I`. -/
theorem IsEmbeddedComponent.exists_isMinimalPrimaryDecomposition {I Q : Ideal R}
    (h : I.IsEmbeddedComponent Q) :
    ∃ t : Finset (Ideal R), I.IsMinimalPrimaryDecomposition t ∧ Q ∈ t := h.1

/-- Every embedded component of `I` is primary. -/
theorem IsEmbeddedComponent.isPrimary {I Q : Ideal R} (h : I.IsEmbeddedComponent Q) :
    Q.IsPrimary := by
  obtain ⟨⟨_, ht, hQt⟩, _⟩ := h
  exact ht.primary hQt

/-- Every embedded component of `I` contains `I`. -/
theorem IsEmbeddedComponent.le {I Q : Ideal R} (h : I.IsEmbeddedComponent Q) : I ≤ Q := by
  obtain ⟨⟨_, ht, hQt⟩, _⟩ := h
  exact ht.inf_eq.symm.trans_le (Finset.inf_le hQt)

/-- The radical of an embedded component of `I` belongs to `I.associatedPrimes`. -/
theorem IsEmbeddedComponent.radical_mem_associatedPrimes {I Q : Ideal R}
    (h : I.IsEmbeddedComponent Q) : Q.radical ∈ I.associatedPrimes := by
  obtain ⟨⟨_, ht, hQt⟩, _⟩ := h
  have hfun : (fun J : Ideal R ↦ (J.colon Set.univ).radical) = Ideal.radical :=
    funext fun J ↦ by rw [Submodule.colon_univ]
  exact (hfun ▸ ht.image_radical_eq_associated_primes) ▸ Set.mem_image_of_mem Ideal.radical hQt

/-- The radical of an embedded component of `I` is not a minimal prime over `I`. -/
theorem IsEmbeddedComponent.radical_notMem_minimalPrimes {I Q : Ideal R}
    (h : I.IsEmbeddedComponent Q) : Q.radical ∉ I.minimalPrimes := h.2

/-- No ideal can be simultaneously an isolated component and an embedded component of `I`. -/
theorem IsIsolatedComponent.not_isEmbeddedComponent {I Q : Ideal R} (h : I.IsIsolatedComponent Q) :
    ¬ I.IsEmbeddedComponent Q := fun hemb ↦ hemb.2 h.2

/-- The radical of every embedded primary component `Q` of `I` strictly contains some minimal prime
over `I`. -/
theorem IsEmbeddedComponent.exists_minimalPrimes_lt {I Q : Ideal R} (h : I.IsEmbeddedComponent Q) :
    ∃ p ∈ I.minimalPrimes, p < Q.radical := by
  have : Q.radical.IsPrime := isPrime_radical h.isPrimary
  obtain ⟨p, hp, hple⟩ := exists_minimalPrimes_le (h.le.trans le_radical)
  exact ⟨p, hp, lt_of_le_of_ne hple fun heq ↦ h.radical_notMem_minimalPrimes (heq ▸ hp)⟩

end DecompositionDefs

/-! ### Primary colon and saturation calculus -/

section PrimaryColonCalculus

variable {R : Type*} [CommSemiring R]

/-- Dividing an ideal `Q` by a subideal `J ≤ Q` yields the unit ideal `⊤`. -/
theorem colon_set_eq_top_of_le {Q J : Ideal R} (h : J ≤ Q) : Q.colon (J : Set R) = ⊤ :=
  Submodule.colon_eq_top_iff_le.mpr h

/-- **Primary colon calculus (nontrivial case).** Over any commutative semiring, if `Q` is
`P`-primary and `¬ J ≤ Q`, then `Q.colon (J : Set R)` is also `P`-primary. -/
theorem IsPPrimary.colon_set_of_not_le {Q P J : Ideal R} (hQ : Q.IsPPrimary P) (hJ : ¬ J ≤ Q) :
    (Q.colon (J : Set R)).IsPPrimary P := by
  have hrad : (Q.colon (J : Set R)).radical = P := by
    refine le_antisymm ?_ (hQ.radical_eq ▸ radical_mono le_colon)
    obtain ⟨j, hjJ, hjQ⟩ := IsConcreteLE.not_le_iff_exists.mp hJ
    intro r hr
    obtain ⟨n, hrn⟩ := mem_radical_iff.mp hr
    have hjr : j * r ^ n ∈ Q := mul_comm (r ^ n) j ▸ mem_colon_set_iff.mp hrn j hjJ
    exact hQ.isPrime.radical ▸ mem_radical_iff.mpr ⟨n, (hQ.mem_or_mem hjr).resolve_left hjQ⟩
  refine ⟨isPrimary_iff.mpr
    ⟨mt Submodule.colon_eq_top_iff_le.mp hJ, fun {x y} hxy ↦ ?_⟩, hrad⟩
  rw [or_iff_not_imp_left]
  intro hx
  rw [mem_colon_set_iff] at hx
  push Not at hx
  obtain ⟨j, hjJ, hxjQ⟩ := hx
  exact hrad.symm ▸
    (hQ.mem_or_mem (mul_right_comm x y j ▸ mem_colon_set_iff.mp hxy j hjJ)).resolve_left hxjQ

/-- **Primary colon calculus (disjoint-from-radical case).** Over any commutative semiring, if `Q`
is `P`-primary and `¬ J ≤ P`, then `Q.colon (J : Set R) = Q`. -/
theorem IsPPrimary.colon_set_eq_self_of_not_le_radical {Q P J : Ideal R} (hQ : Q.IsPPrimary P)
    (hJ : ¬ J ≤ P) : Q.colon (J : Set R) = Q := by
  refine le_antisymm ?_ le_colon
  obtain ⟨j, hjJ, hjP⟩ := IsConcreteLE.not_le_iff_exists.mp hJ
  exact fun _ hr ↦ (hQ.mem_or_mem (mem_colon_set_iff.mp hr j hjJ)).resolve_right hjP

/-- If `Q` is `P`-primary and `¬ J ≤ P`, then `Q.idealSaturation J = Q`. -/
theorem IsPPrimary.idealSaturation_eq_self_of_not_le_radical {Q P J : Ideal R}
    (hQ : Q.IsPPrimary P) (hJ : ¬ J ≤ P) : Q.idealSaturation J = Q :=
  idealSaturation_eq_self_of_colon_eq_self (hQ.colon_set_eq_self_of_not_le_radical hJ)

/-- If `Q` is `P`-primary and `a ∉ Q`, then `Q.colon {a}` is `P`-primary. -/
theorem IsPPrimary.colon_singleton_of_notMem {Q P : Ideal R} (hQ : Q.IsPPrimary P) {a : R}
    (ha : a ∉ Q) : (Q.colon {a}).IsPPrimary P :=
  colon_span (I := Q) (S := {a}) ▸
    hQ.colon_set_of_not_le (mt (span_singleton_le_iff_mem Q).mp ha)

/-- If `Q` is `P`-primary and `a ∉ P`, then `Q.colon {a} = Q`. -/
theorem IsPPrimary.colon_singleton_eq_self_of_notMem_radical {Q P : Ideal R} (hQ : Q.IsPPrimary P)
    {a : R} (ha : a ∉ P) : Q.colon {a} = Q :=
  (colon_span (I := Q) (S := {a})).symm.trans
    (hQ.colon_set_eq_self_of_not_le_radical (mt (span_singleton_le_iff_mem P).mp ha))

/-- If `Q` is `P`-primary and `a ∉ P`, then `Q.elemSaturation a = Q`. -/
theorem IsPPrimary.elemSaturation_eq_self_of_notMem_radical {Q P : Ideal R} (hQ : Q.IsPPrimary P)
    {a : R} (ha : a ∉ P) : Q.elemSaturation a = Q :=
  (elemSaturation_def Q a).trans (hQ.idealSaturation_eq_self_of_not_le_radical
    (mt (span_singleton_le_iff_mem P).mp ha))

end PrimaryColonCalculus

/-! ### Lasker--Noether ideal existence and uniqueness of isolated components -/

section LaskerUniquenessSemiring

variable {R : Type*} [CommSemiring R]

/-- **First uniqueness theorem for ideals.** In any minimal primary decomposition `t` of `I` over a
commutative semiring, `Ideal.radical '' t = I.associatedPrimes`. -/
theorem image_radical_eq_associatedPrimes_ideal {I : Ideal R} {t : Finset (Ideal R)}
    (ht : I.IsMinimalPrimaryDecomposition t) :
    Ideal.radical '' (t : Set (Ideal R)) = I.associatedPrimes := by
  have hfun : (fun J : Ideal R ↦ (J.colon Set.univ).radical) = Ideal.radical :=
    funext fun J ↦ by rw [Submodule.colon_univ]
  exact hfun ▸ ht.image_radical_eq_associated_primes

/-- The radical of every `Q ∈ t` in a minimal primary decomposition of `I` belongs to
`I.associatedPrimes`. -/
theorem radical_mem_associatedPrimes_of_mem {I Q : Ideal R} {t : Finset (Ideal R)}
    (ht : I.IsMinimalPrimaryDecomposition t) (hQ : Q ∈ t) : Q.radical ∈ I.associatedPrimes :=
  image_radical_eq_associatedPrimes_ideal ht ▸ Set.mem_image_of_mem Ideal.radical hQ

/-- Every `Q ∈ t` in a minimal primary decomposition of `I` is either isolated or embedded. -/
theorem isIsolatedComponent_or_isEmbeddedComponent_of_mem {I Q : Ideal R} {t : Finset (Ideal R)}
    (ht : I.IsMinimalPrimaryDecomposition t) (hQ : Q ∈ t) :
    I.IsIsolatedComponent Q ∨ I.IsEmbeddedComponent Q := by
  by_cases hmin : Q.radical ∈ I.minimalPrimes
  · exact Or.inl ⟨⟨t, ht, hQ⟩, hmin⟩
  · exact Or.inr ⟨⟨t, ht, hQ⟩, hmin⟩

/-- A component `Q ∈ t` of a minimal primary decomposition of `I` is embedded iff `Q.radical`
strictly contains some minimal prime over `I`. -/
theorem isEmbeddedComponent_iff_exists_minimalPrimes_lt_of_mem {I Q : Ideal R}
    {t : Finset (Ideal R)} (ht : I.IsMinimalPrimaryDecomposition t) (hQ : Q ∈ t) :
    I.IsEmbeddedComponent Q ↔ ∃ p ∈ I.minimalPrimes, p < Q.radical :=
  ⟨IsEmbeddedComponent.exists_minimalPrimes_lt, fun ⟨_, hp, hlt⟩ ↦
    ⟨⟨t, ht, hQ⟩, fun hmin ↦ hlt.not_ge (hmin.2 ⟨hp.isPrime, hp.le⟩ hlt.le)⟩⟩

/-- Every `p ∈ I.minimalPrimes` is the radical of a unique `Q ∈ t` in any minimal primary
decomposition `t` of `I`. -/
theorem existsUnique_mem_of_mem_minimalPrimes {I p : Ideal R} {t : Finset (Ideal R)}
    (ht : I.IsMinimalPrimaryDecomposition t) (hp : p ∈ I.minimalPrimes) :
    ∃! Q : Ideal R, Q ∈ t ∧ Q.radical = p := by
  obtain ⟨Q, hQt, hQrad⟩ :=
    IsMinimalPrimaryDecomposition.minimalPrimes_subset_image_radical ht hp
  exact ⟨Q, ⟨hQt, hQrad⟩, fun Q' ⟨hQ't, hQ'rad⟩ ↦
    injOn_radical_of_isMinimalPrimaryDecomposition ht hQ't hQt (hQ'rad.trans hQrad.symm)⟩

/-- If `Q ∈ t` in a minimal primary decomposition of `I` has `Q.radical ∈ I.minimalPrimes`, then
`Q` is an isolated primary component of `I`. -/
theorem isIsolatedComponent_of_mem_of_radical_mem_minimalPrimes {I Q : Ideal R}
    {t : Finset (Ideal R)} (ht : I.IsMinimalPrimaryDecomposition t) (hQ : Q ∈ t)
    (hp : Q.radical ∈ I.minimalPrimes) : I.IsIsolatedComponent Q := ⟨⟨t, ht, hQ⟩, hp⟩

/-- Contraction of an extended ideal along `algebraMap R S` for `[IsLocalization M S]` coincides
with `I.saturationBy M`. -/
theorem comap_map_algebraMap_eq_saturationBy (M : Submonoid R) (S : Type*) [CommSemiring S]
    [Algebra R S] [IsLocalization M S] (I : Ideal R) :
    (I.map (algebraMap R S)).comap (algebraMap R S) = I.saturationBy M := by
  ext x
  simp only [mem_comap, IsLocalization.algebraMap_mem_map_algebraMap_iff M S,
    Submodule.mem_saturationBy_iff, smul_eq_mul]

/-- **Isolated-component saturation formula.** Over any commutative semiring, if `t` is a minimal
primary decomposition of `I`, `p ∈ I.minimalPrimes`, and `Q ∈ t` has `Q.radical = p`, then
`Q = I.saturationBy p.primeCompl`. -/
theorem eq_saturationBy_primeCompl_of_mem_minimalPrimes {I Q p : Ideal R} [p.IsPrime]
    {t : Finset (Ideal R)} (ht : I.IsMinimalPrimaryDecomposition t) (hp : p ∈ I.minimalPrimes)
    (hQt : Q ∈ t) (hQrad : Q.radical = p) : Q = I.saturationBy p.primeCompl := by
  have hQp : Q.IsPPrimary p := ⟨ht.primary hQt, hQrad⟩
  have hIQ : I ≤ Q := ht.inf_eq.symm.trans_le (Finset.inf_le hQt)
  refine le_antisymm ?_ ((Submodule.saturationBy_le_iff hQp.isSaturatedBy_primeCompl).mpr hIQ)
  classical
  have hwitness (g : t.erase Q) : ∃ s ∈ p.primeCompl, s ∈ g.1 := by
    obtain ⟨hgne, hgt⟩ := Finset.mem_erase.mp g.2
    have hgrad_ne : g.1.radical ≠ p := fun heq ↦
      hgne (injOn_radical_of_isMinimalPrimaryDecomposition ht hgt hQt (heq.trans hQrad.symm))
    have hnotle : ¬ g.1.radical ≤ p := fun hle ↦
      hgrad_ne (le_antisymm hle (hp.2 ⟨isPrime_radical (ht.primary hgt),
        (ht.inf_eq.symm.trans_le (Finset.inf_le hgt)).trans le_radical⟩ hle))
    obtain ⟨x, hxg, hxp⟩ := IsConcreteLE.not_le_iff_exists.mp hnotle
    obtain ⟨n, hxn⟩ := mem_radical_iff.mp hxg
    exact ⟨x ^ n, p.primeCompl.pow_mem hxp n, hxn⟩
  choose s hsP hsQ' using hwitness
  let u : R := ∏ g ∈ (t.erase Q).attach, s g
  intro r hr
  refine Submodule.mem_saturationBy_iff.mpr ⟨u, p.primeCompl.prod_mem fun g _ ↦ hsP g, ?_⟩
  rw [← ht.inf_eq, Submodule.mem_finsetInf]
  intro J hJt
  rw [id_eq, smul_eq_mul]
  by_cases hJQ : J = Q
  · exact hJQ ▸ Q.mul_mem_left u hr
  · let g : t.erase Q := ⟨J, Finset.mem_erase.mpr ⟨hJQ, hJt⟩⟩
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem s (Finset.mem_attach _ g)
    have hmul : u * r = (c * r) * s g := by
      change (∏ i ∈ (t.erase Q).attach, s i) * r = (c * r) * s g
      rw [hc]; ring
    exact hmul ▸ smul_eq_mul (c * r) (s g) ▸ J.smul_mem (c * r) (hsQ' g)

/-- **Isolated-component localization contraction formula.** Over any commutative semiring, if `S`
is a localization of `R` at `p ∈ I.minimalPrimes` and `Q ∈ t` in `ht` has `Q.radical = p`, then
`Q = (I.map (algebraMap R S)).comap (algebraMap R S)`. -/
theorem eq_comap_map_atPrime_of_mem_minimalPrimes (S : Type*) [CommSemiring S] [Algebra R S]
    {I Q p : Ideal R} [p.IsPrime] [IsLocalization.AtPrime S p] {t : Finset (Ideal R)}
    (ht : I.IsMinimalPrimaryDecomposition t) (hp : p ∈ I.minimalPrimes)
    (hQt : Q ∈ t) (hQrad : Q.radical = p) :
    Q = (I.map (algebraMap R S)).comap (algebraMap R S) :=
  (eq_saturationBy_primeCompl_of_mem_minimalPrimes ht hp hQt hQrad).trans
    (comap_map_algebraMap_eq_saturationBy p.primeCompl S I).symm

/-- **Uniqueness of isolated primary components.** Over any commutative semiring, if `t₁`
and `t₂` are minimal primary decompositions of `I` and `Q₁ ∈ t₁`, `Q₂ ∈ t₂` both have
radical equal to `p ∈ I.minimalPrimes`, then `Q₁ = Q₂`. -/
theorem eq_of_mem_isMinimalPrimaryDecomposition_of_mem_minimalPrimes {I Q₁ Q₂ p : Ideal R}
    {t₁ t₂ : Finset (Ideal R)} (ht₁ : I.IsMinimalPrimaryDecomposition t₁)
    (ht₂ : I.IsMinimalPrimaryDecomposition t₂) (hp : p ∈ I.minimalPrimes)
    (hQ₁ : Q₁ ∈ t₁) (hQ₂ : Q₂ ∈ t₂) (hrad₁ : Q₁.radical = p)
    (hrad₂ : Q₂.radical = p) : Q₁ = Q₂ := by
  have : p.IsPrime := hp.isPrime
  exact (eq_saturationBy_primeCompl_of_mem_minimalPrimes ht₁ hp hQ₁ hrad₁).trans
    (eq_saturationBy_primeCompl_of_mem_minimalPrimes ht₂ hp hQ₂ hrad₂).symm

/-- Every isolated primary component `Q` of `I` equals `I.saturationBy Q.radical.primeCompl`. -/
theorem IsIsolatedComponent.eq_saturationBy_primeCompl {I Q : Ideal R} [Q.radical.IsPrime]
    (h : I.IsIsolatedComponent Q) : Q = I.saturationBy Q.radical.primeCompl := by
  obtain ⟨⟨_, ht, hQt⟩, hp⟩ := h
  exact eq_saturationBy_primeCompl_of_mem_minimalPrimes ht hp hQt rfl

/-- Two isolated primary components of `I` with the same radical are equal. -/
theorem IsIsolatedComponent.eq_of_radical_eq {I Q₁ Q₂ : Ideal R}
    (h₁ : I.IsIsolatedComponent Q₁) (h₂ : I.IsIsolatedComponent Q₂)
    (hrad : Q₁.radical = Q₂.radical) : Q₁ = Q₂ := by
  obtain ⟨⟨_, ht₁, hQ₁⟩, hp₁⟩ := h₁
  obtain ⟨⟨_, ht₂, hQ₂⟩, _⟩ := h₂
  exact eq_of_mem_isMinimalPrimaryDecomposition_of_mem_minimalPrimes ht₁ ht₂ hp₁ hQ₁ hQ₂ rfl
    hrad.symm

/-- Every isolated primary component of `I` belongs to every minimal primary decomposition of
`I`. -/
theorem IsIsolatedComponent.mem_of_isMinimalPrimaryDecomposition {I Q : Ideal R}
    {t : Finset (Ideal R)} (h : I.IsIsolatedComponent Q)
    (ht : I.IsMinimalPrimaryDecomposition t) : Q ∈ t := by
  obtain ⟨Q', ⟨hQ't, hQ'rad⟩, _⟩ :=
    existsUnique_mem_of_mem_minimalPrimes ht h.radical_mem_minimalPrimes
  have hQ' : I.IsIsolatedComponent Q' :=
    ⟨⟨t, ht, hQ't⟩, hQ'rad.symm ▸ h.radical_mem_minimalPrimes⟩
  exact h.eq_of_radical_eq hQ' hQ'rad.symm ▸ hQ't

/-- Ring equivalences transport minimal primary decompositions of ideals. -/
theorem map_ringEquiv_isMinimalPrimaryDecomposition {S : Type*} [CommSemiring S] (e : R ≃+* S)
    {I : Ideal R} {t : Finset (Ideal R)} (ht : I.IsMinimalPrimaryDecomposition t) :
    (I.map e.toRingHom).IsMinimalPrimaryDecomposition (t.image (Ideal.map e.toRingHom)) := by
  classical
  obtain ⟨hinf, hprim, hdist, hmin⟩ := isMinimalPrimaryDecomposition_iff_ideal.mp ht
  have hinj : Function.Injective (Ideal.map e.toRingHom) := fun J₁ J₂ h ↦ by
    simpa only [RingEquiv.toRingHom_eq_coe, map_map, RingEquiv.symm_comp, map_id] using
      congrArg (Ideal.map e.symm.toRingHom) h
  have hmap_inf (u : Finset (Ideal R)) :
      (u.image (Ideal.map e.toRingHom)).inf id = (u.inf id).map e.toRingHom := by
    induction u using Finset.induction_on with
    | empty => simp only [Finset.image_empty, Finset.inf_empty, map_top]
    | insert _ _ _ ih =>
      rw [Finset.image_insert, Finset.inf_insert, Finset.inf_insert, id_eq, id_eq, ih,
        map_ringEquiv_inf]
  refine isMinimalPrimaryDecomposition_iff_ideal.mpr ⟨hinf ▸ hmap_inf t, ?_, ?_, ?_⟩
  · intro Q' hQ'
    obtain ⟨Q, hQt, rfl⟩ := Finset.mem_image.mp hQ'
    exact (IsPPrimary.map_ringEquiv ⟨hprim hQt, rfl⟩ e).isPrimary
  · intro Q₁' hQ₁' Q₂' hQ₂' hne hrad
    obtain ⟨Q₁, hQ₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hQ₁')
    obtain ⟨Q₂, hQ₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hQ₂')
    exact hdist hQ₁ hQ₂ (fun h ↦ hne (congrArg _ h))
      (hinj (by simpa only [map_ringEquiv_radical] using hrad))
  · intro Q' hQ' hle
    obtain ⟨Q, hQt, rfl⟩ := Finset.mem_image.mp hQ'
    rw [← Finset.image_erase hinj, hmap_inf] at hle
    exact hmin hQt (by simpa only [RingEquiv.toRingHom_eq_coe, map_map, RingEquiv.symm_comp,
      map_id] using map_mono (f := e.symm.toRingHom) hle)

/-- Ring equivalences transport isolated primary components. -/
theorem IsIsolatedComponent.map_ringEquiv {S : Type*} [CommSemiring S] {I Q : Ideal R}
    (h : I.IsIsolatedComponent Q) (e : R ≃+* S) :
    (I.map e.toRingHom).IsIsolatedComponent (Q.map e.toRingHom) := by
  classical
  obtain ⟨⟨t, ht, hQt⟩, hp⟩ := isIsolatedComponent_iff.mp h
  refine isIsolatedComponent_iff.mpr
    ⟨⟨t.image (Ideal.map e.toRingHom), map_ringEquiv_isMinimalPrimaryDecomposition e ht,
      Finset.mem_image_of_mem _ hQt⟩, ?_⟩
  rw [map_ringEquiv_radical]
  have hp_prime : (Q.radical.map e.toRingHom).IsPrime :=
    map_ringEquiv_eq_comap_symm e Q.radical ▸ hp.isPrime.comap e.symm.toRingHom
  refine ⟨⟨hp_prime, map_mono hp.le⟩, fun K ⟨hKprime, hIK⟩ hKle ↦ ?_⟩
  refine map_le_iff_le_comap.mpr
    (hp.2 ⟨hKprime.comap e.toRingHom, map_le_iff_le_comap.mp hIK⟩ ?_)
  have hKle' := comap_mono (f := e.toRingHom) hKle
  rwa [map_ringEquiv_eq_comap_symm, comap_comap, RingEquiv.toRingHom_eq_coe,
    RingEquiv.toRingHom_eq_coe, RingEquiv.symm_comp, comap_id] at hKle'

/-- Ring equivalences transport embedded primary components. -/
theorem IsEmbeddedComponent.map_ringEquiv {S : Type*} [CommSemiring S] {I Q : Ideal R}
    (h : I.IsEmbeddedComponent Q) (e : R ≃+* S) :
    (I.map e.toRingHom).IsEmbeddedComponent (Q.map e.toRingHom) := by
  classical
  obtain ⟨⟨t, ht, hQt⟩, hnotmin⟩ := isEmbeddedComponent_iff.mp h
  have hmem : ∃ u : Finset (Ideal S),
      (I.map e.toRingHom).IsMinimalPrimaryDecomposition u ∧ Q.map e.toRingHom ∈ u :=
    ⟨t.image (Ideal.map e.toRingHom), map_ringEquiv_isMinimalPrimaryDecomposition e ht,
      Finset.mem_image_of_mem _ hQt⟩
  refine isEmbeddedComponent_iff.mpr ⟨hmem, fun hmin ↦ ?_⟩
  have hiso := (show (I.map e.toRingHom).IsIsolatedComponent (Q.map e.toRingHom) from
    ⟨hmem, hmin⟩).map_ringEquiv e.symm
  simp only [RingEquiv.toRingHom_eq_coe, map_map, RingEquiv.symm_comp, map_id] at hiso
  exact hnotmin hiso.radical_mem_minimalPrimes

end LaskerUniquenessSemiring


section CommRing

variable {R : Type*} [CommRing R]

/-- Over a commutative ring `R`, `I.associatedPrimes = associatedPrimes R (R ⧸ I)`. -/
theorem ideal_associatedPrimes_eq_quotient (I : Ideal R) :
    I.associatedPrimes = associatedPrimes R (R ⧸ I) := by
  have hcol (x : R) : (⊥ : Submodule R (R ⧸ I)).colon {Quotient.mk I x} = I.colon {x} := by
    ext r
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot, Submodule.mem_colon_singleton,
      ← Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  ext p
  change I.IsAssociatedPrime p ↔ (⊥ : Submodule R (R ⧸ I)).IsAssociatedPrime p
  rw [Submodule.isAssociatedPrime_def, Submodule.isAssociatedPrime_def]
  refine and_congr_right fun _ ↦ ⟨fun ⟨x, hx⟩ ↦
    ⟨Quotient.mk I x, by rwa [hcol]⟩, ?_⟩
  rintro ⟨y, rfl⟩
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective y
  exact ⟨x, by rw [hcol]⟩

/-- **Lasker--Noether primary decomposition for ideals.** Over a Noetherian commutative ring `R`,
every ideal `I : Ideal R` is a finite intersection of primary ideals. -/
theorem exists_primary_decomposition [IsNoetherianRing R] (I : Ideal R) :
    ∃ s : Finset (Ideal R), s.inf id = I ∧ ∀ ⦃Q⦄, Q ∈ s → Q.IsPrimary :=
  Submodule.isLasker R R I

/-- **Lasker--Noether minimal primary decomposition for ideals.** Over a Noetherian commutative
ring `R`, every ideal `I : Ideal R` admits a minimal primary decomposition. -/
theorem exists_isMinimalPrimaryDecomposition [IsNoetherianRing R] (I : Ideal R) :
    ∃ t : Finset (Ideal R), I.IsMinimalPrimaryDecomposition t :=
  Submodule.IsLasker.exists_isMinimalPrimaryDecomposition (Submodule.isLasker R R) I

end CommRing


section IntWitnesses

/-- Positive non-vacuity witness on `ℤ`: the ideal `(4)` is `(2)`-primary. -/
theorem isPPrimary_span_four_span_two_int :
    (span {(4 : ℤ)}).IsPPrimary (span {(2 : ℤ)}) := by
  have h2mem : (2 : ℤ) ∈ (span {(4 : ℤ)}).radical :=
    mem_radical_iff.mpr ⟨2, mem_span_singleton.mpr ⟨1, rfl⟩⟩
  have hrad : (span {(4 : ℤ)}).radical = span {(2 : ℤ)} := by
    refine le_antisymm (fun r hr ↦ ?_) ((span_singleton_le_iff_mem _).mpr h2mem)
    obtain ⟨n, hn⟩ := mem_radical_iff.mp hr
    obtain ⟨k, hk⟩ := mem_span_singleton.mp hn
    refine mem_span_singleton.mpr (by_contra fun h2 ↦ ?_)
    have hcop : IsCoprime (2 : ℤ) (r ^ n) :=
      (show IsCoprime (2 : ℤ) r from ⟨-(r / 2), 1, by omega⟩).pow_right
    have hdvd : (2 : ℤ) ∣ 1 * r ^ n := ⟨2 * k, by linarith⟩
    obtain ⟨m, hm⟩ := hcop.dvd_of_dvd_mul_right hdvd
    omega
  refine ⟨isPrimary_iff.mpr ⟨fun htop ↦ ?_, fun {x y} hxy ↦ ?_⟩, hrad⟩
  · obtain ⟨k, hk⟩ := mem_span_singleton.mp (htop ▸ Submodule.mem_top : (1 : ℤ) ∈ _)
    omega
  · rw [hrad]
    by_cases hy : (2 : ℤ) ∣ y
    · exact Or.inr (mem_span_singleton.mpr hy)
    · obtain ⟨k, hk⟩ := mem_span_singleton.mp hxy
      have hcop : IsCoprime (4 : ℤ) y := by
        simpa only [(by norm_num : (2 : ℤ) ^ 2 = 4)] using
          (show IsCoprime (2 : ℤ) y from ⟨-(y / 2), 1, by omega⟩).pow_left (m := 2)
      exact Or.inl (mem_span_singleton.mpr (hcop.dvd_of_dvd_mul_right ⟨k, by linarith⟩))

/-- Negative non-tautology witness on `ℤ`: the ideal `(6)` is not `P`-primary for any `P`. -/
theorem not_isPPrimary_span_six_int (P : Ideal ℤ) : ¬ (span {(6 : ℤ)}).IsPPrimary P := by
  intro h
  have hmul : (2 : ℤ) * 3 ∈ span {(6 : ℤ)} := mem_span_singleton.mpr ⟨1, by norm_num⟩
  rcases (isPrimary_iff.mp h.isPrimary).2 hmul with h2 | h3
  · obtain ⟨k, hk⟩ := mem_span_singleton.mp h2
    omega
  · obtain ⟨n, hn⟩ := mem_radical_iff.mp h3
    obtain ⟨k, hk⟩ := mem_span_singleton.mp hn
    have hcop : IsCoprime (2 : ℤ) ((3 : ℤ) ^ n) :=
      (show IsCoprime (2 : ℤ) 3 from ⟨-1, 1, by norm_num⟩).pow_right
    have hdvd : (2 : ℤ) ∣ 1 * (3 : ℤ) ^ n := ⟨3 * k, by linarith⟩
    obtain ⟨m, hm⟩ := hcop.dvd_of_dvd_mul_right hdvd
    omega

/-- Negative witness on `ℤ`: `(2)` is not an isolated primary component of `(4)`, even though
`(2)` is primary with radical `(2) ∈ (4).minimalPrimes`. -/
theorem not_isIsolatedComponent_span_four_span_two_int :
    ¬ (span {(4 : ℤ)}).IsIsolatedComponent (span {(2 : ℤ)}) := by
  intro h
  have hdec : (span {(4 : ℤ)}).IsMinimalPrimaryDecomposition {span {(4 : ℤ)}} := by
    refine isMinimalPrimaryDecomposition_iff_ideal.mpr
      ⟨by simp only [Finset.inf_singleton, id_eq], ?_, ?_, ?_⟩
    · intro Q hQ
      exact Finset.mem_singleton.mp hQ ▸ isPPrimary_span_four_span_two_int.isPrimary
    · simp only [Finset.coe_singleton, Set.pairwise_singleton]
    · intro Q hQ hle
      obtain rfl := Finset.mem_singleton.mp hQ
      rw [Finset.erase_singleton, Finset.inf_empty] at hle
      exact isPPrimary_span_four_span_two_int.ne_top (top_le_iff.mp hle)
  have hmem := h.mem_of_isMinimalPrimaryDecomposition hdec
  have heq : span {(2 : ℤ)} = span {(4 : ℤ)} := Finset.mem_singleton.mp hmem
  obtain ⟨k, hk⟩ := mem_span_singleton.mp (heq ▸ mem_span_singleton_self (2 : ℤ))
  omega

/-- Negative witness on `ℤ`: `(8)` is not an isolated primary component of `(4)` since
`(4) ≰ (8)`. -/
theorem not_isIsolatedComponent_span_four_span_eight_int :
    ¬ (span {(4 : ℤ)}).IsIsolatedComponent (span {(8 : ℤ)}) := by
  intro h
  obtain ⟨k, hk⟩ := mem_span_singleton.mp (h.le (mem_span_singleton_self (4 : ℤ)))
  omega

end IntWitnesses

/-! ### Concrete non-uniqueness of embedded primary components in `ℚ[X, Y]` -/

section EmbeddedNonUniqueness

/-- The monomial ideal `(X^2, X Y)` in `ℚ[X, Y]` (`MvPolynomial (Fin 2) ℚ`), canonical
example of an ideal with non-unique embedded primary components. -/
noncomputable def embIdeal : Ideal (MvPolynomial (Fin 2) ℚ) :=
  span {MvPolynomial.X 0 ^ 2, MvPolynomial.X 0 * MvPolynomial.X 1}

/-- Definitional expansion of `Ideal.embIdeal`. -/
theorem embIdeal_def :
    embIdeal = span {MvPolynomial.X (0 : Fin 2) ^ 2, MvPolynomial.X 0 * MvPolynomial.X 1} := rfl

/-- The isolated primary component `(X)` of `Ideal.embIdeal` in `ℚ[X, Y]`. -/
noncomputable def compIso : Ideal (MvPolynomial (Fin 2) ℚ) := span {MvPolynomial.X 0}

/-- Definitional expansion of `Ideal.compIso`. -/
theorem compIso_def : compIso = span {MvPolynomial.X (0 : Fin 2)} := rfl

/-- First `(X, Y)`-primary embedded component `(X^2, Y)` of `Ideal.embIdeal` in `ℚ[X, Y]`. -/
noncomputable def compEmb₁ : Ideal (MvPolynomial (Fin 2) ℚ) :=
  span {MvPolynomial.X 0 ^ 2, MvPolynomial.X 1}

/-- Definitional expansion of `Ideal.compEmb₁`. -/
theorem compEmb₁_def : compEmb₁ = span {MvPolynomial.X (0 : Fin 2) ^ 2, MvPolynomial.X 1} := rfl

/-- Second `(X, Y)`-primary embedded component `(X^2, X + Y)` of `Ideal.embIdeal` in `ℚ[X, Y]`. -/
noncomputable def compEmb₂ : Ideal (MvPolynomial (Fin 2) ℚ) :=
  span {MvPolynomial.X 0 ^ 2, MvPolynomial.X 0 + MvPolynomial.X 1}

/-- Definitional expansion of `Ideal.compEmb₂`. -/
theorem compEmb₂_def :
    compEmb₂ = span {MvPolynomial.X (0 : Fin 2) ^ 2, MvPolynomial.X 0 + MvPolynomial.X 1} := rfl

private noncomputable def evalXZeroAlgHom : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial ℚ :=
  MvPolynomial.aeval (Fin.cons 0 (fun _ ↦ Polynomial.X))

private lemma ker_evalXZeroAlgHom : RingHom.ker evalXZeroAlgHom.toRingHom = compIso := by
  refine le_antisymm ?_ ?_
  · have hmod (p : MvPolynomial (Fin 2) ℚ) :
        p - (Polynomial.aeval (MvPolynomial.X (1 : Fin 2))) (evalXZeroAlgHom p) ∈ compIso := by
      refine MvPolynomial.induction_on
        (motive := fun p ↦
          p - (Polynomial.aeval (MvPolynomial.X (1 : Fin 2))) (evalXZeroAlgHom p) ∈ compIso)
        p (fun q ↦ ?_) (fun f g hf hg ↦ ?_)
        (fun f ↦ Fin.forall_fin_two.mpr ⟨fun _ ↦ ?_, fun hf ↦ ?_⟩)
      · simp only [evalXZeroAlgHom, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
          ← Polynomial.C_eq_algebraMap, Polynomial.aeval_C, sub_self, zero_mem]
      · convert add_mem hf hg using 1
        simp only [map_add]; ring
      · simp only [evalXZeroAlgHom, map_mul, MvPolynomial.aeval_X, Fin.cons_zero, mul_zero,
          map_zero, sub_zero]
        exact compIso_def ▸ mem_span_singleton.mpr ⟨f, mul_comm _ _⟩
      · convert compIso.mul_mem_right (MvPolynomial.X 1) hf using 1
        simp only [evalXZeroAlgHom, map_mul, MvPolynomial.aeval_X, Fin.cons_one, Polynomial.aeval_X]
        ring
    intro p hp
    have hm := hmod p
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at hp
    rwa [hp, map_zero, sub_zero] at hm
  · rw [compIso_def, span_singleton_le_iff_mem, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, evalXZeroAlgHom, MvPolynomial.aeval_X, Fin.cons_zero]

private lemma isPrime_compIso : compIso.IsPrime :=
  ker_evalXZeroAlgHom ▸ RingHom.ker_isPrime evalXZeroAlgHom.toRingHom

private noncomputable def originIdeal : Ideal (MvPolynomial (Fin 2) ℚ) :=
  span {MvPolynomial.X 0, MvPolynomial.X 1}

private lemma isMaximal_originIdeal : originIdeal.IsMaximal := by
  let ev0 : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ℚ := MvPolynomial.aeval (fun _ ↦ 0)
  have hsurj : Function.Surjective ev0.toRingHom := fun q ↦
    ⟨MvPolynomial.C q, by simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, ev0,
      MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]⟩
  have hker : RingHom.ker ev0.toRingHom = originIdeal := by
    refine le_antisymm ?_ ?_
    · have hmod (p : MvPolynomial (Fin 2) ℚ) : p - MvPolynomial.C (ev0 p) ∈ originIdeal := by
        refine MvPolynomial.induction_on
          (motive := fun p ↦ p - MvPolynomial.C (ev0 p) ∈ originIdeal) p
          (fun _ ↦ ?_) (fun f g hf hg ↦ ?_)
          (fun f ↦ Fin.forall_fin_two.mpr ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩)
        · simp only [ev0, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
            sub_self, zero_mem]
        · convert add_mem hf hg using 1
          simp only [map_add]; ring
        · simp only [ev0, map_mul, MvPolynomial.aeval_X, mul_zero, map_zero, sub_zero]
          exact originIdeal.mul_mem_left f (subset_span (Set.mem_insert _ _))
        · simp only [ev0, map_mul, MvPolynomial.aeval_X, mul_zero, map_zero, sub_zero]
          exact originIdeal.mul_mem_left f
            (subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      intro p hp
      rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at hp
      have hm := hmod p
      rwa [hp, map_zero, sub_zero] at hm
    · rw [originIdeal, span_le]
      rintro z (rfl | rfl) <;>
        simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
          AlgHom.coe_toRingHom, ev0, MvPolynomial.aeval_X]
  exact hker ▸ RingHom.ker_isMaximal_of_surjective ev0.toRingHom hsurj

private lemma radical_compEmb₁ : compEmb₁.radical = originIdeal := by
  refine le_antisymm ?_ ?_
  · rw [isMaximal_originIdeal.isPrime.radical_le_iff, compEmb₁_def, span_le]
    rintro z (rfl | rfl)
    · rw [sq]; exact originIdeal.mul_mem_left _ (subset_span (Set.mem_insert _ _))
    · exact subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  · rw [originIdeal, span_le]
    rintro z (rfl | rfl)
    · exact mem_radical_iff.mpr ⟨2, subset_span (Set.mem_insert _ _)⟩
    · exact le_radical (subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

private lemma isPPrimary_compEmb₁ : compEmb₁.IsPPrimary originIdeal :=
  isPPrimary_of_isMaximal_radical isMaximal_originIdeal radical_compEmb₁

private lemma y_notMem_compIso : MvPolynomial.X (1 : Fin 2) ∉ compIso := by
  rw [← ker_evalXZeroAlgHom, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    evalXZeroAlgHom, MvPolynomial.aeval_X, Fin.cons_one]
  exact Polynomial.X_ne_zero

private lemma x_notMem_compEmb₁ : MvPolynomial.X (0 : Fin 2) ∉ compEmb₁ := by
  intro hx
  obtain ⟨a, b, hab⟩ := mem_span_pair.mp (compEmb₁_def ▸ hx)
  let φ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial ℚ :=
    MvPolynomial.aeval (Fin.cons Polynomial.X (fun _ ↦ 0))
  have hφ := congrArg (fun p ↦ (φ p).coeff 1) hab
  simp only [φ, map_add, map_mul, map_pow, MvPolynomial.aeval_X, Fin.cons_zero, Fin.cons_one,
    mul_zero, add_zero, Polynomial.coeff_mul_X_pow', Polynomial.coeff_X_one] at hφ
  norm_num at hφ

/-- First intersection identity in `ℚ[X, Y]`: `(X^2, X Y) = (X) ⊓ (X^2, Y)`. -/
theorem embIdeal_eq_compIso_inf_compEmb₁ : embIdeal = compIso ⊓ compEmb₁ := by
  refine le_antisymm (le_inf ?_ ?_) ?_
  · rw [embIdeal_def, span_le]
    rintro z (rfl | rfl)
    · rw [sq]; exact compIso.mul_mem_left _ (compIso_def ▸ mem_span_singleton_self _)
    · exact compIso.mul_mem_right _ (compIso_def ▸ mem_span_singleton_self _)
  · rw [embIdeal_def, span_le]
    rintro z (rfl | rfl)
    · exact subset_span (Set.mem_insert _ _)
    · exact compEmb₁.mul_mem_left _ (subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  · intro f ⟨hfIso, hfEmb⟩
    rw [SetLike.mem_coe, compEmb₁_def, mem_span_pair] at hfEmb
    obtain ⟨a, b, rfl⟩ := hfEmb
    rw [SetLike.mem_coe, ← ker_evalXZeroAlgHom, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom] at hfIso
    simp only [evalXZeroAlgHom, map_add, map_mul, map_pow, MvPolynomial.aeval_X, Fin.cons_zero,
      Fin.cons_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_add] at hfIso
    have hbIso : b ∈ compIso := by
      rw [← ker_evalXZeroAlgHom, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
      exact (mul_eq_zero.mp hfIso).resolve_right Polynomial.X_ne_zero
    obtain ⟨c, rfl⟩ := mem_span_singleton.mp (compIso_def ▸ hbIso)
    exact embIdeal_def ▸ mem_span_pair.mpr ⟨a, c, by ring⟩

private noncomputable def shearAlgEquiv :
    MvPolynomial (Fin 2) ℚ ≃ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval (Fin.cons (MvPolynomial.X 0) fun _ ↦ MvPolynomial.X 0 + MvPolynomial.X 1))
    (MvPolynomial.aeval (Fin.cons (MvPolynomial.X 0) fun _ ↦ MvPolynomial.X 1 - MvPolynomial.X 0))
    (MvPolynomial.algHom_ext (Fin.forall_fin_two.mpr
      ⟨by simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, Fin.cons_zero],
       by simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, Fin.cons_zero,
            Fin.cons_one, map_sub]; ring⟩))
    (MvPolynomial.algHom_ext (Fin.forall_fin_two.mpr
      ⟨by simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, Fin.cons_zero],
       by simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, Fin.cons_zero,
            Fin.cons_one, map_add]; ring⟩))

private lemma shear_apply_X_zero :
    shearAlgEquiv.toRingEquiv.toRingHom (MvPolynomial.X 0) = MvPolynomial.X (0 : Fin 2) := by
  change shearAlgEquiv _ = _; simp only [shearAlgEquiv, AlgEquiv.ofAlgHom_apply,
    MvPolynomial.aeval_X, Fin.cons_zero]

private lemma shear_apply_X_one :
    shearAlgEquiv.toRingEquiv.toRingHom (MvPolynomial.X 1) =
      MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1 := by
  change shearAlgEquiv _ = _; simp only [shearAlgEquiv, AlgEquiv.ofAlgHom_apply,
    MvPolynomial.aeval_X, Fin.cons_one]

private lemma map_shear_embIdeal :
    embIdeal.map shearAlgEquiv.toRingEquiv.toRingHom = embIdeal := by
  let f := shearAlgEquiv.toRingEquiv.toRingHom
  have h0 : f (MvPolynomial.X 0 ^ 2) = MvPolynomial.X (0 : Fin 2) ^ 2 := by
    rw [map_pow, shear_apply_X_zero]
  have h1 : f (MvPolynomial.X 0 * MvPolynomial.X 1) =
      MvPolynomial.X (0 : Fin 2) ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 1 := by
    rw [map_mul, shear_apply_X_zero, shear_apply_X_one, mul_add, ← sq]
  change embIdeal.map f = embIdeal
  rw [embIdeal_def, map_span, Set.image_pair, h0, h1, add_comm (MvPolynomial.X 0 ^ 2),
    span_pair_add_left]

private lemma map_shear_compIso : compIso.map shearAlgEquiv.toRingEquiv.toRingHom = compIso := by
  rw [compIso_def, map_span, Set.image_singleton, shear_apply_X_zero]

private lemma map_shear_compEmb₁ :
    compEmb₁.map shearAlgEquiv.toRingEquiv.toRingHom = compEmb₂ := by
  let f := shearAlgEquiv.toRingEquiv.toRingHom
  have h0 : f (MvPolynomial.X 0 ^ 2) = MvPolynomial.X (0 : Fin 2) ^ 2 := by
    rw [map_pow, shear_apply_X_zero]
  change compEmb₁.map f = compEmb₂
  rw [compEmb₁_def, compEmb₂_def, map_span, Set.image_pair, h0, shear_apply_X_one]

/-- Second intersection identity in `ℚ[X, Y]`: `(X^2, X Y) = (X) ⊓ (X^2, X + Y)`. -/
theorem embIdeal_eq_compIso_inf_compEmb₂ : embIdeal = compIso ⊓ compEmb₂ := by
  have h := congrArg (Ideal.map shearAlgEquiv.toRingEquiv.toRingHom)
    embIdeal_eq_compIso_inf_compEmb₁
  rwa [map_shear_embIdeal, map_ringEquiv_inf, map_shear_compIso, map_shear_compEmb₁] at h

/-- The embedded primary components `(X^2, Y)` and `(X^2, X + Y)` in `ℚ[X, Y]` are distinct. -/
theorem compEmb₁_ne_compEmb₂ : compEmb₁ ≠ compEmb₂ := by
  intro heq
  have hy : MvPolynomial.X (1 : Fin 2) ∈ compEmb₂ :=
    heq ▸ compEmb₁_def ▸ subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  obtain ⟨a, b, hab⟩ := mem_span_pair.mp (compEmb₂_def ▸ hy)
  let φ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial ℚ :=
    MvPolynomial.aeval (Fin.cons Polynomial.X (fun _ ↦ -Polynomial.X))
  have hφ := congrArg (fun p ↦ (φ p).coeff 1) hab
  simp only [φ, map_add, map_mul, map_pow, MvPolynomial.aeval_X, Fin.cons_zero, Fin.cons_one,
    add_neg_cancel, mul_zero, add_zero, Polynomial.coeff_mul_X_pow', Polynomial.coeff_neg,
    Polynomial.coeff_X_one] at hφ
  norm_num at hφ

/-- First minimal primary decomposition of `(X^2, X Y)` in `ℚ[X, Y]`: `{(X), (X^2, Y)}`. -/
theorem isMinimalPrimaryDecomposition_embIdeal_fst :
    embIdeal.IsMinimalPrimaryDecomposition {compIso, compEmb₁} := by
  classical
  have hne : compIso ≠ compEmb₁ := fun h ↦
    y_notMem_compIso (h ▸ subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hrad_ne : compIso.radical ≠ compEmb₁.radical := by
    rw [isPrime_compIso.radical, radical_compEmb₁]
    exact fun h ↦ y_notMem_compIso
      (h ▸ subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  refine isMinimalPrimaryDecomposition_iff_ideal.mpr ⟨?_, ?_, ?_, ?_⟩
  · simp only [Finset.inf_insert, Finset.inf_singleton, id_eq, embIdeal_eq_compIso_inf_compEmb₁]
  · intro Q hQ
    rcases Finset.mem_insert.mp hQ with rfl | hQ'
    · exact isPrime_compIso.isPrimary
    · exact Finset.mem_singleton.mp hQ' ▸ isPPrimary_compEmb₁.isPrimary
  · intro Q₁ hQ₁ Q₂ hQ₂ hQne
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hQ₁) with rfl | h₁ <;>
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hQ₂) with rfl | h₂
    · exact absurd rfl hQne
    · exact Finset.mem_singleton.mp h₂ ▸ hrad_ne
    · exact Finset.mem_singleton.mp h₁ ▸ hrad_ne.symm
    · exact absurd ((Finset.mem_singleton.mp h₁).trans (Finset.mem_singleton.mp h₂).symm) hQne
  · intro Q hQ
    rcases Finset.mem_insert.mp hQ with rfl | hQ'
    · rw [Finset.erase_insert (Finset.notMem_singleton.mpr hne), Finset.inf_singleton, id_eq]
      exact fun hle ↦ y_notMem_compIso
        (hle (subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    · rw [Finset.mem_singleton.mp hQ', Finset.erase_insert_of_ne hne,
        Finset.erase_singleton, Finset.insert_empty, Finset.inf_singleton, id_eq]
      exact fun hle ↦ x_notMem_compEmb₁ (hle (compIso_def ▸ mem_span_singleton_self _))

/-- Second minimal primary decomposition of `(X^2, X Y)` in `ℚ[X, Y]`: `{(X), (X^2, X + Y)}`. -/
theorem isMinimalPrimaryDecomposition_embIdeal_snd :
    embIdeal.IsMinimalPrimaryDecomposition {compIso, compEmb₂} := by
  classical
  have h := map_ringEquiv_isMinimalPrimaryDecomposition shearAlgEquiv.toRingEquiv
    isMinimalPrimaryDecomposition_embIdeal_fst
  rwa [map_shear_embIdeal, Finset.image_insert, Finset.image_singleton, map_shear_compIso,
    map_shear_compEmb₁] at h

private lemma minimalPrimes_embIdeal : embIdeal.minimalPrimes = {compIso} := by
  have hrad : embIdeal.radical = compIso := by
    rw [embIdeal_eq_compIso_inf_compEmb₁, radical_inf, isPrime_compIso.radical,
      radical_compEmb₁, inf_eq_left, compIso_def, span_singleton_le_iff_mem]
    exact subset_span (Set.mem_insert _ _)
  have : compIso.IsPrime := isPrime_compIso
  rw [← radical_minimalPrimes, hrad, minimalPrimes_eq_subsingleton_self]

/-- In `ℚ[X, Y]`, `(X)` is an isolated primary component of `(X^2, X Y)`. -/
theorem isIsolatedComponent_embIdeal_compIso : embIdeal.IsIsolatedComponent compIso := by
  refine isIsolatedComponent_iff.mpr
    ⟨⟨{compIso, compEmb₁}, isMinimalPrimaryDecomposition_embIdeal_fst,
      Finset.mem_insert_self _ _⟩, ?_⟩
  rw [isPrime_compIso.radical, minimalPrimes_embIdeal, Set.mem_singleton_iff]

/-- Negative witness in `ℚ[X, Y]`: `(X)` is not an embedded primary component of `(X^2, X Y)`. -/
theorem not_isEmbeddedComponent_embIdeal_compIso : ¬ embIdeal.IsEmbeddedComponent compIso :=
  isIsolatedComponent_embIdeal_compIso.not_isEmbeddedComponent

/-- In `ℚ[X, Y]`, `(X^2, Y)` is an embedded primary component of `(X^2, X Y)`. -/
theorem isEmbeddedComponent_embIdeal_compEmb₁ : embIdeal.IsEmbeddedComponent compEmb₁ := by
  refine isEmbeddedComponent_iff.mpr
    ⟨⟨{compIso, compEmb₁}, isMinimalPrimaryDecomposition_embIdeal_fst,
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩, ?_⟩
  rw [radical_compEmb₁, minimalPrimes_embIdeal, Set.mem_singleton_iff]
  exact fun heq ↦ y_notMem_compIso
    (heq ▸ subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

/-- Negative witness in `ℚ[X, Y]`: `(X^2, Y)` is not an isolated primary component of
`(X^2, X Y)`. -/
theorem not_isIsolatedComponent_embIdeal_compEmb₁ : ¬ embIdeal.IsIsolatedComponent compEmb₁ :=
  fun h ↦ h.not_isEmbeddedComponent isEmbeddedComponent_embIdeal_compEmb₁

/-- Negative witness in `ℚ[X, Y]`: the maximal ideal `(X, Y)` is not an embedded primary component
of `(X^2, X Y)` despite being `(X, Y)`-primary, because `(X) ≤ (X, Y)` violates irredundancy in
every minimal primary decomposition of `(X^2, X Y)`. -/
theorem not_isEmbeddedComponent_embIdeal_span_X_Y :
    ¬ embIdeal.IsEmbeddedComponent (span {MvPolynomial.X 0, MvPolynomial.X 1}) := by
  classical
  rintro ⟨⟨t, ht, hmem⟩, _⟩
  have hIsoMem : compIso ∈ t :=
    isIsolatedComponent_embIdeal_compIso.mem_of_isMinimalPrimaryDecomposition ht
  have hne : compIso ≠ span {MvPolynomial.X (0 : Fin 2), MvPolynomial.X 1} := fun heq ↦
    y_notMem_compIso (heq ▸ subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hle : compIso ≤ span {MvPolynomial.X (0 : Fin 2), MvPolynomial.X 1} := by
    rw [compIso_def, span_singleton_le_iff_mem]
    exact subset_span (Set.mem_insert _ _)
  exact (isMinimalPrimaryDecomposition_iff_ideal.mp ht).2.2.2 hmem
    ((Finset.inf_le (Finset.mem_erase.mpr ⟨hne, hIsoMem⟩)).trans hle)

/-- In `ℚ[X, Y]`, `(X^2, X + Y)` is also an embedded primary component of `(X^2, X Y)`. -/
theorem isEmbeddedComponent_embIdeal_compEmb₂ : embIdeal.IsEmbeddedComponent compEmb₂ := by
  have h := isEmbeddedComponent_embIdeal_compEmb₁.map_ringEquiv shearAlgEquiv.toRingEquiv
  rwa [map_shear_embIdeal, map_shear_compEmb₁] at h

/-- **Non-uniqueness of embedded primary components.** Over `ℚ[X, Y]`
(`MvPolynomial (Fin 2) ℚ`), there exist `I`, an isolated component `Q`, and distinct
embedded components `Q₁ ≠ Q₂` with `Q₁.radical = Q₂.radical` such that both `{Q, Q₁}`
and `{Q, Q₂}` are minimal primary decompositions of `I`. -/
theorem exists_distinct_isMinimalPrimaryDecomposition_mvPolynomial :
    ∃ (I Q Q₁ Q₂ : Ideal (MvPolynomial (Fin 2) ℚ)),
      Q₁ ≠ Q₂ ∧ Q₁.radical = Q₂.radical ∧
        I.IsMinimalPrimaryDecomposition {Q, Q₁} ∧ I.IsMinimalPrimaryDecomposition {Q, Q₂} ∧
        I.IsIsolatedComponent Q ∧ I.IsEmbeddedComponent Q₁ ∧ I.IsEmbeddedComponent Q₂ := by
  refine ⟨embIdeal, compIso, compEmb₁, compEmb₂, compEmb₁_ne_compEmb₂, ?_,
    isMinimalPrimaryDecomposition_embIdeal_fst, isMinimalPrimaryDecomposition_embIdeal_snd,
    isIsolatedComponent_embIdeal_compIso, isEmbeddedComponent_embIdeal_compEmb₁,
    isEmbeddedComponent_embIdeal_compEmb₂⟩
  rw [radical_compEmb₁, ← map_shear_compEmb₁, map_ringEquiv_radical, radical_compEmb₁,
    originIdeal, map_span, Set.image_pair, shear_apply_X_zero, shear_apply_X_one,
    add_comm (MvPolynomial.X 0), span_pair_add_left]

end EmbeddedNonUniqueness

end Ideal

end
