module

public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.Support

import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Cosupport and Attached Primes of Modules

Foundational theory of cocyclic modules, Yassemi module cosupport, second (coprime) modules, and
attached primes over commutative rings, dual to module support and associated primes:

1. **Cocyclic modules** (`Module.IsCocyclic`): modules possessing a nonzero element contained in
   every nonzero submodule (equivalently, essential extensions of simple modules), with stability
   under nonzero submodules and linear equivalences, and Zorn existence of cocyclic quotients
   (`Module.exists_le_isCocyclic_quotient`).
2. **Cosupport** (`Module.cosupport`): Yassemi's module cosupport
   $\mathrm{Cosupp}_R(M) = \{\mathfrak{p} \in \mathrm{Spec}(R) \mid \exists N \le M,\;
   M / N \text{ cocyclic and } \mathrm{Ann}_R(M / N) \subseteq \mathfrak{p}\}$, with
   specialization closure, containment in $\mathcal{V}(\mathrm{Ann}_R(M))$, empty/nonempty
   criteria, functoriality under injections and surjections, exact-sequence bounds
   (`Module.cosupport_of_exact`, `Module.cosupport_eq_union_of_shortExact`), finite product
   formulas, maximal-ideal characterization on finitely generated modules,
   `Module.cosupport_eq_support_inter_maximal` over Noetherian rings, and coincidence with
   `Module.support` on finitely generated Artinian modules (`Module.cosupport_eq_support`).
3. **Second modules and attached primes** (`Module.IsSecond`, `Module.IsAttachedPrime`,
   `Module.attachedPrimes`, `Module.attachedPrimeSpectrum`): primes realized as
   $\mathrm{Ann}_R(M / N)$ for second (coprime) quotients $M / N$, with containment in
   $\mathrm{Cosupp}_R(M)$, contravariance under surjections, linear-equivalence invariance,
   quotient formulas for $M / I M$, $M / x M$, and $(R / I) \otimes_R M$, and characterization
   on finitely generated modules (`Module.attachedPrimeSpectrum_eq_support_inter_maximal`).

## Main declarations

- `Module.IsCocyclic`, `Module.isCocyclic_def`, `Module.IsCocyclic.nontrivial`,
  `Module.IsCocyclic.submodule`, `LinearEquiv.isCocyclic_iff`,
  `Module.exists_le_isCocyclic_quotient`
- `Module.cosupport`, `Module.cosupport_def`, `Module.mem_cosupport_iff`,
  `Module.mem_cosupport_mono`, `Module.cosupport_subset_zeroLocus_annihilator`,
  `Module.cosupport_subset_zeroLocus_of_le`, `Module.cosupport_eq_empty_iff`,
  `Module.nonempty_cosupport_iff`, `Module.cosupport_subsingleton`,
  `Module.cosupport_subset_of_injective`, `Module.cosupport_subset_of_surjective`,
  `LinearEquiv.cosupport_eq`, `Module.cosupport_of_exact`,
  `Module.cosupport_eq_union_of_shortExact`, `Module.cosupport_smul_subset`,
  `Module.cosupport_prod`, `Module.cosupport_pi`, `Module.cosupport_quotient_smul_top_subset`,
  `Module.cosupport_quotient_ideal_subset`, `Module.mem_cosupport_iff_of_isMaximal_of_finite`,
  `Module.mem_cosupport_quotient_ideal_iff_of_isMaximal`, `Module.cosupport_eq_support`,
  `Module.cosupport_quotient_ideal`, `Module.mem_cosupport_quotient_ideal_iff`,
  `Module.cosupport_eq_support_inter_maximal`
- `Module.IsSecond`, `Module.isSecond_def`, `Module.IsSecond.nontrivial`,
  `Module.IsSecond.isPrime_annihilator`, `Module.IsSecond.quotient`,
  `Module.IsSecond.annihilator_quotient`, `LinearEquiv.isSecond_iff`,
  `Module.IsAttachedPrime`, `Module.isAttachedPrime_def`, `Module.isAttachedPrime_iff`,
  `Module.IsAttachedPrime.isPrime`, `Module.attachedPrimes`, `Module.mem_attachedPrimes_iff`,
  `Module.instIsPrimeAttachedPrimes`, `Module.attachedPrimeSpectrum`,
  `Module.mem_attachedPrimeSpectrum_iff`, `Module.attachedPrimes_subset_cosupport`,
  `Module.attachedPrimeSpectrum_subset_cosupport`, `Module.attachedPrimes_surjective_subset`,
  `LinearEquiv.attachedPrimes_eq`, `LinearEquiv.attachedPrimeSpectrum_eq`,
  `Module.attachedPrimes_subsingleton`, `Module.attachedPrimeSpectrum_subsingleton`,
  `Module.attachedPrimes_quotient_ideal_smul_top`,
  `Module.attachedPrimes_quotientSMulTop_singleton`,
  `Module.attachedPrimes_quotient_ideal_tensorProduct`,
  `Module.attachedPrimeSpectrum_eq_support_inter_maximal`
-/

public section

open scoped Pointwise TensorProduct

/-! ### Cocyclic modules -/

section Cocyclic

namespace Module

variable (R : Type*) (M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

/-- An $R$-module $M$ is *cocyclic* (subdirectly irreducible) if there exists a nonzero element
$x \in M$ belonging to every nonzero $R$-submodule of $M$ (equivalently, $M$ is an essential
extension of a simple $R$-module). -/
def IsCocyclic : Prop :=
  ∃ x : M, x ≠ 0 ∧ ∀ K : Submodule R M, K ≠ ⊥ → x ∈ K

/-- Definitional unfolding of `Module.IsCocyclic`. -/
theorem isCocyclic_def :
    IsCocyclic R M ↔ ∃ x : M, x ≠ 0 ∧ ∀ K : Submodule R M, K ≠ ⊥ → x ∈ K := Iff.rfl

variable {R M}

/-- Every cocyclic $R$-module is nontrivial. -/
theorem IsCocyclic.nontrivial (hM : IsCocyclic R M) : Nontrivial M := by
  obtain ⟨x, hx, _⟩ := hM
  exact ⟨⟨x, 0, hx⟩⟩

/-- Every nonzero submodule of a cocyclic $R$-module is again cocyclic. -/
theorem IsCocyclic.submodule (hM : IsCocyclic R M) {S : Submodule R M} (hS : S ≠ ⊥) :
    IsCocyclic R S := by
  obtain ⟨x, hx_ne, hx_mem⟩ := hM
  have hxS : x ∈ S := hx_mem S hS
  refine ⟨⟨x, hxS⟩, fun h ↦ hx_ne (congrArg Subtype.val h), fun K hK ↦ ?_⟩
  have hmap_ne : K.map S.subtype ≠ ⊥ := by
    intro hbot
    apply hK
    apply Submodule.map_injective_of_injective S.subtype_injective
    rwa [Submodule.map_bot]
  obtain ⟨y, hyK, hyx⟩ := hx_mem (K.map S.subtype) hmap_ne
  have hy_eq : y = ⟨x, hxS⟩ := Subtype.ext hyx
  exact hy_eq ▸ hyK

private lemma isCocyclic_of_linearEquiv {N : Type*} [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) (hM : IsCocyclic R M) : IsCocyclic R N := by
  obtain ⟨x, hx_ne, hx_mem⟩ := hM
  refine ⟨e x, fun h ↦ hx_ne (e.injective (h.trans e.map_zero.symm)), fun K hK ↦ ?_⟩
  have hcomap_ne : K.comap e.toLinearMap ≠ ⊥ := by
    intro hbot
    apply hK
    rw [eq_bot_iff]
    intro y hy
    have hy' : e.symm y ∈ K.comap e.toLinearMap := by
      simpa [Submodule.mem_comap] using hy
    rw [hbot, Submodule.mem_bot] at hy'
    have : y = 0 := by simpa using congrArg e hy'
    simp [this]
  exact hx_mem (K.comap e.toLinearMap) hcomap_ne

/-- Given a submodule $K_0 \le M$ and $x \in M \setminus K_0$, Zorn's lemma produces a submodule
$K \ge K_0$ with $x \notin K$ such that $M / K$ is cocyclic. -/
theorem exists_le_isCocyclic_quotient {K₀ : Submodule R M} {x : M} (hx : x ∉ K₀) :
    ∃ K : Submodule R M, K₀ ≤ K ∧ x ∉ K ∧ IsCocyclic R (M ⧸ K) := by
  let s : Set (Submodule R M) := {K | x ∉ K}
  have hchain : ∀ c ⊆ s, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ s, ∀ z ∈ c, z ≤ ub := by
    intro c hcs hc y hy
    refine ⟨sSup c, fun hxs ↦ ?_, fun z hz ↦ le_sSup hz⟩
    obtain ⟨K, hKc, hxK⟩ := (Submodule.mem_sSup_of_directed ⟨y, hy⟩ hc.directedOn).mp hxs
    exact hcs hKc hxK
  obtain ⟨K, hK₀K, hK_not, hK_max⟩ := zorn_le_nonempty₀ s hchain K₀ hx
  refine ⟨K, hK₀K, hK_not, Submodule.Quotient.mk x, ?_, fun T hT ↦ ?_⟩
  · rwa [ne_eq, Submodule.Quotient.mk_eq_zero]
  · let K' : Submodule R M := T.comap K.mkQ
    have hKK' : K ≤ K' := fun m hm ↦ by
      change Submodule.Quotient.mk m ∈ T
      rw [(Submodule.Quotient.mk_eq_zero K).mpr hm]
      exact T.zero_mem
    have hK_ne : K ≠ K' := by
      intro heq
      apply hT
      rw [eq_bot_iff]
      intro q hq
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective K q
      have hm : m ∈ K' := hq
      rw [← heq] at hm
      exact (Submodule.mem_bot R).mpr ((Submodule.Quotient.mk_eq_zero K).mpr hm)
    by_contra hxT
    have hxK' : x ∉ K' := hxT
    exact hK_ne (le_antisymm hKK' (hK_max hxK' hKK'))

end Module

namespace LinearEquiv

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- Being cocyclic transfers across $R$-linear equivalences. -/
theorem isCocyclic_iff (e : M ≃ₗ[R] N) :
    Module.IsCocyclic R M ↔ Module.IsCocyclic R N :=
  ⟨Module.isCocyclic_of_linearEquiv e, Module.isCocyclic_of_linearEquiv e.symm⟩

end LinearEquiv

end Cocyclic

/-! ### Module cosupport (Yassemi) -/

section Cosupport

namespace Module

variable (R : Type*) (M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

/-- The cosupport of an $R$-module $M$ over a commutative ring $R$ (Yassemi), defined as the set
of primes $\mathfrak{p} \in \mathrm{Spec}(R)$ containing $\mathrm{Ann}_R(M / N)$ for some
cocyclic quotient $M / N$ of $M$. -/
def cosupport : Set (PrimeSpectrum R) :=
  {p | ∃ N : Submodule R M, IsCocyclic R (M ⧸ N) ∧ Module.annihilator R (M ⧸ N) ≤ p.asIdeal}

/-- Definitional unfolding of `Module.cosupport`. -/
theorem cosupport_def :
    cosupport R M =
      {p | ∃ N : Submodule R M, IsCocyclic R (M ⧸ N) ∧
        Module.annihilator R (M ⧸ N) ≤ p.asIdeal} := by
  unfold cosupport; rfl

variable {R M}

/-- A prime ideal $\mathfrak{p} \in \mathrm{Spec}(R)$ belongs to $\mathrm{Cosupp}_R(M)$ if and
only if there exists a submodule $N \le M$ such that $M / N$ is cocyclic and
$\mathrm{Ann}_R(M / N) \subseteq \mathfrak{p}$. -/
@[simp, grind =]
theorem mem_cosupport_iff {p : PrimeSpectrum R} :
    p ∈ cosupport R M ↔
      ∃ N : Submodule R M, IsCocyclic R (M ⧸ N) ∧ Module.annihilator R (M ⧸ N) ≤ p.asIdeal :=
  Iff.rfl

/-- Cosupport is closed under specialization: if $\mathfrak{p} \subseteq \mathfrak{q}$ and
$\mathfrak{p} \in \mathrm{Cosupp}_R(M)$, then $\mathfrak{q} \in \mathrm{Cosupp}_R(M)$. -/
theorem mem_cosupport_mono {p q : PrimeSpectrum R} (hpq : p ≤ q) (hp : p ∈ cosupport R M) :
    q ∈ cosupport R M := by
  obtain ⟨N, hcoc, hann⟩ := hp
  exact ⟨N, hcoc, hann.trans hpq⟩

/-- Every prime in $\mathrm{Cosupp}_R(M)$ contains $\mathrm{Ann}_R(M)$, i.e.
$\mathrm{Cosupp}_R(M) \subseteq \mathcal{V}(\mathrm{Ann}_R(M))$. -/
theorem cosupport_subset_zeroLocus_annihilator :
    cosupport R M ⊆ PrimeSpectrum.zeroLocus (Module.annihilator R M : Set R) := by
  rintro p ⟨N, _, hann⟩
  exact (N.mkQ.annihilator_le_of_surjective (Submodule.mkQ_surjective N)).trans hann

/-- If $I \subseteq \mathrm{Ann}_R(M)$, then $\mathrm{Cosupp}_R(M) \subseteq \mathcal{V}(I)$. -/
theorem cosupport_subset_zeroLocus_of_le {I : Ideal R} (hI : I ≤ Module.annihilator R M) :
    cosupport R M ⊆ PrimeSpectrum.zeroLocus (I : Set R) :=
  cosupport_subset_zeroLocus_annihilator.trans (PrimeSpectrum.zeroLocus_anti_mono_ideal hI)

/-- The cosupport $\mathrm{Cosupp}_R(M)$ is empty if and only if $M$ is a subsingleton. -/
theorem cosupport_eq_empty_iff : cosupport R M = ∅ ↔ Subsingleton M := by
  refine ⟨fun h ↦ ?_, fun _ ↦ ?_⟩
  · by_contra hns
    have hnt : Nontrivial M := not_subsingleton_iff_nontrivial.mp hns
    obtain ⟨x, hx⟩ := exists_ne (0 : M)
    obtain ⟨K, _, _, hcoc⟩ := exists_le_isCocyclic_quotient (K₀ := (⊥ : Submodule R M))
      (by simpa using hx)
    have hntQ : Nontrivial (M ⧸ K) := hcoc.nontrivial
    have hne_top : Module.annihilator R (M ⧸ K) ≠ ⊤ := fun htop ↦
      (not_subsingleton_iff_nontrivial.mpr hntQ) (Module.annihilator_eq_top_iff.mp htop)
    obtain ⟨m, hm_max, hle⟩ := Ideal.exists_le_maximal _ hne_top
    have hmem : (⟨m, hm_max.isPrime⟩ : PrimeSpectrum R) ∈ cosupport R M := ⟨K, hcoc, hle⟩
    rw [h] at hmem
    exact hmem
  · ext p
    simp only [mem_cosupport_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro N hcoc _
    exact (not_subsingleton_iff_nontrivial.mpr hcoc.nontrivial) inferInstance

/-- The cosupport $\mathrm{Cosupp}_R(M)$ is nonempty if and only if $M$ is nontrivial. -/
theorem nonempty_cosupport_iff : (cosupport R M).Nonempty ↔ Nontrivial M := by
  rw [Set.nonempty_iff_ne_empty, ne_eq, cosupport_eq_empty_iff, not_subsingleton_iff_nontrivial]

/-- Every subsingleton $R$-module has empty cosupport. -/
@[simp]
theorem cosupport_subsingleton [Subsingleton M] : cosupport R M = ∅ :=
  cosupport_eq_empty_iff.mpr inferInstance

variable {N P : Type*} [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

/-- An injective $R$-linear map $f : M \to N$ induces $\mathrm{Cosupp}_R(M) \subseteq
\mathrm{Cosupp}_R(N)$. -/
theorem cosupport_subset_of_injective (f : M →ₗ[R] N) (hf : Function.Injective f) :
    cosupport R M ⊆ cosupport R N := by
  rintro p ⟨K, ⟨x₀, hx₀_ne, hx₀_mem⟩, hann⟩
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective K x₀
  have hfx_not : f x ∉ K.map f := by
    rintro ⟨y, hyK, hyx⟩
    have hxy : y = x := hf hyx
    exact hx₀_ne ((Submodule.Quotient.mk_eq_zero K).mpr (hxy ▸ hyK))
  obtain ⟨L, hKL, hfx_notL, hcocL⟩ := exists_le_isCocyclic_quotient hfx_not
  refine ⟨L, hcocL, ?_⟩
  let φ : M →ₗ[R] N ⧸ L := L.mkQ ∘ₗ f
  have hker : LinearMap.ker φ = K := by
    refine le_antisymm ?_ (fun m hm ↦ ?_)
    · by_contra hnot
      have hT_ne : (LinearMap.ker φ).map K.mkQ ≠ ⊥ := by
        intro hbot
        apply hnot
        intro m hm
        have hmem : Submodule.Quotient.mk m ∈ (LinearMap.ker φ).map K.mkQ :=
          Submodule.mem_map_of_mem hm
        rw [hbot, Submodule.mem_bot, Submodule.Quotient.mk_eq_zero] at hmem
        exact hmem
      obtain ⟨y, hy_ker, hyx⟩ := hx₀_mem _ hT_ne
      have hxy : x - y ∈ K := (Submodule.Quotient.eq K).mp hyx.symm
      have hfy : f y ∈ L := (Submodule.Quotient.mk_eq_zero L).mp hy_ker
      have hfxy : f (x - y) ∈ L := hKL (Submodule.mem_map_of_mem hxy)
      have hfx : f x ∈ L := by
        have : f x = f (x - y) + f y := by rw [map_sub, sub_add_cancel]
        rw [this]
        exact L.add_mem hfxy hfy
      exact hfx_notL hfx
    · exact (Submodule.Quotient.mk_eq_zero L).mpr (hKL (Submodule.mem_map_of_mem hm))
  have hann_le : Module.annihilator R (N ⧸ L) ≤ Module.annihilator R (M ⧸ K) := by
    have h1 := (LinearMap.range φ).subtype.annihilator_le_of_injective Subtype.val_injective
    have h2 := (LinearMap.quotKerEquivRange φ).annihilator_eq
    have h3 := (Submodule.quotEquivOfEq _ _ hker).annihilator_eq
    exact h1.trans (h2.symm.trans h3).le
  exact hann_le.trans hann

/-- A surjective $R$-linear map $f : M \to N$ induces $\mathrm{Cosupp}_R(N) \subseteq
\mathrm{Cosupp}_R(M)$. -/
theorem cosupport_subset_of_surjective (f : M →ₗ[R] N) (hf : Function.Surjective f) :
    cosupport R N ⊆ cosupport R M := by
  rintro p ⟨K, hcoc, hann⟩
  have hsurj : Function.Surjective (K.mkQ ∘ₗ f) := (Submodule.mkQ_surjective K).comp hf
  let e := LinearMap.quotKerEquivOfSurjective (K.mkQ ∘ₗ f) hsurj
  refine ⟨LinearMap.ker (K.mkQ ∘ₗ f), e.isCocyclic_iff.mpr hcoc, ?_⟩
  rw [e.annihilator_eq]
  exact hann

end Module

namespace LinearEquiv

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- Linearly equivalent $R$-modules have equal cosupport. -/
theorem cosupport_eq (e : M ≃ₗ[R] N) : Module.cosupport R M = Module.cosupport R N :=
  (Module.cosupport_subset_of_injective e.toLinearMap e.injective).antisymm
    (Module.cosupport_subset_of_surjective e.toLinearMap e.surjective)

end LinearEquiv

namespace Module

variable {R M N P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

/-- For any middle-exact sequence $M \xrightarrow{f} N \xrightarrow{g} P$ of $R$-modules,
$\mathrm{Cosupp}_R(N) \subseteq \mathrm{Cosupp}_R(M) \cup \mathrm{Cosupp}_R(P)$. -/
theorem cosupport_of_exact {f : M →ₗ[R] N} {g : N →ₗ[R] P} (hfg : Function.Exact f g) :
    cosupport R N ⊆ cosupport R M ∪ cosupport R P := by
  rintro p ⟨K, hcoc, hann⟩
  let A : Submodule R (N ⧸ K) := (LinearMap.range f).map K.mkQ
  by_cases hA : A = ⊥
  · right
    have hker_le : LinearMap.ker g ≤ K := by
      intro n hn
      rw [hfg.linearMap_ker_eq] at hn
      have hmem : Submodule.Quotient.mk n ∈ A := Submodule.mem_map_of_mem hn
      rw [hA, Submodule.mem_bot, Submodule.Quotient.mk_eq_zero] at hmem
      exact hmem
    have hmemQ : p ∈ cosupport R (N ⧸ LinearMap.ker g) := by
      let e := Submodule.quotientQuotientEquivQuotient (LinearMap.ker g) K hker_le
      refine ⟨K.map (LinearMap.ker g).mkQ, e.isCocyclic_iff.mpr hcoc, ?_⟩
      rw [e.annihilator_eq]
      exact hann
    have hmemR : p ∈ cosupport R (LinearMap.range g) :=
      (LinearMap.quotKerEquivRange g).cosupport_eq ▸ hmemQ
    exact cosupport_subset_of_injective (LinearMap.range g).subtype Subtype.val_injective hmemR
  · by_cases hA_ann : Module.annihilator R A ≤ p.asIdeal
    · left
      have hcocA : IsCocyclic R A := hcoc.submodule hA
      have hmemA : p ∈ cosupport R A := by
        refine ⟨⊥, (Submodule.quotEquivOfEqBot ⊥ rfl).isCocyclic_iff.mpr hcocA, ?_⟩
        rw [(Submodule.quotEquivOfEqBot ⊥ rfl).annihilator_eq]
        exact hA_ann
      let ψ : M →ₗ[R] A := (K.mkQ ∘ₗ f).codRestrict A fun m ↦
        Submodule.mem_map_of_mem (LinearMap.mem_range_self f m)
      have hψ_surj : Function.Surjective ψ := by
        rintro ⟨q, ⟨n, ⟨m, rfl⟩, rfl⟩⟩
        exact ⟨m, rfl⟩
      exact cosupport_subset_of_surjective ψ hψ_surj hmemA
    · right
      obtain ⟨a, haA, ha_not⟩ := IsConcreteLE.not_le_iff_exists.mp hA_ann
      let L : Submodule R (N ⧸ K) := a • (⊤ : Submodule R (N ⧸ K))
      have hL_ne : L ≠ ⊥ := by
        intro hbot
        have ha_ann : a ∈ Module.annihilator R (N ⧸ K) := by
          rw [Module.mem_annihilator]
          intro q
          have hq : a • q ∈ L := Submodule.smul_mem_pointwise_smul q a ⊤ Submodule.mem_top
          rwa [hbot, Submodule.mem_bot] at hq
        exact ha_not (hann ha_ann)
      have hcocL : IsCocyclic R L := hcoc.submodule hL_ne
      have hL_ann : Module.annihilator R L ≤ p.asIdeal := by
        intro b hb
        have hba : b * a ∈ Module.annihilator R (N ⧸ K) := by
          rw [Module.mem_annihilator]
          intro q
          have hqL : a • q ∈ L := Submodule.smul_mem_pointwise_smul q a ⊤ Submodule.mem_top
          have := congrArg Subtype.val (Module.mem_annihilator.mp hb ⟨a • q, hqL⟩)
          simpa [mul_smul] using this
        exact (p.isPrime.mem_or_mem (hann hba)).resolve_right ha_not
      have hmemL : p ∈ cosupport R L := by
        refine ⟨⊥, (Submodule.quotEquivOfEqBot ⊥ rfl).isCocyclic_iff.mpr hcocL, ?_⟩
        rw [(Submodule.quotEquivOfEqBot ⊥ rfl).annihilator_eq]
        exact hL_ann
      let θ : N →ₗ[R] L := (LinearMap.lsmul R (N ⧸ K) a ∘ₗ K.mkQ).codRestrict L fun n ↦
        Submodule.smul_mem_pointwise_smul (K.mkQ n) a ⊤ Submodule.mem_top
      have hθ_surj : Function.Surjective θ := by
        rintro ⟨q, ⟨q', _, rfl⟩⟩
        obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective K q'
        exact ⟨n, rfl⟩
      have hker_le : LinearMap.ker g ≤ LinearMap.ker θ := by
        intro n hn
        rw [hfg.linearMap_ker_eq] at hn
        have hnA : K.mkQ n ∈ A := Submodule.mem_map_of_mem hn
        rw [LinearMap.mem_ker]
        exact Subtype.ext
          (congrArg (Subtype.val : A → N ⧸ K) (Module.mem_annihilator.mp haA ⟨K.mkQ n, hnA⟩))
      have hmemQ : p ∈ cosupport R (N ⧸ LinearMap.ker g) := by
        have hmemK : p ∈ cosupport R (N ⧸ LinearMap.ker θ) :=
          (LinearMap.quotKerEquivOfSurjective θ hθ_surj).cosupport_eq.symm ▸ hmemL
        exact cosupport_subset_of_surjective
          (Submodule.factor hker_le) (Submodule.factor_surjective hker_le) hmemK
      have hmemR : p ∈ cosupport R (LinearMap.range g) :=
        (LinearMap.quotKerEquivRange g).cosupport_eq ▸ hmemQ
      exact cosupport_subset_of_injective (LinearMap.range g).subtype Subtype.val_injective hmemR

/-- For a short exact sequence $0 \to M \xrightarrow{f} N \xrightarrow{g} P \to 0$ of $R$-modules,
$\mathrm{Cosupp}_R(N) = \mathrm{Cosupp}_R(M) \cup \mathrm{Cosupp}_R(P)$. -/
theorem cosupport_eq_union_of_shortExact {f : M →ₗ[R] N} {g : N →ₗ[R] P}
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g) :
    cosupport R N = cosupport R M ∪ cosupport R P :=
  (cosupport_of_exact hfg).antisymm
    (Set.union_subset (cosupport_subset_of_injective f hf)
      (cosupport_subset_of_surjective g hg))

/-- For any $x \in R$, the submodule $x M \le M$ satisfies
$\mathrm{Cosupp}_R(x M) \subseteq \mathrm{Cosupp}_R(M)$. -/
theorem cosupport_smul_subset (x : R) :
    cosupport R ↥(x • (⊤ : Submodule R M)) ⊆ cosupport R M :=
  cosupport_subset_of_injective (x • (⊤ : Submodule R M)).subtype Subtype.val_injective

/-- Cosupport distributes over binary products:
$\mathrm{Cosupp}_R(M \times N) = \mathrm{Cosupp}_R(M) \cup \mathrm{Cosupp}_R(N)$. -/
theorem cosupport_prod : cosupport R (M × N) = cosupport R M ∪ cosupport R N := by
  refine cosupport_eq_union_of_shortExact (f := LinearMap.inl R M N) (g := LinearMap.snd R M N)
    LinearMap.inl_injective LinearMap.snd_surjective ?_
  intro ⟨m, n⟩
  simp only [LinearMap.snd_apply]
  exact ⟨fun hn ↦ ⟨m, Prod.ext rfl hn.symm⟩, fun ⟨m', hm'⟩ ↦ (Prod.mk.inj hm').2.symm⟩

/-- Cosupport distributes over finite products:
$\mathrm{Cosupp}_R(\prod_i M_i) = \bigcup_i \mathrm{Cosupp}_R(M_i)$. -/
theorem cosupport_pi {ι : Type*} [Finite ι] (F : ι → Type*)
    [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)] :
    cosupport R (∀ i, F i) = ⋃ i, cosupport R (F i) := by
  classical
  have := Fintype.ofFinite ι
  suffices ∀ s : Finset ι,
      cosupport R (∀ i : s, F i) = ⋃ i : s, cosupport R (F i) by
    let e : (∀ i, F i) ≃ₗ[R] (∀ i : (Finset.univ : Finset ι), F i) :=
      { toFun := fun f i ↦ f i.1
        invFun := fun f i ↦ f ⟨i, Finset.mem_univ i⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [e.cosupport_eq, this Finset.univ]
    ext p
    simp
  intro s
  induction s using Finset.induction with
  | empty =>
    ext p
    simp [cosupport_subsingleton]
  | @insert a s ha ih =>
    let e : (∀ i : ↥(insert a s), F i) ≃ₗ[R] F a × (∀ i : s, F i) :=
      { toFun := fun f ↦
          (f ⟨a, Finset.mem_insert_self a s⟩, fun i ↦ f ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
        invFun := fun p i ↦
          if h : i.1 = a then h.symm ▸ p.1
          else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
        left_inv := fun f ↦ by
          funext ⟨i, hi⟩
          by_cases h : i = a
          · subst h; simp
          · simp [h]
        right_inv := fun ⟨x, g⟩ ↦ by
          refine Prod.ext (by simp) ?_
          funext ⟨i, hi⟩
          have hia : i ≠ a := fun h ↦ ha (h ▸ hi)
          simp [hia]
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [e.cosupport_eq, cosupport_prod, ih]
    ext p
    simp only [Set.mem_union, Set.mem_iUnion, Subtype.exists, Finset.mem_insert]
    constructor
    · rintro (h | ⟨i, hi, hp⟩)
      · exact ⟨a, Or.inl rfl, h⟩
      · exact ⟨i, Or.inr hi, hp⟩
    · rintro ⟨i, rfl | hi, hp⟩
      · exact Or.inl hp
      · exact Or.inr ⟨i, hi, hp⟩

/-- For any ideal $I \le R$, $\mathrm{Cosupp}_R(M / I M) \subseteq
\mathcal{V}(I) \cap \mathrm{Cosupp}_R(M)$. -/
theorem cosupport_quotient_smul_top_subset (I : Ideal R) :
    cosupport R (M ⧸ (I • (⊤ : Submodule R M))) ⊆
      PrimeSpectrum.zeroLocus (I : Set R) ∩ cosupport R M := by
  refine Set.subset_inter (cosupport_subset_zeroLocus_of_le fun r hr ↦ ?_)
    (cosupport_subset_of_surjective _ (Submodule.mkQ_surjective _))
  rw [Module.mem_annihilator]
  intro q
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact Submodule.smul_mem_smul hr Submodule.mem_top

/-- For any cyclic quotient module $R / I$, $\mathrm{Cosupp}_R(R / I) \subseteq \mathcal{V}(I)$. -/
theorem cosupport_quotient_ideal_subset (I : Ideal R) :
    cosupport R (R ⧸ I) ⊆ PrimeSpectrum.zeroLocus (I : Set R) := by
  simpa [Ideal.annihilator_quotient] using
    (cosupport_subset_zeroLocus_annihilator (R := R) (M := R ⧸ I))

private lemma quotient_maximal_smul_top_nontrivial [Module.Finite R M] {p : Ideal R}
    (hp_max : p.IsMaximal) (hann : Module.annihilator R M ≤ p) :
    Nontrivial (M ⧸ (p • (⊤ : Submodule R M))) := by
  rw [Submodule.Quotient.nontrivial_iff]
  intro htop
  obtain ⟨r, hr_sub, hr_ann⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    p (⊤ : Submodule R M) Module.Finite.fg_top htop.ge
  have hrp : r ∈ p := hann (Module.mem_annihilator.mpr fun m ↦ hr_ann m Submodule.mem_top)
  have h1 : (1 : R) ∈ p := by
    have : (1 : R) = r - (r - 1) := by ring
    rw [this]
    exact p.sub_mem hrp hr_sub
  exact hp_max.ne_top ((Ideal.eq_top_iff_one p).mpr h1)

/-- For a finitely generated $R$-module $M$ and a maximal ideal $\mathfrak{p}$,
$\mathfrak{p} \in \mathrm{Cosupp}_R(M)$ if and only if
$\mathrm{Ann}_R(M) \subseteq \mathfrak{p}$. -/
theorem mem_cosupport_iff_of_isMaximal_of_finite [Module.Finite R M] {p : PrimeSpectrum R}
    (hp_max : p.asIdeal.IsMaximal) :
    p ∈ cosupport R M ↔ Module.annihilator R M ≤ p.asIdeal := by
  refine ⟨fun hp ↦ cosupport_subset_zeroLocus_annihilator hp, fun hann ↦ ?_⟩
  have hnt := quotient_maximal_smul_top_nontrivial hp_max hann
  obtain ⟨q, hq⟩ := exists_ne (0 : M ⧸ (p.asIdeal • (⊤ : Submodule R M)))
  obtain ⟨K, _, _, hcoc⟩ := exists_le_isCocyclic_quotient (R := R) (K₀ := ⊥) (by simpa using hq)
  have hmemQ : p ∈ cosupport R (M ⧸ (p.asIdeal • (⊤ : Submodule R M))) := by
    refine ⟨K, hcoc, ?_⟩
    have hle : p.asIdeal ≤ Module.annihilator R ((M ⧸ (p.asIdeal • (⊤ : Submodule R M))) ⧸ K) := by
      intro r hr
      rw [Module.mem_annihilator]
      intro y
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective K y
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
        (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.smul_mem_smul hr Submodule.mem_top),
        Submodule.Quotient.mk_zero]
    have hne : Module.annihilator R ((M ⧸ (p.asIdeal • (⊤ : Submodule R M))) ⧸ K) ≠ ⊤ := fun ht ↦
      (not_subsingleton_iff_nontrivial.mpr hcoc.nontrivial) (Module.annihilator_eq_top_iff.mp ht)
    exact (hp_max.eq_of_le hne hle).ge
  exact cosupport_subset_of_surjective _ (Submodule.mkQ_surjective _) hmemQ

/-- For an ideal $I \le R$ and a maximal ideal $\mathfrak{p}$,
$\mathfrak{p} \in \mathrm{Cosupp}_R(R / I)$ if and only if $I \subseteq \mathfrak{p}$. -/
theorem mem_cosupport_quotient_ideal_iff_of_isMaximal (I : Ideal R) {p : PrimeSpectrum R}
    (hp_max : p.asIdeal.IsMaximal) :
    p ∈ cosupport R (R ⧸ I) ↔ I ≤ p.asIdeal := by
  have : Module.Finite R (R ⧸ I) := Module.Finite.of_surjective _ (Submodule.mkQ_surjective I)
  rw [mem_cosupport_iff_of_isMaximal_of_finite hp_max, Ideal.annihilator_quotient]

private lemma isMaximal_of_annihilator_le_of_finite_isArtinian
    [Module.Finite R M] [IsArtinian R M] {p : Ideal R} [hp : p.IsPrime]
    (hle : Module.annihilator R M ≤ p) : p.IsMaximal := by
  obtain ⟨s, hs⟩ := ‹Module.Finite R M›
  let φ : R →ₗ[R] (↥s → M) :=
    { toFun := fun r x ↦ r • x.1
      map_add' := fun a b ↦ funext fun x ↦ add_smul a b x.1
      map_smul' := fun a r ↦ funext fun x ↦ mul_smul a r x.1 }
  have hker : LinearMap.ker φ = Module.annihilator R M := by
    ext r
    rw [LinearMap.mem_ker, Module.mem_annihilator, funext_iff, Subtype.forall]
    refine ⟨fun h n ↦ ?_, fun h x _ ↦ h x⟩
    refine Submodule.span_induction (p := fun n _ ↦ r • n = 0) (fun y hy ↦ h y hy) (smul_zero r)
      (fun a b _ _ ha hb ↦ by rw [smul_add, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [smul_comm, ha, smul_zero]) (hs ▸ Submodule.mem_top)
  have : IsArtinian R (R ⧸ LinearMap.ker φ) :=
    isArtinian_of_injective _ φ.quotKerEquivRange.injective
  have : IsArtinian R (R ⧸ Module.annihilator R M) :=
    isArtinian_of_linearEquiv (Submodule.quotEquivOfEq _ _ hker)
  have : IsArtinianRing (R ⧸ Module.annihilator R M) := isArtinian_of_tower R ‹_›
  let P : Ideal (R ⧸ Module.annihilator R M) :=
    p.map (Ideal.Quotient.mk (Module.annihilator R M))
  have : P.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by simpa [Ideal.mk_ker] using hle)
  have : P.IsMaximal := IsArtinianRing.isMaximal_of_isPrime P
  let g : R →+* (R ⧸ Module.annihilator R M) ⧸ P :=
    (Ideal.Quotient.mk P).comp (Ideal.Quotient.mk (Module.annihilator R M))
  have hg_surj : Function.Surjective g :=
    Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
  have hg_ker : RingHom.ker g = p := by
    have hcomap : P.comap (Ideal.Quotient.mk (Module.annihilator R M)) = p := by
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
        ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
      exact sup_of_le_left hle
    rw [← hcomap]
    ext x
    simp [g, Ideal.Quotient.eq_zero_iff_mem]
  let _ : Field ((R ⧸ Module.annihilator R M) ⧸ P) := Ideal.Quotient.field P
  exact Ideal.Quotient.maximal_of_isField _
    (((Ideal.quotEquivOfEq hg_ker).symm.trans
      (RingHom.quotientKerEquivOfSurjective hg_surj)).toMulEquiv.isField (Field.toIsField _))

/-- For a finitely generated Artinian module $M$ over a commutative ring $R$ (i.e. a finite-length
module), $\mathrm{Cosupp}_R(M) = \mathrm{Supp}_R(M)$. -/
theorem cosupport_eq_support (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [IsArtinian R M] : cosupport R M = support R M := by
  refine subset_antisymm
    (cosupport_subset_zeroLocus_annihilator.trans (support_eq_zeroLocus (R := R) (M := M)).ge) ?_
  intro p hp
  have hann : Module.annihilator R M ≤ p.asIdeal := Module.mem_support_iff_of_finite.mp hp
  have hmax : p.asIdeal.IsMaximal :=
    isMaximal_of_annihilator_le_of_finite_isArtinian (M := M) hann
  exact (mem_cosupport_iff_of_isMaximal_of_finite hmax).mpr hann

/-- For an Artinian cyclic quotient module $R / I$, $\mathrm{Cosupp}_R(R / I) = \mathcal{V}(I)$. -/
theorem cosupport_quotient_ideal (I : Ideal R) [IsArtinian R (R ⧸ I)] :
    cosupport R (R ⧸ I) = PrimeSpectrum.zeroLocus (I : Set R) := by
  have : Module.Finite R (R ⧸ I) := Module.Finite.of_surjective _ (Submodule.mkQ_surjective I)
  rw [cosupport_eq_support R (R ⧸ I), support_eq_zeroLocus, Ideal.annihilator_quotient]

/-- For an Artinian cyclic quotient $R / I$, membership in $\mathrm{Cosupp}_R(R / I)$ is equivalent
to $I \subseteq \mathfrak{p}$. -/
theorem mem_cosupport_quotient_ideal_iff (I : Ideal R) [IsArtinian R (R ⧸ I)]
    {p : PrimeSpectrum R} :
    p ∈ cosupport R (R ⧸ I) ↔ I ≤ p.asIdeal := by
  rw [cosupport_quotient_ideal, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]

/-- For a finitely generated module $M$ over a Noetherian ring $R$, the cosupport consists
precisely of the maximal ideals in $\mathrm{Supp}_R(M)$. -/
theorem cosupport_eq_support_inter_maximal [IsNoetherianRing R] [Module.Finite R M] :
    cosupport R M = support R M ∩ {p | p.asIdeal.IsMaximal} := by
  ext p
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  refine ⟨fun hp ↦ ⟨(support_eq_zeroLocus (R := R) (M := M)).ge
      (cosupport_subset_zeroLocus_annihilator hp), ?_⟩, fun ⟨hp_supp, hp_max⟩ ↦
      (mem_cosupport_iff_of_isMaximal_of_finite hp_max).mpr (mem_support_iff_of_finite.mp hp_supp)⟩
  obtain ⟨N, ⟨x, hx_ne, hx_mem⟩, hann⟩ := hp
  have hfinQ : Module.Finite R (M ⧸ N) :=
    Module.Finite.of_surjective N.mkQ (Submodule.mkQ_surjective N)
  let m : Ideal R := (Submodule.span R {x}).annihilator
  have hm_mem : ∀ r : R, r ∈ m ↔ r • x = 0 := Submodule.mem_annihilator_span_singleton x
  have hm_max : m.IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨fun h1 ↦ hx_ne (by simpa [hm_mem] using h1), fun J a hmJ ha_not haJ ↦ ?_⟩
    have hax_ne : a • x ≠ 0 := fun h ↦ ha_not ((hm_mem a).mpr h)
    have hspan_ne : Submodule.span R {a • x} ≠ ⊥ := by
      intro hbot
      have : a • x ∈ (⊥ : Submodule R (M ⧸ N)) := hbot ▸ Submodule.subset_span rfl
      exact hax_ne ((Submodule.mem_bot R).mp this)
    obtain ⟨b, hba⟩ := Submodule.mem_span_singleton.mp (hx_mem _ hspan_ne)
    have hsub : 1 - b * a ∈ m := by
      rw [hm_mem, sub_smul, one_smul, mul_smul, hba, sub_self]
    have h1 : (1 : R) = (1 - b * a) + b * a := by ring
    rw [h1]
    exact J.add_mem (hmJ hsub) (J.mul_mem_left b haJ)
  have hm_le_rad : m ≤ (Module.annihilator R (M ⧸ N)).radical := by
    intro r hr
    have hrx : r • x = 0 := (hm_mem r).mp hr
    have hnil : ∀ y : M ⧸ N, ∃ n : ℕ, r ^ n • y = 0 := by
      intro y
      let f : ℕ →o Ideal R :=
        { toFun := fun n ↦ (Submodule.span R {r ^ n • y}).annihilator
          monotone' := fun i j hij a ha ↦ by
            rw [Submodule.mem_annihilator_span_singleton] at ha ⊢
            obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
            rw [pow_add, mul_comm, mul_smul, smul_comm, ha, smul_zero] }
      obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance f
      refine ⟨n, ?_⟩
      by_contra hy_ne
      have hspan_ne : Submodule.span R {r ^ n • y} ≠ ⊥ := by
        intro hbot
        have : r ^ n • y ∈ (⊥ : Submodule R (M ⧸ N)) := hbot ▸ Submodule.subset_span rfl
        exact hy_ne ((Submodule.mem_bot R).mp this)
      obtain ⟨a, hay⟩ := Submodule.mem_span_singleton.mp (hx_mem _ hspan_ne)
      have ha_succ : a ∈ f (n + 1) := by
        change a ∈ (Submodule.span R {r ^ (n + 1) • y}).annihilator
        rw [Submodule.mem_annihilator_span_singleton, pow_succ', mul_smul, smul_comm, hay, hrx]
      have ha_n : a ∈ f n := (hn (n + 1) (Nat.le_succ n)).symm ▸ ha_succ
      rw [show f n = (Submodule.span R {r ^ n • y}).annihilator from rfl,
        Submodule.mem_annihilator_span_singleton] at ha_n
      exact hx_ne (hay.symm.trans ha_n)
    choose n hn using hnil
    obtain ⟨s, hs⟩ := hfinQ
    refine ⟨s.sup n, Module.mem_annihilator.mpr fun z ↦ ?_⟩
    refine Submodule.span_induction (p := fun z _ ↦ r ^ (s.sup n) • z = 0)
      (fun y hy ↦ ?_) (smul_zero _)
      (fun a b _ _ ha hb ↦ by rw [smul_add, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [smul_comm, ha, smul_zero]) (hs ▸ Submodule.mem_top)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := n) hy)
    rw [hd, pow_add, mul_comm, mul_smul, hn y, smul_zero]
  have hm_le_p : m ≤ p.asIdeal := by
    calc m ≤ (Module.annihilator R (M ⧸ N)).radical := hm_le_rad
      _ ≤ p.asIdeal.radical := Ideal.radical_mono hann
      _ = p.asIdeal := p.isPrime.radical
  exact hm_max.eq_of_le p.isPrime.ne_top hm_le_p ▸ hm_max

end Module

end Cosupport

/-! ### Second (coprime) modules and attached primes -/

section AttachedPrimes

namespace Module

variable (R : Type*) (M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

/-- An $R$-module $M$ over a commutative ring $R$ is *second* (also called *coprime*) if $M \ne 0$
and for every $r \in R$, left multiplication by $r$ on $M$ is either surjective or zero. -/
def IsSecond : Prop :=
  Nontrivial M ∧
    ∀ r : R, Function.Surjective (LinearMap.lsmul R M r) ∨ LinearMap.lsmul R M r = 0

/-- Definitional unfolding of `Module.IsSecond`. -/
theorem isSecond_def :
    IsSecond R M ↔ Nontrivial M ∧
      ∀ r : R, Function.Surjective (LinearMap.lsmul R M r) ∨ LinearMap.lsmul R M r = 0 :=
  Iff.rfl

variable {R M}

/-- Every second $R$-module is nontrivial. -/
theorem IsSecond.nontrivial (hM : IsSecond R M) : Nontrivial M := hM.1

/-- The annihilator of a second $R$-module is a prime ideal. -/
theorem IsSecond.isPrime_annihilator (hM : IsSecond R M) :
    (Module.annihilator R M).IsPrime := by
  rw [Ideal.isPrime_iff]
  refine ⟨fun htop ↦ (not_subsingleton_iff_nontrivial.mpr hM.nontrivial)
    (Module.annihilator_eq_top_iff.mp htop), fun {a b} hab ↦ ?_⟩
  by_cases ha : a ∈ Module.annihilator R M
  · exact Or.inl ha
  · right
    have hsurj : Function.Surjective (LinearMap.lsmul R M a) :=
      (hM.2 a).resolve_right fun h0 ↦ ha (Module.mem_annihilator_iff_lsmul_eq_zero.mpr h0)
    rw [Module.mem_annihilator]
    intro m
    obtain ⟨x, rfl⟩ := hsurj m
    change b • (a • x) = 0
    rw [← mul_smul, mul_comm]
    exact Module.mem_annihilator.mp hab x

/-- Any nonzero quotient $M / K$ ($K < \top$) of a second $R$-module $M$ is again second. -/
theorem IsSecond.quotient (hM : IsSecond R M) {K : Submodule R M} (hK : K < ⊤) :
    IsSecond R (M ⧸ K) := by
  refine ⟨Submodule.Quotient.nontrivial_iff.mpr hK.ne_top, fun r ↦ ?_⟩
  rcases hM.2 r with hsurj | hzero
  · left
    intro q
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective K q
    obtain ⟨m', hm'⟩ := hsurj m
    exact ⟨Submodule.Quotient.mk m', by
      rw [LinearMap.lsmul_apply, ← Submodule.Quotient.mk_smul, show r • m' = m from hm']⟩
  · right
    refine LinearMap.ext fun q ↦ ?_
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective K q
    have hm : r • m = 0 := LinearMap.congr_fun hzero m
    rw [LinearMap.lsmul_apply, ← Submodule.Quotient.mk_smul, hm, Submodule.Quotient.mk_zero,
      LinearMap.zero_apply]

/-- Any nonzero quotient $M / K$ ($K < \top$) of a second $R$-module $M$ has the same annihilator
as $M$. -/
theorem IsSecond.annihilator_quotient (hM : IsSecond R M) {K : Submodule R M} (hK : K < ⊤) :
    Module.annihilator R (M ⧸ K) = Module.annihilator R M := by
  refine le_antisymm ?_ (K.mkQ.annihilator_le_of_surjective (Submodule.mkQ_surjective K))
  intro r hr
  by_contra hrM
  have hsurj : Function.Surjective (LinearMap.lsmul R M r) :=
    (hM.2 r).resolve_right fun h0 ↦ hrM (Module.mem_annihilator_iff_lsmul_eq_zero.mpr h0)
  have hnt : Nontrivial (M ⧸ K) := Submodule.Quotient.nontrivial_iff.mpr hK.ne_top
  obtain ⟨y, hy⟩ := exists_ne (0 : M ⧸ K)
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective K y
  obtain ⟨m', hm'⟩ := hsurj m
  have h0 : r • Submodule.Quotient.mk m' = (0 : M ⧸ K) :=
    Module.mem_annihilator.mp hr (Submodule.Quotient.mk m')
  rw [← Submodule.Quotient.mk_smul, show r • m' = m from hm'] at h0
  exact hy h0

private lemma isSecond_of_linearEquiv {N : Type*} [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) (hM : IsSecond R M) : IsSecond R N := by
  obtain ⟨⟨x, y, hxy⟩, hMr⟩ := hM
  refine ⟨⟨⟨e x, e y, fun h ↦ hxy (e.injective h)⟩⟩, fun r ↦ ?_⟩
  rcases hMr r with hsurj | hzero
  · left
    intro b
    obtain ⟨a, ha⟩ := hsurj (e.symm b)
    exact ⟨e a, by
      change r • e a = b
      rw [← map_smul]
      exact (congrArg e ha).trans (e.apply_symm_apply b)⟩
  · right
    refine LinearMap.ext fun b ↦ ?_
    have hb : r • e.symm b = 0 := LinearMap.congr_fun hzero (e.symm b)
    rw [LinearMap.lsmul_apply, ← e.apply_symm_apply b, ← map_smul, hb, map_zero,
      LinearMap.zero_apply]

end Module

namespace LinearEquiv

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- Being second transfers across $R$-linear equivalences. -/
theorem isSecond_iff (e : M ≃ₗ[R] N) :
    Module.IsSecond R M ↔ Module.IsSecond R N :=
  ⟨Module.isSecond_of_linearEquiv e, Module.isSecond_of_linearEquiv e.symm⟩

end LinearEquiv

namespace Module

variable {R : Type*} [CommRing R]

/-- A prime ideal $\mathfrak{p}$ of $R$ is an *attached prime* of an $R$-module $M$ if there exists
a submodule $N \le M$ such that $M / N$ is second (coprime) with $\mathrm{Ann}_R(M / N) =
\mathfrak{p}$. -/
def IsAttachedPrime (p : Ideal R) (M : Type*) [AddCommGroup M] [Module R M] : Prop :=
  p.IsPrime ∧ ∃ N : Submodule R M, IsSecond R (M ⧸ N) ∧ p = Module.annihilator R (M ⧸ N)

/-- Definitional unfolding of `Module.IsAttachedPrime`. -/
theorem isAttachedPrime_def {p : Ideal R} {M : Type*} [AddCommGroup M] [Module R M] :
    IsAttachedPrime p M ↔
      p.IsPrime ∧ ∃ N : Submodule R M, IsSecond R (M ⧸ N) ∧ p = Module.annihilator R (M ⧸ N) :=
  Iff.rfl

/-- `Module.IsAttachedPrime p M` holds if and only if $M$ admits a second quotient $M / N$ with
$\mathrm{Ann}_R(M / N) = p$ (primality of $p$ being automatic). -/
theorem isAttachedPrime_iff {p : Ideal R} {M : Type*} [AddCommGroup M] [Module R M] :
    IsAttachedPrime p M ↔
      ∃ N : Submodule R M, IsSecond R (M ⧸ N) ∧ p = Module.annihilator R (M ⧸ N) :=
  ⟨fun h ↦ h.2, fun ⟨N, hsec, hp⟩ ↦ ⟨hp ▸ hsec.isPrime_annihilator, N, hsec, hp⟩⟩

/-- If `Module.IsAttachedPrime p M`, then `p` is a prime ideal. -/
theorem IsAttachedPrime.isPrime {p : Ideal R} {M : Type*} [AddCommGroup M] [Module R M]
    (hp : IsAttachedPrime p M) : p.IsPrime := hp.1

variable (R) in
/-- The set of attached prime ideals of an $R$-module $M$. -/
def attachedPrimes (M : Type*) [AddCommGroup M] [Module R M] : Set (Ideal R) :=
  {p | IsAttachedPrime p M}

/-- Membership in `Module.attachedPrimes R M` is equivalent to `Module.IsAttachedPrime p M`. -/
@[simp, grind =]
theorem mem_attachedPrimes_iff {p : Ideal R} {M : Type*} [AddCommGroup M] [Module R M] :
    p ∈ attachedPrimes R M ↔ IsAttachedPrime p M := Iff.rfl

instance instIsPrimeAttachedPrimes {M : Type*} [AddCommGroup M] [Module R M]
    (p : attachedPrimes R M) : p.1.IsPrime :=
  IsAttachedPrime.isPrime (mem_attachedPrimes_iff.mp p.2)

variable (R) in
/-- The prime-spectrum locus of attached primes of an $R$-module $M$. -/
def attachedPrimeSpectrum (M : Type*) [AddCommGroup M] [Module R M] : Set (PrimeSpectrum R) :=
  {p | p.asIdeal ∈ attachedPrimes R M}

/-- Membership in `Module.attachedPrimeSpectrum R M` is equivalent to
`p.asIdeal ∈ Module.attachedPrimes R M`. -/
@[simp, grind =]
theorem mem_attachedPrimeSpectrum_iff {M : Type*} [AddCommGroup M] [Module R M]
    {p : PrimeSpectrum R} :
    p ∈ attachedPrimeSpectrum R M ↔ p.asIdeal ∈ attachedPrimes R M := Iff.rfl

variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Every attached prime of $M$ belongs to $\mathrm{Cosupp}_R(M)$. -/
theorem attachedPrimes_subset_cosupport {p : Ideal R} (hp : p ∈ attachedPrimes R M) :
    ∃ hprime : p.IsPrime, ⟨p, hprime⟩ ∈ cosupport R M := by
  rw [mem_attachedPrimes_iff, isAttachedPrime_def] at hp
  obtain ⟨hprime, K, hsec, rfl⟩ := hp
  have hnt : Nontrivial (M ⧸ K) := hsec.nontrivial
  obtain ⟨q, hq⟩ := exists_ne (0 : M ⧸ K)
  obtain ⟨L, _, hqL, hcoc⟩ := exists_le_isCocyclic_quotient (R := R) (K₀ := ⊥) (by simpa using hq)
  have hL_lt : L < ⊤ := lt_of_le_of_ne le_top fun htop ↦ hqL (htop ▸ Submodule.mem_top)
  have hmemQ : (⟨Module.annihilator R (M ⧸ K), hprime⟩ : PrimeSpectrum R) ∈ cosupport R (M ⧸ K) :=
    ⟨L, hcoc, (hsec.annihilator_quotient hL_lt).le⟩
  exact ⟨hprime, cosupport_subset_of_surjective K.mkQ (Submodule.mkQ_surjective K) hmemQ⟩

/-- As subsets of $\mathrm{Spec}(R)$, $\mathrm{Att}_R(M) \subseteq \mathrm{Cosupp}_R(M)$. -/
theorem attachedPrimeSpectrum_subset_cosupport : attachedPrimeSpectrum R M ⊆ cosupport R M := by
  intro p hp
  obtain ⟨_, hmem⟩ := attachedPrimes_subset_cosupport hp
  exact hmem

/-- A surjective $R$-linear map $f : M \to N$ induces
$\mathrm{Att}_R(N) \subseteq \mathrm{Att}_R(M)$. -/
theorem attachedPrimes_surjective_subset (f : M →ₗ[R] N) (hf : Function.Surjective f) :
    attachedPrimes R N ⊆ attachedPrimes R M := by
  intro p hp
  rw [mem_attachedPrimes_iff, isAttachedPrime_def] at hp ⊢
  obtain ⟨hprime, K, hsec, rfl⟩ := hp
  have hsurj : Function.Surjective (K.mkQ ∘ₗ f) := (Submodule.mkQ_surjective K).comp hf
  let e := LinearMap.quotKerEquivOfSurjective (K.mkQ ∘ₗ f) hsurj
  exact ⟨hprime, LinearMap.ker (K.mkQ ∘ₗ f), e.isSecond_iff.mpr hsec, e.annihilator_eq.symm⟩

end Module

namespace LinearEquiv

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- Linearly equivalent $R$-modules have identical attached primes. -/
theorem attachedPrimes_eq (e : M ≃ₗ[R] N) :
    Module.attachedPrimes R M = Module.attachedPrimes R N :=
  (Module.attachedPrimes_surjective_subset e.symm.toLinearMap e.symm.surjective).antisymm
    (Module.attachedPrimes_surjective_subset e.toLinearMap e.surjective)

/-- Linearly equivalent $R$-modules have identical attached prime spectra. -/
theorem attachedPrimeSpectrum_eq (e : M ≃ₗ[R] N) :
    Module.attachedPrimeSpectrum R M = Module.attachedPrimeSpectrum R N := by
  ext p; simp [e.attachedPrimes_eq]

end LinearEquiv

namespace Module

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Every subsingleton $R$-module has no attached primes. -/
@[simp]
theorem attachedPrimes_subsingleton [Subsingleton M] : attachedPrimes R M = ∅ := by
  ext p
  simp only [mem_attachedPrimes_iff, isAttachedPrime_def, Set.mem_empty_iff_false, iff_false,
    not_and, not_exists]
  intro hp K _ heq
  exact hp.ne_top (heq.trans (Module.annihilator_eq_top_iff.mpr inferInstance))

/-- Every subsingleton $R$-module has empty attached prime spectrum. -/
@[simp]
theorem attachedPrimeSpectrum_subsingleton [Subsingleton M] : attachedPrimeSpectrum R M = ∅ := by
  ext p; simp

/-- For any ideal $I \le R$, $\mathrm{Att}_R(M / I M) = \{\mathfrak{p} \in \mathrm{Att}_R(M) \mid
I \subseteq \mathfrak{p}\}$. -/
theorem attachedPrimes_quotient_ideal_smul_top (I : Ideal R) :
    attachedPrimes R (M ⧸ (I • (⊤ : Submodule R M))) =
      {p ∈ attachedPrimes R M | I ≤ p} := by
  ext p
  rw [Set.mem_ofPred_eq]
  refine ⟨fun hp ↦ ⟨attachedPrimes_surjective_subset _ (Submodule.mkQ_surjective _) hp, ?_⟩,
    fun ⟨hp, hIp⟩ ↦ ?_⟩
  · obtain ⟨_, hmem⟩ := attachedPrimes_subset_cosupport hp
    exact (cosupport_quotient_smul_top_subset I hmem).1
  · change p ∈ attachedPrimes R (M ⧸ (I • (⊤ : Submodule R M)))
    rw [mem_attachedPrimes_iff, isAttachedPrime_def] at hp ⊢
    obtain ⟨hprime, N, hsec, hpN⟩ := hp
    have hle : I • (⊤ : Submodule R M) ≤ N := by
      rw [Submodule.smul_le]
      intro r hr m _
      rw [← Submodule.Quotient.mk_eq_zero N, Submodule.Quotient.mk_smul]
      exact Module.mem_annihilator.mp (hpN ▸ hIp hr) (Submodule.Quotient.mk m)
    let e := Submodule.quotientQuotientEquivQuotient (I • (⊤ : Submodule R M)) N hle
    exact ⟨hprime, N.map (I • (⊤ : Submodule R M)).mkQ, e.isSecond_iff.mpr hsec,
      hpN.trans e.symm.annihilator_eq⟩

/-- For any $x \in R$, $\mathrm{Att}_R(M / x M) = \{\mathfrak{p} \in \mathrm{Att}_R(M) \mid
x \in \mathfrak{p}\}$. -/
theorem attachedPrimes_quotientSMulTop_singleton (x : R) :
    attachedPrimes R (M ⧸ (x • (⊤ : Submodule R M))) =
      {p ∈ attachedPrimes R M | x ∈ p} := by
  have hspan : (Ideal.span {x} : Ideal R) • (⊤ : Submodule R M) = x • (⊤ : Submodule R M) :=
    Submodule.ideal_span_singleton_smul x ⊤
  rw [(Submodule.quotEquivOfEq _ _ hspan.symm).attachedPrimes_eq,
    attachedPrimes_quotient_ideal_smul_top]
  simp

/-- For any ideal $I \le R$, $\mathrm{Att}_R((R / I) \otimes_R M) =
\{\mathfrak{p} \in \mathrm{Att}_R(M) \mid I \subseteq \mathfrak{p}\}$. -/
theorem attachedPrimes_quotient_ideal_tensorProduct (I : Ideal R) :
    attachedPrimes R ((R ⧸ I) ⊗[R] M) = {p ∈ attachedPrimes R M | I ≤ p} := by
  rw [LinearEquiv.attachedPrimes_eq (TensorProduct.quotTensorEquivQuotSMul M I),
    attachedPrimes_quotient_ideal_smul_top]

/-- For a finitely generated module $M$ over any commutative ring $R$, the attached primes of $M$
are precisely the maximal ideals in $\mathrm{Supp}_R(M)$. -/
theorem attachedPrimeSpectrum_eq_support_inter_maximal [Module.Finite R M] :
    attachedPrimeSpectrum R M = support R M ∩ {p | p.asIdeal.IsMaximal} := by
  ext p
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_attachedPrimeSpectrum_iff,
    mem_attachedPrimes_iff]
  constructor
  · intro hp
    refine ⟨(support_eq_zeroLocus (R := R) (M := M)).ge
      (cosupport_subset_zeroLocus_annihilator (attachedPrimeSpectrum_subset_cosupport hp)), ?_⟩
    obtain ⟨hprime, N, hsec, hpN⟩ := hp
    have hfinQ : Module.Finite R (M ⧸ N) :=
      Module.Finite.of_surjective N.mkQ (Submodule.mkQ_surjective N)
    rw [Ideal.isMaximal_iff]
    refine ⟨fun h1 ↦ hprime.ne_top ((Ideal.eq_top_iff_one _).mpr h1), fun J r hpJ hr_not hrJ ↦ ?_⟩
    have hsurj : Function.Surjective (LinearMap.lsmul R (M ⧸ N) r) :=
      (hsec.2 r).resolve_right fun h0 ↦
        hr_not (hpN.symm ▸ Module.mem_annihilator_iff_lsmul_eq_zero.mpr h0)
    have hle_smul : (⊤ : Submodule R (M ⧸ N)) ≤ (Ideal.span {r}) • (⊤ : Submodule R (M ⧸ N)) := by
      intro q _
      obtain ⟨q', hq'⟩ := hsurj q
      rw [← hq']
      exact Submodule.smul_mem_smul (Ideal.subset_span rfl) Submodule.mem_top
    obtain ⟨s, hs_sub, hs_ann⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
      (Ideal.span {r}) (⊤ : Submodule R (M ⧸ N)) Module.Finite.fg_top hle_smul
    have hsp : s ∈ p.asIdeal :=
      hpN.symm ▸ Module.mem_annihilator.mpr fun q ↦ hs_ann q Submodule.mem_top
    have hs_sub_J : s - 1 ∈ J := (Ideal.span_singleton_le_iff_mem J).mpr hrJ hs_sub
    have h1 : (1 : R) = s - (s - 1) := by ring
    rw [h1]
    exact J.sub_mem (hpJ hsp) hs_sub_J
  · rintro ⟨hp_supp, hp_max⟩
    have hann : Module.annihilator R M ≤ p.asIdeal := mem_support_iff_of_finite.mp hp_supp
    have hnt := quotient_maximal_smul_top_nontrivial hp_max hann
    have hp_le_ann : p.asIdeal ≤ Module.annihilator R (M ⧸ (p.asIdeal • (⊤ : Submodule R M))) := by
      intro r hr
      rw [Module.mem_annihilator]
      intro q
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_smul hr Submodule.mem_top
    have hann_ne : Module.annihilator R (M ⧸ (p.asIdeal • (⊤ : Submodule R M))) ≠ ⊤ := fun ht ↦
      (not_subsingleton_iff_nontrivial.mpr hnt) (Module.annihilator_eq_top_iff.mp ht)
    have hp_eq : p.asIdeal = Module.annihilator R (M ⧸ (p.asIdeal • (⊤ : Submodule R M))) :=
      hp_max.eq_of_le hann_ne hp_le_ann
    refine ⟨p.isPrime, p.asIdeal • (⊤ : Submodule R M), ⟨hnt, fun r ↦ ?_⟩, hp_eq⟩
    by_cases hr : r ∈ p.asIdeal
    · right
      exact Module.mem_annihilator_iff_lsmul_eq_zero.mp (hp_le_ann hr)
    · left
      have h1 : (1 : R) ∈ p.asIdeal ⊔ Ideal.span {r} :=
        (Ideal.isMaximal_iff.mp hp_max).2 (p.asIdeal ⊔ Ideal.span {r}) r le_sup_left hr
          (Submodule.mem_sup_right (Ideal.subset_span rfl))
      obtain ⟨b, hb, c, hc, hbc⟩ := Submodule.mem_sup.mp h1
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hc
      intro q
      refine ⟨a • q, ?_⟩
      change r • (a • q) = q
      have hbq : b • q = 0 := Module.mem_annihilator.mp (hp_le_ann hb) q
      calc r • (a • q) = (a * r) • q := by rw [← mul_smul, mul_comm]
        _ = (b + a * r) • q := by rw [add_smul, hbq, zero_add]
        _ = (1 : R) • q := by rw [hbc]
        _ = q := one_smul R q

end Module

end AttachedPrimes
