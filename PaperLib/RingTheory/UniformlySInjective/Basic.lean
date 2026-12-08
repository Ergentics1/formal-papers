module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.BilinearMap

import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Projection

/-!
# Uniformly `S`-Torsion Modules, `u`-`S`-Morphisms, and `u`-`S`-Exact Sequences

Foundational definitions and permanence results for uniformly $S$-torsion ($u$-$S$-torsion) modules,
$u$-$S$-monomorphisms, $u$-$S$-epimorphisms, $u$-$S$-isomorphisms, $u$-$S$-exact and short
$u$-$S$-exact sequences, $u$-$S$-split sequences, and $u$-$S$-direct summands over a commutative
ring $R$ with respect to a multiplicative submonoid $S \subseteq R$.

## Main declarations

- `Module.IsUSTorsion`, `Module.isUSTorsion_def`, `Module.isUSTorsion_iff`: modules annihilated
  uniformly by some element $s \in S$, together with permanence under submonoid enlargement,
  submodules, quotients, injective preimages, surjective images, linear equivalences, binary and
  finite products, three-term exact extensions (`Module.IsUSTorsion.of_exact`), and collapse to
  `Subsingleton` when $S$ consists of units (`Module.isUSTorsion_iff_subsingleton_of_isUnit`).
- `LinearMap.IsUSMono`, `LinearMap.IsUSEpi`, `LinearMap.IsUSIso`, `Module.IsUSIsomorphic`:
  $u$-$S$-monomorphisms, $u$-$S$-epimorphisms (including the Hom-precomposition criterion
  `LinearMap.isUSEpi_lcomp_iff`), $u$-$S$-isomorphisms, Zhang--Qi quasi-inverses
  (`LinearMap.IsUSIso.exists_isUSIso_comp_eq_smul_id`), and the $u$-$S$-isomorphism equivalence
  relation on $R$-modules.
- `LinearMap.IsUSExact`, `LinearMap.IsUSShortExact`, `LinearMap.IsUSSplit`: $u$-$S$-exact, short
  $u$-$S$-exact, and $u$-$S$-split sequences, simultaneous uniform annihilator witnesses
  (`LinearMap.IsUSShortExact.exists_uniform_mem`), and the Kim--Mahdou--Oubouhou--Zhang right
  $u$-$S$-splitting and direct-sum decomposition theorems
  (`LinearMap.IsUSShortExact.exists_right_split`,
  `LinearMap.IsUSShortExact.isUSIsomorphic_prod`).
- `Submodule.IsUSDirectSummand`, `Submodule.isUSDirectSummand_iff_isUSSplit_subtype`,
  `Submodule.isUSDirectSummand_iff_exists_isUSTorsion`,
  `Submodule.isUSDirectSummand_iff_exists_isCompl_of_isUnit`,
  `Submodule.isUSDirectSummand_of_isUSSplit_subtype`, `Submodule.isUSDirectSummand_of_isCompl`:
  $u$-$S$-direct summands of $R$-modules.
- `Module.isUSTorsion_zmod_two_powers_two`, `Module.not_isUSTorsion_int_powers_two`,
  `Submodule.not_isUSDirectSummand_span_two_int_bot`,
  `Submodule.isUSDirectSummand_span_two_int_powers_two`: concrete positive and negative
  $\mathbb{Z}$-module witnesses.
-/

@[expose] public section

/-! ### 1. Uniformly `S`-Torsion Modules -/

namespace Module

/-- An `R`-module `M` is uniformly `S`-torsion (`u`-`S`-torsion) with respect to a multiplicative
submonoid `S ≤ R` if there exists a single element `s ∈ S` that annihilates every `m : M`. -/
class IsUSTorsion (R : Type*) [CommRing R] (S : Submonoid R)
    (M : Type*) [AddCommGroup M] [Module R M] : Prop where
  /-- Existence of a uniform annihilator `s ∈ S` satisfying `s • m = 0` for all `m : M`. -/
  exists_smul_eq_zero : ∃ s ∈ S, ∀ m : M, s • m = 0

/-- Definitional unfolding of `Module.IsUSTorsion`. -/
theorem isUSTorsion_def (R : Type*) [CommRing R] (S : Submonoid R)
    (M : Type*) [AddCommGroup M] [Module R M] :
    IsUSTorsion R S M = (∃ s ∈ S, ∀ m : M, s • m = 0) :=
  propext ⟨fun h ↦ h.exists_smul_eq_zero, fun h ↦ ⟨h⟩⟩

section BasicUSTorsion

variable {R : Type*} [CommRing R]

/-- Equational characterization of `Module.IsUSTorsion R S M` by a uniform multiplier `s ∈ S`. -/
@[grind =]
theorem isUSTorsion_iff {S : Submonoid R} {M : Type*} [AddCommGroup M] [Module R M] :
    IsUSTorsion R S M ↔ ∃ s ∈ S, ∀ m : M, s • m = 0 :=
  ⟨fun h ↦ h.exists_smul_eq_zero, fun h ↦ ⟨h⟩⟩

/-- Every subsingleton `R`-module is uniformly `S`-torsion via `1 ∈ S`. -/
instance instIsUSTorsionOfSubsingleton {S : Submonoid R} {M : Type*} [AddCommGroup M]
    [Module R M] [Subsingleton M] : IsUSTorsion R S M :=
  ⟨⟨1, S.one_mem, fun m ↦ Subsingleton.elim (1 • m) 0⟩⟩

/-- Monotonicity of `Module.IsUSTorsion` with respect to submonoid inclusion `S' ≤ S`. -/
theorem IsUSTorsion.mono {S' S : Submonoid R} {M : Type*} [AddCommGroup M] [Module R M]
    (hS : S' ≤ S) [hM : IsUSTorsion R S' M] : IsUSTorsion R S M := by
  obtain ⟨s, hs, hm⟩ := hM.exists_smul_eq_zero
  exact ⟨⟨s, hS hs, hm⟩⟩

/-- Every submodule of a uniformly `S`-torsion module is uniformly `S`-torsion. -/
instance instIsUSTorsionSubmodule {S : Submonoid R} {M : Type*} [AddCommGroup M] [Module R M]
    [hM : IsUSTorsion R S M] (K : Submodule R M) : IsUSTorsion R S K := by
  obtain ⟨s, hs, hm⟩ := hM.exists_smul_eq_zero
  exact ⟨⟨s, hs, fun x ↦ Subtype.ext (hm x.1)⟩⟩

/-- Every quotient of a uniformly `S`-torsion module is uniformly `S`-torsion. -/
instance instIsUSTorsionQuotient {S : Submonoid R} {M : Type*} [AddCommGroup M] [Module R M]
    [hM : IsUSTorsion R S M] (K : Submodule R M) : IsUSTorsion R S (M ⧸ K) := by
  obtain ⟨s, hs, hm⟩ := hM.exists_smul_eq_zero
  refine ⟨⟨s, hs, ?_⟩⟩
  rintro ⟨m⟩
  change Submodule.Quotient.mk (s • m) = 0
  rw [hm m, Submodule.Quotient.mk_zero]

/-- Uniformly `S`-torsion pulls back along an injective `R`-linear map. -/
theorem IsUSTorsion.of_injective {S : Submonoid R} {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [hN : IsUSTorsion R S N] (f : M →ₗ[R] N)
    (hf : Function.Injective f) : IsUSTorsion R S M := by
  obtain ⟨s, hs, hn⟩ := hN.exists_smul_eq_zero
  refine ⟨⟨s, hs, fun m ↦ hf ?_⟩⟩
  rw [map_smul, hn (f m), map_zero]

/-- Uniformly `S`-torsion pushes forward along a surjective `R`-linear map. -/
theorem IsUSTorsion.of_surjective {S : Submonoid R} {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [hM : IsUSTorsion R S M] (f : M →ₗ[R] N)
    (hf : Function.Surjective f) : IsUSTorsion R S N := by
  obtain ⟨s, hs, hm⟩ := hM.exists_smul_eq_zero
  refine ⟨⟨s, hs, fun n ↦ ?_⟩⟩
  obtain ⟨m, rfl⟩ := hf n
  rw [← map_smul, hm m, map_zero]

/-- An `R`-linear equivalence preserves and reflects `Module.IsUSTorsion`. -/
theorem _root_.LinearEquiv.isUSTorsion_iff {S : Submonoid R} {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) :
    IsUSTorsion R S M ↔ IsUSTorsion R S N :=
  ⟨fun _ ↦ .of_surjective e.toLinearMap e.surjective,
    fun _ ↦ .of_injective e.toLinearMap e.injective⟩

/-- Binary product of two uniformly `S`-torsion modules is uniformly `S`-torsion. -/
instance instIsUSTorsionProd {S : Submonoid R} {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [hM : IsUSTorsion R S M] [hN : IsUSTorsion R S N] :
    IsUSTorsion R S (M × N) := by
  obtain ⟨s₁, hs₁, hm⟩ := hM.exists_smul_eq_zero
  obtain ⟨s₂, hs₂, hn⟩ := hN.exists_smul_eq_zero
  refine ⟨⟨s₁ * s₂, S.mul_mem hs₁ hs₂, fun p ↦ ?_⟩⟩
  ext
  · change (s₁ * s₂) • p.1 = 0
    rw [mul_comm, mul_smul, hm p.1, smul_zero]
  · change (s₁ * s₂) • p.2 = 0
    rw [mul_smul, hn p.2, smul_zero]

/-- Binary product `M × N` is uniformly `S`-torsion if and only if both factors are. -/
@[simp, grind =]
theorem isUSTorsion_prod_iff {S : Submonoid R} {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] :
    IsUSTorsion R S (M × N) ↔ IsUSTorsion R S M ∧ IsUSTorsion R S N :=
  ⟨fun _ ↦ ⟨.of_injective (LinearMap.inl R M N) LinearMap.inl_injective,
      .of_injective (LinearMap.inr R M N) LinearMap.inr_injective⟩,
    fun ⟨_, _⟩ ↦ inferInstance⟩

/-- Finite indexed product of uniformly `S`-torsion modules is uniformly `S`-torsion. -/
instance instIsUSTorsionPi {S : Submonoid R} {ι : Type*} {M : ι → Type*} [Finite ι]
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [h : ∀ i, IsUSTorsion R S (M i)] :
    IsUSTorsion R S (∀ i, M i) := by
  cases nonempty_fintype ι
  choose s hs hm using fun i ↦ (h i).exists_smul_eq_zero
  refine ⟨⟨∏ i : ι, s i, Submonoid.prod_mem S fun i _ ↦ hs i, fun f ↦ ?_⟩⟩
  ext i
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem s (Finset.mem_univ i)
  change (∏ j : ι, s j) • f i = 0
  rw [hc, mul_comm, mul_smul, hm i (f i), smul_zero]

/-- For a finite index type `ι`, the product `∀ i, M i` is uniformly `S`-torsion if and only if
each factor `M i` is uniformly `S`-torsion. -/
theorem isUSTorsion_pi_iff {S : Submonoid R} {ι : Type*} {M : ι → Type*} [Finite ι]
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] :
    IsUSTorsion R S (∀ i, M i) ↔ ∀ i, IsUSTorsion R S (M i) :=
  ⟨fun _ i ↦ .of_surjective (LinearMap.proj i) (LinearMap.proj_surjective i),
    fun _ ↦ inferInstance⟩

/-- In an exact pair `M →[f] N →[g] L`, if `M` and `LinearMap.range g` are uniformly `S`-torsion,
then `N` is uniformly `S`-torsion. -/
theorem IsUSTorsion.of_exact_range {S : Submonoid R} {M N L : Type*} [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup L] [Module R L]
    {f : M →ₗ[R] N} {g : N →ₗ[R] L} (hfg : Function.Exact f g)
    [hM : IsUSTorsion R S M] [hR : IsUSTorsion R S (LinearMap.range g)] :
    IsUSTorsion R S N := by
  obtain ⟨s₁, hs₁, hm⟩ := hM.exists_smul_eq_zero
  obtain ⟨s₂, hs₂, hr⟩ := hR.exists_smul_eq_zero
  refine ⟨⟨s₁ * s₂, S.mul_mem hs₁ hs₂, fun n ↦ ?_⟩⟩
  have hgn : g (s₂ • n) = 0 := by
    rw [map_smul]
    exact congrArg Subtype.val (hr ⟨g n, n, rfl⟩)
  obtain ⟨m, hm_eq⟩ := (hfg (s₂ • n)).mp hgn
  rw [mul_smul, ← hm_eq, ← map_smul, hm m, map_zero]

/-- Three-term exact extension for `Module.IsUSTorsion`: if `M →[f] N →[g] L` is exact and both
`M` and `L` are uniformly `S`-torsion, then `N` is uniformly `S`-torsion. -/
theorem IsUSTorsion.of_exact {S : Submonoid R} {M N L : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup L] [Module R L]
    {f : M →ₗ[R] N} {g : N →ₗ[R] L} (hfg : Function.Exact f g)
    [IsUSTorsion R S M] [IsUSTorsion R S L] : IsUSTorsion R S N :=
  .of_exact_range hfg

/-- Extension of `Module.IsUSTorsion` from a submodule `K ≤ M` and quotient `M ⧸ K` to `M`. -/
theorem IsUSTorsion.of_submodule_quotient {S : Submonoid R} {M : Type*} [AddCommGroup M]
    [Module R M] (K : Submodule R M) [IsUSTorsion R S K] [IsUSTorsion R S (M ⧸ K)] :
    IsUSTorsion R S M :=
  .of_exact (LinearMap.exact_subtype_mkQ K)

/-- When every element of `S` is a unit of `R`, `Module.IsUSTorsion R S M` collapses to
`Subsingleton M`. -/
theorem isUSTorsion_iff_subsingleton_of_isUnit {S : Submonoid R} {M : Type*} [AddCommGroup M]
    [Module R M] (hS : ∀ s ∈ S, IsUnit s) : IsUSTorsion R S M ↔ Subsingleton M := by
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  obtain ⟨s, hs, hm⟩ := h.exists_smul_eq_zero
  obtain ⟨u, rfl⟩ := hS s hs
  refine subsingleton_iff_forall_eq 0 |>.mpr fun m ↦ ?_
  calc
    m = (1 : R) • m := (one_smul R m).symm
    _ = (↑u⁻¹ * (u : R)) • m := by rw [Units.inv_mul]
    _ = (↑u⁻¹ : R) • ((u : R) • m) := mul_smul _ _ _
    _ = 0 := by rw [hm m, smul_zero]

end BasicUSTorsion

end Module

/-! ### 2. `u`-`S`-Monomorphisms, `u`-`S`-Epimorphisms, `u`-`S`-Isomorphisms, and Quasi-Inverses -/

namespace LinearMap

section Morphisms

variable {R : Type*} [CommRing R] {M N L : Type*}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup L] [Module R L]

/-- An `R`-linear map `f : M →ₗ[R] N` is a `u`-`S`-monomorphism if `LinearMap.ker f` is uniformly
`S`-torsion. -/
def IsUSMono (S : Submonoid R) (f : M →ₗ[R] N) : Prop :=
  Module.IsUSTorsion R S (LinearMap.ker f)

/-- Definitional unfolding of `LinearMap.IsUSMono`. -/
theorem isUSMono_def (S : Submonoid R) (f : M →ₗ[R] N) :
    f.IsUSMono S = Module.IsUSTorsion R S (LinearMap.ker f) := rfl

@[simp, grind =]
theorem isUSMono_iff {S : Submonoid R} {f : M →ₗ[R] N} :
    f.IsUSMono S ↔ ∃ s ∈ S, ∀ x : M, f x = 0 → s • x = 0 := by
  rw [isUSMono_def, Module.isUSTorsion_iff]
  refine ⟨fun ⟨s, hs, h⟩ ↦ ⟨s, hs, fun x hx ↦ congrArg Subtype.val (h ⟨x, hx⟩)⟩,
    fun ⟨s, hs, h⟩ ↦ ⟨s, hs, fun ⟨x, hx⟩ ↦ Subtype.ext (h x hx)⟩⟩

/-- Every injective `R`-linear map is a `u`-`S`-monomorphism. -/
theorem IsUSMono.of_injective {S : Submonoid R} {f : M →ₗ[R] N} (hf : Function.Injective f) :
    f.IsUSMono S :=
  isUSMono_iff.mpr ⟨1, S.one_mem, fun x hx ↦ by rw [hf (hx.trans f.map_zero.symm), smul_zero]⟩

/-- When `S` consists of units of `R`, `f.IsUSMono S` is equivalent to `Function.Injective f`. -/
theorem isUSMono_iff_injective_of_isUnit {S : Submonoid R} {f : M →ₗ[R] N}
    (hS : ∀ s ∈ S, IsUnit s) : f.IsUSMono S ↔ Function.Injective f := by
  refine ⟨fun hf x y hxy ↦ ?_, IsUSMono.of_injective⟩
  obtain ⟨s, hs, hker⟩ := isUSMono_iff.mp hf
  obtain ⟨u, rfl⟩ := hS s hs
  have hsub : (u : R) • (x - y) = 0 := hker (x - y) (by rw [map_sub, hxy, sub_self])
  have hzero : x - y = 0 := by
    calc
      x - y = (1 : R) • (x - y) := (one_smul R _).symm
      _ = (↑u⁻¹ * (u : R)) • (x - y) := by rw [Units.inv_mul]
      _ = (↑u⁻¹ : R) • ((u : R) • (x - y)) := mul_smul _ _ _
      _ = 0 := by rw [hsub, smul_zero]
  exact sub_eq_zero.mp hzero

/-- Composition of two `u`-`S`-monomorphisms is a `u`-`S`-monomorphism. -/
theorem IsUSMono.comp {S : Submonoid R} {f : M →ₗ[R] N} {g : N →ₗ[R] L}
    (hg : g.IsUSMono S) (hf : f.IsUSMono S) : (g ∘ₗ f).IsUSMono S := by
  obtain ⟨s₁, hs₁, hg_ker⟩ := isUSMono_iff.mp hg
  obtain ⟨s₂, hs₂, hf_ker⟩ := isUSMono_iff.mp hf
  refine isUSMono_iff.mpr ⟨s₂ * s₁, S.mul_mem hs₂ hs₁, fun x hx ↦ ?_⟩
  have hfx : f (s₁ • x) = 0 := by
    rw [map_smul]
    exact hg_ker (f x) hx
  rw [mul_smul]
  exact hf_ker (s₁ • x) hfx

/-- Product map of two `u`-`S`-monomorphisms is a `u`-`S`-monomorphism. -/
theorem IsUSMono.prodMap {M' N' : Type*} [AddCommGroup M'] [Module R M']
    [AddCommGroup N'] [Module R N'] {S : Submonoid R} {f : M →ₗ[R] N} {g : M' →ₗ[R] N'}
    (hf : f.IsUSMono S) (hg : g.IsUSMono S) : (f.prodMap g).IsUSMono S := by
  obtain ⟨s₁, hs₁, hf_ker⟩ := isUSMono_iff.mp hf
  obtain ⟨s₂, hs₂, hg_ker⟩ := isUSMono_iff.mp hg
  refine isUSMono_iff.mpr ⟨s₁ * s₂, S.mul_mem hs₁ hs₂, fun p hp ↦ ?_⟩
  have hp₁ : f p.1 = 0 := congrArg Prod.fst hp
  have hp₂ : g p.2 = 0 := congrArg Prod.snd hp
  ext
  · change (s₁ * s₂) • p.1 = 0
    rw [mul_comm, mul_smul, hf_ker p.1 hp₁, smul_zero]
  · change (s₁ * s₂) • p.2 = 0
    rw [mul_smul, hg_ker p.2 hp₂, smul_zero]

/-- The identity `R`-linear map is a `u`-`S`-monomorphism. -/
theorem isUSMono_id {S : Submonoid R} : (LinearMap.id : M →ₗ[R] M).IsUSMono S :=
  IsUSMono.of_injective Function.injective_id

/-- Left direct-sum injection `LinearMap.inl R M N` is a `u`-`S`-monomorphism. -/
theorem isUSMono_inl {S : Submonoid R} : (LinearMap.inl R M N).IsUSMono S :=
  IsUSMono.of_injective LinearMap.inl_injective

/-- Right direct-sum injection `LinearMap.inr R M N` is a `u`-`S`-monomorphism. -/
theorem isUSMono_inr {S : Submonoid R} : (LinearMap.inr R M N).IsUSMono S :=
  IsUSMono.of_injective LinearMap.inr_injective

/-- Submodule inclusion `K.subtype : K →ₗ[R] M` is a `u`-`S`-monomorphism. -/
theorem _root_.Submodule.isUSMono_subtype {S : Submonoid R} (K : Submodule R M) :
    K.subtype.IsUSMono S :=
  IsUSMono.of_injective K.injective_subtype

/-- An `R`-linear map `f : M →ₗ[R] N` is a `u`-`S`-epimorphism if its cokernel
`N ⧸ LinearMap.range f` is uniformly `S`-torsion. -/
def IsUSEpi (S : Submonoid R) (f : M →ₗ[R] N) : Prop :=
  Module.IsUSTorsion R S (N ⧸ LinearMap.range f)

/-- Definitional unfolding of `LinearMap.IsUSEpi`. -/
theorem isUSEpi_def (S : Submonoid R) (f : M →ₗ[R] N) :
    f.IsUSEpi S = Module.IsUSTorsion R S (N ⧸ LinearMap.range f) := rfl

@[simp, grind =]
theorem isUSEpi_iff {S : Submonoid R} {f : M →ₗ[R] N} :
    f.IsUSEpi S ↔ ∃ s ∈ S, ∀ y : N, s • y ∈ LinearMap.range f := by
  rw [isUSEpi_def, Module.isUSTorsion_iff]
  refine ⟨fun ⟨s, hs, h⟩ ↦ ⟨s, hs, fun y ↦ ?_⟩, fun ⟨s, hs, h⟩ ↦ ⟨s, hs, ?_⟩⟩
  · have hy := h (Submodule.Quotient.mk y)
    rwa [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hy
  · rintro ⟨y⟩
    change Submodule.Quotient.mk (s • y) = 0
    exact (Submodule.Quotient.mk_eq_zero _).mpr (h y)

/-- Every surjective `R`-linear map is a `u`-`S`-epimorphism. -/
theorem IsUSEpi.of_surjective {S : Submonoid R} {f : M →ₗ[R] N} (hf : Function.Surjective f) :
    f.IsUSEpi S :=
  isUSEpi_iff.mpr ⟨1, S.one_mem, fun y ↦ by rw [one_smul]; exact hf y⟩

/-- When `S` consists of units of `R`, `f.IsUSEpi S` is equivalent to `Function.Surjective f`. -/
theorem isUSEpi_iff_surjective_of_isUnit {S : Submonoid R} {f : M →ₗ[R] N}
    (hS : ∀ s ∈ S, IsUnit s) : f.IsUSEpi S ↔ Function.Surjective f := by
  refine ⟨fun hf y ↦ ?_, IsUSEpi.of_surjective⟩
  obtain ⟨s, hs, hran⟩ := isUSEpi_iff.mp hf
  obtain ⟨u, rfl⟩ := hS s hs
  obtain ⟨x, hx⟩ := hran y
  refine ⟨(↑u⁻¹ : R) • x, ?_⟩
  rw [map_smul, hx, ← mul_smul, Units.inv_mul, one_smul]

/-- Composition of two `u`-`S`-epimorphisms is a `u`-`S`-epimorphism. -/
theorem IsUSEpi.comp {S : Submonoid R} {f : M →ₗ[R] N} {g : N →ₗ[R] L}
    (hg : g.IsUSEpi S) (hf : f.IsUSEpi S) : (g ∘ₗ f).IsUSEpi S := by
  obtain ⟨s₁, hs₁, hg_ran⟩ := isUSEpi_iff.mp hg
  obtain ⟨s₂, hs₂, hf_ran⟩ := isUSEpi_iff.mp hf
  refine isUSEpi_iff.mpr ⟨s₂ * s₁, S.mul_mem hs₂ hs₁, fun z ↦ ?_⟩
  obtain ⟨y, hy⟩ := hg_ran z
  obtain ⟨x, hx⟩ := hf_ran y
  refine ⟨x, ?_⟩
  rw [comp_apply, hx, map_smul, hy, ← mul_smul]

/-- Product map of two `u`-`S`-epimorphisms is a `u`-`S`-epimorphism. -/
theorem IsUSEpi.prodMap {M' N' : Type*} [AddCommGroup M'] [Module R M']
    [AddCommGroup N'] [Module R N'] {S : Submonoid R} {f : M →ₗ[R] N} {g : M' →ₗ[R] N'}
    (hf : f.IsUSEpi S) (hg : g.IsUSEpi S) : (f.prodMap g).IsUSEpi S := by
  obtain ⟨s₁, hs₁, hf_ran⟩ := isUSEpi_iff.mp hf
  obtain ⟨s₂, hs₂, hg_ran⟩ := isUSEpi_iff.mp hg
  refine isUSEpi_iff.mpr ⟨s₁ * s₂, S.mul_mem hs₁ hs₂, fun q ↦ ?_⟩
  obtain ⟨x₁, hx₁⟩ := hf_ran q.1
  obtain ⟨x₂, hx₂⟩ := hg_ran q.2
  refine ⟨(s₂ • x₁, s₁ • x₂), ?_⟩
  ext
  · change f (s₂ • x₁) = (s₁ * s₂) • q.1
    rw [map_smul, hx₁, ← mul_smul, mul_comm]
  · change g (s₁ • x₂) = (s₁ * s₂) • q.2
    rw [map_smul, hx₂, ← mul_smul]

/-- The identity `R`-linear map is a `u`-`S`-epimorphism. -/
theorem isUSEpi_id {S : Submonoid R} : (LinearMap.id : M →ₗ[R] M).IsUSEpi S :=
  IsUSEpi.of_surjective Function.surjective_id

/-- First projection `LinearMap.fst R M N` is a `u`-`S`-epimorphism. -/
theorem isUSEpi_fst {S : Submonoid R} : (LinearMap.fst R M N).IsUSEpi S :=
  IsUSEpi.of_surjective LinearMap.fst_surjective

/-- Second projection `LinearMap.snd R M N` is a `u`-`S`-epimorphism. -/
theorem isUSEpi_snd {S : Submonoid R} : (LinearMap.snd R M N).IsUSEpi S :=
  IsUSEpi.of_surjective LinearMap.snd_surjective

/-- Canonical quotient projection `K.mkQ : M →ₗ[R] M ⧸ K` is a `u`-`S`-epimorphism. -/
theorem _root_.Submodule.isUSEpi_mkQ {S : Submonoid R} (K : Submodule R M) :
    K.mkQ.IsUSEpi S :=
  IsUSEpi.of_surjective (Submodule.mkQ_surjective K)

/-- Contravariant Hom-precomposition characterization of `(LinearMap.lcomp R E f).IsUSEpi S`:
there exists `s ∈ S` such that every `α : M →ₗ[R] E` satisfies `s • α = β ∘ₗ f` for some
`β : N →ₗ[R] E`. -/
theorem isUSEpi_lcomp_iff (S : Submonoid R) (f : M →ₗ[R] N) (E : Type*) [AddCommGroup E]
    [Module R E] :
    (LinearMap.lcomp R E f).IsUSEpi S ↔
      ∃ s ∈ S, ∀ α : M →ₗ[R] E, ∃ β : N →ₗ[R] E, β ∘ₗ f = s • α := by
  rw [isUSEpi_iff]
  rfl

/-- An `R`-linear map `f : M →ₗ[R] N` is a `u`-`S`-isomorphism if it is both a
`u`-`S`-monomorphism and a `u`-`S`-epimorphism. -/
def IsUSIso (S : Submonoid R) (f : M →ₗ[R] N) : Prop :=
  f.IsUSMono S ∧ f.IsUSEpi S

/-- Definitional unfolding of `LinearMap.IsUSIso`. -/
theorem isUSIso_def (S : Submonoid R) (f : M →ₗ[R] N) :
    f.IsUSIso S = (f.IsUSMono S ∧ f.IsUSEpi S) := rfl

@[simp, grind =]
theorem isUSIso_iff {S : Submonoid R} {f : M →ₗ[R] N} :
    f.IsUSIso S ↔ f.IsUSMono S ∧ f.IsUSEpi S := Iff.rfl

/-- Every `R`-linear equivalence `e : M ≃ₗ[R] N` is a `u`-`S`-isomorphism. -/
theorem _root_.LinearEquiv.isUSIso {S : Submonoid R} (e : M ≃ₗ[R] N) :
    (e : M →ₗ[R] N).IsUSIso S :=
  ⟨IsUSMono.of_injective e.injective, IsUSEpi.of_surjective e.surjective⟩

/-- The identity `R`-linear map is a `u`-`S`-isomorphism. -/
theorem isUSIso_id {S : Submonoid R} : (LinearMap.id : M →ₗ[R] M).IsUSIso S :=
  ⟨isUSMono_id, isUSEpi_id⟩

/-- Composition of two `u`-`S`-isomorphisms is a `u`-`S`-isomorphism. -/
theorem IsUSIso.comp {S : Submonoid R} {f : M →ₗ[R] N} {g : N →ₗ[R] L}
    (hg : g.IsUSIso S) (hf : f.IsUSIso S) : (g ∘ₗ f).IsUSIso S :=
  ⟨hg.1.comp hf.1, hg.2.comp hf.2⟩

/-- Product map of two `u`-`S`-isomorphisms is a `u`-`S`-isomorphism. -/
theorem IsUSIso.prodMap {M' N' : Type*} [AddCommGroup M'] [Module R M']
    [AddCommGroup N'] [Module R N'] {S : Submonoid R} {f : M →ₗ[R] N} {g : M' →ₗ[R] N'}
    (hf : f.IsUSIso S) (hg : g.IsUSIso S) : (f.prodMap g).IsUSIso S :=
  ⟨hf.1.prodMap hg.1, hf.2.prodMap hg.2⟩

/-- Corestricting a `u`-`S`-monomorphism `f : M →ₗ[R] N` to `LinearMap.range f` produces a
`u`-`S`-isomorphism `f.rangeRestrict : M →ₗ[R] LinearMap.range f`. -/
theorem IsUSMono.isUSIso_rangeRestrict {S : Submonoid R} {f : M →ₗ[R] N} (hf : f.IsUSMono S) :
    f.rangeRestrict.IsUSIso S := by
  refine ⟨?_, IsUSEpi.of_surjective f.surjective_rangeRestrict⟩
  obtain ⟨s, hs, hker⟩ := isUSMono_iff.mp hf
  exact isUSMono_iff.mpr ⟨s, hs, fun x hx ↦ hker x (congrArg Subtype.val hx)⟩

/-- When `S` consists of units of `R`, `f.IsUSIso S` is equivalent to `Function.Bijective f`. -/
theorem isUSIso_iff_bijective_of_isUnit {S : Submonoid R} {f : M →ₗ[R] N}
    (hS : ∀ s ∈ S, IsUnit s) : f.IsUSIso S ↔ Function.Bijective f := by
  rw [isUSIso_def, isUSMono_iff_injective_of_isUnit hS, isUSEpi_iff_surjective_of_isUnit hS]
  rfl

/-- Zhang--Qi quasi-inverse construction: every `u`-`S`-isomorphism `f : M →ₗ[R] N` admits `t ∈ S`
and a `u`-`S`-isomorphism `f' : N →ₗ[R] M` satisfying `f' ∘ₗ f = t • LinearMap.id` and
`f ∘ₗ f' = t • LinearMap.id`. -/
theorem IsUSIso.exists_isUSIso_comp_eq_smul_id {S : Submonoid R} {f : M →ₗ[R] N}
    (hf : f.IsUSIso S) :
    ∃ (t : R) (_ : t ∈ S) (f' : N →ₗ[R] M),
      f'.IsUSIso S ∧ f' ∘ₗ f = t • LinearMap.id ∧ f ∘ₗ f' = t • LinearMap.id := by
  obtain ⟨s₁, hs₁, hker⟩ := isUSMono_iff.mp hf.1
  obtain ⟨s₂, hs₂, hran⟩ := isUSEpi_iff.mp hf.2
  have hker_le : LinearMap.ker f ≤ LinearMap.ker (s₁ • (LinearMap.id : M →ₗ[R] M)) :=
    fun x hx ↦ hker x hx
  let ψ : LinearMap.range f →ₗ[R] M :=
    (LinearMap.ker f).liftQ (s₁ • LinearMap.id) hker_le ∘ₗ f.quotKerEquivRange.symm.toLinearMap
  have hψ_apply : ∀ x : M, ψ ⟨f x, x, rfl⟩ = s₁ • x := fun x ↦ by
    have hmk : (⟨f x, x, rfl⟩ : LinearMap.range f) =
        f.quotKerEquivRange (Submodule.Quotient.mk x) :=
      Subtype.ext (f.quotKerEquivRange_apply_mk x).symm
    rw [hmk]
    simp [ψ]
  have hfψ : ∀ z : LinearMap.range f, f (ψ z) = s₁ • (z : N) := by
    rintro ⟨_, x, rfl⟩
    rw [hψ_apply, map_smul]
  let σ : N →ₗ[R] LinearMap.range f :=
    (s₂ • (LinearMap.id : N →ₗ[R] N)).codRestrict (LinearMap.range f) hran
  let f' : N →ₗ[R] M := ψ ∘ₗ σ
  have hf'f : f' ∘ₗ f = (s₁ * s₂) • LinearMap.id := by
    ext x
    have hσfx : σ (f x) = ⟨f (s₂ • x), s₂ • x, rfl⟩ := by
      ext
      simp [σ]
    change ψ (σ (f x)) = (s₁ * s₂) • x
    rw [hσfx, hψ_apply, mul_smul]
  have hff' : f ∘ₗ f' = (s₁ * s₂) • LinearMap.id := by
    ext y
    change f (ψ (σ y)) = (s₁ * s₂) • y
    rw [hfψ (σ y)]
    change s₁ • (s₂ • y) = (s₁ * s₂) • y
    rw [mul_smul]
  have ht : s₁ * s₂ ∈ S := S.mul_mem hs₁ hs₂
  refine ⟨s₁ * s₂, ht, f', ⟨?_, ?_⟩, hf'f, hff'⟩
  · refine isUSMono_iff.mpr ⟨s₁ * s₂, ht, fun y hy ↦ ?_⟩
    have h1 := congrArg (fun h : N →ₗ[R] N ↦ h y) hff'
    simpa [hy] using h1.symm
  · refine isUSEpi_iff.mpr ⟨s₁ * s₂, ht, fun x ↦ ⟨f x, ?_⟩⟩
    exact congrArg (fun h : M →ₗ[R] M ↦ h x) hf'f

end Morphisms

end LinearMap

namespace Module

/-- Two `R`-modules `M` and `N` are `u`-`S`-isomorphic if there exists an `R`-linear
`u`-`S`-isomorphism `f : M →ₗ[R] N`. -/
def IsUSIsomorphic (R : Type*) [CommRing R] (S : Submonoid R) (M N : Type*)
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] : Prop :=
  ∃ f : M →ₗ[R] N, f.IsUSIso S

/-- Definitional unfolding of `Module.IsUSIsomorphic`. -/
theorem isUSIsomorphic_def (R : Type*) [CommRing R] (S : Submonoid R) (M N : Type*)
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
    IsUSIsomorphic R S M N = (∃ f : M →ₗ[R] N, f.IsUSIso S) := rfl

section IsUSIsomorphic

variable {R : Type*} [CommRing R]

/-- Equational characterization of `Module.IsUSIsomorphic R S M N`. -/
@[grind =]
theorem isUSIsomorphic_iff {S : Submonoid R} {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
    IsUSIsomorphic R S M N ↔ ∃ f : M →ₗ[R] N, f.IsUSIso S := Iff.rfl

/-- Every `R`-linear equivalence induces a `u`-`S`-isomorphism between `M` and `N`. -/
theorem _root_.LinearEquiv.isUSIsomorphic {S : Submonoid R} {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) :
    IsUSIsomorphic R S M N :=
  ⟨e.toLinearMap, e.isUSIso⟩

/-- Reflexivity of `Module.IsUSIsomorphic`. -/
theorem IsUSIsomorphic.refl {S : Submonoid R} {M : Type*} [AddCommGroup M] [Module R M] :
    IsUSIsomorphic R S M M :=
  ⟨LinearMap.id, LinearMap.isUSIso_id⟩

/-- Symmetry of `Module.IsUSIsomorphic`, obtained via the Zhang--Qi quasi-inverse construction. -/
theorem IsUSIsomorphic.symm {S : Submonoid R} {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (h : IsUSIsomorphic R S M N) : IsUSIsomorphic R S N M := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨_, _, f', hf', _, _⟩ := hf.exists_isUSIso_comp_eq_smul_id
  exact ⟨f', hf'⟩

/-- Transitivity of `Module.IsUSIsomorphic`. -/
theorem IsUSIsomorphic.trans {S : Submonoid R} {M N L : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup L] [Module R L]
    (h₁ : IsUSIsomorphic R S M N) (h₂ : IsUSIsomorphic R S N L) :
    IsUSIsomorphic R S M L := by
  obtain ⟨f, hf⟩ := h₁
  obtain ⟨g, hg⟩ := h₂
  exact ⟨g ∘ₗ f, hg.comp hf⟩

/-- Congruence of `Module.IsUSIsomorphic` under binary direct products. -/
theorem IsUSIsomorphic.prodCongr {S : Submonoid R} {M M' N N' : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N']
    (h₁ : IsUSIsomorphic R S M M') (h₂ : IsUSIsomorphic R S N N') :
    IsUSIsomorphic R S (M × N) (M' × N') := by
  obtain ⟨f, hf⟩ := h₁
  obtain ⟨g, hg⟩ := h₂
  exact ⟨f.prodMap g, hf.prodMap hg⟩

/-- Symmetry of binary direct products under `Module.IsUSIsomorphic`. -/
theorem IsUSIsomorphic.prodComm {S : Submonoid R} {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
    IsUSIsomorphic R S (M × N) (N × M) :=
  (LinearEquiv.prodComm R M N).isUSIsomorphic

/-- Associativity of binary direct products under `Module.IsUSIsomorphic`. -/
theorem IsUSIsomorphic.prodAssoc {S : Submonoid R} {M N L : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup L] [Module R L] :
    IsUSIsomorphic R S ((M × N) × L) (M × (N × L)) :=
  (LinearEquiv.prodAssoc R M N L).isUSIsomorphic

end IsUSIsomorphic

end Module

/-! ### 3. `u`-`S`-Exact Sequences, `u`-`S`-Split Sequences, and `u`-`S`-Direct Summands -/

namespace LinearMap

section ExactAndSplit

variable {R : Type*} [CommRing R] {M N L : Type*}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup L] [Module R L]

/-- A pair of `R`-linear maps `M →[f] N →[g] L` is `u`-`S`-exact if there exists `s ∈ S` such that
`s • ker g ⊆ range f` and `s • range f ⊆ ker g`. -/
def IsUSExact (S : Submonoid R) (f : M →ₗ[R] N) (g : N →ₗ[R] L) : Prop :=
  ∃ s ∈ S, (∀ x ∈ LinearMap.ker g, s • x ∈ LinearMap.range f) ∧
    (∀ y ∈ LinearMap.range f, s • y ∈ LinearMap.ker g)

/-- Definitional unfolding of `LinearMap.IsUSExact`. -/
theorem isUSExact_def (S : Submonoid R) (f : M →ₗ[R] N) (g : N →ₗ[R] L) :
    IsUSExact S f g = (∃ s ∈ S, (∀ x ∈ LinearMap.ker g, s • x ∈ LinearMap.range f) ∧
      (∀ y ∈ LinearMap.range f, s • y ∈ LinearMap.ker g)) := rfl

/-- Equational characterization of `LinearMap.IsUSExact S f g`. -/
@[grind =]
theorem isUSExact_iff {S : Submonoid R} {f : M →ₗ[R] N} {g : N →ₗ[R] L} :
    IsUSExact S f g ↔ ∃ s ∈ S, (∀ x ∈ LinearMap.ker g, s • x ∈ LinearMap.range f) ∧
      (∀ y ∈ LinearMap.range f, s • y ∈ LinearMap.ker g) := Iff.rfl

/-- Every exact pair `Function.Exact f g` is `u`-`S`-exact via `1 ∈ S`. -/
theorem _root_.Function.Exact.isUSExact {S : Submonoid R} {f : M →ₗ[R] N} {g : N →ₗ[R] L}
    (h : Function.Exact f g) : IsUSExact S f g := by
  refine ⟨1, S.one_mem, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · rw [one_smul]
    exact (h x).mp hx
  · rw [one_smul]
    exact (h y).mpr hy

/-- A pair of `R`-linear maps `M →[f] N →[g] L` forms a short `u`-`S`-exact sequence
`0 → M → N → L → 0` if `f` is a `u`-`S`-monomorphism, `(f, g)` is `u`-`S`-exact, and `g` is a
`u`-`S`-epimorphism. -/
def IsUSShortExact (S : Submonoid R) (f : M →ₗ[R] N) (g : N →ₗ[R] L) : Prop :=
  f.IsUSMono S ∧ IsUSExact S f g ∧ g.IsUSEpi S

/-- Definitional unfolding of `LinearMap.IsUSShortExact`. -/
theorem isUSShortExact_def (S : Submonoid R) (f : M →ₗ[R] N) (g : N →ₗ[R] L) :
    IsUSShortExact S f g = (f.IsUSMono S ∧ IsUSExact S f g ∧ g.IsUSEpi S) := rfl

/-- Equational characterization of `LinearMap.IsUSShortExact S f g`. -/
@[grind =]
theorem isUSShortExact_iff {S : Submonoid R} {f : M →ₗ[R] N} {g : N →ₗ[R] L} :
    IsUSShortExact S f g ↔ f.IsUSMono S ∧ IsUSExact S f g ∧ g.IsUSEpi S := Iff.rfl

/-- Every short `u`-`S`-exact sequence admits a single uniform multiplier `u ∈ S` simultaneously
annihilating `ker f`, mapping `ker g` into `range f`, mapping `range f` into `ker g`, and mapping
`L` into `range g`. -/
theorem IsUSShortExact.exists_uniform_mem {S : Submonoid R} {f : M →ₗ[R] N} {g : N →ₗ[R] L}
    (hse : IsUSShortExact S f g) :
    ∃ u ∈ S,
      (∀ x : M, f x = 0 → u • x = 0) ∧
      (∀ y ∈ LinearMap.ker g, u • y ∈ LinearMap.range f) ∧
      (∀ y ∈ LinearMap.range f, u • y ∈ LinearMap.ker g) ∧
      (∀ z : L, u • z ∈ LinearMap.range g) := by
  obtain ⟨s₁, hs₁, hker_f⟩ := isUSMono_iff.mp hse.1
  obtain ⟨s₂, hs₂, hker_g, hran_f⟩ := hse.2.1
  obtain ⟨s₃, hs₃, hran_g⟩ := isUSEpi_iff.mp hse.2.2
  refine ⟨s₁ * s₂ * s₃, S.mul_mem (S.mul_mem hs₁ hs₂) hs₃, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [mul_assoc, mul_comm s₁ (s₂ * s₃), mul_smul, hker_f x hx, smul_zero]
  · intro y hy
    rw [mul_right_comm s₁ s₂ s₃, mul_smul]
    exact (LinearMap.range f).smul_mem (s₁ * s₃) (hker_g y hy)
  · intro y hy
    rw [mul_right_comm s₁ s₂ s₃, mul_smul]
    exact (LinearMap.ker g).smul_mem (s₁ * s₃) (hran_f y hy)
  · intro z
    rw [mul_smul]
    exact (LinearMap.range g).smul_mem (s₁ * s₂) (hran_g z)

/-- Every ordinary short exact sequence `0 → M →[f] N →[g] L → 0` is short `u`-`S`-exact. -/
theorem IsUSShortExact.of_shortExact {S : Submonoid R} {f : M →ₗ[R] N} {g : N →ₗ[R] L}
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    IsUSShortExact S f g :=
  ⟨IsUSMono.of_injective hf, hfg.isUSExact, IsUSEpi.of_surjective hg⟩

/-- Canonical direct-sum sequence `0 → M →[inl] M × N →[snd] N → 0` is short `u`-`S`-exact. -/
theorem isUSShortExact_inl_snd {S : Submonoid R} :
    IsUSShortExact S (LinearMap.inl R M N) (LinearMap.snd R M N) := by
  refine IsUSShortExact.of_shortExact LinearMap.inl_injective (fun p ↦ ?_) LinearMap.snd_surjective
  refine ⟨fun hp ↦ ⟨p.1, Prod.ext rfl hp.symm⟩, ?_⟩
  rintro ⟨m, rfl⟩
  rfl

/-- Canonical submodule-quotient sequence `0 → K → M → M ⧸ K → 0` is short `u`-`S`-exact. -/
theorem _root_.Submodule.isUSShortExact_subtype_mkQ {S : Submonoid R} (K : Submodule R M) :
    IsUSShortExact S K.subtype K.mkQ :=
  IsUSShortExact.of_shortExact K.injective_subtype (LinearMap.exact_subtype_mkQ K)
    (Submodule.mkQ_surjective K)

/-- For any `u`-`S`-monomorphism `f : M →ₗ[R] N`, the sequence
`0 → M →[f] N →[mkQ] N ⧸ LinearMap.range f → 0` is short `u`-`S`-exact. -/
theorem IsUSMono.isUSShortExact_mkQ {S : Submonoid R} {f : M →ₗ[R] N} (hf : f.IsUSMono S) :
    IsUSShortExact S f (LinearMap.range f).mkQ := by
  refine ⟨hf, Function.Exact.isUSExact ?_, (LinearMap.range f).isUSEpi_mkQ⟩
  rw [LinearMap.exact_iff, Submodule.ker_mkQ]

/-- Left-degenerate sequence `0 → P →[0] M →[f] N → 0` for `[Subsingleton P]` and a
`u`-`S`-isomorphism `f : M →ₗ[R] N` is short `u`-`S`-exact. -/
theorem IsUSIso.isUSShortExact_zero_left (P : Type*) [AddCommGroup P] [Module R P]
    [Subsingleton P] {S : Submonoid R} {f : M →ₗ[R] N} (hf : f.IsUSIso S) :
    IsUSShortExact S (0 : P →ₗ[R] M) f := by
  obtain ⟨s, hs, hker⟩ := isUSMono_iff.mp hf.1
  refine ⟨IsUSMono.of_injective (fun x y _ ↦ Subsingleton.elim x y),
    ⟨s, hs, fun x hx ↦ ?_, fun y hy ↦ ?_⟩, hf.2⟩
  · rw [hker x hx]
    exact (LinearMap.range (0 : P →ₗ[R] M)).zero_mem
  · obtain ⟨p, rfl⟩ := hy
    simp

/-- Right-degenerate sequence `0 → M →[f] N →[0] Q → 0` for `[Subsingleton Q]` and a
`u`-`S`-isomorphism `f : M →ₗ[R] N` is short `u`-`S`-exact. -/
theorem IsUSIso.isUSShortExact_zero_right (Q : Type*) [AddCommGroup Q] [Module R Q]
    [Subsingleton Q] {S : Submonoid R} {f : M →ₗ[R] N} (hf : f.IsUSIso S) :
    IsUSShortExact S f (0 : N →ₗ[R] Q) := by
  obtain ⟨s, hs, hran⟩ := isUSEpi_iff.mp hf.2
  refine ⟨hf.1, ⟨s, hs, fun x _ ↦ hran x, fun y _ ↦ by simp⟩,
    IsUSEpi.of_surjective fun q ↦ ⟨0, Subsingleton.elim _ q⟩⟩

/-- An `R`-linear map `f : M →ₗ[R] N` (and any short `u`-`S`-exact sequence starting with `f`) is
`u`-`S`-split if there exist `s ∈ S` and `f' : N →ₗ[R] M` such that `f' ∘ₗ f = s • LinearMap.id`. -/
def IsUSSplit (S : Submonoid R) (f : M →ₗ[R] N) : Prop :=
  ∃ s ∈ S, ∃ f' : N →ₗ[R] M, f' ∘ₗ f = s • LinearMap.id

/-- Definitional unfolding of `LinearMap.IsUSSplit`. -/
theorem isUSSplit_def (S : Submonoid R) (f : M →ₗ[R] N) :
    f.IsUSSplit S = (∃ s ∈ S, ∃ f' : N →ₗ[R] M, f' ∘ₗ f = s • LinearMap.id) := rfl

@[simp, grind =]
theorem isUSSplit_iff {S : Submonoid R} {f : M →ₗ[R] N} :
    f.IsUSSplit S ↔ ∃ s ∈ S, ∃ f' : N →ₗ[R] M, f' ∘ₗ f = s • LinearMap.id := Iff.rfl

/-- Left direct-sum injection `LinearMap.inl R M N` is `u`-`S`-split via `LinearMap.fst R M N`. -/
theorem isUSSplit_inl {S : Submonoid R} : (LinearMap.inl R M N).IsUSSplit S :=
  ⟨1, S.one_mem, LinearMap.fst R M N, by ext; simp⟩

/-- The zero map out of a subsingleton module is `u`-`S`-split. -/
theorem isUSSplit_zero_of_subsingleton (P : Type*) [AddCommGroup P] [Module R P]
    [Subsingleton P] {S : Submonoid R} : (0 : P →ₗ[R] M).IsUSSplit S :=
  ⟨1, S.one_mem, 0, by ext p; exact Subsingleton.elim _ _⟩

/-- Every `u`-`S`-isomorphism `f : M →ₗ[R] N` is `u`-`S`-split. -/
theorem IsUSIso.isUSSplit {S : Submonoid R} {f : M →ₗ[R] N} (hf : f.IsUSIso S) :
    f.IsUSSplit S := by
  obtain ⟨t, ht, f', _, hf'f, _⟩ := hf.exists_isUSIso_comp_eq_smul_id
  exact ⟨t, ht, f', hf'f⟩

/-- Kim--Mahdou--Oubouhou--Zhang right-splitting construction: if `0 → M →[f] N →[g] L → 0` is
short `u`-`S`-exact and `f` is `u`-`S`-split, then there exist `t ∈ S`, `f' : N →ₗ[R] M`, and
`g' : L →ₗ[R] N` such that `f' ∘ₗ f = t • LinearMap.id`, `g ∘ₗ g' = t • LinearMap.id`, and
`f' ∘ₗ g' = 0`. -/
theorem IsUSShortExact.exists_right_split {S : Submonoid R} {f : M →ₗ[R] N} {g : N →ₗ[R] L}
    (hse : IsUSShortExact S f g) (hsp : f.IsUSSplit S) :
    ∃ t ∈ S, ∃ (f' : N →ₗ[R] M) (g' : L →ₗ[R] N),
      f' ∘ₗ f = t • LinearMap.id ∧ g ∘ₗ g' = t • LinearMap.id ∧ f' ∘ₗ g' = 0 := by
  obtain ⟨u, hu, _, hker_g, hran_f, hran_g⟩ := hse.exists_uniform_mem
  obtain ⟨s₁, hs₁, f₀', hf₀'⟩ := hsp
  have hf₀'_apply : ∀ m : M, f₀' (f m) = s₁ • m := fun m ↦
    congrArg (fun h : M →ₗ[R] M ↦ h m) hf₀'
  let β : N →ₗ[R] N := s₁ • LinearMap.id - f ∘ₗ f₀'
  have hβ_f : ∀ m : M, β (f m) = 0 := fun m ↦ by
    simp [β, hf₀'_apply]
  have hf₀'_β : ∀ b : N, f₀' (β b) = 0 := fun b ↦ by
    simp [β, hf₀'_apply]
  have hker_uβ : LinearMap.ker g ≤ LinearMap.ker (u • β) := by
    intro b hb
    obtain ⟨m, hm⟩ := hker_g b hb
    change u • β b = 0
    rw [← map_smul, ← hm, hβ_f m]
  have hg_uβ : ∀ b : N, g ((u • β) b) = (u * s₁) • g b := fun b ↦ by
    have hgf : g (u • f (f₀' b)) = 0 := hran_f (f (f₀' b)) ⟨f₀' b, rfl⟩
    change g (u • (s₁ • b - f (f₀' b))) = (u * s₁) • g b
    rw [smul_sub, map_sub, hgf, sub_zero, ← mul_smul, map_smul]
  let ψ : LinearMap.range g →ₗ[R] N :=
    (LinearMap.ker g).liftQ (u • β) hker_uβ ∘ₗ g.quotKerEquivRange.symm.toLinearMap
  have hψ_apply : ∀ b : N, ψ ⟨g b, b, rfl⟩ = (u • β) b := fun b ↦ by
    have hmk : (⟨g b, b, rfl⟩ : LinearMap.range g) =
        g.quotKerEquivRange (Submodule.Quotient.mk b) :=
      Subtype.ext (g.quotKerEquivRange_apply_mk b).symm
    rw [hmk]
    simp [ψ]
  have hg_ψ : ∀ w : LinearMap.range g, g (ψ w) = (u * s₁) • (w : L) := by
    rintro ⟨_, b, rfl⟩
    rw [hψ_apply, hg_uβ]
  have hf₀'_ψ : ∀ w : LinearMap.range g, f₀' (ψ w) = 0 := by
    rintro ⟨_, b, rfl⟩
    rw [hψ_apply]
    change f₀' (u • β b) = 0
    rw [map_smul, hf₀'_β b, smul_zero]
  let σ : L →ₗ[R] LinearMap.range g :=
    (u • (LinearMap.id : L →ₗ[R] L)).codRestrict (LinearMap.range g) hran_g
  let g' : L →ₗ[R] N := ψ ∘ₗ σ
  refine ⟨u ^ 2 * s₁, S.mul_mem (S.pow_mem hu 2) hs₁, u ^ 2 • f₀', g', ?_, ?_, ?_⟩
  · ext m
    change u ^ 2 • f₀' (f m) = (u ^ 2 * s₁) • m
    rw [hf₀'_apply, mul_smul]
  · ext c
    change g (ψ (σ c)) = (u ^ 2 * s₁) • c
    rw [hg_ψ (σ c)]
    change (u * s₁) • (u • c) = (u ^ 2 * s₁) • c
    rw [← mul_smul, mul_right_comm, sq]
  · ext c
    change u ^ 2 • f₀' (ψ (σ c)) = 0
    rw [hf₀'_ψ (σ c), smul_zero]

/-- Kim--Mahdou--Oubouhou--Zhang direct-sum decomposition: if `0 → M →[f] N →[g] L → 0` is short
`u`-`S`-exact and `f` is `u`-`S`-split, then `N` is `u`-`S`-isomorphic to `M × L`. -/
theorem IsUSShortExact.isUSIsomorphic_prod {S : Submonoid R} {f : M →ₗ[R] N} {g : N →ₗ[R] L}
    (hse : IsUSShortExact S f g) (hsp : f.IsUSSplit S) :
    Module.IsUSIsomorphic R S N (M × L) := by
  obtain ⟨u, hu, _, hker_g, hran_f, _⟩ := hse.exists_uniform_mem
  obtain ⟨t, ht, f', g', hf'f, hgg', hf'g'⟩ := hse.exists_right_split hsp
  let Φ : N →ₗ[R] M × L := f'.prod g
  refine ⟨Φ, isUSMono_iff.mpr ?_, isUSEpi_iff.mpr ?_⟩
  · refine ⟨t * u, S.mul_mem ht hu, fun b hb ↦ ?_⟩
    have hb₁ : f' b = 0 := congrArg Prod.fst hb
    have hb₂ : g b = 0 := congrArg Prod.snd hb
    obtain ⟨m, hm⟩ := hker_g b hb₂
    have htm : t • m = 0 := by
      have h1 := congrArg (fun h : M →ₗ[R] M ↦ h m) hf'f
      change f' (f m) = t • m at h1
      rw [hm, map_smul, hb₁, smul_zero] at h1
      exact h1.symm
    rw [mul_smul, ← hm, ← map_smul, htm, map_zero]
  · refine ⟨u * t, S.mul_mem hu ht, fun p ↦ ⟨f (u • p.1) + g' (u • p.2), ?_⟩⟩
    have hf'_f : f' (f (u • p.1)) = (u * t) • p.1 := by
      have h1 := congrArg (fun h : M →ₗ[R] M ↦ h (u • p.1)) hf'f
      change f' (f (u • p.1)) = t • (u • p.1) at h1
      rw [h1, ← mul_smul, mul_comm]
    have hf'_g' : f' (g' (u • p.2)) = 0 :=
      congrArg (fun h : L →ₗ[R] M ↦ h (u • p.2)) hf'g'
    have hg_f : g (f (u • p.1)) = 0 := by
      rw [map_smul]
      exact hran_f (f p.1) ⟨p.1, rfl⟩
    have hg_g' : g (g' (u • p.2)) = (u * t) • p.2 := by
      have h1 := congrArg (fun h : L →ₗ[R] L ↦ h (u • p.2)) hgg'
      change g (g' (u • p.2)) = t • (u • p.2) at h1
      rw [h1, ← mul_smul, mul_comm]
    ext
    · change f' (f (u • p.1) + g' (u • p.2)) = (u * t) • p.1
      rw [map_add, hf'_f, hf'_g', add_zero]
    · change g (f (u • p.1) + g' (u • p.2)) = (u * t) • p.2
      rw [map_add, hg_f, hg_g', zero_add]

end ExactAndSplit

end LinearMap

namespace Submodule

section DirectSummand

variable {R : Type*} {M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- A submodule `N ≤ M` is a `u`-`S`-direct summand of `M` if there exists a submodule `N' ≤ M`
such that the canonical sum map `N.subtype.coprod N'.subtype : N × N' →ₗ[R] M` is a
`u`-`S`-isomorphism. Equivalently, `N.subtype` is `u`-`S`-split, or `N ⊓ N'` and
`M ⧸ (N ⊔ N')` are uniformly `S`-torsion. -/
def IsUSDirectSummand (S : Submonoid R) (N : Submodule R M) : Prop :=
  ∃ N' : Submodule R M, (N.subtype.coprod N'.subtype).IsUSIso S

/-- Definitional unfolding of `Submodule.IsUSDirectSummand`. -/
theorem isUSDirectSummand_def (S : Submonoid R) (N : Submodule R M) :
    N.IsUSDirectSummand S =
      (∃ N' : Submodule R M, (N.subtype.coprod N'.subtype).IsUSIso S) := rfl

/-- Equational characterization of `Submodule.IsUSDirectSummand S N`. -/
@[grind =]
theorem isUSDirectSummand_iff {S : Submonoid R} {N : Submodule R M} :
    N.IsUSDirectSummand S ↔
      ∃ N' : Submodule R M, (N.subtype.coprod N'.subtype).IsUSIso S := Iff.rfl

/-- A submodule `N ≤ M` is a `u`-`S`-direct summand of `M` if and only if there exists a submodule
`N' ≤ M` such that `N ⊓ N'` and `M ⧸ (N ⊔ N')` are uniformly `S`-torsion. -/
theorem isUSDirectSummand_iff_exists_isUSTorsion {S : Submonoid R} {N : Submodule R M} :
    N.IsUSDirectSummand S ↔
      ∃ N' : Submodule R M,
        Module.IsUSTorsion R S (N ⊓ N' : Submodule R M) ∧
        Module.IsUSTorsion R S (M ⧸ (N ⊔ N')) := by
  refine exists_congr fun N' ↦ ?_
  rw [LinearMap.isUSIso_iff]
  refine and_congr ?_ ?_
  · rw [LinearMap.isUSMono_iff, Module.isUSTorsion_iff]
    refine ⟨fun ⟨s, hs, hker⟩ ↦ ⟨s, hs, fun z ↦ ?_⟩, fun ⟨s, hs, htor⟩ ↦ ⟨s, hs, fun p hp ↦ ?_⟩⟩
    · have hp : (N.subtype.coprod N'.subtype)
          (⟨z.1, z.2.1⟩, ⟨-z.1, N'.neg_mem z.2.2⟩) = 0 := by
        change z.1 + (-z.1) = 0
        exact add_neg_cancel z.1
      have hsp := congrArg (fun q : N × N' ↦ (q.1 : M)) (hker _ hp)
      exact Subtype.ext hsp
    · have hp' : (p.1 : M) + (p.2 : M) = 0 := hp
      have hneg : (p.1 : M) = -(p.2 : M) := eq_neg_of_add_eq_zero_left hp'
      have hmem : (p.1 : M) ∈ N ⊓ N' := ⟨p.1.2, hneg ▸ N'.neg_mem p.2.2⟩
      have hs1 : s • (p.1 : M) = 0 := congrArg Subtype.val (htor ⟨p.1.1, hmem⟩)
      have hs2 : s • (p.2 : M) = 0 := by
        rw [eq_neg_of_add_eq_zero_right hp', smul_neg, hs1, neg_zero]
      exact Prod.ext (Subtype.ext hs1) (Subtype.ext hs2)
  · rw [LinearMap.isUSEpi_def, LinearMap.range_coprod, Submodule.range_subtype,
      Submodule.range_subtype]

/-- If the inclusion `N.subtype : N →ₗ[R] M` is `u`-`S`-split, then `N` is a `u`-`S`-direct
summand of `M`. -/
theorem isUSDirectSummand_of_isUSSplit_subtype {S : Submonoid R} {N : Submodule R M}
    (h : N.subtype.IsUSSplit S) : N.IsUSDirectSummand S := by
  obtain ⟨s, hs, f', hf'⟩ := h
  have hf'_apply : ∀ x : N, f' (x : M) = s • x := fun x ↦ LinearMap.congr_fun hf' x
  refine ⟨LinearMap.ker f', LinearMap.isUSMono_iff.mpr ⟨s, hs, fun p hp ↦ ?_⟩,
    LinearMap.isUSEpi_iff.mpr ⟨s, hs, fun m ↦ ?_⟩⟩
  · have hp' : (p.1 : M) + (p.2 : M) = 0 := hp
    have hneg : (p.2 : M) = -(p.1 : M) := eq_neg_of_add_eq_zero_right hp'
    have hker2 : f' (p.2 : M) = 0 := p.2.2
    rw [hneg, map_neg, hf'_apply p.1, neg_eq_zero] at hker2
    have hs1 : s • (p.1 : M) = 0 := congrArg Subtype.val hker2
    have hs2 : s • (p.2 : M) = 0 := by rw [hneg, smul_neg, hs1, neg_zero]
    exact Prod.ext hker2 (Subtype.ext hs2)
  · let x : N := f' m
    have hy : s • m - (x : M) ∈ LinearMap.ker f' := by
      change f' (s • m - (x : M)) = 0
      rw [map_sub, map_smul, hf'_apply x, sub_self]
    refine ⟨(x, ⟨s • m - (x : M), hy⟩), ?_⟩
    change (x : M) + (s • m - (x : M)) = s • m
    exact add_sub_cancel (x : M) (s • m)

/-- Every `u`-`S`-direct summand `N ≤ M` has a `u`-`S`-split canonical inclusion
`N.subtype : N →ₗ[R] M`. -/
theorem IsUSDirectSummand.isUSSplit_subtype {S : Submonoid R} {N : Submodule R M}
    (h : N.IsUSDirectSummand S) : N.subtype.IsUSSplit S := by
  obtain ⟨N', hφ⟩ := h
  obtain ⟨t, ht, ψ, _, hψ, _⟩ := hφ.exists_isUSIso_comp_eq_smul_id
  refine ⟨t, ht, (LinearMap.fst R N N') ∘ₗ ψ, LinearMap.ext fun x ↦ ?_⟩
  have hx := congrArg Prod.fst (LinearMap.congr_fun hψ (x, (0 : N')))
  simpa using hx

/-- A submodule `N ≤ M` is a `u`-`S`-direct summand of `M` if and only if its canonical inclusion
`N.subtype : N →ₗ[R] M` is `u`-`S`-split. -/
theorem isUSDirectSummand_iff_isUSSplit_subtype {S : Submonoid R} {N : Submodule R M} :
    N.IsUSDirectSummand S ↔ N.subtype.IsUSSplit S :=
  ⟨IsUSDirectSummand.isUSSplit_subtype, isUSDirectSummand_of_isUSSplit_subtype⟩

/-- If `N ≤ M` is a `u`-`S`-direct summand of `M`, then `M` is `u`-`S`-isomorphic to
`N × (M ⧸ N)`. -/
theorem IsUSDirectSummand.isUSIsomorphic_prod_quotient {S : Submonoid R} {N : Submodule R M}
    (h : N.IsUSDirectSummand S) : Module.IsUSIsomorphic R S M (N × (M ⧸ N)) :=
  N.isUSShortExact_subtype_mkQ.isUSIsomorphic_prod h.isUSSplit_subtype

/-- Every complemented submodule `IsCompl N N'` is a `u`-`S`-direct summand of `M`. -/
theorem isUSDirectSummand_of_isCompl {S : Submonoid R} {N N' : Submodule R M}
    (h : IsCompl N N') : N.IsUSDirectSummand S :=
  ⟨N', (Submodule.prodEquivOfIsCompl N N' h).isUSIso⟩

/-- When `S` consists of units of `R`, `N.IsUSDirectSummand S` collapses to classical
complementedness `∃ N' : Submodule R M, IsCompl N N'`. -/
theorem isUSDirectSummand_iff_exists_isCompl_of_isUnit {S : Submonoid R} {N : Submodule R M}
    (hS : ∀ s ∈ S, IsUnit s) :
    N.IsUSDirectSummand S ↔ ∃ N' : Submodule R M, IsCompl N N' := by
  refine ⟨fun ⟨N', hφ⟩ ↦ ⟨N', ?_⟩, fun ⟨N', h⟩ ↦ isUSDirectSummand_of_isCompl h⟩
  have hbij := (LinearMap.isUSIso_iff_bijective_of_isUnit hS).mp hφ
  refine isCompl_iff.mpr ⟨disjoint_iff.mpr (le_antisymm (fun x hx ↦ ?_) bot_le),
    codisjoint_iff.mpr (le_antisymm le_top fun m _ ↦ ?_)⟩
  · have h0 : (N.subtype.coprod N'.subtype)
        (⟨x, hx.1⟩, ⟨-x, N'.neg_mem hx.2⟩) = (N.subtype.coprod N'.subtype) (0, 0) := by
      simp
    exact congrArg (fun p : N × N' ↦ (p.1 : M)) (hbij.1 h0)
  · obtain ⟨⟨x, y⟩, hxy⟩ := hbij.2 m
    exact hxy ▸ Submodule.add_mem_sup x.2 y.2

end DirectSummand

end Submodule

/-! ### 4. Concrete `ℤ`-Module Benchmarks -/

namespace Module

/-- `ZMod 2` is uniformly `(Submonoid.powers 2)`-torsion as a `ℤ`-module, witnessed by `2 ∈ S`. -/
theorem isUSTorsion_zmod_two_powers_two :
    IsUSTorsion ℤ (Submonoid.powers (2 : ℤ)) (ZMod 2) := by
  refine ⟨⟨2, ⟨1, pow_one 2⟩, fun m ↦ ?_⟩⟩
  rw [zsmul_eq_mul]
  have h2 : ((2 : ℤ) : ZMod 2) = 0 := rfl
  rw [h2, zero_mul]

/-- `ℤ` is not uniformly `(Submonoid.powers 2)`-torsion as a `ℤ`-module. -/
theorem not_isUSTorsion_int_powers_two :
    ¬ IsUSTorsion ℤ (Submonoid.powers (2 : ℤ)) ℤ := by
  rintro ⟨s, ⟨n, rfl⟩, hm⟩
  have h1 : (2 : ℤ) ^ n • (1 : ℤ) = 0 := hm 1
  rw [smul_eq_mul, mul_one] at h1
  exact pow_ne_zero n (by decide : (2 : ℤ) ≠ 0) h1

/-- `2ℤ ≤ ℤ` is not a `u`-`⊥`-direct summand of `ℤ` (classical collapse at `S = {1}`). -/
theorem _root_.Submodule.not_isUSDirectSummand_span_two_int_bot :
    ¬ (Submodule.span ℤ {(2 : ℤ)}).IsUSDirectSummand ⊥ := by
  intro h
  obtain ⟨s, hs, f', hf'⟩ := h.isUSSplit_subtype
  have hs1 : s = 1 := hs
  subst hs1
  have h2mem : (2 : ℤ) ∈ Submodule.span ℤ {(2 : ℤ)} := Submodule.subset_span rfl
  have h2 : (f' 2 : ℤ) = 2 := by
    have := congrArg Subtype.val (LinearMap.congr_fun hf' ⟨2, h2mem⟩)
    simpa using this
  have hmul : (f' 2 : ℤ) = 2 * (f' 1 : ℤ) := by
    have hlin : f' ((2 : ℤ) • (1 : ℤ)) = (2 : ℤ) • f' 1 := map_smul f' (2 : ℤ) (1 : ℤ)
    simpa [zsmul_eq_mul] using congrArg Subtype.val hlin
  have h1 : (f' 1 : ℤ) = 1 := by omega
  obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp (f' 1).2
  rw [smul_eq_mul, h1] at hk
  omega

/-- `2ℤ ≤ ℤ` is a `u`-`(Submonoid.powers 2)`-direct summand of `ℤ`. -/
theorem _root_.Submodule.isUSDirectSummand_span_two_int_powers_two :
    (Submodule.span ℤ {(2 : ℤ)}).IsUSDirectSummand (Submonoid.powers (2 : ℤ)) := by
  refine Submodule.isUSDirectSummand_of_isUSSplit_subtype ?_
  refine ⟨2, ⟨1, pow_one 2⟩,
    ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)).codRestrict (Submodule.span ℤ {(2 : ℤ)})
      fun k ↦ Submodule.mem_span_singleton.mpr ⟨k, by rw [smul_eq_mul, mul_comm]; rfl⟩,
    LinearMap.ext fun x ↦ Subtype.ext rfl⟩

end Module
