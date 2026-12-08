module

public import PaperLib.RingTheory.UniformlySInjective.Basic
public import PaperLib.RingTheory.UniformlySInjective.PseudoInjective

import Mathlib.Data.Nat.Prime.Int

/-!
# Uniformly `S`-Injective, Relatively `u`-`S`-Injective, and `u`-`S`-Semisimple Modules

Over a commutative ring $R$ in universe `u` with a multiplicative submonoid $S \subseteq R$, this
module develops universal left $u$-$S$-exactness of contravariant $\mathrm{Hom}_R(-, E)$, uniformly
$S$-injective modules (`Module.IsUSInjective`) with the Qi--Kim--Wang--Chen--Zhao four-way
characterization and maximal- and prime-ideal local-global criteria for `Module.Injective`,
Adarbeh--Saleh relative $u$-$S$-injectivity (`Module.IsUSRelInjective`) and
$u$-$S$-quasi-injectivity (`Module.IsUSQuasiInjective`) with two-step direct-sum filtration
permanence, $u$-$S$-semisimple modules and rings (`Module.IsUSSemisimpleModule`,
`Ring.IsUSSemisimpleRing`), and separating $\mathbb{Z}$-module benchmarks.

## Main declarations

- `LinearMap.IsUSShortExact.isUSMono_lcomp`, `LinearMap.IsUSShortExact.isUSExact_lcomp`,
  `Module.IsUSInjective`, `Module.isUSInjective_tfae`, `Module.Injective.instIsUSInjective`,
  `Module.IsUSInjective.of_isUSTorsion`, `Module.isUSInjective_iff_injective_of_isUnit`,
  `Module.IsUSIsomorphic.isUSInjective_iff`, `Module.isUSInjective_prod_iff`,
  `Module.IsUSInjective.isUSSplit_of_isUSMono`,
  `Module.injective_iff_forall_isMaximal_isUSInjective`,
  `Module.injective_iff_forall_isPrime_isUSInjective`.
- `Module.IsUSRelInjective`, `Module.IsUSQuasiInjective`, `Module.isUSRelInjective_tfae`,
  `Module.isUSQuasiInjective_tfae`, `Module.IsUSInjective.instIsUSRelInjective`,
  `Module.IsUSInjective.instIsUSQuasiInjective`, `Module.IsRelInjective.isUSRelInjective`,
  `Module.IsQuasiInjective.isUSQuasiInjective`, `Module.IsUSIsomorphic.isUSRelInjective_congr`,
  `Module.IsUSIsomorphic.isUSQuasiInjective_iff`, `Module.isUSRelInjective_prod_right_iff`,
  `Module.isUSRelInjective_prod_left_iff`, `Module.isUSQuasiInjective_prod_iff`,
  `Module.IsUSQuasiInjective.prod_self`, `Module.IsUSQuasiInjective.pi_fin`.
- `Module.IsUSSemisimpleModule`, `Module.isUSSemisimpleModule_iff_forall_submodule`,
  `Module.IsUSSemisimpleModule.instIsUSQuasiInjective`, `Module.IsUSSemisimpleModule.of_surjective`,
  `Ring.IsUSSemisimpleRing`, `IsSemisimpleRing.isUSSemisimpleRing`, `Ring.isUSSemisimpleRing_tfae`.
- `Module.isUSQuasiInjective_int_nonZeroDivisors`, `Ideal.isMaximal_span_two_int`,
  `Module.isUSQuasiInjective_zmod_two_span_two`, `Module.not_isUSInjective_zmod_two_span_two`.
-/

public section

universe u

/-! ### 1. Universal Left `u`-`S`-Exactness of `Hom` and `u`-`S`-Injective Modules -/

namespace LinearMap
section UniversalLeftExactness
variable {R : Type*} [CommRing R] {S : Submonoid R} {A B C E : Type*}
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup E] [Module R E]

/-- Universal left `u`-`S`-exactness at `Hom_R(C, E)`: for any `R`-module `E` and short
`u`-`S`-exact sequence `0 → A →[f] B →[g] C → 0`, `LinearMap.lcomp R E g` is `IsUSMono S`. -/
theorem IsUSShortExact.isUSMono_lcomp {f : A →ₗ[R] B} {g : B →ₗ[R] C}
    (hse : IsUSShortExact S f g) : (LinearMap.lcomp R E g).IsUSMono S := by
  obtain ⟨u, hu, _, _, _, hran_g⟩ := hse.exists_uniform_mem
  refine isUSMono_iff.mpr ⟨u, hu, fun γ hγ ↦ LinearMap.ext fun c ↦ ?_⟩
  obtain ⟨b, hb⟩ := hran_g c
  change u • γ c = 0; rw [← map_smul, ← hb]; exact LinearMap.congr_fun hγ b

/-- Universal middle `u`-`S`-exactness at `Hom_R(B, E)`: for any `R`-module `E` and short
`u`-`S`-exact sequence `0 → A →[f] B →[g] C → 0`, `(lcomp R E g, lcomp R E f)` is `u`-`S`-exact. -/
theorem IsUSShortExact.isUSExact_lcomp {f : A →ₗ[R] B} {g : B →ₗ[R] C}
    (hse : IsUSShortExact S f g) :
    IsUSExact S (LinearMap.lcomp R E g) (LinearMap.lcomp R E f) := by
  obtain ⟨u, hu, _, hker_g, hran_f, hran_g⟩ := hse.exists_uniform_mem
  refine isUSExact_iff.mpr ⟨u ^ 2, S.pow_mem hu 2, fun β hβ ↦ ?_, fun α hα ↦ ?_⟩
  · have hker_le : LinearMap.ker g ≤ LinearMap.ker (u • β) := fun b hb ↦ by
      obtain ⟨a, ha⟩ := hker_g b hb
      change u • β b = 0; rw [← map_smul, ← ha]; exact LinearMap.congr_fun hβ a
    let ψ : LinearMap.range g →ₗ[R] E :=
      (LinearMap.ker g).liftQ (u • β) hker_le ∘ₗ g.quotKerEquivRange.symm.toLinearMap
    have hψ : ∀ b : B, ψ ⟨g b, b, rfl⟩ = u • β b := fun b ↦ by
      rw [show (⟨g b, b, rfl⟩ : LinearMap.range g) =
        g.quotKerEquivRange (Submodule.Quotient.mk b) from
          Subtype.ext (g.quotKerEquivRange_apply_mk b).symm]; simp [ψ]
    let σ : C →ₗ[R] LinearMap.range g :=
      (u • (LinearMap.id : C →ₗ[R] C)).codRestrict (LinearMap.range g) hran_g
    refine ⟨ψ ∘ₗ σ, LinearMap.ext fun b ↦ ?_⟩
    have hσgb : σ (g b) = ⟨g (u • b), u • b, rfl⟩ := Subtype.ext (g.map_smul u b).symm
    change ψ (σ (g b)) = (u ^ 2) • β b; rw [hσgb, hψ, map_smul, ← mul_smul, ← sq]
  · obtain ⟨γ, rfl⟩ := hα
    refine LinearMap.ext fun a ↦ ?_
    have hgf : g (u • f a) = 0 := hran_f (f a) ⟨a, rfl⟩
    change (u ^ 2) • γ (g (f a)) = 0
    rw [sq, mul_smul, ← γ.map_smul, ← g.map_smul, hgf, map_zero, smul_zero]

end UniversalLeftExactness
end LinearMap

namespace Module

private theorem isUSEpi_lcomp_of_isUSMono_of_range {R : Type*} [CommRing R] {S : Submonoid R}
    {K M E : Type*} [AddCommGroup K] [Module R K] [AddCommGroup M] [Module R M]
    [AddCommGroup E] [Module R E] {f : K →ₗ[R] M} (hf : f.IsUSMono S)
    (hrange : ∃ s₁ ∈ S, ∀ α : LinearMap.range f →ₗ[R] E,
      ∃ β : M →ₗ[R] E, β ∘ₗ (LinearMap.range f).subtype = s₁ • α) :
    (LinearMap.lcomp R E f).IsUSEpi S := by
  obtain ⟨s₀, hs₀, hker⟩ := LinearMap.isUSMono_iff.mp hf
  obtain ⟨s₁, hs₁, hext⟩ := hrange
  refine (LinearMap.isUSEpi_lcomp_iff S f E).mpr ⟨s₁ * s₀, S.mul_mem hs₁ hs₀, fun α ↦ ?_⟩
  have hker_le : LinearMap.ker f ≤ LinearMap.ker (s₀ • α) := fun k hk ↦ by
    change s₀ • α k = 0; rw [← map_smul, hker k hk, map_zero]
  let α_bar : LinearMap.range f →ₗ[R] E :=
    (LinearMap.ker f).liftQ (s₀ • α) hker_le ∘ₗ f.quotKerEquivRange.symm.toLinearMap
  obtain ⟨β, hβ⟩ := hext α_bar
  refine ⟨β, LinearMap.ext fun k ↦ ?_⟩
  have hbar : α_bar ⟨f k, k, rfl⟩ = s₀ • α k := by
    rw [show (⟨f k, k, rfl⟩ : LinearMap.range f) =
      f.quotKerEquivRange (Submodule.Quotient.mk k) from
        Subtype.ext (f.quotKerEquivRange_apply_mk k).symm]; simp [α_bar]
  have hk := LinearMap.congr_fun hβ ⟨f k, k, rfl⟩
  change β (f k) = s₁ • α_bar ⟨f k, k, rfl⟩ at hk
  change β (f k) = (s₁ * s₀) • α k; rw [hk, hbar, mul_smul]

/-- An `R`-module `E` in universe `u` is **uniformly `S`-injective** (`u`-`S`-injective) if
`LinearMap.lcomp R E` sends every short `u`-`S`-exact sequence in `Type u` to a short `u`-`S`-exact
sequence. -/
class IsUSInjective (R : Type u) [CommRing R] (S : Submonoid R)
    (E : Type u) [AddCommGroup E] [Module R E] : Prop where
  /-- Contravariant `Hom_R(-, E)` preserves short `u`-`S`-exact sequences in universe `u`. -/
  isUSShortExact_lcomp :
    ∀ ⦃A B C : Type u⦄ [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
      [AddCommGroup C] [Module R C] {f : A →ₗ[R] B} {g : B →ₗ[R] C},
      LinearMap.IsUSShortExact S f g →
        LinearMap.IsUSShortExact S (LinearMap.lcomp R E g) (LinearMap.lcomp R E f)

section USInjectiveCharacterizations
variable {R : Type u} [CommRing R] {S : Submonoid R}
  {E F : Type u} [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]

theorem isUSInjective_iff :
    IsUSInjective R S E ↔ ∀ ⦃A B C : Type u⦄ [AddCommGroup A] [Module R A]
      [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] {f : A →ₗ[R] B} {g : B →ₗ[R] C},
      LinearMap.IsUSShortExact S f g →
        LinearMap.IsUSShortExact S (LinearMap.lcomp R E g) (LinearMap.lcomp R E f) :=
  ⟨fun h ↦ h.isUSShortExact_lcomp, fun h ↦ ⟨h⟩⟩

variable (R S E) in
/-- Definitional unfolding of `Module.IsUSInjective`. -/
theorem isUSInjective_def :
    IsUSInjective R S E = (∀ ⦃A B C : Type u⦄ [AddCommGroup A] [Module R A]
      [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] {f : A →ₗ[R] B} {g : B →ₗ[R] C},
      LinearMap.IsUSShortExact S f g →
        LinearMap.IsUSShortExact S (LinearMap.lcomp R E g) (LinearMap.lcomp R E f)) :=
  propext isUSInjective_iff

/-- `Module.IsUSInjective R S E` iff `LinearMap.lcomp R E f` is `IsUSEpi S` for every `IsUSMono S`
map `f` in `Type u`. -/
theorem isUSInjective_iff_forall_isUSMono :
    IsUSInjective R S E ↔ ∀ ⦃A B : Type u⦄ [AddCommGroup A] [Module R A]
      [AddCommGroup B] [Module R B] (f : A →ₗ[R] B),
      f.IsUSMono S → (LinearMap.lcomp R E f).IsUSEpi S := by
  rw [isUSInjective_iff]
  exact ⟨fun h _ _ _ _ _ _ f hf ↦ (LinearMap.isUSShortExact_iff.mp (h hf.isUSShortExact_mkQ)).2.2,
    fun h _ _ _ _ _ _ _ _ _ f _ hse ↦ LinearMap.isUSShortExact_iff.mpr
      ⟨hse.isUSMono_lcomp, hse.isUSExact_lcomp, h f (LinearMap.isUSShortExact_iff.mp hse).1⟩⟩

/-- `Module.IsUSInjective R S E` iff every monomorphism `f : A →ₗ[R] B` in `Type u` admits uniform
`S`-scaled extension into `E`. -/
theorem isUSInjective_iff_forall_injective :
    IsUSInjective R S E ↔ ∀ ⦃A B : Type u⦄ [AddCommGroup A] [Module R A]
      [AddCommGroup B] [Module R B] (f : A →ₗ[R] B), Function.Injective f →
        ∃ s ∈ S, ∀ α : A →ₗ[R] E, ∃ β : B →ₗ[R] E, β ∘ₗ f = s • α := by
  rw [isUSInjective_iff_forall_isUSMono]
  exact ⟨fun h _ _ _ _ _ _ f hf ↦
    (LinearMap.isUSEpi_lcomp_iff S f E).mp (h f (LinearMap.IsUSMono.of_injective hf)),
    fun h _ _ _ _ _ _ f hf ↦ isUSEpi_lcomp_of_isUSMono_of_range hf
      (h (LinearMap.range f).subtype (LinearMap.range f).injective_subtype)⟩

/-- `Module.IsUSInjective R S E` iff `LinearMap.lcomp R E` sends genuine short exact sequences in
`Type u` to short `u`-`S`-exact sequences. -/
theorem isUSInjective_iff_forall_shortExact :
    IsUSInjective R S E ↔ ∀ ⦃A B C : Type u⦄ [AddCommGroup A] [Module R A]
      [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] {f : A →ₗ[R] B} {g : B →ₗ[R] C},
      Function.Injective f → Function.Exact f g → Function.Surjective g →
        LinearMap.IsUSShortExact S (LinearMap.lcomp R E g) (LinearMap.lcomp R E f) := by
  refine ⟨fun h _ _ _ _ _ _ _ _ _ _ _ hf hfg hg ↦
    h.isUSShortExact_lcomp (LinearMap.IsUSShortExact.of_shortExact hf hfg hg),
    fun h ↦ isUSInjective_iff_forall_injective.mpr fun _ _ _ _ _ _ f hf ↦ ?_⟩
  have hex : Function.Exact f (LinearMap.range f).mkQ := by
    rw [LinearMap.exact_iff, Submodule.ker_mkQ]
  exact (LinearMap.isUSEpi_lcomp_iff S f E).mp
    (LinearMap.isUSShortExact_iff.mp (h hf hex (Submodule.mkQ_surjective _))).2.2

variable (R S E) in
/-- **Qi--Kim--Wang--Chen--Zhao four-way characterization of `u`-`S`-injectivity** via short
`u`-`S`-exact sequences, genuine short exact sequences, monomorphisms, and `u`-`S`-monomorphisms. -/
theorem isUSInjective_tfae :
    List.TFAE
      [IsUSInjective R S E,
        ∀ ⦃A B C : Type u⦄ [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
          [AddCommGroup C] [Module R C] {f : A →ₗ[R] B} {g : B →ₗ[R] C},
          Function.Injective f → Function.Exact f g → Function.Surjective g →
            LinearMap.IsUSShortExact S (LinearMap.lcomp R E g) (LinearMap.lcomp R E f),
        ∀ ⦃A B : Type u⦄ [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
          (f : A →ₗ[R] B), Function.Injective f →
            ∃ s ∈ S, ∀ α : A →ₗ[R] E, ∃ β : B →ₗ[R] E, β ∘ₗ f = s • α,
        ∀ ⦃A B : Type u⦄ [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
          (f : A →ₗ[R] B), f.IsUSMono S → (LinearMap.lcomp R E f).IsUSEpi S] := by
  tfae_have 1 ↔ 2 := isUSInjective_iff_forall_shortExact
  tfae_have 1 ↔ 3 := isUSInjective_iff_forall_injective
  tfae_have 1 ↔ 4 := isUSInjective_iff_forall_isUSMono; tfae_finish

/-- Every injective `R`-module is `u`-`S`-injective for every multiplicative submonoid `S ≤ R`. -/
instance Injective.instIsUSInjective [Module.Injective R E] : IsUSInjective R S E := by
  refine isUSInjective_iff_forall_injective.mpr fun _ _ _ _ _ _ f hf ↦ ⟨1, S.one_mem, fun α ↦ ?_⟩
  obtain ⟨β, hβ⟩ := Module.Injective.out f hf α
  exact ⟨β, LinearMap.ext fun a ↦ (hβ a).trans (one_smul R (α a)).symm⟩

/-- Every uniformly `S`-torsion `R`-module is `u`-`S`-injective. -/
theorem IsUSInjective.of_isUSTorsion [IsUSTorsion R S E] : IsUSInjective R S E := by
  obtain ⟨s, hs, hE⟩ := isUSTorsion_iff.mp ‹_›
  exact isUSInjective_iff_forall_injective.mpr fun _ _ _ _ _ _ _ _ ↦
    ⟨s, hs, fun α ↦ ⟨0, LinearMap.ext fun a ↦ (hE (α a)).symm⟩⟩

/-- Every subsingleton `R`-module is `u`-`S`-injective. -/
instance instIsUSInjectiveOfSubsingleton [Subsingleton E] : IsUSInjective R S E :=
  IsUSInjective.of_isUSTorsion

/-- When `S` consists of units of `R`, `Module.IsUSInjective R S E` coincides with
`Module.Injective R E`. -/
theorem isUSInjective_iff_injective_of_isUnit (hS : ∀ s ∈ S, IsUnit s) :
    IsUSInjective R S E ↔ Module.Injective R E := by
  refine ⟨fun h ↦ ⟨fun _ _ _ _ _ _ f hf g ↦ ?_⟩, fun _ ↦ inferInstance⟩
  obtain ⟨s, hs, hext⟩ := (isUSInjective_iff_forall_injective.mp h) f hf
  obtain ⟨u, rfl⟩ := hS s hs
  obtain ⟨β, hβ⟩ := hext g
  refine ⟨(↑u⁻¹ : R) • β, fun x ↦ ?_⟩
  have hx := LinearMap.congr_fun hβ x
  change β (f x) = (u : R) • g x at hx; change (↑u⁻¹ : R) • β (f x) = g x
  rw [hx, ← mul_smul, Units.inv_mul, one_smul]

/-- Every `R`-linear retract of a `u`-`S`-injective module is `u`-`S`-injective. -/
theorem IsUSInjective.of_leftInverse [IsUSInjective R S E]
    (s : F →ₗ[R] E) (r : E →ₗ[R] F) (hrs : ∀ x : F, r (s x) = x) : IsUSInjective R S F := by
  refine isUSInjective_iff_forall_injective.mpr fun _ _ _ _ _ _ f hf ↦ ?_
  obtain ⟨t, ht, hext⟩ := (isUSInjective_iff_forall_injective.mp ‹_›) f hf
  refine ⟨t, ht, fun α ↦ ?_⟩
  obtain ⟨β, hβ⟩ := hext (s ∘ₗ α)
  exact ⟨r ∘ₗ β, LinearMap.ext fun a ↦ by simpa [hrs] using congrArg r (LinearMap.congr_fun hβ a)⟩

/-- Every `u`-`S`-monomorphism `f : E →ₗ[R] B` out of a `u`-`S`-injective module `u`-`S`-splits. -/
theorem IsUSInjective.isUSSplit_of_isUSMono [IsUSInjective R S E]
    {B : Type u} [AddCommGroup B] [Module R B] {f : E →ₗ[R] B} (hf : f.IsUSMono S) :
    f.IsUSSplit S := by
  obtain ⟨s, hs, hext⟩ :=
    (LinearMap.isUSEpi_lcomp_iff S f E).mp ((isUSInjective_iff_forall_isUSMono.mp ‹_›) f hf)
  obtain ⟨β, hβ⟩ := hext LinearMap.id
  exact LinearMap.isUSSplit_iff.mpr ⟨s, hs, β, hβ⟩

/-- **Maximal-ideal local-global criterion**: `E` is injective over `R` iff `E` is
`u`-`(R \ 𝔪)`-injective for every maximal ideal `𝔪` of `R`. -/
theorem injective_iff_forall_isMaximal_isUSInjective :
    Module.Injective R E ↔ ∀ (𝔪 : Ideal R) [𝔪.IsMaximal], IsUSInjective R 𝔪.primeCompl E := by
  refine ⟨fun _ _ _ ↦ inferInstance, fun h ↦ Module.Baer.injective fun I α ↦ ?_⟩
  classical
  have hloc : ∀ m : {𝔪 : Ideal R // 𝔪.IsMaximal},
      ∃ s : R, s ∉ m.1 ∧ ∃ g : R →ₗ[R] E, g ∘ₗ I.subtype = s • α := fun ⟨𝔪, _⟩ ↦ by
    obtain ⟨s, hs, hext⟩ :=
      (isUSInjective_iff_forall_injective.mp (h 𝔪)) I.subtype I.injective_subtype
    exact ⟨s, hs, hext α⟩
  choose s hs g hg using hloc
  have h1 : (1 : R) ∈ Ideal.span (Set.range s) := by
    by_contra hnot
    obtain ⟨𝔪₀, h𝔪₀, hle⟩ := Ideal.exists_le_maximal (Ideal.span (Set.range s))
      (fun htop ↦ hnot (htop ▸ Submodule.mem_top))
    exact hs ⟨𝔪₀, h𝔪₀⟩ (hle (Ideal.subset_span ⟨⟨𝔪₀, h𝔪₀⟩, rfl⟩))
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h1
  refine ⟨c.sum fun i r ↦ r • g i, fun x hx ↦ ?_⟩
  have hgx : ∀ i, g i x = s i • α ⟨x, hx⟩ := fun i ↦ by
    simpa using LinearMap.congr_fun (hg i) ⟨x, hx⟩
  calc
    (c.sum fun i r ↦ r • g i) x = c.sum fun i r ↦ r • g i x := by
      simp [Finsupp.sum, LinearMap.coe_sum, Finset.sum_apply]
    _ = c.sum fun i r ↦ (r * s i) • α ⟨x, hx⟩ :=
      Finsupp.sum_congr fun i _ ↦ by rw [hgx i, mul_smul]
    _ = (c.sum fun i r ↦ r • s i) • α ⟨x, hx⟩ := by
      simp [Finsupp.sum, Finset.sum_smul, smul_eq_mul]
    _ = α ⟨x, hx⟩ := by rw [hc, one_smul]

/-- **Prime-ideal local-global criterion**: `E` is injective over `R` iff `E` is
`u`-`(R \ 𝔭)`-injective for every prime ideal `𝔭` of `R`. -/
theorem injective_iff_forall_isPrime_isUSInjective :
    Module.Injective R E ↔ ∀ (𝔭 : Ideal R) [𝔭.IsPrime], IsUSInjective R 𝔭.primeCompl E :=
  ⟨fun _ _ _ ↦ inferInstance,
    fun h ↦ injective_iff_forall_isMaximal_isUSInjective.mpr fun 𝔪 _ ↦ h 𝔪⟩

end USInjectiveCharacterizations

/-! ### 2. Relative `u`-`S`-Injectivity and `u`-`S`-Quasi-Injectivity -/

/-- An `R`-module `E` is **`u`-`S`-injective relative to `M`** if `LinearMap.lcomp R E f` is a
`u`-`S`-epimorphism for every `u`-`S`-monomorphism `f : K →ₗ[R] M` in `Type u`. -/
class IsUSRelInjective (R : Type u) [CommRing R] (S : Submonoid R)
    (M E : Type u) [AddCommGroup M] [Module R M] [AddCommGroup E] [Module R E] : Prop where
  /-- Precomposition along any `u`-`S`-monomorphism into `M` is a `u`-`S`-epimorphism into `E`. -/
  isUSEpi_lcomp : ∀ ⦃K : Type u⦄ [AddCommGroup K] [Module R K] {f : K →ₗ[R] M},
    f.IsUSMono S → (LinearMap.lcomp R E f).IsUSEpi S

/-- An `R`-module `E` is **`u`-`S`-quasi-injective** if `Module.IsUSRelInjective R S E E`. -/
class IsUSQuasiInjective (R : Type u) [CommRing R] (S : Submonoid R)
    (E : Type u) [AddCommGroup E] [Module R E] : Prop where
  /-- Self-relative `u`-`S`-injectivity of `E`. -/
  toIsUSRelInjective : IsUSRelInjective R S E E

attribute [instance] IsUSQuasiInjective.toIsUSRelInjective

section USRelAndQuasiCharacterizations
variable {R : Type u} [CommRing R] {S : Submonoid R} {M M₁ M₂ E E₁ E₂ : Type u}
  [AddCommGroup M] [Module R M] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
  [AddCommGroup E] [Module R E] [AddCommGroup E₁] [Module R E₁] [AddCommGroup E₂] [Module R E₂]

theorem isUSRelInjective_iff :
    IsUSRelInjective R S M E ↔ ∀ ⦃K : Type u⦄ [AddCommGroup K] [Module R K] {f : K →ₗ[R] M},
      f.IsUSMono S → (LinearMap.lcomp R E f).IsUSEpi S :=
  ⟨fun h ↦ h.isUSEpi_lcomp, fun h ↦ ⟨h⟩⟩

variable (R S M E) in
/-- Definitional unfolding of `Module.IsUSRelInjective`. -/
theorem isUSRelInjective_def :
    IsUSRelInjective R S M E = (∀ ⦃K : Type u⦄ [AddCommGroup K] [Module R K] {f : K →ₗ[R] M},
      f.IsUSMono S → (LinearMap.lcomp R E f).IsUSEpi S) :=
  propext isUSRelInjective_iff

@[grind =]
theorem isUSQuasiInjective_iff : IsUSQuasiInjective R S E ↔ IsUSRelInjective R S E E :=
  ⟨fun h ↦ h.toIsUSRelInjective, fun h ↦ ⟨h⟩⟩

variable (R S E) in
/-- Definitional unfolding of `Module.IsUSQuasiInjective`. -/
theorem isUSQuasiInjective_def : IsUSQuasiInjective R S E = IsUSRelInjective R S E E :=
  propext isUSQuasiInjective_iff

/-- `E` is `u`-`S`-injective iff `E` is `u`-`S`-injective relative to every `R`-module `M`. -/
theorem isUSInjective_iff_forall_isUSRelInjective :
    IsUSInjective R S E ↔ ∀ (M : Type u) [AddCommGroup M] [Module R M], IsUSRelInjective R S M E :=
  isUSInjective_iff_forall_isUSMono.trans
    ⟨fun h _ _ _ ↦ ⟨fun _ _ _ _ hf ↦ h _ hf⟩, fun h _ B _ _ _ _ _ hf ↦ (h B).isUSEpi_lcomp hf⟩

/-- Every `u`-`S`-injective `R`-module is `u`-`S`-injective relative to any `R`-module `M`. -/
instance IsUSInjective.instIsUSRelInjective [IsUSInjective R S E] : IsUSRelInjective R S M E :=
  isUSInjective_iff_forall_isUSRelInjective.mp ‹_› M

/-- Every `u`-`S`-injective `R`-module is `u`-`S`-quasi-injective. -/
instance IsUSInjective.instIsUSQuasiInjective [IsUSInjective R S E] : IsUSQuasiInjective R S E :=
  ⟨inferInstance⟩

/-- Characterization of `Module.IsUSRelInjective R S M E` via submodules `K : Submodule R M`. -/
theorem isUSRelInjective_iff_forall_submodule :
    IsUSRelInjective R S M E ↔
      ∀ K : Submodule R M, ∃ s ∈ S, ∀ f : K →ₗ[R] E, ∃ g : M →ₗ[R] E, g ∘ₗ K.subtype = s • f := by
  rw [isUSRelInjective_iff]
  exact ⟨fun h K ↦ (LinearMap.isUSEpi_lcomp_iff S K.subtype E).mp (h K.isUSMono_subtype),
    fun h _ _ _ f hf ↦ isUSEpi_lcomp_of_isUSMono_of_range hf (h (LinearMap.range f))⟩

/-- Characterization of `Module.IsUSRelInjective R S M E` via monomorphisms `h : K →ₗ[R] M`. -/
theorem isUSRelInjective_iff_forall_injective :
    IsUSRelInjective R S M E ↔ ∀ ⦃K : Type u⦄ [AddCommGroup K] [Module R K] (h : K →ₗ[R] M),
      Function.Injective h → ∃ s ∈ S, ∀ f : K →ₗ[R] E, ∃ g : M →ₗ[R] E, s • f = g ∘ₗ h := by
  refine ⟨fun hrel _ _ _ h hh ↦ ?_, fun h ↦ isUSRelInjective_iff_forall_submodule.mpr fun K ↦ ?_⟩
  · obtain ⟨s, hs, hext⟩ := (LinearMap.isUSEpi_lcomp_iff S h E).mp
      (hrel.isUSEpi_lcomp (LinearMap.IsUSMono.of_injective hh))
    exact ⟨s, hs, fun f ↦ (hext f).imp fun _ hg ↦ hg.symm⟩
  · obtain ⟨s, hs, hext⟩ := h K.subtype K.injective_subtype
    exact ⟨s, hs, fun f ↦ (hext f).imp fun _ hg ↦ hg.symm⟩

variable (R S M E) in
/-- **Adarbeh--Saleh three-way characterization of relative `u`-`S`-injectivity** via
`u`-`S`-monomorphisms, monomorphisms, and submodules. -/
theorem isUSRelInjective_tfae :
    List.TFAE
      [IsUSRelInjective R S M E,
        ∀ ⦃K : Type u⦄ [AddCommGroup K] [Module R K] (h : K →ₗ[R] M),
          Function.Injective h → ∃ s ∈ S, ∀ f : K →ₗ[R] E, ∃ g : M →ₗ[R] E, s • f = g ∘ₗ h,
        ∀ K : Submodule R M,
          ∃ s ∈ S, ∀ f : K →ₗ[R] E, ∃ g : M →ₗ[R] E, g ∘ₗ K.subtype = s • f] := by
  tfae_have 1 ↔ 2 := isUSRelInjective_iff_forall_injective
  tfae_have 1 ↔ 3 := isUSRelInjective_iff_forall_submodule; tfae_finish

/-- Characterization of `Module.IsUSQuasiInjective R S E` via monomorphisms into `E`. -/
theorem isUSQuasiInjective_iff_forall_injective :
    IsUSQuasiInjective R S E ↔ ∀ ⦃K : Type u⦄ [AddCommGroup K] [Module R K] (h : K →ₗ[R] E),
      Function.Injective h → ∃ s ∈ S, ∀ f : K →ₗ[R] E, ∃ g : E →ₗ[R] E, s • f = g ∘ₗ h :=
  isUSQuasiInjective_iff.trans isUSRelInjective_iff_forall_injective

/-- Characterization of `Module.IsUSQuasiInjective R S E` via submodules `K : Submodule R E`. -/
theorem isUSQuasiInjective_iff_forall_submodule :
    IsUSQuasiInjective R S E ↔
      ∀ K : Submodule R E, ∃ s ∈ S, ∀ f : K →ₗ[R] E, ∃ g : E →ₗ[R] E, g ∘ₗ K.subtype = s • f :=
  isUSQuasiInjective_iff.trans isUSRelInjective_iff_forall_submodule

variable (R S E) in
/-- **Three-way characterization of `u`-`S`-quasi-injectivity** via `u`-`S`-monomorphisms,
monomorphisms, and submodules. -/
theorem isUSQuasiInjective_tfae :
    List.TFAE
      [IsUSQuasiInjective R S E,
        ∀ ⦃K : Type u⦄ [AddCommGroup K] [Module R K] (h : K →ₗ[R] E),
          Function.Injective h → ∃ s ∈ S, ∀ f : K →ₗ[R] E, ∃ g : E →ₗ[R] E, s • f = g ∘ₗ h,
        ∀ K : Submodule R E,
          ∃ s ∈ S, ∀ f : K →ₗ[R] E, ∃ g : E →ₗ[R] E, g ∘ₗ K.subtype = s • f] := by
  tfae_have 1 ↔ 2 := isUSQuasiInjective_iff_forall_injective
  tfae_have 1 ↔ 3 := isUSQuasiInjective_iff_forall_submodule; tfae_finish

/-- Every classically `M`-injective module (`Module.IsRelInjective R M E`) is `u`-`S`-injective
relative to `M`. -/
theorem IsRelInjective.isUSRelInjective [IsRelInjective R M E] : IsUSRelInjective R S M E := by
  refine isUSRelInjective_iff_forall_submodule.mpr fun K ↦ ⟨1, S.one_mem, fun f ↦ ?_⟩
  obtain ⟨g, hg⟩ := (LinearMap.isRelInjective_iff K.subtype E).mp
    ((isRelInjective_iff.mp ‹_›) K) f
  exact ⟨g, hg.trans (one_smul R f).symm⟩

/-- Every classically quasi-injective module (`Module.IsQuasiInjective R E`) is
`u`-`S`-quasi-injective. -/
theorem IsQuasiInjective.isUSQuasiInjective [IsQuasiInjective R E] : IsUSQuasiInjective R S E :=
  have : IsRelInjective R E E := isQuasiInjective_iff_isRelInjective_self.mp ‹_›
  ⟨IsRelInjective.isUSRelInjective⟩

/-- When `S` consists of units of `R`, `Module.IsUSRelInjective R S M E` coincides with
`Module.IsRelInjective R M E`. -/
theorem isUSRelInjective_iff_isRelInjective_of_isUnit (hS : ∀ s ∈ S, IsUnit s) :
    IsUSRelInjective R S M E ↔ IsRelInjective R M E := by
  refine ⟨fun h ↦ isRelInjective_iff.mpr fun K ↦
    (LinearMap.isRelInjective_iff K.subtype E).mpr fun f ↦ ?_,
    fun _ ↦ IsRelInjective.isUSRelInjective⟩
  obtain ⟨s, hs, hext⟩ := (isUSRelInjective_iff_forall_submodule.mp h) K
  obtain ⟨u, rfl⟩ := hS s hs; obtain ⟨g, hg⟩ := hext f
  refine ⟨(↑u⁻¹ : R) • g, LinearMap.ext fun k ↦ ?_⟩
  have hk := LinearMap.congr_fun hg k
  change g (K.subtype k) = (u : R) • f k at hk; change (↑u⁻¹ : R) • g (K.subtype k) = f k
  rw [hk, ← mul_smul, Units.inv_mul, one_smul]

/-- When `S` consists of units of `R`, `Module.IsUSQuasiInjective R S E` coincides with
`Module.IsQuasiInjective R E`. -/
theorem isUSQuasiInjective_iff_isQuasiInjective_of_isUnit (hS : ∀ s ∈ S, IsUnit s) :
    IsUSQuasiInjective R S E ↔ IsQuasiInjective R E := by
  rw [isUSQuasiInjective_iff, isUSRelInjective_iff_isRelInjective_of_isUnit hS,
    isQuasiInjective_iff_isRelInjective_self]

private theorem IsUSIsomorphic.isUSRelInjective_of (hM : IsUSIsomorphic R S M₁ M₂)
    (hE : IsUSIsomorphic R S E₁ E₂) [IsUSRelInjective R S M₁ E₁] :
    IsUSRelInjective R S M₂ E₂ := by
  obtain ⟨φM, hφM⟩ := isUSIsomorphic_iff.mp hM
  obtain ⟨_, _, φM', hφM', _, _⟩ := hφM.exists_isUSIso_comp_eq_smul_id
  obtain ⟨φE, hφE⟩ := isUSIsomorphic_iff.mp hE
  obtain ⟨tE, htE, φE', _, _, hφE_comp⟩ := hφE.exists_isUSIso_comp_eq_smul_id
  refine ⟨fun _ _ _ f hf ↦ ?_⟩
  obtain ⟨s, hs, hext⟩ := (LinearMap.isUSEpi_lcomp_iff S (φM' ∘ₗ f) E₁).mp
    (IsUSRelInjective.isUSEpi_lcomp (hφM'.1.comp hf))
  refine (LinearMap.isUSEpi_lcomp_iff S f E₂).mpr ⟨s * tE, S.mul_mem hs htE, fun α₂ ↦ ?_⟩
  obtain ⟨g, hg⟩ := hext (φE' ∘ₗ α₂)
  refine ⟨φE ∘ₗ g ∘ₗ φM', LinearMap.ext fun k ↦ ?_⟩
  have hk := congrArg φE (LinearMap.congr_fun hg k)
  have hφk := LinearMap.congr_fun hφE_comp (α₂ k)
  change φE (g (φM' (f k))) = φE (s • φE' (α₂ k)) at hk
  change φE (φE' (α₂ k)) = tE • α₂ k at hφk; change φE (g (φM' (f k))) = (s * tE) • α₂ k
  rw [hk, map_smul, hφk, mul_smul]

/-- Simultaneous `u`-`S`-isomorphisms preserve and reflect `Module.IsUSRelInjective`. -/
theorem IsUSIsomorphic.isUSRelInjective_congr (hM : IsUSIsomorphic R S M₁ M₂)
    (hE : IsUSIsomorphic R S E₁ E₂) : IsUSRelInjective R S M₁ E₁ ↔ IsUSRelInjective R S M₂ E₂ :=
  ⟨fun _ ↦ hM.isUSRelInjective_of hE, fun _ ↦ hM.symm.isUSRelInjective_of hE.symm⟩

/-- Simultaneous `R`-linear equivalences preserve and reflect `Module.IsUSRelInjective`. -/
theorem _root_.LinearEquiv.isUSRelInjective_congr (eM : M₁ ≃ₗ[R] M₂) (eE : E₁ ≃ₗ[R] E₂) :
    IsUSRelInjective R S M₁ E₁ ↔ IsUSRelInjective R S M₂ E₂ :=
  eM.isUSIsomorphic.isUSRelInjective_congr eE.isUSIsomorphic

/-- `u`-`S`-isomorphic `R`-modules simultaneously satisfy or fail `Module.IsUSInjective`. -/
theorem IsUSIsomorphic.isUSInjective_iff (h : IsUSIsomorphic R S E₁ E₂) :
    IsUSInjective R S E₁ ↔ IsUSInjective R S E₂ := by
  rw [Module.isUSInjective_iff_forall_isUSRelInjective,
    Module.isUSInjective_iff_forall_isUSRelInjective]
  exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    IsUSIsomorphic.refl.isUSRelInjective_congr h

/-- `R`-linear equivalences preserve and reflect `Module.IsUSInjective`. -/
theorem _root_.LinearEquiv.isUSInjective_iff (e : E₁ ≃ₗ[R] E₂) :
    IsUSInjective R S E₁ ↔ IsUSInjective R S E₂ := e.isUSIsomorphic.isUSInjective_iff

/-- `u`-`S`-isomorphic `R`-modules simultaneously satisfy or fail `Module.IsUSQuasiInjective`. -/
theorem IsUSIsomorphic.isUSQuasiInjective_iff (h : IsUSIsomorphic R S E₁ E₂) :
    IsUSQuasiInjective R S E₁ ↔ IsUSQuasiInjective R S E₂ := by
  rw [Module.isUSQuasiInjective_iff, Module.isUSQuasiInjective_iff]
  exact h.isUSRelInjective_congr h

/-- `R`-linear equivalences preserve and reflect `Module.IsUSQuasiInjective`. -/
theorem _root_.LinearEquiv.isUSQuasiInjective_iff (e : E₁ ≃ₗ[R] E₂) :
    IsUSQuasiInjective R S E₁ ↔ IsUSQuasiInjective R S E₂ :=
  e.isUSIsomorphic.isUSQuasiInjective_iff

private theorem isUSRelInjective_of_leftInverse_right (h : IsUSRelInjective R S M E₁)
    (i : E₂ →ₗ[R] E₁) (p : E₁ →ₗ[R] E₂) (hpi : ∀ x : E₂, p (i x) = x) :
    IsUSRelInjective R S M E₂ where
  isUSEpi_lcomp {_ _ _ f} hf := by
    obtain ⟨s, hs, hext⟩ := (LinearMap.isUSEpi_lcomp_iff S f E₁).mp (h.isUSEpi_lcomp hf)
    refine (LinearMap.isUSEpi_lcomp_iff S f E₂).mpr ⟨s, hs, fun α ↦ ?_⟩
    obtain ⟨G, hG⟩ := hext (i ∘ₗ α)
    exact ⟨p ∘ₗ G, LinearMap.ext fun k ↦ by simpa [hpi] using congrArg p (LinearMap.congr_fun hG k)⟩

private theorem isUSRelInjective_of_isUSMono_left (h : IsUSRelInjective R S M₂ E)
    {j : M₁ →ₗ[R] M₂} (hj : j.IsUSMono S) : IsUSRelInjective R S M₁ E where
  isUSEpi_lcomp {_ _ _ f} hf := by
    obtain ⟨s, hs, hext⟩ :=
      (LinearMap.isUSEpi_lcomp_iff S (j ∘ₗ f) E).mp (h.isUSEpi_lcomp (hj.comp hf))
    refine (LinearMap.isUSEpi_lcomp_iff S f E).mpr ⟨s, hs, fun α ↦ ?_⟩
    obtain ⟨G, hG⟩ := hext α; exact ⟨G ∘ₗ j, by rwa [LinearMap.comp_assoc]⟩

/-- Binary direct-product permanence in the target of `Module.IsUSRelInjective`. -/
instance instIsUSRelInjectiveProdRight [IsUSRelInjective R S M E₁] [IsUSRelInjective R S M E₂] :
    IsUSRelInjective R S M (E₁ × E₂) := by
  refine ⟨fun _ _ _ f hf ↦ ?_⟩
  obtain ⟨s₁, hs₁, h₁⟩ := (LinearMap.isUSEpi_lcomp_iff S f E₁).mp
    ((‹IsUSRelInjective R S M E₁›).isUSEpi_lcomp hf)
  obtain ⟨s₂, hs₂, h₂⟩ := (LinearMap.isUSEpi_lcomp_iff S f E₂).mp
    ((‹IsUSRelInjective R S M E₂›).isUSEpi_lcomp hf)
  refine (LinearMap.isUSEpi_lcomp_iff S f (E₁ × E₂)).mpr
    ⟨s₁ * s₂, S.mul_mem hs₁ hs₂, fun α ↦ ?_⟩
  obtain ⟨g₁, hg₁⟩ := h₁ ((LinearMap.fst R E₁ E₂) ∘ₗ α)
  obtain ⟨g₂, hg₂⟩ := h₂ ((LinearMap.snd R E₁ E₂) ∘ₗ α)
  refine ⟨(s₂ • g₁).prod (s₁ • g₂), LinearMap.ext fun k ↦ Prod.ext ?_ ?_⟩
  · simpa [mul_smul, smul_comm s₂ s₁] using congrArg (s₂ • ·) (LinearMap.congr_fun hg₁ k)
  · simpa [mul_smul] using congrArg (s₁ • ·) (LinearMap.congr_fun hg₂ k)

/-- `E₁ × E₂` is `u`-`S`-injective relative to `M` iff both `E₁` and `E₂` are. -/
@[simp, grind =]
theorem isUSRelInjective_prod_right_iff :
    IsUSRelInjective R S M (E₁ × E₂) ↔ IsUSRelInjective R S M E₁ ∧ IsUSRelInjective R S M E₂ :=
  ⟨fun h ↦ ⟨isUSRelInjective_of_leftInverse_right h (LinearMap.inl R E₁ E₂)
      (LinearMap.fst R E₁ E₂) fun _ ↦ rfl,
    isUSRelInjective_of_leftInverse_right h (LinearMap.inr R E₁ E₂)
      (LinearMap.snd R E₁ E₂) fun _ ↦ rfl⟩, fun ⟨_, _⟩ ↦ inferInstance⟩

/-- Binary direct product of two `u`-`S`-injective `R`-modules is `u`-`S`-injective. -/
instance instIsUSInjectiveProd [IsUSInjective R S E₁] [IsUSInjective R S E₂] :
    IsUSInjective R S (E₁ × E₂) :=
  isUSInjective_iff_forall_isUSRelInjective.mpr fun _ _ _ ↦ inferInstance

/-- Binary product `E₁ × E₂` is `u`-`S`-injective if and only if both factors are. -/
@[simp, grind =]
theorem isUSInjective_prod_iff :
    IsUSInjective R S (E₁ × E₂) ↔ IsUSInjective R S E₁ ∧ IsUSInjective R S E₂ :=
  ⟨fun h ↦
    ⟨@IsUSInjective.of_leftInverse R _ S (E₁ × E₂) E₁ _ _ _ _ h
        (LinearMap.inl R E₁ E₂) (LinearMap.fst R E₁ E₂) fun _ ↦ rfl,
      @IsUSInjective.of_leftInverse R _ S (E₁ × E₂) E₂ _ _ _ _ h
        (LinearMap.inr R E₁ E₂) (LinearMap.snd R E₁ E₂) fun _ ↦ rfl⟩, fun ⟨_, _⟩ ↦ inferInstance⟩

/-- Constructive two-step filtration permanence in the source of `Module.IsUSRelInjective`. -/
instance instIsUSRelInjectiveProdLeft [IsUSRelInjective R S M₁ E] [IsUSRelInjective R S M₂ E] :
    IsUSRelInjective R S (M₁ × M₂) E := by
  refine isUSRelInjective_iff_forall_submodule.mpr fun K ↦ ?_
  let K₁ : Submodule R M₁ := K.comap (LinearMap.inl R M₁ M₂)
  let K₂ : Submodule R M₂ := K.map (LinearMap.snd R M₁ M₂)
  obtain ⟨s₁, hs₁, hext₁⟩ :=
    (isUSRelInjective_iff_forall_submodule.mp (‹IsUSRelInjective R S M₁ E›)) K₁
  obtain ⟨s₂, hs₂, hext₂⟩ :=
    (isUSRelInjective_iff_forall_submodule.mp (‹IsUSRelInjective R S M₂ E›)) K₂
  refine ⟨s₂ * s₁, S.mul_mem hs₂ hs₁, fun f ↦ ?_⟩
  let j₁ : K₁ →ₗ[R] K := ((LinearMap.inl R M₁ M₂) ∘ₗ K₁.subtype).codRestrict K fun x ↦ x.2
  obtain ⟨g₁, hg₁⟩ := hext₁ (f ∘ₗ j₁)
  let δ : K →ₗ[R] E := s₁ • f - g₁ ∘ₗ (LinearMap.fst R M₁ M₂) ∘ₗ K.subtype
  let π : K →ₗ[R] K₂ :=
    ((LinearMap.snd R M₁ M₂) ∘ₗ K.subtype).codRestrict K₂ fun x ↦ ⟨x.1, x.2, rfl⟩
  have hπ_surj : Function.Surjective π := fun ⟨_, p, hpK, rfl⟩ ↦ ⟨⟨p, hpK⟩, rfl⟩
  have hker : LinearMap.ker π ≤ LinearMap.ker δ := fun x hx ↦ by
    have hx2 : x.1.2 = 0 := congrArg Subtype.val hx
    have hx1_mem : x.1.1 ∈ K₁ := (Prod.ext rfl hx2.symm : (x.1.1, (0 : M₂)) = x.1) ▸ x.2
    have hj₁ : j₁ ⟨x.1.1, hx1_mem⟩ = x := Subtype.ext (Prod.ext rfl hx2.symm)
    exact sub_eq_zero.mpr
      ((LinearMap.congr_fun hg₁ ⟨x.1.1, hx1_mem⟩).trans (congrArg (s₁ • f ·) hj₁)).symm
  let eπ : (K ⧸ LinearMap.ker π) ≃ₗ[R] K₂ := π.quotKerEquivOfSurjective hπ_surj
  obtain ⟨g₂, hg₂⟩ := hext₂ (((LinearMap.ker π).liftQ δ hker) ∘ₗ eπ.symm.toLinearMap)
  refine ⟨(s₂ • g₁).coprod g₂, LinearMap.ext fun x ↦ ?_⟩
  have hπ_symm : eπ.symm (π x) = Submodule.Quotient.mk x := eπ.injective (by simp [eπ])
  have hg₂_eq : g₂ x.1.2 = s₂ • δ x :=
    (show g₂ x.1.2 = (g₂ ∘ₗ K₂.subtype) (π x) from rfl).trans
      (by simpa [hπ_symm] using LinearMap.congr_fun hg₂ (π x))
  change s₂ • g₁ x.1.1 + g₂ x.1.2 = (s₂ * s₁) • f x; rw [hg₂_eq]
  change s₂ • g₁ x.1.1 + s₂ • (s₁ • f x - g₁ x.1.1) = (s₂ * s₁) • f x
  rw [smul_sub, add_sub_cancel, mul_smul]

/-- `E` is `u`-`S`-injective relative to `M₁ × M₂` iff `E` is `u`-`S`-injective relative to both
`M₁` and `M₂`. -/
@[simp, grind =]
theorem isUSRelInjective_prod_left_iff :
    IsUSRelInjective R S (M₁ × M₂) E ↔ IsUSRelInjective R S M₁ E ∧ IsUSRelInjective R S M₂ E :=
  ⟨fun h ↦ ⟨isUSRelInjective_of_isUSMono_left h LinearMap.isUSMono_inl,
      isUSRelInjective_of_isUSMono_left h LinearMap.isUSMono_inr⟩, fun ⟨_, _⟩ ↦ inferInstance⟩

/-- Direct-sum characterization of `Module.IsUSQuasiInjective`: `M₁ × M₂` is
`u`-`S`-quasi-injective iff `M₁` and `M₂` are `u`-`S`-quasi-injective and mutually relatively
`u`-`S`-injective. -/
theorem isUSQuasiInjective_prod_iff :
    IsUSQuasiInjective R S (M₁ × M₂) ↔
      IsUSQuasiInjective R S M₁ ∧ IsUSQuasiInjective R S M₂ ∧
        IsUSRelInjective R S M₁ M₂ ∧ IsUSRelInjective R S M₂ M₁ := by
  rw [isUSQuasiInjective_iff, isUSRelInjective_prod_right_iff,
    isUSRelInjective_prod_left_iff, isUSRelInjective_prod_left_iff,
    ← isUSQuasiInjective_iff, ← isUSQuasiInjective_iff]
  tauto

/-- First factor of a `u`-`S`-quasi-injective binary product is `u`-`S`-quasi-injective. -/
theorem IsUSQuasiInjective.prod_left (h : IsUSQuasiInjective R S (M₁ × M₂)) :
    IsUSQuasiInjective R S M₁ := (isUSQuasiInjective_prod_iff.mp h).1

/-- Second factor of a `u`-`S`-quasi-injective binary product is `u`-`S`-quasi-injective. -/
theorem IsUSQuasiInjective.prod_right (h : IsUSQuasiInjective R S (M₁ × M₂)) :
    IsUSQuasiInjective R S M₂ := (isUSQuasiInjective_prod_iff.mp h).2.1

/-- Every `u`-`S`-direct summand of a `u`-`S`-quasi-injective module is `u`-`S`-quasi-injective. -/
theorem _root_.Submodule.IsUSDirectSummand.isUSQuasiInjective [IsUSQuasiInjective R S M]
    {N : Submodule R M} (hN : N.IsUSDirectSummand S) : IsUSQuasiInjective R S N := by
  obtain ⟨N', hiso⟩ := Submodule.isUSDirectSummand_iff.mp hN
  have hM : IsUSIsomorphic R S (N × N') M := ⟨_, hiso⟩
  exact (hM.isUSQuasiInjective_iff.mpr ‹_›).prod_left

/-- Binary self-product `M × M` of a `u`-`S`-quasi-injective module is `u`-`S`-quasi-injective. -/
theorem IsUSQuasiInjective.prod_self (h : IsUSQuasiInjective R S M) :
    IsUSQuasiInjective R S (M × M) :=
  isUSQuasiInjective_prod_iff.mpr ⟨h, h, h.toIsUSRelInjective, h.toIsUSRelInjective⟩

private def finSuccEquiv (n : ℕ) : (Fin (n + 1) → M) ≃ₗ[R] M × (Fin n → M) where
  toFun f := (f 0, fun i ↦ f i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv f := Fin.cons_self_tail f
  right_inv p := by ext i <;> simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Finite-power permanence in the first variable of `Module.IsUSRelInjective`. -/
theorem IsUSRelInjective.pi_fin_left (n : ℕ) (h : IsUSRelInjective R S M E) :
    IsUSRelInjective R S (Fin n → M) E := by
  induction n with
  | zero =>
    have : IsRelInjective R (Fin 0 → M) E := inferInstance
    exact IsRelInjective.isUSRelInjective
  | succ n ih =>
    exact ((finSuccEquiv (R := R) (M := M) n).isUSRelInjective_congr (.refl R E)).mpr
      (isUSRelInjective_prod_left_iff.mpr ⟨h, ih⟩)

/-- Finite-power permanence in the second variable of `Module.IsUSRelInjective`. -/
theorem IsUSRelInjective.pi_fin_right (n : ℕ) (h : IsUSRelInjective R S M E) :
    IsUSRelInjective R S M (Fin n → E) := by
  induction n with
  | zero => exact inferInstance
  | succ n ih =>
    exact ((LinearEquiv.refl R M).isUSRelInjective_congr (finSuccEquiv (R := R) (M := E) n)).mpr
      (isUSRelInjective_prod_right_iff.mpr ⟨h, ih⟩)

/-- If `M` is `u`-`S`-quasi-injective, then `Fin n → M` is `u`-`S`-quasi-injective. -/
theorem IsUSQuasiInjective.pi_fin (n : ℕ) (h : IsUSQuasiInjective R S M) :
    IsUSQuasiInjective R S (Fin n → M) :=
  isUSQuasiInjective_iff.mpr ((h.toIsUSRelInjective.pi_fin_left n).pi_fin_right n)

end USRelAndQuasiCharacterizations

/-! ### 3. `u`-`S`-Semisimple Modules and `u`-`S`-Semisimple Rings -/

/-- An `R`-module `M` in universe `u` is **`u`-`S`-semisimple** if every short `u`-`S`-exact
sequence `0 → A →[f] M →[g] C → 0` in `Type u` with middle term `M` is `u`-`S`-split. -/
class IsUSSemisimpleModule (R : Type u) [CommRing R] (S : Submonoid R)
    (M : Type u) [AddCommGroup M] [Module R M] : Prop where
  /-- Every short `u`-`S`-exact sequence with middle term `M` has a `u`-`S`-split left map. -/
  isUSSplit_of_isUSShortExact :
    ∀ ⦃A C : Type u⦄ [AddCommGroup A] [Module R A] [AddCommGroup C] [Module R C]
      {f : A →ₗ[R] M} {g : M →ₗ[R] C}, LinearMap.IsUSShortExact S f g → f.IsUSSplit S

section USSemisimpleModule
variable {R : Type u} [CommRing R] {S : Submonoid R}
  {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

theorem isUSSemisimpleModule_iff :
    IsUSSemisimpleModule R S M ↔ ∀ ⦃A C : Type u⦄ [AddCommGroup A] [Module R A]
      [AddCommGroup C] [Module R C] {f : A →ₗ[R] M} {g : M →ₗ[R] C},
      LinearMap.IsUSShortExact S f g → f.IsUSSplit S :=
  ⟨fun h ↦ h.isUSSplit_of_isUSShortExact, fun h ↦ ⟨h⟩⟩

variable (R S M) in
/-- Definitional unfolding of `Module.IsUSSemisimpleModule`. -/
theorem isUSSemisimpleModule_def :
    IsUSSemisimpleModule R S M = (∀ ⦃A C : Type u⦄ [AddCommGroup A] [Module R A]
      [AddCommGroup C] [Module R C] {f : A →ₗ[R] M} {g : M →ₗ[R] C},
      LinearMap.IsUSShortExact S f g → f.IsUSSplit S) :=
  propext isUSSemisimpleModule_iff

/-- `M` is `u`-`S`-semisimple iff `K.subtype` is `u`-`S`-split for every submodule `K ≤ M`. -/
theorem isUSSemisimpleModule_iff_forall_submodule :
    IsUSSemisimpleModule R S M ↔ ∀ K : Submodule R M, K.subtype.IsUSSplit S := by
  refine ⟨fun h K ↦ h.isUSSplit_of_isUSShortExact K.isUSShortExact_subtype_mkQ,
    fun h ↦ ⟨fun _ _ _ _ _ _ f _ hse ↦ ?_⟩⟩
  obtain ⟨t, ht, ψ, _, hψ, _⟩ :=
    (LinearMap.isUSShortExact_iff.mp hse).1.isUSIso_rangeRestrict.exists_isUSIso_comp_eq_smul_id
  obtain ⟨s, hs, p, hp⟩ := LinearMap.isUSSplit_iff.mp (h (LinearMap.range f))
  refine LinearMap.isUSSplit_iff.mpr ⟨s * t, S.mul_mem hs ht, ψ ∘ₗ p, LinearMap.ext fun a ↦ ?_⟩
  have ha := congrArg ψ (LinearMap.congr_fun hp (f.rangeRestrict a))
  have hψa := LinearMap.congr_fun hψ a
  change ψ (p (f a)) = ψ (s • f.rangeRestrict a) at ha
  change ψ (f.rangeRestrict a) = t • a at hψa; change ψ (p (f a)) = (s * t) • a
  rw [ha, map_smul, hψa, mul_smul]

/-- Every `u`-`S`-semisimple `R`-module is `u`-`S`-quasi-injective. -/
instance IsUSSemisimpleModule.instIsUSQuasiInjective [IsUSSemisimpleModule R S M] :
    IsUSQuasiInjective R S M := by
  refine isUSQuasiInjective_iff_forall_submodule.mpr fun K ↦ ?_
  obtain ⟨s, hs, p, hp⟩ :=
    LinearMap.isUSSplit_iff.mp ((isUSSemisimpleModule_iff_forall_submodule.mp ‹_›) K)
  exact ⟨s, hs, fun f ↦ ⟨f ∘ₗ p, LinearMap.ext fun k ↦ by
    simpa using congrArg f (LinearMap.congr_fun hp k)⟩⟩

/-- Every classically semisimple `R`-module (`IsSemisimpleModule R M`) is `u`-`S`-semisimple. -/
theorem _root_.IsSemisimpleModule.isUSSemisimpleModule [IsSemisimpleModule R M] :
    IsUSSemisimpleModule R S M := by
  refine isUSSemisimpleModule_iff_forall_submodule.mpr fun K ↦ ?_
  obtain ⟨K', hKK'⟩ := exists_isCompl K
  exact LinearMap.isUSSplit_iff.mpr ⟨1, S.one_mem, K.projectionOnto K' hKK',
    LinearMap.ext fun k ↦ (Submodule.projectionOnto_apply_left hKK' k).trans (one_smul R k).symm⟩

/-- Surjective `R`-linear images of `u`-`S`-semisimple modules are `u`-`S`-semisimple. -/
theorem IsUSSemisimpleModule.of_surjective [IsUSSemisimpleModule R S M]
    (π : M →ₗ[R] N) (hπ : Function.Surjective π) : IsUSSemisimpleModule R S N := by
  have hex : Function.Exact (LinearMap.ker π).subtype π := by
    rw [LinearMap.exact_iff, Submodule.range_subtype]
  have hse := LinearMap.IsUSShortExact.of_shortExact (S := S) (LinearMap.ker π).injective_subtype
    hex hπ
  obtain ⟨t₀, ht₀, _, σ, _, hπσ, _⟩ :=
    hse.exists_right_split (IsUSSemisimpleModule.isUSSplit_of_isUSShortExact hse)
  refine isUSSemisimpleModule_iff_forall_submodule.mpr fun L ↦ ?_
  let K : Submodule R M := L.comap π
  obtain ⟨s₁, hs₁, p₁, hp₁⟩ :=
    LinearMap.isUSSplit_iff.mp ((isUSSemisimpleModule_iff_forall_submodule.mp ‹_›) K)
  let πK : K →ₗ[R] L := (π ∘ₗ K.subtype).codRestrict L fun x ↦ x.2
  refine LinearMap.isUSSplit_iff.mpr
    ⟨s₁ * t₀, S.mul_mem hs₁ ht₀, πK ∘ₗ p₁ ∘ₗ σ, LinearMap.ext fun y ↦ Subtype.ext ?_⟩
  have hσy_eq : π (σ y.1) = t₀ • y.1 := LinearMap.congr_fun hπσ y.1
  have hσy_mem : σ y.1 ∈ K := by change π (σ y.1) ∈ L; rw [hσy_eq]; exact L.smul_mem t₀ y.2
  have hp₁_eq : p₁ (σ y.1) = s₁ • ⟨σ y.1, hσy_mem⟩ := LinearMap.congr_fun hp₁ ⟨σ y.1, hσy_mem⟩
  change π (p₁ (σ y.1)).1 = (s₁ * t₀) • y.1; rw [hp₁_eq]
  change π (s₁ • σ y.1) = (s₁ * t₀) • y.1; rw [map_smul, hσy_eq, mul_smul]

end USSemisimpleModule
end Module

namespace Ring

/-- A commutative ring `R` in universe `u` is a **`u`-`S`-semisimple ring** if every free
`R`-module in universe `u` is `u`-`S`-semisimple. -/
class IsUSSemisimpleRing (R : Type u) [CommRing R] (S : Submonoid R) : Prop where
  /-- Every free `R`-module in universe `u` is `u`-`S`-semisimple. -/
  isUSSemisimpleModule_of_free : ∀ (F : Type u) [AddCommGroup F] [Module R F] [Module.Free R F],
    Module.IsUSSemisimpleModule R S F

section USSemisimpleRingCharacterizations
variable {R : Type u} [CommRing R] {S : Submonoid R}

theorem isUSSemisimpleRing_iff :
    IsUSSemisimpleRing R S ↔ ∀ (F : Type u) [AddCommGroup F] [Module R F] [Module.Free R F],
      Module.IsUSSemisimpleModule R S F :=
  ⟨fun h ↦ h.isUSSemisimpleModule_of_free, fun h ↦ ⟨h⟩⟩

variable (R S) in
/-- Definitional unfolding of `Ring.IsUSSemisimpleRing`. -/
theorem isUSSemisimpleRing_def :
    IsUSSemisimpleRing R S = (∀ (F : Type u) [AddCommGroup F] [Module R F] [Module.Free R F],
      Module.IsUSSemisimpleModule R S F) :=
  propext isUSSemisimpleRing_iff

/-- Every classically semisimple commutative ring (`IsSemisimpleRing R`) is `u`-`S`-semisimple. -/
theorem _root_.IsSemisimpleRing.isUSSemisimpleRing [IsSemisimpleRing R] :
    IsUSSemisimpleRing R S := ⟨fun _ _ _ _ ↦ IsSemisimpleModule.isUSSemisimpleModule⟩

/-- `R` is a `u`-`S`-semisimple ring iff every `R`-module in `Type u` is `u`-`S`-semisimple. -/
theorem isUSSemisimpleRing_iff_forall_isUSSemisimpleModule :
    IsUSSemisimpleRing R S ↔
      ∀ (M : Type u) [AddCommGroup M] [Module R M], Module.IsUSSemisimpleModule R S M := by
  refine ⟨fun h M _ _ ↦ ?_, fun h ↦ ⟨fun F _ _ _ ↦ h F⟩⟩
  have : Module.IsUSSemisimpleModule R S (M →₀ R) := h.isUSSemisimpleModule_of_free (M →₀ R)
  exact Module.IsUSSemisimpleModule.of_surjective (Finsupp.linearCombination R (id : M → M))
    fun m ↦ ⟨Finsupp.single m 1, by simp⟩

/-- `R` is a `u`-`S`-semisimple ring iff every `R`-module in `Type u` is `u`-`S`-injective. -/
theorem isUSSemisimpleRing_iff_forall_isUSInjective :
    IsUSSemisimpleRing R S ↔
      ∀ (M : Type u) [AddCommGroup M] [Module R M], Module.IsUSInjective R S M := by
  rw [isUSSemisimpleRing_iff_forall_isUSSemisimpleModule]
  refine ⟨fun h E _ _ ↦ Module.isUSInjective_iff_forall_isUSRelInjective.mpr fun M _ _ ↦
    Module.isUSRelInjective_iff_forall_submodule.mpr fun K ↦ ?_,
    fun h M _ _ ↦ Module.isUSSemisimpleModule_iff_forall_submodule.mpr fun K ↦ ?_⟩
  · obtain ⟨s, hs, p, hp⟩ := LinearMap.isUSSplit_iff.mp
      ((Module.isUSSemisimpleModule_iff_forall_submodule.mp (h M)) K)
    exact ⟨s, hs, fun f ↦ ⟨f ∘ₗ p, LinearMap.ext fun k ↦ by
      simpa using congrArg f (LinearMap.congr_fun hp k)⟩⟩
  · have : Module.IsUSInjective R S K := h K
    exact Module.IsUSInjective.isUSSplit_of_isUSMono K.isUSMono_subtype

/-- `R` is a `u`-`S`-semisimple ring iff every `R`-module in `Type u` is `u`-`S`-quasi-injective. -/
theorem isUSSemisimpleRing_iff_forall_isUSQuasiInjective :
    IsUSSemisimpleRing R S ↔
      ∀ (M : Type u) [AddCommGroup M] [Module R M], Module.IsUSQuasiInjective R S M := by
  refine ⟨fun h M _ _ ↦ ?_,
    fun h ↦ isUSSemisimpleRing_iff_forall_isUSSemisimpleModule.mpr fun M _ _ ↦
      Module.isUSSemisimpleModule_iff_forall_submodule.mpr fun K ↦ ?_⟩
  · have : Module.IsUSInjective R S M := (isUSSemisimpleRing_iff_forall_isUSInjective.mp h) M
    exact inferInstance
  · have hKM : Module.IsUSRelInjective R S M K :=
      (Module.isUSQuasiInjective_prod_iff.mp (h (K × M))).2.2.2
    obtain ⟨s, hs, hext⟩ := (Module.isUSRelInjective_iff_forall_submodule.mp hKM) K
    obtain ⟨g, hg⟩ := hext LinearMap.id
    exact LinearMap.isUSSplit_iff.mpr ⟨s, hs, g, hg⟩

variable (R S) in
/-- **Four-way characterization of `u`-`S`-semisimple rings** via free modules, all `R`-modules
being `u`-`S`-semisimple, all being `u`-`S`-injective, and all being `u`-`S`-quasi-injective. -/
theorem isUSSemisimpleRing_tfae :
    List.TFAE
      [IsUSSemisimpleRing R S,
        ∀ (M : Type u) [AddCommGroup M] [Module R M], Module.IsUSSemisimpleModule R S M,
        ∀ (M : Type u) [AddCommGroup M] [Module R M], Module.IsUSInjective R S M,
        ∀ (M : Type u) [AddCommGroup M] [Module R M], Module.IsUSQuasiInjective R S M] := by
  tfae_have 1 ↔ 2 := isUSSemisimpleRing_iff_forall_isUSSemisimpleModule
  tfae_have 1 ↔ 3 := isUSSemisimpleRing_iff_forall_isUSInjective
  tfae_have 1 ↔ 4 := isUSSemisimpleRing_iff_forall_isUSQuasiInjective; tfae_finish

end USSemisimpleRingCharacterizations
end Ring

/-! ### 4. Separating `ℤ`-Module Benchmarks -/

/-- The principal ideal `(2)` in `ℤ` is maximal. -/
theorem Ideal.isMaximal_span_two_int : (Ideal.span {(2 : ℤ)}).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible Int.prime_two.irreducible

attribute [instance] Ideal.isMaximal_span_two_int

namespace Module

/-- Over `ℤ` with `S = nonZeroDivisors ℤ`, `ℤ` is `u`-`S`-quasi-injective (whereas
`Module.not_isQuasiInjective_int_int` shows `ℤ` is not quasi-injective over `ℤ`). -/
theorem isUSQuasiInjective_int_nonZeroDivisors :
    IsUSQuasiInjective ℤ (nonZeroDivisors ℤ) ℤ := by
  refine isUSQuasiInjective_iff_forall_submodule.mpr fun K ↦ ?_
  by_cases hK : K = ⊥
  · subst hK
    refine ⟨1, Submonoid.one_mem _, fun f ↦ ⟨0, LinearMap.ext fun x ↦ ?_⟩⟩
    obtain rfl : x = 0 := Subtype.ext x.2; simp
  · obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal K).principal
    have hd0 : d ≠ 0 := by rintro rfl; rw [Submodule.span_zero_singleton] at hd; exact hK hd
    have hd_mem : d ∈ K := by rw [hd]; exact Submodule.mem_span_singleton_self d
    refine ⟨d, mem_nonZeroDivisors_of_ne_zero hd0, fun f ↦
      ⟨LinearMap.toSpanSingleton ℤ ℤ (f ⟨d, hd_mem⟩), LinearMap.ext fun x ↦ ?_⟩⟩
    have hx_mem : x.1 ∈ Submodule.span ℤ {d} := by rw [← hd]; exact x.2
    obtain ⟨m, hm⟩ := Submodule.mem_span_singleton.mp hx_mem
    have hx_eq : x = m • (⟨d, hd_mem⟩ : K) := Subtype.ext hm.symm
    have hx_val : x.1 = d * m := by rw [← hm, smul_eq_mul, mul_comm]
    rw [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.toSpanSingleton_apply, hx_val,
      mul_smul, ← f.map_smul, ← hx_eq]; rfl

/-- The simple `ℤ`-module `ZMod 2` is quasi-injective over `ℤ`. -/
theorem isQuasiInjective_int_zmod_two : IsQuasiInjective ℤ (ZMod 2) := by
  refine isQuasiInjective_iff.mpr fun K ↦ (LinearMap.isRelInjective_iff K.subtype _).mpr fun f ↦ ?_
  by_cases h1 : (1 : ZMod 2) ∈ K
  · refine ⟨f ∘ₗ LinearMap.id.codRestrict K fun x ↦ ?_, LinearMap.ext fun _ ↦ rfl⟩
    exact (show x = (x.val : ℤ) • (1 : ZMod 2) by simp) ▸ K.smul_mem (x.val : ℤ) h1
  · refine ⟨0, LinearMap.ext fun ⟨x, hx⟩ ↦ ?_⟩
    fin_cases x
    · exact (map_zero f).symm
    · exact (h1 hx).elim

/-- With respect to `S = (Ideal.span {(2 : ℤ)}).primeCompl`, `ZMod 2` is `u`-`S`-quasi-injective
over `ℤ`. -/
theorem isUSQuasiInjective_zmod_two_span_two :
    IsUSQuasiInjective ℤ (Ideal.span {(2 : ℤ)}).primeCompl (ZMod 2) :=
  let _ := isQuasiInjective_int_zmod_two; IsQuasiInjective.isUSQuasiInjective

/-- With respect to `S = (Ideal.span {(2 : ℤ)}).primeCompl`, `ZMod 2` is not `u`-`S`-injective
over `ℤ`, separating `Module.IsUSQuasiInjective` from `Module.IsUSInjective`. -/
theorem not_isUSInjective_zmod_two_span_two :
    ¬ IsUSInjective ℤ (Ideal.span {(2 : ℤ)}).primeCompl (ZMod 2) := fun h ↦ by
  obtain ⟨s, hs, hext⟩ := (isUSInjective_iff_forall_injective.mp h) (LinearMap.mulLeft ℤ (2 : ℤ))
    (mul_right_injective₀ (by decide : (2 : ℤ) ≠ 0))
  obtain ⟨β, hβ⟩ := hext (Int.castAddHom (ZMod 2)).toIntLinearMap
  have h1 := LinearMap.congr_fun hβ 1
  have h2 : ∀ y : ZMod 2, (2 : ℤ) • y = 0 := fun y ↦ by fin_cases y <;> decide
  have hlhs : (β ∘ₗ LinearMap.mulLeft ℤ (2 : ℤ)) 1 = 0 := by
    change β ((2 : ℤ) • (1 : ℤ)) = 0; rw [map_smul, h2 (β 1)]
  rw [hlhs, show (s • (Int.castAddHom (ZMod 2)).toIntLinearMap) 1 = (s : ZMod 2) by simp] at h1
  exact hs (Ideal.mem_span_singleton.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd s 2).mp h1.symm))

end Module
