module

public import PaperLib.RingTheory.Idempotents.CentralBoolean
public import PaperLib.RingTheory.NonUnitalSubring.CentrallySUnital
public import PaperLib.RingTheory.OreLocalization.UniformDimension
public import PaperLib.RingTheory.TwoSidedIdeal.Prime
public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.SimpleModule.Isotypic

import Mathlib.Tactic.NoncommRing

/-!
# Endomorphism Annihilators, Baer/Rickart Modules, and Prime Modules

This module develops endomorphism-ring annihilators and structural module classes governed by
idempotent and prime endomorphism conditions:

1. **Endomorphism annihilators**: `Module.endLeftAnnihilator` (the left ideal of `Module.End R M`
   annihilating a submodule `N : Submodule R M`, which is two-sided whenever `N` is fully
   invariant) and `Module.subRightAnnihilator` (the submodule of `M` annihilated by a subset of
   `Module.End R M`, which is fully invariant for any two-sided ideal of `Module.End R M`).
2. **Baer, quasi-Baer, principally quasi-Baer, Rickart, retractable, and semi-projective modules**:
   `Module.IsBaer`, `Module.IsQuasiBaer`, `Module.IsPrincipallyQuasiBaer`, `Module.IsRickart`,
   `Module.IsRetractable`, `Module.IsSemiProjective`, the hierarchy
   `Module.IsBaer → Module.IsQuasiBaer → Module.IsPrincipallyQuasiBaer`, Haghany–Vedadi's
   finite right uniform dimension theorem (`Module.IsSemiProjective.hasFiniteGoldieDim_end`), and
   Dana–Moussavi's ACC characterization of quasi-Baer modules
   (`Module.IsQuasiBaer.of_isRightSUnital_endLeftAnnihilator_of_wellFoundedGT`).
3. **Reduced, rigid, symmetric, and semicommutative endomorphisms**: `Module.IsReducedEndo`,
   `Module.IsRigidEndo`, `Module.IsSymmetricEndo`, `Module.IsSemicommutativeEndo`, their
   unconditional implications into `Ring.IsIdempotentCentral (Module.End R M)`, and
   Agayev–Halıcıoğlu–Harmancı's 5-way equivalence `Module.IsRickart.endomorphism_tfae` for
   Rickart modules.
4. **Prime and semiprime submodules and modules**: `Module.IsPrimeSubmodule`,
   `Module.IsSemiprimeSubmodule`, `Module.IsPrimeModule`, `Module.IsSemiprimeModule`, and
   Sanh–Vu–Ahmed–Asawasamrit–Thao's theorem `Module.IsSemiprimeModule.toIsSemiprimeRing_end` that
   the endomorphism ring of a semiprime module is semiprime.

## Main declarations

* `Module.endLeftAnnihilator`, `Module.subRightAnnihilator`, `Module.fullyInvariantSpan`.
* `Module.IsBaer`, `Module.IsQuasiBaer`, `Module.IsPrincipallyQuasiBaer`, `Module.IsRickart`,
  `Module.IsRetractable`, `Module.IsSemiProjective`, `Module.IsBaer.toIsQuasiBaer`,
  `Module.IsQuasiBaer.toIsPrincipallyQuasiBaer`, `Module.IsBaer.toIsPrincipallyQuasiBaer`,
  `Module.isPrincipallyQuasiBaer_self_iff`.
* `Module.IsSemiProjective.hasFiniteGoldieDim_end`,
  `Module.IsQuasiBaer.of_isRightSUnital_endLeftAnnihilator_of_wellFoundedGT`.
* `Module.IsReducedEndo`, `Module.IsRigidEndo`, `Module.IsSymmetricEndo`,
  `Module.IsSemicommutativeEndo`, `Module.IsRickart.endomorphism_tfae`.
* `Module.IsPrimeSubmodule`, `Module.IsSemiprimeSubmodule`, `Module.IsPrimeModule`,
  `Module.IsSemiprimeModule`, `Module.IsSemiprimeModule.toIsSemiprimeRing_end`.
-/

@[expose] public section

namespace Module

section Annihilators

variable {R : Type*} {M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- The left annihilator in `Module.End R M` of a submodule `N : Submodule R M`, forming a left
ideal of `Module.End R M`. -/
def endLeftAnnihilator (N : Submodule R M) : Ideal (Module.End R M) where
  carrier := {f : Module.End R M | ∀ n ∈ N, f n = 0}
  add_mem' hf hg n hn := by simp [hf n hn, hg n hn]
  zero_mem' _ _ := rfl
  smul_mem' g f hf n hn := by
    change (g * f) n = 0
    simp [hf n hn]

/-- Membership characterization for `Module.endLeftAnnihilator`. -/
@[simp, grind =]
theorem mem_endLeftAnnihilator {N : Submodule R M} {f : Module.End R M} :
    f ∈ endLeftAnnihilator N ↔ ∀ n ∈ N, f n = 0 :=
  Iff.rfl

/-- The left annihilator of `⊥` is `⊤`. -/
@[simp]
theorem endLeftAnnihilator_bot : endLeftAnnihilator (⊥ : Submodule R M) = ⊤ := by
  ext f
  simp

/-- The left annihilator of `⊤` is `⊥`. -/
@[simp]
theorem endLeftAnnihilator_top : endLeftAnnihilator (⊤ : Submodule R M) = ⊥ := by
  ext f
  simp only [mem_endLeftAnnihilator, Submodule.mem_top, forall_true_left, Submodule.mem_bot]
  exact ⟨fun h ↦ LinearMap.ext h, fun h n ↦ h ▸ rfl⟩

/-- If `N` is a fully invariant submodule of `M`, then `endLeftAnnihilator N` is closed under right
multiplication in `Module.End R M`. -/
theorem endLeftAnnihilator_mul_mem_right_of_isFullyInvariant {N : Submodule R M}
    (hN : N.IsFullyInvariant) {f : Module.End R M} (hf : f ∈ endLeftAnnihilator N)
    (g : Module.End R M) : f * g ∈ endLeftAnnihilator N := by
  intro n hn
  exact hf (g n) (hN g hn)

/-- The right annihilator in `M` of a subset `I : Set (Module.End R M)`, forming an `R`-submodule
of `M`. -/
def subRightAnnihilator (I : Set (Module.End R M)) : Submodule R M where
  carrier := {m : M | ∀ f ∈ I, f m = 0}
  add_mem' hm₁ hm₂ f hf := by simp [hm₁ f hf, hm₂ f hf]
  zero_mem' f _ := map_zero f
  smul_mem' r _ hm f hf := by simp [hm f hf]

/-- Membership characterization for `Module.subRightAnnihilator`. -/
@[simp, grind =]
theorem mem_subRightAnnihilator {I : Set (Module.End R M)} {m : M} :
    m ∈ subRightAnnihilator I ↔ ∀ f ∈ I, f m = 0 :=
  Iff.rfl

/-- The right annihilator in `M` of a two-sided ideal `T` of `Module.End R M` is a fully invariant
submodule of `M`. -/
theorem subRightAnnihilator_isFullyInvariant_of_twoSided (T : TwoSidedIdeal (Module.End R M)) :
    (subRightAnnihilator (T : Set (Module.End R M))).IsFullyInvariant := by
  intro g m hm f hf
  change (f * g) m = 0
  exact hm (f * g) (TwoSidedIdeal.mul_mem_right T f g hf)

/-- The principal fully invariant submodule of `M` generated by `m : M`: the smallest fully
invariant `R`-submodule of `M` containing `m`, explicitly given by the `R`-linear span of
`{φ m | φ : Module.End R M}`. -/
def fullyInvariantSpan (R : Type*) {M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (m : M) : Submodule R M :=
  Submodule.span R (Set.range fun φ : Module.End R M ↦ φ m)

/-- Every element `m : M` belongs to `Module.fullyInvariantSpan R m`. -/
theorem mem_fullyInvariantSpan_self (m : M) : m ∈ fullyInvariantSpan R m :=
  Submodule.subset_span ⟨1, rfl⟩

/-- Every endomorphic image `φ m` belongs to `Module.fullyInvariantSpan R m`. -/
theorem apply_mem_fullyInvariantSpan (φ : Module.End R M) (m : M) :
    φ m ∈ fullyInvariantSpan R m :=
  Submodule.subset_span ⟨φ, rfl⟩

/-- `Module.fullyInvariantSpan R m` is a fully invariant submodule of `M`. -/
theorem isFullyInvariant_fullyInvariantSpan (m : M) :
    (fullyInvariantSpan R m).IsFullyInvariant := by
  intro ψ x hx
  have hle : fullyInvariantSpan R m ≤ (fullyInvariantSpan R m).comap ψ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨φ, rfl⟩
    exact Submodule.subset_span ⟨ψ * φ, rfl⟩
  exact hle hx

/-- `Module.fullyInvariantSpan R m` is the least fully invariant submodule of `M` containing
`m`. -/
theorem fullyInvariantSpan_le_iff {N : Submodule R M} (hN : N.IsFullyInvariant) {m : M} :
    fullyInvariantSpan R m ≤ N ↔ m ∈ N := by
  refine ⟨fun h ↦ h (mem_fullyInvariantSpan_self m), fun hm ↦ Submodule.span_le.mpr ?_⟩
  rintro _ ⟨φ, rfl⟩
  exact hN φ hm

/-- Membership characterization for the left annihilator of a principal fully invariant
submodule. -/
theorem mem_endLeftAnnihilator_fullyInvariantSpan {f : Module.End R M} {m : M} :
    f ∈ endLeftAnnihilator (fullyInvariantSpan R m) ↔ ∀ φ : Module.End R M, f (φ m) = 0 := by
  refine ⟨fun hf φ ↦ hf (φ m) (apply_mem_fullyInvariantSpan φ m), fun hf x hx ↦ ?_⟩
  have hle : fullyInvariantSpan R m ≤ LinearMap.ker f := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨φ, rfl⟩
    exact hf φ
  exact hle hx

end Annihilators

section BaerRickartClasses

variable (R : Type*) (M : Type*) [Ring R] [AddCommGroup M] [Module R M]

/-- An `R`-module `M` is *Baer* (Rizvi–Roman) if for every submodule `N` of `M`, the left
annihilator `Module.endLeftAnnihilator N` is generated as a left ideal of `Module.End R M` by an
idempotent endomorphism. -/
class IsBaer : Prop where
  /-- Every submodule has left annihilator generated by an idempotent endomorphism. -/
  exists_idempotent_endLeftAnnihilator :
    ∀ N : Submodule R M, ∃ e : Module.End R M, IsIdempotentElem e ∧
      endLeftAnnihilator N = Ideal.span {e}

/-- An `R`-module `M` is *quasi-Baer* (Rizvi–Roman) if for every fully invariant submodule `N` of
`M`, `Module.endLeftAnnihilator N` is generated as a left ideal of `Module.End R M` by an
idempotent endomorphism. -/
class IsQuasiBaer : Prop where
  /-- Every fully invariant submodule has left annihilator generated by an idempotent. -/
  exists_idempotent_endLeftAnnihilator_of_isFullyInvariant :
    ∀ N : Submodule R M, N.IsFullyInvariant →
      ∃ e : Module.End R M, IsIdempotentElem e ∧ endLeftAnnihilator N = Ideal.span {e}

/-- An `R`-module `M` is *principally quasi-Baer* (Birkenmeier–Kim–Park / Rizvi–Roman) if for
every `m : M`, `Module.endLeftAnnihilator (Module.fullyInvariantSpan R m)` — the left annihilator
of the principal fully invariant submodule generated by `m` — is generated as a left ideal of
`Module.End R M` by an idempotent endomorphism. -/
class IsPrincipallyQuasiBaer : Prop where
  /-- Every principal fully invariant submodule has left annihilator generated by an idempotent. -/
  exists_idempotent_endLeftAnnihilator_fullyInvariantSpan :
    ∀ m : M, ∃ e : Module.End R M, IsIdempotentElem e ∧
      endLeftAnnihilator (fullyInvariantSpan R m) = Ideal.span {e}

/-- An `R`-module `M` is *Rickart* (Lee–Rizvi–Roman) if for every endomorphism `φ : Module.End R M`,
`LinearMap.ker φ` is a direct summand of `M`, equivalently `LinearMap.ker φ = LinearMap.range e`
for an idempotent endomorphism `e : Module.End R M`. -/
class IsRickart : Prop where
  /-- The kernel of every endomorphism is the image of an idempotent endomorphism. -/
  exists_idempotent_ker_eq_range :
    ∀ φ : Module.End R M, ∃ e : Module.End R M, IsIdempotentElem e ∧
      LinearMap.ker φ = LinearMap.range e

/-- An `R`-module `M` is *retractable* if every nonzero submodule `N` of `M` contains the image of
a nonzero endomorphism `ψ : Module.End R M`. -/
class IsRetractable : Prop where
  /-- Every nonzero submodule contains the range of a nonzero endomorphism. -/
  exists_ne_zero_range_le :
    ∀ N : Submodule R M, N ≠ ⊥ → ∃ ψ : Module.End R M, ψ ≠ 0 ∧ LinearMap.range ψ ≤ N

/-- An `R`-module `M` is *semi-projective* (Haghany–Vedadi) if every endomorphism whose image lies
in the sum of the images of a finite family of endomorphisms belongs to the right ideal of
`Module.End R M` generated by that finite family (`T = Hom_R(M, T M)` for finitely generated
right ideals `T`). -/
class IsSemiProjective : Prop where
  /-- Any endomorphism factoring through the sum of ranges of a finite set lies in its right
  ideal span. -/
  mem_rightSpan_of_range_le_iSup :
    ∀ (s : Finset (Module.End R M)) (φ : Module.End R M),
      LinearMap.range φ ≤ ⨆ ψ ∈ s, LinearMap.range ψ →
      φ ∈ Submodule.span (Module.End R M)ᵐᵒᵖ (s : Set (Module.End R M))

/-- Definitional expansion of `Module.IsBaer`. -/
theorem isBaer_def :
    IsBaer R M = (∀ N : Submodule R M, ∃ e : Module.End R M, IsIdempotentElem e ∧
      endLeftAnnihilator N = Ideal.span {e}) := by
  ext
  exact ⟨fun h ↦ h.exists_idempotent_endLeftAnnihilator, fun h ↦ ⟨h⟩⟩

/-- Logical characterization of `Module.IsBaer`. -/
@[simp, grind =]
theorem isBaer_iff :
    IsBaer R M ↔ ∀ N : Submodule R M, ∃ e : Module.End R M, IsIdempotentElem e ∧
      endLeftAnnihilator N = Ideal.span {e} :=
  ⟨fun h ↦ h.exists_idempotent_endLeftAnnihilator, fun h ↦ ⟨h⟩⟩

/-- Definitional expansion of `Module.IsQuasiBaer`. -/
theorem isQuasiBaer_def :
    IsQuasiBaer R M = (∀ N : Submodule R M, N.IsFullyInvariant →
      ∃ e : Module.End R M, IsIdempotentElem e ∧ endLeftAnnihilator N = Ideal.span {e}) := by
  ext
  exact ⟨fun h ↦ h.exists_idempotent_endLeftAnnihilator_of_isFullyInvariant, fun h ↦ ⟨h⟩⟩

/-- Logical characterization of `Module.IsQuasiBaer`. -/
@[simp, grind =]
theorem isQuasiBaer_iff :
    IsQuasiBaer R M ↔ ∀ N : Submodule R M, N.IsFullyInvariant →
      ∃ e : Module.End R M, IsIdempotentElem e ∧ endLeftAnnihilator N = Ideal.span {e} :=
  ⟨fun h ↦ h.exists_idempotent_endLeftAnnihilator_of_isFullyInvariant, fun h ↦ ⟨h⟩⟩

/-- Definitional expansion of `Module.IsPrincipallyQuasiBaer`. -/
theorem isPrincipallyQuasiBaer_def :
    IsPrincipallyQuasiBaer R M = (∀ m : M, ∃ e : Module.End R M, IsIdempotentElem e ∧
      endLeftAnnihilator (fullyInvariantSpan R m) = Ideal.span {e}) := by
  ext
  exact ⟨fun h ↦ h.exists_idempotent_endLeftAnnihilator_fullyInvariantSpan, fun h ↦ ⟨h⟩⟩

/-- Logical characterization of `Module.IsPrincipallyQuasiBaer`. -/
@[simp, grind =]
theorem isPrincipallyQuasiBaer_iff :
    IsPrincipallyQuasiBaer R M ↔ ∀ m : M, ∃ e : Module.End R M, IsIdempotentElem e ∧
      endLeftAnnihilator (fullyInvariantSpan R m) = Ideal.span {e} :=
  ⟨fun h ↦ h.exists_idempotent_endLeftAnnihilator_fullyInvariantSpan, fun h ↦ ⟨h⟩⟩

/-- Definitional expansion of `Module.IsRickart`. -/
theorem isRickart_def :
    IsRickart R M = (∀ φ : Module.End R M, ∃ e : Module.End R M, IsIdempotentElem e ∧
      LinearMap.ker φ = LinearMap.range e) := by
  ext
  exact ⟨fun h ↦ h.exists_idempotent_ker_eq_range, fun h ↦ ⟨h⟩⟩

/-- Logical characterization of `Module.IsRickart`. -/
@[simp, grind =]
theorem isRickart_iff :
    IsRickart R M ↔ ∀ φ : Module.End R M, ∃ e : Module.End R M, IsIdempotentElem e ∧
      LinearMap.ker φ = LinearMap.range e :=
  ⟨fun h ↦ h.exists_idempotent_ker_eq_range, fun h ↦ ⟨h⟩⟩

/-- Definitional expansion of `Module.IsRetractable`. -/
theorem isRetractable_def :
    IsRetractable R M =
      (∀ N : Submodule R M, N ≠ ⊥ → ∃ ψ : Module.End R M, ψ ≠ 0 ∧ LinearMap.range ψ ≤ N) := by
  ext
  exact ⟨fun h ↦ h.exists_ne_zero_range_le, fun h ↦ ⟨h⟩⟩

/-- Logical characterization of `Module.IsRetractable`. -/
@[simp, grind =]
theorem isRetractable_iff :
    IsRetractable R M ↔
      ∀ N : Submodule R M, N ≠ ⊥ → ∃ ψ : Module.End R M, ψ ≠ 0 ∧ LinearMap.range ψ ≤ N :=
  ⟨fun h ↦ h.exists_ne_zero_range_le, fun h ↦ ⟨h⟩⟩

/-- Definitional expansion of `Module.IsSemiProjective`. -/
theorem isSemiProjective_def :
    IsSemiProjective R M =
      (∀ (s : Finset (Module.End R M)) (φ : Module.End R M),
        LinearMap.range φ ≤ ⨆ ψ ∈ s, LinearMap.range ψ →
        φ ∈ Submodule.span (Module.End R M)ᵐᵒᵖ (s : Set (Module.End R M))) := by
  ext
  exact ⟨fun h ↦ h.mem_rightSpan_of_range_le_iSup, fun h ↦ ⟨h⟩⟩

/-- Logical characterization of `Module.IsSemiProjective`. -/
@[simp, grind =]
theorem isSemiProjective_iff :
    IsSemiProjective R M ↔
      ∀ (s : Finset (Module.End R M)) (φ : Module.End R M),
        LinearMap.range φ ≤ ⨆ ψ ∈ s, LinearMap.range ψ →
        φ ∈ Submodule.span (Module.End R M)ᵐᵒᵖ (s : Set (Module.End R M)) :=
  ⟨fun h ↦ h.mem_rightSpan_of_range_le_iSup, fun h ↦ ⟨h⟩⟩

end BaerRickartClasses

section BaerHierarchyAndGoldie

variable {R : Type*} {M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Every Baer module is quasi-Baer. -/
instance IsBaer.toIsQuasiBaer [hB : IsBaer R M] : IsQuasiBaer R M where
  exists_idempotent_endLeftAnnihilator_of_isFullyInvariant N _ :=
    hB.exists_idempotent_endLeftAnnihilator N

/-- Every quasi-Baer module is principally quasi-Baer. -/
instance IsQuasiBaer.toIsPrincipallyQuasiBaer [hQB : IsQuasiBaer R M] :
    IsPrincipallyQuasiBaer R M where
  exists_idempotent_endLeftAnnihilator_fullyInvariantSpan m :=
    hQB.exists_idempotent_endLeftAnnihilator_of_isFullyInvariant
      (fullyInvariantSpan R m) (isFullyInvariant_fullyInvariantSpan m)

/-- Every Baer module is principally quasi-Baer. -/
instance IsBaer.toIsPrincipallyQuasiBaer [hB : IsBaer R M] :
    IsPrincipallyQuasiBaer R M :=
  hB.toIsQuasiBaer.toIsPrincipallyQuasiBaer

/-- A ring `R` is principally quasi-Baer as a left `R`-module if and only if `R` is a right
principally quasi-Baer ring: for every `a : R`, the right annihilator of the principal two-sided
ideal `R a R` is generated as a right ideal by an idempotent `e : R`. -/
theorem isPrincipallyQuasiBaer_self_iff :
    IsPrincipallyQuasiBaer R R ↔
      ∀ a : R, ∃ e : R, IsIdempotentElem e ∧
        ∀ x : R, (∀ b : R, a * b * x = 0) ↔ ∃ r : R, x = e * r := by
  have end_apply (f : Module.End R R) (x : R) : f x = x * f 1 := by
    simpa [smul_eq_mul, mul_one] using f.map_smul x (1 : R)
  refine ⟨fun h a ↦ ?_, fun h ↦ ⟨fun a ↦ ?_⟩⟩
  · obtain ⟨e, he, hspan⟩ := h.exists_idempotent_endLeftAnnihilator_fullyInvariantSpan a
    refine ⟨e 1, ?_, fun x ↦ ?_⟩
    · change e 1 * e 1 = e 1
      have h1 : (e * e) 1 = e 1 := LinearMap.congr_fun he.eq 1
      simpa [mul_apply_eq_comp, end_apply e (e 1)] using h1
    · let fx : Module.End R R := LinearMap.mulRight R x
      have hmem : fx ∈ endLeftAnnihilator (fullyInvariantSpan R a) ↔ fx ∈ Ideal.span {e} := by
        rw [hspan]
      rw [mem_endLeftAnnihilator_fullyInvariantSpan, Ideal.mem_span_singleton'] at hmem
      constructor
      · intro hax
        obtain ⟨ψ, hψ⟩ := hmem.mp fun φ ↦ by
          change φ a * x = 0
          rw [end_apply φ a]
          exact hax (φ 1)
        refine ⟨ψ 1, ?_⟩
        have h1 : (ψ * e) 1 = fx 1 := LinearMap.congr_fun hψ 1
        simpa [fx, mul_apply_eq_comp, end_apply ψ (e 1)] using h1.symm
      · rintro ⟨r, rfl⟩ b
        have hfx : ∃ ψ : Module.End R R, ψ * e = fx := by
          refine ⟨LinearMap.mulRight R r, LinearMap.ext fun y ↦ ?_⟩
          simp [fx, end_apply e y, mul_assoc]
        have h1 := hmem.mpr hfx (LinearMap.mulRight R b)
        simpa [fx, mul_assoc] using h1
  · obtain ⟨e, he, hiff⟩ := h a
    let E : Module.End R R := LinearMap.mulRight R e
    refine ⟨E, ?_, ?_⟩
    · change E * E = E
      ext
      simp [E, he.eq]
    · ext f
      rw [mem_endLeftAnnihilator_fullyInvariantSpan, Ideal.mem_span_singleton']
      constructor
      · intro hf
        have hax : ∀ b : R, a * b * f 1 = 0 := fun b ↦ by
          have h1 := hf (LinearMap.mulRight R b)
          simpa [end_apply f (a * b)] using h1
        obtain ⟨r, hr⟩ := (hiff (f 1)).mp hax
        refine ⟨LinearMap.mulRight R r, LinearMap.ext fun x ↦ ?_⟩
        simp [E, mul_assoc, ← hr, end_apply f x]
      · rintro ⟨ψ, rfl⟩ φ
        have hmul : (ψ * E) 1 = e * ψ 1 := by
          simp [E, end_apply ψ e]
        have hax : ∀ b : R, a * b * (ψ * E) 1 = 0 := (hiff ((ψ * E) 1)).mpr ⟨ψ 1, hmul⟩
        rw [end_apply (ψ * E) (φ a), end_apply φ a]
        exact hax (φ 1)

/-- **Haghany–Vedadi finite uniform dimension theorem**: the endomorphism ring `Module.End R M` of a
semi-projective retractable module `M` with finite uniform dimension has finite right uniform
dimension. -/
theorem IsSemiProjective.hasFiniteGoldieDim_end
    [hSP : IsSemiProjective R M] [hRet : IsRetractable R M] (hdim : HasFiniteGoldieDim R M) :
    HasFiniteGoldieDim (Module.End R M)ᵐᵒᵖ (Module.End R M) := by
  classical
  refine ⟨fun ⟨I, hIne, hIindep⟩ ↦ ?_⟩
  have hex : ∀ n : ℕ, ∃ φ ∈ I n, φ ≠ 0 := by
    intro n
    by_contra! hall0
    apply hIne n
    ext φ
    simp only [Submodule.mem_bot]
    exact ⟨fun hφ ↦ hall0 φ hφ, fun h ↦ h ▸ (I n).zero_mem⟩
  choose φ hφI hφ0 using hex
  let N : ℕ → Submodule R M := fun n ↦ LinearMap.range (φ n)
  have hNne : ∀ n : ℕ, N n ≠ ⊥ := by
    intro n hbot
    apply hφ0 n
    ext m
    have hmem : φ n m ∈ N n := ⟨m, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact hmem
  have hNindep : iSupIndep N := by
    rw [iSupIndep_def]
    intro i
    rw [disjoint_iff]
    by_contra hdisj
    have hex_y : ∃ y ∈ N i ⊓ ⨆ (j : ℕ) (_ : j ≠ i), N j, y ≠ 0 := by
      by_contra! hall0
      apply hdisj
      ext x
      simp only [Submodule.mem_bot]
      exact ⟨fun hx ↦ hall0 x hx, fun h ↦ h ▸ Submodule.zero_mem _⟩
    obtain ⟨y, ⟨hyi, hysup⟩, hy0⟩ := hex_y
    change y ∈ ⨆ (j : ℕ) (_ : j ≠ i), N j at hysup
    rw [Submodule.mem_iSup_iff_exists_finset] at hysup
    obtain ⟨s, hys⟩ := hysup
    have hspan_ne : Submodule.span R ({y} : Set M) ≠ ⊥ := by
      intro hbot
      apply hy0
      have hmem : y ∈ Submodule.span R ({y} : Set M) := Submodule.subset_span (Set.mem_singleton y)
      rw [hbot, Submodule.mem_bot] at hmem
      exact hmem
    obtain ⟨ψ, hψ0, hψ_le⟩ := hRet.exists_ne_zero_range_le (Submodule.span R {y}) hspan_ne
    have hψ_le_i : LinearMap.range ψ ≤ LinearMap.range (φ i) :=
      le_trans hψ_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hyi))
    have hψ_in_Ii : ψ ∈ I i := by
      have hspan := hSP.mem_rightSpan_of_range_le_iSup {φ i} ψ (by simpa using hψ_le_i)
      rw [Finset.coe_singleton, Submodule.mem_span_singleton] at hspan
      obtain ⟨r, rfl⟩ := hspan
      exact (I i).smul_mem r (hφI i)
    let s' : Finset ℕ := s.filter (· ≠ i)
    have hys' : y ∈ ⨆ j ∈ s', LinearMap.range (φ j) := by
      have hle : (⨆ (j : ℕ) (_ : j ∈ s) (_ : j ≠ i), N j) ≤
          ⨆ j ∈ s', LinearMap.range (φ j) :=
        iSup₂_le fun j hjs ↦ iSup_le fun hji ↦
          le_iSup₂ (f := fun (j : ℕ) (_ : j ∈ s') ↦ LinearMap.range (φ j))
            j (Finset.mem_filter.mpr ⟨hjs, hji⟩)
      exact hle hys
    have hψ_s : LinearMap.range ψ ≤ ⨆ j ∈ s', LinearMap.range (φ j) :=
      le_trans hψ_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hys'))
    have hspan := hSP.mem_rightSpan_of_range_le_iSup (s'.image φ) ψ (by
      refine le_trans hψ_s (iSup₂_le fun j hjs ↦ ?_)
      exact le_iSup₂ (f := fun (χ : Module.End R M) (_ : χ ∈ s'.image φ) ↦ LinearMap.range χ)
        (φ j) (Finset.mem_image_of_mem φ hjs))
    have hspan_le : Submodule.span (Module.End R M)ᵐᵒᵖ ((s'.image φ : Finset _) : Set _) ≤
        ⨆ (j : ℕ) (_ : j ≠ i), I j := by
      rw [Submodule.span_le]
      intro χ hχ
      rw [Finset.mem_coe, Finset.mem_image] at hχ
      obtain ⟨j, hjs, rfl⟩ := hχ
      exact le_iSup₂ (f := fun (j : ℕ) (_ : j ≠ i) ↦ I j)
        j (Finset.mem_filter.mp hjs).2 (hφI j)
    have hψ_in_other : ψ ∈ ⨆ (j : ℕ) (_ : j ≠ i), I j := hspan_le hspan
    have hbot : ψ ∈ I i ⊓ ⨆ (j : ℕ) (_ : j ≠ i), I j := ⟨hψ_in_Ii, hψ_in_other⟩
    rw [((iSupIndep_def.mp hIindep) i).eq_bot, Submodule.mem_bot] at hbot
    exact hψ0 hbot
  exact hdim.not_exists_nat_indep ⟨N, hNne, hNindep⟩

/-- **Dana–Moussavi ACC quasi-Baer criterion**: if `Module.End R M` satisfies the ascending chain
condition on principal left ideals (`WellFoundedGT` on principal left ideals) and the left
annihilator of every fully invariant submodule of `M` is right $s$-unital, then `M` is a
quasi-Baer module. -/
theorem IsQuasiBaer.of_isRightSUnital_endLeftAnnihilator_of_wellFoundedGT
    (hwf : WellFoundedGT {I : Ideal (Module.End R M) // ∃ φ : Module.End R M, I = Ideal.span {φ}})
    (hsunital : ∀ N : Submodule R M, N.IsFullyInvariant →
      (endLeftAnnihilator N).IsRightSUnital) :
    IsQuasiBaer R M := by
  classical
  refine ⟨fun N hN ↦ ?_⟩
  let L : Ideal (Module.End R M) := endLeftAnnihilator N
  have hL : L.IsRightSUnital := hsunital N hN
  let P := {I : Ideal (Module.End R M) // ∃ φ : Module.End R M, I = Ideal.span {φ}}
  let S : Set P := {p : P | ∃ e ∈ L, p.1 = Ideal.span {e}}
  have hSne : S.Nonempty := ⟨⟨Ideal.span {(0 : Module.End R M)}, ⟨0, rfl⟩⟩, 0, L.zero_mem, rfl⟩
  obtain ⟨m, ⟨e, heL, hm_eq⟩, hmax⟩ := hwf.has_min S hSne
  obtain ⟨z, hzL, hez⟩ := hL e heL
  have he_le_z : Ideal.span {e} ≤ Ideal.span {z} := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton']
    exact ⟨e, hez⟩
  let pz : P := ⟨Ideal.span {z}, ⟨z, rfl⟩⟩
  have hpzS : pz ∈ S := ⟨z, hzL, rfl⟩
  have hz_eq_e : Ideal.span {z} = Ideal.span {e} := by
    by_contra hne
    have hlt : m < pz := lt_of_le_of_ne (show m.1 ≤ pz.1 by rw [hm_eq]; exact he_le_z)
      (fun h ↦ hne ((congrArg Subtype.val h).symm.trans hm_eq))
    exact hmax pz hpzS hlt
  have hz_in_e : z ∈ Ideal.span {e} := by
    rw [← hz_eq_e]
    exact Ideal.subset_span (Set.mem_singleton z)
  rw [Ideal.mem_span_singleton'] at hz_in_e
  obtain ⟨s, hse⟩ := hz_in_e
  have hz_idem : IsIdempotentElem z := by
    calc
      z * z = (s * e) * z := by rw [← hse]
      _ = s * (e * z) := mul_assoc s e z
      _ = s * e := by rw [hez]
      _ = z := hse
  refine ⟨z, hz_idem, le_antisymm ?_ ?_⟩
  · intro φ hφL
    obtain ⟨w, hwL, huw⟩ := hL (φ - φ * z) (L.sub_mem hφL (L.mul_mem_left φ hzL))
    let v : Module.End R M := z + w - z * w
    have hvL : v ∈ L := L.sub_mem (L.add_mem hzL hwL) (L.mul_mem_left z hwL)
    have hev : e * v = e := by
      dsimp [v]
      rw [mul_sub, mul_add, ← mul_assoc, hez, add_sub_cancel_right]
    have hφv : φ * v = φ := by
      calc
        φ * (z + w - z * w) = φ * z + (φ - φ * z) * w := by noncomm_ring
        _ = φ * z + (φ - φ * z) := by rw [huw]
        _ = φ := add_sub_cancel (φ * z) φ
    have he_le_v : Ideal.span {e} ≤ Ideal.span {v} := by
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton']
      exact ⟨e, hev⟩
    let pv : P := ⟨Ideal.span {v}, ⟨v, rfl⟩⟩
    have hpvS : pv ∈ S := ⟨v, hvL, rfl⟩
    have hv_eq_e : Ideal.span {v} = Ideal.span {e} := by
      by_contra hne
      have hlt : m < pv := lt_of_le_of_ne (show m.1 ≤ pv.1 by rw [hm_eq]; exact he_le_v)
        (fun h ↦ hne ((congrArg Subtype.val h).symm.trans hm_eq))
      exact hmax pv hpvS hlt
    have hφ_in_v : φ ∈ Ideal.span {v} := by
      rw [Ideal.mem_span_singleton']
      exact ⟨φ, hφv⟩
    rwa [hv_eq_e, ← hz_eq_e] at hφ_in_v
  · rw [Ideal.span_singleton_le_iff_mem]
    exact hzL

end BaerHierarchyAndGoldie

section EndomorphismCommutativity

variable (R : Type*) (M : Type*) [Ring R] [AddCommGroup M] [Module R M]

/-- An `R`-module `M` is *reduced* (Agayev–Halıcıoğlu–Harmancı) if `φ (φ m) = 0` implies
`φ (ψ m) = 0` for all `φ, ψ : Module.End R M` and `m : M`. -/
def IsReducedEndo : Prop :=
  ∀ (φ : Module.End R M) (m : M), φ (φ m) = 0 → ∀ ψ : Module.End R M, φ (ψ m) = 0

/-- An `R`-module `M` is *rigid* (Agayev–Halıcıoğlu–Harmancı) if `ψ (ψ m) = 0` implies `ψ m = 0`
for all `ψ : Module.End R M` and `m : M`. -/
def IsRigidEndo : Prop :=
  ∀ (ψ : Module.End R M) (m : M), ψ (ψ m) = 0 → ψ m = 0

/-- An `R`-module `M` is *symmetric* (Agayev–Halıcıoğlu–Harmancı) if `φ (ψ m) = 0` implies
`ψ (φ m) = 0` for all `φ, ψ : Module.End R M` and `m : M`. -/
def IsSymmetricEndo : Prop :=
  ∀ (φ ψ : Module.End R M) (m : M), φ (ψ m) = 0 → ψ (φ m) = 0

/-- An `R`-module `M` is *semicommutative* (Agayev–Özen–Harmancı) if `ψ m = 0` implies
`ψ (φ m) = 0` for all `φ, ψ : Module.End R M` and `m : M`. -/
def IsSemicommutativeEndo : Prop :=
  ∀ (ψ : Module.End R M) (m : M), ψ m = 0 → ∀ φ : Module.End R M, ψ (φ m) = 0

/-- Definitional expansion of `Module.IsReducedEndo`. -/
theorem isReducedEndo_def :
    IsReducedEndo R M =
      (∀ (φ : Module.End R M) (m : M), φ (φ m) = 0 → ∀ ψ : Module.End R M, φ (ψ m) = 0) :=
  rfl

/-- Logical characterization of `Module.IsReducedEndo`. -/
@[simp, grind =]
theorem isReducedEndo_iff :
    IsReducedEndo R M ↔
      ∀ (φ : Module.End R M) (m : M), φ (φ m) = 0 → ∀ ψ : Module.End R M, φ (ψ m) = 0 :=
  Iff.rfl

/-- Definitional expansion of `Module.IsRigidEndo`. -/
theorem isRigidEndo_def :
    IsRigidEndo R M = (∀ (ψ : Module.End R M) (m : M), ψ (ψ m) = 0 → ψ m = 0) :=
  rfl

/-- Logical characterization of `Module.IsRigidEndo`. -/
@[simp, grind =]
theorem isRigidEndo_iff :
    IsRigidEndo R M ↔ ∀ (ψ : Module.End R M) (m : M), ψ (ψ m) = 0 → ψ m = 0 :=
  Iff.rfl

/-- Definitional expansion of `Module.IsSymmetricEndo`. -/
theorem isSymmetricEndo_def :
    IsSymmetricEndo R M =
      (∀ (φ ψ : Module.End R M) (m : M), φ (ψ m) = 0 → ψ (φ m) = 0) :=
  rfl

/-- Logical characterization of `Module.IsSymmetricEndo`. -/
@[simp, grind =]
theorem isSymmetricEndo_iff :
    IsSymmetricEndo R M ↔ ∀ (φ ψ : Module.End R M) (m : M), φ (ψ m) = 0 → ψ (φ m) = 0 :=
  Iff.rfl

/-- Definitional expansion of `Module.IsSemicommutativeEndo`. -/
theorem isSemicommutativeEndo_def :
    IsSemicommutativeEndo R M =
      (∀ (ψ : Module.End R M) (m : M), ψ m = 0 → ∀ φ : Module.End R M, ψ (φ m) = 0) :=
  rfl

/-- Logical characterization of `Module.IsSemicommutativeEndo`. -/
@[simp, grind =]
theorem isSemicommutativeEndo_iff :
    IsSemicommutativeEndo R M ↔
      ∀ (ψ : Module.End R M) (m : M), ψ m = 0 → ∀ φ : Module.End R M, ψ (φ m) = 0 :=
  Iff.rfl

end EndomorphismCommutativity

section EndomorphismCommutativityProofs

variable {R : Type*} {M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Every reduced module is rigid. -/
theorem IsReducedEndo.toIsRigidEndo (h : IsReducedEndo R M) : IsRigidEndo R M :=
  fun ψ m hψ2 ↦ by simpa using h ψ m hψ2 1

/-- Every reduced module is semicommutative. -/
theorem IsReducedEndo.toIsSemicommutativeEndo (h : IsReducedEndo R M) :
    IsSemicommutativeEndo R M :=
  fun ψ m hψm φ ↦ h ψ m (by rw [hψm, map_zero]) φ

/-- Every symmetric module is semicommutative. -/
theorem IsSymmetricEndo.toIsSemicommutativeEndo (h : IsSymmetricEndo R M) :
    IsSemicommutativeEndo R M :=
  fun ψ m hψm φ ↦ h φ ψ m (by rw [hψm, map_zero])

/-- Every semicommutative module has abelian endomorphism ring (`Ring.IsIdempotentCentral`). -/
theorem IsSemicommutativeEndo.toIsIdempotentCentral (h : IsSemicommutativeEndo R M) :
    Ring.IsIdempotentCentral (Module.End R M) := by
  rw [Ring.isIdempotentCentral_iff_mul_mul_one_sub_eq_zero]
  intro e x he
  ext m
  have h1 : e (m - e m) = 0 := by
    rw [map_sub, ← mul_apply_eq_comp, he.eq, sub_self]
  have h2 : e (x (m - e m)) = 0 := h e (m - e m) h1 x
  simpa [mul_apply_eq_comp, map_sub] using h2

private lemma isReducedEndo_of_isRickart_of_isIdempotentCentral
    [hRick : IsRickart R M] [hAb : Ring.IsIdempotentCentral (Module.End R M)] :
    IsReducedEndo R M := by
  intro φ m hφ2 ψ
  obtain ⟨e, he, hker⟩ := hRick.exists_idempotent_ker_eq_range φ
  have heC : e ∈ Subsemiring.center (Module.End R M) :=
    Ring.isIdempotentCentral_iff.mp hAb he
  have hφm_ker : φ m ∈ LinearMap.range e := hker ▸ hφ2
  obtain ⟨u, hu⟩ := hφm_ker
  have heφm : e (φ m) = φ m := by
    rw [← hu, ← mul_apply_eq_comp, he.eq]
  have hφm0 : φ m = 0 := by
    have h1 : φ (e m) = 0 := by
      have : e m ∈ LinearMap.ker φ := hker.symm ▸ ⟨m, rfl⟩
      exact this
    calc
      φ m = e (φ m) := heφm.symm
      _ = (e * φ) m := rfl
      _ = (φ * e) m := by rw [Subsemiring.mem_center_iff.mp heC φ]
      _ = φ (e m) := rfl
      _ = 0 := h1
  obtain ⟨v, hv⟩ : m ∈ LinearMap.range e := hker ▸ hφm0
  have hem : e m = m := by
    rw [← hv, ← mul_apply_eq_comp, he.eq]
  have heψm_ker : e (ψ m) ∈ LinearMap.ker φ := hker.symm ▸ ⟨ψ m, rfl⟩
  calc
    φ (ψ m) = φ (ψ (e m)) := by rw [hem]
    _ = φ ((ψ * e) m) := rfl
    _ = φ ((e * ψ) m) := by rw [Subsemiring.mem_center_iff.mp heC ψ]
    _ = φ (e (ψ m)) := rfl
    _ = 0 := heψm_ker

private lemma isSymmetricEndo_of_isRickart_of_isIdempotentCentral
    [hRick : IsRickart R M] [hAb : Ring.IsIdempotentCentral (Module.End R M)] :
    IsSymmetricEndo R M := by
  have hSemi : IsSemicommutativeEndo R M :=
    (isReducedEndo_of_isRickart_of_isIdempotentCentral (R := R) (M := M)).toIsSemicommutativeEndo
  intro φ ψ m hφψm
  obtain ⟨e, he, hker⟩ := hRick.exists_idempotent_ker_eq_range φ
  have heC : e ∈ Subsemiring.center (Module.End R M) :=
    Ring.isIdempotentCentral_iff.mp hAb he
  obtain ⟨u, hu⟩ : ψ m ∈ LinearMap.range e := hker ▸ hφψm
  have heψm : e (ψ m) = ψ m := by
    rw [← hu, ← mul_apply_eq_comp, he.eq]
  have hψ_sub : ψ (m - e m) = 0 := by
    calc
      ψ (m - e m) = ψ m - ψ (e m) := map_sub ψ m (e m)
      _ = ψ m - (ψ * e) m := rfl
      _ = ψ m - (e * ψ) m := by rw [Subsemiring.mem_center_iff.mp heC ψ]
      _ = ψ m - e (ψ m) := rfl
      _ = 0 := by rw [heψm, sub_self]
  have hφ_sub : φ (m - e m) = φ m := by
    have hem_ker : e m ∈ LinearMap.ker φ := hker.symm ▸ ⟨m, rfl⟩
    rw [map_sub, hem_ker, sub_zero]
  calc
    ψ (φ m) = ψ (φ (m - e m)) := by rw [hφ_sub]
    _ = 0 := hSemi ψ (m - e m) hψ_sub φ

private lemma isIdempotentCentral_of_isRickart_of_isRigidEndo
    (hRig : IsRigidEndo R M) :
    Ring.IsIdempotentCentral (Module.End R M) := by
  rw [Ring.isIdempotentCentral_iff_mul_mul_one_sub_eq_zero]
  intro e x he
  ext m
  let χ : Module.End R M := e * x * (1 - e)
  have hχ2 : χ (χ m) = 0 := by
    have hmul : χ * χ = 0 := by
      calc
        (e * x * (1 - e)) * (e * x * (1 - e))
            = e * x * ((1 - e) * e) * x * (1 - e) := by noncomm_ring
        _ = 0 := by rw [sub_mul, one_mul, he.eq, sub_self, mul_zero, zero_mul, zero_mul]
    rw [← mul_apply_eq_comp, hmul, LinearMap.zero_apply]
  exact hRig χ m hχ2

/-- **Agayev–Halıcıoğlu–Harmancı equivalence for Rickart modules**: for a Rickart module `M`, the
properties of having abelian endomorphism ring, being reduced, being rigid, being semicommutative,
and being symmetric are all equivalent. -/
theorem IsRickart.endomorphism_tfae [IsRickart R M] :
    List.TFAE [
      Ring.IsIdempotentCentral (Module.End R M),
      IsReducedEndo R M,
      IsRigidEndo R M,
      IsSemicommutativeEndo R M,
      IsSymmetricEndo R M
    ] := by
  tfae_have 1 → 2 := fun h ↦ @isReducedEndo_of_isRickart_of_isIdempotentCentral R M _ _ _ _ h
  tfae_have 2 → 3 := IsReducedEndo.toIsRigidEndo
  tfae_have 3 → 1 := isIdempotentCentral_of_isRickart_of_isRigidEndo
  tfae_have 1 → 5 := fun h ↦ @isSymmetricEndo_of_isRickart_of_isIdempotentCentral R M _ _ _ _ h
  tfae_have 5 → 4 := IsSymmetricEndo.toIsSemicommutativeEndo
  tfae_have 4 → 1 := IsSemicommutativeEndo.toIsIdempotentCentral
  tfae_finish

end EndomorphismCommutativityProofs

section PrimeModules

/-- A fully invariant submodule `N` of `M` is a *prime submodule* (Sanh–Vu–Ahmed–Asawasamrit–Thao)
if `N ≠ ⊤` and for every two-sided ideal `T` of `Module.End R M` and fully invariant submodule
`N'` of `M`, `T(N') ≤ N` implies `T(M) ≤ N` or `N' ≤ N`. -/
def IsPrimeSubmodule {R : Type*} {M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (N : Submodule R M) : Prop :=
  N.IsFullyInvariant ∧ N ≠ ⊤ ∧
    ∀ (T : TwoSidedIdeal (Module.End R M)) (N' : Submodule R M),
      N'.IsFullyInvariant →
      (⨆ φ ∈ (T : Set (Module.End R M)), N'.map φ) ≤ N →
      (⨆ φ ∈ (T : Set (Module.End R M)), LinearMap.range φ) ≤ N ∨ N' ≤ N

/-- A fully invariant submodule `N` of `M` is a *semiprime submodule* if it is an intersection of
prime submodules of `M`. -/
def IsSemiprimeSubmodule {R : Type*} {M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (N : Submodule R M) : Prop :=
  N.IsFullyInvariant ∧ ∃ S : Set (Submodule R M),
    (∀ P ∈ S, IsPrimeSubmodule P) ∧ N = sInf S

/-- An `R`-module `M` is a *prime module* if `⊥` is a prime submodule of `M`. -/
def IsPrimeModule (R : Type*) (M : Type*) [Ring R] [AddCommGroup M] [Module R M] : Prop :=
  IsPrimeSubmodule (⊥ : Submodule R M)

/-- An `R`-module `M` is a *semiprime module* if `⊥` is a semiprime submodule of `M`. -/
def IsSemiprimeModule (R : Type*) (M : Type*) [Ring R] [AddCommGroup M] [Module R M] : Prop :=
  IsSemiprimeSubmodule (⊥ : Submodule R M)

section PrimeModuleProofs

variable {R : Type*} {M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Every prime module is a semiprime module. -/
theorem IsPrimeModule.toIsSemiprimeModule (h : IsPrimeModule R M) : IsSemiprimeModule R M :=
  ⟨h.1, {⊥}, fun _ hP ↦ Set.mem_singleton_iff.mp hP ▸ h, sInf_singleton.symm⟩

/-- **Sanh–Vu–Ahmed–Asawasamrit–Thao theorem**: the endomorphism ring of a semiprime module is a
semiprime ring. -/
theorem IsSemiprimeModule.toIsSemiprimeRing_end (h : IsSemiprimeModule R M) :
    IsSemiprimeRing (Module.End R M) := by
  rw [isSemiprimeRing_iff_forall_mul_mul_eq_zero]
  intro f hf
  obtain ⟨_, S, hSprime, hSinf⟩ := h
  ext m
  suffices hm : f m ∈ (⊥ : Submodule R M) by
    rw [Submodule.mem_bot] at hm
    exact hm
  rw [hSinf, Submodule.mem_sInf]
  intro P hPS
  let T : TwoSidedIdeal (Module.End R M) := TwoSidedIdeal.span {f}
  let N' : Submodule R M := ⨆ φ ∈ (T : Set (Module.End R M)), LinearMap.range φ
  have hN'_fi : N'.IsFullyInvariant := by
    intro g x hx
    change g x ∈ N'
    have hmap : N'.map g ≤ N' := by
      rw [Submodule.map_le_iff_le_comap]
      refine iSup₂_le fun φ hφT ↦ ?_
      rintro _ ⟨y, rfl⟩
      change g (φ y) ∈ N'
      exact le_iSup₂ (f := fun (χ : Module.End R M) (_ : χ ∈ (T : Set (Module.End R M))) ↦
        LinearMap.range χ) (g * φ) (TwoSidedIdeal.mul_mem_left T g φ hφT) ⟨y, rfl⟩
    exact hmap ⟨x, hx, rfl⟩
  have hTN'_zero : ∀ (φ ψ : Module.End R M),
      φ ∈ TwoSidedIdeal.span ({f} : Set (Module.End R M)) →
      ψ ∈ TwoSidedIdeal.span ({f} : Set (Module.End R M)) →
      φ * ψ = 0 := by
    intro φ ψ hφ hψ
    suffices h1 : ∀ a : Module.End R M, φ * a * f = 0 by
      suffices h2 : ∀ a : Module.End R M, φ * a * ψ = 0 by
        simpa using h2 1
      intro a
      induction hψ using TwoSidedIdeal.span_induction generalizing a with
      | mem x hx =>
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact h1 a
      | zero => exact mul_zero _
      | add x y _ _ ihx ihy => rw [mul_add, ihx a, ihy a, add_zero]
      | neg x _ ihx => rw [mul_neg, ihx a, neg_zero]
      | left_absorb r x _ ihx =>
        rw [← mul_assoc]
        exact ihx (a * r)
      | right_absorb r x _ ihx =>
        rw [← mul_assoc, ihx a, zero_mul]
    intro a
    induction hφ using TwoSidedIdeal.span_induction generalizing a with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact hf a
    | zero => simp
    | add x y _ _ ihx ihy => rw [add_mul, add_mul, ihx a, ihy a, add_zero]
    | neg x _ ihx => rw [neg_mul, neg_mul, ihx a, neg_zero]
    | left_absorb r x _ ihx =>
      calc
        (r * x) * a * f = r * (x * a * f) := by noncomm_ring
        _ = 0 := by rw [ihx a, mul_zero]
    | right_absorb r x _ ihx =>
      calc
        (x * r) * a * f = x * (r * a) * f := by noncomm_ring
        _ = 0 := ihx (r * a)
  have hTN'_le : (⨆ φ ∈ (T : Set (Module.End R M)), N'.map φ) ≤ P := by
    refine iSup₂_le fun φ hφT ↦ ?_
    rw [Submodule.map_le_iff_le_comap]
    refine iSup₂_le fun ψ hψT ↦ ?_
    rintro _ ⟨y, rfl⟩
    change φ (ψ y) ∈ P
    rw [← mul_apply_eq_comp, hTN'_zero φ ψ hφT hψT, LinearMap.zero_apply]
    exact P.zero_mem
  have hor := (hSprime P hPS).2.2 T N' hN'_fi hTN'_le
  have hN'_le_P : N' ≤ P := hor.elim id id
  have hfT : f ∈ (T : Set (Module.End R M)) :=
    TwoSidedIdeal.subset_span (Set.mem_singleton f)
  have hfm : f m ∈ LinearMap.range f := ⟨m, rfl⟩
  have hle : LinearMap.range f ≤ N' :=
    le_iSup₂ (f := fun (χ : Module.End R M) (_ : χ ∈ (T : Set (Module.End R M))) ↦
      LinearMap.range χ) f hfT
  exact hN'_le_P (hle (x := f m) hfm)

end PrimeModuleProofs

end PrimeModules

end Module

