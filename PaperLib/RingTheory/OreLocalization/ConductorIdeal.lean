module

public import PaperLib.RingTheory.Coherent.Semihereditary
public import PaperLib.RingTheory.OreLocalization.LeftOreDomain
public import PaperLib.RingTheory.OreLocalization.NormalElement
public import Mathlib.RingTheory.FiniteLength

import TauCeti.RingTheory.Noetherian.MulOpposite

/-!
# Simple Right Modules, Hereditary Noetherian Prime Rings, and Conductor Ideals

This module develops isomorphism classes of simple right modules (`MaximalRightIdeal`,
`SimpleRightModuleClass`, `HasInfinitelyManySimpleRightModules`), right hereditary, right
Noetherian, and two-sided hereditary Noetherian prime rings (`IsRightHereditaryRing`,
`IsRightNoetherianRing`, `IsHNPRing`), conductor right ideals (`conductorRightIdeal`) inside
`GoldieQuotient`, Dual Basis recovery (`dualQuotientElem`, `dualLeftIdeal`), and finite length of
proper quotients (`isFiniteLength_quotient_of_ne_bot`,
`IsHNPRing.isFiniteLength_quotient_of_ne_bot`).

## Main declarations

- `MaximalRightIdeal`, `SimpleRightModuleSetoid`, `SimpleRightModuleClass`,
  `SimpleRightModuleClass.mk`, `SimpleRightModuleClass.ofSimpleModule`,
  `HasInfinitelyManySimpleRightModules`, `piCoordKernel`, `quotientPiCoordKernelEquiv`,
  `hasInfinitelyManySimpleRightModules_pi`
- `IsRightHereditaryRing`, `isRightHereditaryRing_iff_isHereditary_mulOpposite`,
  `IsRightNoetherianRing`, `isRightNoetherianRing_iff_isNoetherianRing_mulOpposite`, `IsHNPRing`,
  `isHNPRing_mulOpposite_iff`, `isRightNoetherianRing_int`, `isHNPRing_int`
- `GoldieQuotient.ringSubmodule`, `GoldieQuotient.supMulRightSubmodule`, `conductorRightIdeal`,
  `conductorRightIdeal_ne_bot`, `quotientSupSpanSingletonEquivQuotientConductor`
- `dualQuotientElem`, `exists_notMem_ring_conductorRightIdeal_eq`, `dualLeftIdeal`,
  `isArtinian_quotient_of_ne_bot`, `isFiniteLength_quotient_of_ne_bot`,
  `IsHNPRing.isArtinian_quotient_of_ne_bot`, `IsHNPRing.isFiniteLength_quotient_of_ne_bot`
-/

@[expose] public section

open scoped nonZeroDivisors

section SimpleRightModules

open MulOpposite

section ExplicitRing

variable (R : Type*) [Ring R]

/-- The subtype of maximal right ideals $\mathfrak{m} \le R_R$ whose quotient $R / \mathfrak{m}$
is a simple right $R$-module. -/
abbrev MaximalRightIdeal : Type _ := {m : Submodule Rᵐᵒᵖ R // IsSimpleModule Rᵐᵒᵖ (R ⧸ m)}

/-- Every simple right $R$-module $M$ is right $R$-linearly isomorphic to $R / \mathfrak{m}$ for
some $\mathfrak{m} \in \mathrm{MaximalRightIdeal}(R)$. -/
theorem exists_maximalRightIdeal_linearEquiv_of_isSimpleModule
    (M : Type*) [AddCommGroup M] [Module Rᵐᵒᵖ M] [IsSimpleModule Rᵐᵒᵖ M] :
    ∃ m : MaximalRightIdeal R, Nonempty (M ≃ₗ[Rᵐᵒᵖ] (R ⧸ m.1)) := by
  have := IsSimpleModule.nontrivial Rᵐᵒᵖ M
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  let f : R →ₗ[Rᵐᵒᵖ] M :=
    (LinearMap.toSpanSingleton Rᵐᵒᵖ M x).comp (MulOpposite.opLinearEquiv Rᵐᵒᵖ).toLinearMap
  have hf : Function.Surjective f :=
    (IsSimpleModule.toSpanSingleton_surjective Rᵐᵒᵖ hx).comp
      (MulOpposite.opLinearEquiv Rᵐᵒᵖ).surjective
  let e : (R ⧸ LinearMap.ker f) ≃ₗ[Rᵐᵒᵖ] M := LinearMap.quotKerEquivOfSurjective f hf
  exact ⟨⟨LinearMap.ker f, IsSimpleModule.congr e⟩, ⟨e.symm⟩⟩

/-- Setoid on `MaximalRightIdeal R` identifying $\mathfrak{m}_1 \sim \mathfrak{m}_2$ when
$(R / \mathfrak{m}_1) \simeq_R (R / \mathfrak{m}_2)$. -/
def SimpleRightModuleSetoid : Setoid (MaximalRightIdeal R) where
  r m₁ m₂ := Nonempty ((R ⧸ m₁.1) ≃ₗ[Rᵐᵒᵖ] (R ⧸ m₂.1))
  iseqv :=
    { refl := fun m ↦ ⟨LinearEquiv.refl Rᵐᵒᵖ (R ⧸ m.1)⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }

/-- The quotient $\mathcal{S}(R)$ of `MaximalRightIdeal R` by `SimpleRightModuleSetoid R`. -/
def SimpleRightModuleClass : Type _ := Quotient (SimpleRightModuleSetoid R)

/-- Definitional unfolding of `SimpleRightModuleClass`. -/
theorem SimpleRightModuleClass.def :
    SimpleRightModuleClass R = Quotient (SimpleRightModuleSetoid R) := rfl

/-- Canonical class $[M] \in \mathrm{SimpleRightModuleClass}(R)$ of a simple right $R$-module. -/
noncomputable def SimpleRightModuleClass.ofSimpleModule
    (M : Type*) [AddCommGroup M] [Module Rᵐᵒᵖ M] [IsSimpleModule Rᵐᵒᵖ M] :
    SimpleRightModuleClass R :=
  Quotient.mk (SimpleRightModuleSetoid R)
    (exists_maximalRightIdeal_linearEquiv_of_isSimpleModule R M).choose

/-- A ring $R$ has infinitely many isomorphism classes of simple right modules if
`SimpleRightModuleClass R` is infinite. -/
def HasInfinitelyManySimpleRightModules : Prop := Infinite (SimpleRightModuleClass R)

/-- Definitional unfolding of `HasInfinitelyManySimpleRightModules`. -/
theorem hasInfinitelyManySimpleRightModules_def :
    HasInfinitelyManySimpleRightModules R = Infinite (SimpleRightModuleClass R) := rfl

end ExplicitRing

section ImplicitRing

variable {R : Type*} [Ring R]

/-- Quotient right $R$-module simplicity is equivalent to coatomicity in right ideals of $R$. -/
theorem isSimpleModule_quotient_iff_isCoatom (m : Submodule Rᵐᵒᵖ R) :
    IsSimpleModule Rᵐᵒᵖ (R ⧸ m) ↔ IsCoatom m := isSimpleModule_iff_isCoatom

/-- Definitional unfolding of the equivalence relation `SimpleRightModuleSetoid`. -/
theorem SimpleRightModuleSetoid.rel_def (m₁ m₂ : MaximalRightIdeal R) :
    (SimpleRightModuleSetoid R).r m₁ m₂ = Nonempty ((R ⧸ m₁.1) ≃ₗ[Rᵐᵒᵖ] (R ⧸ m₂.1)) := rfl

/-- Two maximal right ideals are related iff their simple right quotient modules are isomorphic. -/
@[simp, grind =] theorem SimpleRightModuleSetoid.rel_iff (m₁ m₂ : MaximalRightIdeal R) :
    (SimpleRightModuleSetoid R).r m₁ m₂ ↔ Nonempty ((R ⧸ m₁.1) ≃ₗ[Rᵐᵒᵖ] (R ⧸ m₂.1)) := Iff.rfl

/-- Canonical projection $\mathfrak{m} \mapsto [R / \mathfrak{m}]$ into `SimpleRightModuleClass`. -/
def SimpleRightModuleClass.mk (m : MaximalRightIdeal R) : SimpleRightModuleClass R :=
  Quotient.mk (SimpleRightModuleSetoid R) m

/-- Definitional unfolding of `SimpleRightModuleClass.mk`. -/
theorem SimpleRightModuleClass.mk_def (m : MaximalRightIdeal R) :
    SimpleRightModuleClass.mk m = Quotient.mk (SimpleRightModuleSetoid R) m := rfl

/-- Equality in `SimpleRightModuleClass R` holds iff `R ⧸ m₁` and `R ⧸ m₂` are isomorphic. -/
@[simp, grind =] theorem SimpleRightModuleClass.mk_eq_mk_iff (m₁ m₂ : MaximalRightIdeal R) :
    SimpleRightModuleClass.mk m₁ = SimpleRightModuleClass.mk m₂ ↔
      Nonempty ((R ⧸ m₁.1) ≃ₗ[Rᵐᵒᵖ] (R ⧸ m₂.1)) := Quotient.eq

/-- Definitional unfolding of `SimpleRightModuleClass.ofSimpleModule`. -/
theorem SimpleRightModuleClass.ofSimpleModule_def (M : Type*) [AddCommGroup M]
    [Module Rᵐᵒᵖ M] [IsSimpleModule Rᵐᵒᵖ M] :
    SimpleRightModuleClass.ofSimpleModule R M =
      SimpleRightModuleClass.mk
        (exists_maximalRightIdeal_linearEquiv_of_isSimpleModule R M).choose := rfl

/-- `ofSimpleModule R M` equals `mk m` iff `M` is right `R`-linearly isomorphic to `R ⧸ m`. -/
@[simp, grind =] theorem SimpleRightModuleClass.ofSimpleModule_eq_mk_iff
    (M : Type*) [AddCommGroup M] [Module Rᵐᵒᵖ M] [IsSimpleModule Rᵐᵒᵖ M]
    (m : MaximalRightIdeal R) :
    SimpleRightModuleClass.ofSimpleModule R M = SimpleRightModuleClass.mk m ↔
      Nonempty (M ≃ₗ[Rᵐᵒᵖ] (R ⧸ m.1)) := by
  rw [SimpleRightModuleClass.ofSimpleModule_def, SimpleRightModuleClass.mk_eq_mk_iff]
  obtain ⟨e₀⟩ := (exists_maximalRightIdeal_linearEquiv_of_isSimpleModule R M).choose_spec
  exact ⟨fun ⟨e⟩ ↦ ⟨e₀.trans e⟩, fun ⟨e⟩ ↦ ⟨e₀.symm.trans e⟩⟩

/-- `HasInfinitelyManySimpleRightModules R` holds iff `SimpleRightModuleClass R` is infinite. -/
@[simp, grind =] theorem hasInfinitelyManySimpleRightModules_iff :
    HasInfinitelyManySimpleRightModules R ↔ Infinite (SimpleRightModuleClass R) := Iff.rfl

/-- Sequence criterion: pairwise non-isomorphic simple quotients $R / \mathfrak{m}_n$ ($n \in
\mathbb{N}$) imply `HasInfinitelyManySimpleRightModules R`. -/
theorem hasInfinitelyManySimpleRightModules_of_seq (m : ℕ → Submodule Rᵐᵒᵖ R)
    (hsimple : ∀ n, IsSimpleModule Rᵐᵒᵖ (R ⧸ m n))
    (hne : ∀ i j, i ≠ j → IsEmpty ((R ⧸ m i) ≃ₗ[Rᵐᵒᵖ] (R ⧸ m j))) :
    HasInfinitelyManySimpleRightModules R := by
  rw [hasInfinitelyManySimpleRightModules_iff]
  refine Infinite.of_injective (fun n : ℕ ↦ SimpleRightModuleClass.mk ⟨m n, hsimple n⟩)
    fun i j hij ↦ ?_
  by_contra h
  rw [SimpleRightModuleClass.mk_eq_mk_iff] at hij
  exact (hne i j h).false hij.some

/-- A finite ring cannot have infinitely many isomorphism classes of simple right modules. -/
theorem not_hasInfinitelyManySimpleRightModules_of_finite [Finite R] :
    ¬ HasInfinitelyManySimpleRightModules R := by
  rw [hasInfinitelyManySimpleRightModules_iff, not_infinite_iff_finite]
  have : Finite (Submodule Rᵐᵒᵖ R) :=
    Finite.of_injective (SetLike.coe : Submodule Rᵐᵒᵖ R → Set R) SetLike.coe_injective
  have : Finite (MaximalRightIdeal R) := Subtype.finite
  exact Quotient.finite (SimpleRightModuleSetoid R)

end ImplicitRing

/-- The $i$-th coordinate kernel $P_i(K) = \{f : \iota \to K \mid f(i) = 0\}$ as a right ideal of
$\iota \to K$. -/
def piCoordKernel {ι : Type*} (K : Type*) [Semiring K] (i : ι) :
    Submodule (ι → K)ᵐᵒᵖ (ι → K) :=
  LinearMap.ker
    { toFun := fun f : ι → K ↦ f i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun (_ : (ι → K)ᵐᵒᵖ) (_ : ι → K) ↦ rfl
      : (ι → K) →ₛₗ[(Pi.evalRingHom (fun _ : ι ↦ K) i).op] K }

/-- Definitional unfolding of `piCoordKernel`. -/
theorem piCoordKernel_def {ι : Type*} (K : Type*) [Semiring K] (i : ι) :
    piCoordKernel K i =
      LinearMap.ker
        { toFun := fun f : ι → K ↦ f i
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun (_ : (ι → K)ᵐᵒᵖ) (_ : ι → K) ↦ rfl
          : (ι → K) →ₛₗ[(Pi.evalRingHom (fun _ : ι ↦ K) i).op] K } := rfl

/-- Membership in `piCoordKernel K i` holds iff the `i`-th coordinate `f i` vanishes. -/
@[simp, grind =] theorem mem_piCoordKernel_iff {ι K : Type*} [Semiring K] {i : ι} {f : ι → K} :
    f ∈ piCoordKernel K i ↔ f i = 0 := Iff.rfl

/-- Evaluation at coordinate $i \in \iota$ induces a canonical right $K$-linear isomorphism
$((\iota \to K) / P_i(K)) \simeq_K K$. -/
noncomputable def quotientPiCoordKernelEquiv {ι : Type*} (K : Type*) [Ring K] (i : ι) :
    ((ι → K) ⧸ piCoordKernel K i) ≃ₗ[Kᵐᵒᵖ] K where
  toFun x := Quotient.liftOn' x (fun f : ι → K ↦ f i) fun _ _ hab ↦
    sub_eq_zero.mp ((Submodule.quotientRel_def _).mp hab)
  invFun k := Submodule.Quotient.mk (fun _ ↦ k)
  left_inv x := by
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact (Submodule.Quotient.eq _).mpr (sub_self (f i))
  right_inv _ := rfl
  map_add' x y := by
    obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rfl
  map_smul' _ x := by
    obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rfl

/-- Definitional unfolding of `quotientPiCoordKernelEquiv`. -/
theorem quotientPiCoordKernelEquiv_def {ι : Type*} (K : Type*) [Ring K] (i : ι)
    (x : (ι → K) ⧸ piCoordKernel K i) :
    quotientPiCoordKernelEquiv K i x =
      Quotient.liftOn' x (fun f : ι → K ↦ f i)
        (fun _ _ hab ↦ sub_eq_zero.mp ((Submodule.quotientRel_def _).mp hab)) := rfl

/-- Evaluation of `quotientPiCoordKernelEquiv` on a quotient class `Submodule.Quotient.mk f`. -/
@[simp, grind =]
theorem quotientPiCoordKernelEquiv_mk {ι : Type*} (K : Type*) [Ring K] (i : ι) (f : ι → K) :
    quotientPiCoordKernelEquiv K i (Submodule.Quotient.mk f) = f i := rfl

/-- Inverse evaluation of `quotientPiCoordKernelEquiv` via constant functions. -/
@[simp, grind =]
theorem quotientPiCoordKernelEquiv_symm_apply {ι : Type*} (K : Type*) [Ring K] (i : ι) (k : K) :
    (quotientPiCoordKernelEquiv K i).symm k = Submodule.Quotient.mk (fun _ ↦ k) := rfl

/-- Over any division ring $K$, $(\iota \to K) / P_i(K)$ is a simple right
$(\iota \to K)$-module. -/
theorem isSimpleModule_quotient_piCoordKernel {ι : Type*} (K : Type*) [DivisionRing K] (i : ι) :
    IsSimpleModule (ι → K)ᵐᵒᵖ ((ι → K) ⧸ piCoordKernel K i) := by
  rw [isSimpleModule_iff_isCoatom]
  refine ⟨fun htop ↦ ?_, fun J hJ ↦ ?_⟩
  · have h1 : (1 : ι → K) ∈ piCoordKernel K i := htop.ge Submodule.mem_top
    rw [mem_piCoordKernel_iff, Pi.one_apply] at h1
    exact one_ne_zero h1
  · ext x
    refine ⟨fun _ ↦ Submodule.mem_top, fun _ ↦ ?_⟩
    obtain ⟨g, hgJ, hgnot⟩ : ∃ g ∈ J, g ∉ piCoordKernel K i := IsConcreteLE.exists_of_lt hJ
    have hgi : g i ≠ 0 := by rwa [mem_piCoordKernel_iff] at hgnot
    have hdiff : x - g * (fun _ ↦ (g i)⁻¹ * x i) ∈ piCoordKernel K i := by
      rw [mem_piCoordKernel_iff, Pi.sub_apply, Pi.mul_apply, ← mul_assoc,
        mul_inv_cancel₀ hgi, one_mul, sub_self]
    have hmem : g * (fun _ ↦ (g i)⁻¹ * x i) ∈ J :=
      J.smul_mem (op (fun _ ↦ (g i)⁻¹ * x i)) hgJ
    exact sub_add_cancel x _ ▸ J.add_mem (hJ.le hdiff) hmem

/-- `piCoordKernel K i` packaged in `MaximalRightIdeal (ι → K)` over a division ring $K$. -/
def piCoordMaximalRightIdeal {ι : Type*} (K : Type*) [DivisionRing K] (i : ι) :
    MaximalRightIdeal (ι → K) :=
  ⟨piCoordKernel K i, isSimpleModule_quotient_piCoordKernel K i⟩

/-- Definitional unfolding of `piCoordMaximalRightIdeal`. -/
theorem piCoordMaximalRightIdeal_def {ι : Type*} (K : Type*) [DivisionRing K] (i : ι) :
    piCoordMaximalRightIdeal K i =
      ⟨piCoordKernel K i, isSimpleModule_quotient_piCoordKernel K i⟩ := rfl

/-- Over a division ring $K$, $(\iota \to K) / P_i(K) \simeq_{\iota \to K} (\iota \to K) / P_j(K)$
holds if and only if $i = j$. -/
@[simp]
theorem nonempty_linearEquiv_quotient_piCoordKernel_iff {ι : Type*} (K : Type*) [DivisionRing K]
    (i j : ι) :
    Nonempty (((ι → K) ⧸ piCoordKernel K i) ≃ₗ[(ι → K)ᵐᵒᵖ] ((ι → K) ⧸ piCoordKernel K j)) ↔
      i = j := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun h ↦ h ▸ ⟨LinearEquiv.refl _ _⟩⟩
  by_contra hij
  classical
  let s : ι → K := Function.update 0 i 1
  have h1 : op s • (Submodule.Quotient.mk 1 : (ι → K) ⧸ piCoordKernel K i) =
      Submodule.Quotient.mk 1 := by
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, mem_piCoordKernel_iff]
    simp [s, MulOpposite.smul_eq_mul_unop]
  have h2 : ∀ y : (ι → K) ⧸ piCoordKernel K j, op s • y = 0 := fun y ↦ by
    obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [← Submodule.Quotient.mk_smul, (Submodule.Quotient.mk_eq_zero _).mpr]
    rw [mem_piCoordKernel_iff]
    simp [s, Ne.symm hij, MulOpposite.smul_eq_mul_unop]
  have he : e (Submodule.Quotient.mk 1) = 0 := by
    calc
      e (Submodule.Quotient.mk 1) = e (op s • Submodule.Quotient.mk 1) := by rw [h1]
      _ = op s • e (Submodule.Quotient.mk 1) := e.map_smul _ _
      _ = 0 := h2 _
  have hmk0 : (Submodule.Quotient.mk 1 : (ι → K) ⧸ piCoordKernel K i) = 0 :=
    e.injective (he.trans e.map_zero.symm)
  have h1mem : (1 : ι → K) ∈ piCoordKernel K i := (Submodule.Quotient.mk_eq_zero _).mp hmk0
  rw [mem_piCoordKernel_iff, Pi.one_apply] at h1mem
  exact one_ne_zero h1mem

/-- For any infinite index type $\iota$ and division ring $K$, $\iota \to K$ satisfies
`HasInfinitelyManySimpleRightModules`. -/
theorem hasInfinitelyManySimpleRightModules_pi {ι : Type*} [Infinite ι] (K : Type*)
    [DivisionRing K] : HasInfinitelyManySimpleRightModules (ι → K) := by
  rw [hasInfinitelyManySimpleRightModules_iff]
  refine Infinite.of_injective
    (fun i : ι ↦ SimpleRightModuleClass.mk (piCoordMaximalRightIdeal K i)) fun i j hij ↦ ?_
  rwa [SimpleRightModuleClass.mk_eq_mk_iff, piCoordMaximalRightIdeal_def,
    piCoordMaximalRightIdeal_def, nonempty_linearEquiv_quotient_piCoordKernel_iff] at hij

/-- Positive non-vacuity witness for `HasInfinitelyManySimpleRightModules` on $\mathbb{N} \to
\mathbb{Q}$. -/
theorem exists_hasInfinitelyManySimpleRightModules :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R), HasInfinitelyManySimpleRightModules R :=
  ⟨ℕ → ℚ, inferInstance, inferInstance, hasInfinitelyManySimpleRightModules_pi ℚ⟩

/-- $\mathbb{Z}/2\mathbb{Z}$ does not satisfy `HasInfinitelyManySimpleRightModules`. -/
theorem not_hasInfinitelyManySimpleRightModules_zmod_two :
    ¬ HasInfinitelyManySimpleRightModules (ZMod 2) :=
  not_hasInfinitelyManySimpleRightModules_of_finite

/-- Negative non-tautology witness for `HasInfinitelyManySimpleRightModules` on
$\mathbb{Z}/2\mathbb{Z}$. -/
theorem exists_not_hasInfinitelyManySimpleRightModules :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R), ¬ HasInfinitelyManySimpleRightModules R :=
  ⟨ZMod 2, inferInstance, inferInstance, not_hasInfinitelyManySimpleRightModules_zmod_two⟩

end SimpleRightModules

section RightHereditaryAndNoetherianRings

open MulOpposite

/-- A semiring $R$ is **right hereditary** (`IsRightHereditaryRing`) if every right ideal
$I \le R_R$ is projective as a right $R$-module. -/
def IsRightHereditaryRing (R : Type*) [Semiring R] : Prop :=
  ∀ I : Submodule Rᵐᵒᵖ R, Module.Projective Rᵐᵒᵖ I

/-- Definitional unfolding of `IsRightHereditaryRing`. -/
theorem isRightHereditaryRing_def (R : Type*) [Semiring R] :
    IsRightHereditaryRing R = ∀ I : Submodule Rᵐᵒᵖ R, Module.Projective Rᵐᵒᵖ I := rfl

/-- Characterization of `IsRightHereditaryRing` via projectivity of all right ideals. -/
@[grind =] theorem isRightHereditaryRing_iff {R : Type*} [Semiring R] :
    IsRightHereditaryRing R ↔ ∀ I : Submodule Rᵐᵒᵖ R, Module.Projective Rᵐᵒᵖ I := Iff.rfl

/-- Bridge to `Ring.IsHereditary`: a ring $R$ is right hereditary if and only if its opposite ring
$R^{\mathrm{op}}$ is left hereditary (`Ring.IsHereditary Rᵐᵒᵖ`). -/
theorem isRightHereditaryRing_iff_isHereditary_mulOpposite {R : Type*} [Ring R] :
    IsRightHereditaryRing R ↔ Ring.IsHereditary Rᵐᵒᵖ := by
  rw [isRightHereditaryRing_iff, Ring.isHereditary_iff_forall_ideal_projective]
  let e : R ≃ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ := MulOpposite.opLinearEquiv Rᵐᵒᵖ
  refine ⟨fun h J ↦ ?_, fun h I ↦ ?_⟩
  · have : Module.Projective Rᵐᵒᵖ (Submodule.map e.symm.toLinearMap J) := h _
    exact Module.Projective.of_equiv (e.symm.submoduleMap J).symm
  · have : Module.Projective Rᵐᵒᵖ (Submodule.map e.toLinearMap I) := h _
    exact Module.Projective.of_equiv (e.submoduleMap I).symm

/-- A commutative ring $A$ is right hereditary iff `Ring.IsHereditary A` holds. -/
theorem isRightHereditaryRing_iff_isHereditary {A : Type*} [CommRing A] :
    IsRightHereditaryRing A ↔ Ring.IsHereditary A :=
  isRightHereditaryRing_iff_isHereditary_mulOpposite.trans
    (RingEquiv.isHereditary_iff (RingEquiv.toOpposite A).symm)

/-- Ring-equivalence invariance of `IsRightHereditaryRing`. -/
theorem RingEquiv.isRightHereditaryRing_iff {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) :
    IsRightHereditaryRing R ↔ IsRightHereditaryRing S :=
  isRightHereditaryRing_iff_isHereditary_mulOpposite.trans
    ((RingEquiv.isHereditary_iff e.op).trans
      isRightHereditaryRing_iff_isHereditary_mulOpposite.symm)

/-- Transport of `IsRightHereditaryRing` along a ring equivalence $R \simeq+* S$. -/
theorem RingEquiv.isRightHereditaryRing {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S)
    (hR : IsRightHereditaryRing R) : IsRightHereditaryRing S := e.isRightHereditaryRing_iff.mp hR

/-- Every division ring is right hereditary. -/
theorem isRightHereditaryRing_of_divisionRing (K : Type*) [DivisionRing K] :
    IsRightHereditaryRing K := isRightHereditaryRing_iff_isHereditary_mulOpposite.mpr inferInstance

/-- Every commutative principal ideal ring without zero divisors is right hereditary. -/
theorem isRightHereditaryRing_of_isPrincipalIdealRing (A : Type*) [CommRing A] [NoZeroDivisors A]
    [IsPrincipalIdealRing A] : IsRightHereditaryRing A :=
  isRightHereditaryRing_iff_isHereditary.mpr inferInstance

/-- The ring $\mathbb{Z}/4\mathbb{Z}$ is not right hereditary. -/
theorem not_isRightHereditaryRing_zmod_four : ¬ IsRightHereditaryRing (ZMod 4) :=
  mt isRightHereditaryRing_iff_isHereditary.mp Ring.not_isHereditary_zmod_four

/-- Positive non-vacuity witness for `IsRightHereditaryRing` on $\mathbb{Z}$. -/
theorem exists_isRightHereditaryRing :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R), IsRightHereditaryRing R :=
  ⟨ℤ, inferInstance, inferInstance, isRightHereditaryRing_of_isPrincipalIdealRing ℤ⟩

/-- Negative non-tautology witness for `IsRightHereditaryRing` on $\mathbb{Z}/4\mathbb{Z}$. -/
theorem exists_not_isRightHereditaryRing :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R), ¬ IsRightHereditaryRing R :=
  ⟨ZMod 4, inferInstance, ⟨⟨0, 1, by decide⟩⟩, not_isRightHereditaryRing_zmod_four⟩

/-- A semiring $R$ is **right Noetherian** (`IsRightNoetherianRing`) if `IsNoetherian Rᵐᵒᵖ R`. -/
def IsRightNoetherianRing (R : Type*) [Semiring R] : Prop := IsNoetherian Rᵐᵒᵖ R

/-- Definitional unfolding of `IsRightNoetherianRing`. -/
theorem isRightNoetherianRing_def (R : Type*) [Semiring R] :
    IsRightNoetherianRing R = IsNoetherian Rᵐᵒᵖ R := rfl

/-- Characterization of `IsRightNoetherianRing` as `IsNoetherian Rᵐᵒᵖ R`. -/
@[simp, grind =] theorem isRightNoetherianRing_iff {R : Type*} [Semiring R] :
    IsRightNoetherianRing R ↔ IsNoetherian Rᵐᵒᵖ R := Iff.rfl

/-- $R$ is right Noetherian if and only if $R^{\mathrm{op}}$ is left Noetherian. -/
theorem isRightNoetherianRing_iff_isNoetherianRing_mulOpposite {R : Type*} [Semiring R] :
    IsRightNoetherianRing R ↔ IsNoetherianRing Rᵐᵒᵖ :=
  isRightNoetherianRing_iff.trans isNoetherianRing_mulOpposite_iff.symm

/-- Transport of `IsRightNoetherianRing` along a ring equivalence $R \simeq+* S$. -/
theorem RingEquiv.isRightNoetherianRing {R S : Type*} [Semiring R] [Semiring S] (e : R ≃+* S)
    (hR : IsRightNoetherianRing R) : IsRightNoetherianRing S := by
  have : IsNoetherianRing Rᵐᵒᵖ := isRightNoetherianRing_iff_isNoetherianRing_mulOpposite.mp hR
  have : IsNoetherianRing Sᵐᵒᵖ := isNoetherianRing_of_ringEquiv Rᵐᵒᵖ e.op
  exact isRightNoetherianRing_iff_isNoetherianRing_mulOpposite.mpr inferInstance

/-- Ring-equivalence invariance of `IsRightNoetherianRing`. -/
theorem RingEquiv.isRightNoetherianRing_iff {R S : Type*} [Semiring R] [Semiring S] (e : R ≃+* S) :
    IsRightNoetherianRing R ↔ IsRightNoetherianRing S :=
  ⟨e.isRightNoetherianRing, e.symm.isRightNoetherianRing⟩

/-- Every commutative Noetherian semiring is right Noetherian. -/
theorem isRightNoetherianRing_of_commSemiring (A : Type*) [CommSemiring A] [IsNoetherianRing A] :
    IsRightNoetherianRing A :=
  isRightNoetherianRing_iff_isNoetherianRing_mulOpposite.mpr inferInstance

/-- Every division ring is right Noetherian. -/
theorem isRightNoetherianRing_of_divisionRing (K : Type*) [DivisionRing K] :
    IsRightNoetherianRing K :=
  isRightNoetherianRing_iff_isNoetherianRing_mulOpposite.mpr inferInstance

/-- The ring of integers $\mathbb{Z}$ is right Noetherian. -/
theorem isRightNoetherianRing_int : IsRightNoetherianRing ℤ :=
  isRightNoetherianRing_of_commSemiring ℤ

/-- The countable product ring $\mathbb{N} \to \mathbb{Z}/2\mathbb{Z}$ is not right Noetherian. -/
theorem not_isRightNoetherianRing_pi_nat_zmod_two :
    ¬ IsRightNoetherianRing (ℕ → ZMod 2) := by
  rw [isRightNoetherianRing_iff]
  intro hN
  let I : ℕ →o Submodule (ℕ → ZMod 2)ᵐᵒᵖ (ℕ → ZMod 2) :=
    { toFun := fun n ↦
        { carrier := {f | ∀ k ≥ n, f k = 0}
          add_mem' := fun ha hb k hk ↦ by simp [ha k hk, hb k hk]
          zero_mem' := fun _ _ ↦ rfl
          smul_mem' := fun c f hf k hk ↦ by simp [MulOpposite.smul_eq_mul_unop, hf k hk] }
      monotone' := fun _ _ hmn _ hf k hk ↦ hf k (le_trans hmn hk) }
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr hN I
  have hEq : I n = I (n + 1) := hn (n + 1) (Nat.le_succ n)
  let g : ℕ → ZMod 2 := fun k ↦ if k = n then 1 else 0
  have hg_succ : g ∈ I (n + 1) := fun k hk ↦ by simp [g, Nat.ne_of_gt (Nat.lt_of_succ_le hk)]
  have hg_n : g ∈ I n := hEq.symm ▸ hg_succ
  have h10 : (1 : ZMod 2) = 0 := by simpa [g] using hg_n n le_rfl
  exact one_ne_zero h10

/-- Positive non-vacuity witness for `IsRightNoetherianRing` on $\mathbb{Z}$. -/
theorem exists_isRightNoetherianRing :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R), IsRightNoetherianRing R :=
  ⟨ℤ, inferInstance, inferInstance, isRightNoetherianRing_int⟩

/-- Negative non-tautology witness for `IsRightNoetherianRing` on
$\mathbb{N} \to \mathbb{Z}/2\mathbb{Z}$. -/
theorem exists_not_isRightNoetherianRing :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R), ¬ IsRightNoetherianRing R :=
  ⟨ℕ → ZMod 2, inferInstance, inferInstance, not_isRightNoetherianRing_pi_nat_zmod_two⟩

end RightHereditaryAndNoetherianRings

section HereditaryNoetherianPrimeRings

/-- A ring $R$ is a **hereditary Noetherian prime (HNP) ring** (`IsHNPRing`) if $R$ is left and
right hereditary (`Ring.IsHereditary` and `IsRightHereditaryRing`), left and right Noetherian
(`IsNoetherianRing` and `IsRightNoetherianRing`), and prime (`IsPrimeRing`). -/
def IsHNPRing (R : Type*) [Ring R] : Prop :=
  Ring.IsHereditary R ∧ IsRightHereditaryRing R ∧
    IsNoetherianRing R ∧ IsRightNoetherianRing R ∧ IsPrimeRing R

/-- Definitional unfolding of `IsHNPRing`. -/
theorem isHNPRing_def (R : Type*) [Ring R] :
    IsHNPRing R =
      (Ring.IsHereditary R ∧ IsRightHereditaryRing R ∧
        IsNoetherianRing R ∧ IsRightNoetherianRing R ∧ IsPrimeRing R) := rfl

/-- Characterization of `IsHNPRing` as left and right hereditary, left and right Noetherian, and
prime. -/
@[grind =] theorem isHNPRing_iff {R : Type*} [Ring R] :
    IsHNPRing R ↔
      Ring.IsHereditary R ∧ IsRightHereditaryRing R ∧
        IsNoetherianRing R ∧ IsRightNoetherianRing R ∧ IsPrimeRing R := Iff.rfl

/-- Projection from `IsHNPRing` to `Ring.IsHereditary`. -/
theorem IsHNPRing.isHereditary {R : Type*} [Ring R] (h : IsHNPRing R) :
    Ring.IsHereditary R := h.1

/-- Projection from `IsHNPRing` to `IsRightHereditaryRing`. -/
theorem IsHNPRing.isRightHereditaryRing {R : Type*} [Ring R] (h : IsHNPRing R) :
    IsRightHereditaryRing R := h.2.1

/-- Projection from `IsHNPRing` to `IsNoetherianRing`. -/
theorem IsHNPRing.isNoetherianRing {R : Type*} [Ring R] (h : IsHNPRing R) :
    IsNoetherianRing R := h.2.2.1

/-- Projection from `IsHNPRing` to `IsRightNoetherianRing`. -/
theorem IsHNPRing.isRightNoetherianRing {R : Type*} [Ring R] (h : IsHNPRing R) :
    IsRightNoetherianRing R := h.2.2.2.1

/-- Projection from `IsHNPRing` to `IsPrimeRing`. -/
theorem IsHNPRing.isPrimeRing {R : Type*} [Ring R] (h : IsHNPRing R) :
    IsPrimeRing R := h.2.2.2.2

/-- Symmetry of `IsHNPRing` under passing to the opposite ring $R^{\mathrm{op}}$. -/
theorem isHNPRing_mulOpposite_iff {R : Type*} [Ring R] :
    IsHNPRing Rᵐᵒᵖ ↔ IsHNPRing R := by
  let e : Rᵐᵒᵖᵐᵒᵖ ≃+* R :=
    { toFun := fun x ↦ x.unop.unop
      invFun := fun x ↦ MulOpposite.op (MulOpposite.op x)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have hRH : IsRightHereditaryRing Rᵐᵒᵖ ↔ Ring.IsHereditary R :=
    isRightHereditaryRing_iff_isHereditary_mulOpposite.trans (RingEquiv.isHereditary_iff e)
  have hRN : IsRightNoetherianRing Rᵐᵒᵖ ↔ IsNoetherianRing R :=
    isRightNoetherianRing_iff_isNoetherianRing_mulOpposite.trans
      ⟨fun _ ↦ isNoetherianRing_of_ringEquiv Rᵐᵒᵖᵐᵒᵖ e,
        fun _ ↦ isNoetherianRing_of_ringEquiv R e.symm⟩
  rw [isHNPRing_iff, isHNPRing_iff, ← isRightHereditaryRing_iff_isHereditary_mulOpposite, hRH,
    ← isRightNoetherianRing_iff_isNoetherianRing_mulOpposite, hRN, isPrimeRing_mulOpposite_iff]
  tauto

/-- Transport of `IsHNPRing` along a ring equivalence $R \simeq+* S$. -/
theorem RingEquiv.isHNPRing {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) (hR : IsHNPRing R) :
    IsHNPRing S :=
  ⟨(RingEquiv.isHereditary_iff e).mp hR.isHereditary,
    e.isRightHereditaryRing hR.isRightHereditaryRing,
    have := hR.isNoetherianRing; isNoetherianRing_of_ringEquiv R e,
    e.isRightNoetherianRing hR.isRightNoetherianRing,
    e.isPrimeRing hR.isPrimeRing⟩

/-- Ring-equivalence invariance of `IsHNPRing`. -/
theorem RingEquiv.isHNPRing_iff {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) :
    IsHNPRing R ↔ IsHNPRing S := ⟨e.isHNPRing, e.symm.isHNPRing⟩

/-- Every division ring is an HNP ring. -/
theorem isHNPRing_of_divisionRing (K : Type*) [DivisionRing K] : IsHNPRing K :=
  ⟨inferInstance, isRightHereditaryRing_of_divisionRing K, inferInstance,
    isRightNoetherianRing_of_divisionRing K, isPrimeRing_of_isDomain⟩

/-- Every commutative principal ideal domain is an HNP ring. -/
theorem isHNPRing_of_isPrincipalIdealRing (A : Type*) [CommRing A] [IsDomain A]
    [IsPrincipalIdealRing A] : IsHNPRing A :=
  ⟨inferInstance, isRightHereditaryRing_of_isPrincipalIdealRing A, inferInstance,
    isRightNoetherianRing_of_commSemiring A, isPrimeRing_of_isDomain⟩

/-- The ring of integers $\mathbb{Z}$ is an HNP ring. -/
theorem isHNPRing_int : IsHNPRing ℤ := isHNPRing_of_isPrincipalIdealRing ℤ

/-- The ring $\mathbb{Z}/4\mathbb{Z}$ is not an HNP ring. -/
theorem not_isHNPRing_zmod_four : ¬ IsHNPRing (ZMod 4) :=
  fun h ↦ not_isPrimeRing_zmod_four h.isPrimeRing

/-- Positive non-vacuity witness for `IsHNPRing` on $\mathbb{Z}$. -/
theorem exists_isHNPRing :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R), IsHNPRing R :=
  ⟨ℤ, inferInstance, inferInstance, isHNPRing_int⟩

/-- Negative non-tautology witness for `IsHNPRing` on $\mathbb{Z}/4\mathbb{Z}$. -/
theorem exists_not_isHNPRing :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R), ¬ IsHNPRing R :=
  ⟨ZMod 4, inferInstance, ⟨⟨0, 1, by decide⟩⟩, not_isHNPRing_zmod_four⟩

end HereditaryNoetherianPrimeRings

section Conductor

section ExplicitRing

variable (R : Type*) [Ring R] [OreLocalization.OreSet R⁰]

namespace OreLocalization

/-- Right $R$-module structure on `OreLocalization R⁰ R` (`GoldieQuotient R`) induced by right
multiplication via `OreLocalization.numeratorRingHom`. -/
instance instModuleOpGoldieQuotient : Module Rᵐᵒᵖ (OreLocalization R⁰ R) :=
  Module.compHom (OreLocalization R⁰ R) (OreLocalization.numeratorRingHom (R := R) (S := R⁰)).op

end OreLocalization

/-- The canonical embedding $\iota : R \to_R Q(R)$ as a right $R$-linear map. -/
def GoldieQuotient.rightLinearMap : R →ₗ[Rᵐᵒᵖ] GoldieQuotient R where
  toFun r := OreLocalization.numeratorRingHom r
  map_add' := map_add _
  map_smul' c r := by
    induction c using MulOpposite.rec' with | h c =>
    exact map_mul OreLocalization.numeratorRingHom r c

/-- Definitional unfolding of `GoldieQuotient.rightLinearMap`. -/
theorem GoldieQuotient.rightLinearMap_def :
    (GoldieQuotient.rightLinearMap R : R → GoldieQuotient R) =
      fun r ↦ OreLocalization.numeratorRingHom r := rfl

/-- Left multiplication by $s \in Q(R)$ composed with $\iota$, as a right $R$-linear map
$R \to_R Q(R)$. -/
def GoldieQuotient.mulRightLinearMap (s : GoldieQuotient R) : R →ₗ[Rᵐᵒᵖ] GoldieQuotient R where
  toFun r := s * OreLocalization.numeratorRingHom r
  map_add' r₁ r₂ := by rw [map_add, mul_add]
  map_smul' c r := by
    induction c using MulOpposite.rec' with | h c =>
    exact (congr_arg (s * ·) (map_mul OreLocalization.numeratorRingHom r c)).trans
      (mul_assoc _ _ _).symm

/-- Definitional unfolding of `GoldieQuotient.mulRightLinearMap`. -/
theorem GoldieQuotient.mulRightLinearMap_def (s : GoldieQuotient R) :
    (GoldieQuotient.mulRightLinearMap R s : R → GoldieQuotient R) =
      fun r ↦ s * OreLocalization.numeratorRingHom r := rfl

/-- The canonical image $\iota(R)$ inside `GoldieQuotient R` as a right $R$-submodule. -/
def GoldieQuotient.ringSubmodule : Submodule Rᵐᵒᵖ (GoldieQuotient R) :=
  LinearMap.range (GoldieQuotient.rightLinearMap R)

/-- Definitional unfolding of `GoldieQuotient.ringSubmodule`. -/
theorem GoldieQuotient.ringSubmodule_def :
    GoldieQuotient.ringSubmodule R = LinearMap.range (GoldieQuotient.rightLinearMap R) := rfl

/-- The sum right $R$-submodule $\iota(R) + s \iota(R)$ inside `GoldieQuotient R`. -/
def GoldieQuotient.supMulRightSubmodule (s : GoldieQuotient R) :
    Submodule Rᵐᵒᵖ (GoldieQuotient R) :=
  GoldieQuotient.ringSubmodule R ⊔ LinearMap.range (GoldieQuotient.mulRightLinearMap R s)

/-- Definitional unfolding of `GoldieQuotient.supMulRightSubmodule`. -/
theorem GoldieQuotient.supMulRightSubmodule_def (s : GoldieQuotient R) :
    GoldieQuotient.supMulRightSubmodule R s =
      GoldieQuotient.ringSubmodule R ⊔ LinearMap.range (GoldieQuotient.mulRightLinearMap R s) := rfl

/-- The conductor right ideal $I_R(s) = \{r \in R \mid s \iota(r) \in \iota(R)\}$ of
$s \in Q(R)$. -/
def conductorRightIdeal (s : GoldieQuotient R) : Submodule Rᵐᵒᵖ R :=
  (GoldieQuotient.ringSubmodule R).comap (GoldieQuotient.mulRightLinearMap R s)

/-- Definitional unfolding of `conductorRightIdeal`. -/
theorem conductorRightIdeal_def (s : GoldieQuotient R) :
    conductorRightIdeal R s =
      (GoldieQuotient.ringSubmodule R).comap (GoldieQuotient.mulRightLinearMap R s) := rfl

end ExplicitRing

section ImplicitRing

variable {R : Type*} [Ring R] [OreLocalization.OreSet R⁰]

/-- Right `R`-action on `GoldieQuotient R` via right multiplication by `numeratorRingHom r`. -/
@[simp, grind =] theorem op_smul_goldieQuotient (r : R) (q : GoldieQuotient R) :
    MulOpposite.op r • q = q * OreLocalization.numeratorRingHom r := rfl

/-- Evaluation of `GoldieQuotient.rightLinearMap` at `r : R`. -/
@[simp, grind =] theorem GoldieQuotient.rightLinearMap_apply (r : R) :
    GoldieQuotient.rightLinearMap R r = OreLocalization.numeratorRingHom r := rfl

/-- Evaluation of `GoldieQuotient.mulRightLinearMap` at `s` and `r : R`. -/
@[simp, grind =] theorem GoldieQuotient.mulRightLinearMap_apply (s : GoldieQuotient R) (r : R) :
    GoldieQuotient.mulRightLinearMap R s r = s * OreLocalization.numeratorRingHom r := rfl

/-- Membership in `GoldieQuotient.ringSubmodule R` holds iff `q ∈ range numeratorRingHom`. -/
@[simp, grind =] theorem GoldieQuotient.mem_ringSubmodule_iff {q : GoldieQuotient R} :
    q ∈ GoldieQuotient.ringSubmodule R ↔
      q ∈ Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) := Iff.rfl

/-- The multiplicative identity `1` belongs to `GoldieQuotient.supMulRightSubmodule R s`. -/
@[simp] theorem GoldieQuotient.one_mem_supMulRightSubmodule (s : GoldieQuotient R) :
    (1 : GoldieQuotient R) ∈ GoldieQuotient.supMulRightSubmodule R s :=
  Submodule.mem_sup_left ⟨1, map_one OreLocalization.numeratorRingHom⟩

/-- Every element `s : GoldieQuotient R` belongs to `GoldieQuotient.supMulRightSubmodule R s`. -/
@[simp] theorem GoldieQuotient.self_mem_supMulRightSubmodule (s : GoldieQuotient R) :
    s ∈ GoldieQuotient.supMulRightSubmodule R s :=
  Submodule.mem_sup_right
    ⟨1, by simp [GoldieQuotient.mulRightLinearMap_apply, ← OreLocalization.one_def]⟩

/-- Membership in `conductorRightIdeal R s` holds iff `s * numeratorRingHom r` lies in `R`. -/
@[simp, grind =] theorem mem_conductorRightIdeal_iff {s : GoldieQuotient R} {r : R} :
    r ∈ conductorRightIdeal R s ↔
      s * OreLocalization.numeratorRingHom r ∈ GoldieQuotient.ringSubmodule R := Iff.rfl

/-- For any $s \in \mathrm{ringSubmodule}(R)$, `conductorRightIdeal R s = ⊤`. -/
@[simp] theorem conductorRightIdeal_mem_ringSubmodule (s : GoldieQuotient.ringSubmodule R) :
    conductorRightIdeal R (s : GoldieQuotient R) = ⊤ :=
  Submodule.eq_top_iff'.mpr fun r ↦ (GoldieQuotient.ringSubmodule R).smul_mem (MulOpposite.op r) s.2

/-- $s \in Q(R)$ lies in `GoldieQuotient.ringSubmodule R` iff `conductorRightIdeal R s = ⊤`. -/
theorem mem_ringSubmodule_iff_conductorRightIdeal_eq_top (s : GoldieQuotient R) :
    s ∈ GoldieQuotient.ringSubmodule R ↔ conductorRightIdeal R s = ⊤ := by
  refine ⟨fun hs ↦ conductorRightIdeal_mem_ringSubmodule ⟨s, hs⟩, fun h1 ↦ ?_⟩
  have h : (1 : R) ∈ conductorRightIdeal R s := h1.symm ▸ Submodule.mem_top
  rwa [mem_conductorRightIdeal_iff, map_one, mul_one] at h

/-- `conductorRightIdeal R s = ⊤` iff $s \in \mathrm{ringSubmodule}(R)$. -/
theorem conductorRightIdeal_eq_top_iff (s : GoldieQuotient R) :
    conductorRightIdeal R s = ⊤ ↔ s ∈ GoldieQuotient.ringSubmodule R :=
  (mem_ringSubmodule_iff_conductorRightIdeal_eq_top s).symm

end ImplicitRing

section ExplicitConductorLemmas

variable (R : Type*) [Ring R] [OreLocalization.OreSet R⁰]

/-- The conductor right ideal of $0$ in `GoldieQuotient R` is $\top$. -/
@[simp] theorem conductorRightIdeal_zero : conductorRightIdeal R 0 = ⊤ :=
  conductorRightIdeal_mem_ringSubmodule ⟨0, zero_mem _⟩

/-- The conductor right ideal of $1$ in `GoldieQuotient R` is $\top$. -/
@[simp] theorem conductorRightIdeal_one : conductorRightIdeal R 1 = ⊤ :=
  conductorRightIdeal_mem_ringSubmodule ⟨1, ⟨1, map_one OreLocalization.numeratorRingHom⟩⟩

/-- The conductor right ideal of $r /_{\mathrm{o}} 1$ in `GoldieQuotient R` is $\top$. -/
@[simp]
theorem conductorRightIdeal_oreDiv_one (r : R) : conductorRightIdeal R (r /ₒ (1 : R⁰)) = ⊤ :=
  conductorRightIdeal_mem_ringSubmodule ⟨_, ⟨r, rfl⟩⟩

/-- The conductor right ideal of `OreLocalization.numeratorRingHom r` is $\top$. -/
theorem conductorRightIdeal_numeratorRingHom (r : R) :
    conductorRightIdeal R (OreLocalization.numeratorRingHom r) = ⊤ :=
  conductorRightIdeal_oreDiv_one R r

/-- Left multiplication by $s \in Q(R)$ induces a canonical right $R$-linear isomorphism
$(\iota(R) + s \iota(R)) / \iota(R) \simeq_R R / I_R(s)$. -/
noncomputable def quotientSupSpanSingletonEquivQuotientConductor (s : GoldieQuotient R) :
    (GoldieQuotient.supMulRightSubmodule R s ⧸
      (GoldieQuotient.ringSubmodule R).comap
        (GoldieQuotient.supMulRightSubmodule R s).subtype) ≃ₗ[Rᵐᵒᵖ]
      (R ⧸ conductorRightIdeal R s) := by
  have hmem : ∀ r : R, GoldieQuotient.mulRightLinearMap R s r ∈
      GoldieQuotient.supMulRightSubmodule R s :=
    fun r ↦ Submodule.mem_sup_right (LinearMap.mem_range_self _ r)
  let φ : R →ₗ[Rᵐᵒᵖ] GoldieQuotient.supMulRightSubmodule R s ⧸
      (GoldieQuotient.ringSubmodule R).comap
        (GoldieQuotient.supMulRightSubmodule R s).subtype :=
    ((GoldieQuotient.ringSubmodule R).comap
      (GoldieQuotient.supMulRightSubmodule R s).subtype).mkQ.comp
      ((GoldieQuotient.mulRightLinearMap R s).codRestrict
        (GoldieQuotient.supMulRightSubmodule R s) hmem)
  have hφ : ∀ r : R, φ r =
      Submodule.Quotient.mk ⟨GoldieQuotient.mulRightLinearMap R s r, hmem r⟩ := fun _ ↦ rfl
  have hsurj : Function.Surjective φ := by
    rintro ⟨⟨x, hx⟩⟩
    rcases Submodule.mem_sup.mp hx with ⟨m, hm, _, ⟨r, rfl⟩, rfl⟩
    refine ⟨r, ?_⟩
    rw [hφ]
    apply (Submodule.Quotient.eq _).mpr
    rw [Submodule.mem_comap, map_sub, Submodule.coe_subtype, sub_add_cancel_right]
    exact neg_mem hm
  have hker : LinearMap.ker φ = conductorRightIdeal R s := by
    ext r
    rw [LinearMap.mem_ker, hφ, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
      Submodule.coe_subtype, Submodule.coe_mk, mem_conductorRightIdeal_iff,
      GoldieQuotient.mulRightLinearMap_apply]
  exact ((Submodule.quotEquivOfEq _ _ hker).symm.trans
    (LinearMap.quotKerEquivOfSurjective φ hsurj)).symm

/-- Inverse evaluation of `quotientSupSpanSingletonEquivQuotientConductor` on `mk r`. -/
@[simp]
theorem quotientSupSpanSingletonEquivQuotientConductor_symm_mk (s : GoldieQuotient R) (r : R) :
    (quotientSupSpanSingletonEquivQuotientConductor R s).symm (Submodule.Quotient.mk r) =
      Submodule.Quotient.mk ⟨s * OreLocalization.numeratorRingHom r,
        Submodule.mem_sup_right (LinearMap.mem_range_self _ r)⟩ := rfl

/-- Action of `quotientSupSpanSingletonEquivQuotientConductor` on `[s * ι(r)]`. -/
theorem quotientSupSpanSingletonEquivQuotientConductor_mk (s : GoldieQuotient R) (r : R)
    (hr : s * OreLocalization.numeratorRingHom r ∈ GoldieQuotient.supMulRightSubmodule R s) :
    quotientSupSpanSingletonEquivQuotientConductor R s
      (Submodule.Quotient.mk ⟨s * OreLocalization.numeratorRingHom r, hr⟩) =
      Submodule.Quotient.mk r :=
  (quotientSupSpanSingletonEquivQuotientConductor R s).symm.injective (by simp)

/-- Forward evaluation of `quotientSupSpanSingletonEquivQuotientConductor` on `s * (r /ₒ 1)`. -/
@[simp]
theorem quotientSupSpanSingletonEquivQuotientConductor_mk_oreDiv_one (s : GoldieQuotient R) (r : R)
    (hr : s * (r /ₒ 1) ∈ GoldieQuotient.supMulRightSubmodule R s) :
    quotientSupSpanSingletonEquivQuotientConductor R s
      (Submodule.Quotient.mk ⟨s * (r /ₒ 1), hr⟩) =
      Submodule.Quotient.mk r :=
  quotientSupSpanSingletonEquivQuotientConductor_mk R s r hr

end ExplicitConductorLemmas

end Conductor

section DualBasisAndFiniteLength

variable {R : Type*} [Ring R] [IsDomain R] [OreLocalization.OreSet R⁰]

/-- In a right Noetherian Ore domain $R$, `conductorRightIdeal R s ≠ ⊥` for every $s \in Q(R)$. -/
theorem conductorRightIdeal_ne_bot [IsNoetherian Rᵐᵒᵖ R] (s : GoldieQuotient R) :
    conductorRightIdeal R s ≠ ⊥ := by
  induction s using OreLocalization.ind with | _ a b =>
  obtain ⟨r', s', hOre⟩ := exists_right_ore_of_isRightNoetherianDomain a b
  intro hbot
  have hs'_mem : (s' : R) ∈ conductorRightIdeal R (a /ₒ b) := by
    rw [mem_conductorRightIdeal_iff, GoldieQuotient.mem_ringSubmodule_iff]
    refine ⟨r', mul_left_cancel₀ (GoldieQuotient.numeratorRingHom_coe_ne_zero b) ?_⟩
    rw [← mul_assoc, GoldieQuotient.numeratorRingHom_mul_oreDiv, ← map_mul, ← map_mul, hOre]
  rw [hbot, Submodule.mem_bot] at hs'_mem
  exact nonZeroDivisors.coe_ne_zero s' hs'_mem

/-- The dual quotient element $q_{f, b} = \iota(f(b))\, \iota(b)^{-1} \in Q(R)$ associated to a
right $R$-linear map $f : J \to_R R$ and $b \in J$. -/
noncomputable def dualQuotientElem {J : Submodule Rᵐᵒᵖ R} (f : J →ₗ[Rᵐᵒᵖ] R) (b : J) :
    GoldieQuotient R :=
  OreLocalization.numeratorRingHom (f b) * (OreLocalization.numeratorRingHom (b : R))⁻¹

/-- Definitional unfolding of `dualQuotientElem`. -/
theorem dualQuotientElem_def {J : Submodule Rᵐᵒᵖ R} (f : J →ₗ[Rᵐᵒᵖ] R) (b : J) :
    dualQuotientElem f b =
      OreLocalization.numeratorRingHom (f b) * (OreLocalization.numeratorRingHom (b : R))⁻¹ := rfl

/-- `dualQuotientElem` vanishes on the zero homomorphism `0 : J →ₗ[Rᵐᵒᵖ] R`. -/
@[simp, grind =] theorem dualQuotientElem_zero {J : Submodule Rᵐᵒᵖ R} (b : J) :
    dualQuotientElem (0 : J →ₗ[Rᵐᵒᵖ] R) b = 0 := by simp [dualQuotientElem_def]

/-- Additivity of `dualQuotientElem` in the right `R`-linear map argument. -/
@[simp, grind =] theorem dualQuotientElem_add {J : Submodule Rᵐᵒᵖ R} (f g : J →ₗ[Rᵐᵒᵖ] R) (b : J) :
    dualQuotientElem (f + g) b = dualQuotientElem f b + dualQuotientElem g b := by
  simp only [dualQuotientElem_def, LinearMap.add_apply, map_add, add_mul]

/-- Over an Ore domain satisfying the right Ore condition on $R^0$, any right $R$-linear map
$f : J \to_R R$ agrees on $J$ with left multiplication by `dualQuotientElem f b` ($b \ne 0$). -/
theorem rightHom_eq_mul_of_right_ore
    (hOre : ∀ (a : R) (b : R⁰), ∃ (r : R) (s : R⁰), a * (s : R) = (b : R) * r)
    {J : Submodule Rᵐᵒᵖ R} (f : J →ₗ[Rᵐᵒᵖ] R) (b : J) (hb : (b : R) ≠ 0) (x : J) :
    dualQuotientElem f b * OreLocalization.numeratorRingHom (x : R) =
      OreLocalization.numeratorRingHom (f x) := by
  have hιb : (OreLocalization.numeratorRingHom (b : R) : GoldieQuotient R) ≠ 0 :=
    GoldieQuotient.numeratorRingHom_eq_zero_iff.not.mpr hb
  obtain ⟨r, t, hxt⟩ := hOre (x : R) ⟨(b : R), mem_nonZeroDivisors_of_ne_zero hb⟩
  have hιt : (OreLocalization.numeratorRingHom (t : R) : GoldieQuotient R) ≠ 0 :=
    GoldieQuotient.numeratorRingHom_coe_ne_zero t
  have hfx : f x * (t : R) = f b * r := by
    have hsub : MulOpposite.op (t : R) • x = MulOpposite.op r • b := Subtype.ext hxt
    simpa only [map_smul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] using
      congr_arg f hsub
  apply mul_right_cancel₀ hιt
  calc
    (dualQuotientElem f b * OreLocalization.numeratorRingHom (x : R)) *
        OreLocalization.numeratorRingHom (t : R)
      = dualQuotientElem f b *
          (OreLocalization.numeratorRingHom (b : R) * OreLocalization.numeratorRingHom r) := by
          rw [mul_assoc, ← map_mul, hxt, map_mul]
    _ = OreLocalization.numeratorRingHom (f b) * OreLocalization.numeratorRingHom r := by
          rw [dualQuotientElem_def, mul_assoc (OreLocalization.numeratorRingHom (f b)),
            inv_mul_cancel_left₀ hιb]
    _ = OreLocalization.numeratorRingHom (f x) * OreLocalization.numeratorRingHom (t : R) := by
          rw [← map_mul, ← hfx, map_mul]

/-- In a right Noetherian Ore domain $R$, $J \le I_R(q_{f, b})$ for every $f : J \to_R R$ and
nonzero $b \in J$. -/
theorem le_conductorRightIdeal_dualQuotientElem [IsNoetherian Rᵐᵒᵖ R]
    {J : Submodule Rᵐᵒᵖ R} (f : J →ₗ[Rᵐᵒᵖ] R) (b : J) (hb : (b : R) ≠ 0) :
    J ≤ conductorRightIdeal R (dualQuotientElem f b) := fun x hx ↦ by
  rw [mem_conductorRightIdeal_iff, GoldieQuotient.mem_ringSubmodule_iff]
  exact ⟨f ⟨x, hx⟩, (rightHom_eq_mul_of_right_ore
    exists_right_ore_of_isRightNoetherianDomain f b hb ⟨x, hx⟩).symm⟩

/-- Dual Basis recovery for a projective right ideal $J$: if $b \in J$ is nonzero and $z \in R$ lies
in `conductorRightIdeal R (dualQuotientElem f b)` for every $f : J \to_R R$, then $z \in J$. -/
theorem mem_of_forall_mem_conductorRightIdeal_dualQuotientElem
    {J : Submodule Rᵐᵒᵖ R} [Module.Projective Rᵐᵒᵖ J] (b : J) (hb : (b : R) ≠ 0) {z : R}
    (hz : ∀ f : J →ₗ[Rᵐᵒᵖ] R, z ∈ conductorRightIdeal R (dualQuotientElem f b)) :
    z ∈ J := by
  let π : (J →₀ Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] J := Finsupp.linearCombination Rᵐᵒᵖ id
  have hπ : Function.Surjective π := Finsupp.linearCombination_id_surjective Rᵐᵒᵖ J
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property π LinearMap.id hπ
  have hb_eq : π (σ b) = b := DFunLike.congr_fun hσ b
  let fi : J → (J →ₗ[Rᵐᵒᵖ] R) := fun i ↦
    (MulOpposite.opLinearEquiv Rᵐᵒᵖ).symm.toLinearMap.comp (Finsupp.lapply i ∘ₗ σ)
  have hb_sum : (b : R) = ∑ i ∈ (σ b).support, (i : R) * fi i b := by
    simpa [π, fi, Finsupp.linearCombination_apply, Finsupp.sum, MulOpposite.smul_eq_mul_unop]
      using congr_arg Subtype.val hb_eq.symm
  have hιb : (OreLocalization.numeratorRingHom (b : R) : GoldieQuotient R) ≠ 0 :=
    GoldieQuotient.numeratorRingHom_eq_zero_iff.not.mpr hb
  have h1 : ∑ i ∈ (σ b).support,
      OreLocalization.numeratorRingHom (i : R) * dualQuotientElem (fi i) b = 1 := by
    apply mul_right_cancel₀ hιb
    rw [Finset.sum_mul, one_mul]
    calc
      ∑ i ∈ (σ b).support,
          OreLocalization.numeratorRingHom (i : R) * dualQuotientElem (fi i) b *
            OreLocalization.numeratorRingHom (b : R)
        = ∑ i ∈ (σ b).support, OreLocalization.numeratorRingHom ((i : R) * fi i b) :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [dualQuotientElem_def, mul_assoc, mul_assoc, inv_mul_cancel₀ hιb, mul_one,
                ← map_mul]
      _ = OreLocalization.numeratorRingHom (b : R) := by rw [← map_sum, ← hb_sum]
  have h_each : ∀ i : J, ∃ c : R,
      OreLocalization.numeratorRingHom c =
        dualQuotientElem (fi i) b * OreLocalization.numeratorRingHom z :=
    fun i ↦ GoldieQuotient.mem_ringSubmodule_iff.mp (mem_conductorRightIdeal_iff.mp (hz (fi i)))
  choose c hc using h_each
  have hz_eq : z = ∑ i ∈ (σ b).support, (i : R) * c i := by
    apply GoldieQuotient.numeratorRingHom_injective
    rw [map_sum]
    calc
      OreLocalization.numeratorRingHom z = 1 * OreLocalization.numeratorRingHom z :=
        (one_mul _).symm
      _ = (∑ i ∈ (σ b).support,
            OreLocalization.numeratorRingHom (i : R) * dualQuotientElem (fi i) b) *
          OreLocalization.numeratorRingHom z := by rw [h1]
      _ = ∑ i ∈ (σ b).support, OreLocalization.numeratorRingHom ((i : R) * c i) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_assoc, ← hc i, ← map_mul]
  rw [hz_eq]
  refine Submodule.sum_mem J fun i _ ↦ ?_
  simpa only [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] using
    J.smul_mem (MulOpposite.op (c i)) i.2

/-- Over a right hereditary, right Noetherian Ore domain $R$, every nonzero maximal right ideal
$\mathfrak{m}$ occurs as `conductorRightIdeal R q` for some $q \in Q(R) \setminus \iota(R)$. -/
theorem exists_notMem_ring_conductorRightIdeal_eq [IsNoetherian Rᵐᵒᵖ R]
    (hHer : IsRightHereditaryRing R) (m : MaximalRightIdeal R) (hm_ne_bot : m.1 ≠ ⊥) :
    ∃ q : GoldieQuotient R,
      q ∉ GoldieQuotient.ringSubmodule R ∧ conductorRightIdeal R q = m.1 := by
  have : Module.Projective Rᵐᵒᵖ m.1 := hHer m.1
  have hm_coatom : IsCoatom m.1 := isSimpleModule_iff_isCoatom.mp m.2
  obtain ⟨b, hb_mem, hb_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm_ne_bot
  have h1_notMem : (1 : R) ∉ m.1 := fun h1 ↦
    hm_coatom.1 (Submodule.eq_top_iff'.mpr fun r ↦ by
      simpa using m.1.smul_mem (MulOpposite.op r) h1)
  have hnot_all : ¬ ∀ f : m.1 →ₗ[Rᵐᵒᵖ] R,
      (1 : R) ∈ conductorRightIdeal R (dualQuotientElem f ⟨b, hb_mem⟩) :=
    fun hall ↦ h1_notMem
      (mem_of_forall_mem_conductorRightIdeal_dualQuotientElem ⟨b, hb_mem⟩ hb_ne hall)
  rcases Classical.not_forall.mp hnot_all with ⟨f, hf⟩
  refine ⟨dualQuotientElem f ⟨b, hb_mem⟩, fun hmem ↦ ?_, ?_⟩
  · rw [mem_ringSubmodule_iff_conductorRightIdeal_eq_top] at hmem
    exact hf (by simp [hmem])
  · rcases hm_coatom.le_iff.mp (le_conductorRightIdeal_dualQuotientElem f ⟨b, hb_mem⟩ hb_ne) with
      htop | heq
    · exact False.elim (hf (by simp [htop]))
    · exact heq

/-- The dual left ideal $L_b(J) = \{a \in R \mid J \le I_R(\iota(a)\, \iota(b)^{-1})\} \le {}_R R$
associated to $b \in R$ and a right ideal $J \le R_R$. -/
noncomputable def dualLeftIdeal (b : R) (J : Submodule Rᵐᵒᵖ R) : Submodule R R where
  carrier := {a : R | J ≤ conductorRightIdeal R
    (OreLocalization.numeratorRingHom a * (OreLocalization.numeratorRingHom b)⁻¹)}
  zero_mem' _ _ := by simp
  add_mem' ha₁ ha₂ _ hx := by
    rw [mem_conductorRightIdeal_iff, map_add, right_distrib, right_distrib]
    exact add_mem (ha₁ hx) (ha₂ hx)
  smul_mem' r a ha x hx := by
    have hax : x ∈ conductorRightIdeal R
        (OreLocalization.numeratorRingHom a * (OreLocalization.numeratorRingHom b)⁻¹) := ha hx
    rw [mem_conductorRightIdeal_iff, GoldieQuotient.mem_ringSubmodule_iff] at hax ⊢
    rcases hax with ⟨c, hc⟩
    exact ⟨r * c, by rw [smul_eq_mul, map_mul, map_mul, hc, mul_assoc, mul_assoc, ← mul_assoc]⟩

/-- Carrier characterization of `dualLeftIdeal b J`. -/
theorem dualLeftIdeal_def (b : R) (J : Submodule Rᵐᵒᵖ R) :
    (dualLeftIdeal b J : Set R) =
      {a : R | J ≤ conductorRightIdeal R
        (OreLocalization.numeratorRingHom a * (OreLocalization.numeratorRingHom b)⁻¹)} := rfl

/-- Membership criterion for `dualLeftIdeal b J` via `conductorRightIdeal`. -/
@[simp, grind =] theorem mem_dualLeftIdeal_iff {b a : R} {J : Submodule Rᵐᵒᵖ R} :
    a ∈ dualLeftIdeal b J ↔
      J ≤ conductorRightIdeal R
        (OreLocalization.numeratorRingHom a * (OreLocalization.numeratorRingHom b)⁻¹) := Iff.rfl

/-- Antitonicity of `dualLeftIdeal` in the right ideal $J$. -/
theorem dualLeftIdeal_anti (b : R) {J₁ J₂ : Submodule Rᵐᵒᵖ R} (h : J₁ ≤ J₂) :
    dualLeftIdeal b J₂ ≤ dualLeftIdeal b J₁ := fun _ ha ↦ le_trans h ha

/-- In a right Noetherian Ore domain $R$, if $J_1$ is a projective right ideal containing a nonzero
element $b$ and `dualLeftIdeal b J₁ ≤ dualLeftIdeal b J₂`, then $J_2 \le J_1$. -/
theorem le_of_dualLeftIdeal_le [IsNoetherian Rᵐᵒᵖ R]
    {J₁ J₂ : Submodule Rᵐᵒᵖ R} [Module.Projective Rᵐᵒᵖ J₁]
    {b : R} (hb₁ : b ∈ J₁) (hb : b ≠ 0) (hle : dualLeftIdeal b J₁ ≤ dualLeftIdeal b J₂) :
    J₂ ≤ J₁ := fun _ hz ↦
  mem_of_forall_mem_conductorRightIdeal_dualQuotientElem ⟨b, hb₁⟩ hb fun f ↦
    hle (le_conductorRightIdeal_dualQuotientElem f ⟨b, hb₁⟩ hb) hz

/-- Over a left and right Noetherian, right hereditary Ore domain $R$, every quotient $R / I$ by a
nonzero right ideal $I \ne \bot$ is Artinian as a right $R$-module. -/
theorem isArtinian_quotient_of_ne_bot [IsNoetherianRing R] [IsNoetherian Rᵐᵒᵖ R]
    (hHer : IsRightHereditaryRing R) (I : Submodule Rᵐᵒᵖ R) (hI : I ≠ ⊥) :
    IsArtinian Rᵐᵒᵖ (R ⧸ I) := by
  obtain ⟨b, hbI, hb⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have hbN : ∀ N : Submodule Rᵐᵒᵖ (R ⧸ I), b ∈ N.comap I.mkQ := fun N ↦ by
    simp [(Submodule.Quotient.mk_eq_zero I).mpr hbI]
  let f : (Submodule Rᵐᵒᵖ (R ⧸ I))ᵒᵈ ↪o Submodule R R :=
    OrderEmbedding.ofMapLEIff (fun N ↦ dualLeftIdeal b ((OrderDual.ofDual N).comap I.mkQ))
      fun {N₁ N₂} ↦
        ⟨fun hle ↦ by
          let K₁ : Submodule Rᵐᵒᵖ R := (OrderDual.ofDual N₁).comap I.mkQ
          let K₂ : Submodule Rᵐᵒᵖ R := (OrderDual.ofDual N₂).comap I.mkQ
          have : Module.Projective Rᵐᵒᵖ K₁ := hHer K₁
          have hK : K₂ ≤ K₁ := le_of_dualLeftIdeal_le (hbN _) hb hle
          exact (Submodule.comap_le_comap_iff_of_surjective (Submodule.mkQ_surjective I)).mp hK,
         fun hle ↦ dualLeftIdeal_anti b (Submodule.comap_mono hle)⟩
  exact OrderEmbedding.wellFounded f.dual wellFounded_lt

/-- Over a left and right Noetherian, right hereditary Ore domain $R$, every quotient $R / I$ by a
nonzero right ideal $I \ne \bot$ has finite length (`IsFiniteLength`) as a right $R$-module. -/
theorem isFiniteLength_quotient_of_ne_bot [IsNoetherianRing R] [IsNoetherian Rᵐᵒᵖ R]
    (hHer : IsRightHereditaryRing R) (I : Submodule Rᵐᵒᵖ R) (hI : I ≠ ⊥) :
    IsFiniteLength Rᵐᵒᵖ (R ⧸ I) :=
  isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨inferInstance, isArtinian_quotient_of_ne_bot hHer I hI⟩

end DualBasisAndFiniteLength

/-- Over any HNP domain $R$, every quotient $R / I$ by a nonzero right ideal $I \ne \bot$ is
Artinian as a right $R$-module. -/
theorem IsHNPRing.isArtinian_quotient_of_ne_bot {R : Type*} [Ring R] [IsDomain R]
    (hHNP : IsHNPRing R) (I : Submodule Rᵐᵒᵖ R) (hI : I ≠ ⊥) :
    IsArtinian Rᵐᵒᵖ (R ⧸ I) := by
  have : IsNoetherianRing R := hHNP.isNoetherianRing
  have : IsNoetherian Rᵐᵒᵖ R := isRightNoetherianRing_iff.mp hHNP.isRightNoetherianRing
  let _ : OreLocalization.OreSet R⁰ := oreSetOfIsNoetherianDomain
  exact _root_.isArtinian_quotient_of_ne_bot hHNP.isRightHereditaryRing I hI

/-- Over any HNP domain $R$, every quotient $R / I$ by a nonzero right ideal $I \ne \bot$ has finite
length (`IsFiniteLength`) as a right $R$-module. -/
theorem IsHNPRing.isFiniteLength_quotient_of_ne_bot {R : Type*} [Ring R] [IsDomain R]
    (hHNP : IsHNPRing R) (I : Submodule Rᵐᵒᵖ R) (hI : I ≠ ⊥) :
    IsFiniteLength Rᵐᵒᵖ (R ⧸ I) := by
  have : IsNoetherianRing R := hHNP.isNoetherianRing
  have : IsNoetherian Rᵐᵒᵖ R := isRightNoetherianRing_iff.mp hHNP.isRightNoetherianRing
  let _ : OreLocalization.OreSet R⁰ := oreSetOfIsNoetherianDomain
  exact _root_.isFiniteLength_quotient_of_ne_bot hHNP.isRightHereditaryRing I hI
