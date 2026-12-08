module

public import PaperLib.CategoryTheory.RegularCategory.RegularQuotient
public import PaperLib.CategoryTheory.SemiAbelian.AlgebraicallyCoherent
public import Mathlib.CategoryTheory.Monad.Monadicity

/-!
# Split Extensions, BJK Monadicity of Internal Actions, and the Action--Extension Isomorphism

This module develops categories of split extensions with fixed kernel `SplitExtCat X`, isomorphism
classes of split extensions `SplExtObj B X` and their contravariant pullback change-of-base functor
`splExtFunctor X : Cᵒᵖ ⥤ Type (max u v)`, the contravariant internal-action functor
`actFunctor X : Cᵒᵖ ⥤ Type (max u v)` via base change on the Bourn--Janelidze monad `bFlatMonad B`,
and the Borceux--Janelidze--Kelly Monadicity Theorem establishing that in any semi-abelian category
`C`, the Eilenberg--Moore comparison functor `PtCat.bFlatComparison B : PtCat B ⥤ BFlatAction B` is
an equivalence of categories, inducing a natural isomorphism `actFunctor X ≅ splExtFunctor X`.

## Main declarations
- `CategoryTheory.SplitExtCat`, `CategoryTheory.SplitExtCat.Hom`: split extensions with fixed kernel
  `X` and their morphisms fixing `X`.
- `CategoryTheory.SplExtObj`, `CategoryTheory.SplExtObj.pullbackMap`,
  `CategoryTheory.splExtFunctor`: isomorphism classes of split extensions of `B` by `X` and the
  contravariant split-extension functor `Cᵒᵖ ⥤ Type (max u v)`.
- `CategoryTheory.bFlatBaseChange`, `CategoryTheory.BFlatActionObj`, `CategoryTheory.actFunctor`:
  contravariant base change on `bFlatMonad` and the internal-action functor `Cᵒᵖ ⥤ Type (max u v)`.
- `CategoryTheory.IsSemiAbelian.monadicRightAdjointKerFunctor`,
  `CategoryTheory.IsSemiAbelian.isEquivalence_bFlatComparison`:
  Borceux--Janelidze--Kelly monadicity of `PtCat.kerFunctor B` in semi-abelian categories.
- `CategoryTheory.SplExtObj.equivBFlatActionObj`, `CategoryTheory.actIsoSplExt`,
  `CategoryTheory.SplExtObj.nontrivial_multiplicative_int`,
  `CategoryTheory.BFlatActionObj.nontrivial_multiplicative_int`: natural bijection
  `SplExtObj B X ≃ BFlatActionObj B X`, natural isomorphism `actFunctor X ≅ splExtFunctor X`, and
  nontriviality witnesses on `GrpCat.of (Multiplicative ℤ)`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Opposite

namespace CategoryTheory
universe v u

attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc
  pullback.lift_snd_assoc kernel.lift_ι kernel.lift_ι_assoc
  coprod.inl_desc coprod.inr_desc coprod.inl_desc_assoc coprod.inr_desc_assoc

section SplitExtensionsFixedKernel
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- An object of `SplitExtCat X` is a split extension $0 \to X \xrightarrow{k} A \rightleftarrows B
\to 0$ in `C` with fixed kernel object `X`. -/
@[ext]
structure SplitExtCat (X : C) where
  /-- The middle object $A$ of the split extension. -/
  A : C
  /-- The base (quotient) object $B$ of the split extension. -/
  B : C
  /-- The kernel monomorphism $k : X \to A$. -/
  k : X ⟶ A
  /-- The split epimorphism projection $\alpha : A \to B$. -/
  α : A ⟶ B
  /-- The splitting section $\beta : B \to A$. -/
  β : B ⟶ A
  /-- The zero-composition law `k ≫ α = 0`. -/
  w : k ≫ α = 0 := by cat_disch
  /-- The morphism `k` is a kernel of `α`. -/
  isKernel : IsLimit (KernelFork.ofι k w)
  /-- The morphism `β` is a section of `α`. -/
  sec : β ≫ α = 𝟙 B := by cat_disch

attribute [reassoc (attr := simp)] SplitExtCat.w SplitExtCat.sec

namespace SplitExtCat
variable {X : C}

/-- Convert `E : SplitExtCat X` to a bundled `SplitShortExact C` sequence with kernel `X`. -/
@[simps]
def toSplitShortExact (E : SplitExtCat X) : SplitShortExact C :=
  { K := X, A := E.A, B := E.B, k := E.k, f := E.α, s := E.β, w := E.w, isKernel := E.isKernel,
    sec := E.sec }

/-- Construct an object of `SplitExtCat S.K` from any `S : SplitShortExact C`. -/
@[simps]
def ofSplitShortExact (S : SplitShortExact C) : SplitExtCat S.K :=
  { A := S.A, B := S.B, k := S.k, α := S.f, β := S.s, w := S.w, isKernel := S.isKernel,
    sec := S.sec }

/-- Convert `E : SplitExtCat X` to its underlying point `(E.A, E.α, E.β) : PtCat E.B`. -/
@[simps]
def toPtCat (E : SplitExtCat X) : PtCat E.B := { obj := E.A, p := E.α, s := E.β, sec := E.sec }

/-- Every `E : SplitExtCat X` satisfies `IsSplitShortExact E.k E.α E.β`. -/
lemma isSplitShortExact (E : SplitExtCat X) : IsSplitShortExact E.k E.α E.β :=
  E.toSplitShortExact.isSplitShortExact

/-- The kernel morphism `E.k` of a split extension `E` is a monomorphism. -/
lemma mono_k (E : SplitExtCat X) : Mono E.k := E.toSplitShortExact.mono_k

/-- The section `E.β` of a split extension `E` is a monomorphism. -/
lemma mono_β (E : SplitExtCat X) : Mono E.β := E.toSplitShortExact.mono_s

/-- Lift `g : W ⟶ E.A` satisfying `g ≫ E.α = 0` to `W ⟶ X`. -/
def lift (E : SplitExtCat X) {W : C} (g : W ⟶ E.A) (hg : g ≫ E.α = 0) : W ⟶ X :=
  E.toSplitShortExact.lift g hg

lemma lift_def (E : SplitExtCat X) {W : C} (g : W ⟶ E.A) (hg : g ≫ E.α = 0) :
    E.lift g hg = E.toSplitShortExact.lift g hg := rfl

@[reassoc (attr := simp)]
lemma lift_k (E : SplitExtCat X) {W : C} (g : W ⟶ E.A) (hg : g ≫ E.α = 0) :
    E.lift g hg ≫ E.k = g :=
  E.toSplitShortExact.lift_k g hg

/-- Morphisms into `X` are determined by postcomposition with the kernel monomorphism `E.k`. -/
lemma hom_ext_k (E : SplitExtCat X) {W : C} {u v : W ⟶ X} (h : u ≫ E.k = v ≫ E.k) : u = v :=
  E.toSplitShortExact.hom_ext_k h

/-- A morphism in `SplitExtCat X` from `E₁` to `E₂` is a pair `(θ : E₁.A ⟶ E₂.A, g : E₁.B ⟶ E₂.B)`
forming a morphism of split extensions with `𝟙 X` on the kernel. -/
@[ext]
structure Hom (E₁ E₂ : SplitExtCat X) where
  /-- The morphism on middle objects `E₁.A ⟶ E₂.A`. -/
  θ : E₁.A ⟶ E₂.A
  /-- The morphism on base objects `E₁.B ⟶ E₂.B`. -/
  g : E₁.B ⟶ E₂.B
  /-- Compatibility with kernel morphisms: `E₁.k ≫ θ = E₂.k`. -/
  comm_k : E₁.k ≫ θ = E₂.k := by cat_disch
  /-- Compatibility with projections: `θ ≫ E₂.α = E₁.α ≫ g`. -/
  comm_α : θ ≫ E₂.α = E₁.α ≫ g := by cat_disch
  /-- Compatibility with sections: `g ≫ E₂.β = E₁.β ≫ θ`. -/
  comm_β : g ≫ E₂.β = E₁.β ≫ θ := by cat_disch

attribute [reassoc (attr := simp)] Hom.comm_k Hom.comm_α Hom.comm_β

variable (X) in
/-- Split extensions in `C` with fixed kernel `X` form a category. -/
@[simps (attr := simp, defeq)]
instance instCategory : Category (SplitExtCat X) where
  Hom := Hom
  id E := ⟨𝟙 E.A, 𝟙 E.B, by simp, by simp, by simp⟩
  comp φ ψ := ⟨φ.θ ≫ ψ.θ, φ.g ≫ ψ.g, by simp, by simp, by simp⟩

/-- Convert a morphism in `SplitExtCat X` to a morphism of `SplitShortExact C` with `τK = 𝟙 X`. -/
@[simps]
def Hom.toSplitShortExactHom {E₁ E₂ : SplitExtCat X} (φ : E₁ ⟶ E₂) :
    E₁.toSplitShortExact ⟶ E₂.toSplitShortExact :=
  { τK := 𝟙 X, τA := φ.θ, τB := φ.g, comm_k := by dsimp [toSplitShortExact]; rw [id_comp, φ.comm_k],
    comm_f := φ.comm_α, comm_s := φ.comm_β }

/-- Base projection functor `SplitExtCat X ⥤ C` sending `E` to `E.B` and `φ` to `φ.g`. -/
@[simps]
def baseFunctor (X : C) : SplitExtCat X ⥤ C where
  obj E := E.B
  map φ := φ.g

/-- In a category with zero morphisms and equalizers satisfying `IsProtomodular C`, a morphism in
`SplitExtCat X` is uniquely determined by its base component `g`. -/
lemma Hom.ext_of_isProtomodular [HasEqualizers C] (hC : IsProtomodular C)
    {E₁ E₂ : SplitExtCat X} {φ₁ φ₂ : E₁ ⟶ E₂} (hg : φ₁.g = φ₂.g) : φ₁ = φ₂ := by
  refine Hom.ext (E₁.toSplitShortExact.hom_ext_of_isProtomodular hC ?_ ?_) hg
  · dsimp [toSplitShortExact]; rw [φ₁.comm_k, φ₂.comm_k]
  · dsimp [toSplitShortExact]; rw [← φ₁.comm_β, ← φ₂.comm_β, hg]

/-- In a category with zero morphisms and equalizers satisfying `IsProtomodular C`, the base
projection functor `SplitExtCat.baseFunctor X` is faithful. -/
lemma baseFunctor_faithful [HasEqualizers C] (hC : IsProtomodular C) (X : C) :
    (baseFunctor X).Faithful where
  map_injective h := Hom.ext_of_isProtomodular hC h

/-- Construct an isomorphism in `SplitExtCat X` from component isomorphisms `eA : E₁.A ≅ E₂.A` and
`eB : E₁.B ≅ E₂.B` commuting with `k`, `α`, and `β`. -/
@[simps]
def isoMk {E₁ E₂ : SplitExtCat X} (eA : E₁.A ≅ E₂.A) (eB : E₁.B ≅ E₂.B)
    (hk : E₁.k ≫ eA.hom = E₂.k := by cat_disch)
    (hα : eA.hom ≫ E₂.α = E₁.α ≫ eB.hom := by cat_disch)
    (hβ : eB.hom ≫ E₂.β = E₁.β ≫ eA.hom := by cat_disch) : E₁ ≅ E₂ where
  hom := ⟨eA.hom, eB.hom, hk, hα, hβ⟩
  inv := ⟨eA.inv, eB.inv, by rw [Iso.comp_inv_eq, hk],
    by rw [Iso.inv_comp_eq, ← assoc, hα, assoc, eB.hom_inv_id, comp_id],
    by rw [Iso.inv_comp_eq, ← assoc, hβ, assoc, eA.hom_inv_id, comp_id]⟩
  hom_inv_id := Hom.ext (by simp) (by simp)
  inv_hom_id := Hom.ext (by simp) (by simp)

/-- In a category with zero morphisms satisfying `IsProtomodular C`, any morphism `φ : E₁ ⟶ E₂` in
`SplitExtCat X` whose base component `φ.g` is an isomorphism is itself an isomorphism. -/
lemma isIso_of_isIso_g_of_isProtomodular (hC : IsProtomodular C) {E₁ E₂ : SplitExtCat X}
    (φ : E₁ ⟶ E₂) [IsIso φ.g] : IsIso φ := by
  have : IsIso φ.toSplitShortExactHom.τK := inferInstanceAs (IsIso (𝟙 X))
  have : IsIso φ.toSplitShortExactHom.τB := inferInstanceAs (IsIso φ.g)
  have : IsIso φ.θ := SplitShortExact.isIso_τA_of_isProtomodular hC φ.toSplitShortExactHom
  have hIso := (isoMk (asIso φ.θ) (asIso φ.g) φ.comm_k φ.comm_α φ.comm_β).isIso_hom
  have heq : (isoMk (asIso φ.θ) (asIso φ.g) φ.comm_k φ.comm_α φ.comm_β).hom = φ :=
    Hom.ext rfl rfl
  rwa [heq] at hIso

/-- In a category with zero morphisms and pullbacks satisfying `IsProtomodular C`, the right-hand
square `(φ.θ, E₁.α, E₂.α, φ.g)` of any morphism `φ` in `SplitExtCat X` is a pullback square. -/
lemma Hom.isPullback_of_isProtomodular [HasPullbacks C] (hC : IsProtomodular C)
    {E₁ E₂ : SplitExtCat X} (φ : E₁ ⟶ E₂) : IsPullback φ.θ E₁.α E₂.α φ.g := by
  have : IsIso φ.toSplitShortExactHom.τK := inferInstanceAs (IsIso (𝟙 X))
  exact φ.toSplitShortExactHom.isPullback_of_isIso_τK_of_isProtomodular hC

/-- Pulling back `E : SplitExtCat X` along `f : B' ⟶ E.B` yields a split extension over `B'` with
kernel `X`. -/
@[simps]
noncomputable def pullbackAlong [HasPullbacks C] (E : SplitExtCat X) {B' : C} (f : B' ⟶ E.B) :
    SplitExtCat X :=
  { A := pullback E.α f, B := B', k := pullback.lift E.k 0 (by simp), α := pullback.snd E.α f,
    β := pullback.lift (f ≫ E.β) (𝟙 B') (by simp), w := pullback.lift_snd _ _ _,
    isKernel := (E.toSplitShortExact.pullbackAlong f).isKernel, sec := pullback.lift_snd _ _ _ }

/-- Canonical projection morphism `E.pullbackAlong f ⟶ E` in `SplitExtCat X` over `f : B' ⟶ E.B`. -/
@[simps]
noncomputable def pullbackHom [HasPullbacks C] (E : SplitExtCat X) {B' : C} (f : B' ⟶ E.B) :
    E.pullbackAlong f ⟶ E :=
  { θ := pullback.fst E.α f, g := f, comm_k := pullback.lift_fst _ _ _,
    comm_α := pullback.condition, comm_β := (pullback.lift_fst _ _ _).symm }

/-- Universal property of `E.pullbackAlong f`: any morphism `φ : E' ⟶ E` in `SplitExtCat X` whose
base component factors as `φ.g = h ≫ f` lifts to a morphism `E' ⟶ E.pullbackAlong f` over `h`. -/
@[simps]
noncomputable def pullbackLift [HasPullbacks C] {E' E : SplitExtCat X} (φ : E' ⟶ E)
    {B' : C} (f : B' ⟶ E.B) (h : E'.B ⟶ B') (hh : φ.g = h ≫ f) :
    E' ⟶ E.pullbackAlong f where
  θ := pullback.lift φ.θ (E'.α ≫ h) (by rw [φ.comm_α, hh, assoc])
  g := h
  comm_k := by dsimp [pullbackAlong]; exact pullback.hom_ext (by simp) (by simp)
  comm_α := pullback.lift_snd _ _ _
  comm_β := by dsimp [pullbackAlong]; exact pullback.hom_ext (by simp [← φ.comm_β, hh]) (by simp)

@[reassoc (attr := simp)]
lemma pullbackLift_comp_pullbackHom [HasPullbacks C] {E' E : SplitExtCat X} (φ : E' ⟶ E)
    {B' : C} (f : B' ⟶ E.B) (h : E'.B ⟶ B') (hh : φ.g = h ≫ f) :
    pullbackLift φ f h hh ≫ E.pullbackHom f = φ :=
  Hom.ext (pullback.lift_fst _ _ _) hh.symm

end SplitExtCat
end SplitExtensionsFixedKernel

section SplitExtFunctor
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- A split extension of a fixed base object `B : C` by a fixed kernel object `X : C`: a diagram
$0 \to X \xrightarrow{k} A \rightleftarrows B \to 0$ with `k = ker(α)` and `β ≫ α = 𝟙 B`. -/
@[ext]
structure SplitExtOverCat (B X : C) where
  /-- The middle object $A$ of the split extension of $B$ by $X$. -/
  A : C
  /-- The kernel monomorphism $k : X \to A$. -/
  k : X ⟶ A
  /-- The split epimorphism projection $\alpha : A \to B$. -/
  α : A ⟶ B
  /-- The splitting section $\beta : B \to A$. -/
  β : B ⟶ A
  /-- The zero-composition law `k ≫ α = 0`. -/
  w : k ≫ α = 0 := by cat_disch
  /-- The morphism `k` is a kernel of `α`. -/
  isKernel : IsLimit (KernelFork.ofι k w)
  /-- The morphism `β` is a section of `α`. -/
  sec : β ≫ α = 𝟙 B := by cat_disch

attribute [reassoc (attr := simp)] SplitExtOverCat.w SplitExtOverCat.sec

namespace SplitExtOverCat

/-- Convert `E : SplitExtOverCat B X` to `SplitExtCat X` with base `B`. -/
abbrev toSplitExtCat {B X : C} (E : SplitExtOverCat B X) : SplitExtCat X :=
  { A := E.A, B := B, k := E.k, α := E.α, β := E.β, w := E.w, isKernel := E.isKernel, sec := E.sec }

/-- Construct an object of `SplitExtOverCat E.B X` from `E : SplitExtCat X`. -/
abbrev ofSplitExtCat {X : C} (E : SplitExtCat X) : SplitExtOverCat E.B X :=
  { A := E.A, k := E.k, α := E.α, β := E.β, w := E.w, isKernel := E.isKernel, sec := E.sec }

/-- Convert `E : SplitExtOverCat B X` to its underlying point `(E.A, E.α, E.β) : PtCat B`. -/
abbrev toPtCat {B X : C} (E : SplitExtOverCat B X) : PtCat B :=
  { obj := E.A, p := E.α, s := E.β, sec := E.sec }

/-- A morphism in `SplitExtOverCat B X` fixing both `X` and `B`. -/
@[ext]
structure Hom {B X : C} (E₁ E₂ : SplitExtOverCat B X) where
  /-- The underlying morphism `E₁.A ⟶ E₂.A` in `C`. -/
  θ : E₁.A ⟶ E₂.A
  /-- Compatibility with kernel morphisms: `E₁.k ≫ θ = E₂.k`. -/
  comm_k : E₁.k ≫ θ = E₂.k := by cat_disch
  /-- Compatibility with projections: `θ ≫ E₂.α = E₁.α`. -/
  comm_α : θ ≫ E₂.α = E₁.α := by cat_disch
  /-- Compatibility with sections: `E₁.β ≫ θ = E₂.β`. -/
  comm_β : E₁.β ≫ θ = E₂.β := by cat_disch

attribute [reassoc (attr := simp)] Hom.comm_k Hom.comm_α Hom.comm_β

/-- Split extensions of `B` by `X` form a category under morphisms fixing `X` and `B`. -/
@[simps]
instance instCategory (B X : C) : Category (SplitExtOverCat B X) where
  Hom := Hom
  id E := ⟨𝟙 E.A, by simp, by simp, by simp⟩
  comp φ ψ := ⟨φ.θ ≫ ψ.θ, by simp, by simp, by simp⟩

/-- Convert a morphism in `SplitExtOverCat B X` to a morphism in `SplitExtCat X` with `g = 𝟙 B`. -/
@[simps]
def Hom.toSplitExtCatHom {B X : C} {E₁ E₂ : SplitExtOverCat B X} (φ : E₁ ⟶ E₂) :
    E₁.toSplitExtCat ⟶ E₂.toSplitExtCat :=
  { θ := φ.θ, g := 𝟙 B, comm_k := φ.comm_k, comm_α := by rw [comp_id, φ.comm_α],
    comm_β := by rw [id_comp, φ.comm_β] }

/-- Construct an isomorphism in `SplitExtOverCat B X` from `e : E₁.A ≅ E₂.A` commuting with `k`,
`α`, and `β`. -/
@[simps]
def isoMk {B X : C} {E₁ E₂ : SplitExtOverCat B X} (e : E₁.A ≅ E₂.A)
    (hk : E₁.k ≫ e.hom = E₂.k := by cat_disch)
    (hα : e.hom ≫ E₂.α = E₁.α := by cat_disch)
    (hβ : E₁.β ≫ e.hom = E₂.β := by cat_disch) : E₁ ≅ E₂ where
  hom := ⟨e.hom, hk, hα, hβ⟩
  inv := ⟨e.inv, by rw [Iso.comp_inv_eq, hk], by rw [Iso.inv_comp_eq, hα],
    by rw [Iso.comp_inv_eq, hβ]⟩
  hom_inv_id := Hom.ext (by simp)
  inv_hom_id := Hom.ext (by simp)

/-- In a category with zero morphisms satisfying `IsProtomodular C`, every morphism in
`SplitExtOverCat B X` is an isomorphism. -/
lemma isIso_of_isProtomodular (hC : IsProtomodular C) {B X : C} {E₁ E₂ : SplitExtOverCat B X}
    (φ : E₁ ⟶ E₂) : IsIso φ := by
  have : IsIso φ.toSplitExtCatHom.g := inferInstanceAs (IsIso (𝟙 B))
  have : IsIso φ.toSplitExtCatHom := SplitExtCat.isIso_of_isIso_g_of_isProtomodular hC _
  have : IsIso φ.θ := ⟨⟨(inv φ.toSplitExtCatHom).θ,
    congr_arg SplitExtCat.Hom.θ (IsIso.hom_inv_id φ.toSplitExtCatHom),
    congr_arg SplitExtCat.Hom.θ (IsIso.inv_hom_id φ.toSplitExtCatHom)⟩⟩
  have hIso := (isoMk (asIso φ.θ) φ.comm_k φ.comm_α φ.comm_β).isIso_hom
  have heq : (isoMk (asIso φ.θ) φ.comm_k φ.comm_α φ.comm_β).hom = φ := Hom.ext rfl
  rwa [heq] at hIso

/-- In a category with zero morphisms and equalizers satisfying `IsProtomodular C`, there is at most
one morphism between any two objects of `SplitExtOverCat B X`. -/
lemma subsingleton_hom_of_isProtomodular [HasEqualizers C] (hC : IsProtomodular C) {B X : C}
    (E₁ E₂ : SplitExtOverCat B X) : Subsingleton (E₁ ⟶ E₂) :=
  ⟨fun φ₁ φ₂ ↦ by
    have h : φ₁.toSplitExtCatHom = φ₂.toSplitExtCatHom :=
      SplitExtCat.Hom.ext_of_isProtomodular hC
        (rfl : φ₁.toSplitExtCatHom.g = φ₂.toSplitExtCatHom.g)
    exact Hom.ext (congr_arg SplitExtCat.Hom.θ h)⟩

/-- Object-level pullback of `E : SplitExtOverCat B X` along `f : B' ⟶ B`. -/
noncomputable abbrev pullbackObj [HasPullbacks C] {B' B X : C} (f : B' ⟶ B)
    (E : SplitExtOverCat B X) : SplitExtOverCat B' X :=
  { A := pullback E.α f, k := pullback.lift E.k 0 (by simp), α := pullback.snd E.α f,
    β := pullback.lift (f ≫ E.β) (𝟙 B') (by simp), w := pullback.lift_snd _ _ _,
    isKernel := (E.toSplitExtCat.toSplitShortExact.pullbackAlong f).isKernel,
    sec := pullback.lift_snd _ _ _ }

/-- Pullback change-of-base functor `SplitExtOverCat B X ⥤ SplitExtOverCat B' X` along
`f : B' ⟶ B`. -/
@[simps]
noncomputable def pullbackFunctor [HasPullbacks C] {B' B : C} (f : B' ⟶ B) (X : C) :
    SplitExtOverCat B X ⥤ SplitExtOverCat B' X where
  obj E := pullbackObj f E
  map {E₁ E₂} φ :=
    { θ := pullback.lift (pullback.fst E₁.α f ≫ φ.θ) (pullback.snd E₁.α f)
        (by rw [assoc, φ.comm_α, pullback.condition])
      comm_k := pullback.hom_ext (by simp) (by simp)
      comm_α := pullback.lift_snd _ _ _
      comm_β := pullback.hom_ext (by simp) (by simp) }
  map_id _ := Hom.ext (pullback.hom_ext (by simp) (by simp))
  map_comp _ _ := Hom.ext (pullback.hom_ext (by simp) (by simp))

/-- Canonical morphism `(pullbackObj f E).toSplitExtCat ⟶ E.toSplitExtCat` over `f`. -/
@[simps]
noncomputable def pullbackToSplitExtCatHom [HasPullbacks C] {B' B X : C} (f : B' ⟶ B)
    (E : SplitExtOverCat B X) : (pullbackObj f E).toSplitExtCat ⟶ E.toSplitExtCat :=
  { θ := pullback.fst E.α f, g := f, comm_k := pullback.lift_fst _ _ _,
    comm_α := pullback.condition, comm_β := (pullback.lift_fst _ _ _).symm }

/-- Canonical isomorphism `pullbackObj (𝟙 B) E ≅ E` in `SplitExtOverCat B X`. -/
@[simps]
noncomputable def pullbackIdIso [HasPullbacks C] {B X : C} (E : SplitExtOverCat B X) :
    pullbackObj (𝟙 B) E ≅ E where
  hom := ⟨pullback.fst E.α (𝟙 B), pullback.lift_fst _ _ _,
    by rw [pullback.condition, comp_id], by simp⟩
  inv := ⟨pullback.lift (𝟙 E.A) E.α (by simp),
    pullback.hom_ext (by simp) (by simp),
    pullback.lift_snd _ _ _,
    pullback.hom_ext (by simp) (by simp)⟩
  hom_inv_id := Hom.ext (pullback.hom_ext (by simp)
    (by dsimp; rw [assoc, pullback.lift_snd, pullback.condition, comp_id, id_comp]))
  inv_hom_id := Hom.ext (by simp)

/-- Natural isomorphism `pullbackFunctor (𝟙 B) X ≅ 𝟭 (SplitExtOverCat B X)`. -/
noncomputable def pullbackFunctorIdIso [HasPullbacks C] (B X : C) :
    pullbackFunctor (𝟙 B) X ≅ 𝟭 (SplitExtOverCat B X) :=
  NatIso.ofComponents pullbackIdIso (fun _ ↦ Hom.ext (by dsimp [pullbackFunctor]; simp))

/-- Canonical isomorphism `pullbackObj (g ≫ f) E ≅ pullbackObj g (pullbackObj f E)` in
`SplitExtOverCat B'' X`. -/
@[simps]
noncomputable def pullbackCompIso [HasPullbacks C] {B'' B' B X : C}
    (g : B'' ⟶ B') (f : B' ⟶ B) (E : SplitExtOverCat B X) :
    pullbackObj (g ≫ f) E ≅ pullbackObj g (pullbackObj f E) where
  hom :=
    { θ := pullback.lift
        (pullback.lift (pullback.fst E.α (g ≫ f)) (pullback.snd E.α (g ≫ f) ≫ g)
          (by rw [pullback.condition, assoc]))
        (pullback.snd E.α (g ≫ f)) (by simp)
      comm_k := pullback.hom_ext (pullback.hom_ext (by simp) (by simp)) (by simp)
      comm_α := pullback.lift_snd _ _ _
      comm_β := pullback.hom_ext (pullback.hom_ext (by simp) (by simp)) (by simp) }
  inv :=
    { θ := pullback.lift
        (pullback.fst (pullback.snd E.α f) g ≫ pullback.fst E.α f)
        (pullback.snd (pullback.snd E.α f) g)
        (by rw [assoc, pullback.condition, ← assoc, pullback.condition, assoc])
      comm_k := pullback.hom_ext (by simp) (by simp)
      comm_α := pullback.lift_snd _ _ _
      comm_β := pullback.hom_ext (by simp) (by simp) }
  hom_inv_id := Hom.ext (pullback.hom_ext (by simp) (by simp))
  inv_hom_id := Hom.ext (pullback.hom_ext
    (pullback.hom_ext (by simp) (by simp [pullback.condition]))
    (by simp))

/-- Natural isomorphism `pullbackFunctor (g ≫ f) X ≅ pullbackFunctor f X ⋙ pullbackFunctor g X`. -/
noncomputable def pullbackFunctorCompIso [HasPullbacks C] {B'' B' B : C}
    (g : B'' ⟶ B') (f : B' ⟶ B) (X : C) :
    pullbackFunctor (g ≫ f) X ≅ pullbackFunctor f X ⋙ pullbackFunctor g X :=
  NatIso.ofComponents (pullbackCompIso g f)
    (fun _ ↦ Hom.ext (by
      dsimp [pullbackFunctor]
      exact pullback.hom_ext (pullback.hom_ext (by simp) (by simp)) (by simp)))

end SplitExtOverCat

/-- Setoid on `SplitExtOverCat B X` identifying two split extensions of `B` by `X` when they are
isomorphic in `SplitExtOverCat B X` (i.e., via an isomorphism fixing `X` and `B`). -/
def splitExtOverSetoid (B X : C) : Setoid (SplitExtOverCat B X) where
  r E₁ E₂ := Nonempty (E₁ ≅ E₂)
  iseqv := ⟨fun E ↦ ⟨Iso.refl E⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁ ≪≫ e₂⟩⟩

@[simp, grind =]
lemma splitExtOverSetoid_r_iff {B X : C} (E₁ E₂ : SplitExtOverCat B X) :
    (splitExtOverSetoid B X).r E₁ E₂ ↔ Nonempty (E₁ ≅ E₂) := Iff.rfl

/-- The type `SplExtObj B X` of isomorphism classes of split extensions of `B` by `X` in `C`. -/
def SplExtObj (B X : C) : Type (max u v) := Quotient (splitExtOverSetoid B X)

/-- Definitional unfolding of `CategoryTheory.SplExtObj`. -/
lemma splExtObj_def (B X : C) : SplExtObj B X = Quotient (splitExtOverSetoid B X) := rfl

namespace SplExtObj

/-- Isomorphism class in `SplExtObj B X` of `E : SplitExtOverCat B X`. -/
def mk {B X : C} (E : SplitExtOverCat B X) : SplExtObj B X :=
  Quotient.mk (splitExtOverSetoid B X) E

/-- Definitional unfolding of `CategoryTheory.SplExtObj.mk`. -/
lemma mk_def {B X : C} (E : SplitExtOverCat B X) : mk E = Quotient.mk (splitExtOverSetoid B X) E :=
  rfl

/-- Isomorphism class in `SplExtObj E.B X` of `E : SplitExtCat X`. -/
def ofSplitExtCat {X : C} (E : SplitExtCat X) : SplExtObj E.B X :=
  mk (SplitExtOverCat.ofSplitExtCat E)

/-- Definitional unfolding of `CategoryTheory.SplExtObj.ofSplitExtCat`. -/
lemma ofSplitExtCat_def {X : C} (E : SplitExtCat X) :
    ofSplitExtCat E = mk (SplitExtOverCat.ofSplitExtCat E) := rfl

/-- Induction principle for predicates on `SplExtObj B X`. -/
@[elab_as_elim]
lemma ind {B X : C} {motive : SplExtObj B X → Prop}
    (h : ∀ E : SplitExtOverCat B X, motive (mk E)) (x : SplExtObj B X) : motive x :=
  Quotient.ind h x

/-- Two split extensions `E₁, E₂ : SplitExtOverCat B X` define the same class in `SplExtObj B X` if
and only if they are isomorphic in `SplitExtOverCat B X`. -/
@[simp, grind =]
lemma mk_eq_mk_iff {B X : C} {E₁ E₂ : SplitExtOverCat B X} : mk E₁ = mk E₂ ↔ Nonempty (E₁ ≅ E₂) :=
  Quotient.eq (r := splitExtOverSetoid B X)

/-- In a category with zero morphisms satisfying `IsProtomodular C`, two split extensions
`E₁, E₂ : SplitExtOverCat B X` define the same class in `SplExtObj B X` if and only if there exists
a morphism `E₁ ⟶ E₂` in `SplitExtOverCat B X`. -/
lemma mk_eq_mk_iff_nonempty_hom_of_isProtomodular (hC : IsProtomodular C) {B X : C}
    {E₁ E₂ : SplitExtOverCat B X} : mk E₁ = mk E₂ ↔ Nonempty (E₁ ⟶ E₂) := by
  rw [mk_eq_mk_iff]
  exact ⟨fun ⟨e⟩ ↦ ⟨e.hom⟩, fun ⟨φ⟩ ↦
    let _ := SplitExtOverCat.isIso_of_isProtomodular hC φ
    ⟨asIso φ⟩⟩

/-- In a category with zero morphisms and pullbacks satisfying `IsProtomodular C`, a morphism
`φ : E₁ ⟶ E₂` in `SplitExtCat X` exhibits `E₁` as isomorphic over `E₁.B` to the pullback of `E₂`
along `φ.g`. -/
noncomputable def isoPullbackOfHom [HasPullbacks C] (hC : IsProtomodular C) {X : C}
    {E₁ E₂ : SplitExtCat X} (φ : E₁ ⟶ E₂) :
    SplitExtOverCat.ofSplitExtCat E₁ ≅
      SplitExtOverCat.pullbackObj φ.g (SplitExtOverCat.ofSplitExtCat E₂) := by
  let ψ : SplitExtOverCat.ofSplitExtCat E₁ ⟶
      SplitExtOverCat.pullbackObj φ.g (SplitExtOverCat.ofSplitExtCat E₂) :=
    { θ := pullback.lift φ.θ E₁.α φ.comm_α
      comm_k := pullback.hom_ext (by simp) (by simp)
      comm_α := pullback.lift_snd _ _ _
      comm_β := pullback.hom_ext
        (by dsimp; rw [assoc, pullback.lift_fst, pullback.lift_fst, φ.comm_β])
        (by simp) }
  have : IsIso ψ := SplitExtOverCat.isIso_of_isProtomodular hC ψ
  exact asIso ψ

/-- Pullback change-of-base map `f* : SplExtObj B X → SplExtObj B' X` along `f : B' ⟶ B`. -/
noncomputable def pullbackMap [HasPullbacks C] {B' B : C} (f : B' ⟶ B) (X : C) :
    SplExtObj B X → SplExtObj B' X :=
  @Quotient.lift _ _ (splitExtOverSetoid B X)
    (fun E ↦ mk (SplitExtOverCat.pullbackObj f E))
    (fun _ _ ⟨e⟩ ↦ mk_eq_mk_iff.mpr ⟨(SplitExtOverCat.pullbackFunctor f X).mapIso e⟩)

/-- Definitional unfolding of `CategoryTheory.SplExtObj.pullbackMap`. -/
lemma pullbackMap_def [HasPullbacks C] {B' B : C} (f : B' ⟶ B) (X : C) :
    pullbackMap f X = @Quotient.lift _ _ (splitExtOverSetoid B X)
      (fun E ↦ mk (SplitExtOverCat.pullbackObj f E))
      (fun _ _ ⟨e⟩ ↦ mk_eq_mk_iff.mpr ⟨(SplitExtOverCat.pullbackFunctor f X).mapIso e⟩) := rfl

@[simp, grind =]
lemma pullbackMap_mk [HasPullbacks C] {B' B X : C} (f : B' ⟶ B) (E : SplitExtOverCat B X) :
    pullbackMap f X (mk E) = mk (SplitExtOverCat.pullbackObj f E) := rfl

@[simp, grind =]
lemma pullbackMap_id [HasPullbacks C] {B X : C} (x : SplExtObj B X) :
    pullbackMap (𝟙 B) X x = x :=
  ind (fun E ↦ mk_eq_mk_iff.mpr ⟨SplitExtOverCat.pullbackIdIso E⟩) x

@[simp, grind =]
lemma pullbackMap_comp [HasPullbacks C] {B'' B' B X : C} (g : B'' ⟶ B') (f : B' ⟶ B)
    (x : SplExtObj B X) :
    pullbackMap (g ≫ f) X x = pullbackMap g X (pullbackMap f X x) :=
  ind (fun E ↦ mk_eq_mk_iff.mpr ⟨SplitExtOverCat.pullbackCompIso g f E⟩) x

/-- In a category with zero morphisms and pullbacks satisfying `IsProtomodular C`, two split
extensions `E₁ : SplitExtCat X` and `E₂ : SplitExtOverCat B X` admit a morphism `φ : E₁ ⟶ E₂` over
`f : E₁.B ⟶ B` if and only if `ofSplitExtCat E₁ = pullbackMap f X (mk E₂)`. -/
lemma ofSplitExtCat_eq_pullbackMap_mk_iff_of_isProtomodular [HasPullbacks C]
    (hC : IsProtomodular C) {X : C} {E₁ : SplitExtCat X} {B : C} (E₂ : SplitExtOverCat B X)
    (f : E₁.B ⟶ B) :
    ofSplitExtCat E₁ = pullbackMap f X (mk E₂) ↔
      ∃ φ : E₁ ⟶ E₂.toSplitExtCat, φ.g = f := by
  rw [ofSplitExtCat_def, pullbackMap_mk, mk_eq_mk_iff_nonempty_hom_of_isProtomodular hC]
  refine ⟨fun ⟨ψ⟩ ↦ ⟨ψ.toSplitExtCatHom ≫ SplitExtOverCat.pullbackToSplitExtCatHom f E₂, by simp⟩,
    fun ⟨φ, hf⟩ ↦ ?_⟩
  subst hf
  exact ⟨(isoPullbackOfHom hC φ).hom⟩

end SplExtObj

/-- The contravariant split-extension functor $\mathrm{SplExt}_C(-, X) : C^{\mathrm{op}} \to
\mathsf{Type}\,\max(u, v)$ sending `op B` to `SplExtObj B X` and `f.op` to pullback change-of-base
`SplExtObj.pullbackMap f X`. -/
@[simps]
noncomputable def splExtFunctor [HasPullbacks C] (X : C) : Cᵒᵖ ⥤ Type (max u v) where
  obj B := SplExtObj (unop B) X
  map f := TypeCat.ofHom (SplExtObj.pullbackMap f.unop X)
  map_id _ := ConcreteCategory.hom_ext _ _ SplExtObj.pullbackMap_id
  map_comp _ _ := ConcreteCategory.hom_ext _ _ (SplExtObj.pullbackMap_comp _ _)

end SplitExtFunctor

section InternalActionFunctor
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasBinaryCoproducts C] [HasKernels C]

/-- Induced base-change morphism $f \flat X : B' \flat X \to B \flat X$ for $f : B' \to B$,
uniquely characterized by `(bFlatMapLeft f X) ≫ bFlatκ B X = bFlatκ B' X ≫ coprod.map f (𝟙 X)`. -/
noncomputable def bFlatMapLeft {B' B : C} (f : B' ⟶ B) (X : C) :
    bFlatObj B' X ⟶ bFlatObj B X :=
  kernel.lift (bFlatProj B X) (bFlatκ B' X ≫ coprod.map f (𝟙 X))
    (by
      have hcomp : coprod.map f (𝟙 X) ≫ bFlatProj B X = bFlatProj B' X ≫ f :=
        coprod.hom_ext (by simp) (by simp)
      rw [assoc, hcomp, ← assoc, bFlatκ_bFlatProj, zero_comp])

/-- Defining compatibility of `CategoryTheory.bFlatMapLeft` with `bFlatκ`. -/
@[reassoc (attr := simp)]
lemma bFlatMapLeft_bFlatκ {B' B : C} (f : B' ⟶ B) (X : C) :
    bFlatMapLeft f X ≫ bFlatκ B X = bFlatκ B' X ≫ coprod.map f (𝟙 X) :=
  kernel.lift_ι _ _ _

/-- The canonical monomorphism `bFlatκ B X : bFlatObj B X ⟶ B ⨿ X` is monic. -/
instance bFlatκ_mono (B X : C) : Mono (bFlatκ B X) :=
  inferInstanceAs (Mono (kernel.ι (bFlatProj B X)))

@[simp, grind =]
lemma bFlatMapLeft_id (B X : C) : bFlatMapLeft (𝟙 B) X = 𝟙 (bFlatObj B X) := by
  rw [← cancel_mono (bFlatκ B X)]
  have hmap : coprod.map (𝟙 B) (𝟙 X) = 𝟙 (B ⨿ X) := coprod.hom_ext (by simp) (by simp)
  rw [bFlatMapLeft_bFlatκ, hmap, comp_id, id_comp]

@[simp, reassoc]
lemma bFlatMapLeft_comp {B'' B' B : C} (g : B'' ⟶ B') (f : B' ⟶ B) (X : C) :
    bFlatMapLeft (g ≫ f) X = bFlatMapLeft g X ≫ bFlatMapLeft f X := by
  rw [← cancel_mono (bFlatκ B X)]
  have hmap : coprod.map (g ≫ f) (𝟙 X) = coprod.map g (𝟙 X) ≫ coprod.map f (𝟙 X) :=
    coprod.hom_ext (by simp) (by simp)
  rw [bFlatMapLeft_bFlatκ, assoc, bFlatMapLeft_bFlatκ, bFlatMapLeft_bFlatκ_assoc, hmap]

/-- Canonical unit morphism $\eta^B_X : X \to B \flat X$ of `bFlatMonad B`, typed directly with
codomain `bFlatObj B X`. -/
noncomputable abbrev bFlatη (B X : C) : X ⟶ bFlatObj B X := (bFlatMonad B).η.app X

/-- Action $1_B \flat h : B \flat X \to B \flat Y$ of `bFlatMonad B` on a morphism `h : X ⟶ Y`,
typed directly between `bFlatObj B X` and `bFlatObj B Y`. -/
noncomputable abbrev bFlatMap (B : C) {X Y : C} (h : X ⟶ Y) : bFlatObj B X ⟶ bFlatObj B Y :=
  (bFlatMonad B).map h

/-- Canonical multiplication morphism $\mu^B_X : B \flat (B \flat X) \to B \flat X$ of
`bFlatMonad B`, typed directly between `bFlatObj B (bFlatObj B X)` and `bFlatObj B X`. -/
noncomputable abbrev bFlatμ (B X : C) : bFlatObj B (bFlatObj B X) ⟶ bFlatObj B X :=
  (bFlatMonad B).μ.app X

@[reassoc (attr := simp)]
lemma bFlatη_bFlatκ (B X : C) : bFlatη B X ≫ bFlatκ B X = coprod.inr :=
  kernel.lift_ι (bFlatProj B X) coprod.inr (inr_bFlatProj B X)

@[reassoc (attr := simp)]
lemma bFlatMap_bFlatκ (B : C) {X Y : C} (h : X ⟶ Y) :
    bFlatMap B h ≫ bFlatκ B Y = bFlatκ B X ≫ coprod.map (𝟙 B) h :=
  kernel.lift_ι (bFlatProj B Y) _ _

@[reassoc (attr := simp)]
lemma bFlatμ_bFlatκ (B X : C) :
    bFlatμ B X ≫ bFlatκ B X =
      bFlatκ B (bFlatObj B X) ≫ coprod.desc coprod.inl (bFlatκ B X) :=
  kernel.lift_ι (bFlatProj B X) _ _

/-- Naturality of `bFlatMapLeft f` with respect to morphisms `h : X ⟶ Y` in the second variable. -/
@[reassoc]
lemma bFlatMapLeft_naturality {B' B X Y : C} (f : B' ⟶ B) (h : X ⟶ Y) :
    bFlatMapLeft f X ≫ bFlatMap B h = bFlatMap B' h ≫ bFlatMapLeft f Y := by
  rw [← cancel_mono (bFlatκ B Y), assoc, bFlatMap_bFlatκ, bFlatMapLeft_bFlatκ_assoc,
    assoc, bFlatMapLeft_bFlatκ, bFlatMap_bFlatκ_assoc]
  congr 1
  exact coprod.hom_ext (by simp) (by simp)

@[reassoc]
lemma bFlatη_bFlatMapLeft {B' B : C} (f : B' ⟶ B) (X : C) :
    bFlatη B' X ≫ bFlatMapLeft f X = bFlatη B X := by
  rw [← cancel_mono (bFlatκ B X), assoc, bFlatMapLeft_bFlatκ, bFlatη_bFlatκ_assoc,
    coprod.inr_map, id_comp, bFlatη_bFlatκ]

@[reassoc]
lemma bFlatμ_bFlatMapLeft {B' B : C} (f : B' ⟶ B) (X : C) :
    bFlatμ B' X ≫ bFlatMapLeft f X =
      bFlatMap B' (bFlatMapLeft f X) ≫ bFlatMapLeft f (bFlatObj B X) ≫ bFlatμ B X := by
  rw [← cancel_mono (bFlatκ B X), assoc, bFlatMapLeft_bFlatκ, bFlatμ_bFlatκ_assoc,
    assoc, assoc, bFlatμ_bFlatκ, bFlatMapLeft_bFlatκ_assoc, bFlatMap_bFlatκ_assoc]
  congr 1
  exact coprod.hom_ext (by simp) (by simp)

/-- Contravariant monad morphism `bFlatMonad B' ⟶ bFlatMonad B` induced by `f : B' ⟶ B`. -/
@[simps]
noncomputable def bFlatBaseChange {B' B : C} (f : B' ⟶ B) : bFlatMonad B' ⟶ bFlatMonad B where
  app X := bFlatMapLeft f X
  naturality _ _ h := (bFlatMapLeft_naturality f h).symm
  app_η X := bFlatη_bFlatMapLeft f X
  app_μ X := (bFlatμ_bFlatMapLeft f X).trans (assoc _ _ _).symm

/-- An internal action of `B` on a fixed object `X` in `C`: a morphism `ξ : bFlatObj B X ⟶ X`
making `(X, ξ)` an Eilenberg--Moore algebra over `bFlatMonad B`. -/
@[ext]
structure BFlatActionObj (B X : C) where
  /-- The action morphism $\xi : B \flat X \to X$. -/
  ξ : bFlatObj B X ⟶ X
  /-- Unit law $\eta^B_X \circ \xi = 1_X$. -/
  unit : bFlatη B X ≫ ξ = 𝟙 X := by cat_disch
  /-- Associativity law $\mu^B_X \circ \xi = (1_B \flat \xi) \circ \xi$. -/
  assoc : bFlatμ B X ≫ ξ = bFlatMap B ξ ≫ ξ := by cat_disch

attribute [reassoc (attr := simp)] BFlatActionObj.unit
attribute [reassoc] BFlatActionObj.assoc

namespace BFlatActionObj

/-- Convert `a : BFlatActionObj B X` to an object of `(bFlatMonad B).Algebra` with carrier `X`. -/
@[simps]
def toAlgebra {B X : C} (a : BFlatActionObj B X) : (bFlatMonad B).Algebra where
  A := X
  a := a.ξ
  unit := a.unit
  assoc := a.assoc

/-- Pull back an internal action of `B` on `X` along `f : B' ⟶ B` via `bFlatBaseChange f`. -/
@[simps]
noncomputable def pullbackMap {B' B : C} (f : B' ⟶ B) {X : C} (a : BFlatActionObj B X) :
    BFlatActionObj B' X where
  ξ := bFlatMapLeft f X ≫ a.ξ
  unit := by rw [bFlatη_bFlatMapLeft_assoc, a.unit]
  assoc := by
    have hmap : bFlatMap B' (bFlatMapLeft f X ≫ a.ξ) =
        bFlatMap B' (bFlatMapLeft f X) ≫ bFlatMap B' a.ξ :=
      (bFlatMonad B').map_comp (bFlatMapLeft f X) a.ξ
    rw [bFlatμ_bFlatMapLeft_assoc, a.assoc, hmap, Category.assoc, bFlatMapLeft_naturality_assoc]

@[simp, grind =]
lemma pullbackMap_id {B X : C} (a : BFlatActionObj B X) : pullbackMap (𝟙 B) a = a := by
  ext; simp

@[simp, grind =]
lemma pullbackMap_comp {B'' B' B X : C} (g : B'' ⟶ B') (f : B' ⟶ B) (a : BFlatActionObj B X) :
    pullbackMap (g ≫ f) a = pullbackMap g (pullbackMap f a) := by
  ext; simp

omit [HasBinaryCoproducts C] in
/-- Canonical isomorphism `X ≅ kernel E.α` for `E : SplitExtOverCat B X`. -/
noncomputable def kerIso {B X : C} (E : SplitExtOverCat B X) : X ≅ kernel E.α where
  hom := kernel.lift E.α E.k E.w
  inv := E.toSplitExtCat.lift (kernel.ι E.α) (kernel.condition E.α)
  hom_inv_id := E.toSplitExtCat.hom_ext_k
    (by rw [Category.assoc, E.toSplitExtCat.lift_k, kernel.lift_ι, id_comp])
  inv_hom_id := equalizer.hom_ext
    (by rw [Category.assoc, kernel.lift_ι, E.toSplitExtCat.lift_k, id_comp])

omit [HasBinaryCoproducts C] in
@[reassoc (attr := simp)]
lemma kerIso_hom_ι {B X : C} (E : SplitExtOverCat B X) :
    (kerIso E).hom ≫ kernel.ι E.α = E.k :=
  kernel.lift_ι E.α E.k E.w

omit [HasBinaryCoproducts C] in
@[reassoc (attr := simp)]
lemma kerIso_inv_k {B X : C} (E : SplitExtOverCat B X) :
    (kerIso E).inv ≫ E.k = kernel.ι E.α :=
  E.toSplitExtCat.lift_k (kernel.ι E.α) (kernel.condition E.α)

/-- Extract the internal action of `B` on `X` associated to `E : SplitExtOverCat B X`, uniquely
determined by `(ofSplitExtOverCat E).ξ ≫ E.k = bFlatκ B X ≫ coprod.desc E.β E.k`. -/
noncomputable def ofSplitExtOverCat {B X : C} (E : SplitExtOverCat B X) : BFlatActionObj B X :=
  let hw : (bFlatκ B X ≫ coprod.desc E.β E.k) ≫ E.α = 0 := by
    have hdesc : coprod.desc E.β E.k ≫ E.α = bFlatProj B X :=
      coprod.hom_ext (by simp) (by simp)
    rw [Category.assoc, hdesc, bFlatκ_bFlatProj]
  let ξE : bFlatObj B X ⟶ X := E.toSplitExtCat.lift (bFlatκ B X ≫ coprod.desc E.β E.k) hw
  have hξk : ξE ≫ E.k = bFlatκ B X ≫ coprod.desc E.β E.k := E.toSplitExtCat.lift_k _ _
  have : Mono E.k := E.toSplitExtCat.mono_k
  { ξ := ξE
    unit := (cancel_mono E.k).mp <| by
      rw [Category.assoc, hξk, bFlatη_bFlatκ_assoc, coprod.inr_desc, id_comp]
    assoc := (cancel_mono E.k).mp <| by
      rw [Category.assoc, Category.assoc, hξk, bFlatμ_bFlatκ_assoc, bFlatMap_bFlatκ_assoc]
      congr 1
      refine coprod.hom_ext (by simp) ?_
      rw [coprod.inr_desc_assoc, coprod.inr_map_assoc, coprod.inr_desc, hξk] }

/-- Defining equation `(ofSplitExtOverCat E).ξ ≫ E.k = bFlatκ B X ≫ coprod.desc E.β E.k`. -/
@[reassoc (attr := simp)]
lemma ofSplitExtOverCat_ξ_k {B X : C} (E : SplitExtOverCat B X) :
    (ofSplitExtOverCat E).ξ ≫ E.k = bFlatκ B X ≫ coprod.desc E.β E.k :=
  E.toSplitExtCat.lift_k _ _

/-- Isomorphic split extensions of `B` by `X` induce equal internal actions in
`BFlatActionObj B X`. -/
lemma ofSplitExtOverCat_eq_of_hom {B X : C} {E₁ E₂ : SplitExtOverCat B X} (φ : E₁ ⟶ E₂) :
    ofSplitExtOverCat E₁ = ofSplitExtOverCat E₂ := by
  have : Mono E₂.k := E₂.toSplitExtCat.mono_k
  ext
  rw [← cancel_mono E₂.k, ofSplitExtOverCat_ξ_k, ← φ.comm_k, ← Category.assoc,
    ofSplitExtOverCat_ξ_k, Category.assoc]
  congr 1
  exact coprod.hom_ext (by simp) (by simp)

/-- Canonical map `SplExtObj B X → BFlatActionObj B X` sending `[E]` to its associated internal
action `ofSplitExtOverCat E`. -/
noncomputable def ofSplExtObj {B X : C} : SplExtObj B X → BFlatActionObj B X :=
  @Quotient.lift _ _ (splitExtOverSetoid B X) ofSplitExtOverCat
    (fun _ _ ⟨e⟩ ↦ ofSplitExtOverCat_eq_of_hom e.hom)

lemma ofSplExtObj_def (B X : C) :
    ofSplExtObj (B := B) (X := X) =
      @Quotient.lift _ _ (splitExtOverSetoid B X) ofSplitExtOverCat
        (fun _ _ ⟨e⟩ ↦ ofSplitExtOverCat_eq_of_hom e.hom) := rfl

@[simp, grind =]
lemma ofSplExtObj_mk {B X : C} (E : SplitExtOverCat B X) :
    ofSplExtObj (SplExtObj.mk E) = ofSplitExtOverCat E := rfl

/-- Naturality of `ofSplExtObj` with respect to base change `f : B' ⟶ B`. -/
@[simp, grind =]
lemma ofSplExtObj_pullbackMap [HasPullbacks C] {B' B X : C} (f : B' ⟶ B) (x : SplExtObj B X) :
    ofSplExtObj (SplExtObj.pullbackMap f X x) = pullbackMap f (ofSplExtObj x) := by
  refine SplExtObj.ind (fun E ↦ ?_) x
  have : Mono E.k := E.toSplitExtCat.mono_k
  ext
  simp only [SplExtObj.pullbackMap_mk, ofSplExtObj_mk, pullbackMap_ξ]
  rw [← cancel_mono E.k]
  have hk_fst : (SplitExtOverCat.pullbackObj f E).k ≫ pullback.fst E.α f = E.k :=
    pullback.lift_fst _ _ _
  rw [Category.assoc, ofSplitExtOverCat_ξ_k, ← hk_fst, ← Category.assoc, ofSplitExtOverCat_ξ_k,
    Category.assoc, hk_fst, bFlatMapLeft_bFlatκ_assoc]
  congr 1
  exact coprod.hom_ext (by simp) (by simp [hk_fst])

end BFlatActionObj

/-- The contravariant internal-action functor $\mathrm{Act}_C(-, X) : C^{\mathrm{op}} \to
\mathsf{Type}\,\max(u, v)$ sending `op B` to `ULift.{u, v} (BFlatActionObj B X)` and `f.op` to
base change along `f`. -/
@[simps]
noncomputable def actFunctor (X : C) : Cᵒᵖ ⥤ Type (max u v) where
  obj B := ULift.{u, v} (BFlatActionObj (unop B) X)
  map f := TypeCat.ofHom (fun a ↦ ULift.up (BFlatActionObj.pullbackMap f.unop a.down))
  map_id _ := ConcreteCategory.hom_ext _ _ fun ⟨a⟩ ↦
    congr_arg ULift.up (BFlatActionObj.pullbackMap_id a)
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun ⟨a⟩ ↦
    congr_arg ULift.up (BFlatActionObj.pullbackMap_comp _ _ a)

/-- Canonical natural transformation `splExtFunctor X ⟶ actFunctor X` sending `[E]` to its induced
internal action. -/
@[simps!]
noncomputable def splExtToActNatTrans [HasPullbacks C] (X : C) :
    splExtFunctor X ⟶ actFunctor X where
  app B := TypeCat.ofHom (fun x ↦ ULift.up (BFlatActionObj.ofSplExtObj x))
  naturality _ _ f := by
    ext x
    exact congr_arg ULift.up (BFlatActionObj.ofSplExtObj_pullbackMap f.unop x)

end InternalActionFunctor

section BJKMonadicity
variable {C : Type u} [Category.{v} C]

/-- Every split epimorphism in any category `C` is a regular epimorphism. -/
private lemma isRegularEpi_of_splitEpi {X Y : C} (f : X ⟶ Y) (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y) :
    IsRegularEpi f :=
  have : IsSplitEpi f := ⟨⟨{ section_ := s, id := hs }⟩⟩
  inferInstance

/-- Explicit colimit cofork in `PtCat B` constructed over `coequalizer u.hom v.hom` in `C`. -/
private noncomputable def PtCat.isColimitCoforkCoequalizer [HasCoequalizers C] {B : C}
    {P₁ P₂ : PtCat B} (u v : P₁ ⟶ P₂) :
    IsColimit (Cofork.ofπ
      (⟨coequalizer.π u.hom v.hom,
        coequalizer.π_desc P₂.p (by rw [u.w_p, v.w_p]), rfl⟩ :
        P₂ ⟶ ⟨coequalizer u.hom v.hom, coequalizer.desc P₂.p (by rw [u.w_p, v.w_p]),
          P₂.s ≫ coequalizer.π u.hom v.hom, by rw [assoc, coequalizer.π_desc, P₂.sec]⟩)
      (PtCat.hom_ext (coequalizer.condition u.hom v.hom))) :=
  Cofork.IsColimit.mk _
    (fun c ↦
      { hom := coequalizer.desc c.π.hom (congr_arg PtCat.Hom.hom c.condition)
        w_p := coequalizer.hom_ext
          (by dsimp; rw [coequalizer.π_desc_assoc, coequalizer.π_desc, c.π.w_p])
        w_s := by dsimp; rw [assoc, coequalizer.π_desc, c.π.w_s] })
    (fun _ ↦ PtCat.hom_ext (coequalizer.π_desc _ _))
    (fun _ _ hm ↦ PtCat.hom_ext (coequalizer.hom_ext (by simpa using congr_arg PtCat.Hom.hom hm)))

/-- If `C` has coequalizers, then every category of points `PtCat B` has coequalizers, created and
preserved by `PtCat.forget B`. -/
lemma PtCat.hasCoequalizers [HasCoequalizers C] (B : C) : HasCoequalizers (PtCat B) := by
  have : ∀ {P₁ P₂ : PtCat B} (u v : P₁ ⟶ P₂), HasColimit (parallelPair u v) :=
    fun u v ↦ HasColimit.mk ⟨_, PtCat.isColimitCoforkCoequalizer u v⟩
  exact hasCoequalizers_of_hasColimit_parallelPair _

/-- In a Bourn-protomodular category with pullbacks and binary products, any jointly monic reflexive
relation `(r₀, r₁)` is an internal equivalence relation. -/
lemma isInternalEqRel_of_reflexive_of_isBournProtomodular [HasPullbacks C] [HasBinaryProducts C]
    (hB : IsBournProtomodular C) {R X : C} {r₀ r₁ : R ⟶ X}
    (hmono : Mono (Limits.prod.lift r₀ r₁)) {δ : X ⟶ R} (hδ₀ : δ ≫ r₀ = 𝟙 X)
    (hδ₁ : δ ≫ r₁ = 𝟙 X) : IsInternalEqRel r₀ r₁ := by
  have hIso {E B M : C} (f : E ⟶ B) (Q : PtCat B) (m : M ⟶ Q.obj) [Mono m]
      (s' : B ⟶ M) (hs : s' ≫ m = Q.s) (k' : pullback Q.p f ⟶ M)
      (hk : k' ≫ m = pullback.fst Q.p f) : IsIso m := by
    let P : PtCat B := ⟨M, m ≫ Q.p, s', by rw [← assoc, hs, Q.sec]⟩
    let u : P ⟶ Q := ⟨m, rfl, hs⟩
    have : (PtCat.pullback f).ReflectsIsomorphisms := isBournProtomodular_iff.mp hB f
    let uPb : pullback P.p f ⟶ pullback Q.p f := ((PtCat.pullback f).map u).hom
    let invPb : pullback Q.p f ⟶ pullback P.p f :=
      pullback.lift k' (pullback.snd Q.p f) (by dsimp [P]; rw [← assoc, hk, pullback.condition])
    have h1 : uPb ≫ invPb = 𝟙 _ := by
      refine pullback.hom_ext ?_ (by dsimp [uPb, invPb]; simp)
      rw [← cancel_mono m]
      calc ((uPb ≫ invPb) ≫ pullback.fst P.p f) ≫ m
        _ = uPb ≫ (invPb ≫ pullback.fst P.p f) ≫ m := by simp only [assoc]
        _ = uPb ≫ pullback.fst Q.p f := by dsimp [invPb]; rw [pullback.lift_fst, hk]
        _ = (𝟙 (pullback P.p f) ≫ pullback.fst P.p f) ≫ m := by dsimp [uPb, u]; simp
    have h2 : invPb ≫ uPb = 𝟙 _ := by
      refine pullback.hom_ext ?_ (by dsimp [uPb, invPb]; simp)
      dsimp [uPb, invPb, u]; simp [hk]
    have : IsIso ((PtCat.pullback f).map u).hom := ⟨⟨invPb, h1, h2⟩⟩
    have : IsIso ((PtCat.pullback f).map u) := PtCat.isIso_of_isIso_hom _
    exact (PtCat.isIso_iff_isIso_hom u).mp (isIso_of_reflects_iso u (PtCat.pullback f))
  have hFactor {Q : PtCat R} (φ : Q.obj ⟶ Limits.prod X X)
      (sR : R ⟶ R) (hsR : Q.s ≫ φ = sR ≫ Limits.prod.lift r₀ r₁)
      (kR : pullback Q.p δ ⟶ R) (hkR : pullback.fst Q.p δ ≫ φ = kR ≫ Limits.prod.lift r₀ r₁) :
      ∃ d : Q.obj ⟶ R, d ≫ r₀ = φ ≫ Limits.prod.fst ∧ d ≫ r₁ = φ ≫ Limits.prod.snd := by
    let m := pullback.fst φ (Limits.prod.lift r₀ r₁)
    have : Mono m := pullback.fst_of_mono
    have : IsIso m := hIso δ Q m
      (pullback.lift Q.s sR hsR) (pullback.lift_fst _ _ _)
      (pullback.lift (pullback.fst Q.p δ) kR hkR) (pullback.lift_fst _ _ _)
    let d : Q.obj ⟶ R := inv m ≫ pullback.snd φ (Limits.prod.lift r₀ r₁)
    have hd : d ≫ Limits.prod.lift r₀ r₁ = φ := by
      dsimp [d, m]; rw [assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]
    exact ⟨d, by simpa only [assoc, Limits.prod.lift_fst] using hd =≫ Limits.prod.fst,
      by simpa only [assoc, Limits.prod.lift_snd] using hd =≫ Limits.prod.snd⟩
  rw [isInternalEqRel_iff]
  let Qsym : PtCat R := ⟨pullback r₀ r₀, pullback.fst r₀ r₀,
    pullback.lift (𝟙 R) (𝟙 R) rfl, pullback.lift_fst _ _ _⟩
  obtain ⟨dsym, hdsym₀, hdsym₁⟩ := hFactor (Q := Qsym)
    (Limits.prod.lift (pullback.fst r₀ r₀ ≫ r₁) (pullback.snd r₀ r₀ ≫ r₁)) (r₁ ≫ δ)
    (Limits.prod.hom_ext
      (by dsimp [Qsym]; rw [assoc, Limits.prod.lift_fst, pullback.lift_fst_assoc, id_comp,
        assoc, Limits.prod.lift_fst, assoc, hδ₀, comp_id])
      (by dsimp [Qsym]; rw [assoc, Limits.prod.lift_snd, pullback.lift_snd_assoc, id_comp,
        assoc, Limits.prod.lift_snd, assoc, hδ₁, comp_id]))
    (pullback.fst Qsym.p δ ≫ pullback.snd r₀ r₀)
    (Limits.prod.hom_ext
      (by
        have hc1 : pullback.fst Qsym.p δ ≫ pullback.fst r₀ r₀ = pullback.snd Qsym.p δ ≫ δ :=
          pullback.condition
        dsimp [Qsym] at hc1 ⊢
        rw [assoc, Limits.prod.lift_fst, assoc, Limits.prod.lift_fst, ← assoc, hc1, assoc, hδ₁,
          comp_id, assoc, ← pullback.condition, ← assoc, hc1, assoc, hδ₀, comp_id])
      (by dsimp [Qsym]; rw [assoc, Limits.prod.lift_snd, assoc, Limits.prod.lift_snd, assoc]))
  let Qtr : PtCat R := ⟨pullback r₁ r₀, pullback.fst r₁ r₀,
    pullback.lift (𝟙 R) (r₁ ≫ δ) (by rw [id_comp, assoc, hδ₀, comp_id]), pullback.lift_fst _ _ _⟩
  obtain ⟨dtr, hdtr₀, hdtr₁⟩ := hFactor (Q := Qtr)
    (Limits.prod.lift (pullback.fst r₁ r₀ ≫ r₀) (pullback.snd r₁ r₀ ≫ r₁)) (𝟙 R)
    (Limits.prod.hom_ext
      (by dsimp [Qtr]; rw [assoc, Limits.prod.lift_fst, pullback.lift_fst_assoc, id_comp, id_comp,
        Limits.prod.lift_fst])
      (by dsimp [Qtr]; rw [assoc, Limits.prod.lift_snd, pullback.lift_snd_assoc, assoc, hδ₁,
        comp_id, id_comp, Limits.prod.lift_snd]))
    (pullback.fst Qtr.p δ ≫ pullback.snd r₁ r₀)
    (Limits.prod.hom_ext
      (by
        have hc1 : pullback.fst Qtr.p δ ≫ pullback.fst r₁ r₀ = pullback.snd Qtr.p δ ≫ δ :=
          pullback.condition
        dsimp [Qtr] at hc1 ⊢
        rw [assoc, Limits.prod.lift_fst, assoc, Limits.prod.lift_fst, ← assoc, hc1, assoc, hδ₀,
          comp_id, assoc, ← pullback.condition, ← assoc, hc1, assoc, hδ₁, comp_id])
      (by dsimp [Qtr]; rw [assoc, Limits.prod.lift_snd, assoc, Limits.prod.lift_snd, assoc]))
  refine ⟨fun W u v hu₀ hu₁ ↦ (cancel_mono (Limits.prod.lift r₀ r₁)).mp (Limits.prod.hom_ext
    (by rw [assoc, Limits.prod.lift_fst, assoc, Limits.prod.lift_fst, hu₀])
    (by rw [assoc, Limits.prod.lift_snd, assoc, Limits.prod.lift_snd, hu₁])),
    ⟨δ, hδ₀, hδ₁⟩, ?_, ?_⟩
  · let uσ : R ⟶ Qsym.obj := pullback.lift (𝟙 R) (r₀ ≫ δ) (by rw [id_comp, assoc, hδ₀, comp_id])
    exact ⟨uσ ≫ dsym,
      by dsimp [uσ]; rw [assoc, hdsym₀, Limits.prod.lift_fst, pullback.lift_fst_assoc, id_comp],
      by dsimp [uσ]; rw [assoc, hdsym₁, Limits.prod.lift_snd, pullback.lift_snd_assoc, assoc, hδ₁,
        comp_id]⟩
  · exact fun W a b hab ↦ ⟨pullback.lift a b hab ≫ dtr,
      by rw [assoc, hdtr₀, Limits.prod.lift_fst, pullback.lift_fst_assoc],
      by rw [assoc, hdtr₁, Limits.prod.lift_snd, pullback.lift_snd_assoc]⟩

/-- Helper: in a semi-abelian category `C`, for any reflexive pair `u, v : P₁ ⟶ P₂` in `PtCat B`,
the canonical comparison morphism from `coequalizer ((kerFunctor B).map u) ((kerFunctor B).map v)`
to `kernel (coequalizer u v).p` is a monomorphism. -/
private lemma IsSemiAbelian.mono_coequalizerDesc_kerFunctor [HasZeroMorphisms C] [HasKernels C]
    [Regular C] [HasBinaryProducts C] [HasCoequalizers C] (hC : IsSemiAbelian C)
    (hB : IsBournProtomodular C) {B : C} {P₁ P₂ : PtCat B} (u v : P₁ ⟶ P₂) [IsReflexivePair u v]
    {pQ : coequalizer u.hom v.hom ⟶ B} {sQ : B ⟶ coequalizer u.hom v.hom} {secQ : sQ ≫ pQ = 𝟙 B}
    (q : P₂ ⟶ ⟨coequalizer u.hom v.hom, pQ, sQ, secQ⟩) (hq : q.hom = coequalizer.π u.hom v.hom)
    (hcondK : (PtCat.kerFunctor B).map u ≫ (PtCat.kerFunctor B).map q =
      (PtCat.kerFunctor B).map v ≫ (PtCat.kerFunctor B).map q) :
    Mono (coequalizer.desc ((PtCat.kerFunctor B).map q) hcondK) := by
  have := hC.hasZeroObject
  let d : P₂ ⟶ P₁ := commonSection u v
  have hdu : d.hom ≫ u.hom = 𝟙 P₂.obj := congr_arg PtCat.Hom.hom (section_comp_left u v)
  have hdv : d.hom ≫ v.hom = 𝟙 P₂.obj := congr_arg PtCat.Hom.hom (section_comp_right u v)
  let π : P₂.obj ⟶ coequalizer u.hom v.hom := coequalizer.π u.hom v.hom
  have : IsRegularEpi π := ⟨⟨coequalizerRegular u.hom v.hom⟩⟩
  let uK : kernel P₁.p ⟶ kernel P₂.p := (PtCat.kerFunctor B).map u
  let vK : kernel P₁.p ⟶ kernel P₂.p := (PtCat.kerFunctor B).map v
  let qK : kernel P₂.p ⟶ kernel pQ := (PtCat.kerFunctor B).map q
  let πK : kernel P₂.p ⟶ coequalizer uK vK := coequalizer.π uK vK
  have : IsRegularEpi πK := ⟨⟨coequalizerRegular uK vK⟩⟩
  let m : coequalizer uK vK ⟶ kernel pQ := coequalizer.desc qK hcondK
  have hm : πK ≫ m = qK := coequalizer.π_desc qK hcondK
  let fac := Regular.strongEpiMonoFactorisation (Limits.prod.lift u.hom v.hom)
  let t₀ : fac.I ⟶ P₂.obj := fac.m ≫ Limits.prod.fst
  let t₁ : fac.I ⟶ P₂.obj := fac.m ≫ Limits.prod.snd
  have he_t₀ : fac.e ≫ t₀ = u.hom := by dsimp [t₀]; rw [← assoc, fac.fac, Limits.prod.lift_fst]
  have he_t₁ : fac.e ≫ t₁ = v.hom := by dsimp [t₁]; rw [← assoc, fac.fac, Limits.prod.lift_snd]
  have hmono_t : Mono (Limits.prod.lift t₀ t₁) := by
    have heq : Limits.prod.lift t₀ t₁ = fac.m := Limits.prod.hom_ext (by simp [t₀]) (by simp [t₁])
    rw [heq]; exact fac.m_mono
  have hδt₀ : (d.hom ≫ fac.e) ≫ t₀ = 𝟙 P₂.obj := by rw [assoc, he_t₀, hdu]
  have hδt₁ : (d.hom ≫ fac.e) ≫ t₁ = 𝟙 P₂.obj := by rw [assoc, he_t₁, hdv]
  obtain ⟨Y₀, f₀, hkp₀⟩ := hC.isBarrExact.exists_isKernelPair
    (isInternalEqRel_of_reflexive_of_isBournProtomodular hB hmono_t hδt₀ hδt₁)
  have hEpi_e : Epi fac.e := (IsRegularEpi.getStruct fac.e).epi
  have ht_π : t₀ ≫ π = t₁ ≫ π :=
    (cancel_epi fac.e).mp (by rw [← assoc, he_t₀, ← assoc, he_t₁]; exact coequalizer.condition _ _)
  have : Epi π := (IsRegularEpi.getStruct π).epi
  let hc_t : IsColimit (Cofork.ofπ π ht_π) :=
    Cofork.IsColimit.mk _
      (fun s ↦ coequalizer.desc (f := u.hom) (g := v.hom) s.π <| by
        calc u.hom ≫ s.π = fac.e ≫ t₀ ≫ s.π := by rw [← assoc, he_t₀]
          _ = fac.e ≫ t₁ ≫ s.π := by rw [s.condition]
          _ = v.hom ≫ s.π := by rw [← assoc, he_t₁])
      (fun s ↦ coequalizer.π_desc _ _)
      (fun s b hb ↦ (cancel_epi π).mp (hb.trans (coequalizer.π_desc _ _).symm))
  have hf₀_fac : π ≫ hc_t.desc (Cofork.ofπ f₀ hkp₀.w) = f₀ := Cofork.IsColimit.π_desc hc_t
  rw [← hf₀_fac] at hkp₀
  have hkp_π : IsKernelPair π t₀ t₁ := hkp₀.cancel_right ht_π
  refine mono_of_zero_kernel_of_isProtomodular hC.isProtomodular m fun {W} w hw ↦ ?_
  have : Epi (pullback.snd πK w) := (IsRegularEpi.getStruct (pullback.snd πK w)).epi
  let x : pullback πK w ⟶ kernel P₂.p := pullback.fst πK w
  have hx_qK : x ≫ qK = 0 := by
    calc x ≫ qK = (x ≫ πK) ≫ m := by rw [← hm, assoc]
      _ = pullback.snd πK w ≫ w ≫ m := by rw [pullback.condition, assoc]
      _ = 0 := by rw [hw, comp_zero]
  have hx_π : (x ≫ kernel.ι P₂.p) ≫ π = 0 ≫ π := by
    have hqK_ι : qK ≫ kernel.ι pQ = kernel.ι P₂.p ≫ q.hom :=
      kernel.lift_ι pQ (kernel.ι P₂.p ≫ q.hom) _
    calc (x ≫ kernel.ι P₂.p) ≫ π
      _ = x ≫ kernel.ι P₂.p ≫ q.hom := by rw [hq, assoc]
      _ = (x ≫ qK) ≫ kernel.ι pQ := by rw [← hqK_ι, assoc]
      _ = 0 ≫ π := by rw [hx_qK, zero_comp, zero_comp]
  obtain ⟨r, hr₀, hr₁⟩ := hkp_π.lift' (x ≫ kernel.ι P₂.p) 0 hx_π
  have : Epi (pullback.snd fac.e r) := (IsRegularEpi.getStruct (pullback.snd fac.e r)).epi
  let y : pullback fac.e r ⟶ P₁.obj := pullback.fst fac.e r
  have hy_u : y ≫ u.hom = pullback.snd fac.e r ≫ x ≫ kernel.ι P₂.p := by
    calc y ≫ u.hom = (y ≫ fac.e) ≫ t₀ := by rw [assoc, he_t₀]
      _ = (pullback.snd fac.e r ≫ r) ≫ t₀ := by rw [pullback.condition]
      _ = pullback.snd fac.e r ≫ x ≫ kernel.ι P₂.p := by rw [assoc, hr₀]
  have hy_v : y ≫ v.hom = 0 := by
    calc y ≫ v.hom = (y ≫ fac.e) ≫ t₁ := by rw [assoc, he_t₁]
      _ = (pullback.snd fac.e r ≫ r) ≫ t₁ := by rw [pullback.condition]
      _ = 0 := by rw [assoc, hr₁, comp_zero]
  have hy_p : y ≫ P₁.p = 0 := by
    have h := hy_v =≫ P₂.p
    rwa [assoc, v.w_p, zero_comp] at h
  let yK : pullback fac.e r ⟶ kernel P₁.p := kernel.lift P₁.p y hy_p
  have hyK_u : yK ≫ uK = pullback.snd fac.e r ≫ x := by
    refine (cancel_mono (kernel.ι P₂.p)).mp ?_
    have huK_ι : uK ≫ kernel.ι P₂.p = kernel.ι P₁.p ≫ u.hom :=
      kernel.lift_ι P₂.p (kernel.ι P₁.p ≫ u.hom) _
    calc (yK ≫ uK) ≫ kernel.ι P₂.p
      _ = yK ≫ kernel.ι P₁.p ≫ u.hom := by rw [assoc, huK_ι]
      _ = y ≫ u.hom := by rw [← assoc, kernel.lift_ι]
      _ = (pullback.snd fac.e r ≫ x) ≫ kernel.ι P₂.p := by rw [hy_u, assoc]
  have hyK_v : yK ≫ vK = 0 := by
    refine (cancel_mono (kernel.ι P₂.p)).mp ?_
    have hvK_ι : vK ≫ kernel.ι P₂.p = kernel.ι P₁.p ≫ v.hom :=
      kernel.lift_ι P₂.p (kernel.ι P₁.p ≫ v.hom) _
    calc (yK ≫ vK) ≫ kernel.ι P₂.p
      _ = yK ≫ kernel.ι P₁.p ≫ v.hom := by rw [assoc, hvK_ι]
      _ = y ≫ v.hom := by rw [← assoc, kernel.lift_ι]
      _ = 0 ≫ kernel.ι P₂.p := by rw [hy_v, zero_comp]
  have hx_πK : x ≫ πK = 0 := by
    refine (cancel_epi (pullback.snd fac.e r)).mp ?_
    calc pullback.snd fac.e r ≫ x ≫ πK
      _ = (yK ≫ uK) ≫ πK := by rw [← assoc, ← hyK_u]
      _ = yK ≫ vK ≫ πK := by rw [assoc, coequalizer.condition]
      _ = pullback.snd fac.e r ≫ 0 := by rw [← assoc, hyK_v, zero_comp, comp_zero]
  rw [← cancel_epi (pullback.snd πK w), comp_zero, ← pullback.condition, hx_πK]

/-- In a semi-abelian category `C`, the kernel functor `PtCat.kerFunctor B` preserves coequalizers
of all reflexive pairs in `PtCat B`. -/
lemma IsSemiAbelian.preservesColimitOfIsReflexivePair_kerFunctor [HasZeroMorphisms C]
    [HasKernels C] (hC : IsSemiAbelian C) (B : C) :
    Monad.PreservesColimitOfIsReflexivePair (PtCat.kerFunctor B) := by
  have := hC.regular
  have := hC.hasZeroObject
  have hB : IsBournProtomodular C := isBournProtomodular_iff_isProtomodular.mpr hC.isProtomodular
  have : HasBinaryProducts C := hasBinaryProducts_of_hasTerminal_and_pullbacks C
  have : HasCoequalizers C := hC.hasCoequalizers
  refine ⟨fun {P₁ P₂} u v _ ↦ ?_⟩
  let π : P₂.obj ⟶ coequalizer u.hom v.hom := coequalizer.π u.hom v.hom
  have : IsRegularEpi π := ⟨⟨coequalizerRegular u.hom v.hom⟩⟩
  let pQ : coequalizer u.hom v.hom ⟶ B := coequalizer.desc P₂.p (by rw [u.w_p, v.w_p])
  let Q : PtCat B := ⟨coequalizer u.hom v.hom, pQ, P₂.s ≫ π,
    by rw [assoc, coequalizer.π_desc, P₂.sec]⟩
  let q : P₂ ⟶ Q := ⟨π, coequalizer.π_desc _ _, rfl⟩
  have hcond : u ≫ q = v ≫ q := PtCat.hom_ext (coequalizer.condition u.hom v.hom)
  let hcPt : IsColimit (Cofork.ofπ q hcond) := PtCat.isColimitCoforkCoequalizer u v
  let uK : kernel P₁.p ⟶ kernel P₂.p := (PtCat.kerFunctor B).map u
  let vK : kernel P₁.p ⟶ kernel P₂.p := (PtCat.kerFunctor B).map v
  let qK : kernel P₂.p ⟶ kernel Q.p := (PtCat.kerFunctor B).map q
  have hcondK : uK ≫ qK = vK ≫ qK := by
    change (PtCat.kerFunctor B).map u ≫ (PtCat.kerFunctor B).map q =
      (PtCat.kerFunctor B).map v ≫ (PtCat.kerFunctor B).map q
    rw [← (PtCat.kerFunctor B).map_comp, hcond, (PtCat.kerFunctor B).map_comp]
  let πK : kernel P₂.p ⟶ coequalizer uK vK := coequalizer.π uK vK
  have : IsRegularEpi πK := ⟨⟨coequalizerRegular uK vK⟩⟩
  let m : coequalizer uK vK ⟶ kernel Q.p := coequalizer.desc qK hcondK
  have hm : πK ≫ m = qK := coequalizer.π_desc qK hcondK
  have hP₂_se : IsShortExact (kernel.ι P₂.p) P₂.p :=
    P₂.toSplitShortExact.isSplitShortExact.isShortExact
  have hQ_se : IsShortExact (kernel.ι Q.p) Q.p :=
    Q.toSplitShortExact.isSplitShortExact.isShortExact
  have : IsRegularEpi (𝟙 B) := isRegularEpi_of_splitEpi (𝟙 B) (𝟙 B) (id_comp _)
  have hrp : IsRegularPushout P₂.p q.hom (𝟙 B) Q.p := by
    rw [isRegularPushout_iff_of_hasPullback]
    refine ⟨by rw [comp_id, q.w_p], hP₂_se.isRegularEpi_f, inferInstance,
      inferInstance, hQ_se.isRegularEpi_f, ?_⟩
    let iPb : Q.obj ≅ pullback Q.p (𝟙 B) :=
      { hom := pullback.lift (𝟙 Q.obj) Q.p (by simp)
        inv := pullback.fst Q.p (𝟙 B)
        hom_inv_id := by simp
        inv_hom_id := pullback.hom_ext (by simp)
          (by rw [assoc, pullback.lift_snd, pullback.condition, comp_id, id_comp]) }
    have hl : pullback.lift q.hom P₂.p (by rw [q.w_p, comp_id]) = q.hom ≫ iPb.hom :=
      pullback.hom_ext (by simp [iPb]) (by simp [iPb, q.w_p])
    rw [hl]
    have : IsRegularEpi iPb.hom := isRegularEpi_of_splitEpi iPb.hom iPb.inv iPb.inv_hom_id
    have : StrongEpi (q.hom ≫ iPb.hom) := strongEpi_comp q.hom iPb.hom
    exact isRegularEpi_of_strongEpi _
  have hqK_reg : IsRegularEpi qK :=
    (isRegularPushout_iff_isRegularEpi_kernel hC.isProtomodular hP₂_se hQ_se
      (by simp [qK]) (by rw [comp_id, q.w_p])).1 hrp
  have : StrongEpi (πK ≫ m) := by rw [hm]; exact inferInstanceAs (StrongEpi qK)
  have : StrongEpi m := strongEpi_of_strongEpi πK m
  have : Mono m := hC.mono_coequalizerDesc_kerFunctor hB u v q rfl hcondK
  have hmIso : IsIso m := isIso_of_mono_of_strongEpi m
  have hcCofork : IsColimit (Cofork.ofπ ((PtCat.kerFunctor B).map q)
      (by simp only [← (PtCat.kerFunctor B).map_comp, hcond]) :
        Cofork ((PtCat.kerFunctor B).map u) ((PtCat.kerFunctor B).map v)) :=
    IsColimit.ofIsoColimit (coequalizerIsCoequalizer uK vK)
      (Cofork.ext (@asIso _ _ _ _ m hmIso) hm)
  exact preservesColimit_of_preserves_colimit_cocone hcPt
    ((isColimitMapCoconeCoforkEquiv (PtCat.kerFunctor B) hcond).symm hcCofork)

/-- **Borceux--Janelidze--Kelly Monadicity Theorem** (monadic right adjoint form): in any
semi-abelian category `C`, the kernel functor `PtCat.kerFunctor B : PtCat B ⥤ C` is monadic for
every base object `B : C`. -/
@[instance_reducible]
noncomputable def IsSemiAbelian.monadicRightAdjointKerFunctor [HasZeroMorphisms C] [HasKernels C]
    [HasBinaryCoproducts C] (hC : IsSemiAbelian C) (B : C) :
    MonadicRightAdjoint (PtCat.kerFunctor B) := by
  have : HasCoequalizers C := hC.hasCoequalizers
  have : HasCoequalizers (PtCat B) := PtCat.hasCoequalizers B
  have : HasReflexiveCoequalizers (PtCat B) := ⟨fun _ _ _ _ _ ↦ inferInstance⟩
  have : (PtCat.kerFunctor B).ReflectsIsomorphisms :=
    hC.isProtomodular.kerFunctor_reflectsIsomorphisms B
  have : Monad.PreservesColimitOfIsReflexivePair (PtCat.kerFunctor B) :=
    hC.preservesColimitOfIsReflexivePair_kerFunctor B
  exact Monad.monadicOfHasPreservesReflexiveCoequalizersOfReflectsIsomorphisms
    (PtCat.coprodKerAdj B)

/-- **Borceux--Janelidze--Kelly Theorem**: in any semi-abelian category `C`, the comparison functor
`PtCat.bFlatComparison B : PtCat B ⥤ BFlatAction B` is an equivalence of categories for every
`B : C`. -/
theorem IsSemiAbelian.isEquivalence_bFlatComparison [HasZeroMorphisms C] [HasKernels C]
    [HasBinaryCoproducts C] (hC : IsSemiAbelian C) (B : C) :
    (PtCat.bFlatComparison B).IsEquivalence :=
  (hC.monadicRightAdjointKerFunctor B).eqv

/-- Given an Eilenberg--Moore algebra isomorphism
`e : a.toAlgebra ≅ (PtCat.bFlatComparison B).obj P`, construct the corresponding split extension of
`B` by `X` with middle object `P.obj` and kernel morphism `e.hom.f ≫ kernel.ι P.p`. -/
@[simps!]
noncomputable def SplitExtOverCat.ofBFlatComparisonIso [HasZeroMorphisms C] [HasKernels C]
    [HasBinaryCoproducts C] {B X : C} (a : BFlatActionObj B X) (P : PtCat B)
    (e : a.toAlgebra ≅ (PtCat.bFlatComparison B).obj P) : SplitExtOverCat B X :=
  let f : X ⟶ kernel P.p := e.hom.f
  let g : kernel P.p ⟶ X := e.inv.f
  have hfg : f ≫ g = 𝟙 X := congr_arg Monad.Algebra.Hom.f e.hom_inv_id
  have hgf : g ≫ f = 𝟙 (kernel P.p) := congr_arg Monad.Algebra.Hom.f e.inv_hom_id
  { A := P.obj, k := f ≫ kernel.ι P.p, α := P.p, β := P.s
    w := by rw [Category.assoc, kernel.condition, comp_zero]
    isKernel := KernelFork.IsLimit.ofι _ _
      (fun {W} u hu ↦ kernel.lift P.p u hu ≫ g)
      (fun {W} u hu ↦ by rw [Category.assoc, ← Category.assoc g, hgf, id_comp, kernel.lift_ι])
      (fun {W} u hu m hm ↦ by
        have hm1 : (m ≫ f) ≫ kernel.ι P.p = u := by simpa only [Category.assoc] using hm
        have hm2 : m ≫ f = kernel.lift P.p u hu :=
          (cancel_mono (kernel.ι P.p)).mp (by rw [hm1, kernel.lift_ι])
        calc m = m ≫ 𝟙 X := (comp_id m).symm
          _ = (m ≫ f) ≫ g := by rw [← hfg, Category.assoc]
          _ = kernel.lift P.p u hu ≫ g := by rw [hm2])
    sec := P.sec }

/-- Canonical algebra isomorphism `(BFlatActionObj.ofSplitExtOverCat E).toAlgebra ≅
(PtCat.bFlatComparison B).obj E.toPtCat`. -/
@[simps!]
noncomputable def BFlatActionObj.toAlgebraIsoComparison [HasZeroMorphisms C] [HasKernels C]
    [HasBinaryCoproducts C] {B X : C} (E : SplitExtOverCat B X) :
    (BFlatActionObj.ofSplitExtOverCat E).toAlgebra ≅
      (PtCat.bFlatComparison B).obj E.toPtCat := by
  refine Monad.Algebra.isoMk (BFlatActionObj.kerIso E) ?_
  have hd : coprod.desc E.β (kernel.ι E.α) ≫ E.α = bFlatProj B (kernel E.α) :=
    coprod.hom_ext (by simp) (by simp)
  have hw0 : (bFlatκ B (kernel E.α) ≫ coprod.desc E.β (kernel.ι E.α)) ≫ E.α = 0 := by
    rw [Category.assoc, hd, bFlatκ_bFlatProj]
  change bFlatMap B (BFlatActionObj.kerIso E).hom ≫
      kernel.lift E.α (bFlatκ B (kernel E.α) ≫ coprod.desc E.β (kernel.ι E.α)) hw0 =
    (BFlatActionObj.ofSplitExtOverCat E).ξ ≫ (BFlatActionObj.kerIso E).hom
  refine (cancel_mono (kernel.ι E.α)).mp ?_
  calc (bFlatMap B (BFlatActionObj.kerIso E).hom ≫
          kernel.lift E.α (bFlatκ B (kernel E.α) ≫ coprod.desc E.β (kernel.ι E.α)) hw0) ≫
        kernel.ι E.α
    _ = (bFlatMap B (BFlatActionObj.kerIso E).hom ≫ bFlatκ B (kernel E.α)) ≫
          coprod.desc E.β (kernel.ι E.α) := by rw [Category.assoc, kernel.lift_ι, Category.assoc]
    _ = bFlatκ B X ≫ coprod.map (𝟙 B) (BFlatActionObj.kerIso E).hom ≫
          coprod.desc E.β (kernel.ι E.α) := by rw [bFlatMap_bFlatκ, Category.assoc]
    _ = bFlatκ B X ≫ coprod.desc E.β E.k := by congr 1; exact coprod.hom_ext (by simp) (by simp)
    _ = (BFlatActionObj.ofSplitExtOverCat E).ξ ≫ E.k :=
      (BFlatActionObj.ofSplitExtOverCat_ξ_k E).symm
    _ = ((BFlatActionObj.ofSplitExtOverCat E).ξ ≫ (BFlatActionObj.kerIso E).hom) ≫
          kernel.ι E.α := by rw [Category.assoc, BFlatActionObj.kerIso_hom_ι]

/-- Canonical bijection `SplExtObj B X ≃ BFlatActionObj B X` between isomorphism classes of split
extensions of `B` by `X` and internal actions of `B` on `X` in a semi-abelian category `C`. -/
noncomputable def SplExtObj.equivBFlatActionObj [HasZeroMorphisms C] [HasKernels C]
    [HasBinaryCoproducts C] (hC : IsSemiAbelian C) (B X : C) :
    SplExtObj B X ≃ BFlatActionObj B X := by
  let F : PtCat B ⥤ BFlatAction B := PtCat.bFlatComparison B
  have : F.IsEquivalence := hC.isEquivalence_bFlatComparison B
  refine Equiv.ofBijective BFlatActionObj.ofSplExtObj ⟨?_, ?_⟩
  · intro x₁ x₂ h
    induction x₁ using SplExtObj.ind with | h E₁ =>
    induction x₂ using SplExtObj.ind with | h E₂ =>
    simp only [BFlatActionObj.ofSplExtObj_mk] at h
    let i₁ := BFlatActionObj.toAlgebraIsoComparison E₁
    let i₂ := BFlatActionObj.toAlgebraIsoComparison E₂
    let eqIso : (BFlatActionObj.ofSplitExtOverCat E₁).toAlgebra ≅
        (BFlatActionObj.ofSplitExtOverCat E₂).toAlgebra :=
      eqToIso (congr_arg BFlatActionObj.toAlgebra h)
    let jAlg : F.obj E₁.toPtCat ≅ F.obj E₂.toPtCat := i₁.symm ≪≫ eqIso ≪≫ i₂
    let jPt : E₁.toPtCat ≅ E₂.toPtCat := F.preimageIso jAlg
    have hjPt : F.map jPt.hom = jAlg.hom := F.map_preimage jAlg.hom
    let gEq : X ⟶ X := eqIso.hom.f
    let jK : kernel E₁.α ⟶ kernel E₂.α := (PtCat.kerFunctor B).map jPt.hom
    have hker : jK = (BFlatActionObj.kerIso E₁).inv ≫ gEq ≫ (BFlatActionObj.kerIso E₂).hom :=
      congr_arg Monad.Algebra.Hom.f hjPt
    have heq_f : gEq = 𝟙 X :=
      (fun {a₁ a₂ : BFlatActionObj B X} (h' : a₁ = a₂) ↦
        show (eqToIso (congr_arg BFlatActionObj.toAlgebra h')).hom.f = 𝟙 X by cases h'; rfl) h
    have hk_comm : E₁.k ≫ jPt.hom.hom = E₂.k := by
      have hmap_ι : jK ≫ kernel.ι E₂.α = kernel.ι E₁.α ≫ jPt.hom.hom :=
        kernel.lift_ι E₂.α (kernel.ι E₁.α ≫ jPt.hom.hom) _
      calc E₁.k ≫ jPt.hom.hom
        _ = (BFlatActionObj.kerIso E₁).hom ≫ kernel.ι E₁.α ≫ jPt.hom.hom := by
            rw [← Category.assoc, BFlatActionObj.kerIso_hom_ι]
        _ = (BFlatActionObj.kerIso E₁).hom ≫ jK ≫ kernel.ι E₂.α := by rw [hmap_ι]
        _ = (BFlatActionObj.kerIso E₁).hom ≫
              ((BFlatActionObj.kerIso E₁).inv ≫ gEq ≫ (BFlatActionObj.kerIso E₂).hom) ≫
              kernel.ι E₂.α := by rw [hker]
        _ = E₂.k := by
            rw [heq_f, id_comp, Category.assoc, Iso.hom_inv_id_assoc,
              BFlatActionObj.kerIso_hom_ι]
    rw [SplExtObj.mk_eq_mk_iff_nonempty_hom_of_isProtomodular hC.isProtomodular]
    exact ⟨⟨jPt.hom.hom, hk_comm, jPt.hom.w_p, jPt.hom.w_s⟩⟩
  · intro a
    let P : PtCat B := F.objPreimage a.toAlgebra
    let e : a.toAlgebra ≅ F.obj P := (F.objObjPreimageIso a.toAlgebra).symm
    let E := SplitExtOverCat.ofBFlatComparisonIso a P e
    refine ⟨SplExtObj.mk E, ?_⟩
    have : Mono E.k := E.toSplitExtCat.mono_k
    ext
    rw [BFlatActionObj.ofSplExtObj_mk, ← cancel_mono E.k, BFlatActionObj.ofSplitExtOverCat_ξ_k]
    let f0 : X ⟶ kernel P.p := e.hom.f
    have hd : coprod.desc P.s (kernel.ι P.p) ≫ P.p = bFlatProj B (kernel P.p) :=
      coprod.hom_ext (by simp) (by simp)
    have hw0 : (bFlatκ B (kernel P.p) ≫ coprod.desc P.s (kernel.ι P.p)) ≫ P.p = 0 := by
      rw [Category.assoc, hd, bFlatκ_bFlatProj]
    have he_h : bFlatMap B f0 ≫
        kernel.lift P.p (bFlatκ B (kernel P.p) ≫ coprod.desc P.s (kernel.ι P.p)) hw0 =
        a.ξ ≫ f0 := e.hom.h
    change bFlatκ B X ≫ coprod.desc P.s (f0 ≫ kernel.ι P.p) = a.ξ ≫ f0 ≫ kernel.ι P.p
    have hcop : coprod.desc P.s (f0 ≫ kernel.ι P.p) =
        coprod.map (𝟙 B) f0 ≫ coprod.desc P.s (kernel.ι P.p) :=
      coprod.hom_ext (by simp) (by simp)
    rw [hcop, ← Category.assoc, ← bFlatMap_bFlatκ, Category.assoc,
      ← kernel.lift_ι P.p (bFlatκ B (kernel P.p) ≫ coprod.desc P.s (kernel.ι P.p)) hw0,
      ← Category.assoc, he_h, Category.assoc]

@[simp, grind =]
lemma SplExtObj.equivBFlatActionObj_apply [HasZeroMorphisms C] [HasKernels C]
    [HasBinaryCoproducts C] (hC : IsSemiAbelian C) {B X : C} (x : SplExtObj B X) :
    equivBFlatActionObj hC B X x = BFlatActionObj.ofSplExtObj x := rfl

@[simp, grind =]
lemma SplExtObj.equivBFlatActionObj_symm_ofSplExtObj [HasZeroMorphisms C] [HasKernels C]
    [HasBinaryCoproducts C] (hC : IsSemiAbelian C) {B X : C} (x : SplExtObj B X) :
    (equivBFlatActionObj hC B X).symm (BFlatActionObj.ofSplExtObj x) = x :=
  (equivBFlatActionObj hC B X).symm_apply_apply x

/-- **Borceux--Janelidze--Kelly Action--Extension Isomorphism**: in any semi-abelian category `C`,
the contravariant split-extension functor `splExtFunctor X` and the contravariant internal-action
functor `actFunctor X` are naturally isomorphic for every object `X : C`. -/
noncomputable def splExtIsoAct [HasZeroMorphisms C] [HasKernels C] [HasPullbacks C]
    [HasBinaryCoproducts C] (hC : IsSemiAbelian C) (X : C) :
    splExtFunctor X ≅ actFunctor X :=
  NatIso.ofComponents
    (fun B ↦
      { hom := TypeCat.ofHom (fun x ↦ ULift.up (SplExtObj.equivBFlatActionObj hC (unop B) X x))
        inv := TypeCat.ofHom (fun y ↦ (SplExtObj.equivBFlatActionObj hC (unop B) X).symm y.down)
        hom_inv_id := ConcreteCategory.hom_ext _ _ fun x ↦
          (SplExtObj.equivBFlatActionObj hC (unop B) X).symm_apply_apply x
        inv_hom_id := ConcreteCategory.hom_ext _ _ fun ⟨y⟩ ↦
          congr_arg ULift.up ((SplExtObj.equivBFlatActionObj hC (unop B) X).apply_symm_apply y) })
    (fun f ↦ by ext x; exact congr_arg ULift.up (BFlatActionObj.ofSplExtObj_pullbackMap f.unop x))

/-- Symmetry form `actFunctor X ≅ splExtFunctor X` of Borceux--Janelidze--Kelly's natural
isomorphism between internal actions and split extensions. -/
noncomputable def actIsoSplExt [HasZeroMorphisms C] [HasKernels C] [HasPullbacks C]
    [HasBinaryCoproducts C] (hC : IsSemiAbelian C) (X : C) :
    actFunctor X ≅ splExtFunctor X :=
  (splExtIsoAct hC X).symm

/-- Definitional unfolding of `CategoryTheory.actIsoSplExt`. -/
lemma actIsoSplExt_def [HasZeroMorphisms C] [HasKernels C] [HasPullbacks C]
    [HasBinaryCoproducts C] (hC : IsSemiAbelian C) (X : C) :
    actIsoSplExt hC X = (splExtIsoAct hC X).symm := rfl

@[simp, grind =]
lemma splExtIsoAct_hom_app_apply [HasZeroMorphisms C] [HasKernels C] [HasPullbacks C]
    [HasBinaryCoproducts C] (hC : IsSemiAbelian C) (X : C) (B : Cᵒᵖ) (x : SplExtObj (unop B) X) :
    (splExtIsoAct hC X).hom.app B x = ULift.up (BFlatActionObj.ofSplExtObj x) := rfl

@[simp, grind =]
lemma splExtIsoAct_inv_app_apply [HasZeroMorphisms C] [HasKernels C] [HasPullbacks C]
    [HasBinaryCoproducts C] (hC : IsSemiAbelian C) (X : C) (B : Cᵒᵖ)
    (y : ULift.{u, v} (BFlatActionObj (unop B) X)) :
    (splExtIsoAct hC X).inv.app B y =
      (SplExtObj.equivBFlatActionObj hC (unop B) X).symm y.down := rfl

@[simp, grind =]
lemma actIsoSplExt_hom_app_apply [HasZeroMorphisms C] [HasKernels C] [HasPullbacks C]
    [HasBinaryCoproducts C] (hC : IsSemiAbelian C) (X : C) (B : Cᵒᵖ)
    (y : ULift.{u, v} (BFlatActionObj (unop B) X)) :
    (actIsoSplExt hC X).hom.app B y =
      (SplExtObj.equivBFlatActionObj hC (unop B) X).symm y.down := rfl

@[simp, grind =]
lemma actIsoSplExt_inv_app_apply [HasZeroMorphisms C] [HasKernels C] [HasPullbacks C]
    [HasBinaryCoproducts C] (hC : IsSemiAbelian C) (X : C) (B : Cᵒᵖ) (x : SplExtObj (unop B) X) :
    (actIsoSplExt hC X).inv.app B x = ULift.up (BFlatActionObj.ofSplExtObj x) := rfl

end BJKMonadicity

section InternalActionWitnesses

/-- Convert a group action `φ : G →* MulAut N` to its semidirect-product split extension in
`SplitExtOverCat (GrpCat.of G) (GrpCat.of N)`. -/
private noncomputable def semidirectSplitExtOver {N G : Type u} [Group N] [Group G]
    (φ : G →* MulAut N) : SplitExtOverCat (GrpCat.of G) (GrpCat.of N) :=
  SplitExtOverCat.ofSplitExtCat (SplitExtCat.ofSplitShortExact (GrpCat.semidirectSplitShortExact φ))

/-- Nontriviality witness: `SplExtObj (GrpCat.of (Multiplicative ℤ)) (GrpCat.of (Multiplicative ℤ))`
has at least two distinct isomorphism classes of split extensions (the direct product $\mathbb{Z}
\times \mathbb{Z}$ and the non-abelian semidirect product $\mathbb{Z} \rtimes_{-1} \mathbb{Z}$). -/
instance SplExtObj.nontrivial_multiplicative_int :
    Nontrivial (SplExtObj (GrpCat.of (Multiplicative ℤ)) (GrpCat.of (Multiplicative ℤ))) := by
  let Z := Multiplicative ℤ
  let invAut : MulAut Z :=
    { toFun x := x⁻¹, invFun x := x⁻¹, left_inv := inv_inv, right_inv := inv_inv,
      map_mul' x y := by rw [mul_comm, mul_inv_rev] }
  let φ₁ : Z →* MulAut Z := 1
  let φ₂ : Z →* MulAut Z :=
    { toFun z := invAut ^ Multiplicative.toAdd z, map_one' := rfl,
      map_mul' x y := by rw [toAdd_mul, zpow_add] }
  refine ⟨SplExtObj.mk (semidirectSplitExtOver φ₁), SplExtObj.mk (semidirectSplitExtOver φ₂), ?_⟩
  rw [ne_eq, SplExtObj.mk_eq_mk_iff]
  rintro ⟨e⟩
  let g₁ : Multiplicative ℤ := Multiplicative.ofAdd 1
  let θ : (Z ⋊[φ₁] Z) →* (Z ⋊[φ₂] Z) := e.hom.θ.hom
  have hk : θ (SemidirectProduct.inl g₁) = SemidirectProduct.inl g₁ :=
    ConcreteCategory.congr_hom e.hom.comm_k g₁
  have hβ : θ (SemidirectProduct.inr g₁) = SemidirectProduct.inr g₁ :=
    ConcreteCategory.congr_hom e.hom.comm_β g₁
  have hcomm : SemidirectProduct.inl (φ := φ₁) g₁ * SemidirectProduct.inr g₁ =
      SemidirectProduct.inr g₁ * SemidirectProduct.inl g₁ := by ext <;> simp [φ₁]
  have hmap := congr_arg θ hcomm
  rw [map_mul, map_mul, hk, hβ] at hmap
  have hleft : g₁ = φ₂ g₁ g₁ := by simpa using congr_arg SemidirectProduct.left hmap
  have hφ₂ : φ₂ g₁ g₁ = g₁⁻¹ := by change (invAut ^ (1 : ℤ)) g₁ = g₁⁻¹; rw [zpow_one]; rfl
  rw [hφ₂] at hleft
  have hlin : (1 : ℤ) = -1 := Multiplicative.ofAdd.injective hleft
  omega

/-- Nontriviality witness: `BFlatActionObj (GrpCat.of (Multiplicative ℤ))
(GrpCat.of (Multiplicative ℤ))` has at least two distinct internal actions (trivial action and
inversion action). -/
instance BFlatActionObj.nontrivial_multiplicative_int :
    Nontrivial (BFlatActionObj (GrpCat.of (Multiplicative ℤ)) (GrpCat.of (Multiplicative ℤ))) :=
  (SplExtObj.equivBFlatActionObj GrpCat.isSemiAbelian
    (GrpCat.of (Multiplicative ℤ)) (GrpCat.of (Multiplicative ℤ))).symm.nontrivial

/-- Non-vacuity and non-tautology witness on a `[Nontrivial]` group carrier: there exist distinct
split extensions and corresponding distinct internal actions of `Multiplicative ℤ` on
`Multiplicative ℤ`. -/
lemma exists_nontrivial_splExtObj_and_bFlatActionObj :
    ∃ (B X : GrpCat.{0}) (e₁ e₂ : SplExtObj B X) (a₁ a₂ : BFlatActionObj B X),
      Nontrivial B ∧ Nontrivial X ∧ e₁ ≠ e₂ ∧ a₁ ≠ a₂ ∧
        SplExtObj.equivBFlatActionObj GrpCat.isSemiAbelian B X e₁ = a₁ ∧
        SplExtObj.equivBFlatActionObj GrpCat.isSemiAbelian B X e₂ = a₂ := by
  let G : GrpCat.{0} := GrpCat.of (Multiplicative ℤ)
  have hntG : Nontrivial G :=
    ⟨(1 : Multiplicative ℤ), Multiplicative.ofAdd (1 : ℤ), fun h ↦
      zero_ne_one (Multiplicative.ofAdd.injective h)⟩
  obtain ⟨e₁, e₂, he⟩ := exists_pair_ne (SplExtObj G G)
  let eqv := SplExtObj.equivBFlatActionObj GrpCat.isSemiAbelian G G
  exact ⟨G, G, e₁, e₂, eqv e₁, eqv e₂, hntG, hntG, he, eqv.injective.ne he, rfl, rfl⟩

end InternalActionWitnesses
end CategoryTheory
