module

public import PaperLib.Analysis.OperatorAlgebraClassification.CompactStabilization
public import PaperLib.Analysis.OperatorAlgebraClassification.CompactStability
public import PaperLib.Analysis.OperatorAlgebraClassification.KTheorySuspension
public import PaperLib.Analysis.OperatorAlgebraClassification.MatrixK0
public import PaperLib.Analysis.OperatorAlgebraClassification.SpectralNuclearity
public import PaperLib.Analysis.OperatorAlgebraClassification.SplitExactness
public import PaperLib.Analysis.OperatorAlgebraClassification.UnitaryK1

/-!
# Higson's Universal Bivariant Category $\mathbf{KK}$ and $KK$-Equivalence

Constructs Higson's universal homotopy-invariant, $\mathcal{K}$-stable, split-exact preadditive
category $\mathbf{KK}$ (`CStarAlgebra.KKHom`) on separable non-unital $C^*$-algebras
(`CStarAlgebra.SepCStarAlg`), proves its exact realization into non-unital $K_0$ and $K_1$
(`CStarAlgebra.KKHom.toNonUnitalK0`, `CStarAlgebra.KKHom.toNonUnitalK1`), defines
$KK$-equivalence (`CStarAlgebra.IsKKEquiv`) with homotopy, stable-isomorphism, and $K$-theory
invariance, and proves non-degeneracy (`CStarAlgebra.not_isKKEquiv_complex_punit`).
-/

@[expose] public section
noncomputable section

open TopologicalSpace
open scoped CStarAlgebra ComplexOrder

namespace CStarAlgebra

/-! ### Higson's Universal Bivariant Category $\mathbf{KK}$ and $KK$-Equivalence -/
section UniversalKK

/-- A bundled separable non-unital complex $C^*$-algebra in universe `u`. -/
structure SepCStarAlg.{u} : Type (u + 1) where
  /-- Underlying type of the separable non-unital $C^*$-algebra. -/
  carrier : Type u
  /-- Non-unital $C^*$-algebra structure on `carrier`. -/
  [instCStar : NonUnitalCStarAlgebra carrier]
  /-- Separability of `carrier`. -/
  [instSep : SeparableSpace carrier]

attribute [instance] SepCStarAlg.instCStar SepCStarAlg.instSep

/-- Bundle a separable non-unital $C^*$-algebra `A` as a `SepCStarAlg`. -/
abbrev SepCStarAlg.of.{u} (A : Type u) [NonUnitalCStarAlgebra A] [SeparableSpace A] :
    SepCStarAlg.{u} := ⟨A⟩

/-- Compact stabilization `A ⊗ 𝒦` on `SepCStarAlg`. -/
def SepCStarAlg.stabilize.{u} (A : SepCStarAlg.{u}) : SepCStarAlg.{u} :=
  ⟨CompactStabilization A.carrier⟩

/-- Formal morphism expressions generating Higson's universal homotopy-invariant,
$\mathcal{K}$-stable, split-exact preadditive category $\mathbf{KK}$ on separable $C^*$-algebras
(Higson 1987, Theorem 4.5). -/
inductive KKHomExpr.{u} : SepCStarAlg.{u} → SepCStarAlg.{u} → Type (u + 1)
  | ofHom {A B : SepCStarAlg.{u}} (f : A.carrier →⋆ₙₐ[ℂ] B.carrier) : KKHomExpr A B
  | zero {A B : SepCStarAlg.{u}} : KKHomExpr A B
  | add {A B : SepCStarAlg.{u}} : KKHomExpr A B → KKHomExpr A B → KKHomExpr A B
  | neg {A B : SepCStarAlg.{u}} : KKHomExpr A B → KKHomExpr A B
  | comp {A B C : SepCStarAlg.{u}} : KKHomExpr B C → KKHomExpr A B → KKHomExpr A C
  | stabInv (A : SepCStarAlg.{u}) : KKHomExpr A.stabilize A
  | splitRetract {I E Q : SepCStarAlg.{u}}
      (ι : I.carrier →⋆ₙₐ[ℂ] E.carrier) (π : E.carrier →⋆ₙₐ[ℂ] Q.carrier)
      (s : Q.carrier →⋆ₙₐ[ℂ] E.carrier)
      (hι : Function.Injective ι) (hπs : ∀ q, π (s q) = q)
      (hex : ∀ x, π x = 0 ↔ x ∈ Set.range ι) : KKHomExpr E I

/-- Defining congruence relation on `KKHomExpr` enforcing preadditive category laws, functoriality,
homotopy invariance, $\mathcal{K}$-stability, and split exactness. -/
inductive KKRel.{u} : ∀ {A B : SepCStarAlg.{u}}, KKHomExpr A B → KKHomExpr A B → Prop
  | refl {A B : SepCStarAlg.{u}} (x : KKHomExpr A B) : KKRel x x
  | symm {A B : SepCStarAlg.{u}} {x y : KKHomExpr A B} : KKRel x y → KKRel y x
  | trans {A B : SepCStarAlg.{u}} {x y z : KKHomExpr A B} : KKRel x y → KKRel y z → KKRel x z
  | add_congr {A B : SepCStarAlg.{u}} {x₁ x₂ y₁ y₂ : KKHomExpr A B} :
      KKRel x₁ x₂ → KKRel y₁ y₂ → KKRel (.add x₁ y₁) (.add x₂ y₂)
  | neg_congr {A B : SepCStarAlg.{u}} {x y : KKHomExpr A B} :
      KKRel x y → KKRel (.neg x) (.neg y)
  | comp_congr {A B C : SepCStarAlg.{u}} {f₁ f₂ : KKHomExpr B C} {g₁ g₂ : KKHomExpr A B} :
      KKRel f₁ f₂ → KKRel g₁ g₂ → KKRel (.comp f₁ g₁) (.comp f₂ g₂)
  | add_assoc {A B : SepCStarAlg.{u}} (x y z : KKHomExpr A B) :
      KKRel (.add (.add x y) z) (.add x (.add y z))
  | add_comm {A B : SepCStarAlg.{u}} (x y : KKHomExpr A B) :
      KKRel (.add x y) (.add y x)
  | zero_add {A B : SepCStarAlg.{u}} (x : KKHomExpr A B) :
      KKRel (.add .zero x) x
  | neg_add_cancel {A B : SepCStarAlg.{u}} (x : KKHomExpr A B) :
      KKRel (.add (.neg x) x) .zero
  | comp_assoc {A B C D : SepCStarAlg.{u}}
      (h : KKHomExpr C D) (g : KKHomExpr B C) (f : KKHomExpr A B) :
      KKRel (.comp (.comp h g) f) (.comp h (.comp g f))
  | id_comp {A B : SepCStarAlg.{u}} (f : KKHomExpr A B) :
      KKRel (.comp (.ofHom (NonUnitalStarAlgHom.id ℂ B.carrier)) f) f
  | comp_id {A B : SepCStarAlg.{u}} (f : KKHomExpr A B) :
      KKRel (.comp f (.ofHom (NonUnitalStarAlgHom.id ℂ A.carrier))) f
  | ofHom_comp {A B C : SepCStarAlg.{u}}
      (g : B.carrier →⋆ₙₐ[ℂ] C.carrier) (f : A.carrier →⋆ₙₐ[ℂ] B.carrier) :
      KKRel (.ofHom (g.comp f)) (.comp (.ofHom g) (.ofHom f))
  | add_comp {A B C : SepCStarAlg.{u}} (f₁ f₂ : KKHomExpr B C) (g : KKHomExpr A B) :
      KKRel (.comp (.add f₁ f₂) g) (.add (.comp f₁ g) (.comp f₂ g))
  | comp_add {A B C : SepCStarAlg.{u}} (f : KKHomExpr B C) (g₁ g₂ : KKHomExpr A B) :
      KKRel (.comp f (.add g₁ g₂)) (.add (.comp f g₁) (.comp f g₂))
  | zero_comp {A B C : SepCStarAlg.{u}} (g : KKHomExpr A B) :
      KKRel (.comp (.zero : KKHomExpr B C) g) .zero
  | comp_zero {A B C : SepCStarAlg.{u}} (f : KKHomExpr B C) :
      KKRel (.comp f (.zero : KKHomExpr A B)) .zero
  | ofHom_homotopic {A B : SepCStarAlg.{u}} {f g : A.carrier →⋆ₙₐ[ℂ] B.carrier}
      (h : HomotopicNonUnitalStarAlgHom f g) : KKRel (.ofHom f) (.ofHom g)
  | stabInv_comp_corner (A : SepCStarAlg.{u}) :
      KKRel (.comp (.stabInv A) (.ofHom (CompactStabilization.cornerToCompact A.carrier)))
        (.ofHom (NonUnitalStarAlgHom.id ℂ A.carrier))
  | corner_comp_stabInv (A : SepCStarAlg.{u}) :
      KKRel (.comp (.ofHom (CompactStabilization.cornerToCompact A.carrier)) (.stabInv A))
        (.ofHom (NonUnitalStarAlgHom.id ℂ A.stabilize.carrier))
  | splitRetract_comp_inl {I E Q : SepCStarAlg.{u}}
      (ι : I.carrier →⋆ₙₐ[ℂ] E.carrier) (π : E.carrier →⋆ₙₐ[ℂ] Q.carrier)
      (s : Q.carrier →⋆ₙₐ[ℂ] E.carrier)
      (hι : Function.Injective ι) (hπs : ∀ q, π (s q) = q)
      (hex : ∀ x, π x = 0 ↔ x ∈ Set.range ι) :
      KKRel (.comp (.splitRetract ι π s hι hπs hex) (.ofHom ι))
        (.ofHom (NonUnitalStarAlgHom.id ℂ I.carrier))
  | splitRetract_comp_sec {I E Q : SepCStarAlg.{u}}
      (ι : I.carrier →⋆ₙₐ[ℂ] E.carrier) (π : E.carrier →⋆ₙₐ[ℂ] Q.carrier)
      (s : Q.carrier →⋆ₙₐ[ℂ] E.carrier)
      (hι : Function.Injective ι) (hπs : ∀ q, π (s q) = q)
      (hex : ∀ x, π x = 0 ↔ x ∈ Set.range ι) :
      KKRel (.comp (.splitRetract ι π s hι hπs hex) (.ofHom s)) .zero
  | splitRetract_decomp {I E Q : SepCStarAlg.{u}}
      (ι : I.carrier →⋆ₙₐ[ℂ] E.carrier) (π : E.carrier →⋆ₙₐ[ℂ] Q.carrier)
      (s : Q.carrier →⋆ₙₐ[ℂ] E.carrier)
      (hι : Function.Injective ι) (hπs : ∀ q, π (s q) = q)
      (hex : ∀ x, π x = 0 ↔ x ∈ Set.range ι) :
      KKRel (.add (.comp (.ofHom ι) (.splitRetract ι π s hι hπs hex))
          (.comp (.ofHom s) (.ofHom π)))
        (.ofHom (NonUnitalStarAlgHom.id ℂ E.carrier))

/-- Bivariant $KK$-morphism group $\mathrm{Hom}_{\mathbf{KK}}(A, B) \cong KK(A, B)$ defined as the
universal homotopy-invariant, $\mathcal{K}$-stable, split-exact preadditive category on separable
non-unital $C^*$-algebras (Higson 1987, Theorem 4.5). -/
def KKHom.{u} (A B : SepCStarAlg.{u}) : Type (u + 1) := Quot (@KKRel.{u} A B)

namespace KKHom

/-- Canonical quotient map from formal expressions into `KKHom A B`. -/
def mk.{u} {A B : SepCStarAlg.{u}} (x : KKHomExpr A B) : KKHom A B := Quot.mk _ x

/-- Image `[f] ∈ KK(A, B)` of a non-unital $*$-homomorphism `f : A →⋆ₙₐ[ℂ] B`. -/
def ofHom.{u} {A B : SepCStarAlg.{u}} (f : A.carrier →⋆ₙₐ[ℂ] B.carrier) : KKHom A B :=
  mk (.ofHom f)

/-- Identity morphism `1_A ∈ KK(A, A)`. -/
def id.{u} (A : SepCStarAlg.{u}) : KKHom A A := ofHom (NonUnitalStarAlgHom.id ℂ A.carrier)

/-- Composition (Kasparov intersection product) on `KKHom`. -/
def comp.{u} {A B C : SepCStarAlg.{u}} : KKHom B C → KKHom A B → KKHom A C :=
  Quot.lift₂ (fun f g ↦ mk (.comp f g))
    (fun _ _ _ h ↦ Quot.sound (KKRel.comp_congr (KKRel.refl _) h))
    (fun _ _ _ h ↦ Quot.sound (KKRel.comp_congr h (KKRel.refl _)))

/-- Inverse to the compact stabilization corner embedding `A ↪ A ⊗ 𝒦` in `KK`. -/
def stabInv.{u} (A : SepCStarAlg.{u}) : KKHom A.stabilize A := mk (.stabInv A)

/-- Zero morphism in `KKHom A B`. -/
def zero.{u} {A B : SepCStarAlg.{u}} : KKHom A B := mk .zero

/-- Addition of morphisms in `KKHom A B`. -/
def add.{u} {A B : SepCStarAlg.{u}} : KKHom A B → KKHom A B → KKHom A B :=
  Quot.lift₂ (fun x y ↦ mk (.add x y))
    (fun _ _ _ h ↦ Quot.sound (KKRel.add_congr (KKRel.refl _) h))
    (fun _ _ _ h ↦ Quot.sound (KKRel.add_congr h (KKRel.refl _)))

/-- Negation of a morphism in `KKHom A B`. -/
def neg.{u} {A B : SepCStarAlg.{u}} : KKHom A B → KKHom A B :=
  Quot.lift (fun x ↦ mk (.neg x)) (fun _ _ h ↦ Quot.sound (KKRel.neg_congr h))

/-- Additive commutative group structure on `KKHom A B`. -/
instance instAddCommGroup.{u} (A B : SepCStarAlg.{u}) : AddCommGroup (KKHom A B) where
  zero := zero
  add := add
  neg := neg
  add_assoc x y z := by
    induction x using Quot.ind with | _ x =>
    induction y using Quot.ind with | _ y =>
    induction z using Quot.ind with | _ z =>
    exact Quot.sound (KKRel.add_assoc x y z)
  add_comm x y := by
    induction x using Quot.ind with | _ x =>
    induction y using Quot.ind with | _ y =>
    exact Quot.sound (KKRel.add_comm x y)
  zero_add x := by
    induction x using Quot.ind with | _ x => exact Quot.sound (KKRel.zero_add x)
  add_zero x := by
    induction x using Quot.ind with | _ x =>
      exact (Quot.sound (KKRel.add_comm x .zero)).trans (Quot.sound (KKRel.zero_add x))
  neg_add_cancel x := by
    induction x using Quot.ind with | _ x => exact Quot.sound (KKRel.neg_add_cancel x)
  nsmul := @nsmulRec _ ⟨zero⟩ ⟨add⟩
  zsmul := @zsmulRec _ ⟨zero⟩ ⟨add⟩ ⟨neg⟩ (@nsmulRec _ ⟨zero⟩ ⟨add⟩)

/-- Associativity of composition in `KKHom`. -/
theorem comp_assoc.{u} {A B C D : SepCStarAlg.{u}}
    (h : KKHom C D) (g : KKHom B C) (f : KKHom A B) :
    comp (comp h g) f = comp h (comp g f) := by
  induction h using Quot.ind with | _ h =>
  induction g using Quot.ind with | _ g =>
  induction f using Quot.ind with | _ f =>
  exact Quot.sound (KKRel.comp_assoc h g f)

/-- Left identity law in `KKHom`. -/
@[simp] theorem id_comp.{u} {A B : SepCStarAlg.{u}} (f : KKHom A B) :
    comp (id B) f = f := by
  induction f using Quot.ind with | _ f => exact Quot.sound (KKRel.id_comp f)

/-- Right identity law in `KKHom`. -/
@[simp] theorem comp_id.{u} {A B : SepCStarAlg.{u}} (f : KKHom A B) :
    comp f (id A) = f := by
  induction f using Quot.ind with | _ f => exact Quot.sound (KKRel.comp_id f)

/-- Functoriality of `KKHom.ofHom`. -/
theorem ofHom_comp.{u} {A B C : SepCStarAlg.{u}}
    (g : B.carrier →⋆ₙₐ[ℂ] C.carrier) (f : A.carrier →⋆ₙₐ[ℂ] B.carrier) :
    ofHom (g.comp f) = comp (ofHom g) (ofHom f) :=
  Quot.sound (KKRel.ofHom_comp g f)

/-- Homotopy invariance of `KKHom.ofHom`. -/
theorem ofHom_eq_of_homotopic.{u} {A B : SepCStarAlg.{u}} {f g : A.carrier →⋆ₙₐ[ℂ] B.carrier}
    (h : HomotopicNonUnitalStarAlgHom f g) : ofHom f = ofHom g :=
  Quot.sound (KKRel.ofHom_homotopic h)

/-- Left $\mathcal{K}$-stability identity `stabInv A ∘ [cornerToCompact A] = 1_A`. -/
@[simp] theorem stabInv_comp_corner.{u} (A : SepCStarAlg.{u}) :
    comp (stabInv A) (ofHom (CompactStabilization.cornerToCompact A.carrier)) = id A :=
  Quot.sound (KKRel.stabInv_comp_corner A)

/-- Right $\mathcal{K}$-stability identity `[cornerToCompact A] ∘ stabInv A = 1_{A ⊗ 𝒦}`. -/
@[simp] theorem corner_comp_stabInv.{u} (A : SepCStarAlg.{u}) :
    comp (ofHom (CompactStabilization.cornerToCompact A.carrier)) (stabInv A) = id A.stabilize :=
  Quot.sound (KKRel.corner_comp_stabInv A)

/-- Evaluation of formal `KKHomExpr` morphisms on `NonUnitalK0`. -/
def evalK0Expr.{u} : ∀ {A B : SepCStarAlg.{u}},
    KKHomExpr A B → (NonUnitalK0 A.carrier →+ NonUnitalK0 B.carrier)
  | _, _, .ofHom f => NonUnitalK0.map f
  | _, _, .zero => 0
  | _, _, .add x y => evalK0Expr x + evalK0Expr y
  | _, _, .neg x => -evalK0Expr x
  | _, _, .comp f g => (evalK0Expr f).comp (evalK0Expr g)
  | _, _, .stabInv A =>
      (AddEquiv.ofBijective (NonUnitalK0.map (CompactStabilization.cornerToCompact A.carrier))
        (NonUnitalK0.map_cornerToCompact_bijective A.carrier)).symm.toAddMonoidHom
  | _, _, .splitRetract _ _ _ hι hπs hex => NonUnitalK0.splitExactRetract hι hπs hex

/-- `evalK0Expr` respects the defining congruence `KKRel`. -/
theorem evalK0Expr_rel.{u} {A B : SepCStarAlg.{u}} {x y : KKHomExpr A B}
    (h : KKRel x y) : evalK0Expr x = evalK0Expr y := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | add_congr _ _ ih₁ ih₂ => simp [evalK0Expr, ih₁, ih₂]
  | neg_congr _ ih => simp [evalK0Expr, ih]
  | comp_congr _ _ ih₁ ih₂ => simp [evalK0Expr, ih₁, ih₂]
  | add_assoc _ _ _ => exact add_assoc _ _ _
  | add_comm _ _ => exact add_comm _ _
  | zero_add _ => exact zero_add _
  | neg_add_cancel _ => exact neg_add_cancel _
  | comp_assoc _ _ _ => rfl
  | id_comp _ => simp [evalK0Expr, NonUnitalK0.map_id]
  | comp_id _ => simp [evalK0Expr, NonUnitalK0.map_id]
  | ofHom_comp g f => exact NonUnitalK0.map_comp g f
  | add_comp _ _ _ => apply AddMonoidHom.ext; intro a; simp [evalK0Expr]
  | comp_add _ _ _ => apply AddMonoidHom.ext; intro a; simp [evalK0Expr]
  | zero_comp _ => apply AddMonoidHom.ext; intro a; simp [evalK0Expr]
  | comp_zero _ => apply AddMonoidHom.ext; intro a; simp [evalK0Expr]
  | ofHom_homotopic h => exact NonUnitalK0.map_eq_of_homotopic h
  | stabInv_comp_corner A =>
    apply AddMonoidHom.ext; intro a
    simp only [evalK0Expr, NonUnitalK0.map_id, AddMonoidHom.id_apply]
    exact (AddEquiv.ofBijective (NonUnitalK0.map (CompactStabilization.cornerToCompact A.carrier))
      (NonUnitalK0.map_cornerToCompact_bijective A.carrier)).symm_apply_apply a
  | corner_comp_stabInv A =>
    apply AddMonoidHom.ext; intro a
    simp only [evalK0Expr, NonUnitalK0.map_id, AddMonoidHom.id_apply]
    exact (AddEquiv.ofBijective (NonUnitalK0.map (CompactStabilization.cornerToCompact A.carrier))
      (NonUnitalK0.map_cornerToCompact_bijective A.carrier)).apply_symm_apply a
  | splitRetract_comp_inl ι π s hι hπs hex =>
    apply AddMonoidHom.ext; intro x
    simp only [evalK0Expr, AddMonoidHom.comp_apply, NonUnitalK0.map_id, AddMonoidHom.id_apply]
    exact splitExactRetract_comp_j (NonUnitalK0.splitExact_injective hι hπs hex)
      (fun z ↦ by
        rw [← AddMonoidHom.comp_apply, ← NonUnitalK0.map_comp,
          show π.comp s = NonUnitalStarAlgHom.id ℂ _ by ext a; exact hπs a,
          NonUnitalK0.map_id, AddMonoidHom.id_apply])
      (NonUnitalK0.splitExact_ker_eq_range hι hπs hex) x
  | splitRetract_comp_sec ι π s hι hπs hex =>
    apply AddMonoidHom.ext; intro z
    simp only [evalK0Expr, AddMonoidHom.comp_apply, AddMonoidHom.zero_apply]
    exact splitExactRetract_comp_s (NonUnitalK0.splitExact_injective hι hπs hex)
      (fun w ↦ by
        rw [← AddMonoidHom.comp_apply, ← NonUnitalK0.map_comp,
          show π.comp s = NonUnitalStarAlgHom.id ℂ _ by ext a; exact hπs a,
          NonUnitalK0.map_id, AddMonoidHom.id_apply])
      (NonUnitalK0.splitExact_ker_eq_range hι hπs hex) z
  | splitRetract_decomp ι π s hι hπs hex =>
    apply AddMonoidHom.ext; intro y
    simp only [evalK0Expr, AddMonoidHom.add_apply, AddMonoidHom.comp_apply, NonUnitalK0.map_id,
      AddMonoidHom.id_apply]
    have hspec := splitExactRetract_spec (NonUnitalK0.splitExact_injective hι hπs hex)
      (fun w ↦ by
        rw [← AddMonoidHom.comp_apply, ← NonUnitalK0.map_comp,
          show π.comp s = NonUnitalStarAlgHom.id ℂ _ by ext a; exact hπs a,
          NonUnitalK0.map_id, AddMonoidHom.id_apply])
      (NonUnitalK0.splitExact_ker_eq_range hι hπs hex) y
    dsimp only [NonUnitalK0.splitExactRetract]
    rw [hspec, sub_add_cancel]

/-- Functorial $K_0$-realization `KK(A, B) →+ (K_0(A) →+ K_0(B))`. -/
def toNonUnitalK0.{u} {A B : SepCStarAlg.{u}} :
    KKHom A B →+ (NonUnitalK0 A.carrier →+ NonUnitalK0 B.carrier) where
  toFun := Quot.lift evalK0Expr fun _ _ h ↦ evalK0Expr_rel h
  map_zero' := rfl
  map_add' x y := by
    induction x using Quot.ind with | _ x =>
    induction y using Quot.ind with | _ y => rfl

/-- `toNonUnitalK0` maps `KKHom.id` to the identity homomorphism on `NonUnitalK0`. -/
@[simp] theorem toNonUnitalK0_id.{u} (A : SepCStarAlg.{u}) :
    toNonUnitalK0 (id A) = AddMonoidHom.id (NonUnitalK0 A.carrier) :=
  NonUnitalK0.map_id

/-- `toNonUnitalK0` respects composition in `KKHom`. -/
theorem toNonUnitalK0_comp.{u} {A B C : SepCStarAlg.{u}} (f : KKHom B C) (g : KKHom A B) :
    toNonUnitalK0 (comp f g) = (toNonUnitalK0 f).comp (toNonUnitalK0 g) := by
  induction f using Quot.ind with | _ f =>
  induction g using Quot.ind with | _ g => rfl

/-- Evaluation of formal `KKHomExpr` morphisms on `NonUnitalK1`. -/
def evalK1Expr.{u} : ∀ {A B : SepCStarAlg.{u}},
    KKHomExpr A B → (NonUnitalK1 A.carrier →+ NonUnitalK1 B.carrier)
  | _, _, .ofHom f => NonUnitalK1.map f
  | _, _, .zero => 0
  | _, _, .add x y => evalK1Expr x + evalK1Expr y
  | _, _, .neg x => -evalK1Expr x
  | _, _, .comp f g => (evalK1Expr f).comp (evalK1Expr g)
  | _, _, .stabInv A =>
      (AddEquiv.ofBijective (NonUnitalK1.map (CompactStabilization.cornerToCompact A.carrier))
        (NonUnitalK1.map_cornerToCompact_bijective A.carrier)).symm.toAddMonoidHom
  | _, _, .splitRetract _ _ _ hι hπs hex => NonUnitalK1.splitExactRetract hι hπs hex

/-- `evalK1Expr` respects the defining congruence `KKRel`. -/
theorem evalK1Expr_rel.{u} {A B : SepCStarAlg.{u}} {x y : KKHomExpr A B}
    (h : KKRel x y) : evalK1Expr x = evalK1Expr y := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | add_congr _ _ ih₁ ih₂ => simp [evalK1Expr, ih₁, ih₂]
  | neg_congr _ ih => simp [evalK1Expr, ih]
  | comp_congr _ _ ih₁ ih₂ => simp [evalK1Expr, ih₁, ih₂]
  | add_assoc _ _ _ => exact add_assoc _ _ _
  | add_comm _ _ => exact add_comm _ _
  | zero_add _ => exact zero_add _
  | neg_add_cancel _ => exact neg_add_cancel _
  | comp_assoc _ _ _ => rfl
  | id_comp _ => simp [evalK1Expr, NonUnitalK1.map_id]
  | comp_id _ => simp [evalK1Expr, NonUnitalK1.map_id]
  | ofHom_comp g f => exact NonUnitalK1.map_comp g f
  | add_comp _ _ _ => apply AddMonoidHom.ext; intro a; simp [evalK1Expr]
  | comp_add _ _ _ => apply AddMonoidHom.ext; intro a; simp [evalK1Expr]
  | zero_comp _ => apply AddMonoidHom.ext; intro a; simp [evalK1Expr]
  | comp_zero _ => apply AddMonoidHom.ext; intro a; simp [evalK1Expr]
  | ofHom_homotopic h => exact NonUnitalK1.map_eq_of_homotopic h
  | stabInv_comp_corner A =>
    apply AddMonoidHom.ext; intro a
    simp only [evalK1Expr, NonUnitalK1.map_id, AddMonoidHom.id_apply]
    exact (AddEquiv.ofBijective (NonUnitalK1.map (CompactStabilization.cornerToCompact A.carrier))
      (NonUnitalK1.map_cornerToCompact_bijective A.carrier)).symm_apply_apply a
  | corner_comp_stabInv A =>
    apply AddMonoidHom.ext; intro a
    simp only [evalK1Expr, NonUnitalK1.map_id, AddMonoidHom.id_apply]
    exact (AddEquiv.ofBijective (NonUnitalK1.map (CompactStabilization.cornerToCompact A.carrier))
      (NonUnitalK1.map_cornerToCompact_bijective A.carrier)).apply_symm_apply a
  | splitRetract_comp_inl ι π s hι hπs hex =>
    apply AddMonoidHom.ext; intro x
    simp only [evalK1Expr, AddMonoidHom.comp_apply, NonUnitalK1.map_id, AddMonoidHom.id_apply]
    exact splitExactRetract_comp_j (NonUnitalK1.splitExact_injective hι hπs hex)
      (fun z ↦ by
        rw [← AddMonoidHom.comp_apply, ← NonUnitalK1.map_comp,
          show π.comp s = NonUnitalStarAlgHom.id ℂ _ by ext a; exact hπs a,
          NonUnitalK1.map_id, AddMonoidHom.id_apply])
      (NonUnitalK1.splitExact_ker_eq_range hι hπs hex) x
  | splitRetract_comp_sec ι π s hι hπs hex =>
    apply AddMonoidHom.ext; intro z
    simp only [evalK1Expr, AddMonoidHom.comp_apply, AddMonoidHom.zero_apply]
    exact splitExactRetract_comp_s (NonUnitalK1.splitExact_injective hι hπs hex)
      (fun w ↦ by
        rw [← AddMonoidHom.comp_apply, ← NonUnitalK1.map_comp,
          show π.comp s = NonUnitalStarAlgHom.id ℂ _ by ext a; exact hπs a,
          NonUnitalK1.map_id, AddMonoidHom.id_apply])
      (NonUnitalK1.splitExact_ker_eq_range hι hπs hex) z
  | splitRetract_decomp ι π s hι hπs hex =>
    apply AddMonoidHom.ext; intro y
    simp only [evalK1Expr, AddMonoidHom.add_apply, AddMonoidHom.comp_apply, NonUnitalK1.map_id,
      AddMonoidHom.id_apply]
    have hspec := splitExactRetract_spec (NonUnitalK1.splitExact_injective hι hπs hex)
      (fun w ↦ by
        rw [← AddMonoidHom.comp_apply, ← NonUnitalK1.map_comp,
          show π.comp s = NonUnitalStarAlgHom.id ℂ _ by ext a; exact hπs a,
          NonUnitalK1.map_id, AddMonoidHom.id_apply])
      (NonUnitalK1.splitExact_ker_eq_range hι hπs hex) y
    dsimp only [NonUnitalK1.splitExactRetract]
    rw [hspec, sub_add_cancel]

/-- Functorial $K_1$-realization `KK(A, B) →+ (K_1(A) →+ K_1(B))`. -/
def toNonUnitalK1.{u} {A B : SepCStarAlg.{u}} :
    KKHom A B →+ (NonUnitalK1 A.carrier →+ NonUnitalK1 B.carrier) where
  toFun := Quot.lift evalK1Expr fun _ _ h ↦ evalK1Expr_rel h
  map_zero' := rfl
  map_add' x y := by
    induction x using Quot.ind with | _ x =>
    induction y using Quot.ind with | _ y => rfl

/-- `toNonUnitalK1` maps `KKHom.id` to the identity homomorphism on `NonUnitalK1`. -/
@[simp] theorem toNonUnitalK1_id.{u} (A : SepCStarAlg.{u}) :
    toNonUnitalK1 (id A) = AddMonoidHom.id (NonUnitalK1 A.carrier) :=
  NonUnitalK1.map_id

/-- `toNonUnitalK1` respects composition in `KKHom`. -/
theorem toNonUnitalK1_comp.{u} {A B C : SepCStarAlg.{u}} (f : KKHom B C) (g : KKHom A B) :
    toNonUnitalK1 (comp f g) = (toNonUnitalK1 f).comp (toNonUnitalK1 g) := by
  induction f using Quot.ind with | _ f =>
  induction g using Quot.ind with | _ g => rfl

end KKHom

/-- Two separable non-unital $C^*$-algebras `A` and `B` are *$KK$-equivalent* if they are
isomorphic in Higson's universal category $\mathbf{KK}$ (`KKHom`), equivalently (by Higson 1987,
Theorem 4.5) if there exist invertible Kasparov classes $\alpha \in KK(A, B)$ and
$\beta \in KK(B, A)$ with $\beta \circ \alpha = 1_A$ and $\alpha \circ \beta = 1_B$. -/
def IsKKEquiv.{u} (A B : Type u) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [SeparableSpace A] [SeparableSpace B] : Prop :=
  ∃ (α : KKHom (SepCStarAlg.of A) (SepCStarAlg.of B))
    (β : KKHom (SepCStarAlg.of B) (SepCStarAlg.of A)),
    KKHom.comp β α = KKHom.id (SepCStarAlg.of A) ∧
      KKHom.comp α β = KKHom.id (SepCStarAlg.of B)

namespace IsKKEquiv

/-- Reflexivity of $KK$-equivalence. -/
theorem refl.{u} (A : Type u) [NonUnitalCStarAlgebra A] [SeparableSpace A] : IsKKEquiv A A :=
  ⟨KKHom.id _, KKHom.id _, KKHom.id_comp _, KKHom.id_comp _⟩

/-- Symmetry of $KK$-equivalence. -/
theorem symm.{u} {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [SeparableSpace A] [SeparableSpace B] (h : IsKKEquiv A B) : IsKKEquiv B A := by
  rcases h with ⟨α, β, hβα, hαβ⟩
  exact ⟨β, α, hαβ, hβα⟩

/-- Transitivity of $KK$-equivalence. -/
theorem trans.{u} {A B C : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [NonUnitalCStarAlgebra C] [SeparableSpace A] [SeparableSpace B] [SeparableSpace C]
    (h₁ : IsKKEquiv A B) (h₂ : IsKKEquiv B C) : IsKKEquiv A C := by
  rcases h₁ with ⟨α₁, β₁, h₁L, h₁R⟩
  rcases h₂ with ⟨α₂, β₂, h₂L, h₂R⟩
  refine ⟨KKHom.comp α₂ α₁, KKHom.comp β₁ β₂, ?_, ?_⟩
  · rw [KKHom.comp_assoc, ← KKHom.comp_assoc β₂ α₂ α₁, h₂L, KKHom.id_comp, h₁L]
  · rw [KKHom.comp_assoc, ← KKHom.comp_assoc α₁ β₁ β₂, h₁R, KKHom.id_comp, h₂R]

/-- Every $*$-isomorphism between separable $C^*$-algebras induces a $KK$-equivalence. -/
theorem of_equiv.{u} {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [SeparableSpace A] [SeparableSpace B] (e : A ≃⋆ₐ[ℂ] B) : IsKKEquiv A B := by
  refine ⟨KKHom.ofHom e.toNonUnitalStarAlgHom, KKHom.ofHom e.symm.toNonUnitalStarAlgHom, ?_, ?_⟩
  · rw [← KKHom.ofHom_comp]
    have h : e.symm.toNonUnitalStarAlgHom.comp e.toNonUnitalStarAlgHom =
        NonUnitalStarAlgHom.id ℂ A := NonUnitalStarAlgHom.ext e.symm_apply_apply
    rw [h]; rfl
  · rw [← KKHom.ofHom_comp]
    have h : e.toNonUnitalStarAlgHom.comp e.symm.toNonUnitalStarAlgHom =
        NonUnitalStarAlgHom.id ℂ B := NonUnitalStarAlgHom.ext e.apply_symm_apply
    rw [h]; rfl

/-- Every non-unital homotopy equivalence between separable $C^*$-algebras induces a
$KK$-equivalence. -/
theorem of_homotopyEquiv.{u} {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [SeparableSpace A] [SeparableSpace B]
    (f : A →⋆ₙₐ[ℂ] B) (g : B →⋆ₙₐ[ℂ] A)
    (hfg : HomotopicNonUnitalStarAlgHom (f.comp g) (NonUnitalStarAlgHom.id ℂ B))
    (hgf : HomotopicNonUnitalStarAlgHom (g.comp f) (NonUnitalStarAlgHom.id ℂ A)) :
    IsKKEquiv A B := by
  refine ⟨KKHom.ofHom f, KKHom.ofHom g, ?_, ?_⟩
  · rw [← KKHom.ofHom_comp, KKHom.ofHom_eq_of_homotopic hgf]; rfl
  · rw [← KKHom.ofHom_comp, KKHom.ofHom_eq_of_homotopic hfg]; rfl

/-- Every separable $C^*$-algebra `A` is $KK$-equivalent to its compact stabilization
`CompactStabilization A` ($A \otimes \mathcal{K}$). -/
theorem compactStabilization.{u} (A : Type u) [NonUnitalCStarAlgebra A] [SeparableSpace A] :
    IsKKEquiv A (CompactStabilization A) :=
  ⟨KKHom.ofHom (CompactStabilization.cornerToCompact A), KKHom.stabInv (SepCStarAlg.of A),
    KKHom.stabInv_comp_corner _, KKHom.corner_comp_stabInv _⟩

/-- Stably isomorphic (equivalently, strongly Morita equivalent) separable $C^*$-algebras are
$KK$-equivalent. -/
theorem of_stablyIso.{u} {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [SeparableSpace A] [SeparableSpace B]
    (e : CompactStabilization A ≃⋆ₐ[ℂ] CompactStabilization B) : IsKKEquiv A B :=
  (compactStabilization A).trans ((of_equiv e).trans (compactStabilization B).symm)

/-- $KK$-equivalent separable $C^*$-algebras have isomorphic $K_0$-groups. -/
theorem nonempty_nonUnitalK0_addEquiv.{u} {A B : Type u} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] [SeparableSpace A] [SeparableSpace B] (h : IsKKEquiv A B) :
    Nonempty (NonUnitalK0 A ≃+ NonUnitalK0 B) := by
  rcases h with ⟨α, β, hL, hR⟩
  have hba : (KKHom.toNonUnitalK0 β).comp (KKHom.toNonUnitalK0 α) = AddMonoidHom.id _ := by
    rw [← KKHom.toNonUnitalK0_comp, hL, KKHom.toNonUnitalK0_id]
  have hab : (KKHom.toNonUnitalK0 α).comp (KKHom.toNonUnitalK0 β) = AddMonoidHom.id _ := by
    rw [← KKHom.toNonUnitalK0_comp, hR, KKHom.toNonUnitalK0_id]
  exact ⟨{ toFun := KKHom.toNonUnitalK0 α
           invFun := KKHom.toNonUnitalK0 β
           left_inv := fun x ↦ DFunLike.congr_fun hba x
           right_inv := fun y ↦ DFunLike.congr_fun hab y
           map_add' := (KKHom.toNonUnitalK0 α).map_add }⟩

/-- $KK$-equivalent separable $C^*$-algebras have isomorphic $K_1$-groups. -/
theorem nonempty_nonUnitalK1_addEquiv.{u} {A B : Type u} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] [SeparableSpace A] [SeparableSpace B] (h : IsKKEquiv A B) :
    Nonempty (NonUnitalK1 A ≃+ NonUnitalK1 B) := by
  rcases h with ⟨α, β, hL, hR⟩
  have hba : (KKHom.toNonUnitalK1 β).comp (KKHom.toNonUnitalK1 α) = AddMonoidHom.id _ := by
    rw [← KKHom.toNonUnitalK1_comp, hL, KKHom.toNonUnitalK1_id]
  have hab : (KKHom.toNonUnitalK1 α).comp (KKHom.toNonUnitalK1 β) = AddMonoidHom.id _ := by
    rw [← KKHom.toNonUnitalK1_comp, hR, KKHom.toNonUnitalK1_id]
  exact ⟨{ toFun := KKHom.toNonUnitalK1 α
           invFun := KKHom.toNonUnitalK1 β
           left_inv := fun x ↦ DFunLike.congr_fun hba x
           right_inv := fun y ↦ DFunLike.congr_fun hab y
           map_add' := (KKHom.toNonUnitalK1 α).map_add }⟩

end IsKKEquiv

/-- Non-degeneracy witness for `IsKKEquiv`: $\mathbb{C}$ is not $KK$-equivalent to the zero
$C^*$-algebra `CStarMatrix (Fin 0) (Fin 0) ℂ` (since $K_0(\mathbb{C}) \cong \mathbb{Z}$ is
nontrivial while $K_0(\{0\}) = 0$). -/
theorem not_isKKEquiv_complex_punit : ¬ IsKKEquiv ℂ (CStarMatrix (Fin 0) (Fin 0) ℂ) := by
  intro hkk
  obtain ⟨e⟩ := hkk.nonempty_nonUnitalK0_addEquiv
  have _ : Subsingleton (CStarMatrix (Fin 0) (Fin 0) ℂ) :=
    ⟨fun _ _ ↦ CStarMatrix.ext fun i ↦ i.elim0⟩
  have hsub : Subsingleton (NonUnitalK0 (CStarMatrix (Fin 0) (Fin 0) ℂ)) := by
    refine ⟨fun x y ↦ ?_⟩
    have h0 : ∀ z : NonUnitalK0 (CStarMatrix (Fin 0) (Fin 0) ℂ), z = 0 := fun z ↦ by
      have hid : NonUnitalStarAlgHom.id ℂ (CStarMatrix (Fin 0) (Fin 0) ℂ) = 0 :=
        NonUnitalStarAlgHom.ext fun a ↦ Subsingleton.elim _ _
      have hz := DFunLike.congr_fun (congrArg NonUnitalK0.map hid) z
      rw [NonUnitalK0.map_id, AddMonoidHom.id_apply] at hz
      rw [hz]
      apply NonUnitalK0.ext
      rw [NonUnitalK0.val_map, NonUnitalK0.val_zero, starMap_zero_eq]
      have hcomp := orderedK0_map_comp_eq (unitizationInl (CStarMatrix (Fin 0) (Fin 0) ℂ))
        (unitizationFst (CStarMatrix (Fin 0) (Fin 0) ℂ))
        ((unitizationInl (CStarMatrix (Fin 0) (Fin 0) ℂ)).comp
          (unitizationFst (CStarMatrix (Fin 0) (Fin 0) ℂ))) (fun _ ↦ rfl)
      rw [← DFunLike.congr_fun hcomp z.val, AddMonoidHom.comp_apply, z.val_mem, map_zero]
    rw [h0 x, h0 y]
  have hsubC : Subsingleton (NonUnitalK0 ℂ) := e.toEquiv.subsingleton_congr.mpr hsub
  have heC : NonUnitalK0 ℂ ≃+ StarProjection.OrderedK0 ℂ :=
    (NonUnitalK0.unitalEquiv ℂ).symm
  have hZ : StarProjection.OrderedK0 ℂ ≃+ ℤ :=
    StarProjection.orderedK0EquivIntOfEquivNat StarProjection.projectionMonoidComplexEquivNat
  have hsubZ : Subsingleton ℤ := (heC.trans hZ).symm.toEquiv.subsingleton_congr.mpr hsubC
  exact zero_ne_one (Subsingleton.elim (0 : ℤ) 1)

end UniversalKK

end CStarAlgebra
