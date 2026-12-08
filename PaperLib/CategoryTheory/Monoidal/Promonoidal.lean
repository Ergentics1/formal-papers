module

public import Mathlib.CategoryTheory.Products.Associator
public import Mathlib.CategoryTheory.Profunctor.Comp

/-!
# Promonoidal Categories, Symmetric Promonoidal Categories, and Multiplicative Kernels

Day's theory of promonoidal categories, symmetric promonoidal categories, and multiplicative
kernels (Day 1970, Day 1973):

* **Coends (`CategoryTheory.Promonoidal`)**: `tensorLeft`, `tensorRight`, `presheafCompProf`,
  `assocLeftProf`, `assocRightProf`, `leftUnitorProf`, `rightUnitorProf`, `TripleAssocRight`,
  `pentagonLeftStep`, `pentagonRightStep`, `explicitAssocLeftIso`, `explicitAssocRightIso`,
  `explicitAssociatorNatIso`, `kernelTensorLeftProf`, `kernelTensorRightProf`, `kernelTripleRight`,
  `kernelAssocLeftStep`, `kernelAssocRightStep`, `kernelLeftUnitalStep`, `kernelRightUnitalStep`.
* **Promonoidal categories**: `CategoryTheory.PromonoidalCategory`, `.ofExplicit`,
  `CategoryTheory.SymmetricPromonoidalCategory`, `.braidingIso`.
* **Multiplicative kernels**: `CategoryTheory.MultiplicativeKernel` (profunctor `K` with
  `tensorIso : K ∘ P ≅ Q ∘ (K × K)` and `unitIso : K ∘ I ≅ J` satisfying associativity and
  left/right unitality coherence), `.ofComponents`, `.ofSameUniv`, `.ofIso`, `.id`, `.idSmall`.
-/

@[expose] public section
universe w w₁ w₂ v v₁ v₂ u u₁ u₂
namespace CategoryTheory
open Opposite Limits TypeCat

namespace Promonoidal
section CoendComposition
section TensorCurrying
variable {C : Type u} [Category.{v} C]
private lemma tensor_map_id_app (P : Profunctor.{w} (C × C) C) (X Y : C) (W : Cᵒᵖ)
    (p : (P.obj (X, Y)).obj W) : (P.map ((𝟙 X, 𝟙 Y) : (X, Y) ⟶ (X, Y))).app W p = p :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (P.map_id (X, Y)) W) p
private lemma tensor_map_comp_left (P : Profunctor.{w} (C × C) C) (X : C) {Y₁ Y₂ Y₃ : C}
    (f : Y₁ ⟶ Y₂) (g : Y₂ ⟶ Y₃) : P.map ((𝟙 X, f ≫ g) : (X, Y₁) ⟶ (X, Y₃)) =
      P.map ((𝟙 X, f) : (X, Y₁) ⟶ (X, Y₂)) ≫ P.map ((𝟙 X, g) : (X, Y₂) ⟶ (X, Y₃)) := by
  rw [← P.map_comp]; congr 1; exact Prod.ext (Category.id_comp (𝟙 X)).symm rfl
private lemma tensor_map_comp_right (P : Profunctor.{w} (C × C) C) {X₁ X₂ X₃ : C}
    (f : X₁ ⟶ X₂) (g : X₂ ⟶ X₃) (Y : C) : P.map ((f ≫ g, 𝟙 Y) : (X₁, Y) ⟶ (X₃, Y)) =
      P.map ((f, 𝟙 Y) : (X₁, Y) ⟶ (X₂, Y)) ≫ P.map ((g, 𝟙 Y) : (X₂, Y) ⟶ (X₃, Y)) := by
  rw [← P.map_comp]; congr 1; exact Prod.ext rfl (Category.id_comp (𝟙 Y)).symm
/-- Left-curried profunctor `Y ↦ P(X, Y; -)` fixing the first argument of `P`. -/
@[simps! obj map]
def tensorLeft (P : Profunctor.{max u w} (C × C) C) (X : C) : Profunctor.{max u w} C C :=
  { obj Y := P.obj (X, Y), map g := P.map (𝟙 X, g), map_id Y := P.map_id (X, Y),
    map_comp f g := by exact tensor_map_comp_left P X f g }
/-- Right-curried profunctor `X ↦ P(X, Y; -)` fixing the second argument of `P`. -/
@[simps! obj map]
def tensorRight (P : Profunctor.{max u w} (C × C) C) (Y : C) : Profunctor.{max u w} C C :=
  { obj X := P.obj (X, Y), map f := P.map (f, 𝟙 Y), map_id X := P.map_id (X, Y),
    map_comp f g := by exact tensor_map_comp_right P f g Y }
end TensorCurrying
section PresheafComp
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
/-- Coend composition `Y ↦ ∫^ A, F(A) × Q(A; Y)` of a presheaf `F` with a profunctor `Q`. -/
@[simps! obj map]
def presheafCompProf (F : Cᵒᵖ ⥤ Type max u₁ w) (Q : Profunctor.{max u₁ w} C D) :
    Dᵒᵖ ⥤ Type max u₁ w :=
  (Profunctor.comp ((Functor.const PUnit.{u₁ + 1}).obj F) Q).obj PUnit.unit
variable {F F' : Cᵒᵖ ⥤ Type max u₁ w} {Q Q' : Profunctor.{max u₁ w} C D}
namespace presheafCompProf
/-- Canonical representative `⟦A, x, q⟧` in `(presheafCompProf F Q).obj (op Y)`. -/
def mk (Y : D) (A : C) (x : F.obj (op A)) (q : (Q.obj A).obj (op Y)) :
    (presheafCompProf F Q).obj (op Y) := Quot.mk _ ⟨A, x, q⟩
/-- Soundness of the coend relation for `presheafCompProf.mk`. -/
lemma mk_eq_of_map {Y : D} {A A' : C} (f : A ⟶ A') (x : F.obj (op A')) (q : (Q.obj A).obj (op Y)) :
    mk Y A (F.map f.op x) q = mk Y A' x ((Q.map f).app (op Y) q) :=
  Quot.sound (Types.coendRel.mk
    (F := Profunctor.compDiagram ((Functor.const PUnit.{u₁ + 1}).obj F) Q PUnit.unit Y) f (x, q))
/-- Universal cowedge descent out of `(presheafCompProf F Q).obj (op Y)`. -/
def desc {Y : D} {α : Type*} (φ : ∀ A : C, F.obj (op A) → (Q.obj A).obj (op Y) → α)
    (hφ : ∀ {A A' : C} (f : A ⟶ A') (x : F.obj (op A')) (q : (Q.obj A).obj (op Y)),
      φ A (F.map f.op x) q = φ A' x ((Q.map f).app (op Y) q)) :
    (presheafCompProf F Q).obj (op Y) → α :=
  Quot.lift (fun ⟨A, x, q⟩ ↦ φ A x q) fun _ _ h ↦ by cases h with | mk f y => exact hφ f y.1 y.2
@[simp] lemma desc_mk {Y : D} {α : Type*} {φ hφ} (A : C) (x q) :
    desc (F := F) (Q := Q) (Y := Y) (α := α) φ hφ (mk Y A x q) = φ A x q := rfl
/-- Induction principle on `(presheafCompProf F Q).obj W` avoiding direct unfolding of `Quot`. -/
@[elab_as_elim]
lemma inductionOn {W : Dᵒᵖ} {motive : (presheafCompProf F Q).obj W → Prop}
    (z : (presheafCompProf F Q).obj W) (h : ∀ (A : C) (x : F.obj (op A)) (q : (Q.obj A).obj W),
      motive (mk W.unop A x q)) : motive z := Quot.inductionOn z fun ⟨A, x, q⟩ ↦ h A x q
/-- Functorial action of `presheafCompProf` on natural transformations. -/
def map (α : F ⟶ F') (β : Q ⟶ Q') (Y : D) :
    (presheafCompProf F Q).obj (op Y) ⟶ (presheafCompProf F' Q').obj (op Y) :=
  ↾desc (fun A x q ↦ mk Y A ((α.app (op A)) x) (((β.app A).app (op Y)) q)) (fun {A A'} f x q ↦ by
    have h1 := ConcreteCategory.congr_hom (α.naturality f.op) x
    have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app (β.naturality f) (op Y)) q
    dsimp at h1 h2; rw [h1, h2]
    exact mk_eq_of_map f ((α.app (op A')) x) (((β.app A).app (op Y)) q))
@[simp] lemma map_mk (α : F ⟶ F') (β : Q ⟶ Q') (Y : D) (A : C) (x q) :
    map α β Y (mk Y A x q) = mk Y A ((α.app (op A)) x) (((β.app A).app (op Y)) q) := rfl
/-- Natural transformation `presheafCompProf F Q ⟶ presheafCompProf F' Q'`. -/
@[simps! app]
def mapNatTrans (α : F ⟶ F') (β : Q ⟶ Q') : presheafCompProf F Q ⟶ presheafCompProf F' Q' :=
  { app W := map α β W.unop, naturality {W W'} k := by
      ext z; exact inductionOn z fun A x q ↦ congrArg (mk (Q := Q') W'.unop A (α.app (op A) x))
        (ConcreteCategory.congr_hom ((β.app A).naturality k) q) }
@[simp] lemma mapNatTrans_id (F : Cᵒᵖ ⥤ Type max u₁ w) (Q : Profunctor.{max u₁ w} C D) :
    mapNatTrans (𝟙 F) (𝟙 Q) = 𝟙 (presheafCompProf F Q) := by
  ext W z; exact inductionOn z fun _ _ _ ↦ rfl
@[simp] lemma mapNatTrans_comp {F₁ F₂ F₃ : Cᵒᵖ ⥤ Type max u₁ w}
    {Q₁ Q₂ Q₃ : Profunctor.{max u₁ w} C D} (α₁ : F₁ ⟶ F₂) (α₂ : F₂ ⟶ F₃)
    (β₁ : Q₁ ⟶ Q₂) (β₂ : Q₂ ⟶ Q₃) :
    mapNatTrans (α₁ ≫ α₂) (β₁ ≫ β₂) = mapNatTrans α₁ β₁ ≫ mapNatTrans α₂ β₂ := by
  ext W z; exact inductionOn z fun _ _ _ ↦ rfl
/-- Natural isomorphism `presheafCompProf F Q ≅ presheafCompProf F' Q'`. -/
def mapNatIso (α : F ≅ F') (β : Q ≅ Q') : presheafCompProf F Q ≅ presheafCompProf F' Q' :=
  { hom := mapNatTrans α.hom β.hom, inv := mapNatTrans α.inv β.inv,
    hom_inv_id := by rw [← mapNatTrans_comp, α.hom_inv_id, β.hom_inv_id, mapNatTrans_id],
    inv_hom_id := by rw [← mapNatTrans_comp, α.inv_hom_id, β.inv_hom_id, mapNatTrans_id] }
end presheafCompProf
@[simp] lemma presheafCompProf_map_mk {W W' : Dᵒᵖ} (k : W ⟶ W') (A : C) (x q) :
    (presheafCompProf F Q).map k (presheafCompProf.mk W.unop A x q) =
      presheafCompProf.mk W'.unop A x ((Q.obj A).map k q) := rfl
end PresheafComp
variable {C : Type u} [Category.{v} C]
/-- Natural transformation `tensorRight P Y ⟶ tensorRight P Y'` induced by `g : Y ⟶ Y'`. -/
@[simps! app]
def tensorRightMap (P : Profunctor.{max u w} (C × C) C) {Y Y' : C} (g : Y ⟶ Y') :
    tensorRight P Y ⟶ tensorRight P Y' where
  app A := P.map ((𝟙 A, g) : (A, Y) ⟶ (A, Y'))
  naturality {A A'} f := by
    change P.map ((f, 𝟙 Y) : (A, Y) ⟶ (A', Y)) ≫ P.map ((𝟙 A', g) : (A', Y) ⟶ (A', Y')) =
      P.map ((𝟙 A, g) : (A, Y) ⟶ (A, Y')) ≫ P.map ((f, 𝟙 Y') : (A, Y') ⟶ (A', Y'))
    rw [← P.map_comp, ← P.map_comp]; congr 1; exact Prod.ext (by simp) (by simp)
@[simp] lemma tensorRightMap_id (P : Profunctor.{max u w} (C × C) C) (Y : C) :
    tensorRightMap P (𝟙 Y) = 𝟙 (tensorRight P Y) := by ext A : 2; exact P.map_id (A, Y)
@[simp] lemma tensorRightMap_comp (P : Profunctor.{max u w} (C × C) C) {Y₁ Y₂ Y₃ : C}
    (g₁ : Y₁ ⟶ Y₂) (g₂ : Y₂ ⟶ Y₃) : tensorRightMap P (g₁ ≫ g₂) = tensorRightMap P g₁ ≫
      tensorRightMap P g₂ := by ext A : 2; exact tensor_map_comp_left P A g₁ g₂
/-- Natural transformation `tensorLeft P X ⟶ tensorLeft P X'` induced by `f : X ⟶ X'`. -/
@[simps! app]
def tensorLeftMap (P : Profunctor.{max u w} (C × C) C) {X X' : C} (f : X ⟶ X') :
    tensorLeft P X ⟶ tensorLeft P X' where
  app A := P.map ((f, 𝟙 A) : (X, A) ⟶ (X', A))
  naturality {A A'} g := by
    change P.map ((𝟙 X, g) : (X, A) ⟶ (X, A')) ≫ P.map ((f, 𝟙 A') : (X, A') ⟶ (X', A')) =
      P.map ((f, 𝟙 A) : (X, A) ⟶ (X', A)) ≫ P.map ((𝟙 X', g) : (X', A) ⟶ (X', A'))
    rw [← P.map_comp, ← P.map_comp]; congr 1; exact Prod.ext (by simp) (by simp)
@[simp] lemma tensorLeftMap_id (P : Profunctor.{max u w} (C × C) C) (X : C) :
    tensorLeftMap P (𝟙 X) = 𝟙 (tensorLeft P X) := by ext A : 2; exact P.map_id (X, A)
@[simp] lemma tensorLeftMap_comp (P : Profunctor.{max u w} (C × C) C) {X₁ X₂ X₃ : C}
    (f₁ : X₁ ⟶ X₂) (f₂ : X₂ ⟶ X₃) : tensorLeftMap P (f₁ ≫ f₂) = tensorLeftMap P f₁ ≫
      tensorLeftMap P f₂ := by ext A : 2; exact tensor_map_comp_right P f₁ f₂ A
/-- Left-associated ternary profunctor `((X, Y), Z) ↦ ∫^ A, P(X, Y; A) × P(A, Z; -)`. -/
@[simps! obj map]
def assocLeftProf (P : Profunctor.{max u w} (C × C) C) : Profunctor.{max u w} ((C × C) × C) C :=
  { obj T := presheafCompProf (P.obj T.1) (tensorRight P T.2)
    map f := presheafCompProf.mapNatTrans (P.map f.1) (tensorRightMap P f.2)
    map_id T := by
      change presheafCompProf.mapNatTrans (P.map (𝟙 T.1)) (tensorRightMap P (𝟙 T.2)) = _
      rw [P.map_id, tensorRightMap_id, presheafCompProf.mapNatTrans_id]
    map_comp f g := by
      change presheafCompProf.mapNatTrans (P.map (f.1 ≫ g.1)) (tensorRightMap P (f.2 ≫ g.2)) = _
      rw [P.map_comp, tensorRightMap_comp, presheafCompProf.mapNatTrans_comp] }
namespace assocLeftProf
/-- Canonical representative in `((assocLeftProf P).obj ((X, Y), Z)).obj (op W)`. -/
def mk (P : Profunctor.{max u w} (C × C) C) (X Y Z W A : C)
    (pXY : (P.obj (X, Y)).obj (op A)) (pAZ : (P.obj (A, Z)).obj (op W)) :
    ((assocLeftProf P).obj ((X, Y), Z)).obj (op W) :=
  presheafCompProf.mk (Q := tensorRight P Z) W A pXY pAZ
variable {P : Profunctor.{max u w} (C × C) C}
/-- Soundness of the coend relation for `assocLeftProf.mk`. -/
lemma mk_eq_of_map {X Y Z W A A' : C} (f : A ⟶ A') (pXY pAZ) :
    mk P X Y Z W A ((P.obj (X, Y)).map f.op pXY) pAZ =
      mk P X Y Z W A' pXY ((P.map (f, 𝟙 Z)).app (op W) pAZ) :=
  presheafCompProf.mk_eq_of_map (Q := tensorRight P Z) f pXY pAZ
/-- Universal cowedge descent out of `((assocLeftProf P).obj ((X, Y), Z)).obj (op W)`. -/
def desc {X Y Z W : C} {α : Type*}
    (φ : ∀ A : C, (P.obj (X, Y)).obj (op A) → (P.obj (A, Z)).obj (op W) → α)
    (hφ : ∀ {A A' : C} (f : A ⟶ A') (pXY) (pAZ),
      φ A ((P.obj (X, Y)).map f.op pXY) pAZ = φ A' pXY ((P.map (f, 𝟙 Z)).app (op W) pAZ)) :
    ((assocLeftProf P).obj ((X, Y), Z)).obj (op W) → α :=
  presheafCompProf.desc (Q := tensorRight P Z) φ hφ
@[simp] lemma desc_mk {X Y Z W : C} {α : Type*} {φ hφ} (A : C) (pXY pAZ) :
    desc (P := P) (α := α) φ hφ (mk P X Y Z W A pXY pAZ) = φ A pXY pAZ := rfl
/-- Induction principle on `((assocLeftProf P).obj ((X, Y), Z)).obj W`. -/
@[elab_as_elim] lemma inductionOn {X Y Z : C} {W : Cᵒᵖ}
    {motive : ((assocLeftProf P).obj ((X, Y), Z)).obj W → Prop} (z)
    (h : ∀ (A : C) (pXY pAZ), motive (mk P X Y Z W.unop A pXY pAZ)) : motive z :=
  presheafCompProf.inductionOn (Q := tensorRight P Z) z h
end assocLeftProf
@[simp] lemma assocLeftProf_obj_map_mk {P : Profunctor.{max u w} (C × C) C} {X Y Z : C}
    {W W' : Cᵒᵖ} (k : W ⟶ W') (A : C) (pXY pAZ) :
    ((assocLeftProf P).obj ((X, Y), Z)).map k (assocLeftProf.mk P X Y Z W.unop A pXY pAZ) =
      assocLeftProf.mk P X Y Z W'.unop A pXY ((P.obj (A, Z)).map k pAZ) := rfl
@[simp] lemma assocLeftProf_map_app_mk {P : Profunctor.{max u w} (C × C) C}
    {X X' Y Y' Z Z' W : C} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') (A : C) (pXY pAZ) :
    ((assocLeftProf P).map (((f, g), h) : ((X, Y), Z) ⟶ ((X', Y'), Z'))).app (op W)
        (assocLeftProf.mk P X Y Z W A pXY pAZ) = assocLeftProf.mk P X' Y' Z' W A
          ((P.map (f, g)).app (op A) pXY) ((P.map (𝟙 A, h)).app (op W) pAZ) := rfl
/-- Right-associated ternary profunctor `(X, (Y, Z)) ↦ ∫^ A, P(Y, Z; A) × P(X, A; -)`. -/
@[simps! obj map]
def assocRightProf (P : Profunctor.{max u w} (C × C) C) : Profunctor.{max u w} (C × (C × C)) C :=
  { obj T := presheafCompProf (P.obj T.2) (tensorLeft P T.1)
    map f := presheafCompProf.mapNatTrans (P.map f.2) (tensorLeftMap P f.1)
    map_id T := by
      change presheafCompProf.mapNatTrans (P.map (𝟙 T.2)) (tensorLeftMap P (𝟙 T.1)) = _
      rw [P.map_id, tensorLeftMap_id, presheafCompProf.mapNatTrans_id]
    map_comp f g := by
      change presheafCompProf.mapNatTrans (P.map (f.2 ≫ g.2)) (tensorLeftMap P (f.1 ≫ g.1)) = _
      rw [P.map_comp, tensorLeftMap_comp, presheafCompProf.mapNatTrans_comp] }
namespace assocRightProf
/-- Canonical representative in `((assocRightProf P).obj (X, (Y, Z))).obj (op W)`. -/
def mk (P : Profunctor.{max u w} (C × C) C) (X Y Z W A : C)
    (pYZ : (P.obj (Y, Z)).obj (op A)) (pXA : (P.obj (X, A)).obj (op W)) :
    ((assocRightProf P).obj (X, (Y, Z))).obj (op W) :=
  presheafCompProf.mk (Q := tensorLeft P X) W A pYZ pXA
variable {P : Profunctor.{max u w} (C × C) C}
/-- Soundness of the coend relation for `assocRightProf.mk`. -/
lemma mk_eq_of_map {X Y Z W A A' : C} (f : A ⟶ A') (pYZ pXA) :
    mk P X Y Z W A ((P.obj (Y, Z)).map f.op pYZ) pXA =
      mk P X Y Z W A' pYZ ((P.map (𝟙 X, f)).app (op W) pXA) :=
  presheafCompProf.mk_eq_of_map (Q := tensorLeft P X) f pYZ pXA
/-- Universal cowedge descent out of `((assocRightProf P).obj (X, (Y, Z))).obj (op W)`. -/
def desc {X Y Z W : C} {α : Type*}
    (φ : ∀ A : C, (P.obj (Y, Z)).obj (op A) → (P.obj (X, A)).obj (op W) → α)
    (hφ : ∀ {A A' : C} (f : A ⟶ A') (pYZ) (pXA),
      φ A ((P.obj (Y, Z)).map f.op pYZ) pXA = φ A' pYZ ((P.map (𝟙 X, f)).app (op W) pXA)) :
    ((assocRightProf P).obj (X, (Y, Z))).obj (op W) → α :=
  presheafCompProf.desc (Q := tensorLeft P X) φ hφ
@[simp] lemma desc_mk {X Y Z W : C} {α : Type*} {φ hφ} (A : C) (pYZ pXA) :
    desc (P := P) (α := α) φ hφ (mk P X Y Z W A pYZ pXA) = φ A pYZ pXA := rfl
/-- Induction principle on `((assocRightProf P).obj (X, (Y, Z))).obj W`. -/
@[elab_as_elim] lemma inductionOn {X Y Z : C} {W : Cᵒᵖ}
    {motive : ((assocRightProf P).obj (X, (Y, Z))).obj W → Prop} (z)
    (h : ∀ (A : C) (pYZ pXA), motive (mk P X Y Z W.unop A pYZ pXA)) : motive z :=
  presheafCompProf.inductionOn (Q := tensorLeft P X) z h
end assocRightProf
@[simp] lemma assocRightProf_obj_map_mk {P : Profunctor.{max u w} (C × C) C} {X Y Z : C}
    {W W' : Cᵒᵖ} (k : W ⟶ W') (A : C) (pYZ pXA) :
    ((assocRightProf P).obj (X, (Y, Z))).map k (assocRightProf.mk P X Y Z W.unop A pYZ pXA) =
      assocRightProf.mk P X Y Z W'.unop A pYZ ((P.obj (X, A)).map k pXA) := rfl
@[simp] lemma assocRightProf_map_app_mk {P : Profunctor.{max u w} (C × C) C}
    {X X' Y Y' Z Z' W : C} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') (A : C) (pYZ pXA) :
    ((assocRightProf P).map ((f, (g, h)) : (X, (Y, Z)) ⟶ (X', (Y', Z')))).app (op W)
        (assocRightProf.mk P X Y Z W A pYZ pXA) = assocRightProf.mk P X' Y' Z' W A
          ((P.map (g, h)).app (op A) pYZ) ((P.map (f, 𝟙 A)).app (op W) pXA) := rfl
/-- Left unit composite profunctor `Y ↦ ∫^ A, J(A) × P(A, Y; -)`. -/
@[simps! obj map]
def leftUnitorProf (P : Profunctor.{max u w} (C × C) C) (J : Cᵒᵖ ⥤ Type max u w) :
    Profunctor.{max u w} C C :=
  { obj Y := presheafCompProf J (tensorRight P Y)
    map g := presheafCompProf.mapNatTrans (𝟙 J) (tensorRightMap P g)
    map_id Y := by rw [tensorRightMap_id, presheafCompProf.mapNatTrans_id]
    map_comp f g := by simp [← presheafCompProf.mapNatTrans_comp] }
namespace leftUnitorProf
/-- Canonical representative in `((leftUnitorProf P J).obj Y).obj (op W)`. -/
def mk (P : Profunctor.{max u w} (C × C) C) (J : Cᵒᵖ ⥤ Type max u w) (Y W A : C)
    (j : J.obj (op A)) (pAY : (P.obj (A, Y)).obj (op W)) :
    ((leftUnitorProf P J).obj Y).obj (op W) := presheafCompProf.mk (Q := tensorRight P Y) W A j pAY
variable {P : Profunctor.{max u w} (C × C) C} {J : Cᵒᵖ ⥤ Type max u w}
/-- Soundness of the coend relation for `leftUnitorProf.mk`. -/
lemma mk_eq_of_map {Y W A A' : C} (f : A ⟶ A') (j pAY) :
    mk P J Y W A (J.map f.op j) pAY = mk P J Y W A' j ((P.map (f, 𝟙 Y)).app (op W) pAY) :=
  presheafCompProf.mk_eq_of_map (Q := tensorRight P Y) f j pAY
/-- Universal cowedge descent out of `((leftUnitorProf P J).obj Y).obj (op W)`. -/
def desc {Y W : C} {α : Type*} (φ : ∀ A : C, J.obj (op A) → (P.obj (A, Y)).obj (op W) → α)
    (hφ : ∀ {A A' : C} (f : A ⟶ A') (j pAY),
      φ A (J.map f.op j) pAY = φ A' j ((P.map (f, 𝟙 Y)).app (op W) pAY)) :
    ((leftUnitorProf P J).obj Y).obj (op W) → α := presheafCompProf.desc (Q := tensorRight P Y) φ hφ
@[simp] lemma desc_mk {Y W : C} {α : Type*} {φ hφ} (A : C) (j pAY) :
    desc (P := P) (J := J) (α := α) φ hφ (mk P J Y W A j pAY) = φ A j pAY := rfl
/-- Induction principle on `((leftUnitorProf P J).obj Y).obj W`. -/
@[elab_as_elim] lemma inductionOn {Y : C} {W : Cᵒᵖ}
    {motive : ((leftUnitorProf P J).obj Y).obj W → Prop} (z)
    (h : ∀ (A : C) (j pAY), motive (mk P J Y W.unop A j pAY)) : motive z :=
  presheafCompProf.inductionOn (Q := tensorRight P Y) z h
end leftUnitorProf
@[simp] lemma leftUnitorProf_obj_map_mk {P : Profunctor.{max u w} (C × C) C}
    {J : Cᵒᵖ ⥤ Type max u w} {Y : C} {W W' : Cᵒᵖ} (k : W ⟶ W') (A : C) (j pAY) :
    ((leftUnitorProf P J).obj Y).map k (leftUnitorProf.mk P J Y W.unop A j pAY) =
      leftUnitorProf.mk P J Y W'.unop A j ((P.obj (A, Y)).map k pAY) := rfl
@[simp] lemma leftUnitorProf_map_app_mk {P : Profunctor.{max u w} (C × C) C}
    {J : Cᵒᵖ ⥤ Type max u w} {Y Y' W : C} (g : Y ⟶ Y') (A : C) (j pAY) :
    ((leftUnitorProf P J).map g).app (op W) (leftUnitorProf.mk P J Y W A j pAY) =
      leftUnitorProf.mk P J Y' W A j ((P.map (𝟙 A, g)).app (op W) pAY) := rfl
/-- Right unit composite profunctor `X ↦ ∫^ A, J(A) × P(X, A; -)`. -/
@[simps! obj map]
def rightUnitorProf (P : Profunctor.{max u w} (C × C) C) (J : Cᵒᵖ ⥤ Type max u w) :
    Profunctor.{max u w} C C :=
  { obj X := presheafCompProf J (tensorLeft P X)
    map f := presheafCompProf.mapNatTrans (𝟙 J) (tensorLeftMap P f)
    map_id X := by rw [tensorLeftMap_id, presheafCompProf.mapNatTrans_id]
    map_comp f g := by simp [← presheafCompProf.mapNatTrans_comp] }
namespace rightUnitorProf
/-- Canonical representative in `((rightUnitorProf P J).obj X).obj (op W)`. -/
def mk (P : Profunctor.{max u w} (C × C) C) (J : Cᵒᵖ ⥤ Type max u w) (X W A : C)
    (j : J.obj (op A)) (pXA : (P.obj (X, A)).obj (op W)) :
    ((rightUnitorProf P J).obj X).obj (op W) := presheafCompProf.mk (Q := tensorLeft P X) W A j pXA
variable {P : Profunctor.{max u w} (C × C) C} {J : Cᵒᵖ ⥤ Type max u w}
/-- Soundness of the coend relation for `rightUnitorProf.mk`. -/
lemma mk_eq_of_map {X W A A' : C} (f : A ⟶ A') (j pXA) :
    mk P J X W A (J.map f.op j) pXA = mk P J X W A' j ((P.map (𝟙 X, f)).app (op W) pXA) :=
  presheafCompProf.mk_eq_of_map (Q := tensorLeft P X) f j pXA
/-- Universal cowedge descent out of `((rightUnitorProf P J).obj X).obj (op W)`. -/
def desc {X W : C} {α : Type*} (φ : ∀ A : C, J.obj (op A) → (P.obj (X, A)).obj (op W) → α)
    (hφ : ∀ {A A' : C} (f : A ⟶ A') (j pXA),
      φ A (J.map f.op j) pXA = φ A' j ((P.map (𝟙 X, f)).app (op W) pXA)) :
    ((rightUnitorProf P J).obj X).obj (op W) → α := presheafCompProf.desc (Q := tensorLeft P X) φ hφ
@[simp] lemma desc_mk {X W : C} {α : Type*} {φ hφ} (A : C) (j pXA) :
    desc (P := P) (J := J) (α := α) φ hφ (mk P J X W A j pXA) = φ A j pXA := rfl
/-- Induction principle on `((rightUnitorProf P J).obj X).obj W`. -/
@[elab_as_elim] lemma inductionOn {X : C} {W : Cᵒᵖ}
    {motive : ((rightUnitorProf P J).obj X).obj W → Prop} (z)
    (h : ∀ (A : C) (j pXA), motive (mk P J X W.unop A j pXA)) : motive z :=
  presheafCompProf.inductionOn (Q := tensorLeft P X) z h
end rightUnitorProf
@[simp] lemma rightUnitorProf_obj_map_mk {P : Profunctor.{max u w} (C × C) C}
    {J : Cᵒᵖ ⥤ Type max u w} {X : C} {W W' : Cᵒᵖ} (k : W ⟶ W') (A : C) (j pXA) :
    ((rightUnitorProf P J).obj X).map k (rightUnitorProf.mk P J X W.unop A j pXA) =
      rightUnitorProf.mk P J X W'.unop A j ((P.obj (X, A)).map k pXA) := rfl
@[simp] lemma rightUnitorProf_map_app_mk {P : Profunctor.{max u w} (C × C) C}
    {J : Cᵒᵖ ⥤ Type max u w} {X X' W : C} (f : X ⟶ X') (A : C) (j pXA) :
    ((rightUnitorProf P J).map f).app (op W) (rightUnitorProf.mk P J X W A j pXA) =
      rightUnitorProf.mk P J X' W A j ((P.map (f, 𝟙 A)).app (op W) pXA) := rfl
/-- Bifunctor `(C × C)ᵒᵖ ⥤ (C × C) ⥤ Type max u w` whose coend is the right-associated
quaternary composition `∫^ (D, E), P(X₃, X₄; D) × P(X₂, D; E) × P(X₁, E; W)`. -/
@[simps! obj_obj obj_map map_app]
def tripleAssocRightDiagram (P : Profunctor.{max u w} (C × C) C) (X₁ X₂ X₃ X₄ W : C) :
    (C × C)ᵒᵖ ⥤ (C × C) ⥤ Type max u w where
  obj U := {
    obj V := ((P.obj (X₃, X₄)).obj (op U.unop.1)) ×
      ((P.obj (X₂, V.1)).obj (op U.unop.2)) × ((P.obj (X₁, V.2)).obj (op W))
    map f := ↾fun ⟨t₁, t₂, r₂⟩ ↦ ⟨t₁, ((tensorLeft P X₂).map f.1).app (op U.unop.2) t₂,
      ((tensorLeft P X₁).map f.2).app (op W) r₂⟩
    map_id _ := by
      ext ⟨t₁, t₂, r₂⟩ <;> simp only [prod_id_fst, tensorLeft_map, prod_id_snd, hom_ofHom,
        Fun.toFun_apply, Fun.coe_mk, ConcreteCategory.id_apply] <;>
        exact tensor_map_id_app P _ _ _ _
    map_comp _ _ := by
      ext ⟨t₁, t₂, r₂⟩ <;> simp only [prod_comp, tensorLeft_map, hom_ofHom, Fun.toFun_apply,
        Fun.coe_mk, ConcreteCategory.comp_apply] <;> (rw [tensor_map_comp_left]; rfl) }
  map g := {
    app V := ↾fun ⟨t₁, t₂, r₂⟩ ↦
      ⟨(P.obj (X₃, X₄)).map g.unop.1.op t₁, (P.obj (X₂, V.1)).map g.unop.2.op t₂, r₂⟩
    naturality {V₁ V₂} f := by
      apply ConcreteCategory.hom_ext; intro ⟨_, t, _⟩
      have h := (ConcreteCategory.congr_hom
        (((tensorLeft P X₂).map f.1).naturality g.unop.2.op) t).symm
      simp only [ConcreteCategory.comp_apply] at h ⊢; exact Prod.ext rfl (Prod.ext h rfl) }
  map_id _ := by ext V ⟨t₁, t₂, r₂⟩ <;> simp
  map_comp _ _ := by ext V ⟨t₁, t₂, r₂⟩ <;> simp
/-- Right-associated quaternary coend `∫^ (D, E), P(X₃, X₄; D) × P(X₂, D; E) × P(X₁, E; W)`. -/
abbrev TripleAssocRight (P : Profunctor.{max u w} (C × C) C) (X₁ X₂ X₃ X₄ W : C) : Type max u w :=
  Types.coend (tripleAssocRightDiagram P X₁ X₂ X₃ X₄ W)
namespace TripleAssocRight
/-- Canonical representative in `TripleAssocRight P X₁ X₂ X₃ X₄ W`. -/
def mk (P : Profunctor.{max u w} (C × C) C) (X₁ X₂ X₃ X₄ W D E : C)
    (t₁ : (P.obj (X₃, X₄)).obj (op D)) (t₂ : (P.obj (X₂, D)).obj (op E))
    (r₂ : (P.obj (X₁, E)).obj (op W)) : TripleAssocRight P X₁ X₂ X₃ X₄ W :=
  Quot.mk _ ⟨(D, E), (t₁, t₂, r₂)⟩
/-- Soundness of the coend relation for `TripleAssocRight.mk`. -/
lemma mk_eq_of_map {P : Profunctor.{max u w} (C × C) C} {X₁ X₂ X₃ X₄ W D D' E E' : C}
    (f : D ⟶ D') (g : E ⟶ E') (t₁ t₂ r₂) :
    mk P X₁ X₂ X₃ X₄ W D E ((P.obj (X₃, X₄)).map f.op t₁) ((P.obj (X₂, D)).map g.op t₂) r₂ =
      mk P X₁ X₂ X₃ X₄ W D' E' t₁ ((P.map (𝟙 X₂, f)).app (op E') t₂)
        ((P.map (𝟙 X₁, g)).app (op W) r₂) :=
  Quot.sound (Types.coendRel.mk (F := tripleAssocRightDiagram P X₁ X₂ X₃ X₄ W)
    ((f, g) : (D, E) ⟶ (D', E')) (t₁, t₂, r₂))
end TripleAssocRight
private lemma tripleAssocRight_mk_eq_left {P : Profunctor.{max u w} (C × C) C}
    {X₁ X₂ X₃ X₄ W D D' E : C} (f : D ⟶ D') (t₁ t₂ r₂) :
    TripleAssocRight.mk P X₁ X₂ X₃ X₄ W D E ((P.obj (X₃, X₄)).map f.op t₁) t₂ r₂ =
      TripleAssocRight.mk P X₁ X₂ X₃ X₄ W D' E t₁ ((P.map (𝟙 X₂, f)).app (op E) t₂) r₂ := by
  have h := TripleAssocRight.mk_eq_of_map (P := P) (X₁ := X₁) (X₂ := X₂) (X₃ := X₃) (X₄ := X₄)
    (W := W) f (𝟙 E) t₁ t₂ r₂
  rw [op_id, Functor.map_id, ConcreteCategory.id_apply, tensor_map_id_app] at h; exact h
private lemma tripleAssocRight_mk_eq_right {P : Profunctor.{max u w} (C × C) C}
    {X₁ X₂ X₃ X₄ W D E E' : C} (g : E ⟶ E') (t₁ t₂ r₂) :
    TripleAssocRight.mk P X₁ X₂ X₃ X₄ W D E t₁ ((P.obj (X₂, D)).map g.op t₂) r₂ =
      TripleAssocRight.mk P X₁ X₂ X₃ X₄ W D E' t₁ t₂ ((P.map (𝟙 X₁, g)).app (op W) r₂) := by
  have h := TripleAssocRight.mk_eq_of_map (P := P) (X₁ := X₁) (X₂ := X₂) (X₃ := X₃) (X₄ := X₄)
    (W := W) (𝟙 D) g t₁ t₂ r₂
  rw [op_id, Functor.map_id, ConcreteCategory.id_apply, tensor_map_id_app] at h; exact h
/-- Descend an inner right-associated ternary element into `TripleAssocRight`. -/
def TripleAssocRight.ofInner (P : Profunctor.{max u w} (C × C) C) (X₁ X₂ X₃ X₄ W E : C)
    (r₂ : (P.obj (X₁, E)).obj (op W)) (z : ((assocRightProf P).obj (X₂, (X₃, X₄))).obj (op E)) :
    TripleAssocRight P X₁ X₂ X₃ X₄ W :=
  assocRightProf.desc (fun D t₁ t₂ ↦ TripleAssocRight.mk P X₁ X₂ X₃ X₄ W D E t₁ t₂ r₂)
    (fun f t₁ t₂ ↦ by exact tripleAssocRight_mk_eq_left f t₁ t₂ r₂) z
/-- Helper map evaluating the three-step pentagon path on `assocLeftProf`. -/
def pentagonLeftStep (P : Profunctor.{max u w} (C × C) C)
    (assoc : assocLeftProf P ≅ prod.associator C C C ⋙ assocRightProf P)
    (X₁ X₂ X₃ X₄ W B : C) (lhs₁ : ((assocRightProf P).obj (X₁, (X₂, X₃))).obj (op B))
    (p₃ : (P.obj (B, X₄)).obj (op W)) : TripleAssocRight P X₁ X₂ X₃ X₄ W :=
  let α := assoc.hom; let mkL := assocLeftProf.mk P
  let ofI := TripleAssocRight.ofInner P X₁ X₂ X₃ X₄ W
  assocRightProf.desc
    (fun C' q₁ q₂ ↦ assocRightProf.desc
      (fun E r₁ r₂ ↦ ofI E r₂ ((α.app ((X₂, X₃), X₄)).app (op E) (mkL X₂ X₃ X₄ E C' q₁ r₁)))
      (fun {E E'} f r₁ r₂ ↦ by
        have hnat := ConcreteCategory.congr_hom ((α.app ((X₂, X₃), X₄)).naturality f.op)
          (mkL X₂ X₃ X₄ E' C' q₁ r₁)
        simp only [ConcreteCategory.comp_apply, Functor.comp_obj, prod.associator_obj] at hnat
        change ofI E r₂ ((α.app ((X₂, X₃), X₄)).app (op E) (((assocLeftProf P).obj
          ((X₂, X₃), X₄)).map f.op (mkL X₂ X₃ X₄ E' C' q₁ r₁))) = _
        rw [hnat]
        exact assocRightProf.inductionOn ((α.app ((X₂, X₃), X₄)).app (op E')
          (mkL X₂ X₃ X₄ E' C' q₁ r₁)) fun D t₁ t₂ ↦ tripleAssocRight_mk_eq_right f t₁ t₂ r₂)
      ((α.app ((X₁, C'), X₄)).app (op W) (mkL X₁ C' X₄ W B q₂ p₃)))
    (fun {C' C''} f q₁ q₂ ↦ by
      have hnat := ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality
        (((𝟙 X₁, f), 𝟙 X₄) : ((X₁, C'), X₄) ⟶ ((X₁, C''), X₄))) (op W)) (mkL X₁ C' X₄ W B q₂ p₃)
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, Functor.comp_obj,
        Functor.comp_map, prod.associator_obj, prod.associator_map] at hnat
      have hmk : ((assocLeftProf P).map (((𝟙 X₁, f), 𝟙 X₄) : ((X₁, C'), X₄) ⟶ ((X₁, C''), X₄))).app
          (op W) (mkL X₁ C' X₄ W B q₂ p₃) =
          mkL X₁ C'' X₄ W B ((P.map (𝟙 X₁, f)).app (op B) q₂) p₃ := by
        change mkL X₁ C'' X₄ W B ((P.map (𝟙 X₁, f)).app (op B) q₂)
          ((P.map (𝟙 B, 𝟙 X₄)).app (op W) p₃) = _; rw [tensor_map_id_app]
      rw [hmk] at hnat; rw [hnat]
      refine assocRightProf.inductionOn ((α.app ((X₁, C'), X₄)).app (op W)
        (mkL X₁ C' X₄ W B q₂ p₃)) fun E r₁ r₂ ↦ ?_
      change ofI E r₂ ((α.app ((X₂, X₃), X₄)).app (op E)
          (assocLeftProf.mk P X₂ X₃ X₄ E C' ((P.obj (X₂, X₃)).map f.op q₁) r₁)) =
        ofI E ((P.map (𝟙 X₁, 𝟙 E)).app (op W) r₂) ((α.app ((X₂, X₃), X₄)).app (op E)
          (assocLeftProf.mk P X₂ X₃ X₄ E C'' q₁ ((P.map (f, 𝟙 X₄)).app (op E) r₁)))
      rw [tensor_map_id_app, assocLeftProf.mk_eq_of_map f q₁ r₁])
    lhs₁
/-- Helper map evaluating the two-step pentagon path on `assocLeftProf`. -/
def pentagonRightStep (P : Profunctor.{max u w} (C × C) C)
    (assoc : assocLeftProf P ≅ prod.associator C C C ⋙ assocRightProf P)
    (X₁ X₂ X₃ X₄ W A : C) (p₁ : (P.obj (X₁, X₂)).obj (op A))
    (rhs₁ : ((assocRightProf P).obj (A, (X₃, X₄))).obj (op W)) :
    TripleAssocRight P X₁ X₂ X₃ X₄ W :=
  let α := assoc.hom; let mkL := assocLeftProf.mk P; let mkT := TripleAssocRight.mk P X₁ X₂ X₃ X₄ W
  assocRightProf.desc
    (fun D s₁ s₂ ↦ assocRightProf.desc (fun E u₁ u₂ ↦ mkT D E s₁ u₁ u₂)
      (fun f u₁ u₂ ↦ by exact tripleAssocRight_mk_eq_right f s₁ u₁ u₂)
      ((α.app ((X₁, X₂), D)).app (op W) (mkL X₁ X₂ D W A p₁ s₂)))
    (fun {D D'} f s₁ s₂ ↦ by
      have hnat := ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality
        (((𝟙 X₁, 𝟙 X₂), f) : ((X₁, X₂), D) ⟶ ((X₁, X₂), D'))) (op W)) (mkL X₁ X₂ D W A p₁ s₂)
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, Functor.comp_obj,
        Functor.comp_map, prod.associator_obj, prod.associator_map] at hnat
      have hmk : ((assocLeftProf P).map (((𝟙 X₁, 𝟙 X₂), f) : ((X₁, X₂), D) ⟶ ((X₁, X₂), D'))).app
          (op W) (mkL X₁ X₂ D W A p₁ s₂) =
          mkL X₁ X₂ D' W A p₁ ((P.map (𝟙 A, f)).app (op W) s₂) := by
        change mkL X₁ X₂ D' W A ((P.map (𝟙 X₁, 𝟙 X₂)).app (op A) p₁)
          ((P.map (𝟙 A, f)).app (op W) s₂) = _; rw [tensor_map_id_app]
      rw [hmk] at hnat; rw [hnat]
      refine assocRightProf.inductionOn ((α.app ((X₁, X₂), D)).app (op W)
        (mkL X₁ X₂ D W A p₁ s₂)) fun E u₁ u₂ ↦ ?_
      change mkT D E ((P.obj (X₃, X₄)).map f.op s₁) u₁ u₂ =
        mkT D' E s₁ ((P.map (𝟙 X₂, f)).app (op E) u₁) ((P.map (𝟙 X₁, 𝟙 E)).app (op W) u₂)
      rw [tensor_map_id_app]; exact tripleAssocRight_mk_eq_left f s₁ u₁ u₂)
    rhs₁
end CoendComposition
end Promonoidal
open Promonoidal
/-- A promonoidal category structure on `C` (Day 1970) consists of a binary tensor profunctor
`tensor : Profunctor.{max u w} (C × C) C`, a unit presheaf `unit : Cᵒᵖ ⥤ Type max u w`,
coend associator and unitor natural isomorphisms, and the pentagon and triangle coherence laws. -/
@[pp_with_univ]
class PromonoidalCategory (C : Type u) [Category.{v} C] where
  /-- Binary tensor profunctor `P(X, Y; W)`. -/
  tensor : Profunctor.{max u w} (C × C) C
  /-- Unit presheaf `J(W)`. -/
  unit : Cᵒᵖ ⥤ Type max u w
  /-- Associator `∫^ A, P(X, Y; A) × P(A, Z; W) ≅ ∫^ A, P(Y, Z; A) × P(X, A; W)`. -/
  associator : assocLeftProf tensor ≅ prod.associator C C C ⋙ assocRightProf tensor
  /-- Left unitor `∫^ A, J(A) × P(A, Y; W) ≅ ULift (W ⟶ Y)`. -/
  leftUnitor : (leftUnitorProf tensor unit).ulift.{v} ≅ uliftYoneda.{max u w}
  /-- Right unitor `∫^ A, J(A) × P(X, A; W) ≅ ULift (W ⟶ X)`. -/
  rightUnitor : (rightUnitorProf tensor unit).ulift.{v} ≅ uliftYoneda.{max u w}
  /-- Pentagon coherence law for four objects `X₁, X₂, X₃, X₄` and target `W`. -/
  pentagon : ∀ (X₁ X₂ X₃ X₄ W A B : C) (p₁ : (tensor.obj (X₁, X₂)).obj (op A))
      (p₂ : (tensor.obj (A, X₃)).obj (op B)) (p₃ : (tensor.obj (B, X₄)).obj (op W)),
      pentagonLeftStep tensor associator X₁ X₂ X₃ X₄ W B
        (((associator.hom.app ((X₁, X₂), X₃)).app (op B))
          (assocLeftProf.mk tensor X₁ X₂ X₃ B A p₁ p₂)) p₃ =
      pentagonRightStep tensor associator X₁ X₂ X₃ X₄ W A p₁
        (((associator.hom.app ((A, X₃), X₄)).app (op W))
          (assocLeftProf.mk tensor A X₃ X₄ W B p₂ p₃)) := by cat_disch
  /-- Triangle coherence law for two objects `X, Y` and target `W`. -/
  triangle : ∀ (X Y W A B : C) (j : unit.obj (op A))
      (p₁ : (tensor.obj (X, A)).obj (op B)) (p₂ : (tensor.obj (B, Y)).obj (op W)),
      assocRightProf.desc
        (fun C' q₁ q₂ ↦ (((tensorLeft tensor X).map (((leftUnitor.hom.app Y).app (op C'))
          (ULift.up (leftUnitorProf.mk tensor unit Y C' A j q₁))).down).app (op W)) q₂)
        (fun {C' C''} g q₁ q₂ ↦ by
          let u : ((Profunctor.ulift.{v} (leftUnitorProf tensor unit)).obj Y).obj (op C'') :=
            ULift.up (leftUnitorProf.mk tensor unit Y C'' A j q₁)
          have hdown := congrArg ULift.down
            (ConcreteCategory.congr_hom ((leftUnitor.hom.app Y).naturality g.op) u)
          change (((leftUnitor.hom.app Y).app (op C')) (ULift.up (leftUnitorProf.mk tensor unit Y C'
            A j ((tensor.obj (A, Y)).map g.op q₁)))).down =
            g ≫ (((leftUnitor.hom.app Y).app (op C'')) u).down at hdown
          simp only [hdown, (tensorLeft tensor X).map_comp]; rfl)
        (((associator.hom.app ((X, A), Y)).app (op W))
          (assocLeftProf.mk tensor X A Y W B p₁ p₂)) =
      (((tensorRight tensor Y).map (((rightUnitor.hom.app X).app (op B))
        (ULift.up (rightUnitorProf.mk tensor unit X B A j p₁))).down).app (op W)) p₂ := by cat_disch
namespace Promonoidal
section ExplicitConstructor
variable {C : Type u} [Category.{v} C]
/-- Swapped-factor coend diagram `(U, V) ↦ Q(V; W) × F(U)` for `presheafCompProf F Q`. -/
@[simps! obj_obj obj_map map_app]
def swappedCompDiagram (F : Cᵒᵖ ⥤ Type max u w) (Q : Profunctor.{max u w} C C) (W : C) :
    Cᵒᵖ ⥤ C ⥤ Type max u w where
  obj U := {
    obj V := ((Q.obj V).obj (op W)) × (F.obj U)
    map f := ↾fun p ↦ ⟨(Q.map f).app (op W) p.1, p.2⟩
    map_id V := by
      ext p; exacts [ConcreteCategory.congr_hom (NatTrans.congr_app (Q.map_id V) (op W)) p.1, rfl]
    map_comp f g := by
      ext p
      exacts [ConcreteCategory.congr_hom (NatTrans.congr_app (Q.map_comp f g) (op W)) p.1, rfl] }
  map g := { app V := ↾fun p ↦ ⟨p.1, F.map g p.2⟩, naturality {_ _} _ := by ext p <;> rfl }
  map_id U := by ext V p; exacts [rfl, ConcreteCategory.congr_hom (F.map_id U) p.2]
  map_comp f g := by ext V p; exacts [rfl, ConcreteCategory.congr_hom (F.map_comp f g) p.2]
/-- Factor-swap isomorphism
`Types.coend (swappedCompDiagram F Q W) ≅ (presheafCompProf F Q).obj (op W)`. -/
def swappedCompIso (F : Cᵒᵖ ⥤ Type max u w) (Q : Profunctor.{max u w} C C) (W : C) :
    Types.coend (swappedCompDiagram F Q W) ≅ (presheafCompProf F Q).obj (op W) where
  hom := ↾Quot.lift (fun ⟨A, p⟩ ↦ presheafCompProf.mk (F := F) (Q := Q) W A p.2 p.1) fun _ _ h ↦ by
    cases h with | mk f y => exact presheafCompProf.mk_eq_of_map (F := F) (Q := Q) f y.2 y.1
  inv := ↾presheafCompProf.desc (F := F) (Q := Q) (α := Types.coend (swappedCompDiagram F Q W))
    (fun A x q ↦ Quot.mk _ ⟨A, (q, x)⟩) fun f x q ↦
      Quot.sound (Types.coendRel.mk (F := swappedCompDiagram F Q W) f (q, x))
  hom_inv_id := by ext x; exact Quot.inductionOn x fun ⟨_, _, _⟩ ↦ rfl
  inv_hom_id := by ext x; exact presheafCompProf.inductionOn x fun _ _ _ ↦ rfl
/-- Diagram `(A₁, A₂) ↦ P(A₂, Z; W) × P(X, Y; A₁)` for the swapped-factor left associator coend. -/
abbrev explicitAssocLeftDiagram (P : Profunctor.{max u w} (C × C) C) (X Y Z W : C) :
    Cᵒᵖ ⥤ C ⥤ Type max u w := swappedCompDiagram (P.obj (X, Y)) (tensorRight P Z) W
/-- Explicit coend `∫^ A, P(A, Z; W) × P(X, Y; A)` with outer factor first. -/
abbrev ExplicitAssocLeft (P : Profunctor.{max u w} (C × C) C) (X Y Z W : C) : Type max u w :=
  Types.coend (explicitAssocLeftDiagram P X Y Z W)
/-- Diagram `(A₁, A₂) ↦ P(X, A₂; W) × P(Y, Z; A₁)` for the swapped-factor right associator coend. -/
abbrev explicitAssocRightDiagram (P : Profunctor.{max u w} (C × C) C) (X Y Z W : C) :
    Cᵒᵖ ⥤ C ⥤ Type max u w := swappedCompDiagram (P.obj (Y, Z)) (tensorLeft P X) W
/-- Explicit coend `∫^ A, P(X, A; W) × P(Y, Z; A)` with outer factor first. -/
abbrev ExplicitAssocRight (P : Profunctor.{max u w} (C × C) C) (X Y Z W : C) : Type max u w :=
  Types.coend (explicitAssocRightDiagram P X Y Z W)
/-- Factor-swap isomorphism `ExplicitAssocLeft P X Y Z W ≅ assocLeftProf`. -/
def explicitAssocLeftIso (P : Profunctor.{max u w} (C × C) C) (X Y Z W : C) :
    ExplicitAssocLeft P X Y Z W ≅ ((assocLeftProf P).obj ((X, Y), Z)).obj (op W) :=
  swappedCompIso (P.obj (X, Y)) (tensorRight P Z) W
/-- Factor-swap isomorphism `ExplicitAssocRight P X Y Z W ≅ assocRightProf`. -/
def explicitAssocRightIso (P : Profunctor.{max u w} (C × C) C) (X Y Z W : C) :
    ExplicitAssocRight P X Y Z W ≅ ((assocRightProf P).obj (X, (Y, Z))).obj (op W) :=
  swappedCompIso (P.obj (Y, Z)) (tensorLeft P X) W
/-- Assemble `Q.ulift ≅ uliftYoneda` from componentwise bijections `(Q.obj X).obj (op W) ≃ (W ⟶ X)`.
-/
def unitorNatIsoOfEquiv {Q : Profunctor.{max u w} C C}
    (e : ∀ (X W : C), (Q.obj X).obj (op W) ≃ (W ⟶ X))
    (hW : ∀ {X W₁ W₂ : C} (k : W₂ ⟶ W₁) (x : (Q.obj X).obj (op W₁)),
      e X W₂ ((Q.obj X).map k.op x) = k ≫ e X W₁ x)
    (hX : ∀ {X₁ X₂ W : C} (f : X₁ ⟶ X₂) (x : (Q.obj X₁).obj (op W)),
      e X₂ W ((Q.map f).app (op W) x) = e X₁ W x ≫ f) : Q.ulift.{v} ≅ uliftYoneda.{max u w} :=
  NatIso.ofComponents (fun X ↦ NatIso.ofComponents (fun W' ↦ {
      hom := ↾fun x ↦ ULift.up (e X W'.unop x.down)
      inv := ↾fun f ↦ ULift.up ((e X W'.unop).symm f.down)
      hom_inv_id := by ext ⟨x⟩; exact congrArg ULift.up ((e X W'.unop).symm_apply_apply x)
      inv_hom_id := by ext ⟨f⟩; exact congrArg ULift.up ((e X W'.unop).apply_symm_apply f) })
    fun {W₁ W₂} k ↦ by rcases W₁ with ⟨W₁⟩; rcases W₂ with ⟨W₂⟩; ext ⟨x⟩; exact congrArg _ (hW _ x))
    fun {X₁ X₂} f ↦ by ext ⟨W'⟩ ⟨x⟩; exact congrArg ULift.up (hX f x)
end ExplicitConstructor
end Promonoidal
section ExplicitConstructor
variable {C : Type u} [Category.{v} C] (tensor : Profunctor.{max u w} (C × C) C)
  (unit : Cᵒᵖ ⥤ Type max u w)
  (associatorIso : ∀ (X Y Z W : C),
    ExplicitAssocLeft tensor X Y Z W ≅ ExplicitAssocRight tensor X Y Z W)
  (associator_naturality : ∀ {X X' Y Y' Z Z' W W' : C}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') (k : W' ⟶ W) (A : C)
    (pAZ : (tensor.obj (A, Z)).obj (op W)) (pXY : (tensor.obj (X, Y)).obj (op A)),
    (associatorIso X' Y' Z' W').hom (Quot.mk _ ⟨A, ((tensor.map (𝟙 A, h)).app (op W')
      ((tensor.obj (A, Z)).map k.op pAZ), (tensor.map (f, g)).app (op A) pXY)⟩) =
    (explicitAssocRightIso tensor X' Y' Z' W').inv ((((assocRightProf tensor).map (f, (g, h))).app
      (op W') (((assocRightProf tensor).obj (X, (Y, Z))).map k.op
        ((explicitAssocRightIso tensor X Y Z W).hom
          ((associatorIso X Y Z W).hom (Quot.mk _ ⟨A, (pAZ, pXY)⟩)))))))
/-- Assemble a natural associator isomorphism `assocLeftProf tensor ≅ assocRightProf tensor` from
componentwise isomorphisms on `ExplicitAssocLeft` and `ExplicitAssocRight`. -/
def Promonoidal.explicitAssociatorNatIso :
    assocLeftProf tensor ≅ prod.associator C C C ⋙ assocRightProf tensor :=
  NatIso.ofComponents
    (fun ⟨⟨X, Y⟩, Z⟩ ↦ NatIso.ofComponents
      (fun W' ↦ (explicitAssocLeftIso tensor X Y Z W'.unop).symm ≪≫
        associatorIso X Y Z W'.unop ≪≫ explicitAssocRightIso tensor X Y Z W'.unop)
      fun {W₁ W₂} k ↦ by
        rcases W₁ with ⟨W₁⟩; rcases W₂ with ⟨W₂⟩
        ext x; refine assocLeftProf.inductionOn x fun A' q₂ q₁ ↦ ?_
        have h' := congrArg (explicitAssocRightIso tensor X Y Z W₂).hom
          (associator_naturality (𝟙 X) (𝟙 Y) (𝟙 Z) k.unop A' q₁ q₂)
        have hmap : ((assocRightProf tensor).map
            ((𝟙 X, (𝟙 Y, 𝟙 Z)) : (X, (Y, Z)) ⟶ (X, (Y, Z)))).app (op W₂) = 𝟙 _ :=
          NatTrans.congr_app ((assocRightProf tensor).map_id (X, (Y, Z))) (op W₂)
        rwa [Quiver.Hom.op_unop, tensor_map_id_app, tensor_map_id_app, hmap,
          ConcreteCategory.id_apply, Iso.inv_hom_id_apply] at h')
    fun {T₁ T₂} f ↦ by
      rcases T₁ with ⟨⟨X₁, Y₁⟩, Z₁⟩; rcases T₂ with ⟨⟨X₂, Y₂⟩, Z₂⟩; rcases f with ⟨⟨f₁, f₂⟩, f₃⟩
      ext ⟨W'⟩ x; refine assocLeftProf.inductionOn x fun A' q₂ q₁ ↦ ?_
      have h' := congrArg (explicitAssocRightIso tensor X₂ Y₂ Z₂ W').hom
        (associator_naturality f₁ f₂ f₃ (𝟙 W') A' q₁ q₂)
      simp only [op_id, Functor.map_id, ConcreteCategory.id_apply, Iso.inv_hom_id_apply] at h'
      exact h'
/-- Construct a `PromonoidalCategory` from explicit componentwise coend isomorphisms
`∫^ A, P(A, Z; W) × P(X, Y; A) ≅ ∫^ A, P(X, A; W) × P(Y, Z; A)` and unit coend equivalences
`∫^ A, J(A) × P(A, Y; W) ≃ (W ⟶ Y)` and `∫^ A, J(A) × P(X, A; W) ≃ (W ⟶ X)`. -/
@[instance_reducible]
def PromonoidalCategory.ofExplicit
    (leftUnitorEquiv : ∀ (Y W : C), ((leftUnitorProf tensor unit).obj Y).obj (op W) ≃ (W ⟶ Y))
    (leftUnitor_naturality : ∀ {Y Y' W W' : C} (g : Y ⟶ Y') (k : W' ⟶ W) (A : C) (j pAY),
      leftUnitorEquiv Y' W' (leftUnitorProf.mk tensor unit Y' W' A j
        ((tensor.map (𝟙 A, g)).app (op W') ((tensor.obj (A, Y)).map k.op pAY))) =
      k ≫ leftUnitorEquiv Y W (leftUnitorProf.mk tensor unit Y W A j pAY) ≫ g)
    (rightUnitorEquiv : ∀ (X W : C), ((rightUnitorProf tensor unit).obj X).obj (op W) ≃ (W ⟶ X))
    (rightUnitor_naturality : ∀ {X X' W W' : C} (f : X ⟶ X') (k : W' ⟶ W) (A : C) (j pXA),
      rightUnitorEquiv X' W' (rightUnitorProf.mk tensor unit X' W' A j
        ((tensor.map (f, 𝟙 A)).app (op W') ((tensor.obj (X, A)).map k.op pXA))) =
      k ≫ rightUnitorEquiv X W (rightUnitorProf.mk tensor unit X W A j pXA) ≫ f)
    (pentagon : ∀ (X₁ X₂ X₃ X₄ W A B : C) (p₁ : (tensor.obj (X₁, X₂)).obj (op A))
      (p₂ : (tensor.obj (A, X₃)).obj (op B)) (p₃ : (tensor.obj (B, X₄)).obj (op W)),
      let assoc := Promonoidal.explicitAssociatorNatIso tensor associatorIso associator_naturality
      pentagonLeftStep tensor assoc X₁ X₂ X₃ X₄ W B (((assoc.hom.app ((X₁, X₂), X₃)).app (op B))
        (assocLeftProf.mk tensor X₁ X₂ X₃ B A p₁ p₂)) p₃ =
      pentagonRightStep tensor assoc X₁ X₂ X₃ X₄ W A p₁ (((assoc.hom.app ((A, X₃), X₄)).app (op W))
        (assocLeftProf.mk tensor A X₃ X₄ W B p₂ p₃)))
    (triangle : ∀ (X Y W A B : C) (j : unit.obj (op A))
      (p₁ : (tensor.obj (X, A)).obj (op B)) (p₂ : (tensor.obj (B, Y)).obj (op W)),
      assocRightProf.desc
        (fun C' q₁ q₂ ↦ (((tensorLeft tensor X).map
          (leftUnitorEquiv Y C' (leftUnitorProf.mk tensor unit Y C' A j q₁))).app (op W)) q₂)
        (fun {C' C''} g q₁ q₂ ↦ by
          have h := leftUnitor_naturality (𝟙 Y) g A j q₁
          rw [tensor_map_id_app, Category.comp_id] at h; rw [h, Functor.map_comp]; rfl)
        ((explicitAssocRightIso tensor X A Y W).hom
          ((associatorIso X A Y W).hom (Quot.mk _ ⟨B, (p₂, p₁)⟩))) =
      (((tensorRight tensor Y).map
        (rightUnitorEquiv X B (rightUnitorProf.mk tensor unit X B A j p₁))).app (op W)) p₂) :
    PromonoidalCategory C where
  tensor := tensor; unit := unit
  associator := Promonoidal.explicitAssociatorNatIso tensor associatorIso associator_naturality
  leftUnitor := unitorNatIsoOfEquiv leftUnitorEquiv
    (fun k x ↦ leftUnitorProf.inductionOn x fun A j pAY ↦ by
      have h := leftUnitor_naturality (𝟙 _) k A j pAY; rw [tensor_map_id_app, Category.comp_id] at h
      exact h)
    (fun g x ↦ leftUnitorProf.inductionOn x fun A j pAY ↦ by
      have h := leftUnitor_naturality g (𝟙 _) A j pAY
      simp only [op_id, Functor.map_id, ConcreteCategory.id_apply, Category.id_comp] at h; exact h)
  rightUnitor := unitorNatIsoOfEquiv rightUnitorEquiv
    (fun k x ↦ rightUnitorProf.inductionOn x fun A j pXA ↦ by
      have h := rightUnitor_naturality (𝟙 _) k A j pXA
      rw [tensor_map_id_app, Category.comp_id] at h; exact h)
    (fun f x ↦ rightUnitorProf.inductionOn x fun A j pXA ↦ by
      have h := rightUnitor_naturality f (𝟙 _) A j pXA
      simp only [op_id, Functor.map_id, ConcreteCategory.id_apply, Category.id_comp] at h; exact h)
  pentagon := pentagon
  triangle := fun X Y W A B j p₁ p₂ ↦ by
    have ht := triangle X Y W A B j p₁ p₂
    dsimp [explicitAssociatorNatIso, explicitAssocLeftIso, swappedCompIso,
      unitorNatIsoOfEquiv] at ht ⊢; exact ht
end ExplicitConstructor

/-- A symmetric promonoidal category extends `PromonoidalCategory` with an involutive symmetry
natural isomorphism `braiding : tensor ≅ (Prod.braiding C C).functor ⋙ tensor` satisfying the
hexagon law. -/
@[pp_with_univ]
class SymmetricPromonoidalCategory (C : Type u) [Category.{v} C] extends
    PromonoidalCategory C where
  /-- Symmetry natural isomorphism `P(X, Y; Z) ≅ P(Y, X; Z)`. -/
  braiding : tensor ≅ (Prod.braiding C C).functor ⋙ tensor
  /-- Involution law `β_{Y,X} ∘ β_{X,Y} = id`. -/
  braiding_braiding : ∀ (X Y : C) (Z : Cᵒᵖ) (p : (tensor.obj (X, Y)).obj Z),
      ((braiding.hom.app (Y, X)).app Z) (((braiding.hom.app (X, Y)).app Z) p) = p := by cat_disch
  /-- Hexagon coherence law relating the symmetry and associator. -/
  hexagon : ∀ (X Y Z W A : C) (p₁ : (tensor.obj (X, Y)).obj (op A))
      (p₂ : (tensor.obj (A, Z)).obj (op W)),
      assocRightProf.desc
        (fun B q₁ q₂ ↦ ((associator.hom.app ((Y, Z), X)).app (op W))
          (assocLeftProf.mk tensor Y Z X W B q₁ (((braiding.hom.app (X, B)).app (op W)) q₂)))
        (fun {B B'} f q₁ q₂ ↦ by
          have hnat := ConcreteCategory.congr_hom
            (NatTrans.congr_app (braiding.hom.naturality ((𝟙 X, f) : (X, B) ⟶ (X, B'))) (op W)) q₂
          simp only [ConcreteCategory.comp_apply, NatTrans.comp_app, Functor.comp_obj,
            Functor.comp_map, Prod.braiding_functor, Prod.swap_obj, Prod.swap_map] at hnat
          change ((associator.hom.app ((Y, Z), X)).app (op W)) (assocLeftProf.mk tensor Y Z X W B
            ((tensor.obj (Y, Z)).map f.op q₁) (((braiding.hom.app (X, B)).app (op W)) q₂)) = _
          rw [hnat, assocLeftProf.mk_eq_of_map (P := tensor) f q₁])
        (((associator.hom.app ((X, Y), Z)).app (op W))
          (assocLeftProf.mk tensor X Y Z W A p₁ p₂)) =
      assocRightProf.desc
        (fun C' r₁ r₂ ↦
          assocRightProf.mk tensor Y Z X W C' (((braiding.hom.app (X, Z)).app (op C')) r₁) r₂)
        (fun {C' C''} f r₁ r₂ ↦ by
          have hnat := ConcreteCategory.congr_hom ((braiding.hom.app (X, Z)).naturality f.op) r₁
          simp only [ConcreteCategory.comp_apply, Functor.comp_obj,
            Prod.braiding_functor, Prod.swap_obj] at hnat
          change assocRightProf.mk tensor Y Z X W C'
            (((braiding.hom.app (X, Z)).app (op C')) ((tensor.obj (X, Z)).map f.op r₁)) r₂ = _
          rw [hnat]; exact assocRightProf.mk_eq_of_map (P := tensor) f _ r₂)
        (((associator.hom.app ((Y, X), Z)).app (op W)) (assocLeftProf.mk tensor Y X Z W A
          (((braiding.hom.app (X, Y)).app (op A)) p₁) p₂)) := by cat_disch
/-- Componentwise symmetry isomorphism `(tensor.obj (X, Y)).obj Z ≅ (tensor.obj (Y, X)).obj Z`. -/
def SymmetricPromonoidalCategory.braidingIso {C : Type u} [Category.{v} C]
    [SymmetricPromonoidalCategory C] (X Y : C) (Z : Cᵒᵖ) :
    (PromonoidalCategory.tensor.obj (X, Y)).obj Z ≅
      (PromonoidalCategory.tensor.obj (Y, X)).obj Z := (braiding.app (X, Y)).app Z

namespace Promonoidal
section MultiplicativeKernels
variable {C : Type u} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
section ProdPresheaf
variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
/-- Product of two presheaves `(X, Y) ↦ F(X) × G(Y)` as a presheaf on `A × B`. -/
@[simps! obj map]
def prodPresheaf (F : Aᵒᵖ ⥤ Type w) (G : Bᵒᵖ ⥤ Type w) : (A × B)ᵒᵖ ⥤ Type w :=
  { obj p := F.obj (op p.unop.1) × G.obj (op p.unop.2),
    map f := ↾fun x ↦ (F.map f.unop.1.op x.1, G.map f.unop.2.op x.2),
    map_id _ := by ext x <;> simp,
    map_comp _ _ := by ext x <;> simp }
/-- Natural transformation on `prodPresheaf` induced by `α : F ⟶ F'` and `β : G ⟶ G'`. -/
@[simps! app]
def prodPresheaf.map {F F' : Aᵒᵖ ⥤ Type w} {G G' : Bᵒᵖ ⥤ Type w} (α : F ⟶ F') (β : G ⟶ G') :
    prodPresheaf F G ⟶ prodPresheaf F' G' :=
  { app p := ↾fun x ↦ (α.app (op p.unop.1) x.1, β.app (op p.unop.2) x.2),
    naturality {p q} f := by
      apply ConcreteCategory.hom_ext; intro ⟨x₁, x₂⟩
      have h₁ := ConcreteCategory.congr_hom (α.naturality f.unop.1.op) x₁
      have h₂ := ConcreteCategory.congr_hom (β.naturality f.unop.2.op) x₂
      simp only [ConcreteCategory.comp_apply] at h₁ h₂ ⊢; exact Prod.ext h₁ h₂ }
/-- Natural isomorphism on `prodPresheaf` induced by `α : F ≅ F'` and `β : G ≅ G'`. -/
def prodPresheaf.iso {F F' : Aᵒᵖ ⥤ Type w} {G G' : Bᵒᵖ ⥤ Type w} (α : F ≅ F') (β : G ≅ G') :
    prodPresheaf F G ≅ prodPresheaf F' G' :=
  { hom := prodPresheaf.map α.hom β.hom, inv := prodPresheaf.map α.inv β.inv,
    hom_inv_id := by
      apply NatTrans.ext; funext p; apply ConcreteCategory.hom_ext; intro ⟨x₁, x₂⟩
      have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app α.hom_inv_id (op p.unop.1)) x₁
      have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app β.hom_inv_id (op p.unop.2)) x₂
      simp only [NatTrans.comp_app, NatTrans.id_app, ConcreteCategory.comp_apply,
        ConcreteCategory.id_apply] at h₁ h₂ ⊢; exact Prod.ext h₁ h₂,
    inv_hom_id := by
      apply NatTrans.ext; funext p; apply ConcreteCategory.hom_ext; intro ⟨x₁, x₂⟩
      have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app α.inv_hom_id (op p.unop.1)) x₁
      have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app β.inv_hom_id (op p.unop.2)) x₂
      simp only [NatTrans.comp_app, NatTrans.id_app, ConcreteCategory.comp_apply,
        ConcreteCategory.id_apply] at h₁ h₂ ⊢; exact Prod.ext h₁ h₂ }
end ProdPresheaf
/-- Left-hand composite profunctor `(X, Y) ↦ ∫^ A, P(X, Y; A) × K(A; -)`. -/
@[simps! obj map]
def kernelTensorLeftProf (P : Profunctor.{max u u₂ w} (C × C) C)
    (K : Profunctor.{max u u₂ w} C D) : Profunctor.{max u u₂ w} (C × C) D :=
  { obj XY := presheafCompProf.{max u₂ w} (P.obj XY) K,
    map f := presheafCompProf.mapNatTrans.{max u₂ w} (P.map f) (𝟙 K),
    map_id XY := by
      change presheafCompProf.mapNatTrans.{max u₂ w} (P.map (𝟙 XY)) (𝟙 K) = _
      rw [P.map_id, presheafCompProf.mapNatTrans_id],
    map_comp f g := by
      change presheafCompProf.mapNatTrans.{max u₂ w} (P.map (f ≫ g)) (𝟙 K) = _
      rw [P.map_comp, ← presheafCompProf.mapNatTrans_comp, Category.id_comp] }
namespace kernelTensorLeftProf
/-- Canonical representative in `((kernelTensorLeftProf P K).obj (X, Y)).obj (op W)`. -/
def mk (P : Profunctor.{max u u₂ w} (C × C) C) (K : Profunctor.{max u u₂ w} C D) (X Y : C) (W : D)
    (A : C) (pXY : (P.obj (X, Y)).obj (op A)) (kAW : (K.obj A).obj (op W)) :
    ((kernelTensorLeftProf P K).obj (X, Y)).obj (op W) :=
  presheafCompProf.mk.{max u₂ w} (Q := K) W A pXY kAW
variable {P : Profunctor.{max u u₂ w} (C × C) C} {K : Profunctor.{max u u₂ w} C D}
/-- Soundness of the coend relation for `kernelTensorLeftProf.mk`. -/
lemma mk_eq_of_map {X Y : C} {W : D} {A A' : C} (f : A ⟶ A') (pXY kAW) :
    mk P K X Y W A ((P.obj (X, Y)).map f.op pXY) kAW =
      mk P K X Y W A' pXY ((K.map f).app (op W) kAW) :=
  presheafCompProf.mk_eq_of_map.{max u₂ w} (Q := K) f pXY kAW
/-- Universal cowedge descent out of `((kernelTensorLeftProf P K).obj (X, Y)).obj (op W)`. -/
def desc {X Y : C} {W : D} {α : Type*}
    (φ : ∀ A : C, (P.obj (X, Y)).obj (op A) → (K.obj A).obj (op W) → α)
    (hφ : ∀ {A A' : C} (f : A ⟶ A') (pXY kAW),
      φ A ((P.obj (X, Y)).map f.op pXY) kAW = φ A' pXY ((K.map f).app (op W) kAW)) :
    ((kernelTensorLeftProf P K).obj (X, Y)).obj (op W) → α :=
  presheafCompProf.desc.{max u₂ w} (Q := K) φ hφ
@[simp] lemma desc_mk {X Y : C} {W : D} {α : Type*} {φ hφ} (A : C) (pXY kAW) :
    desc (P := P) (K := K) (α := α) φ hφ (mk P K X Y W A pXY kAW) = φ A pXY kAW := rfl
/-- Induction principle on `((kernelTensorLeftProf P K).obj (X, Y)).obj W`. -/
@[elab_as_elim]
lemma inductionOn {X Y : C} {W : Dᵒᵖ}
    {motive : ((kernelTensorLeftProf P K).obj (X, Y)).obj W → Prop} (z)
    (h : ∀ (A : C) (pXY kAW), motive (mk P K X Y W.unop A pXY kAW)) : motive z :=
  presheafCompProf.inductionOn.{max u₂ w} (Q := K) z h
/-- Natural isomorphism on `kernelTensorLeftProf` induced by `α : P ≅ P'` and `β : K ≅ K'`. -/
def mapNatIso {P P' : Profunctor.{max u u₂ w} (C × C) C} {K K' : Profunctor.{max u u₂ w} C D}
    (α : P ≅ P') (β : K ≅ K') :
    kernelTensorLeftProf.{w, v₁, v₂, u, u₂} P K ≅ kernelTensorLeftProf.{w, v₁, v₂, u, u₂} P' K' :=
  NatIso.ofComponents (fun XY ↦ presheafCompProf.mapNatIso.{max u₂ w} (α.app XY) β)
    fun {XY XY'} fg ↦ by
      rcases XY with ⟨X, Y⟩; rcases XY' with ⟨X', Y'⟩; rcases fg with ⟨f, g⟩
      ext ⟨W⟩ z; refine inductionOn.{w} z fun A p k ↦ ?_
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app (α.hom.naturality (f, g)) (op A)) p
      dsimp at h; exact congrArg (fun t ↦ mk P' K' X' Y' W A t _) h
end kernelTensorLeftProf
@[simp] lemma kernelTensorLeftProf_obj_map_mk {P : Profunctor.{max u u₂ w} (C × C) C}
    {K : Profunctor.{max u u₂ w} C D} {X Y : C} {W W' : Dᵒᵖ} (k : W ⟶ W') (A : C) (pXY kAW) :
    ((kernelTensorLeftProf P K).obj (X, Y)).map k (kernelTensorLeftProf.mk P K X Y W.unop A pXY
      kAW) = kernelTensorLeftProf.mk P K X Y W'.unop A pXY ((K.obj A).map k kAW) := rfl
@[simp] lemma kernelTensorLeftProf_map_app_mk {P : Profunctor.{max u u₂ w} (C × C) C}
    {K : Profunctor.{max u u₂ w} C D} {X X' Y Y' : C} {W : D} (f : X ⟶ X') (g : Y ⟶ Y') (A : C)
    (pXY kAW) : ((kernelTensorLeftProf P K).map ((f, g) : (X, Y) ⟶ (X', Y'))).app (op W)
      (kernelTensorLeftProf.mk P K X Y W A pXY kAW) =
      kernelTensorLeftProf.mk P K X' Y' W A ((P.map (f, g)).app (op A) pXY) kAW := rfl
/-- Right-hand composite profunctor `(X, Y) ↦ ∫^ (A, B), (K(X; A) × K(Y; B)) × Q(A, B; -)`. -/
@[simps! obj map]
def kernelTensorRightProf (K : Profunctor.{max u u₂ w} C D)
    (Q : Profunctor.{max u u₂ w} (D × D) D) : Profunctor.{max u u₂ w} (C × C) D :=
  { obj XY := presheafCompProf.{max u w} (prodPresheaf (K.obj XY.1) (K.obj XY.2)) Q
    map f := presheafCompProf.mapNatTrans.{max u w} (prodPresheaf.map (K.map f.1) (K.map f.2)) (𝟙 Q)
    map_id XY := by
      have h : prodPresheaf.map (K.map (𝟙 XY.1)) (K.map (𝟙 XY.2)) = 𝟙 _ := by ext p x; simp; rfl
      change presheafCompProf.mapNatTrans.{max u w} (prodPresheaf.map (K.map (𝟙 XY.1))
        (K.map (𝟙 XY.2))) (𝟙 Q) = _; rw [h, presheafCompProf.mapNatTrans_id]
    map_comp f g := by
      have h : prodPresheaf.map (K.map (f ≫ g).1) (K.map (f ≫ g).2) =
          prodPresheaf.map (K.map f.1) (K.map f.2) ≫ prodPresheaf.map (K.map g.1) (K.map g.2) := by
        ext p x; simp; rfl
      change presheafCompProf.mapNatTrans.{max u w} _ (𝟙 Q) = _
      rw [h, ← presheafCompProf.mapNatTrans_comp, Category.id_comp] }
namespace kernelTensorRightProf
/-- Canonical representative in `((kernelTensorRightProf K Q).obj (X, Y)).obj (op W)`. -/
def mk (K : Profunctor.{max u u₂ w} C D) (Q : Profunctor.{max u u₂ w} (D × D) D) (X Y : C)
    (W A B : D) (kXA : (K.obj X).obj (op A)) (kYB : (K.obj Y).obj (op B))
    (qAB : (Q.obj (A, B)).obj (op W)) : ((kernelTensorRightProf K Q).obj (X, Y)).obj (op W) :=
  presheafCompProf.mk.{max u w} (F := prodPresheaf (K.obj X) (K.obj Y)) (Q := Q) W (A, B)
    (kXA, kYB) qAB
variable {K : Profunctor.{max u u₂ w} C D} {Q : Profunctor.{max u u₂ w} (D × D) D}
/-- Soundness of the coend relation for `kernelTensorRightProf.mk`. -/
lemma mk_eq_of_map {X Y : C} {W A A' B B' : D} (f : A ⟶ A') (g : B ⟶ B') (kXA kYB qAB) :
    mk K Q X Y W A B ((K.obj X).map f.op kXA) ((K.obj Y).map g.op kYB) qAB =
      mk K Q X Y W A' B' kXA kYB ((Q.map ((f, g) : (A, B) ⟶ (A', B'))).app (op W) qAB) :=
  presheafCompProf.mk_eq_of_map.{max u w} (F := prodPresheaf (K.obj X) (K.obj Y)) (Q := Q)
    ((f, g) : (A, B) ⟶ (A', B')) (kXA, kYB) qAB
/-- Universal cowedge descent out of `((kernelTensorRightProf K Q).obj (X, Y)).obj (op W)`. -/
def desc {X Y : C} {W : D} {α : Type*}
    (φ : ∀ A B : D, (K.obj X).obj (op A) → (K.obj Y).obj (op B) → (Q.obj (A, B)).obj (op W) → α)
    (hφ : ∀ {A A' B B' : D} (f : A ⟶ A') (g : B ⟶ B') (kXA kYB qAB),
      φ A B ((K.obj X).map f.op kXA) ((K.obj Y).map g.op kYB) qAB =
        φ A' B' kXA kYB ((Q.map ((f, g) : (A, B) ⟶ (A', B'))).app (op W) qAB)) :
    ((kernelTensorRightProf K Q).obj (X, Y)).obj (op W) → α :=
  presheafCompProf.desc.{max u w} (F := prodPresheaf (K.obj X) (K.obj Y)) (Q := Q)
    (fun AB (p : (prodPresheaf (K.obj X) (K.obj Y)).obj (op AB)) qAB ↦ φ AB.1 AB.2 p.1 p.2 qAB)
    (fun {_ _} fg (p : (prodPresheaf (K.obj X) (K.obj Y)).obj (op _)) qAB ↦
      hφ fg.1 fg.2 p.1 p.2 qAB)
@[simp] lemma desc_mk {X Y : C} {W : D} {α : Type*} {φ hφ} (A B : D) (kXA kYB qAB) :
    desc (K := K) (Q := Q) (α := α) φ hφ (mk K Q X Y W A B kXA kYB qAB) = φ A B kXA kYB qAB := rfl
/-- Induction principle on `((kernelTensorRightProf K Q).obj (X, Y)).obj W`. -/
@[elab_as_elim] lemma inductionOn {X Y : C} {W : Dᵒᵖ}
    {motive : ((kernelTensorRightProf K Q).obj (X, Y)).obj W → Prop} (z)
    (h : ∀ (A B : D) (kXA kYB qAB), motive (mk K Q X Y W.unop A B kXA kYB qAB)) : motive z :=
  presheafCompProf.inductionOn.{max u w} (F := prodPresheaf (K.obj X) (K.obj Y)) (Q := Q) z
    fun AB p qAB ↦ h AB.1 AB.2 p.1 p.2 qAB
/-- Natural isomorphism on `kernelTensorRightProf` induced by `α : K ≅ K'` and `β : Q ≅ Q'`. -/
def mapNatIso {K K' : Profunctor.{max u u₂ w} C D} {Q Q' : Profunctor.{max u u₂ w} (D × D) D}
    (α : K ≅ K') (β : Q ≅ Q') :
    kernelTensorRightProf.{w, v₁, v₂, u, u₂} K Q ≅ kernelTensorRightProf.{w, v₁, v₂, u, u₂} K' Q' :=
  NatIso.ofComponents
    (fun XY ↦ presheafCompProf.mapNatIso.{max u w} (prodPresheaf.iso (α.app XY.1) (α.app XY.2)) β)
    fun {XY XY'} fg ↦ by
      rcases XY with ⟨X, Y⟩; rcases XY' with ⟨X', Y'⟩; rcases fg with ⟨f, g⟩
      ext ⟨W⟩ z; refine inductionOn.{w} z fun A B k₁ k₂ qAB ↦ ?_
      have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (α.hom.naturality f) (op A)) k₁
      have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app (α.hom.naturality g) (op B)) k₂
      dsimp at h1 h2
      change mk.{w} K' Q' X' Y' W A B ((α.hom.app X').app (op A) ((K.map f).app (op A) k₁))
          ((α.hom.app Y').app (op B) ((K.map g).app (op B) k₂)) _ =
        mk.{w} K' Q' X' Y' W A B ((K'.map f).app (op A) ((α.hom.app X).app (op A) k₁))
          ((K'.map g).app (op B) ((α.hom.app Y).app (op B) k₂)) _
      rw [h1, h2]; simp
end kernelTensorRightProf
@[simp] lemma kernelTensorRightProf_obj_map_mk {K : Profunctor.{max u u₂ w} C D}
    {Q : Profunctor.{max u u₂ w} (D × D) D} {X Y : C} {W W' : Dᵒᵖ} (k : W ⟶ W') (A B : D)
    (kXA kYB qAB) : ((kernelTensorRightProf K Q).obj (X, Y)).map k (kernelTensorRightProf.mk K Q
      X Y W.unop A B kXA kYB qAB) = kernelTensorRightProf.mk K Q X Y W'.unop A B kXA kYB
        ((Q.obj (A, B)).map k qAB) := rfl
@[simp] lemma kernelTensorRightProf_map_app_mk {K : Profunctor.{max u u₂ w} C D}
    {Q : Profunctor.{max u u₂ w} (D × D) D} {X X' Y Y' : C} {W : D} (f : X ⟶ X') (g : Y ⟶ Y')
    (A B : D) (kXA kYB qAB) : ((kernelTensorRightProf K Q).map ((f, g) : (X, Y) ⟶ (X', Y'))).app
      (op W) (kernelTensorRightProf.mk K Q X Y W A B kXA kYB qAB) = kernelTensorRightProf.mk K Q
        X' Y' W A B ((K.map f).app (op A) kXA) ((K.map g).app (op B) kYB) qAB := rfl
section YonedaIsos
variable {C : Type u} [Category.{v} C]
/-- Canonical Yoneda coend unitor `∫^ A, F(A) × ULift (W ⟶ A) ≅ F(W)`. -/
def presheafCompProf.yonedaIso (F : Cᵒᵖ ⥤ Type max u v w) :
    presheafCompProf.{max u v w, v, v, u, u} F (uliftYoneda.{max u w} (C := C)) ≅ F :=
  NatIso.ofComponents (fun ⟨W⟩ ↦ {
      hom := ↾presheafCompProf.desc.{max u v w} (F := F) (Q := uliftYoneda.{max u w})
        (fun _ x f ↦ F.map f.down.op x) (fun g x f ↦ by
          change F.map f.down.op (F.map g.op x) = F.map (f.down ≫ g).op x
          rw [op_comp, Functor.map_comp]; rfl)
      inv := ↾fun x ↦ presheafCompProf.mk.{max u v w} (F := F) (Q := uliftYoneda.{max u w})
        W W x (ULift.up (𝟙 W))
      hom_inv_id := by
        ext z; refine presheafCompProf.inductionOn.{max u v w} z fun A x f ↦ ?_
        have h := presheafCompProf.mk_eq_of_map.{max u v w} (F := F) (Q := uliftYoneda.{max u w})
          f.down x (ULift.up (𝟙 W))
        rwa [show (uliftYoneda.{max u w}.map f.down).app (op W) (ULift.up (𝟙 W)) = f from
          ULift.ext (Category.id_comp f.down)] at h
      inv_hom_id := by ext x; simp })
    fun {W₁ W₂} k ↦ by
      rcases W₁ with ⟨W₁⟩; rcases W₂ with ⟨W₂⟩; ext z
      refine presheafCompProf.inductionOn.{max u v w} z fun A x f ↦ ?_
      change F.map (k.unop ≫ f.down).op x = F.map k (F.map f.down.op x)
      rw [op_comp, Functor.map_comp]; rfl
/-- Canonical Yoneda coend unitor `kernelTensorLeftProf P uliftYoneda ≅ P`. -/
def kernelTensorLeftProf.yonedaIso (P : Profunctor.{max u v w} (C × C) C) :
    kernelTensorLeftProf.{max v w, v, v, u, u} P (uliftYoneda.{max u w} (C := C)) ≅ P :=
  NatIso.ofComponents (fun XY ↦ presheafCompProf.yonedaIso (P.obj XY)) fun {XY XY'} fg ↦ by
    rcases XY with ⟨X, Y⟩; rcases XY' with ⟨X', Y'⟩; ext ⟨W⟩ z
    exact kernelTensorLeftProf.inductionOn.{max v w} z fun A p f ↦
      (ConcreteCategory.congr_hom ((P.map fg).naturality f.down.op) p).symm
/-- Canonical Yoneda coend unitor `kernelTensorRightProf uliftYoneda Q ≅ Q`. -/
def kernelTensorRightProf.yonedaIso (Q : Profunctor.{max u v w} (C × C) C) :
    kernelTensorRightProf.{max v w, v, v, u, u} (uliftYoneda.{max u w} (C := C)) Q ≅ Q :=
  NatIso.ofComponents (fun ⟨X, Y⟩ ↦ NatIso.ofComponents (fun ⟨W⟩ ↦ {
      hom := ↾kernelTensorRightProf.desc.{max v w} (K := uliftYoneda.{max u w}) (Q := Q)
        (fun _ _ f g q ↦ (Q.map (f.down, g.down)).app (op W) q) (fun {A A' B B'} a b f g q ↦ by
          have hc : ((a ≫ f.down, b ≫ g.down) : (A, B) ⟶ (X, Y)) =
              CategoryStruct.comp (Y := (A', B')) (a, b) (f.down, g.down) := rfl
          change (Q.map ((a ≫ f.down, b ≫ g.down) : (A, B) ⟶ (X, Y))).app (op W) q = _
          rw [hc, Q.map_comp]; rfl)
      inv := ↾fun q ↦ kernelTensorRightProf.mk.{max v w} (uliftYoneda.{max u w}) Q
        X Y W X Y (ULift.up (𝟙 X)) (ULift.up (𝟙 Y)) q
      hom_inv_id := by
        ext z; refine kernelTensorRightProf.inductionOn.{max v w} z fun A B f g q ↦ ?_
        have h := kernelTensorRightProf.mk_eq_of_map.{max v w} (K := uliftYoneda.{max u w})
          (Q := Q) f.down g.down (ULift.up (𝟙 X)) (ULift.up (𝟙 Y)) q
        rw [show (uliftYoneda.{max u w}.obj X).map f.down.op (ULift.up (𝟙 X)) = f from
          ULift.ext (Category.comp_id f.down), show (uliftYoneda.{max u w}.obj Y).map g.down.op
          (ULift.up (𝟙 Y)) = g from ULift.ext (Category.comp_id g.down)] at h; exact h.symm
      inv_hom_id := by ext q; exact tensor_map_id_app Q X Y (op W) q })
    fun {W₁ W₂} k ↦ by
      rcases W₁ with ⟨W₁⟩; rcases W₂ with ⟨W₂⟩; ext z
      exact kernelTensorRightProf.inductionOn.{max v w} z fun A B f g q ↦ ConcreteCategory.congr_hom
        ((Q.map (((f.down : A ⟶ X), (g.down : B ⟶ Y)) : (A, B) ⟶ (X, Y))).naturality k) q)
    fun {XY XY'} fg ↦ by
      rcases XY with ⟨X, Y⟩; rcases XY' with ⟨X', Y'⟩; rcases fg with ⟨f', g'⟩
      ext ⟨W⟩ z; refine kernelTensorRightProf.inductionOn.{max v w} z fun A B f g q ↦ ?_
      have hc : ((f.down ≫ f', g.down ≫ g') : (A, B) ⟶ (X', Y')) =
          CategoryStruct.comp (Y := (X, Y)) (f.down, g.down) (f', g') := rfl
      change (Q.map ((f.down ≫ f', g.down ≫ g') : (A, B) ⟶ (X', Y'))).app (op W) q =
        (Q.map (f', g')).app (op W) ((Q.map ((f.down, g.down) : (A, B) ⟶ (X, Y))).app (op W) q)
      rw [hc, Q.map_comp]; rfl
end YonedaIsos
private lemma tensor_map_comp_prod_right {C : Type u} [Category.{v} C]
    (P : Profunctor.{w} (C × C) C) {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B') (W : Cᵒᵖ) (p) :
    (P.map ((𝟙 A', g) : (A', B) ⟶ (A', B'))).app W ((P.map ((f, 𝟙 B) : (A, B) ⟶ (A', B))).app W p) =
      (P.map ((f, g) : (A, B) ⟶ (A', B'))).app W p :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (show P.map ((f, 𝟙 B) : (A, B) ⟶ (A', B)) ≫
    P.map ((𝟙 A', g) : (A', B) ⟶ (A', B')) = P.map ((f, g) : (A, B) ⟶ (A', B')) by
    rw [← P.map_comp]; congr 1; exact Prod.ext (Category.comp_id f) (Category.id_comp g)) W) p
private lemma tensor_map_comp_prod_left {C : Type u} [Category.{v} C]
    (P : Profunctor.{w} (C × C) C) {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B') (W : Cᵒᵖ) (p) :
    (P.map ((f, 𝟙 B') : (A, B') ⟶ (A', B'))).app W ((P.map ((𝟙 A, g) : (A, B) ⟶ (A, B'))).app W p) =
      (P.map ((f, g) : (A, B) ⟶ (A', B'))).app W p :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (show P.map ((𝟙 A, g) : (A, B) ⟶ (A, B')) ≫
    P.map ((f, 𝟙 B') : (A, B') ⟶ (A', B')) = P.map ((f, g) : (A, B) ⟶ (A', B')) by
    rw [← P.map_comp]; congr 1; exact Prod.ext (Category.id_comp f) (Category.comp_id g)) W) p
section KernelTriple
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
/-- Right-associated triple kernel coend
`∫^ (D₁, (D₂, D₃)), K(X; D₁) × K(Y; D₂) × K(Z; D₃) × (assocRightProf Q)(D₁, (D₂, D₃); W)`. -/
abbrev kernelTripleRight (K : Profunctor.{max u₁ u₂ w₂ w} C D)
    (Q : Profunctor.{max u₂ w₂} (D × D) D) (X Y Z : C) (W : D) : Type max u₁ u₂ w₂ w :=
  (presheafCompProf.{max u₁ w₂ w, v₂, v₂, u₂, u₂} (prodPresheaf (K.obj X)
    (prodPresheaf (K.obj Y) (K.obj Z))) (Profunctor.ulift.{max u₁ w} (assocRightProf Q))).obj (op W)
namespace kernelTripleRight
/-- Canonical representative in `kernelTripleRight K Q X Y Z W`. -/
def mk (K : Profunctor.{max u₁ u₂ w₂ w} C D) (Q : Profunctor.{max u₂ w₂} (D × D) D) (X Y Z : C)
    (W D₁ D₂ D₃ : D) (k₁ : (K.obj X).obj (op D₁)) (k₂ : (K.obj Y).obj (op D₂))
    (k₃ : (K.obj Z).obj (op D₃)) (r : ((assocRightProf Q).obj (D₁, (D₂, D₃))).obj (op W)) :
    kernelTripleRight.{w, w₂, v₁, v₂, u₁, u₂} K Q X Y Z W :=
  presheafCompProf.mk.{max u₁ w₂ w} (F := prodPresheaf (K.obj X) (prodPresheaf (K.obj Y) (K.obj Z)))
    (Q := Profunctor.ulift.{max u₁ w} (assocRightProf Q)) W (D₁, (D₂, D₃)) (k₁, (k₂, k₃)) (.up r)
/-- Soundness of the coend relation for `kernelTripleRight.mk`. -/
lemma mk_eq_of_map {K : Profunctor.{max u₁ u₂ w₂ w} C D} {Q : Profunctor.{max u₂ w₂} (D × D) D}
    {X Y Z : C} {W D₁ D₁' D₂ D₂' D₃ D₃' : D} (f₁ : D₁ ⟶ D₁') (f₂ : D₂ ⟶ D₂') (f₃ : D₃ ⟶ D₃')
    (k₁ k₂ k₃ r) : mk.{w, w₂} K Q X Y Z W D₁ D₂ D₃ ((K.obj X).map f₁.op k₁) ((K.obj Y).map f₂.op k₂)
      ((K.obj Z).map f₃.op k₃) r = mk.{w, w₂} K Q X Y Z W D₁' D₂' D₃' k₁ k₂ k₃
        (((assocRightProf Q).map ((f₁, (f₂, f₃)) : (D₁, (D₂, D₃)) ⟶ (D₁', (D₂', D₃')))).app
          (op W) r) :=
  presheafCompProf.mk_eq_of_map.{max u₁ w₂ w}
    (F := prodPresheaf (K.obj X) (prodPresheaf (K.obj Y) (K.obj Z)))
    (Q := Profunctor.ulift.{max u₁ w} (assocRightProf Q))
    ((f₁, (f₂, f₃)) : (D₁, (D₂, D₃)) ⟶ (D₁', (D₂', D₃'))) (k₁, (k₂, k₃)) (ULift.up r)
/-- Functorial action on `kernelTripleRight` induced by `α : K ⟶ K'`. -/
def map {K K' : Profunctor.{max u₁ u₂ w₂ w} C D} (α : K ⟶ K') (Q : Profunctor.{max u₂ w₂} (D × D) D)
    (X Y Z : C) (W : D) :
    kernelTripleRight.{w, w₂} K Q X Y Z W ⟶ kernelTripleRight.{w, w₂} K' Q X Y Z W :=
  presheafCompProf.map.{max u₁ w₂ w} (prodPresheaf.map (α.app X)
    (prodPresheaf.map (α.app Y) (α.app Z))) (𝟙 (Profunctor.ulift.{max u₁ w} (assocRightProf Q))) W
end kernelTripleRight
/-- Abbreviation for the universe-lifted left composite `K ∘ P` in `MultiplicativeKernel`. -/
abbrev kernelTensorL [PromonoidalCategory.{w₁} C] (K : Profunctor.{max u₁ u₂ w₁ w} C D) :
    Profunctor.{max u₁ u₂ w₁ w} (C × C) D := kernelTensorLeftProf.{max w₁ w, v₁, v₂, u₁, u₂}
  (Profunctor.ulift.{max u₂ w} (PromonoidalCategory.tensor (C := C))) K
/-- Abbreviation for the universe-lifted right composite `Q ∘ (K × K)` in `MultiplicativeKernel`. -/
abbrev kernelTensorR [PromonoidalCategory.{w₂} D] (K : Profunctor.{max u₁ u₂ w₂ w} C D) :
    Profunctor.{max u₁ u₂ w₂ w} (C × C) D := kernelTensorRightProf.{max w₂ w, v₁, v₂, u₁, u₂}
  K (Profunctor.ulift.{max u₁ w} (PromonoidalCategory.tensor (C := D)))
/-- Abbreviation for the universe-lifted unit composite `K ∘ I` in `MultiplicativeKernel`. -/
abbrev kernelUnitL [PromonoidalCategory.{w₁} C] (K : Profunctor.{max u₁ u₂ w₁ w} C D) :
    Dᵒᵖ ⥤ Type max u₁ u₂ w₁ w := presheafCompProf.{max u₂ w₁ w, v₁, v₂, u₁, u₂}
  ((PromonoidalCategory.unit (C := C)).comp uliftFunctor.{max u₂ w}) K
end KernelTriple

section KernelCoherence
open PromonoidalCategory
variable {C : Type u₁} [Category.{v₁} C] [PromonoidalCategory.{w₁} C]
variable {D : Type u₂} [Category.{v₂} D] [PromonoidalCategory.{w₂} D]
/-- Left-hand path of the multiplicative kernel associativity diagram: apply `tensorIso` twice
and reassociate in `D` via `associator`. -/
def kernelAssocLeftStep (K : Profunctor.{max u₁ u₂ w₁ w₂ w} C D)
    (tensorIso : kernelTensorL.{max w₂ w, w₁} K ≅ kernelTensorR.{max w₁ w, w₂} K)
    (X Y Z : C) (W : D) (A B : C) (p₁ : (tensor.obj (X, Y)).obj (op A))
    (p₂ : (tensor.obj (A, Z)).obj (op B)) (k : (K.obj B).obj (op W)) :
    kernelTripleRight.{max w₁ w, w₂} K (tensor (C := D)) X Y Z W :=
  let Q := tensor (C := D); let Q' := Profunctor.ulift.{max u₁ w₁ w} Q
  let α := (associator (C := D)).hom
  let mkT := kernelTripleRight.mk.{max w₁ w, w₂} K Q X Y Z W
  let mkL := kernelTensorLeftProf.mk.{max w₁ w₂ w}
    (Profunctor.ulift.{max u₂ w₂ w} (tensor (C := C))) K
  kernelTensorRightProf.desc.{max w₁ w₂ w} (K := K) (Q := Q')
    (fun E₁ D₃ kAE₁ kZD₃ q₁ ↦ kernelTensorRightProf.desc.{max w₁ w₂ w} (K := K) (Q := Q')
      (fun D₁ D₂ k₁ k₂ q₂ ↦ mkT D₁ D₂ D₃ k₁ k₂ kZD₃
        ((α.app ((D₁, D₂), D₃)).app (op W) (assocLeftProf.mk Q D₁ D₂ D₃ W E₁ q₂.down q₁.down)))
      (fun {D₁ D₁' D₂ D₂'} f₁ f₂ k₁ k₂ q₂ ↦ by
        have h := kernelTripleRight.mk_eq_of_map.{max w₁ w, w₂} (K := K) (Q := Q) (X := X) (Y := Y)
          (Z := Z) (W := W) f₁ f₂ (𝟙 D₃) k₁ k₂ kZD₃
          ((α.app ((D₁, D₂), D₃)).app (op W) (assocLeftProf.mk Q D₁ D₂ D₃ W E₁ q₂.down q₁.down))
        rw [op_id, Functor.map_id, ConcreteCategory.id_apply] at h
        have hnat := ConcreteCategory.congr_hom (NatTrans.congr_app
          (α.naturality (((f₁, f₂), 𝟙 D₃) : ((D₁, D₂), D₃) ⟶ ((D₁', D₂'), D₃))) (op W))
          (assocLeftProf.mk Q D₁ D₂ D₃ W E₁ q₂.down q₁.down)
        change (α.app ((D₁', D₂'), D₃)).app (op W) (assocLeftProf.mk Q D₁' D₂' D₃ W E₁
          ((Q.map (f₁, f₂)).app (op E₁) q₂.down) ((Q.map (𝟙 E₁, 𝟙 D₃)).app (op W) q₁.down)) = _
          at hnat
        rw [tensor_map_id_app] at hnat; exact h.trans (congrArg _ hnat.symm))
      ((tensorIso.hom.app (X, Y)).app (op E₁) (mkL X Y E₁ A (ULift.up p₁) kAE₁)))
    (fun {E₁ E₁' D₃ D₃'} g₁ g₃ kAE₁ kZD₃ q₁ ↦ by
      have hnatT : (tensorIso.hom.app (X, Y)).app (op E₁) (mkL X Y E₁ A (ULift.up p₁)
          ((K.obj A).map g₁.op kAE₁)) = ((kernelTensorRightProf.{max w₁ w₂ w} K Q').obj (X, Y)).map
            g₁.op ((tensorIso.hom.app (X, Y)).app (op E₁') (mkL X Y E₁' A (ULift.up p₁) kAE₁)) :=
        ConcreteCategory.congr_hom ((tensorIso.hom.app (X, Y)).naturality g₁.op)
          (mkL X Y E₁' A (ULift.up p₁) kAE₁)
      rw [hnatT]
      refine kernelTensorRightProf.inductionOn.{max w₁ w₂ w}
        ((tensorIso.hom.app (X, Y)).app (op E₁') (mkL X Y E₁' A (ULift.up p₁) kAE₁))
        fun D₁ D₂ k₁ k₂ q₂ ↦ ?_
      let q₁' := (Q.map ((g₁, 𝟙 D₃) : (E₁, D₃) ⟶ (E₁', D₃))).app (op W) q₁.down
      have h := kernelTripleRight.mk_eq_of_map.{max w₁ w, w₂} (K := K) (Q := Q) (X := X) (Y := Y)
        (Z := Z) (W := W) (𝟙 D₁) (𝟙 D₂) g₃ k₁ k₂ kZD₃
        ((α.app ((D₁, D₂), D₃)).app (op W) (assocLeftProf.mk Q D₁ D₂ D₃ W E₁' q₂.down q₁'))
      simp only [op_id, Functor.map_id, ConcreteCategory.id_apply] at h
      have hnat := ConcreteCategory.congr_hom (NatTrans.congr_app
        (α.naturality (((𝟙 D₁, 𝟙 D₂), g₃) : ((D₁, D₂), D₃) ⟶ ((D₁, D₂), D₃'))) (op W))
        (assocLeftProf.mk Q D₁ D₂ D₃ W E₁' q₂.down q₁')
      change (α.app ((D₁, D₂), D₃')).app (op W) (assocLeftProf.mk Q D₁ D₂ D₃' W E₁'
        ((Q.map (𝟙 D₁, 𝟙 D₂)).app (op E₁') q₂.down) ((Q.map (𝟙 E₁', g₃)).app (op W) q₁')) = _
        at hnat
      rw [tensor_map_id_app, tensor_map_comp_prod_right Q g₁ g₃ (op W) q₁.down] at hnat
      exact (congrArg (fun t ↦ mkT D₁ D₂ D₃ k₁ k₂ ((K.obj Z).map g₃.op kZD₃)
        ((α.app ((D₁, D₂), D₃)).app (op W) t))
        (assocLeftProf.mk_eq_of_map g₁ q₂.down q₁.down)).trans (h.trans (congrArg _ hnat.symm)))
    ((tensorIso.hom.app (A, Z)).app (op W) (mkL A Z W B (ULift.up p₂) k))
/-- Right-hand path of the multiplicative kernel associativity diagram: reassociate in `C` via
`associator` and then apply `tensorIso` twice. -/
def kernelAssocRightStep (K : Profunctor.{max u₁ u₂ w₁ w₂ w} C D)
    (tensorIso : kernelTensorL.{max w₂ w, w₁} K ≅ kernelTensorR.{max w₁ w, w₂} K)
    (X Y Z : C) (W : D) (A B : C) (p₁ : (tensor.obj (X, Y)).obj (op A))
    (p₂ : (tensor.obj (A, Z)).obj (op B)) (k : (K.obj B).obj (op W)) :
    kernelTripleRight.{max w₁ w, w₂} K (tensor (C := D)) X Y Z W :=
  let P := tensor (C := C); let Q := tensor (C := D); let Q' := Profunctor.ulift.{max u₁ w₁ w} Q
  let mkT := kernelTripleRight.mk.{max w₁ w, w₂} K Q X Y Z W
  let mkL := kernelTensorLeftProf.mk.{max w₁ w₂ w} (Profunctor.ulift.{max u₂ w₂ w} P) K
  assocRightProf.desc
    (fun C' r₁ r₂ ↦ kernelTensorRightProf.desc.{max w₁ w₂ w} (K := K) (Q := Q')
      (fun D₁ E₂ k₁ kC'E₂ q₁ ↦ kernelTensorRightProf.desc.{max w₁ w₂ w} (K := K) (Q := Q')
        (fun D₂ D₃ k₂ k₃ q₂ ↦ mkT D₁ D₂ D₃ k₁ k₂ k₃
          (assocRightProf.mk Q D₁ D₂ D₃ W E₂ q₂.down q₁.down))
        (fun {D₂ D₂' D₃ D₃'} f₂ f₃ k₂ k₃ q₂ ↦ by
          have h := kernelTripleRight.mk_eq_of_map.{max w₁ w, w₂} (K := K) (Q := Q) (X := X)
            (Y := Y) (Z := Z) (W := W) (𝟙 D₁) f₂ f₃ k₁ k₂ k₃
            (assocRightProf.mk Q D₁ D₂ D₃ W E₂ q₂.down q₁.down)
          simp only [op_id, Functor.map_id, ConcreteCategory.id_apply] at h
          change _ = mkT D₁ D₂' D₃' k₁ k₂ k₃ (assocRightProf.mk Q D₁ D₂' D₃' W E₂
            ((Q.map ((f₂, f₃) : (D₂, D₃) ⟶ (D₂', D₃'))).app (op E₂) q₂.down)
            ((Q.map ((𝟙 D₁, 𝟙 E₂) : (D₁, E₂) ⟶ (D₁, E₂))).app (op W) q₁.down)) at h
          rw [tensor_map_id_app] at h; exact h)
        ((tensorIso.hom.app (Y, Z)).app (op E₂) (mkL Y Z E₂ C' (ULift.up r₁) kC'E₂)))
      (fun {D₁ D₁' E₂ E₂'} f₁ g₂ k₁ kC'E₂ q₁ ↦ by
        have hnatT : (tensorIso.hom.app (Y, Z)).app (op E₂) (mkL Y Z E₂ C' (ULift.up r₁)
            ((K.obj C').map g₂.op kC'E₂)) = ((kernelTensorRightProf.{max w₁ w₂ w} K Q').obj
              (Y, Z)).map g₂.op ((tensorIso.hom.app (Y, Z)).app (op E₂')
                (mkL Y Z E₂' C' (ULift.up r₁) kC'E₂)) :=
          ConcreteCategory.congr_hom ((tensorIso.hom.app (Y, Z)).naturality g₂.op)
            (mkL Y Z E₂' C' (ULift.up r₁) kC'E₂)
        rw [hnatT]
        refine kernelTensorRightProf.inductionOn.{max w₁ w₂ w} ((tensorIso.hom.app (Y, Z)).app
          (op E₂') (mkL Y Z E₂' C' (ULift.up r₁) kC'E₂)) fun D₂ D₃ k₂ k₃ q₂ ↦ ?_
        let q₁' := (Q.map ((𝟙 D₁, g₂) : (D₁, E₂) ⟶ (D₁, E₂'))).app (op W) q₁.down
        have h := kernelTripleRight.mk_eq_of_map.{max w₁ w, w₂} (K := K) (Q := Q) (X := X) (Y := Y)
          (Z := Z) (W := W) f₁ (𝟙 D₂) (𝟙 D₃) k₁ k₂ k₃
          (assocRightProf.mk Q D₁ D₂ D₃ W E₂' q₂.down q₁')
        simp only [op_id, Functor.map_id, ConcreteCategory.id_apply] at h
        refine (congrArg (mkT D₁ D₂ D₃ ((K.obj X).map f₁.op k₁) k₂ k₃)
          (assocRightProf.mk_eq_of_map g₂ q₂.down q₁.down)).trans (h.trans ?_)
        change mkT D₁' D₂ D₃ k₁ k₂ k₃ (assocRightProf.mk Q D₁' D₂ D₃ W E₂'
          ((Q.map (𝟙 D₂, 𝟙 D₃)).app (op E₂') q₂.down) ((Q.map (f₁, 𝟙 E₂')).app (op W) q₁')) = _
        rw [tensor_map_id_app, tensor_map_comp_prod_left Q f₁ g₂ (op W) q₁.down]; rfl)
      ((tensorIso.hom.app (X, C')).app (op W) (mkL X C' W B (ULift.up r₂) k)))
    (fun {C' C''} f r₁ r₂ ↦ by
      have hnat : (tensorIso.hom.app (X, C'')).app (op W)
          (mkL X C'' W B (ULift.up ((P.map (𝟙 X, f)).app (op B) r₂)) k) =
        ((kernelTensorRightProf.{max w₁ w₂ w} K Q').map ((𝟙 X, f) : (X, C') ⟶ (X, C''))).app (op W)
          ((tensorIso.hom.app (X, C')).app (op W) (mkL X C' W B (ULift.up r₂) k)) :=
        ConcreteCategory.congr_hom (NatTrans.congr_app (tensorIso.hom.naturality
          ((𝟙 X, f) : (X, C') ⟶ (X, C''))) (op W)) (mkL X C' W B (ULift.up r₂) k)
      rw [hnat]
      refine kernelTensorRightProf.inductionOn.{max w₁ w₂ w} ((tensorIso.hom.app (X, C')).app (op W)
        (mkL X C' W B (ULift.up r₂) k)) fun D₁ E₂ k₁ kC'E₂ q₁ ↦ ?_
      have hk : (K.map (𝟙 X)).app (op D₁) k₁ = k₁ :=
        ConcreteCategory.congr_hom (NatTrans.congr_app (K.map_id X) (op D₁)) k₁
      have hrmap : ((kernelTensorRightProf.{max w₁ w₂ w} K Q').map
          ((𝟙 X, f) : (X, C') ⟶ (X, C''))).app (op W)
          (kernelTensorRightProf.mk.{max w₁ w₂ w} K Q' X C' W D₁ E₂ k₁ kC'E₂ q₁) =
        kernelTensorRightProf.mk.{max w₁ w₂ w} K Q' X C'' W D₁ E₂
          ((K.map (𝟙 X)).app (op D₁) k₁) ((K.map f).app (op E₂) kC'E₂) q₁ := rfl
      rw [hrmap, hk, kernelTensorRightProf.desc_mk, kernelTensorRightProf.desc_mk]
      exact congrArg (kernelTensorRightProf.desc.{max w₁ w₂ w} _ _) (congrArg ((tensorIso.hom.app
        (Y, Z)).app (op E₂)) (kernelTensorLeftProf.mk_eq_of_map.{max w₁ w₂ w}
          (P := Profunctor.ulift.{max u₂ w₂ w} P) (K := K) (X := Y) (Y := Z) (W := E₂) f
          (ULift.up r₁) kC'E₂)))
    ((associator.hom.app ((X, Y), Z)).app (op B) (assocLeftProf.mk P X Y Z B A p₁ p₂))
/-- Left-hand path of the multiplicative kernel left unitality diagram: apply `tensorIso`,
`unitIso`, and the target `leftUnitor` to land in `K(Y; W)`. -/
def kernelLeftUnitalStep (K : Profunctor.{max u₁ u₂ w₁ w₂ w} C D)
    (tensorIso : kernelTensorL.{max w₂ w, w₁} K ≅ kernelTensorR.{max w₁ w, w₂} K)
    (unitIso : kernelUnitL.{max w₂ w, w₁} K ≅ (unit (C := D)).comp uliftFunctor.{max u₁ w₁ w})
    (Y : C) (W : D) (A B : C) (i : (unit (C := C)).obj (op A))
    (p : (tensor.obj (A, Y)).obj (op B)) (k : (K.obj B).obj (op W)) : (K.obj Y).obj (op W) :=
  let Q := tensor (C := D); let J := unit (C := D); let lam := (leftUnitor (C := D)).hom
  kernelTensorRightProf.desc.{max w₁ w₂ w} (K := K) (Q := Profunctor.ulift.{max u₁ w₁ w} Q)
    (fun D₁ D₂ k₁ k₂ q ↦ (K.obj Y).map (((lam.app D₂).app (op W) (ULift.up (leftUnitorProf.mk Q J
      D₂ W D₁ ((unitIso.hom.app (op D₁)) (presheafCompProf.mk.{max u₂ w₁ w₂ w} D₁ A (ULift.up i)
        k₁)).down q.down))).down).op k₂)
    (fun {D₁ D₁' D₂ D₂'} g₁ g₂ k₁ k₂ q ↦ by
      set j' : J.obj (op D₁') := ((unitIso.hom.app (op D₁'))
        (presheafCompProf.mk.{max u₂ w₁ w₂ w} D₁' A (ULift.up i) k₁)).down
      have hunit : ((unitIso.hom.app (op D₁)) (presheafCompProf.mk.{max u₂ w₁ w₂ w} D₁ A
          (ULift.up i) ((K.obj A).map g₁.op k₁))).down = J.map g₁.op j' :=
        congrArg ULift.down (ConcreteCategory.congr_hom (unitIso.hom.naturality g₁.op)
          (presheafCompProf.mk.{max u₂ w₁ w₂ w} D₁' A (ULift.up i) k₁))
      let u : ((Profunctor.ulift.{v₂} (leftUnitorProf Q J)).obj D₂).obj (op W) := ULift.up
        (leftUnitorProf.mk Q J D₂ W D₁' j' ((Q.map ((g₁, 𝟙 D₂) : (D₁, D₂) ⟶ (D₁', D₂))).app (op W)
          q.down))
      have hnat : ((lam.app D₂').app (op W) (ULift.up (leftUnitorProf.mk Q J D₂' W D₁' j'
          ((Q.map ((𝟙 D₁', g₂) : (D₁', D₂) ⟶ (D₁', D₂'))).app (op W)
            ((Q.map ((g₁, 𝟙 D₂) : (D₁, D₂) ⟶ (D₁', D₂))).app (op W) q.down))))).down =
        ((lam.app D₂).app (op W) u).down ≫ g₂ := congrArg ULift.down
          (ConcreteCategory.congr_hom (NatTrans.congr_app (lam.naturality g₂) (op W)) u)
      rw [tensor_map_comp_prod_right Q g₁ g₂ (op W) q.down] at hnat
      change _ = (K.obj Y).map (((lam.app D₂').app (op W) (ULift.up (leftUnitorProf.mk Q J D₂' W
        D₁' j' ((Q.map ((g₁, g₂) : (D₁, D₂) ⟶ (D₁', D₂'))).app (op W) q.down)))).down).op k₂
      rw [hunit, leftUnitorProf.mk_eq_of_map g₁ j' q.down, hnat, op_comp, (K.obj Y).map_comp]; rfl)
    ((tensorIso.hom.app (A, Y)).app (op W)
      (kernelTensorLeftProf.mk.{max w₁ w₂ w} _ K A Y W B (ULift.up p) k))
/-- Left-hand path of the multiplicative kernel right unitality diagram: apply `tensorIso`,
`unitIso`, and the target `rightUnitor` to land in `K(X; W)`. -/
def kernelRightUnitalStep (K : Profunctor.{max u₁ u₂ w₁ w₂ w} C D)
    (tensorIso : kernelTensorL.{max w₂ w, w₁} K ≅ kernelTensorR.{max w₁ w, w₂} K)
    (unitIso : kernelUnitL.{max w₂ w, w₁} K ≅ (unit (C := D)).comp uliftFunctor.{max u₁ w₁ w})
    (X : C) (W : D) (A B : C) (i : (unit (C := C)).obj (op A))
    (p : (tensor.obj (X, A)).obj (op B)) (k : (K.obj B).obj (op W)) : (K.obj X).obj (op W) :=
  let Q := tensor (C := D); let J := unit (C := D); let rho := (rightUnitor (C := D)).hom
  kernelTensorRightProf.desc.{max w₁ w₂ w} (K := K) (Q := Profunctor.ulift.{max u₁ w₁ w} Q)
    (fun D₁ D₂ k₁ k₂ q ↦ (K.obj X).map (((rho.app D₁).app (op W) (ULift.up (rightUnitorProf.mk Q J
      D₁ W D₂ ((unitIso.hom.app (op D₂)) (presheafCompProf.mk.{max u₂ w₁ w₂ w} D₂ A (ULift.up i)
        k₂)).down q.down))).down).op k₁)
    (fun {D₁ D₁' D₂ D₂'} g₁ g₂ k₁ k₂ q ↦ by
      set j' : J.obj (op D₂') := ((unitIso.hom.app (op D₂'))
        (presheafCompProf.mk.{max u₂ w₁ w₂ w} D₂' A (ULift.up i) k₂)).down
      have hunit : ((unitIso.hom.app (op D₂)) (presheafCompProf.mk.{max u₂ w₁ w₂ w} D₂ A
          (ULift.up i) ((K.obj A).map g₂.op k₂))).down = J.map g₂.op j' :=
        congrArg ULift.down (ConcreteCategory.congr_hom (unitIso.hom.naturality g₂.op)
          (presheafCompProf.mk.{max u₂ w₁ w₂ w} D₂' A (ULift.up i) k₂))
      let u : ((Profunctor.ulift.{v₂} (rightUnitorProf Q J)).obj D₁).obj (op W) := ULift.up
        (rightUnitorProf.mk Q J D₁ W D₂' j' ((Q.map ((𝟙 D₁, g₂) : (D₁, D₂) ⟶ (D₁, D₂'))).app (op W)
          q.down))
      have hnat : ((rho.app D₁').app (op W) (ULift.up (rightUnitorProf.mk Q J D₁' W D₂' j'
          ((Q.map ((g₁, 𝟙 D₂') : (D₁, D₂') ⟶ (D₁', D₂'))).app (op W)
            ((Q.map ((𝟙 D₁, g₂) : (D₁, D₂) ⟶ (D₁, D₂'))).app (op W) q.down))))).down =
        ((rho.app D₁).app (op W) u).down ≫ g₁ := congrArg ULift.down
          (ConcreteCategory.congr_hom (NatTrans.congr_app (rho.naturality g₁) (op W)) u)
      rw [tensor_map_comp_prod_left Q g₁ g₂ (op W) q.down] at hnat
      change _ = (K.obj X).map (((rho.app D₁').app (op W) (ULift.up (rightUnitorProf.mk Q J D₁' W
        D₂' j' ((Q.map ((g₁, g₂) : (D₁, D₂) ⟶ (D₁', D₂'))).app (op W) q.down)))).down).op k₁
      rw [hunit, rightUnitorProf.mk_eq_of_map g₂ j' q.down, hnat, op_comp, (K.obj X).map_comp]; rfl)
    ((tensorIso.hom.app (X, A)).app (op W)
      (kernelTensorLeftProf.mk.{max w₁ w₂ w} _ K X A W B (ULift.up p) k))
end KernelCoherence
end MultiplicativeKernels
end Promonoidal

section MultiplicativeKernelSection
open PromonoidalCategory
/-- A multiplicative kernel (Day 1973) from `(C, P, I)` to `(D, Q, J)` is a profunctor
`K : Profunctor.{max u₁ u₂ w₁ w₂ w} C D` equipped with natural isomorphisms
`K ∘ P ≅ Q ∘ (K × K)` and `K ∘ I ≅ J` satisfying associativity and left/right unitality
coherence with respect to the promonoidal associators and unitors. -/
@[pp_with_univ]
structure MultiplicativeKernel
    {C : Type u₁} [Category.{v₁} C] [PromonoidalCategory.{w₁} C]
    {D : Type u₂} [Category.{v₂} D] [PromonoidalCategory.{w₂} D]
    (K : Profunctor.{max u₁ u₂ w₁ w₂ w} C D) where
  /-- Compatibility `∫^ A, P(X, Y; A) × K(A; W) ≅ ∫^ (A, B), K(X; A) × K(Y; B) × Q(A, B; W)`. -/
  tensorIso : kernelTensorL.{max w₂ w, w₁} K ≅ kernelTensorR.{max w₁ w, w₂} K
  /-- Unit compatibility isomorphism `∫^ A, I(A) × K(A; W) ≅ J(W)`. -/
  unitIso : kernelUnitL.{max w₂ w, w₁} K ≅ (unit (C := D)).comp uliftFunctor.{max u₁ w₁ w}
  /-- Associativity coherence relating `tensorIso` with the associators of `C` and `D`. -/
  associativity : ∀ (X Y Z : C) (W : D) (A B : C) (p₁ : (tensor.obj (X, Y)).obj (op A))
      (p₂ : (tensor.obj (A, Z)).obj (op B)) (k : (K.obj B).obj (op W)),
      kernelAssocLeftStep.{w, w₁, w₂} K tensorIso X Y Z W A B p₁ p₂ k =
      kernelAssocRightStep.{w, w₁, w₂} K tensorIso X Y Z W A B p₁ p₂ k
  /-- Left unitality coherence relating `tensorIso`, `unitIso`, and the left unitors. -/
  left_unitality : ∀ (Y : C) (W : D) (A B : C) (i : (unit (C := C)).obj (op A))
      (p : (tensor.obj (A, Y)).obj (op B)) (k : (K.obj B).obj (op W)),
      kernelLeftUnitalStep.{w, w₁, w₂} K tensorIso unitIso Y W A B i p k =
      (K.map (((leftUnitor.hom.app Y).app (op B))
        (ULift.up (leftUnitorProf.mk (tensor (C := C)) (unit (C := C)) Y B A i p))).down).app
        (op W) k
  /-- Right unitality coherence relating `tensorIso`, `unitIso`, and the right unitors. -/
  right_unitality : ∀ (X : C) (W : D) (A B : C) (i : (unit (C := C)).obj (op A))
      (p : (tensor.obj (X, A)).obj (op B)) (k : (K.obj B).obj (op W)),
      kernelRightUnitalStep.{w, w₁, w₂} K tensorIso unitIso X W A B i p k =
      (K.map (((rightUnitor.hom.app X).app (op B))
        (ULift.up (rightUnitorProf.mk (tensor (C := C)) (unit (C := C)) X B A i p))).down).app
        (op W) k

namespace MultiplicativeKernel
section OfComponents
variable {C : Type u₁} [Category.{v₁} C] [PromonoidalCategory.{w₁} C]
  {D : Type u₂} [Category.{v₂} D] [PromonoidalCategory.{w₂} D]
  (K : Profunctor.{max u₁ u₂ w₁ w₂ w} C D)
  (tensorComp : ∀ (X Y : C) (W : D), ((kernelTensorL.{max w₂ w, w₁} K).obj (X, Y)).obj (op W) ≅
    ((kernelTensorR.{max w₁ w, w₂} K).obj (X, Y)).obj (op W))
  (tensor_nat_target : ∀ {X Y : C} {W W' : D} (k : W' ⟶ W) (A : C) (pXY) (kAW),
    (tensorComp X Y W').hom (kernelTensorLeftProf.mk.{max w₁ w₂ w} _ K X Y W' A (ULift.up pXY)
      ((K.obj A).map k.op kAW)) = ((kernelTensorR.{max w₁ w, w₂} K).obj (X, Y)).map k.op
        ((tensorComp X Y W).hom (kernelTensorLeftProf.mk.{max w₁ w₂ w} _ K X Y W A
          (ULift.up pXY) kAW)))
  (tensor_nat_src : ∀ {X X' Y Y' : C} {W : D} (f : X ⟶ X') (g : Y ⟶ Y') (A : C) (pXY) (kAW),
    (tensorComp X' Y' W).hom (kernelTensorLeftProf.mk.{max w₁ w₂ w} _ K X' Y' W A
      (ULift.up ((tensor.map (f, g)).app (op A) pXY)) kAW) =
    ((kernelTensorR.{max w₁ w, w₂} K).map ((f, g) : (X, Y) ⟶ (X', Y'))).app (op W)
      ((tensorComp X Y W).hom (kernelTensorLeftProf.mk.{max w₁ w₂ w} _ K X Y W A
        (ULift.up pXY) kAW)))
  (unitComp : ∀ W : D, (kernelUnitL.{max w₂ w, w₁} K).obj (op W) ≅
    ULift.{max u₁ w₁ w} ((unit (C := D)).obj (op W)))
  (unit_nat : ∀ {W W' : D} (k : W' ⟶ W) (A : C) (iA) (kAW),
    (unitComp W').hom (presheafCompProf.mk.{max u₂ w₁ w₂ w} W' A (ULift.up iA)
      ((K.obj A).map k.op kAW)) = ULift.up ((unit (C := D)).map k.op
        ((unitComp W).hom (presheafCompProf.mk.{max u₂ w₁ w₂ w} W A (ULift.up iA) kAW)).down))
/-- Assemble the natural tensor coend isomorphism `K ∘ P ≅ Q ∘ (K × K)` from components. -/
def ofComponents.tensorIso : kernelTensorL.{max w₂ w, w₁} K ≅ kernelTensorR.{max w₁ w, w₂} K :=
  NatIso.ofComponents (fun ⟨X, Y⟩ ↦ NatIso.ofComponents (fun ⟨W⟩ ↦ tensorComp X Y W)
    fun {W₁ W₂} k ↦ by
      rcases W₁ with ⟨W₁⟩; rcases W₂ with ⟨W₂⟩; ext z
      exact kernelTensorLeftProf.inductionOn.{max w₁ w₂ w} z fun A ⟨p⟩ kA ↦
        tensor_nat_target k.unop A p kA)
    fun {XY XY'} fg ↦ by
      rcases XY with ⟨X, Y⟩; rcases XY' with ⟨X', Y'⟩; rcases fg with ⟨f, g⟩; ext ⟨W⟩ z
      exact kernelTensorLeftProf.inductionOn.{max w₁ w₂ w} z fun A ⟨p⟩ kA ↦
        tensor_nat_src f g A p kA
/-- Assemble the natural unit coend isomorphism `K ∘ I ≅ J` from components. -/
def ofComponents.unitIso :
    kernelUnitL.{max w₂ w, w₁} K ≅ (unit (C := D)).comp uliftFunctor.{max u₁ w₁ w} :=
  NatIso.ofComponents (fun ⟨W⟩ ↦ unitComp W) fun {W₁ W₂} k ↦ by
    rcases W₁ with ⟨W₁⟩; rcases W₂ with ⟨W₂⟩; ext z
    exact presheafCompProf.inductionOn.{max u₂ w₁ w₂ w} z fun A ⟨iA⟩ kA ↦ unit_nat k.unop A iA kA
/-- Construct a multiplicative kernel from componentwise natural isomorphisms on tensor and
unit coends together with associativity and left/right unitality coherence. -/
def ofComponents
    (associativity : ∀ (X Y Z : C) (W : D) (A B : C) (p₁ p₂ k),
      let t := ofComponents.tensorIso.{w, w₁, w₂} K tensorComp tensor_nat_target tensor_nat_src
      kernelAssocLeftStep.{w, w₁, w₂} K t X Y Z W A B p₁ p₂ k =
        kernelAssocRightStep.{w, w₁, w₂} K t X Y Z W A B p₁ p₂ k)
    (left_unitality : ∀ (Y : C) (W : D) (A B : C) (i p k),
      kernelLeftUnitalStep.{w, w₁, w₂} K
        (ofComponents.tensorIso.{w, w₁, w₂} K tensorComp tensor_nat_target tensor_nat_src)
        (ofComponents.unitIso.{w, w₁, w₂} K unitComp unit_nat) Y W A B i p k =
      (K.map (((leftUnitor.hom.app Y).app (op B))
        (ULift.up (leftUnitorProf.mk (tensor (C := C)) (unit (C := C)) Y B A i p))).down).app
        (op W) k)
    (right_unitality : ∀ (X : C) (W : D) (A B : C) (i p k),
      kernelRightUnitalStep.{w, w₁, w₂} K
        (ofComponents.tensorIso.{w, w₁, w₂} K tensorComp tensor_nat_target tensor_nat_src)
        (ofComponents.unitIso.{w, w₁, w₂} K unitComp unit_nat) X W A B i p k =
      (K.map (((rightUnitor.hom.app X).app (op B))
        (ULift.up (rightUnitorProf.mk (tensor (C := C)) (unit (C := C)) X B A i p))).down).app
        (op W) k) :
    MultiplicativeKernel.{w, w₁, w₂, v₁, v₂, u₁, u₂} K :=
  ⟨ofComponents.tensorIso.{w, w₁, w₂} K tensorComp tensor_nat_target tensor_nat_src,
    ofComponents.unitIso.{w, w₁, w₂} K unitComp unit_nat, associativity, left_unitality,
    right_unitality⟩
end OfComponents

section OfSameUniv
variable {C : Type u} [Category.{v₁} C] [PromonoidalCategory.{w} C]
  {D : Type u} [Category.{v₂} D] [PromonoidalCategory.{w} D] (K : Profunctor.{max u w} C D)
/-- Lift an unlifted common-universe tensor coend isomorphism to the `MultiplicativeKernel` type. -/
def ofSameUniv.tensorIso (tIso : kernelTensorLeftProf.{w, v₁, v₂, u, u} (tensor (C := C)) K ≅
    kernelTensorRightProf.{w, v₁, v₂, u, u} K (tensor (C := D))) :
    kernelTensorL.{w, w} K ≅ kernelTensorR.{w, w} K :=
  let uC (F : Cᵒᵖ ⥤ Type max u w) : F.comp uliftFunctor.{max u w} ≅ F :=
    NatIso.ofComponents (fun _ ↦ { hom := ↾ULift.down, inv := ↾ULift.up }) fun _ ↦ rfl
  let uD (F : Dᵒᵖ ⥤ Type max u w) : F.comp uliftFunctor.{max u w} ≅ F :=
    NatIso.ofComponents (fun _ ↦ { hom := ↾ULift.down, inv := ↾ULift.up }) fun _ ↦ rfl
  kernelTensorLeftProf.mapNatIso.{w}
    (NatIso.ofComponents (fun X ↦ uC (tensor.obj X)) fun _ ↦ rfl) (Iso.refl K) ≪≫ tIso ≪≫
    kernelTensorRightProf.mapNatIso.{w} (Iso.refl K)
      (NatIso.ofComponents (fun X ↦ uD (tensor.obj X)) fun _ ↦ rfl).symm
/-- Lift an unlifted common-universe unit coend isomorphism to the `MultiplicativeKernel` type. -/
def ofSameUniv.unitIso (uIso : presheafCompProf.{max u w, v₁, v₂, u, u} (unit (C := C)) K ≅
    unit (C := D)) : kernelUnitL.{w, w} K ≅ (unit (C := D)).comp uliftFunctor.{max u w} :=
  presheafCompProf.mapNatIso.{max u w}
    (NatIso.ofComponents (fun _ ↦ { hom := ↾ULift.down, inv := ↾ULift.up }) fun _ ↦ rfl)
    (Iso.refl K) ≪≫ uIso ≪≫
    (NatIso.ofComponents (fun _ ↦ { hom := ↾ULift.down, inv := ↾ULift.up }) fun _ ↦ rfl).symm
/-- Construct a multiplicative kernel between promonoidal categories at a common universe level
directly from unlifted tensor and unit coend isomorphisms `K ∘ P ≅ Q ∘ (K × K)` and
`K ∘ I ≅ J` satisfying associativity and left/right unitality coherence. -/
def ofSameUniv
    (tensorIso : kernelTensorLeftProf.{w, v₁, v₂, u, u} (tensor (C := C)) K ≅
      kernelTensorRightProf.{w, v₁, v₂, u, u} K (tensor (C := D)))
    (unitIso : presheafCompProf.{max u w, v₁, v₂, u, u} (unit (C := C)) K ≅ unit (C := D))
    (associativity : ∀ (X Y Z : C) (W : D) (A B : C) (p₁ p₂ k),
      kernelAssocLeftStep.{w, w, w} K (ofSameUniv.tensorIso K tensorIso) X Y Z W A B p₁ p₂ k =
      kernelAssocRightStep.{w, w, w} K (ofSameUniv.tensorIso K tensorIso) X Y Z W A B p₁ p₂ k)
    (left_unitality : ∀ (Y : C) (W : D) (A B : C) (i p k),
      kernelLeftUnitalStep.{w, w, w} K (ofSameUniv.tensorIso K tensorIso)
        (ofSameUniv.unitIso K unitIso) Y W A B i p k =
      (K.map (((leftUnitor.hom.app Y).app (op B))
        (ULift.up (leftUnitorProf.mk (tensor (C := C)) (unit (C := C)) Y B A i p))).down).app
        (op W) k)
    (right_unitality : ∀ (X : C) (W : D) (A B : C) (i p k),
      kernelRightUnitalStep.{w, w, w} K (ofSameUniv.tensorIso K tensorIso)
        (ofSameUniv.unitIso K unitIso) X W A B i p k =
      (K.map (((rightUnitor.hom.app X).app (op B))
        (ULift.up (rightUnitorProf.mk (tensor (C := C)) (unit (C := C)) X B A i p))).down).app
        (op W) k) :
    MultiplicativeKernel.{w, w, w, v₁, v₂, u, u} K :=
  ⟨ofSameUniv.tensorIso K tensorIso, ofSameUniv.unitIso K unitIso, associativity, left_unitality,
    right_unitality⟩
end OfSameUniv

/-- Transport a `MultiplicativeKernel` structure along a profunctor isomorphism `K ≅ K'`. -/
def ofIso {C : Type u₁} [Category.{v₁} C] [PromonoidalCategory.{w₁} C]
    {D : Type u₂} [Category.{v₂} D] [PromonoidalCategory.{w₂} D]
    {K K' : Profunctor.{max u₁ u₂ w₁ w₂ w} C D}
    (M : MultiplicativeKernel.{w, w₁, w₂, v₁, v₂, u₁, u₂} K) (e : K ≅ K') :
    MultiplicativeKernel.{w, w₁, w₂, v₁, v₂, u₁, u₂} K' :=
  let P := tensor (C := C); let Q := tensor (C := D); let Q' := Profunctor.ulift.{max u₁ w₁ w} Q
  let mkL := kernelTensorLeftProf.mk.{max w₁ w₂ w} (Profunctor.ulift.{max u₂ w₂ w} P) K
  let tIso' := kernelTensorLeftProf.mapNatIso.{max w₁ w₂ w} (Iso.refl _) e.symm ≪≫
    M.tensorIso ≪≫ kernelTensorRightProf.mapNatIso.{max w₁ w₂ w} e (Iso.refl _)
  let uIso' := presheafCompProf.mapNatIso.{max u₂ w₁ w₂ w} (Iso.refl _) e.symm ≪≫ M.unitIso
  have hinv : ∀ (U : C) (V : D) (x), (e.inv.app U).app (op V) ((e.hom.app U).app (op V) x) = x :=
    fun U V x ↦ ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app e.hom_inv_id U)
      _) x
  have hnatK : ∀ {U V : C} (W : D) (f : V ⟶ U) (x : (K'.obj V).obj (op W)), (e.hom.app U).app (op W)
      ((K.map f).app (op W) ((e.inv.app V).app (op W) x)) = (K'.map f).app (op W) x := by
    intro U V W f x
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (e.hom.naturality f) (op W))
      ((e.inv.app V).app (op W) x)
    have h2 : (e.hom.app V).app (op W) ((e.inv.app V).app (op W) x) = x :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app e.inv_hom_id V) (op W)) x
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h1; rw [h1, h2]
  have hT : ∀ (U V : C) (W' : D) (A' : C) (pUV kA'W'), (tIso'.hom.app (U, V)).app (op W')
      (kernelTensorLeftProf.mk.{max w₁ w₂ w} _ K' U V W' A' (ULift.up pUV) kA'W') =
    presheafCompProf.map.{max u₁ w₁ w₂ w} (prodPresheaf.map (e.hom.app U) (e.hom.app V)) (𝟙 Q') W'
      ((M.tensorIso.hom.app (U, V)).app (op W')
        (mkL U V W' A' (ULift.up pUV) ((e.inv.app A').app (op W') kA'W'))) := fun _ _ _ _ _ _ ↦ rfl
  have hmap : ∀ (U V : C) (W' A' B' : D) (k₁ k₂ q), presheafCompProf.map.{max u₁ w₁ w₂ w}
      (prodPresheaf.map (e.hom.app U) (e.hom.app V)) (𝟙 Q') W' (kernelTensorRightProf.mk.{max w₁ w₂
        w} K Q' U V W' A' B' k₁ k₂ q) = kernelTensorRightProf.mk.{max w₁ w₂ w} K' Q' U V W' A' B'
        ((e.hom.app U).app (op A') k₁) ((e.hom.app V).app (op B') k₂) q := fun _ _ _ _ _ _ _ _ ↦ rfl
  have hU : ∀ (D' : D) (A : C) (i : (unit (C := C)).obj (op A)) (k₁), (uIso'.hom.app (op D'))
      (presheafCompProf.mk.{max u₂ w₁ w₂ w} D' A (ULift.up i) ((e.hom.app A).app (op D') k₁)) =
    (M.unitIso.hom.app (op D')) (presheafCompProf.mk.{max u₂ w₁ w₂ w} D' A (ULift.up i) k₁) := by
    intro D' A i k₁
    change (M.unitIso.hom.app (op D')) (presheafCompProf.mk.{max u₂ w₁ w₂ w} D' A (ULift.up i)
      ((e.inv.app A).app (op D') ((e.hom.app A).app (op D') k₁))) = _; rw [hinv A D' k₁]
  { tensorIso := tIso', unitIso := uIso'
    associativity := fun X Y Z W A B p₁ p₂ k ↦ by
      have hlhs : kernelAssocLeftStep.{w, w₁, w₂} K' tIso' X Y Z W A B p₁ p₂ k =
          kernelTripleRight.map.{max w₁ w, w₂} e.hom Q X Y Z W (kernelAssocLeftStep.{w, w₁, w₂} K
            M.tensorIso X Y Z W A B p₁ p₂ ((e.inv.app B).app (op W) k)) := by
        dsimp only [kernelAssocLeftStep]; rw [hT]
        refine kernelTensorRightProf.inductionOn.{max w₁ w₂ w} ((M.tensorIso.hom.app (A, Z)).app
          (op W) (mkL A Z W B (ULift.up p₂) ((e.inv.app B).app (op W) k))) fun E₁ D₃ kA kZ q₁ ↦ ?_
        rw [hmap A Z W E₁ D₃ kA kZ q₁, kernelTensorRightProf.desc_mk, kernelTensorRightProf.desc_mk,
          hT, hinv A E₁ kA]
        exact kernelTensorRightProf.inductionOn.{max w₁ w₂ w} ((M.tensorIso.hom.app (X, Y)).app
          (op E₁) (mkL X Y E₁ A (ULift.up p₁) kA)) fun _ _ _ _ _ ↦ rfl
      have hrhs : kernelAssocRightStep.{w, w₁, w₂} K' tIso' X Y Z W A B p₁ p₂ k =
          kernelTripleRight.map.{max w₁ w, w₂} e.hom Q X Y Z W (kernelAssocRightStep.{w, w₁, w₂} K
            M.tensorIso X Y Z W A B p₁ p₂ ((e.inv.app B).app (op W) k)) := by
        dsimp only [kernelAssocRightStep]
        refine assocRightProf.inductionOn ((associator.hom.app ((X, Y), Z)).app (op B)
          (assocLeftProf.mk P X Y Z B A p₁ p₂)) fun C' r₁ r₂ ↦ ?_
        dsimp only [assocRightProf.desc_mk]; rw [hT]
        refine kernelTensorRightProf.inductionOn.{max w₁ w₂ w} ((M.tensorIso.hom.app (X, C')).app
          (op W) (mkL X C' W B (ULift.up r₂) ((e.inv.app B).app (op W) k))) fun D₁ E₂ k₁ kC q₁ ↦ ?_
        rw [hmap X C' W D₁ E₂ k₁ kC q₁, kernelTensorRightProf.desc_mk,
          kernelTensorRightProf.desc_mk, hT, hinv C' E₂ kC]
        exact kernelTensorRightProf.inductionOn.{max w₁ w₂ w} ((M.tensorIso.hom.app (Y, Z)).app
          (op E₂) (mkL Y Z E₂ C' (ULift.up r₁) kC)) fun _ _ _ _ _ ↦ rfl
      rw [hlhs, hrhs, M.associativity]
    left_unitality := fun Y W A B i p k ↦ by
      have hstep : kernelLeftUnitalStep.{w, w₁, w₂} K' tIso' uIso' Y W A B i p k =
          (e.hom.app Y).app (op W) (kernelLeftUnitalStep.{w, w₁, w₂} K M.tensorIso M.unitIso
            Y W A B i p ((e.inv.app B).app (op W) k)) := by
        dsimp only [kernelLeftUnitalStep]; rw [hT]
        refine kernelTensorRightProf.inductionOn.{max w₁ w₂ w} ((M.tensorIso.hom.app (A, Y)).app
          (op W) (mkL A Y W B (ULift.up p) ((e.inv.app B).app (op W) k))) fun D₁ D₂ k₁ k₂ q ↦ ?_
        rw [hmap A Y W D₁ D₂ k₁ k₂ q, kernelTensorRightProf.desc_mk, kernelTensorRightProf.desc_mk,
          hU D₁ A i k₁]; exact (ConcreteCategory.congr_hom ((e.hom.app Y).naturality _) k₂).symm
      rw [hstep, M.left_unitality, hnatK]
    right_unitality := fun X W A B i p k ↦ by
      have hstep : kernelRightUnitalStep.{w, w₁, w₂} K' tIso' uIso' X W A B i p k =
          (e.hom.app X).app (op W) (kernelRightUnitalStep.{w, w₁, w₂} K M.tensorIso M.unitIso
            X W A B i p ((e.inv.app B).app (op W) k)) := by
        dsimp only [kernelRightUnitalStep]; rw [hT]
        refine kernelTensorRightProf.inductionOn.{max w₁ w₂ w} ((M.tensorIso.hom.app (X, A)).app
          (op W) (mkL X A W B (ULift.up p) ((e.inv.app B).app (op W) k))) fun D₁ D₂ k₁ k₂ q ↦ ?_
        rw [hmap X A W D₁ D₂ k₁ k₂ q, kernelTensorRightProf.desc_mk, kernelTensorRightProf.desc_mk,
          hU D₂ A i k₂]; exact (ConcreteCategory.congr_hom ((e.hom.app X).naturality _) k₁).symm
      rw [hstep, M.right_unitality, hnatK] }
/-- The Yoneda identity profunctor `uliftYoneda.{max u w}` is a canonical multiplicative kernel
on any promonoidal category `C : Type u` with `[Category.{v} C]` and `[PromonoidalCategory.{w} C]`.
-/
def id (C : Type u) [Category.{v} C] [PromonoidalCategory.{w} C] :
    MultiplicativeKernel.{v, w, w, v, v, u, u} (C := C) (D := C)
      (uliftYoneda.{max u w} (C := C)) where
  tensorIso := kernelTensorLeftProf.yonedaIso _ ≪≫ (kernelTensorRightProf.yonedaIso _).symm
  unitIso := presheafCompProf.yonedaIso _
  associativity X Y Z W A B p₁ p₂ k := by
    let P := tensor (C := C); let K := uliftYoneda.{max u w} (C := C)
    let α := (associator (C := C)).hom
    let tIso := kernelTensorLeftProf.yonedaIso (Profunctor.ulift.{max u w v} P) ≪≫
      (kernelTensorRightProf.yonedaIso (Profunctor.ulift.{max u w v} P)).symm
    let mkT := kernelTripleRight.mk.{max w v, w} K P X Y Z W X Y Z (.up (𝟙 X)) (.up (𝟙 Y))
      (.up (𝟙 Z))
    have hnat : (α.app ((X, Y), Z)).app (op W) (assocLeftProf.mk P X Y Z W A p₁ ((P.obj (A, Z)).map
        k.down.op p₂)) = ((assocRightProf P).obj (X, (Y, Z))).map k.down.op ((α.app ((X, Y), Z)).app
          (op B) (assocLeftProf.mk P X Y Z B A p₁ p₂)) :=
      ConcreteCategory.congr_hom ((α.app ((X, Y), Z)).naturality k.down.op)
        (assocLeftProf.mk P X Y Z B A p₁ p₂)
    have hid : ∀ {U V A' : C} (q : (P.obj (U, V)).obj (op A')), (P.obj (U, V)).map (𝟙 A').op q =
        q := fun q ↦ by rw [op_id, Functor.map_id, ConcreteCategory.id_apply]
    have hlhs : kernelAssocLeftStep.{v, w, w} K tIso X Y Z W A B p₁ p₂ k = mkT ((α.app ((X, Y),
        Z)).app (op W) (assocLeftProf.mk P X Y Z W A p₁ ((P.obj (A, Z)).map k.down.op p₂))) :=
      congrArg (fun t ↦ mkT ((α.app ((X, Y), Z)).app (op W)
        (assocLeftProf.mk P X Y Z W A t ((P.obj (A, Z)).map k.down.op p₂)))) (hid p₁)
    have hrhs : kernelAssocRightStep.{v, w, w} K tIso X Y Z W A B p₁ p₂ k =
        mkT (((assocRightProf P).obj (X, (Y, Z))).map k.down.op ((α.app ((X, Y), Z)).app (op B)
          (assocLeftProf.mk P X Y Z B A p₁ p₂))) := by
      dsimp only [kernelAssocRightStep]
      exact assocRightProf.inductionOn ((α.app ((X, Y), Z)).app (op B)
        (assocLeftProf.mk P X Y Z B A p₁ p₂)) fun C' r₁ r₂ ↦ congrArg (fun t ↦
          mkT (assocRightProf.mk P X Y Z W C' t ((P.obj (X, C')).map k.down.op r₂))) (hid r₁)
    exact hlhs.trans (hrhs.trans (congrArg _ hnat.symm)).symm
  left_unitality Y W A B i p k := by
    let P := tensor (C := C); let I := unit (C := C); let lam := (leftUnitor (C := C)).hom
    have hnat : ((lam.app Y).app (op W) (.up (leftUnitorProf.mk P I Y W A i ((P.obj (A, Y)).map
        k.down.op p)))).down = k.down ≫ ((lam.app Y).app (op B) (.up (leftUnitorProf.mk P I Y B A
          i p))).down := congrArg ULift.down (ConcreteCategory.congr_hom ((lam.app Y).naturality
            k.down.op) (.up (leftUnitorProf.mk P I Y B A i p)))
    apply ULift.ext; change ((lam.app Y).app (op W) (.up (leftUnitorProf.mk P I Y W A
      (I.map (𝟙 A).op i) ((P.obj (A, Y)).map k.down.op p)))).down ≫ 𝟙 Y = _
    rw [op_id, Functor.map_id, ConcreteCategory.id_apply, Category.comp_id, hnat]; rfl
  right_unitality X W A B i p k := by
    let P := tensor (C := C); let I := unit (C := C); let rho := (rightUnitor (C := C)).hom
    have hnat : ((rho.app X).app (op W) (.up (rightUnitorProf.mk P I X W A i ((P.obj (X, A)).map
        k.down.op p)))).down = k.down ≫ ((rho.app X).app (op B) (.up (rightUnitorProf.mk P I X B A
          i p))).down := congrArg ULift.down (ConcreteCategory.congr_hom ((rho.app X).naturality
            k.down.op) (.up (rightUnitorProf.mk P I X B A i p)))
    apply ULift.ext; change ((rho.app X).app (op W) (.up (rightUnitorProf.mk P I X W A
      (I.map (𝟙 A).op i) ((P.obj (X, A)).map k.down.op p)))).down ≫ 𝟙 X = _
    rw [op_id, Functor.map_id, ConcreteCategory.id_apply, Category.comp_id, hnat]; rfl
/-- Variant of `MultiplicativeKernel.id` for categories with `[Category.{u} C]`. -/
def idSmall (C : Type u) [Category.{u} C] [PromonoidalCategory.{w} C] :
    MultiplicativeKernel.{u, w, w, u, u, u, u} (C := C) (D := C)
      (uliftYoneda.{max u w} (C := C)) := id C
end MultiplicativeKernel
end MultiplicativeKernelSection
end CategoryTheory
