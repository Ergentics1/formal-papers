module

public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import TauCeti.CategoryTheory.Shift.Autoequivalence

import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
import Mathlib.Algebra.Homology.HomotopyCategory.Triangulated

/-!
# Right Triangulated Categories

Right triangulated categories in the sense of Beligiannis–Marmaridis (1994) and
Assem–Beligiannis–Marmaridis (1998): a preadditive category `C` with a zero object, an additive
endofunctor `S : C ⥤ C` (not necessarily an equivalence), and a class of distinguished right
triangles `X ⟶ Y ⟶ Z ⟶ S X` satisfying axioms (RTR1)–(RTR4).

## Main declarations

- `CategoryTheory.RightTriangle`, `CategoryTheory.RightTriangle.mk`,
  `CategoryTheory.RightTriangle.Hom`, `CategoryTheory.RightTriangle.instCategory`,
  `CategoryTheory.RightTriangle.isoMk`, `CategoryTheory.RightTriangle.isIso_iff`,
  `CategoryTheory.RightTriangle.contractible`, `CategoryTheory.RightTriangle.trivial`,
  `CategoryTheory.RightTriangle.rotate`, `CategoryTheory.RightTriangle.rotateFunctor`.
- `CategoryTheory.RightTriangulated.Octahedron`, `CategoryTheory.RightTriangulated`,
  `CategoryTheory.RightTriangulated.distinguished_iff_of_iso`,
  `CategoryTheory.RightTriangulated.contractible_distinguished`,
  `CategoryTheory.RightTriangulated.comp_mor₁_mor₂_eq_zero`,
  `CategoryTheory.RightTriangulated.comp_mor₂_mor₃_eq_zero`,
  `CategoryTheory.RightTriangulated.comp_mor₃_map_mor₁_eq_zero`,
  `CategoryTheory.RightTriangulated.exact_hom_of_distinguished`,
  `CategoryTheory.RightTriangulated.isIso_hom₃_of_isIso_hom₁_hom₂`,
  `CategoryTheory.RightTriangulated.isoRightTriangleOfIso₁₂`,
  `CategoryTheory.RightTriangulated.distinguished_of_rotate_distinguished`,
  `CategoryTheory.RightTriangulated.rotate_distinguished_iff`.
- `CategoryTheory.RightTriangulated.triangleToRightTriangle`,
  `CategoryTheory.RightTriangulated.rightTriangleToTriangle`,
  `CategoryTheory.RightTriangulated.triangleEquivRightTriangle`,
  `CategoryTheory.RightTriangulated.rightTriangulatedOfTriangulated`,
  `CategoryTheory.RightTriangulated.pretriangulatedOfRightTriangulated`,
  `CategoryTheory.RightTriangulated.isTriangulated_of_rightTriangulated`,
  `CategoryTheory.RightTriangulated.pretriangulatedOfRightTriangulatedEquiv`,
  `CategoryTheory.RightTriangulated.isTriangulated_of_rightTriangulatedEquiv`.
- `CategoryTheory.RightTriangulated.zeroFunctor`,
  `CategoryTheory.RightTriangulated.rightTriangulatedOfCokernels`,
  `CategoryTheory.RightTriangulated.rightTriangulatedModuleCatRat`,
  `CategoryTheory.RightTriangulated.not_isEquivalence_zeroFunctor_moduleCat_rat`,
  `CategoryTheory.RightTriangulated.nontrivial_moduleCat_rat_witness`,
  `CategoryTheory.RightTriangulated.rightTriangulatedHomotopyCategoryRat`,
  `CategoryTheory.RightTriangulated.nontrivial_homotopyCategory_rat_witness`.
-/

@[expose] public section

noncomputable section

universe v u

namespace CategoryTheory

open Limits Preadditive Pretriangulated ZeroObject

/-! ### Right triangles and their category -/

/-- A right triangle (sextuple) in `C` relative to `S : C ⥤ C` consists of objects
`obj₁`, `obj₂`, `obj₃` and morphisms `mor₁ : obj₁ ⟶ obj₂`, `mor₂ : obj₂ ⟶ obj₃`, and
`mor₃ : obj₃ ⟶ S.obj obj₁`. -/
structure RightTriangle (C : Type u) [Category.{v} C] (S : C ⥤ C) where mk' ::
  /-- The first object of a right triangle. -/
  obj₁ : C
  /-- The second object of a right triangle. -/
  obj₂ : C
  /-- The third object of a right triangle. -/
  obj₃ : C
  /-- The first morphism `obj₁ ⟶ obj₂`. -/
  mor₁ : obj₁ ⟶ obj₂
  /-- The second morphism `obj₂ ⟶ obj₃`. -/
  mor₂ : obj₂ ⟶ obj₃
  /-- The third morphism `obj₃ ⟶ S.obj obj₁`. -/
  mor₃ : obj₃ ⟶ S.obj obj₁

namespace RightTriangle

section Basic

variable {C : Type u} [Category.{v} C] {S : C ⥤ C}

/-- Construct a right triangle `(X, Y, Z, f, g, h)` from three morphisms. -/
@[simps, implicit_reducible]
def mk {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ S.obj X) : RightTriangle C S :=
  ⟨X, Y, Z, f, g, h⟩

/-- A morphism of right triangles `T₁ ⟶ T₂` relative to `S : C ⥤ C`. -/
@[ext]
structure Hom (T₁ T₂ : RightTriangle C S) where
  /-- The first component morphism `T₁.obj₁ ⟶ T₂.obj₁`. -/
  hom₁ : T₁.obj₁ ⟶ T₂.obj₁
  /-- The second component morphism `T₁.obj₂ ⟶ T₂.obj₂`. -/
  hom₂ : T₁.obj₂ ⟶ T₂.obj₂
  /-- The third component morphism `T₁.obj₃ ⟶ T₂.obj₃`. -/
  hom₃ : T₁.obj₃ ⟶ T₂.obj₃
  /-- Commutativity of the first square `T₁.mor₁ ≫ hom₂ = hom₁ ≫ T₂.mor₁`. -/
  comm₁ : T₁.mor₁ ≫ hom₂ = hom₁ ≫ T₂.mor₁ := by cat_disch
  /-- Commutativity of the second square `T₁.mor₂ ≫ hom₃ = hom₂ ≫ T₂.mor₂`. -/
  comm₂ : T₁.mor₂ ≫ hom₃ = hom₂ ≫ T₂.mor₂ := by cat_disch
  /-- Commutativity of the third square `T₁.mor₃ ≫ S.map hom₁ = hom₃ ≫ T₂.mor₃`. -/
  comm₃ : T₁.mor₃ ≫ S.map hom₁ = hom₃ ≫ T₂.mor₃ := by cat_disch

attribute [reassoc (attr := simp)] Hom.comm₁ Hom.comm₂ Hom.comm₃

/-- Right triangles in `C` relative to `S` and their morphisms form a category. -/
instance instCategory : Category (RightTriangle C S) where
  Hom T₁ T₂ := RightTriangle.Hom T₁ T₂
  id T := { hom₁ := 𝟙 T.obj₁, hom₂ := 𝟙 T.obj₂, hom₃ := 𝟙 T.obj₃ }
  comp f g :=
    { hom₁ := f.hom₁ ≫ g.hom₁, hom₂ := f.hom₂ ≫ g.hom₂, hom₃ := f.hom₃ ≫ g.hom₃
      comm₁ := by rw [← Category.assoc, f.comm₁, Category.assoc, g.comm₁, Category.assoc]
      comm₂ := by rw [← Category.assoc, f.comm₂, Category.assoc, g.comm₂, Category.assoc]
      comm₃ := by
        rw [Functor.map_comp, ← Category.assoc, f.comm₃, Category.assoc, g.comm₃, Category.assoc] }

@[ext]
lemma hom_ext {T₁ T₂ : RightTriangle C S} {f g : T₁ ⟶ T₂}
    (h₁ : f.hom₁ = g.hom₁) (h₂ : f.hom₂ = g.hom₂) (h₃ : f.hom₃ = g.hom₃) : f = g :=
  Hom.ext h₁ h₂ h₃

@[simp] lemma id_hom₁ (T : RightTriangle C S) : (𝟙 T : T ⟶ T).hom₁ = 𝟙 T.obj₁ := rfl

@[simp] lemma id_hom₂ (T : RightTriangle C S) : (𝟙 T : T ⟶ T).hom₂ = 𝟙 T.obj₂ := rfl

@[simp] lemma id_hom₃ (T : RightTriangle C S) : (𝟙 T : T ⟶ T).hom₃ = 𝟙 T.obj₃ := rfl

@[simp, reassoc]
lemma comp_hom₁ {T₁ T₂ T₃ : RightTriangle C S} (f : T₁ ⟶ T₂) (g : T₂ ⟶ T₃) :
    (f ≫ g).hom₁ = f.hom₁ ≫ g.hom₁ := rfl

@[simp, reassoc]
lemma comp_hom₂ {T₁ T₂ T₃ : RightTriangle C S} (f : T₁ ⟶ T₂) (g : T₂ ⟶ T₃) :
    (f ≫ g).hom₂ = f.hom₂ ≫ g.hom₂ := rfl

@[simp, reassoc]
lemma comp_hom₃ {T₁ T₂ T₃ : RightTriangle C S} (f : T₁ ⟶ T₂) (g : T₂ ⟶ T₃) :
    (f ≫ g).hom₃ = f.hom₃ ≫ g.hom₃ := rfl

/-- Construct an isomorphism of right triangles from compatible component isomorphisms. -/
@[simps]
def isoMk (T₁ T₂ : RightTriangle C S)
    (iso₁ : T₁.obj₁ ≅ T₂.obj₁) (iso₂ : T₁.obj₂ ≅ T₂.obj₂) (iso₃ : T₁.obj₃ ≅ T₂.obj₃)
    (comm₁ : T₁.mor₁ ≫ iso₂.hom = iso₁.hom ≫ T₂.mor₁ := by cat_disch)
    (comm₂ : T₁.mor₂ ≫ iso₃.hom = iso₂.hom ≫ T₂.mor₂ := by cat_disch)
    (comm₃ : T₁.mor₃ ≫ S.map iso₁.hom = iso₃.hom ≫ T₂.mor₃ := by cat_disch) :
    T₁ ≅ T₂ where
  hom := { hom₁ := iso₁.hom, hom₂ := iso₂.hom, hom₃ := iso₃.hom
           comm₁ := comm₁, comm₂ := comm₂, comm₃ := comm₃ }
  inv :=
    { hom₁ := iso₁.inv, hom₂ := iso₂.inv, hom₃ := iso₃.inv
      comm₁ := by rw [← cancel_mono iso₂.hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
        Category.comp_id, comm₁, Iso.inv_hom_id_assoc]
      comm₂ := by rw [← cancel_mono iso₃.hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
        Category.comp_id, comm₂, Iso.inv_hom_id_assoc]
      comm₃ := by rw [← cancel_mono (S.map iso₁.hom), Category.assoc, Category.assoc,
        ← Functor.map_comp, Iso.inv_hom_id, Functor.map_id, Category.comp_id, comm₃,
        Iso.inv_hom_id_assoc] }

variable (C S) in
/-- First vertex projection `RightTriangle C S ⥤ C`. -/
@[simps] def π₁ : RightTriangle C S ⥤ C where obj T := T.obj₁; map f := f.hom₁

variable (C S) in
/-- Second vertex projection `RightTriangle C S ⥤ C`. -/
@[simps] def π₂ : RightTriangle C S ⥤ C where obj T := T.obj₂; map f := f.hom₂

variable (C S) in
/-- Third vertex projection `RightTriangle C S ⥤ C`. -/
@[simps] def π₃ : RightTriangle C S ⥤ C where obj T := T.obj₃; map f := f.hom₃

/-- The first component of an isomorphism of right triangles is an isomorphism. -/
instance instIsIsoHom₁ {T₁ T₂ : RightTriangle C S} (φ : T₁ ⟶ T₂) [IsIso φ] : IsIso φ.hom₁ :=
  (inferInstance : IsIso ((π₁ C S).map φ))

/-- The second component of an isomorphism of right triangles is an isomorphism. -/
instance instIsIsoHom₂ {T₁ T₂ : RightTriangle C S} (φ : T₁ ⟶ T₂) [IsIso φ] : IsIso φ.hom₂ :=
  (inferInstance : IsIso ((π₂ C S).map φ))

/-- The third component of an isomorphism of right triangles is an isomorphism. -/
instance instIsIsoHom₃ {T₁ T₂ : RightTriangle C S} (φ : T₁ ⟶ T₂) [IsIso φ] : IsIso φ.hom₃ :=
  (inferInstance : IsIso ((π₃ C S).map φ))

/-- A morphism of right triangles is an isomorphism iff each of its three components is. -/
theorem isIso_iff {T₁ T₂ : RightTriangle C S} (φ : T₁ ⟶ T₂) :
    IsIso φ ↔ IsIso φ.hom₁ ∧ IsIso φ.hom₂ ∧ IsIso φ.hom₃ :=
  ⟨fun _ ↦ ⟨inferInstance, inferInstance, inferInstance⟩, fun ⟨_, _, _⟩ ↦
    let e := isoMk T₁ T₂ (asIso φ.hom₁) (asIso φ.hom₂) (asIso φ.hom₃) (by simp) (by simp) (by simp)
    (inferInstance : IsIso e.hom)⟩

@[reassoc (attr := simp)]
lemma hom_inv_id_hom₁ {T₁ T₂ : RightTriangle C S} (e : T₁ ≅ T₂) :
    e.hom.hom₁ ≫ e.inv.hom₁ = 𝟙 T₁.obj₁ := by rw [← comp_hom₁, e.hom_inv_id, id_hom₁]

@[reassoc (attr := simp)]
lemma hom_inv_id_hom₂ {T₁ T₂ : RightTriangle C S} (e : T₁ ≅ T₂) :
    e.hom.hom₂ ≫ e.inv.hom₂ = 𝟙 T₁.obj₂ := by rw [← comp_hom₂, e.hom_inv_id, id_hom₂]

@[reassoc (attr := simp)]
lemma hom_inv_id_hom₃ {T₁ T₂ : RightTriangle C S} (e : T₁ ≅ T₂) :
    e.hom.hom₃ ≫ e.inv.hom₃ = 𝟙 T₁.obj₃ := by rw [← comp_hom₃, e.hom_inv_id, id_hom₃]

@[reassoc (attr := simp)]
lemma inv_hom_id_hom₁ {T₁ T₂ : RightTriangle C S} (e : T₁ ≅ T₂) :
    e.inv.hom₁ ≫ e.hom.hom₁ = 𝟙 T₂.obj₁ := by rw [← comp_hom₁, e.inv_hom_id, id_hom₁]

@[reassoc (attr := simp)]
lemma inv_hom_id_hom₂ {T₁ T₂ : RightTriangle C S} (e : T₁ ≅ T₂) :
    e.inv.hom₂ ≫ e.hom.hom₂ = 𝟙 T₂.obj₂ := by rw [← comp_hom₂, e.inv_hom_id, id_hom₂]

@[reassoc (attr := simp)]
lemma inv_hom_id_hom₃ {T₁ T₂ : RightTriangle C S} (e : T₁ ≅ T₂) :
    e.inv.hom₃ ≫ e.hom.hom₃ = 𝟙 T₂.obj₃ := by rw [← comp_hom₃, e.inv_hom_id, id_hom₃]

end Basic

section Contractible

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasZeroMorphisms C]

/-- The contractible right triangle `(X, X, 0, 𝟙 X, 0, 0)` attached to `X : C`. -/
@[simps!, implicit_reducible]
def contractible (S : C ⥤ C) (X : C) : RightTriangle C S := mk (𝟙 X) (0 : X ⟶ 0) 0

/-- The trivial right triangle `(0, X, X, 0, 𝟙 X, 0)` attached to `X : C`. -/
@[simps!, implicit_reducible]
def trivial (S : C ⥤ C) (X : C) : RightTriangle C S := mk (0 : (0 : C) ⟶ X) (𝟙 X) 0

/-- The category of right triangles is inhabited by `contractible S 0`. -/
instance instInhabited (S : C ⥤ C) : Inhabited (RightTriangle C S) := ⟨contractible S 0⟩

end Contractible

section Rotate

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Forward rotation sends `(X, Y, Z, f, g, h)` to `(Y, Z, S.obj X, g, h, -S.map f)`. -/
@[simps!, implicit_reducible]
def rotate {S : C ⥤ C} (T : RightTriangle C S) : RightTriangle C S :=
  mk T.mor₂ T.mor₃ (-S.map T.mor₁)

variable (C) in
/-- Forward rotation as an endofunctor `RightTriangle C S ⥤ RightTriangle C S`. -/
@[simps!]
def rotateFunctor (S : C ⥤ C) : RightTriangle C S ⥤ RightTriangle C S where
  obj T := T.rotate
  map φ :=
    { hom₁ := φ.hom₂, hom₂ := φ.hom₃, hom₃ := S.map φ.hom₁
      comm₁ := φ.comm₂, comm₂ := φ.comm₃
      comm₃ := by
        change (-S.map _) ≫ S.map φ.hom₂ = S.map φ.hom₁ ≫ (-S.map _)
        rw [neg_comp, comp_neg, ← Functor.map_comp, ← Functor.map_comp, φ.comm₁] }
  map_id T := by ext <;> simp
  map_comp f g := by ext <;> simp

end Rotate

end RightTriangle

/-! ### Octahedral diagrams and right triangulated categories -/

namespace RightTriangulated

/-- An octahedral diagram datum for `u₁₂ ≫ u₂₃ = u₁₃` and three right triangles in `dist`. -/
structure Octahedron {C : Type u} [Category.{v} C] {S : C ⥤ C}
    (dist : Set (RightTriangle C S))
    {X₁ X₂ X₃ Z₁₂ Z₂₃ Z₁₃ : C}
    {u₁₂ : X₁ ⟶ X₂} {u₂₃ : X₂ ⟶ X₃} {u₁₃ : X₁ ⟶ X₃} (comm : u₁₂ ≫ u₂₃ = u₁₃)
    {v₁₂ : X₂ ⟶ Z₁₂} {w₁₂ : Z₁₂ ⟶ S.obj X₁} (h₁₂ : RightTriangle.mk u₁₂ v₁₂ w₁₂ ∈ dist)
    {v₂₃ : X₃ ⟶ Z₂₃} {w₂₃ : Z₂₃ ⟶ S.obj X₂} (h₂₃ : RightTriangle.mk u₂₃ v₂₃ w₂₃ ∈ dist)
    {v₁₃ : X₃ ⟶ Z₁₃} {w₁₃ : Z₁₃ ⟶ S.obj X₁} (h₁₃ : RightTriangle.mk u₁₃ v₁₃ w₁₃ ∈ dist) where
  /-- The first morphism `Z₁₂ ⟶ Z₁₃` of the octahedral right triangle. -/
  m₁ : Z₁₂ ⟶ Z₁₃
  /-- The second morphism `Z₁₃ ⟶ Z₂₃` of the octahedral right triangle. -/
  m₃ : Z₁₃ ⟶ Z₂₃
  /-- Commutativity `v₁₂ ≫ m₁ = u₂₃ ≫ v₁₃`. -/
  comm₁ : v₁₂ ≫ m₁ = u₂₃ ≫ v₁₃
  /-- Commutativity `m₁ ≫ w₁₃ = w₁₂`. -/
  comm₂ : m₁ ≫ w₁₃ = w₁₂
  /-- Commutativity `v₁₃ ≫ m₃ = v₂₃`. -/
  comm₃ : v₁₃ ≫ m₃ = v₂₃
  /-- Commutativity `w₁₃ ≫ S.map u₁₂ = m₃ ≫ w₂₃`. -/
  comm₄ : w₁₃ ≫ S.map u₁₂ = m₃ ≫ w₂₃
  /-- The induced right triangle `Z₁₂ ⟶ Z₁₃ ⟶ Z₂₃ ⟶ S.obj Z₁₂` belongs to `dist`. -/
  mem : RightTriangle.mk m₁ m₃ (w₂₃ ≫ S.map v₁₂) ∈ dist

attribute [reassoc] Octahedron.comm₁ Octahedron.comm₂ Octahedron.comm₃ Octahedron.comm₄

/-- The induced right triangle `Z₁₂ ⟶ Z₁₃ ⟶ Z₂₃ ⟶ S.obj Z₁₂` of an octahedron. -/
@[simps!]
def Octahedron.rightTriangle {C : Type u} [Category.{v} C] {S : C ⥤ C}
    {dist : Set (RightTriangle C S)} {X₁ X₂ X₃ Z₁₂ Z₂₃ Z₁₃ : C}
    {u₁₂ : X₁ ⟶ X₂} {u₂₃ : X₂ ⟶ X₃} {u₁₃ : X₁ ⟶ X₃} {comm : u₁₂ ≫ u₂₃ = u₁₃}
    {v₁₂ : X₂ ⟶ Z₁₂} {w₁₂ : Z₁₂ ⟶ S.obj X₁} {h₁₂ : RightTriangle.mk u₁₂ v₁₂ w₁₂ ∈ dist}
    {v₂₃ : X₃ ⟶ Z₂₃} {w₂₃ : Z₂₃ ⟶ S.obj X₂} {h₂₃ : RightTriangle.mk u₂₃ v₂₃ w₂₃ ∈ dist}
    {v₁₃ : X₃ ⟶ Z₁₃} {w₁₃ : Z₁₃ ⟶ S.obj X₁} {h₁₃ : RightTriangle.mk u₁₃ v₁₃ w₁₃ ∈ dist}
    (o : Octahedron dist comm h₁₂ h₂₃ h₁₃) : RightTriangle C S :=
  RightTriangle.mk o.m₁ o.m₃ (w₂₃ ≫ S.map v₁₂)

end RightTriangulated

/-- A right triangulated category structure on a preadditive category `C` with a zero object and
an additive endofunctor `S : C ⥤ C` (Beligiannis–Marmaridis 1994; Assem–Beligiannis–Marmaridis
1998): a class `distinguishedRightTriangles` satisfying axioms (RTR1)–(RTR4). -/
class RightTriangulated (C : Type u) [Category.{v} C] [Preadditive C] [HasZeroObject C]
    (S : C ⥤ C) [S.Additive] where
  /-- The class of distinguished right triangles in `C` relative to `S`. -/
  distinguishedRightTriangles : Set (RightTriangle C S)
  /-- (RTR1a) Closure under isomorphism of right triangles. -/
  isomorphic_distinguished :
    ∀ T₁ ∈ distinguishedRightTriangles, ∀ T₂ : RightTriangle C S,
      (T₂ ≅ T₁) → T₂ ∈ distinguishedRightTriangles
  /-- (RTR1b) Every morphism `f : X ⟶ Y` completes to a distinguished right triangle. -/
  distinguished_cocone_rightTriangle :
    ∀ {X Y : C} (f : X ⟶ Y),
      ∃ (Z : C) (g : Y ⟶ Z) (h : Z ⟶ S.obj X),
        RightTriangle.mk f g h ∈ distinguishedRightTriangles
  /-- (RTR1c) Every trivial right triangle `(0, X, X, 0, 𝟙 X, 0)` is distinguished. -/
  trivial_distinguished :
    ∀ X : C, RightTriangle.trivial S X ∈ distinguishedRightTriangles
  /-- (RTR2) Forward rotation preserves distinguished right triangles. -/
  rotate_distinguished :
    ∀ T : RightTriangle C S,
      T ∈ distinguishedRightTriangles → T.rotate ∈ distinguishedRightTriangles
  /-- (RTR3) Commutative squares on `mor₁` extend to morphisms of right triangles. -/
  complete_distinguished_morphism :
    ∀ (T₁ T₂ : RightTriangle C S),
      T₁ ∈ distinguishedRightTriangles → T₂ ∈ distinguishedRightTriangles →
      ∀ (a : T₁.obj₁ ⟶ T₂.obj₁) (b : T₁.obj₂ ⟶ T₂.obj₂),
        T₁.mor₁ ≫ b = a ≫ T₂.mor₁ →
        ∃ c : T₁.obj₃ ⟶ T₂.obj₃,
          T₁.mor₂ ≫ c = b ≫ T₂.mor₂ ∧ T₁.mor₃ ≫ S.map a = c ≫ T₂.mor₃
  /-- (RTR4) Octahedral axiom for composable morphisms `u₁₂ ≫ u₂₃ = u₁₃`. -/
  octahedron :
    ∀ {X₁ X₂ X₃ Z₁₂ Z₂₃ Z₁₃ : C}
      {u₁₂ : X₁ ⟶ X₂} {u₂₃ : X₂ ⟶ X₃} {u₁₃ : X₁ ⟶ X₃} (comm : u₁₂ ≫ u₂₃ = u₁₃)
      {v₁₂ : X₂ ⟶ Z₁₂} {w₁₂ : Z₁₂ ⟶ S.obj X₁}
      (h₁₂ : RightTriangle.mk u₁₂ v₁₂ w₁₂ ∈ distinguishedRightTriangles)
      {v₂₃ : X₃ ⟶ Z₂₃} {w₂₃ : Z₂₃ ⟶ S.obj X₂}
      (h₂₃ : RightTriangle.mk u₂₃ v₂₃ w₂₃ ∈ distinguishedRightTriangles)
      {v₁₃ : X₃ ⟶ Z₁₃} {w₁₃ : Z₁₃ ⟶ S.obj X₁}
      (h₁₃ : RightTriangle.mk u₁₃ v₁₃ w₁₃ ∈ distinguishedRightTriangles),
      Nonempty (RightTriangulated.Octahedron distinguishedRightTriangles comm h₁₂ h₂₃ h₁₃)

namespace RightTriangulated

section CoreAPI

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  {S : C ⥤ C} [S.Additive] [RightTriangulated C S]

/-- Membership in `distinguishedRightTriangles` is invariant under isomorphism. -/
theorem distinguished_iff_of_iso {T₁ T₂ : RightTriangle C S} (e : T₁ ≅ T₂) :
    T₁ ∈ distinguishedRightTriangles ↔ T₂ ∈ distinguishedRightTriangles :=
  ⟨fun h ↦ isomorphic_distinguished T₁ h T₂ e.symm, fun h ↦ isomorphic_distinguished T₂ h T₁ e⟩

/-- Every contractible right triangle `(X, X, 0, 𝟙 X, 0, 0)` is distinguished (derived from
`(RTR1c)` by forward rotation and isomorphism closure). -/
theorem contractible_distinguished (X : C) :
    RightTriangle.contractible S X ∈ distinguishedRightTriangles := by
  have hrot : (RightTriangle.trivial S X).rotate ∈ distinguishedRightTriangles :=
    rotate_distinguished _ (trivial_distinguished X)
  refine isomorphic_distinguished _ hrot _
    (RightTriangle.isoMk _ _ (Iso.refl X) (Iso.refl X)
      ((isZero_zero C).iso (S.map_isZero (isZero_zero C))) (by simp) (by simp) ?_)
  change (0 : (0 : C) ⟶ S.obj X) ≫ S.map (𝟙 X) = _ ≫ (-S.map (0 : (0 : C) ⟶ X))
  simp

/-- A chosen extension of a commutative square on `mor₁` to a morphism of right triangles. -/
@[simps hom₁ hom₂]
def completeMorphism (T₁ T₂ : RightTriangle C S)
    (hT₁ : T₁ ∈ distinguishedRightTriangles) (hT₂ : T₂ ∈ distinguishedRightTriangles)
    (a : T₁.obj₁ ⟶ T₂.obj₁) (b : T₁.obj₂ ⟶ T₂.obj₂) (comm : T₁.mor₁ ≫ b = a ≫ T₂.mor₁) :
    T₁ ⟶ T₂ :=
  let hc := complete_distinguished_morphism T₁ T₂ hT₁ hT₂ a b comm
  { hom₁ := a, hom₂ := b, hom₃ := hc.choose, comm₁ := comm, comm₂ := hc.choose_spec.1,
    comm₃ := hc.choose_spec.2 }

/-- In any distinguished right triangle `T`, `T.mor₁ ≫ T.mor₂ = 0`. -/
@[reassoc]
theorem comp_mor₁_mor₂_eq_zero {T : RightTriangle C S} (hT : T ∈ distinguishedRightTriangles) :
    T.mor₁ ≫ T.mor₂ = 0 := by
  obtain ⟨c, hc₁, _⟩ := complete_distinguished_morphism (RightTriangle.contractible S T.obj₁) T
    (contractible_distinguished T.obj₁) hT (𝟙 T.obj₁) T.mor₁ rfl
  rw [RightTriangle.contractible_mor₂, zero_comp] at hc₁
  exact hc₁.symm

/-- In any distinguished right triangle `T`, `T.mor₂ ≫ T.mor₃ = 0`. -/
@[reassoc]
theorem comp_mor₂_mor₃_eq_zero {T : RightTriangle C S} (hT : T ∈ distinguishedRightTriangles) :
    T.mor₂ ≫ T.mor₃ = 0 :=
  comp_mor₁_mor₂_eq_zero (rotate_distinguished T hT)

/-- In any distinguished right triangle `T`, `T.mor₃ ≫ S.map T.mor₁ = 0`. -/
@[reassoc]
theorem comp_mor₃_map_mor₁_eq_zero {T : RightTriangle C S}
    (hT : T ∈ distinguishedRightTriangles) :
    T.mor₃ ≫ S.map T.mor₁ = 0 := by
  have h := comp_mor₁_mor₂_eq_zero (rotate_distinguished _ (rotate_distinguished T hT))
  change T.mor₃ ≫ (-S.map T.mor₁) = 0 at h
  rw [comp_neg, neg_eq_zero] at h
  exact h

/-- Contravariant Hom-exactness at `T.obj₂`: for any distinguished right triangle `T`, any
`k : T.obj₂ ⟶ W` with `T.mor₁ ≫ k = 0` factors through `T.mor₂`. -/
theorem exact_hom_of_distinguished
    {T : RightTriangle C S} (hT : T ∈ distinguishedRightTriangles)
    {W : C} (k : T.obj₂ ⟶ W) (hk : T.mor₁ ≫ k = 0) :
    ∃ l : T.obj₃ ⟶ W, T.mor₂ ≫ l = k := by
  obtain ⟨l, hl₁, _⟩ := complete_distinguished_morphism T
    (RightTriangle.trivial S W) hT (trivial_distinguished W) 0 k (by simpa using hk)
  exact ⟨l, by simpa using hl₁⟩

private lemma exact_hom_of_distinguished₃
    {T : RightTriangle C S} (hT : T ∈ distinguishedRightTriangles)
    {W : C} (k : S.obj T.obj₁ ⟶ W) (hk : T.mor₃ ≫ k = 0) :
    ∃ l : S.obj T.obj₂ ⟶ W, S.map T.mor₁ ≫ l = k := by
  obtain ⟨l, hl⟩ := exact_hom_of_distinguished
    (rotate_distinguished _ (rotate_distinguished T hT)) k hk
  exact ⟨-l, by rw [comp_neg, ← neg_comp]; exact hl⟩

/-- Right triangulated five-lemma: if a morphism `φ : T₁ ⟶ T₂` between distinguished right
triangles has isomorphisms `φ.hom₁` and `φ.hom₂`, then `φ.hom₃` is also an isomorphism. -/
theorem isIso_hom₃_of_isIso_hom₁_hom₂
    {T₁ T₂ : RightTriangle C S}
    (hT₁ : T₁ ∈ distinguishedRightTriangles) (hT₂ : T₂ ∈ distinguishedRightTriangles)
    (φ : T₁ ⟶ T₂) (h₁ : IsIso φ.hom₁) (h₂ : IsIso φ.hom₂) :
    IsIso φ.hom₃ := by
  refine isIso_of_coyoneda_map_bijective φ.hom₃ fun W ↦ ⟨?_, ?_⟩
  · intro x₁ x₂ hx
    dsimp only at hx
    suffices hzero : ∀ x : T₂.obj₃ ⟶ W, φ.hom₃ ≫ x = 0 → x = 0 by
      exact sub_eq_zero.mp (hzero (x₁ - x₂) (by rw [comp_sub, hx, sub_self]))
    intro x hx0
    have h2x : T₂.mor₂ ≫ x = 0 := by
      rw [← cancel_epi φ.hom₂, comp_zero, ← φ.comm₂_assoc, hx0, comp_zero]
    obtain ⟨y, hy⟩ := exact_hom_of_distinguished (rotate_distinguished T₂ hT₂) x h2x
    have hy' : T₂.mor₃ ≫ y = x := hy
    have h3y : T₁.mor₃ ≫ (S.map φ.hom₁ ≫ y) = 0 := by rw [φ.comm₃_assoc, hy', hx0]
    obtain ⟨z, hz⟩ := exact_hom_of_distinguished₃ hT₁ (S.map φ.hom₁ ≫ y) h3y
    have hsy : S.map T₂.mor₁ ≫ (inv (S.map φ.hom₂) ≫ z) = y := by
      rw [← cancel_epi (S.map φ.hom₁), ← Category.assoc, ← Functor.map_comp, ← φ.comm₁,
        Functor.map_comp, Category.assoc, IsIso.hom_inv_id_assoc, hz]
    rw [← hy', ← hsy, comp_mor₃_map_mor₁_eq_zero_assoc hT₂, zero_comp]
  · intro a
    have h1a : T₂.mor₁ ≫ (inv φ.hom₂ ≫ T₁.mor₂ ≫ a) = 0 := by
      rw [← cancel_epi φ.hom₁, comp_zero, ← φ.comm₁_assoc, IsIso.hom_inv_id_assoc,
        comp_mor₁_mor₂_eq_zero_assoc hT₁, zero_comp]
    obtain ⟨x₀, hx₀⟩ := exact_hom_of_distinguished hT₂ (inv φ.hom₂ ≫ T₁.mor₂ ≫ a) h1a
    have hdiff : T₁.mor₂ ≫ (a - φ.hom₃ ≫ x₀) = 0 := by
      rw [comp_sub, φ.comm₂_assoc, hx₀, IsIso.hom_inv_id_assoc, sub_self]
    obtain ⟨u, hu⟩ :=
      exact_hom_of_distinguished (rotate_distinguished T₁ hT₁) (a - φ.hom₃ ≫ x₀) hdiff
    have hu' : T₁.mor₃ ≫ u = a - φ.hom₃ ≫ x₀ := hu
    refine ⟨x₀ + T₂.mor₃ ≫ inv (S.map φ.hom₁) ≫ u, ?_⟩
    dsimp only
    rw [comp_add, ← φ.comm₃_assoc, IsIso.hom_inv_id_assoc, hu', add_sub_cancel]

/-- Given distinguished right triangles `T₁`, `T₂` and isomorphisms `e₁`, `e₂` commuting with
`mor₁`, extend `(e₁, e₂)` to an isomorphism `T₁ ≅ T₂`. -/
@[simps! hom_hom₁ hom_hom₂ inv_hom₁ inv_hom₂]
def isoRightTriangleOfIso₁₂
    (T₁ T₂ : RightTriangle C S)
    (hT₁ : T₁ ∈ distinguishedRightTriangles) (hT₂ : T₂ ∈ distinguishedRightTriangles)
    (e₁ : T₁.obj₁ ≅ T₂.obj₁) (e₂ : T₁.obj₂ ≅ T₂.obj₂)
    (comm : T₁.mor₁ ≫ e₂.hom = e₁.hom ≫ T₂.mor₁) : T₁ ≅ T₂ :=
  let φ := completeMorphism T₁ T₂ hT₁ hT₂ e₁.hom e₂.hom comm
  have : IsIso φ.hom₃ :=
    isIso_hom₃_of_isIso_hom₁_hom₂ hT₁ hT₂ φ (inferInstance : IsIso e₁.hom)
      (inferInstance : IsIso e₂.hom)
  RightTriangle.isoMk T₁ T₂ e₁ e₂ (asIso φ.hom₃) comm φ.comm₂ φ.comm₃

/-- Whenever `S` is an equivalence, forward rotation reflects distinguished right triangles. -/
theorem distinguished_of_rotate_distinguished [S.IsEquivalence]
    (T : RightTriangle C S) (hT : T.rotate ∈ distinguishedRightTriangles) :
    T ∈ distinguishedRightTriangles := by
  obtain ⟨Z', g', h', hT'⟩ := distinguished_cocone_rightTriangle (S := S) T.mor₁
  let T' : RightTriangle C S := RightTriangle.mk T.mor₁ g' h'
  have hT₃ : T.rotate.rotate.rotate ∈ distinguishedRightTriangles :=
    rotate_distinguished _ (rotate_distinguished _ hT)
  have hT'₃ : T'.rotate.rotate.rotate ∈ distinguishedRightTriangles :=
    rotate_distinguished _ (rotate_distinguished _ (rotate_distinguished _ hT'))
  let φ := completeMorphism T'.rotate.rotate.rotate T.rotate.rotate.rotate hT'₃ hT₃
    (𝟙 (S.obj T.obj₁)) (𝟙 (S.obj T.obj₂)) (by
      change (-S.map T.mor₁) ≫ 𝟙 (S.obj T.obj₂) = 𝟙 (S.obj T.obj₁) ≫ (-S.map T.mor₁)
      rw [Category.comp_id, Category.id_comp])
  have hφ₃ : IsIso φ.hom₃ :=
    isIso_hom₃_of_isIso_hom₁_hom₂ hT'₃ hT₃ φ
      (inferInstance : IsIso (𝟙 (S.obj T.obj₁))) (inferInstance : IsIso (𝟙 (S.obj T.obj₂)))
  let d : Z' ⟶ T.obj₃ := S.preimage φ.hom₃
  have hd_map : S.map d = φ.hom₃ := S.map_preimage φ.hom₃
  have : IsIso (S.map d) := by rwa [hd_map]
  have : IsIso d := isIso_of_reflects_iso d S
  have hcomm₂ : g' ≫ d = T.mor₂ := by
    apply S.map_injective
    have hc₂ : (-S.map g') ≫ φ.hom₃ = 𝟙 (S.obj T.obj₂) ≫ (-S.map T.mor₂) := φ.comm₂
    rw [neg_comp, Category.id_comp, neg_inj] at hc₂
    rw [Functor.map_comp, hd_map, hc₂]
  have hcomm₃ : d ≫ T.mor₃ = h' := by
    apply S.map_injective
    have hc₃ : (-S.map h') ≫ S.map (𝟙 (S.obj T.obj₁)) = φ.hom₃ ≫ (-S.map T.mor₃) := φ.comm₃
    rw [Functor.map_id, Category.comp_id, comp_neg, neg_inj] at hc₃
    rw [Functor.map_comp, hd_map, hc₃.symm]
  exact isomorphic_distinguished T' hT' T
    (RightTriangle.isoMk T' T (Iso.refl T.obj₁) (Iso.refl T.obj₂) (asIso d)
      (by simp [T']) (by simpa [T'] using hcomm₂) (by simpa [T'] using hcomm₃.symm)).symm

/-- Whenever `S` is an equivalence, a right triangle is distinguished iff its rotation is. -/
theorem rotate_distinguished_iff [S.IsEquivalence] (T : RightTriangle C S) :
    T.rotate ∈ distinguishedRightTriangles ↔ T ∈ distinguishedRightTriangles :=
  ⟨distinguished_of_rotate_distinguished T, rotate_distinguished T⟩

end CoreAPI

/-! ### Equivalence with Mathlib's `Pretriangulated` and `IsTriangulated` -/

section ComparisonFunctors

variable {C : Type u} [Category.{v} C] [HasShift C ℤ] {S : C ⥤ C}

/-- Convert a triangle relative to `shiftFunctor C (1 : ℤ)` to a right triangle relative to `S`,
along `eS : shiftFunctor C (1 : ℤ) ≅ S`. -/
@[simps!, implicit_reducible]
def triangleToRightTriangle (eS : shiftFunctor C (1 : ℤ) ≅ S) :
    Triangle C ⥤ RightTriangle C S where
  obj T := RightTriangle.mk T.mor₁ T.mor₂ (T.mor₃ ≫ eS.hom.app T.obj₁)
  map φ :=
    { hom₁ := φ.hom₁, hom₂ := φ.hom₂, hom₃ := φ.hom₃, comm₁ := φ.comm₁, comm₂ := φ.comm₂
      comm₃ := by dsimp; rw [Category.assoc, ← eS.hom.naturality φ.hom₁, φ.comm₃_assoc] }

/-- Convert a right triangle relative to `S` to a triangle relative to `shiftFunctor C (1 : ℤ)`,
along `eS : shiftFunctor C (1 : ℤ) ≅ S`. -/
@[simps!, implicit_reducible]
def rightTriangleToTriangle (eS : shiftFunctor C (1 : ℤ) ≅ S) :
    RightTriangle C S ⥤ Triangle C where
  obj T := Triangle.mk T.mor₁ T.mor₂ (T.mor₃ ≫ eS.inv.app T.obj₁)
  map φ :=
    { hom₁ := φ.hom₁, hom₂ := φ.hom₂, hom₃ := φ.hom₃, comm₁ := φ.comm₁, comm₂ := φ.comm₂
      comm₃ := by dsimp; rw [Category.assoc, ← eS.inv.naturality φ.hom₁, φ.comm₃_assoc] }

/-- Equivalence `Triangle C ≌ RightTriangle C S` induced by `eS : shiftFunctor C (1 : ℤ) ≅ S`. -/
@[simps!]
def triangleEquivRightTriangle (eS : shiftFunctor C (1 : ℤ) ≅ S) :
    Triangle C ≌ RightTriangle C S where
  functor := triangleToRightTriangle eS
  inverse := rightTriangleToTriangle eS
  unitIso := NatIso.ofComponents
    (fun T ↦ Triangle.isoMk _ _ (Iso.refl T.obj₁) (Iso.refl T.obj₂) (Iso.refl T.obj₃)
      (by simp) (by simp) (by simp))
    (fun _ ↦ by ext <;> simp)
  counitIso := NatIso.ofComponents
    (fun T ↦ RightTriangle.isoMk _ _ (Iso.refl T.obj₁) (Iso.refl T.obj₂) (Iso.refl T.obj₃)
      (by simp) (by simp) (by simp))
    (fun _ ↦ by ext <;> simp)
  functor_unitIso_comp _ := by ext <;> simp

/-- `triangleToRightTriangle eS` commutes with forward rotation up to natural isomorphism. -/
@[simps!]
def triangleToRightTriangleRotateIso [Preadditive C] (eS : shiftFunctor C (1 : ℤ) ≅ S) :
    Pretriangulated.rotate C ⋙ triangleToRightTriangle eS ≅
      triangleToRightTriangle eS ⋙ RightTriangle.rotateFunctor C S :=
  NatIso.ofComponents
    (fun T ↦ RightTriangle.isoMk
      ((Pretriangulated.rotate C ⋙ triangleToRightTriangle eS).obj T)
      ((triangleToRightTriangle eS ⋙ RightTriangle.rotateFunctor C S).obj T)
      (Iso.refl T.obj₂) (Iso.refl T.obj₃) (eS.app T.obj₁)
      (by change T.mor₂ ≫ 𝟙 T.obj₃ = 𝟙 T.obj₂ ≫ T.mor₂; simp)
      (by change T.mor₃ ≫ eS.hom.app T.obj₁ = 𝟙 T.obj₃ ≫ T.mor₃ ≫ eS.hom.app T.obj₁; simp)
      (by
        change ((-T.mor₁⟦(1 : ℤ)⟧') ≫ eS.hom.app T.obj₂) ≫ S.map (𝟙 T.obj₂) =
          eS.hom.app T.obj₁ ≫ (-S.map T.mor₁)
        rw [Functor.map_id, Category.comp_id, neg_comp, comp_neg, eS.hom.naturality]))
    (fun φ ↦ by
      ext
      · change φ.hom₂ ≫ 𝟙 _ = 𝟙 _ ≫ φ.hom₂; simp
      · change φ.hom₃ ≫ 𝟙 _ = 𝟙 _ ≫ φ.hom₃; simp
      · change φ.hom₁⟦(1 : ℤ)⟧' ≫ eS.hom.app _ = eS.hom.app _ ≫ S.map φ.hom₁
        exact eS.hom.naturality φ.hom₁)

/-- `triangleToRightTriangle eS` sends contractible triangles to contractible right triangles. -/
@[simps!]
def triangleToRightTriangleContractibleIso [HasZeroObject C] [HasZeroMorphisms C]
    (eS : shiftFunctor C (1 : ℤ) ≅ S) (X : C) :
    (triangleToRightTriangle eS).obj (contractibleTriangle X) ≅ RightTriangle.contractible S X :=
  RightTriangle.isoMk _ _ (Iso.refl X) (Iso.refl X) (Iso.refl 0)
    (by change 𝟙 X ≫ 𝟙 X = 𝟙 X ≫ 𝟙 X; rfl)
    (by change (0 : X ⟶ 0) ≫ 𝟙 0 = 𝟙 X ≫ (0 : X ⟶ 0); simp)
    (by change ((0 : (0 : C) ⟶ X⟦(1 : ℤ)⟧) ≫ eS.hom.app X) ≫ S.map (𝟙 X) = 𝟙 0 ≫ 0; simp)

end ComparisonFunctors

section TriangulatedEquivalence

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]

/-- Every triangulated category `C` carries a canonical right triangulated structure with
suspension `shiftFunctor C (1 : ℤ)`. -/
@[instance_reducible]
def rightTriangulatedOfTriangulated [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] [IsTriangulated C] :
    RightTriangulated C (shiftFunctor C (1 : ℤ)) where
  distinguishedRightTriangles := { T | Triangle.mk T.mor₁ T.mor₂ T.mor₃ ∈ distTriang C }
  isomorphic_distinguished T₁ hT₁ T₂ e :=
    Pretriangulated.isomorphic_distinguished _ hT₁ _
      (Triangle.isoMk _ _ ((RightTriangle.π₁ C _).mapIso e) ((RightTriangle.π₂ C _).mapIso e)
        ((RightTriangle.π₃ C _).mapIso e) e.hom.comm₁ e.hom.comm₂ e.hom.comm₃)
  distinguished_cocone_rightTriangle f := Pretriangulated.distinguished_cocone_triangle f
  trivial_distinguished X := Pretriangulated.contractible_distinguished₁ X
  rotate_distinguished T hT := Pretriangulated.rot_of_distTriang _ hT
  complete_distinguished_morphism T₁ T₂ hT₁ hT₂ a b comm :=
    Pretriangulated.complete_distinguished_triangle_morphism _ _ hT₁ hT₂ a b comm
  octahedron := fun {_ _ _ _ _ _ _ _ _} comm {_ _} h₁₂ {_ _} h₂₃ {_ _} h₁₃ ↦ by
    obtain ⟨o⟩ := IsTriangulated.octahedron_axiom comm h₁₂ h₂₃ h₁₃
    exact ⟨⟨o.m₁, o.m₃, o.comm₁, o.comm₂, o.comm₃, o.comm₄, o.mem⟩⟩

/-- Characterization of distinguished right triangles in `rightTriangulatedOfTriangulated`. -/
@[simp]
theorem mem_distinguishedRightTriangles_ofTriangulated_iff [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
    (T : RightTriangle C (shiftFunctor C (1 : ℤ))) :
    T ∈ (rightTriangulatedOfTriangulated (C := C)).distinguishedRightTriangles ↔
      Triangle.mk T.mor₁ T.mor₂ T.mor₃ ∈ distTriang C :=
  Iff.rfl

/-- A right triangulated category `(C, S)` equipped with an additive `ℤ`-shift and
`eS : shiftFunctor C (1 : ℤ) ≅ S` is pretriangulated. -/
@[instance_reducible]
def pretriangulatedOfRightTriangulated {S : C ⥤ C} [S.Additive] [RightTriangulated C S]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    (eS : shiftFunctor C (1 : ℤ) ≅ S) :
    Pretriangulated C where
  distinguishedTriangles :=
    { T | (triangleToRightTriangle eS).obj T ∈ distinguishedRightTriangles }
  isomorphic_distinguished T₁ hT₁ T₂ e :=
    isomorphic_distinguished _ hT₁ _ ((triangleToRightTriangle eS).mapIso e)
  contractible_distinguished X :=
    isomorphic_distinguished _ (contractible_distinguished X) _
      (triangleToRightTriangleContractibleIso eS X)
  distinguished_cocone_triangle f := by
    obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_rightTriangle (S := S) f
    refine ⟨Z, g, h ≫ eS.inv.app _, isomorphic_distinguished _ hT _
      (RightTriangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp) ?_)⟩
    simp
  rotate_distinguished_triangle T := by
    have : S.IsEquivalence := Functor.isEquivalence_of_iso eS
    change (triangleToRightTriangle eS).obj T ∈ distinguishedRightTriangles ↔
      (Pretriangulated.rotate C ⋙ triangleToRightTriangle eS).obj T ∈
        distinguishedRightTriangles
    rw [distinguished_iff_of_iso ((triangleToRightTriangleRotateIso eS).app T)]
    change (triangleToRightTriangle eS).obj T ∈ distinguishedRightTriangles ↔
      ((triangleToRightTriangle eS).obj T).rotate ∈ distinguishedRightTriangles
    exact (rotate_distinguished_iff ((triangleToRightTriangle eS).obj T)).symm
  complete_distinguished_triangle_morphism T₁ T₂ hT₁ hT₂ a b comm := by
    obtain ⟨c, hc₂, hc₃⟩ := complete_distinguished_morphism
      ((triangleToRightTriangle eS).obj T₁) ((triangleToRightTriangle eS).obj T₂) hT₁ hT₂ a b comm
    dsimp only [triangleToRightTriangle_obj_mor₃] at hc₃
    refine ⟨c, hc₂, ?_⟩
    rw [← cancel_mono (eS.hom.app T₂.obj₁), Category.assoc, eS.hom.naturality a,
      ← Category.assoc, hc₃, Category.assoc]

/-- Characterization of distinguished triangles in `pretriangulatedOfRightTriangulated`. -/
@[simp]
theorem mem_distTriang_ofRightTriangulated_iff {S : C ⥤ C} [S.Additive] [RightTriangulated C S]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    (eS : shiftFunctor C (1 : ℤ) ≅ S) (T : Triangle C) :
    T ∈ (pretriangulatedOfRightTriangulated eS).distinguishedTriangles ↔
      (triangleToRightTriangle eS).obj T ∈ distinguishedRightTriangles :=
  Iff.rfl

/-- `pretriangulatedOfRightTriangulated eS` satisfies the octahedral axiom and is triangulated. -/
theorem isTriangulated_of_rightTriangulated {S : C ⥤ C} [S.Additive] [RightTriangulated C S]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    (eS : shiftFunctor C (1 : ℤ) ≅ S) :
    let := pretriangulatedOfRightTriangulated eS
    IsTriangulated C := by
  let := pretriangulatedOfRightTriangulated eS
  refine ⟨fun {X₁ X₂ X₃ Z₁₂ Z₂₃ Z₁₃ u₁₂ u₂₃ u₁₃} comm
      {v₁₂ w₁₂} h₁₂ {v₂₃ w₂₃} h₂₃ {v₁₃ w₁₃} h₁₃ ↦ ?_⟩
  have h₁₂' : RightTriangle.mk u₁₂ v₁₂ (w₁₂ ≫ eS.hom.app X₁) ∈ distinguishedRightTriangles := h₁₂
  have h₂₃' : RightTriangle.mk u₂₃ v₂₃ (w₂₃ ≫ eS.hom.app X₂) ∈ distinguishedRightTriangles := h₂₃
  have h₁₃' : RightTriangle.mk u₁₃ v₁₃ (w₁₃ ≫ eS.hom.app X₁) ∈ distinguishedRightTriangles := h₁₃
  obtain ⟨o⟩ := octahedron (S := S) comm h₁₂' h₂₃' h₁₃'
  refine ⟨⟨o.m₁, o.m₃, o.comm₁, ?_, o.comm₃, ?_, ?_⟩⟩
  · rw [← cancel_mono (eS.hom.app X₁), Category.assoc, o.comm₂]
  · rw [← cancel_mono (eS.hom.app X₂), Category.assoc, eS.hom.naturality u₁₂,
      ← Category.assoc, o.comm₄, Category.assoc]
  · change RightTriangle.mk o.m₁ o.m₃ ((w₂₃ ≫ v₁₂⟦(1 : ℤ)⟧') ≫ eS.hom.app Z₁₂) ∈
      distinguishedRightTriangles
    rw [Category.assoc, eS.hom.naturality v₁₂, ← Category.assoc]
    exact o.mem

/-- A right triangulated category `(C, S)` whose suspension is isomorphic to an additive
autoequivalence `e : C ≌ C` is pretriangulated with respect to `e.hasShift`. -/
@[instance_reducible]
def pretriangulatedOfRightTriangulatedEquiv {S : C ⥤ C} [S.Additive] [RightTriangulated C S]
    (e : C ≌ C) [e.functor.Additive] (eS : e.functor ≅ S) :
    let := e.hasShift
    let := e.shiftFunctor_additive
    Pretriangulated C :=
  let := e.hasShift
  let := e.shiftFunctor_additive
  pretriangulatedOfRightTriangulated (e.shiftFunctorOneIso ≪≫ eS)

/-- Characterization of distinguished triangles in `pretriangulatedOfRightTriangulatedEquiv`. -/
theorem mem_distTriang_ofRightTriangulatedEquiv_iff {S : C ⥤ C} [S.Additive]
    [RightTriangulated C S] (e : C ≌ C) [e.functor.Additive] (eS : e.functor ≅ S) :
    let := e.hasShift
    let := e.shiftFunctor_additive
    ∀ T : Triangle C,
      T ∈ (pretriangulatedOfRightTriangulatedEquiv e eS).distinguishedTriangles ↔
        (triangleToRightTriangle (e.shiftFunctorOneIso ≪≫ eS)).obj T ∈
          distinguishedRightTriangles :=
  fun _ ↦ Iff.rfl

/-- A right triangulated category `(C, S)` whose suspension is isomorphic to an additive
autoequivalence `e : C ≌ C` is triangulated with respect to `e.hasShift`. -/
theorem isTriangulated_of_rightTriangulatedEquiv {S : C ⥤ C} [S.Additive] [RightTriangulated C S]
    (e : C ≌ C) [e.functor.Additive] (eS : e.functor ≅ S) :
    let := e.hasShift
    let := e.shiftFunctor_additive
    let := pretriangulatedOfRightTriangulatedEquiv e eS
    IsTriangulated C :=
  let := e.hasShift
  let := e.shiftFunctor_additive
  isTriangulated_of_rightTriangulated (e.shiftFunctorOneIso ≪≫ eS)

end TriangulatedEquivalence

/-! ### Cokernel right triangulated categories -/

section CokernelRightTriangulated

variable (C : Type u) [Category.{v} C] [HasZeroObject C]

/-- The constant zero endofunctor `C ⥤ C` sending every object to `0`. -/
@[simps!]
def zeroFunctor : C ⥤ C := (Functor.const C).obj 0

/-- The zero endofunctor on a preadditive category with a zero object is additive. -/
instance instAdditiveZeroFunctor [Preadditive C] : (zeroFunctor C).Additive where
  map_add := (isZero_zero C).eq_of_src _ _

variable {C}

/-- If `C` contains a non-zero object, `zeroFunctor C` is not an equivalence. -/
theorem not_isEquivalence_zeroFunctor_of_not_isZero {X : C} (hX : ¬ IsZero X) :
    ¬ (zeroFunctor C).IsEquivalence := fun _ ↦
  hX ((isZero_zero C).of_iso ((zeroFunctor C).objObjPreimageIso X).symm)

variable (C)

/-- Right triangles relative to `zeroFunctor C` whose second morphism is a cokernel of the
first. -/
def cokernelDistinguishedRightTriangles [HasZeroMorphisms C] :
    Set (RightTriangle C (zeroFunctor C)) :=
  { T | ∃ h : T.mor₁ ≫ T.mor₂ = 0, Nonempty (IsColimit (CokernelCofork.ofπ T.mor₂ h)) }

variable {C}

@[simp, grind =]
theorem mem_cokernelDistinguishedRightTriangles_iff [HasZeroMorphisms C]
    (T : RightTriangle C (zeroFunctor C)) :
    T ∈ cokernelDistinguishedRightTriangles C ↔
      ∃ h : T.mor₁ ≫ T.mor₂ = 0, Nonempty (IsColimit (CokernelCofork.ofπ T.mor₂ h)) :=
  Iff.rfl

/-- Any preadditive category with a zero object and cokernels is right triangulated with
suspension `zeroFunctor C` and distinguished right triangles the cokernel sequences. -/
@[instance_reducible]
def rightTriangulatedOfCokernels [Preadditive C] [HasCokernels C] :
    RightTriangulated C (zeroFunctor C) where
  distinguishedRightTriangles := cokernelDistinguishedRightTriangles C
  isomorphic_distinguished T₁ hT₁ T₂ e := by
    rcases hT₁ with ⟨hcomp₁, ⟨hc₁⟩⟩
    have hcomp₂ : T₂.mor₁ ≫ T₂.mor₂ = 0 := by
      rw [← cancel_mono e.hom.hom₃, zero_comp, Category.assoc, e.hom.comm₂,
        e.hom.comm₁_assoc, hcomp₁, comp_zero]
    have hpull : ∀ {Z' : C} (k : T₂.obj₂ ⟶ Z'), T₂.mor₁ ≫ k = 0 →
        T₁.mor₁ ≫ e.inv.hom₂ ≫ k = 0 := fun k hk ↦ by
      rw [← cancel_epi e.hom.hom₁, comp_zero, ← e.hom.comm₁_assoc,
        RightTriangle.hom_inv_id_hom₂_assoc, hk]
    refine ⟨hcomp₂, ⟨CokernelCofork.IsColimit.ofπ T₂.mor₂ hcomp₂
      (fun {Z'} k hk ↦ e.hom.hom₃ ≫ hc₁.desc (CokernelCofork.ofπ (e.inv.hom₂ ≫ k) (hpull k hk)))
      (fun {Z'} k hk ↦ by
        rw [e.hom.comm₂_assoc,
          show T₁.mor₂ ≫ hc₁.desc (CokernelCofork.ofπ (e.inv.hom₂ ≫ k) (hpull k hk)) =
            e.inv.hom₂ ≫ k from hc₁.fac _ WalkingParallelPair.one,
          RightTriangle.hom_inv_id_hom₂_assoc])
      (fun {Z'} k hk m hm ↦ by
        rw [← cancel_epi e.inv.hom₃, RightTriangle.inv_hom_id_hom₃_assoc]
        apply Cofork.IsColimit.hom_ext hc₁
        rw [show (CokernelCofork.ofπ T₁.mor₂ hcomp₁).π ≫
            hc₁.desc (CokernelCofork.ofπ (e.inv.hom₂ ≫ k) (hpull k hk)) =
            e.inv.hom₂ ≫ k from hc₁.fac _ WalkingParallelPair.one]
        simp only [CokernelCofork.π_ofπ]; rw [e.inv.comm₂_assoc, hm])⟩⟩
  distinguished_cocone_rightTriangle f :=
    ⟨cokernel f, cokernel.π f, 0, cokernel.condition f, ⟨cokernelIsCokernel f⟩⟩
  trivial_distinguished X :=
    ⟨zero_comp, ⟨CokernelCofork.IsColimit.ofId (0 : (0 : C) ⟶ X) rfl⟩⟩
  rotate_distinguished T hT := by
    rcases hT with ⟨_, ⟨hc⟩⟩
    exact ⟨(isZero_zero C).eq_of_tgt _ _, ⟨CokernelCofork.IsColimit.ofEpiOfIsZero
      (CokernelCofork.ofπ T.mor₃ ((isZero_zero C).eq_of_tgt _ _))
      (Cofork.IsColimit.epi hc) (isZero_zero C)⟩⟩
  complete_distinguished_morphism T₁ T₂ hT₁ hT₂ a b comm := by
    rcases hT₁ with ⟨_, ⟨hc₁⟩⟩; rcases hT₂ with ⟨hcomp₂, ⟨_⟩⟩
    refine ⟨hc₁.desc (CokernelCofork.ofπ (b ≫ T₂.mor₂) (by
      rw [← Category.assoc, comm, Category.assoc, hcomp₂, comp_zero])),
      hc₁.fac _ WalkingParallelPair.one, (isZero_zero C).eq_of_tgt _ _⟩
  octahedron := fun {X₁ X₂ X₃ Z₁₂ Z₂₃ Z₁₃ u₁₂ u₂₃ u₁₃} comm
      {v₁₂ w₁₂} h₁₂ {v₂₃ w₂₃} h₂₃ {v₁₃ w₁₃} h₁₃ ↦ by
    rcases h₁₂ with ⟨hcomp₁₂, ⟨hc₁₂⟩⟩
    rcases h₂₃ with ⟨hcomp₂₃, ⟨hc₂₃⟩⟩
    rcases h₁₃ with ⟨hcomp₁₃, ⟨hc₁₃⟩⟩
    have hcomp₁₂' : u₁₂ ≫ v₁₂ = 0 := hcomp₁₂
    have hcomp₂₃' : u₂₃ ≫ v₂₃ = 0 := hcomp₂₃
    have hcomp₁₃' : u₁₃ ≫ v₁₃ = 0 := hcomp₁₃
    have hc₁₂' : IsColimit (CokernelCofork.ofπ v₁₂ hcomp₁₂') := hc₁₂
    have hc₂₃' : IsColimit (CokernelCofork.ofπ v₂₃ hcomp₂₃') := hc₂₃
    have hc₁₃' : IsColimit (CokernelCofork.ofπ v₁₃ hcomp₁₃') := hc₁₃
    have : Epi v₁₂ := Cofork.IsColimit.epi hc₁₂'
    have : Epi v₂₃ := Cofork.IsColimit.epi hc₂₃'
    have : Epi v₁₃ := Cofork.IsColimit.epi hc₁₃'
    have h1 : u₁₂ ≫ u₂₃ ≫ v₁₃ = 0 := by rw [← Category.assoc, comm, hcomp₁₃']
    let m₁ : Z₁₂ ⟶ Z₁₃ := hc₁₂'.desc (CokernelCofork.ofπ (u₂₃ ≫ v₁₃) h1)
    have hm₁ : v₁₂ ≫ m₁ = u₂₃ ≫ v₁₃ := hc₁₂'.fac _ WalkingParallelPair.one
    have h3 : u₁₃ ≫ v₂₃ = 0 := by rw [← comm, Category.assoc, hcomp₂₃', comp_zero]
    let m₃ : Z₁₃ ⟶ Z₂₃ := hc₁₃'.desc (CokernelCofork.ofπ v₂₃ h3)
    have hm₃ : v₁₃ ≫ m₃ = v₂₃ := hc₁₃'.fac _ WalkingParallelPair.one
    have hm₁₃ : m₁ ≫ m₃ = 0 := by
      rw [← cancel_epi v₁₂, comp_zero, ← Category.assoc, hm₁, Category.assoc, hm₃, hcomp₂₃']
    have hdesc : ∀ {W : C} (k : Z₁₃ ⟶ W), m₁ ≫ k = 0 → u₂₃ ≫ v₁₃ ≫ k = 0 := fun k hk ↦ by
      rw [← Category.assoc, ← hm₁, Category.assoc, hk, comp_zero]
    refine ⟨⟨m₁, m₃, hm₁, (isZero_zero C).eq_of_tgt _ _, hm₃, (isZero_zero C).eq_of_tgt _ _,
      hm₁₃, ⟨CokernelCofork.IsColimit.ofπ m₃ hm₁₃
        (fun {W} k hk ↦ hc₂₃'.desc (CokernelCofork.ofπ (v₁₃ ≫ k) (hdesc k hk)))
        (fun {W} k hk ↦ by
          rw [← cancel_epi v₁₃, ← Category.assoc, hm₃]
          exact hc₂₃'.fac _ WalkingParallelPair.one)
        (fun {W} k hk l hl ↦ by
          apply Cofork.IsColimit.hom_ext hc₂₃'
          rw [show (CokernelCofork.ofπ v₂₃ hcomp₂₃').π ≫
              hc₂₃'.desc (CokernelCofork.ofπ (v₁₃ ≫ k) (hdesc k hk)) = v₁₃ ≫ k from
            hc₂₃'.fac _ WalkingParallelPair.one]
          change v₂₃ ≫ l = v₁₃ ≫ k
          calc v₂₃ ≫ l = (v₁₃ ≫ m₃) ≫ l := by rw [hm₃]
            _ = v₁₃ ≫ m₃ ≫ l := Category.assoc _ _ _
            _ = v₁₃ ≫ k := by rw [hl])⟩⟩⟩

/-- In `rightTriangulatedOfCokernels C`, `0 ⟶ W ⟶ W ⟶ 0` is distinguished for every `W : C`. -/
theorem zero_id_distinguished_ofCokernels [Preadditive C] [HasCokernels C] (W : C) :
    RightTriangle.mk (S := zeroFunctor C) (0 : (0 : C) ⟶ W) (𝟙 W) 0 ∈
      (rightTriangulatedOfCokernels (C := C)).distinguishedRightTriangles :=
  ⟨zero_comp, ⟨CokernelCofork.IsColimit.ofId (0 : (0 : C) ⟶ W) rfl⟩⟩

end CokernelRightTriangulated

end RightTriangulated

end CategoryTheory

end

end

public section

noncomputable section

namespace CategoryTheory.RightTriangulated

open CategoryTheory Limits Preadditive Pretriangulated ZeroObject

/-! ### Concrete `[Nontrivial]` witnesses -/

private lemma not_isZero_rat_moduleCat : ¬ IsZero (ModuleCat.of ℚ ℚ) := fun h ↦
  not_subsingleton ℚ (ModuleCat.isZero_of_iff_subsingleton.mp h)

/-- `ModuleCat.{0} ℚ` with `zeroFunctor` and cokernel sequences is right triangulated. -/
@[instance_reducible]
def rightTriangulatedModuleCatRat :
    RightTriangulated (ModuleCat.{0} ℚ) (zeroFunctor (ModuleCat.{0} ℚ)) :=
  rightTriangulatedOfCokernels

/-- `zeroFunctor (ModuleCat.{0} ℚ)` is not an equivalence, separating right triangulated from
triangulated categories. -/
theorem not_isEquivalence_zeroFunctor_moduleCat_rat :
    ¬ (zeroFunctor (ModuleCat.{0} ℚ)).IsEquivalence :=
  not_isEquivalence_zeroFunctor_of_not_isZero not_isZero_rat_moduleCat

/-- Non-vacuity and separation witness on `ModuleCat.{0} ℚ`: nontriviality, non-equivalence of
`zeroFunctor`, and a non-zero distinguished cokernel right triangle `0 ⟶ ℚ ⟶ ℚ ⟶ 0`. -/
theorem nontrivial_moduleCat_rat_witness :
    Nontrivial (ModuleCat.{0} ℚ) ∧
      ¬ (zeroFunctor (ModuleCat.{0} ℚ)).IsEquivalence ∧
      RightTriangle.mk (S := zeroFunctor (ModuleCat.{0} ℚ))
        (0 : (0 : ModuleCat.{0} ℚ) ⟶ ModuleCat.of ℚ ℚ) (𝟙 (ModuleCat.of ℚ ℚ)) 0 ∈
        rightTriangulatedModuleCatRat.distinguishedRightTriangles :=
  ⟨⟨ModuleCat.of ℚ ℚ, 0, fun hEq ↦ not_isZero_rat_moduleCat (hEq ▸ isZero_zero _)⟩,
    not_isEquivalence_zeroFunctor_moduleCat_rat,
    zero_id_distinguished_ofCokernels (ModuleCat.of ℚ ℚ)⟩

/-- `HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)` carries a canonical right triangulated
structure induced from its triangulated structure. -/
@[instance_reducible]
def rightTriangulatedHomotopyCategoryRat :
    RightTriangulated (HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ))
      (shiftFunctor (HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)) (1 : ℤ)) :=
  rightTriangulatedOfTriangulated

/-- Non-vacuity witness on `HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)`: nontriviality,
equivalence of `shiftFunctor _ (1 : ℤ)`, and the induced autoequivalence triangulation. -/
theorem nontrivial_homotopyCategory_rat_witness :
    let H := HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)
    let S := shiftFunctor H (1 : ℤ)
    let e : H ≌ H := shiftEquiv H (1 : ℤ)
    have : e.functor.Additive := inferInstanceAs S.Additive
    let := rightTriangulatedHomotopyCategoryRat
    let := e.hasShift
    let := e.shiftFunctor_additive
    let := pretriangulatedOfRightTriangulatedEquiv (S := S) e (Iso.refl S)
    Nontrivial H ∧ S.IsEquivalence ∧ IsTriangulated H := by
  let H := HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)
  let S := shiftFunctor H (1 : ℤ)
  let e : H ≌ H := shiftEquiv H (1 : ℤ)
  have : e.functor.Additive := inferInstanceAs S.Additive
  let := rightTriangulatedHomotopyCategoryRat
  refine ⟨?_, inferInstance, isTriangulated_of_rightTriangulatedEquiv (S := S) e (Iso.refl S)⟩
  refine ⟨(HomotopyCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ), 0,
    fun hEq ↦ not_isZero_rat_moduleCat ?_⟩
  have h0 : IsZero ((HomotopyCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)) :=
    hEq ▸ isZero_zero _
  rw [← HomotopyCategory.quotient_obj_singleFunctors_obj,
    HomotopyCategory.isZero_quotient_obj_iff] at h0
  obtain ⟨hH⟩ := h0
  have hcomm := hH.comm 0
  simp only [HomologicalComplex.id_f, dNext, AddMonoidHom.mk'_apply,
    CochainComplex.singleFunctor_obj_d, zero_comp, prevD, comp_zero, add_zero,
    HomologicalComplex.zero_f_apply] at hcomm
  exact ((IsZero.iff_id_eq_zero _).mpr hcomm).of_iso
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of ℚ ℚ)).symm

end CategoryTheory.RightTriangulated

end

end
