module

public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Normalized 4-Cocycles, Linear 3-Group of Autoequivalences, and Anomalous Actions

This module formalizes normalized 4-cocycles `NormalizedFourCocycle G k`, the `kˣ`-linear
3-group of linear monoidal autoequivalences of a `k`-linear monoidal category `C`
(`LinearMonoidalAutoequiv`, `LinearPseudonaturalIso`, `InvertibleModification`), and
`π`-anomalous group actions `AnomalousAction k Q C π`.

## Main declarations

* `CategoryTheory.MonoidalCategory.NormalizedFourCocycle`: normalized 4-cocycles
  `π : G → G → G → G → kˣ`, constructor `ofMid`, `trivial`, `CommGroup` structure, pullback
  `comap`, coboundary `coboundary`, and a nontrivial `ℤˣ` witness.
* `CategoryTheory.MonoidalCategory.LinearMonoidalAutoequiv`: 1-morphisms of the linear
  3-group of autoequivalences (`id`, `comp`, `inv`).
* `CategoryTheory.MonoidalCategory.LinearPseudonaturalIso`: 2-morphisms equipped with weak tensor
  inverses (`id`, `vcomp`, `whiskerLeft`, `whiskerRight`, `tensor`, `tensorAlt`,
  `ofMonoidalNatIso`, `reassocSource`, `castSource`, `castTarget`, `leftUnitorAuto`,
  `rightUnitorAuto`).
* `CategoryTheory.MonoidalCategory.InvertibleModification`: 3-morphisms with `kˣ`-action
  intertwining composition (`id`, `vcomp`, `symm`, `SMul kˣ`, `MulAction kˣ`, `whiskerLeft`,
  `whiskerRight`, `hcomp`, `tensor`, `interchange`, `associator`), forming a `kˣ`-torsor
  (`existsUnique_smul_eq`, `torsorOfUnitEndBijective`) whenever `End (𝟙_ C) ≅ k`.
* `CategoryTheory.MonoidalCategory.AnomalousAction`: `π`-anomalous `Q`-actions on `C` via
  1-, 2-, and 3-cells (`act`, `unit`, `comp`, `assoc`, `leftUnitor`, `rightUnitor`) satisfying
  the Stasheff pentagonator equation up to `π` and the middle, left, and right triangle coherence
  equations (`triangle`, `leftTriangle`, `rightTriangle`), together with `trivial` and
  `twistAssoc`.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory

universe w v u u' uQ

namespace CategoryTheory.MonoidalCategory

/-! ### 1. Normalized 4-Cocycles -/

/-- A normalized 4-cocycle on a monoid `G` with values in `kˣ` (with trivial `G`-action). -/
@[ext]
structure NormalizedFourCocycle (G : Type v) [Monoid G] (k : Type u) [CommMonoid k] where
  /-- The underlying 4-cochain `G × G × G × G → kˣ`. -/
  π : G → G → G → G → kˣ
  /-- The 4-cocycle condition `d⁴π = 1`. -/
  cocycle : ∀ g₁ g₂ g₃ g₄ g₅ : G,
    π g₂ g₃ g₄ g₅ * π g₁ (g₂ * g₃) g₄ g₅ * π g₁ g₂ g₃ (g₄ * g₅) =
      π (g₁ * g₂) g₃ g₄ g₅ * π g₁ g₂ (g₃ * g₄) g₅ * π g₁ g₂ g₃ g₄
  /-- Normalization when the first argument is `1`. -/
  one_fst : ∀ g₂ g₃ g₄ : G, π 1 g₂ g₃ g₄ = 1
  /-- Normalization when the second argument is `1`. -/
  one_snd : ∀ g₁ g₃ g₄ : G, π g₁ 1 g₃ g₄ = 1
  /-- Normalization when the third argument is `1`. -/
  one_thd : ∀ g₁ g₂ g₄ : G, π g₁ g₂ 1 g₄ = 1
  /-- Normalization when the fourth argument is `1`. -/
  one_fth : ∀ g₁ g₂ g₃ : G, π g₁ g₂ g₃ 1 = 1

namespace NormalizedFourCocycle

attribute [simp] one_fst one_snd one_thd one_fth

section Basic

variable {G : Type v} [Monoid G] {k : Type u} [CommMonoid k]

/-- Construct a normalized 4-cocycle from the cocycle identity and middle-two normalizations
`one_snd` and `one_thd`; `one_fst` and `one_fth` follow automatically. -/
def ofMid (π : G → G → G → G → kˣ)
    (cocycle : ∀ g₁ g₂ g₃ g₄ g₅ : G,
      π g₂ g₃ g₄ g₅ * π g₁ (g₂ * g₃) g₄ g₅ * π g₁ g₂ g₃ (g₄ * g₅) =
        π (g₁ * g₂) g₃ g₄ g₅ * π g₁ g₂ (g₃ * g₄) g₅ * π g₁ g₂ g₃ g₄)
    (one_snd : ∀ g₁ g₃ g₄ : G, π g₁ 1 g₃ g₄ = 1)
    (one_thd : ∀ g₁ g₂ g₄ : G, π g₁ g₂ 1 g₄ = 1) : NormalizedFourCocycle G k where
  π := π
  cocycle := cocycle
  one_fst g₂ g₃ g₄ := by
    have hc := cocycle 1 1 g₂ g₃ g₄
    simp only [one_mul, mul_one, one_snd] at hc
    exact mul_right_cancel (b := π 1 g₂ g₃ g₄) (by simpa using hc)
  one_snd := one_snd
  one_thd := one_thd
  one_fth g₁ g₂ g₃ := by
    have hc := cocycle g₁ g₂ g₃ 1 1
    simp only [mul_one, one_mul, one_thd] at hc
    exact (mul_left_cancel (a := π g₁ g₂ g₃ 1) (by simpa using hc)).symm

variable (G k) in
/-- The trivial normalized 4-cocycle `π ≡ 1`. -/
def trivial : NormalizedFourCocycle G k where
  π _ _ _ _ := 1
  cocycle _ _ _ _ _ := by simp
  one_fst _ _ _ := rfl
  one_snd _ _ _ := rfl
  one_thd _ _ _ := rfl
  one_fth _ _ _ := rfl

@[simp] theorem trivial_π (g₁ g₂ g₃ g₄ : G) : (trivial G k).π g₁ g₂ g₃ g₄ = 1 := rfl

/-- Pointwise trivial normalized 4-cocycle `1`. -/
instance instOne : One (NormalizedFourCocycle G k) where one := trivial G k

/-- Pointwise product of normalized 4-cocycles. -/
instance instMul : Mul (NormalizedFourCocycle G k) where
  mul π₁ π₂ :=
    { π := fun g₁ g₂ g₃ g₄ ↦ π₁.π g₁ g₂ g₃ g₄ * π₂.π g₁ g₂ g₃ g₄
      cocycle := fun g₁ g₂ g₃ g₄ g₅ ↦ by
        calc
          _ = (π₁.π g₂ g₃ g₄ g₅ * π₁.π g₁ (g₂ * g₃) g₄ g₅ * π₁.π g₁ g₂ g₃ (g₄ * g₅)) *
              (π₂.π g₂ g₃ g₄ g₅ * π₂.π g₁ (g₂ * g₃) g₄ g₅ * π₂.π g₁ g₂ g₃ (g₄ * g₅)) := by ac_rfl
          _ = (π₁.π (g₁ * g₂) g₃ g₄ g₅ * π₁.π g₁ g₂ (g₃ * g₄) g₅ * π₁.π g₁ g₂ g₃ g₄) *
              (π₂.π (g₁ * g₂) g₃ g₄ g₅ * π₂.π g₁ g₂ (g₃ * g₄) g₅ * π₂.π g₁ g₂ g₃ g₄) := by
            rw [π₁.cocycle, π₂.cocycle]
          _ = _ := by ac_rfl
      one_fst := fun _ _ _ ↦ by simp
      one_snd := fun _ _ _ ↦ by simp
      one_thd := fun _ _ _ ↦ by simp
      one_fth := fun _ _ _ ↦ by simp }

/-- Pointwise inverse of a normalized 4-cocycle. -/
instance instInv : Inv (NormalizedFourCocycle G k) where
  inv π₁ :=
    { π := fun g₁ g₂ g₃ g₄ ↦ (π₁.π g₁ g₂ g₃ g₄)⁻¹
      cocycle := fun g₁ g₂ g₃ g₄ g₅ ↦ by
        simpa [mul_inv_rev, mul_assoc, mul_comm, mul_left_comm] using
          congrArg Inv.inv (π₁.cocycle g₁ g₂ g₃ g₄ g₅)
      one_fst := fun _ _ _ ↦ by simp
      one_snd := fun _ _ _ ↦ by simp
      one_thd := fun _ _ _ ↦ by simp
      one_fth := fun _ _ _ ↦ by simp }

/-- Pointwise quotient of normalized 4-cocycles. -/
instance instDiv : Div (NormalizedFourCocycle G k) where div π₁ π₂ := π₁ * π₂⁻¹

/-- Pointwise commutative group structure on normalized 4-cocycles `NormalizedFourCocycle G k`. -/
instance instCommGroup : CommGroup (NormalizedFourCocycle G k) where
  mul_assoc _ _ _ := by ext g₁ g₂ g₃ g₄; exact mul_assoc _ _ _
  one_mul _ := by ext g₁ g₂ g₃ g₄; exact one_mul _
  mul_one _ := by ext g₁ g₂ g₃ g₄; exact mul_one _
  inv_mul_cancel a := by
    ext g₁ g₂ g₃ g₄; exact congrArg Units.val (inv_mul_cancel (a.π g₁ g₂ g₃ g₄))
  mul_comm _ _ := by ext g₁ g₂ g₃ g₄; exact mul_comm _ _
  div_eq_mul_inv _ _ := rfl

@[simp] theorem one_π (g₁ g₂ g₃ g₄ : G) :
    (1 : NormalizedFourCocycle G k).π g₁ g₂ g₃ g₄ = 1 := rfl
@[simp] theorem mul_π (π₁ π₂ : NormalizedFourCocycle G k) (g₁ g₂ g₃ g₄ : G) :
    (π₁ * π₂).π g₁ g₂ g₃ g₄ = π₁.π g₁ g₂ g₃ g₄ * π₂.π g₁ g₂ g₃ g₄ := rfl
@[simp] theorem inv_π (π₁ : NormalizedFourCocycle G k) (g₁ g₂ g₃ g₄ : G) :
    (π₁⁻¹).π g₁ g₂ g₃ g₄ = (π₁.π g₁ g₂ g₃ g₄)⁻¹ := rfl
@[simp] theorem div_π (π₁ π₂ : NormalizedFourCocycle G k) (g₁ g₂ g₃ g₄ : G) :
    (π₁ / π₂).π g₁ g₂ g₃ g₄ = π₁.π g₁ g₂ g₃ g₄ / π₂.π g₁ g₂ g₃ g₄ :=
  (div_eq_mul_inv _ _).symm

/-- `NormalizedFourCocycle.trivial G k` equals the group identity `1`. -/
theorem trivial_eq_one : trivial G k = (1 : NormalizedFourCocycle G k) := rfl

/-- Pullback of a normalized 4-cocycle along a monoid homomorphism `f : H →* G`. -/
def comap {H : Type w} [Monoid H] (f : H →* G) (π₁ : NormalizedFourCocycle G k) :
    NormalizedFourCocycle H k where
  π h₁ h₂ h₃ h₄ := π₁.π (f h₁) (f h₂) (f h₃) (f h₄)
  cocycle h₁ h₂ h₃ h₄ h₅ := by simp only [map_mul]; exact π₁.cocycle _ _ _ _ _
  one_fst _ _ _ := by simp
  one_snd _ _ _ := by simp
  one_thd _ _ _ := by simp
  one_fth _ _ _ := by simp

@[simp] theorem comap_π {H : Type w} [Monoid H] (f : H →* G) (π₁ : NormalizedFourCocycle G k)
    (h₁ h₂ h₃ h₄ : H) :
    (π₁.comap f).π h₁ h₂ h₃ h₄ = π₁.π (f h₁) (f h₂) (f h₃) (f h₄) := rfl
@[simp] theorem comap_id (π₁ : NormalizedFourCocycle G k) :
    π₁.comap (MonoidHom.id G) = π₁ := by ext h₁ h₂ h₃ h₄; rfl

/-- Pullback along a composite homomorphism factors through the two pullbacks. -/
theorem comap_comp {H : Type w} [Monoid H] {K : Type u'} [Monoid K] (f : H →* G) (g : K →* H)
    (π₁ : NormalizedFourCocycle G k) : π₁.comap (f.comp g) = (π₁.comap f).comap g := rfl

/-- The normalized 4-coboundary `d³β` of a normalized 3-cochain `β : G → G → G → kˣ`. -/
def coboundary (β : G → G → G → kˣ) (h₁ : ∀ r s : G, β 1 r s = 1) (h₂ : ∀ q s : G, β q 1 s = 1)
    (h₃ : ∀ q r : G, β q r 1 = 1) : NormalizedFourCocycle G k :=
  ofMid
    (fun q r s t ↦ β r s t * β q (r * s) t * β q r s * (β q r (s * t))⁻¹ * (β (q * r) s t)⁻¹)
    (fun g₁ g₂ g₃ g₄ g₅ ↦ by
      refine Additive.ofMul.injective ?_; simp only [ofMul_mul, ofMul_inv, mul_assoc]; abel)
    (fun g₁ g₃ g₄ ↦ by simp [h₁, h₂]) (fun g₁ g₂ g₄ ↦ by simp [h₂, h₃])

@[simp] theorem coboundary_π (β : G → G → G → kˣ) (h₁ : ∀ r s : G, β 1 r s = 1)
    (h₂ : ∀ q s : G, β q 1 s = 1) (h₃ : ∀ q r : G, β q r 1 = 1) (q r s t : G) :
    (coboundary β h₁ h₂ h₃).π q r s t =
      β r s t * β q (r * s) t * β q r s * (β q r (s * t))⁻¹ * (β (q * r) s t)⁻¹ := rfl

end Basic

section Witness

/-- A normalized 4-cocycle on `ℤˣ` defined as the coboundary of the 3-cochain taking value `u`
at `(-1, -1, -1)` and `1` elsewhere. -/
def intUnitsCoboundary {k : Type u} [CommMonoid k] (u : kˣ) : NormalizedFourCocycle ℤˣ k :=
  coboundary (fun a b c ↦ if a = -1 ∧ b = -1 ∧ c = -1 then u else 1)
    (fun _ _ ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (by cases h.1))
    (fun _ _ ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (by cases h.2.1))
    (fun _ _ ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (by cases h.2.2))

@[simp] theorem intUnitsCoboundary_neg_one {k : Type u} [CommMonoid k] (u : kˣ) :
    (intUnitsCoboundary u).π (-1) (-1) (-1) (-1) = u * u := by
  simp [intUnitsCoboundary, show (1 : ℤˣ) ≠ -1 by decide]

/-- Whenever `u * u ≠ 1` in `kˣ`, `intUnitsCoboundary u` is a nontrivial normalized 4-cocycle. -/
theorem intUnitsCoboundary_ne_one {k : Type u} [CommMonoid k] {u : kˣ} (hu : u * u ≠ 1) :
    intUnitsCoboundary u ≠ 1 := fun h ↦
  hu <| by simpa using congrArg (fun π : NormalizedFourCocycle ℤˣ k ↦ π.π (-1) (-1) (-1) (-1)) h

end Witness

end NormalizedFourCocycle

/-! ### 2. The `kˣ`-Linear 3-Group of Linear Monoidal Autoequivalences -/

section LinearThreeGroup

variable (k : Type w) [CommRing k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- A 1-morphism in the `kˣ`-linear 3-group of linear monoidal autoequivalences of `C`:
a self-equivalence `C ≌ C` whose forward functor is additive, `k`-linear, and strong monoidal. -/
structure LinearMonoidalAutoequiv where
  /-- The underlying categorical autoequivalence `C ≌ C`. -/
  equiv : C ≌ C
  /-- Additivity of the underlying functor. -/
  additive : equiv.functor.Additive := by infer_instance
  /-- `k`-linearity of the underlying functor. -/
  linear : equiv.functor.Linear k := by infer_instance
  /-- Strong monoidality of the underlying functor. -/
  monoidal : equiv.functor.Monoidal := by infer_instance

namespace LinearMonoidalAutoequiv

attribute [instance] additive linear monoidal

/-- The identity linear monoidal autoequivalence `Id_C`. -/
def id : LinearMonoidalAutoequiv k C where
  equiv := Equivalence.refl
  additive := inferInstanceAs (𝟭 C).Additive
  linear := inferInstanceAs (Functor.Linear k (𝟭 C))
  monoidal := inferInstanceAs (𝟭 C).Monoidal

variable {k C}

/-- Composition of linear monoidal autoequivalences, ordered so `(F.comp G).equiv.functor` acts
as `G.equiv.functor ⋙ F.equiv.functor` (matching `F (G V)`). -/
def comp (F G : LinearMonoidalAutoequiv k C) : LinearMonoidalAutoequiv k C where
  equiv := G.equiv.trans F.equiv
  additive := inferInstanceAs (G.equiv.functor ⋙ F.equiv.functor).Additive
  linear := inferInstanceAs (Functor.Linear k (G.equiv.functor ⋙ F.equiv.functor))
  monoidal := inferInstanceAs (G.equiv.functor ⋙ F.equiv.functor).Monoidal

/-- Weak inverse of a linear monoidal autoequivalence. -/
def inv (F : LinearMonoidalAutoequiv k C) : LinearMonoidalAutoequiv k C where
  equiv := F.equiv.symm
  additive := inferInstanceAs F.equiv.inverse.Additive
  linear := inferInstanceAs (Functor.Linear k F.equiv.inverse)
  monoidal := F.equiv.inverseMonoidal

@[simp] theorem id_functor_obj (X : C) : (id k C).equiv.functor.obj X = X := rfl
@[simp] theorem id_functor_map {X Y : C} (f : X ⟶ Y) : (id k C).equiv.functor.map f = f := rfl
@[simp] theorem comp_functor_obj (F G : LinearMonoidalAutoequiv k C) (X : C) :
    (F.comp G).equiv.functor.obj X = F.equiv.functor.obj (G.equiv.functor.obj X) := rfl
@[simp] theorem comp_functor_map (F G : LinearMonoidalAutoequiv k C) {X Y : C} (f : X ⟶ Y) :
    (F.comp G).equiv.functor.map f = F.equiv.functor.map (G.equiv.functor.map f) := rfl
@[simp] theorem inv_functor_obj (F : LinearMonoidalAutoequiv k C) (X : C) :
    F.inv.equiv.functor.obj X = F.equiv.inverse.obj X := rfl
@[simp] theorem inv_functor_map (F : LinearMonoidalAutoequiv k C) {X Y : C} (f : X ⟶ Y) :
    F.inv.equiv.functor.map f = F.equiv.inverse.map f := rfl
@[simp] theorem id_ε : Functor.LaxMonoidal.ε (id k C).equiv.functor = 𝟙 (𝟙_ C) := rfl
@[simp] theorem id_η : Functor.OplaxMonoidal.η (id k C).equiv.functor = 𝟙 (𝟙_ C) := rfl
@[simp] theorem id_μ (X Y : C) : Functor.LaxMonoidal.μ (id k C).equiv.functor X Y = 𝟙 (X ⊗ Y) := rfl
@[simp] theorem id_δ (X Y : C) :
    Functor.OplaxMonoidal.δ (id k C).equiv.functor X Y = 𝟙 (X ⊗ Y) := rfl
@[simp] theorem comp_ε (F G : LinearMonoidalAutoequiv k C) :
    Functor.LaxMonoidal.ε (F.comp G).equiv.functor = Functor.LaxMonoidal.ε F.equiv.functor ≫
      F.equiv.functor.map (Functor.LaxMonoidal.ε G.equiv.functor) := rfl
@[simp] theorem comp_η (F G : LinearMonoidalAutoequiv k C) :
    Functor.OplaxMonoidal.η (F.comp G).equiv.functor =
      F.equiv.functor.map (Functor.OplaxMonoidal.η G.equiv.functor) ≫
        Functor.OplaxMonoidal.η F.equiv.functor := rfl
@[simp] theorem comp_μ (F G : LinearMonoidalAutoequiv k C) (X Y : C) :
    Functor.LaxMonoidal.μ (F.comp G).equiv.functor X Y =
      Functor.LaxMonoidal.μ F.equiv.functor (G.equiv.functor.obj X) (G.equiv.functor.obj Y) ≫
        F.equiv.functor.map (Functor.LaxMonoidal.μ G.equiv.functor X Y) := rfl
@[simp] theorem comp_δ (F G : LinearMonoidalAutoequiv k C) (X Y : C) :
    Functor.OplaxMonoidal.δ (F.comp G).equiv.functor X Y =
      F.equiv.functor.map (Functor.OplaxMonoidal.δ G.equiv.functor X Y) ≫
        Functor.OplaxMonoidal.δ F.equiv.functor (G.equiv.functor.obj X)
          (G.equiv.functor.obj Y) := rfl

end LinearMonoidalAutoequiv

variable {k C}

/-- A 2-morphism `σ : F ⇒ G` in the `kˣ`-linear 3-group of linear monoidal autoequivalences:
a weakly invertible object `obj : C` witnessing a monoidal pseudonatural isomorphism
`F(-) ⊗ obj ≅ obj ⊗ G(-)`. -/
structure LinearPseudonaturalIso (F G : LinearMonoidalAutoequiv k C) where
  /-- The representing object `U_{F,G} ∈ C`. -/
  obj : C
  /-- A chosen weak tensor inverse of `obj`. -/
  invObj : C
  /-- Left tensor-inverse witness `invObj ⊗ obj ≅ 𝟙_ C`. -/
  leftInv : invObj ⊗ obj ≅ 𝟙_ C
  /-- Right tensor-inverse witness `obj ⊗ invObj ≅ 𝟙_ C`. -/
  rightInv : obj ⊗ invObj ≅ 𝟙_ C
  /-- Natural isomorphism `F(X) ⊗ obj ≅ obj ⊗ G(X)`. -/
  iso : (F.equiv.functor ⋙ tensorRight obj) ≅ (G.equiv.functor ⋙ tensorLeft obj)
  /-- Tensorator compatibility of `iso`. -/
  tensor_compat : ∀ X Y : C,
    (Functor.LaxMonoidal.μ F.equiv.functor X Y ▷ obj) ≫ iso.hom.app (X ⊗ Y) =
      (α_ (F.equiv.functor.obj X) (F.equiv.functor.obj Y) obj).hom ≫
      (F.equiv.functor.obj X ◁ iso.hom.app Y) ≫
      (α_ (F.equiv.functor.obj X) obj (G.equiv.functor.obj Y)).inv ≫
      (iso.hom.app X ▷ G.equiv.functor.obj Y) ≫
      (α_ obj (G.equiv.functor.obj X) (G.equiv.functor.obj Y)).hom ≫
      (obj ◁ Functor.LaxMonoidal.μ G.equiv.functor X Y)
  /-- Unit compatibility of `iso`. -/
  unit_compat :
    (Functor.LaxMonoidal.ε F.equiv.functor ▷ obj) ≫ iso.hom.app (𝟙_ C) ≫
        (obj ◁ Functor.OplaxMonoidal.η G.equiv.functor) =
      (λ_ obj).hom ≫ (ρ_ obj).inv

namespace LinearPseudonaturalIso

/-- Promote a monoidal natural isomorphism `α : F.equiv.functor ≅ G.equiv.functor` to a
`LinearPseudonaturalIso F G` with representing object `𝟙_ C`. -/
def ofMonoidalNatIso {F G : LinearMonoidalAutoequiv k C}
    (α : F.equiv.functor ≅ G.equiv.functor) [NatTrans.IsMonoidal α.hom] :
    LinearPseudonaturalIso F G where
  obj := 𝟙_ C
  invObj := 𝟙_ C
  leftInv := λ_ (𝟙_ C)
  rightInv := ρ_ (𝟙_ C)
  iso := NatIso.ofComponents
    (fun X ↦ ρ_ (F.equiv.functor.obj X) ≪≫ α.app X ≪≫ (λ_ (G.equiv.functor.obj X)).symm)
    (fun {X Y} f ↦ by
      dsimp; simp only [Category.assoc]; rw [rightUnitor_naturality_assoc]
      slice_lhs 2 3 => rw [α.hom.naturality]
      rw [Category.assoc, leftUnitor_inv_naturality])
  tensor_compat X Y := by
    let FX := F.equiv.functor.obj X; let FY := F.equiv.functor.obj Y
    let GX := G.equiv.functor.obj X; let GY := G.equiv.functor.obj Y
    dsimp only [NatIso.ofComponents_hom_app, Iso.trans_hom, Iso.app_hom, Iso.symm_hom]
    rw [rightUnitor_naturality_assoc, NatTrans.IsMonoidal.tensor_assoc]
    have h1 : (α_ FX FY (𝟙_ C)).hom ≫ FX ◁ (ρ_ FY).hom = (ρ_ (FX ⊗ FY)).hom := by monoidal_coherence
    have h2 : FX ◁ (λ_ GY).inv ≫ (α_ FX (𝟙_ C) GY).inv ≫ (ρ_ FX).hom ▷ GY = 𝟙 (FX ⊗ GY) := by
      monoidal_coherence
    have h3 : (λ_ GX).inv ▷ GY ≫ (α_ (𝟙_ C) GX GY).hom = (λ_ (GX ⊗ GY)).inv := by monoidal_coherence
    simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    rw [reassoc_of% h1]; slice_rhs 3 5 => rw [h2]
    rw [Category.id_comp]; slice_rhs 4 5 => rw [h3]
    rw [leftUnitor_inv_naturality, ← tensorHom_def'_assoc]
  unit_compat := by
    dsimp only [NatIso.ofComponents_hom_app, Iso.trans_hom, Iso.app_hom, Iso.symm_hom]
    simp only [Category.assoc]; rw [rightUnitor_naturality_assoc]
    slice_lhs 2 3 => rw [NatTrans.IsMonoidal.unit]
    simp only [Category.assoc]
    rw [← leftUnitor_inv_naturality, Functor.Monoidal.ε_η_assoc, unitors_equal, unitors_inv_equal]

/-- Identity 2-morphism `id F : F ⇒ F` with representing object `𝟙_ C`. -/
def id (F : LinearMonoidalAutoequiv k C) : LinearPseudonaturalIso F F :=
  let _ : NatTrans.IsMonoidal (Iso.refl F.equiv.functor).hom :=
    inferInstanceAs (NatTrans.IsMonoidal (𝟙 F.equiv.functor))
  ofMonoidalNatIso (Iso.refl F.equiv.functor)

@[simp] theorem id_obj (F : LinearMonoidalAutoequiv k C) : (id F).obj = 𝟙_ C := rfl
@[simp] theorem id_iso_hom_app (F : LinearMonoidalAutoequiv k C) (X : C) :
    (id F).iso.hom.app X = (ρ_ (F.equiv.functor.obj X)).hom ≫ (λ_ (F.equiv.functor.obj X)).inv := by
  dsimp [id, ofMonoidalNatIso]; simp only [Category.id_comp]

/-- Left unitor 2-morphism `(id k C).comp F ⇒ F` with representing object `𝟙_ C`. -/
def leftUnitorAuto (F : LinearMonoidalAutoequiv k C) :
    LinearPseudonaturalIso ((LinearMonoidalAutoequiv.id k C).comp F) F :=
  let α : ((LinearMonoidalAutoequiv.id k C).comp F).equiv.functor ≅ F.equiv.functor :=
    F.equiv.functor.rightUnitor
  let _ : NatTrans.IsMonoidal α.hom :=
    ⟨by dsimp only [α]; change Functor.LaxMonoidal.ε (F.equiv.functor ⋙ 𝟭 C) ≫ _ = _; simp,
     fun X Y ↦ by
       dsimp only [α]; change Functor.LaxMonoidal.μ (F.equiv.functor ⋙ 𝟭 C) X Y ≫ _ = _; simp⟩
  ofMonoidalNatIso α

@[simp] theorem leftUnitorAuto_obj (F : LinearMonoidalAutoequiv k C) :
    (leftUnitorAuto F).obj = 𝟙_ C := rfl
@[simp] theorem leftUnitorAuto_iso_hom_app (F : LinearMonoidalAutoequiv k C) (X : C) :
    (leftUnitorAuto F).iso.hom.app X =
      (ρ_ (F.equiv.functor.obj X)).hom ≫ (λ_ (F.equiv.functor.obj X)).inv := by
  change (ρ_ (F.equiv.functor.obj X)).hom ≫
    F.equiv.functor.rightUnitor.hom.app X ≫ (λ_ (F.equiv.functor.obj X)).inv = _
  simp only [Functor.rightUnitor_hom_app, Category.id_comp]

/-- Right unitor 2-morphism `F.comp (id k C) ⇒ F` with representing object `𝟙_ C`. -/
def rightUnitorAuto (F : LinearMonoidalAutoequiv k C) :
    LinearPseudonaturalIso (F.comp (LinearMonoidalAutoequiv.id k C)) F :=
  let α : (F.comp (LinearMonoidalAutoequiv.id k C)).equiv.functor ≅ F.equiv.functor :=
    F.equiv.functor.leftUnitor
  let _ : NatTrans.IsMonoidal α.hom :=
    ⟨by dsimp only [α]; change Functor.LaxMonoidal.ε (𝟭 C ⋙ F.equiv.functor) ≫ _ = _; simp,
     fun X Y ↦ by
       dsimp only [α]; change Functor.LaxMonoidal.μ (𝟭 C ⋙ F.equiv.functor) X Y ≫ _ = _; simp⟩
  ofMonoidalNatIso α

@[simp] theorem rightUnitorAuto_obj (F : LinearMonoidalAutoequiv k C) :
    (rightUnitorAuto F).obj = 𝟙_ C := rfl
@[simp] theorem rightUnitorAuto_iso_hom_app (F : LinearMonoidalAutoequiv k C) (X : C) :
    (rightUnitorAuto F).iso.hom.app X =
      (ρ_ (F.equiv.functor.obj X)).hom ≫ (λ_ (F.equiv.functor.obj X)).inv := by
  change (ρ_ (F.equiv.functor.obj X)).hom ≫
    F.equiv.functor.leftUnitor.hom.app X ≫ (λ_ (F.equiv.functor.obj X)).inv = _
  simp only [Functor.leftUnitor_hom_app, Category.id_comp]

/-- Vertical composition `σ.vcomp τ : F ⇒ H` of 2-morphisms `σ : F ⇒ G` and `τ : G ⇒ H`,
with representing object `σ.obj ⊗ τ.obj`. -/
def vcomp {F G H : LinearMonoidalAutoequiv k C} (σ : LinearPseudonaturalIso F G)
    (τ : LinearPseudonaturalIso G H) : LinearPseudonaturalIso F H where
  obj := σ.obj ⊗ τ.obj
  invObj := τ.invObj ⊗ σ.invObj
  leftInv := (α_ τ.invObj σ.invObj (σ.obj ⊗ τ.obj)) ≪≫
    whiskerLeftIso τ.invObj
      ((α_ σ.invObj σ.obj τ.obj).symm ≪≫ whiskerRightIso σ.leftInv τ.obj ≪≫ λ_ τ.obj) ≪≫
    τ.leftInv
  rightInv := (α_ σ.obj τ.obj (τ.invObj ⊗ σ.invObj)) ≪≫
    whiskerLeftIso σ.obj
      ((α_ τ.obj τ.invObj σ.invObj).symm ≪≫ whiskerRightIso τ.rightInv σ.invObj ≪≫ λ_ σ.invObj) ≪≫
    σ.rightInv
  iso := NatIso.ofComponents
    (fun X ↦ (α_ (F.equiv.functor.obj X) σ.obj τ.obj).symm ≪≫ whiskerRightIso (σ.iso.app X) τ.obj ≪≫
      (α_ σ.obj (G.equiv.functor.obj X) τ.obj) ≪≫ whiskerLeftIso σ.obj (τ.iso.app X) ≪≫
      (α_ σ.obj τ.obj (H.equiv.functor.obj X)).symm)
    (fun {X Y} f ↦ by
      simp only [Functor.comp_obj, Functor.comp_map, Iso.trans_hom, Iso.symm_hom,
        whiskerRightIso_hom, whiskerLeftIso_hom, Iso.app_hom]
      have hσ : F.equiv.functor.map f ▷ σ.obj ≫ σ.iso.hom.app Y =
          σ.iso.hom.app X ≫ σ.obj ◁ G.equiv.functor.map f := σ.iso.hom.naturality f
      have hτ : G.equiv.functor.map f ▷ τ.obj ≫ τ.iso.hom.app Y =
          τ.iso.hom.app X ≫ τ.obj ◁ H.equiv.functor.map f := τ.iso.hom.naturality f
      change (F.equiv.functor.map f ▷ (σ.obj ⊗ τ.obj)) ≫ _ =
        _ ≫ ((σ.obj ⊗ τ.obj) ◁ H.equiv.functor.map f)
      simp only [Category.assoc]; rw [associator_inv_naturality_left_assoc]
      slice_lhs 2 3 => rw [← comp_whiskerRight, hσ, comp_whiskerRight]
      rw [Category.assoc]; slice_lhs 3 4 => rw [associator_naturality_middle]
      rw [Category.assoc]
      slice_lhs 4 5 => rw [← MonoidalCategory.whiskerLeft_comp, hτ,
        MonoidalCategory.whiskerLeft_comp]
      rw [Category.assoc, associator_inv_naturality_right])
  tensor_compat X Y := by
    let FX := F.equiv.functor.obj X; let FY := F.equiv.functor.obj Y
    let GX := G.equiv.functor.obj X; let GY := G.equiv.functor.obj Y
    let HX := H.equiv.functor.obj X; let HY := H.equiv.functor.obj Y
    simp only [NatIso.ofComponents_hom_app, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom, Iso.app_hom]
    rw [associator_inv_naturality_left_assoc]
    slice_lhs 2 3 => rw [← comp_whiskerRight, σ.tensor_compat X Y]
    simp only [comp_whiskerRight, Category.assoc]
    slice_lhs 7 8 => rw [associator_naturality_middle]
    slice_lhs 8 9 => rw [← MonoidalCategory.whiskerLeft_comp, τ.tensor_compat X Y]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    slice_lhs 13 14 => rw [associator_inv_naturality_right]
    simp only [← Category.assoc]; congr 1; simp only [Category.assoc]
    have hmid1 : (α_ σ.obj GX GY).hom ▷ τ.obj ≫ (α_ σ.obj (GX ⊗ GY) τ.obj).hom ≫
        σ.obj ◁ (α_ GX GY τ.obj).hom =
        (α_ (σ.obj ⊗ GX) GY τ.obj).hom ≫ (α_ σ.obj GX (GY ⊗ τ.obj)).hom := by monoidal_coherence
    have hmid2 : σ.iso.hom.app X ▷ GY ▷ τ.obj ≫ (α_ (σ.obj ⊗ GX) GY τ.obj).hom =
        (α_ (FX ⊗ σ.obj) GY τ.obj).hom ≫ σ.iso.hom.app X ▷ (GY ⊗ τ.obj) :=
      associator_naturality_left (σ.iso.hom.app X : FX ⊗ σ.obj ⟶ σ.obj ⊗ GX) GY τ.obj
    have hmid3 : σ.iso.hom.app X ▷ (GY ⊗ τ.obj) ≫ (σ.obj ⊗ GX) ◁ τ.iso.hom.app Y =
        (FX ⊗ σ.obj) ◁ τ.iso.hom.app Y ≫ σ.iso.hom.app X ▷ (τ.obj ⊗ HY) :=
      (whisker_exchange (σ.iso.hom.app X : FX ⊗ σ.obj ⟶ σ.obj ⊗ GX)
        (τ.iso.hom.app Y : GY ⊗ τ.obj ⟶ τ.obj ⊗ HY)).symm
    slice_lhs 6 8 => rw [hmid1]
    slice_lhs 5 6 => rw [hmid2]
    slice_lhs 7 8 => rw [← associator_naturality_right]
    slice_lhs 6 7 => rw [hmid3]
    have hb1 : ∀ {B C' : C} (f : B ⟶ C'), (FX ◁ f) ▷ τ.obj =
        (α_ FX B τ.obj).hom ≫ FX ◁ (f ▷ τ.obj) ≫ (α_ FX C' τ.obj).inv := fun f ↦ by
      rw [← associator_naturality_middle_assoc, Iso.hom_inv_id, Category.comp_id]
    have hb2 : ∀ {C' D : C} (g : C' ⟶ D), (FX ⊗ σ.obj) ◁ g =
        (α_ FX σ.obj C').hom ≫ FX ◁ (σ.obj ◁ g) ≫ (α_ FX σ.obj D).inv := fun g ↦ by
      rw [← associator_naturality_right_assoc, Iso.hom_inv_id, Category.comp_id]
    have hb3 : ∀ {B C' : C} (f : B ⟶ C'), f ▷ (τ.obj ⊗ HY) =
        (α_ B τ.obj HY).inv ≫ (f ▷ τ.obj) ▷ HY ≫ (α_ C' τ.obj HY).hom := fun f ↦ by
      rw [← associator_inv_naturality_left_assoc, Iso.inv_hom_id, Category.comp_id]
    have hb4 : ∀ {C' D : C} (g : C' ⟶ D), σ.obj ◁ (g ▷ HY) =
        (α_ σ.obj C' HY).inv ≫ (σ.obj ◁ g) ▷ HY ≫ (α_ σ.obj D HY).hom := fun g ↦ by
      rw [← associator_inv_naturality_middle_assoc, Iso.inv_hom_id, Category.comp_id]
    have ha1 : (α_ (FX ⊗ FY) σ.obj τ.obj).inv ≫ (α_ FX FY σ.obj).hom ▷ τ.obj ≫
        (α_ FX (FY ⊗ σ.obj) τ.obj).hom =
        (α_ FX FY (σ.obj ⊗ τ.obj)).hom ≫ FX ◁ (α_ FY σ.obj τ.obj).inv := by monoidal_coherence
    have ha2 : (α_ FX (σ.obj ⊗ GY) τ.obj).inv ≫ (α_ FX σ.obj GY).inv ▷ τ.obj ≫
        (α_ (FX ⊗ σ.obj) GY τ.obj).hom ≫ (α_ FX σ.obj (GY ⊗ τ.obj)).hom =
        FX ◁ (α_ σ.obj GY τ.obj).hom := by monoidal_coherence
    have ha3 : (α_ FX σ.obj (τ.obj ⊗ HY)).inv ≫ (α_ (FX ⊗ σ.obj) τ.obj HY).inv =
        FX ◁ (α_ σ.obj τ.obj HY).inv ≫ (α_ FX (σ.obj ⊗ τ.obj) HY).inv ≫
        (α_ FX σ.obj τ.obj).inv ▷ HY := by monoidal_coherence
    have ha4 : (α_ (σ.obj ⊗ GX) τ.obj HY).hom ≫ (α_ σ.obj GX (τ.obj ⊗ HY)).hom ≫
        σ.obj ◁ (α_ GX τ.obj HY).inv ≫ (α_ σ.obj (GX ⊗ τ.obj) HY).inv =
        (α_ σ.obj GX τ.obj).hom ▷ HY := by monoidal_coherence
    have ha5 : (α_ σ.obj (τ.obj ⊗ HX) HY).hom ≫ σ.obj ◁ (α_ τ.obj HX HY).hom ≫
        (α_ σ.obj τ.obj (HX ⊗ HY)).inv =
        (α_ σ.obj τ.obj HX).inv ▷ HY ≫ (α_ (σ.obj ⊗ τ.obj) HX HY).hom := by monoidal_coherence
    rw [hb1, hb2, hb3, hb4]
    dsimp only [Functor.comp_obj, curriedTensor_obj_obj, Functor.flip_obj_obj]
    simp only [Category.assoc]
    slice_lhs 1 3 => rw [ha1]
    slice_lhs 4 7 => rw [ha2]
    slice_lhs 6 7 => rw [ha3]
    slice_lhs 10 13 => rw [ha4]
    slice_lhs 12 14 => rw [ha5]
  unit_compat := by
    simp only [NatIso.ofComponents_hom_app, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom, Iso.app_hom, Category.assoc]
    rw [associator_inv_naturality_left_assoc]
    slice_lhs 6 7 => rw [← associator_inv_naturality_right]
    have hmid : (σ.obj ◁ Functor.OplaxMonoidal.η G.equiv.functor) ▷ τ.obj ≫
        (σ.obj ◁ Functor.LaxMonoidal.ε G.equiv.functor) ▷ τ.obj = 𝟙 _ := by
      rw [← comp_whiskerRight, ← MonoidalCategory.whiskerLeft_comp, Functor.Monoidal.η_ε,
        MonoidalCategory.whiskerLeft_id, id_whiskerRight]
    slice_lhs 3 4 =>
      rw [← Category.id_comp (α_ σ.obj (G.equiv.functor.obj (𝟙_ C)) τ.obj).hom, ← hmid]
    slice_lhs 2 4 => rw [← comp_whiskerRight, ← comp_whiskerRight, σ.unit_compat]
    slice_lhs 3 4 => rw [associator_naturality_middle]
    slice_lhs 4 6 =>
      rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, τ.unit_compat]
    monoidal_coherence

@[simp] theorem vcomp_obj {F G H : LinearMonoidalAutoequiv k C} (σ : LinearPseudonaturalIso F G)
    (τ : LinearPseudonaturalIso G H) : (σ.vcomp τ).obj = σ.obj ⊗ τ.obj := rfl
@[simp] theorem vcomp_iso_hom_app {F G H : LinearMonoidalAutoequiv k C}
    (σ : LinearPseudonaturalIso F G) (τ : LinearPseudonaturalIso G H) (X : C) :
    (σ.vcomp τ).iso.hom.app X =
      (α_ (F.equiv.functor.obj X) σ.obj τ.obj).inv ≫ (σ.iso.hom.app X ▷ τ.obj) ≫
      (α_ σ.obj (G.equiv.functor.obj X) τ.obj).hom ≫ (σ.obj ◁ τ.iso.hom.app X) ≫
      (α_ σ.obj τ.obj (H.equiv.functor.obj X)).inv := rfl

/-- Left whiskering of a 2-morphism `σ : H ⇒ H'` by a 1-morphism `K`, yielding
`whiskerLeft K σ : K.comp H ⇒ K.comp H'` with representing object `K(σ.obj)`. -/
def whiskerLeft (K : LinearMonoidalAutoequiv k C) {H H' : LinearMonoidalAutoequiv k C}
    (σ : LinearPseudonaturalIso H H') : LinearPseudonaturalIso (K.comp H) (K.comp H') where
  obj := K.equiv.functor.obj σ.obj
  invObj := K.equiv.functor.obj σ.invObj
  leftInv := Functor.Monoidal.μIso K.equiv.functor σ.invObj σ.obj ≪≫
    K.equiv.functor.mapIso σ.leftInv ≪≫ (Functor.Monoidal.εIso K.equiv.functor).symm
  rightInv := Functor.Monoidal.μIso K.equiv.functor σ.obj σ.invObj ≪≫
    K.equiv.functor.mapIso σ.rightInv ≪≫ (Functor.Monoidal.εIso K.equiv.functor).symm
  iso :=
    Functor.associator H.equiv.functor K.equiv.functor (tensorRight (K.equiv.functor.obj σ.obj)) ≪≫
      NatIso.ofComponents
        (F := H.equiv.functor ⋙ K.equiv.functor ⋙ tensorRight (K.equiv.functor.obj σ.obj))
        (G := H'.equiv.functor ⋙ K.equiv.functor ⋙ tensorLeft (K.equiv.functor.obj σ.obj))
        (fun X ↦ Functor.Monoidal.μIso K.equiv.functor (H.equiv.functor.obj X) σ.obj ≪≫
          K.equiv.functor.mapIso (σ.iso.app X) ≪≫
          (Functor.Monoidal.μIso K.equiv.functor σ.obj (H'.equiv.functor.obj X)).symm)
        (fun {X Y} f ↦ by
          dsimp
          have hσ : H.equiv.functor.map f ▷ σ.obj ≫ σ.iso.hom.app Y =
              σ.iso.hom.app X ≫ σ.obj ◁ H'.equiv.functor.map f := σ.iso.hom.naturality f
          simp only [Category.assoc]; rw [Functor.LaxMonoidal.μ_natural_left_assoc]
          slice_lhs 2 3 => rw [← K.equiv.functor.map_comp, hσ, K.equiv.functor.map_comp]
          rw [Category.assoc, Functor.OplaxMonoidal.δ_natural_right]) ≪≫
      (Functor.associator H'.equiv.functor K.equiv.functor
        (tensorLeft (K.equiv.functor.obj σ.obj))).symm
  tensor_compat X Y := by
    rw [LinearMonoidalAutoequiv.comp_μ, LinearMonoidalAutoequiv.comp_μ]
    dsimp [LinearMonoidalAutoequiv.comp]
    simp only [Category.id_comp, Category.comp_id, comp_whiskerRight,
      MonoidalCategory.whiskerLeft_comp, Category.assoc]
    slice_lhs 2 3 => rw [Functor.LaxMonoidal.μ_natural_left]
    slice_lhs 3 4 => rw [← K.equiv.functor.map_comp, σ.tensor_compat X Y]
    simp only [Functor.map_comp, Functor.Monoidal.map_associator,
      Functor.Monoidal.map_associator_inv, Functor.Monoidal.map_whiskerLeft,
      Functor.Monoidal.map_whiskerRight, Functor.comp_obj, curriedTensor_obj_obj,
      Functor.flip_obj_obj, Category.assoc, Functor.Monoidal.μ_δ_assoc]
    have hμδ : Functor.LaxMonoidal.μ K.equiv.functor (H.equiv.functor.obj X)
          (H.equiv.functor.obj Y) ▷ K.equiv.functor.obj σ.obj ≫
        Functor.OplaxMonoidal.δ K.equiv.functor (H.equiv.functor.obj X)
          (H.equiv.functor.obj Y) ▷ K.equiv.functor.obj σ.obj = 𝟙 _ := by
      rw [← comp_whiskerRight, Functor.Monoidal.μ_δ, id_whiskerRight]
    rw [reassoc_of% hμδ, Functor.Monoidal.μ_δ, Category.comp_id]
  unit_compat := by
    rw [LinearMonoidalAutoequiv.comp_ε, LinearMonoidalAutoequiv.comp_η]
    dsimp [LinearMonoidalAutoequiv.comp]
    simp only [Category.id_comp, Category.comp_id, comp_whiskerRight,
      MonoidalCategory.whiskerLeft_comp, Category.assoc]
    slice_lhs 2 3 => rw [Functor.LaxMonoidal.μ_natural_left]
    slice_lhs 5 6 => rw [Functor.OplaxMonoidal.δ_natural_right]
    slice_lhs 3 5 => rw [← K.equiv.functor.map_comp, ← K.equiv.functor.map_comp, σ.unit_compat]
    rw [K.equiv.functor.map_comp, Category.assoc]
    slice_lhs 1 3 => rw [← Functor.LaxMonoidal.left_unitality]
    slice_lhs 2 4 => rw [← Functor.OplaxMonoidal.right_unitality]

@[simp] theorem whiskerLeft_obj (K : LinearMonoidalAutoequiv k C)
    {H H' : LinearMonoidalAutoequiv k C} (σ : LinearPseudonaturalIso H H') :
    (whiskerLeft K σ).obj = K.equiv.functor.obj σ.obj := rfl
@[simp] theorem whiskerLeft_iso_hom_app (K : LinearMonoidalAutoequiv k C)
    {H H' : LinearMonoidalAutoequiv k C} (σ : LinearPseudonaturalIso H H') (X : C) :
    (whiskerLeft K σ).iso.hom.app X =
      Functor.LaxMonoidal.μ K.equiv.functor (H.equiv.functor.obj X) σ.obj ≫
      K.equiv.functor.map (σ.iso.hom.app X) ≫
      Functor.OplaxMonoidal.δ K.equiv.functor σ.obj (H'.equiv.functor.obj X) := by
  dsimp [whiskerLeft, LinearMonoidalAutoequiv.comp, Equivalence.trans]
  simp only [Category.id_comp, Category.comp_id]

/-- Right whiskering of a 2-morphism `σ : K ⇒ K'` by a 1-morphism `H`, yielding
`whiskerRight σ H : K.comp H ⇒ K'.comp H` with representing object `σ.obj`. -/
def whiskerRight {K K' : LinearMonoidalAutoequiv k C} (σ : LinearPseudonaturalIso K K')
    (H : LinearMonoidalAutoequiv k C) : LinearPseudonaturalIso (K.comp H) (K'.comp H) where
  obj := σ.obj
  invObj := σ.invObj
  leftInv := σ.leftInv
  rightInv := σ.rightInv
  iso := Functor.associator H.equiv.functor K.equiv.functor (tensorRight σ.obj) ≪≫
    Functor.isoWhiskerLeft H.equiv.functor σ.iso ≪≫
    (Functor.associator H.equiv.functor K'.equiv.functor (tensorLeft σ.obj)).symm
  tensor_compat X Y := by
    rw [LinearMonoidalAutoequiv.comp_μ, LinearMonoidalAutoequiv.comp_μ]
    dsimp [LinearMonoidalAutoequiv.comp]
    simp only [Category.id_comp, Category.comp_id, comp_whiskerRight,
      MonoidalCategory.whiskerLeft_comp, Category.assoc]
    have hnat : (K.equiv.functor.map (Functor.LaxMonoidal.μ H.equiv.functor X Y) ▷ σ.obj) ≫
        σ.iso.hom.app (H.equiv.functor.obj (X ⊗ Y)) =
        σ.iso.hom.app (H.equiv.functor.obj X ⊗ H.equiv.functor.obj Y) ≫
          (σ.obj ◁ K'.equiv.functor.map (Functor.LaxMonoidal.μ H.equiv.functor X Y)) :=
      σ.iso.hom.naturality (Functor.LaxMonoidal.μ H.equiv.functor X Y)
    rw [hnat, reassoc_of% (σ.tensor_compat (H.equiv.functor.obj X) (H.equiv.functor.obj Y))]
  unit_compat := by
    rw [LinearMonoidalAutoequiv.comp_ε, LinearMonoidalAutoequiv.comp_η]
    dsimp [LinearMonoidalAutoequiv.comp]
    simp only [Category.id_comp, Category.comp_id, comp_whiskerRight,
      MonoidalCategory.whiskerLeft_comp, Category.assoc]
    have hnat : (K.equiv.functor.map (Functor.LaxMonoidal.ε H.equiv.functor) ▷ σ.obj) ≫
        σ.iso.hom.app (H.equiv.functor.obj (𝟙_ C)) =
        σ.iso.hom.app (𝟙_ C) ≫
          (σ.obj ◁ K'.equiv.functor.map (Functor.LaxMonoidal.ε H.equiv.functor)) :=
      σ.iso.hom.naturality (Functor.LaxMonoidal.ε H.equiv.functor)
    slice_lhs 2 3 => rw [hnat]
    slice_lhs 3 4 =>
      rw [← MonoidalCategory.whiskerLeft_comp, ← K'.equiv.functor.map_comp,
        Functor.Monoidal.ε_η, K'.equiv.functor.map_id, MonoidalCategory.whiskerLeft_id]
    dsimp; simp only [Category.id_comp]; exact σ.unit_compat

@[simp] theorem whiskerRight_obj {K K' : LinearMonoidalAutoequiv k C}
    (σ : LinearPseudonaturalIso K K') (H : LinearMonoidalAutoequiv k C) :
    (whiskerRight σ H).obj = σ.obj := rfl
@[simp] theorem whiskerRight_iso_hom_app {K K' : LinearMonoidalAutoequiv k C}
    (σ : LinearPseudonaturalIso K K') (H : LinearMonoidalAutoequiv k C) (X : C) :
    (whiskerRight σ H).iso.hom.app X = σ.iso.hom.app (H.equiv.functor.obj X) := by
  dsimp [whiskerRight, LinearMonoidalAutoequiv.comp, Equivalence.trans]
  simp only [Category.id_comp, Category.comp_id]

/-- Tensor product of 2-morphisms `σ : K ⇒ K'` and `τ : H ⇒ H'`, yielding
`σ.tensor τ : K.comp H ⇒ K'.comp H'` with representing object `K(τ.obj) ⊗ σ.obj`. -/
def tensor {K K' H H' : LinearMonoidalAutoequiv k C} (σ : LinearPseudonaturalIso K K')
    (τ : LinearPseudonaturalIso H H') : LinearPseudonaturalIso (K.comp H) (K'.comp H') :=
  vcomp (whiskerLeft K τ) (whiskerRight σ H')

/-- Opposite-order interchange tensor product `vcomp (whiskerRight σ H) (whiskerLeft K' τ)`
with representing object `σ.obj ⊗ K'(τ.obj)`. -/
def tensorAlt {K K' H H' : LinearMonoidalAutoequiv k C} (σ : LinearPseudonaturalIso K K')
    (τ : LinearPseudonaturalIso H H') : LinearPseudonaturalIso (K.comp H) (K'.comp H') :=
  vcomp (whiskerRight σ H) (whiskerLeft K' τ)

@[simp] theorem tensor_obj {K K' H H' : LinearMonoidalAutoequiv k C}
    (σ : LinearPseudonaturalIso K K') (τ : LinearPseudonaturalIso H H') :
    (σ.tensor τ).obj = K.equiv.functor.obj τ.obj ⊗ σ.obj := rfl
@[simp] theorem tensorAlt_obj {K K' H H' : LinearMonoidalAutoequiv k C}
    (σ : LinearPseudonaturalIso K K') (τ : LinearPseudonaturalIso H H') :
    (σ.tensorAlt τ).obj = σ.obj ⊗ K'.equiv.functor.obj τ.obj := rfl

/-- Reassociate a nested composition in the source autoequivalence from `F.comp (G.comp H)` to
`(F.comp G).comp H`, preserving `obj` and `iso.app` definitionally. -/
def reassocSource {F G H E : LinearMonoidalAutoequiv k C}
    (σ : LinearPseudonaturalIso (F.comp (G.comp H)) E) :
    LinearPseudonaturalIso ((F.comp G).comp H) E where
  obj := σ.obj
  invObj := σ.invObj
  leftInv := σ.leftInv
  rightInv := σ.rightInv
  iso := NatIso.ofComponents
    (F := ((F.comp G).comp H).equiv.functor ⋙ tensorRight σ.obj)
    (G := E.equiv.functor ⋙ tensorLeft σ.obj)
    (fun X ↦ show (F.equiv.functor.obj (G.equiv.functor.obj (H.equiv.functor.obj X)) ⊗ σ.obj) ≅
      (σ.obj ⊗ E.equiv.functor.obj X) from σ.iso.app X)
    (fun f ↦ σ.iso.hom.naturality f)
  tensor_compat X Y := by
    have hμ : Functor.LaxMonoidal.μ ((F.comp G).comp H).equiv.functor X Y =
        Functor.LaxMonoidal.μ (F.comp (G.comp H)).equiv.functor X Y := by
      simp only [LinearMonoidalAutoequiv.comp_μ, LinearMonoidalAutoequiv.comp_functor_obj,
        LinearMonoidalAutoequiv.comp_functor_map, Functor.map_comp, Category.assoc]
    rw [hμ]; exact σ.tensor_compat X Y
  unit_compat := by
    have hε : Functor.LaxMonoidal.ε ((F.comp G).comp H).equiv.functor =
        Functor.LaxMonoidal.ε (F.comp (G.comp H)).equiv.functor := by
      simp only [LinearMonoidalAutoequiv.comp_ε, LinearMonoidalAutoequiv.comp_functor_obj,
        LinearMonoidalAutoequiv.comp_functor_map, Functor.map_comp, Category.assoc]
    rw [hε]; exact σ.unit_compat

@[simp] theorem reassocSource_obj {F G H E : LinearMonoidalAutoequiv k C}
    (σ : LinearPseudonaturalIso (F.comp (G.comp H)) E) : σ.reassocSource.obj = σ.obj := rfl
@[simp] theorem reassocSource_iso_hom_app {F G H E : LinearMonoidalAutoequiv k C}
    (σ : LinearPseudonaturalIso (F.comp (G.comp H)) E) (X : C) :
    σ.reassocSource.iso.hom.app X = σ.iso.hom.app X := rfl

/-- Transport the source autoequivalence along an equality `F = F'`, preserving `obj`
definitionally. -/
def castSource {F F' G : LinearMonoidalAutoequiv k C} (h : F = F')
    (σ : LinearPseudonaturalIso F G) : LinearPseudonaturalIso F' G where
  obj := σ.obj
  invObj := σ.invObj
  leftInv := σ.leftInv
  rightInv := σ.rightInv
  iso := NatIso.ofComponents
    (F := F'.equiv.functor ⋙ tensorRight σ.obj) (G := G.equiv.functor ⋙ tensorLeft σ.obj)
    (fun X ↦ whiskerRightIso (eqToIso (congrArg (fun E ↦ E.equiv.functor.obj X) h.symm)) σ.obj ≪≫
      σ.iso.app X)
    (fun {X Y} f ↦ by subst h; simpa using σ.iso.hom.naturality f)
  tensor_compat X Y := by subst h; simpa using σ.tensor_compat X Y
  unit_compat := by subst h; simpa using σ.unit_compat

@[simp] theorem castSource_obj {F F' G : LinearMonoidalAutoequiv k C} (h : F = F')
    (σ : LinearPseudonaturalIso F G) : (σ.castSource h).obj = σ.obj := rfl
@[simp] theorem castSource_iso_hom_app {F F' G : LinearMonoidalAutoequiv k C} (h : F = F')
    (σ : LinearPseudonaturalIso F G) (X : C) :
    (σ.castSource h).iso.hom.app X =
      (eqToHom (congrArg (fun E ↦ E.equiv.functor.obj X) h.symm) ▷ σ.obj) ≫ σ.iso.hom.app X := rfl

/-- Transport the target autoequivalence along an equality `G = G'`, preserving `obj`
definitionally. -/
def castTarget {F G G' : LinearMonoidalAutoequiv k C} (h : G = G')
    (σ : LinearPseudonaturalIso F G) : LinearPseudonaturalIso F G' where
  obj := σ.obj
  invObj := σ.invObj
  leftInv := σ.leftInv
  rightInv := σ.rightInv
  iso := NatIso.ofComponents
    (F := F.equiv.functor ⋙ tensorRight σ.obj) (G := G'.equiv.functor ⋙ tensorLeft σ.obj)
    (fun X ↦ σ.iso.app X ≪≫
      whiskerLeftIso σ.obj (eqToIso (congrArg (fun E ↦ E.equiv.functor.obj X) h)))
    (fun {X Y} f ↦ by subst h; simpa using σ.iso.hom.naturality f)
  tensor_compat X Y := by subst h; simpa using σ.tensor_compat X Y
  unit_compat := by subst h; simpa using σ.unit_compat

@[simp] theorem castTarget_obj {F G G' : LinearMonoidalAutoequiv k C} (h : G = G')
    (σ : LinearPseudonaturalIso F G) : (σ.castTarget h).obj = σ.obj := rfl
@[simp] theorem castTarget_iso_hom_app {F G G' : LinearMonoidalAutoequiv k C} (h : G = G')
    (σ : LinearPseudonaturalIso F G) (X : C) :
    (σ.castTarget h).iso.hom.app X =
      σ.iso.hom.app X ≫ (σ.obj ◁ eqToHom (congrArg (fun E ↦ E.equiv.functor.obj X) h)) := rfl

omit [Preadditive C] in
private theorem whiskerRight_injective_of_rightInv {U U' : C} (e : U ⊗ U' ≅ 𝟙_ C)
    {X Y : C} {f g : X ⟶ Y} (h : f ▷ U = g ▷ U) : f = g := by
  have h2 : f ▷ (U ⊗ U') = g ▷ (U ⊗ U') := by
    rw [← cancel_epi (α_ X U U').hom, ← associator_naturality_left, congrArg (· ▷ U') h,
      associator_naturality_left]
  have h3 : f ▷ 𝟙_ C = g ▷ 𝟙_ C := by
    rw [← cancel_epi (X ◁ e.hom), whisker_exchange, h2, ← whisker_exchange]
  apply (cancel_epi (ρ_ X).hom).mp; rw [← rightUnitor_naturality, h3, rightUnitor_naturality]

omit [Preadditive C] in
private theorem whiskerLeft_injective_of_leftInv {U U' : C} (e : U' ⊗ U ≅ 𝟙_ C)
    {X Y : C} {f g : X ⟶ Y} (h : U ◁ f = U ◁ g) : f = g := by
  have h2 : (U' ⊗ U) ◁ f = (U' ⊗ U) ◁ g := by
    rw [← cancel_epi (α_ U' U X).inv, ← associator_inv_naturality_right, congrArg (U' ◁ ·) h,
      associator_inv_naturality_right]
  have h3 : 𝟙_ C ◁ f = 𝟙_ C ◁ g := by
    rw [← cancel_epi (e.hom ▷ X), ← whisker_exchange, h2, whisker_exchange]
  apply (cancel_epi (λ_ X).hom).mp; rw [← leftUnitor_naturality, h3, leftUnitor_naturality]

/-- Right whiskering by the representing object `σ.obj` is injective on morphisms. -/
theorem whiskerRight_injective {F G : LinearMonoidalAutoequiv k C} (σ : LinearPseudonaturalIso F G)
    {X Y : C} {f g : X ⟶ Y} (h : f ▷ σ.obj = g ▷ σ.obj) : f = g :=
  whiskerRight_injective_of_rightInv σ.rightInv h

/-- Left whiskering by the representing object `σ.obj` is injective on morphisms. -/
theorem whiskerLeft_injective {F G : LinearMonoidalAutoequiv k C} (σ : LinearPseudonaturalIso F G)
    {X Y : C} {f g : X ⟶ Y} (h : σ.obj ◁ f = σ.obj ◁ g) : f = g :=
  whiskerLeft_injective_of_leftInv σ.leftInv h

/-- Left whiskering by the weak tensor inverse `σ.invObj` is injective on morphisms. -/
theorem invObj_whiskerLeft_injective {F G : LinearMonoidalAutoequiv k C}
    (σ : LinearPseudonaturalIso F G) {X Y : C} {f g : X ⟶ Y}
    (h : σ.invObj ◁ f = σ.invObj ◁ g) : f = g :=
  whiskerLeft_injective_of_leftInv σ.rightInv h

end LinearPseudonaturalIso

/-- A 3-morphism `Γ : σ ⇛ τ` between parallel 2-morphisms `σ τ : LinearPseudonaturalIso F G`:
an isomorphism `hom : σ.obj ≅ τ.obj` intertwining `σ.iso` and `τ.iso`. -/
structure InvertibleModification {F G : LinearMonoidalAutoequiv k C}
    (σ τ : LinearPseudonaturalIso F G) where
  /-- The underlying isomorphism `σ.obj ≅ τ.obj` in `C`. -/
  hom : σ.obj ≅ τ.obj
  /-- Modification coherence with `σ.iso` and `τ.iso`. -/
  comm : ∀ X : C,
    σ.iso.hom.app X ≫ (hom.hom ▷ G.equiv.functor.obj X) =
      (F.equiv.functor.obj X ◁ hom.hom) ≫ τ.iso.hom.app X

namespace InvertibleModification

/-- Extensionality for `InvertibleModification` in terms of `hom`. -/
@[ext] theorem ext {F G : LinearMonoidalAutoequiv k C} {σ τ : LinearPseudonaturalIso F G}
    {Γ₁ Γ₂ : InvertibleModification σ τ} (h : Γ₁.hom = Γ₂.hom) : Γ₁ = Γ₂ := by
  cases Γ₁; cases Γ₂; cases h; rfl

/-- Extensionality for `InvertibleModification` in terms of `hom.hom`. -/
@[ext] theorem ext_hom {F G : LinearMonoidalAutoequiv k C} {σ τ : LinearPseudonaturalIso F G}
    {Γ₁ Γ₂ : InvertibleModification σ τ} (h : Γ₁.hom.hom = Γ₂.hom.hom) : Γ₁ = Γ₂ :=
  ext (Iso.ext h)

/-- Identity modification `id σ : σ ⇛ σ`. -/
def id {F G : LinearMonoidalAutoequiv k C} (σ : LinearPseudonaturalIso F G) :
    InvertibleModification σ σ where
  hom := Iso.refl σ.obj
  comm X := by simp

@[simp] theorem id_hom_hom {F G : LinearMonoidalAutoequiv k C} (σ : LinearPseudonaturalIso F G) :
    (id σ).hom.hom = 𝟙 σ.obj := rfl
@[simp] theorem id_hom_inv {F G : LinearMonoidalAutoequiv k C} (σ : LinearPseudonaturalIso F G) :
    (id σ).hom.inv = 𝟙 σ.obj := rfl

/-- Vertical composition `Γ₁.vcomp Γ₂ : σ ⇛ υ` of 3-morphisms `Γ₁ : σ ⇛ τ` and `Γ₂ : τ ⇛ υ`. -/
def vcomp {F G : LinearMonoidalAutoequiv k C} {σ τ υ : LinearPseudonaturalIso F G}
    (Γ₁ : InvertibleModification σ τ) (Γ₂ : InvertibleModification τ υ) :
    InvertibleModification σ υ where
  hom := Γ₁.hom ≪≫ Γ₂.hom
  comm X := by
    simp only [Iso.trans_hom, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
      reassoc_of% (Γ₁.comm X), Category.assoc, Γ₂.comm X]

@[simp] theorem vcomp_hom_hom {F G : LinearMonoidalAutoequiv k C}
    {σ τ υ : LinearPseudonaturalIso F G} (Γ₁ : InvertibleModification σ τ)
    (Γ₂ : InvertibleModification τ υ) : (Γ₁.vcomp Γ₂).hom.hom = Γ₁.hom.hom ≫ Γ₂.hom.hom := rfl
@[simp] theorem vcomp_hom_inv {F G : LinearMonoidalAutoequiv k C}
    {σ τ υ : LinearPseudonaturalIso F G} (Γ₁ : InvertibleModification σ τ)
    (Γ₂ : InvertibleModification τ υ) : (Γ₁.vcomp Γ₂).hom.inv = Γ₂.hom.inv ≫ Γ₁.hom.inv := rfl

/-- Inverse modification `Γ.symm : τ ⇛ σ` of `Γ : σ ⇛ τ`. -/
def symm {F G : LinearMonoidalAutoequiv k C} {σ τ : LinearPseudonaturalIso F G}
    (Γ : InvertibleModification σ τ) : InvertibleModification τ σ where
  hom := Γ.hom.symm
  comm X := by rw [← cancel_mono (Γ.hom.hom ▷ G.equiv.functor.obj X)]; simp [Γ.comm X]

@[simp] theorem symm_hom_hom {F G : LinearMonoidalAutoequiv k C} {σ τ : LinearPseudonaturalIso F G}
    (Γ : InvertibleModification σ τ) : Γ.symm.hom.hom = Γ.hom.inv := rfl
@[simp] theorem symm_hom_inv {F G : LinearMonoidalAutoequiv k C} {σ τ : LinearPseudonaturalIso F G}
    (Γ : InvertibleModification σ τ) : Γ.symm.hom.inv = Γ.hom.hom := rfl
@[simp] theorem id_vcomp {F G : LinearMonoidalAutoequiv k C} {σ τ : LinearPseudonaturalIso F G}
    (Γ : InvertibleModification σ τ) : (id σ).vcomp Γ = Γ := by ext; simp
@[simp] theorem vcomp_id {F G : LinearMonoidalAutoequiv k C} {σ τ : LinearPseudonaturalIso F G}
    (Γ : InvertibleModification σ τ) : Γ.vcomp (id τ) = Γ := by ext; simp

/-- Vertical composition of invertible modifications is associative. -/
theorem vcomp_assoc {F G : LinearMonoidalAutoequiv k C} {σ τ υ φ : LinearPseudonaturalIso F G}
    (Γ₁ : InvertibleModification σ τ) (Γ₂ : InvertibleModification τ υ)
    (Γ₃ : InvertibleModification υ φ) :
    (Γ₁.vcomp Γ₂).vcomp Γ₃ = Γ₁.vcomp (Γ₂.vcomp Γ₃) := by ext; simp

@[simp] theorem vcomp_symm {F G : LinearMonoidalAutoequiv k C} {σ τ : LinearPseudonaturalIso F G}
    (Γ : InvertibleModification σ τ) : Γ.vcomp Γ.symm = id σ := by ext; simp
@[simp] theorem symm_vcomp {F G : LinearMonoidalAutoequiv k C} {σ τ : LinearPseudonaturalIso F G}
    (Γ : InvertibleModification σ τ) : Γ.symm.vcomp Γ = id τ := by ext; simp
@[simp] theorem symm_id {F G : LinearMonoidalAutoequiv k C} (σ : LinearPseudonaturalIso F G) :
    (id σ).symm = id σ := by ext; rfl
@[simp] theorem symm_symm {F G : LinearMonoidalAutoequiv k C} {σ τ : LinearPseudonaturalIso F G}
    (Γ : InvertibleModification σ τ) : Γ.symm.symm = Γ := by ext; rfl

/-- Inversion reverses vertical composition of invertible modifications. -/
theorem symm_vcomp_rev {F G : LinearMonoidalAutoequiv k C} {σ τ υ : LinearPseudonaturalIso F G}
    (Γ₁ : InvertibleModification σ τ) (Γ₂ : InvertibleModification τ υ) :
    (Γ₁.vcomp Γ₂).symm = Γ₂.symm.vcomp Γ₁.symm := by ext; simp

/-- Left whiskering of a modification `Γ : σ ⇛ τ` along a 1-morphism `K`. -/
def whiskerLeft (K : LinearMonoidalAutoequiv k C) {H H' : LinearMonoidalAutoequiv k C}
    {σ τ : LinearPseudonaturalIso H H'} (Γ : InvertibleModification σ τ) :
    InvertibleModification (LinearPseudonaturalIso.whiskerLeft K σ)
      (LinearPseudonaturalIso.whiskerLeft K τ) where
  hom := K.equiv.functor.mapIso Γ.hom
  comm X := by
    simp only [LinearPseudonaturalIso.whiskerLeft_obj,
      LinearPseudonaturalIso.whiskerLeft_iso_hom_app, Functor.mapIso_hom]
    dsimp [LinearMonoidalAutoequiv.comp, Equivalence.trans]
    rw [Category.assoc, Category.assoc, Functor.OplaxMonoidal.δ_natural_left]
    slice_lhs 2 3 => rw [← K.equiv.functor.map_comp, Γ.comm X, K.equiv.functor.map_comp]
    rw [Category.assoc, ← Functor.LaxMonoidal.μ_natural_right_assoc]

@[simp] theorem whiskerLeft_hom_hom (K : LinearMonoidalAutoequiv k C)
    {H H' : LinearMonoidalAutoequiv k C} {σ τ : LinearPseudonaturalIso H H'}
    (Γ : InvertibleModification σ τ) :
    (whiskerLeft K Γ).hom.hom = K.equiv.functor.map Γ.hom.hom := rfl

/-- Right whiskering of a modification `Γ : σ ⇛ τ` along a 1-morphism `H`. -/
def whiskerRight {K K' : LinearMonoidalAutoequiv k C} {σ τ : LinearPseudonaturalIso K K'}
    (Γ : InvertibleModification σ τ) (H : LinearMonoidalAutoequiv k C) :
    InvertibleModification (LinearPseudonaturalIso.whiskerRight σ H)
      (LinearPseudonaturalIso.whiskerRight τ H) where
  hom := Γ.hom
  comm X := by
    simpa [LinearPseudonaturalIso.whiskerRight_obj,
      LinearPseudonaturalIso.whiskerRight_iso_hom_app, LinearMonoidalAutoequiv.comp_functor_obj]
      using Γ.comm (H.equiv.functor.obj X)

@[simp] theorem whiskerRight_hom_hom {K K' : LinearMonoidalAutoequiv k C}
    {σ τ : LinearPseudonaturalIso K K'} (Γ : InvertibleModification σ τ)
    (H : LinearMonoidalAutoequiv k C) : (whiskerRight Γ H).hom.hom = Γ.hom.hom := rfl

/-- Horizontal composition `Γ₁.hcomp Γ₂ : σ₁.vcomp τ₁ ⇛ σ₂.vcomp τ₂` along vertical
composition of 2-morphisms. -/
def hcomp {F G H : LinearMonoidalAutoequiv k C} {σ₁ σ₂ : LinearPseudonaturalIso F G}
    {τ₁ τ₂ : LinearPseudonaturalIso G H} (Γ₁ : InvertibleModification σ₁ σ₂)
    (Γ₂ : InvertibleModification τ₁ τ₂) :
    InvertibleModification (σ₁.vcomp τ₁) (σ₂.vcomp τ₂) where
  hom := tensorIso Γ₁.hom Γ₂.hom
  comm X := by
    let FX := F.equiv.functor.obj X; let GX := G.equiv.functor.obj X
    let HX := H.equiv.functor.obj X
    simp only [LinearPseudonaturalIso.vcomp_obj, LinearPseudonaturalIso.vcomp_iso_hom_app,
      tensorIso_hom, tensorHom_def, Category.assoc, comp_whiskerRight,
      MonoidalCategory.whiskerLeft_comp]
    slice_lhs 6 7 => rw [← comp_whiskerRight, ← whisker_exchange, comp_whiskerRight]
    slice_lhs 5 6 => rw [← associator_inv_naturality_middle]
    slice_lhs 4 5 =>
      rw [← MonoidalCategory.whiskerLeft_comp, Γ₂.comm X, MonoidalCategory.whiskerLeft_comp]
    slice_lhs 3 4 => rw [← associator_naturality_right]
    have hex1 : (σ₁.iso.hom.app X ▷ τ₁.obj) ≫ ((σ₁.obj ⊗ GX) ◁ Γ₂.hom.hom) =
        ((FX ⊗ σ₁.obj) ◁ Γ₂.hom.hom) ≫ (σ₁.iso.hom.app X ▷ τ₂.obj) := by
      have h := (whisker_exchange (σ₁.iso.hom.app X) Γ₂.hom.hom).symm
      dsimp only [Functor.comp_obj, curriedTensor_obj_obj, Functor.flip_obj_obj] at h; exact h
    slice_lhs 2 3 => rw [hex1]
    slice_lhs 1 2 => rw [← associator_inv_naturality_right]
    slice_lhs 6 7 => rw [← associator_inv_naturality_left]
    have hex2 : (σ₁.obj ◁ τ₂.iso.hom.app X) ≫ (Γ₁.hom.hom ▷ (τ₂.obj ⊗ HX)) =
        (Γ₁.hom.hom ▷ (GX ⊗ τ₂.obj)) ≫ (σ₂.obj ◁ τ₂.iso.hom.app X) := by
      have h := whisker_exchange Γ₁.hom.hom (τ₂.iso.hom.app X)
      dsimp only [Functor.comp_obj, curriedTensor_obj_obj, Functor.flip_obj_obj] at h; exact h
    slice_lhs 5 6 => rw [hex2]
    slice_lhs 4 5 => rw [← associator_naturality_left]
    slice_lhs 3 4 => rw [← comp_whiskerRight, Γ₁.comm X, comp_whiskerRight]
    slice_lhs 2 3 => rw [← associator_inv_naturality_middle]
    slice_lhs 1 2 =>
      rw [← MonoidalCategory.whiskerLeft_comp, whisker_exchange, MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc]

@[simp] theorem hcomp_hom_hom {F G H : LinearMonoidalAutoequiv k C}
    {σ₁ σ₂ : LinearPseudonaturalIso F G} {τ₁ τ₂ : LinearPseudonaturalIso G H}
    (Γ₁ : InvertibleModification σ₁ σ₂) (Γ₂ : InvertibleModification τ₁ τ₂) :
    (Γ₁.hcomp Γ₂).hom.hom = Γ₁.hom.hom ⊗ₘ Γ₂.hom.hom := rfl

/-- Tensor product of modifications `Γ₁ : σ₁ ⇛ σ₂` (`K ⇒ K'`) and `Γ₂ : τ₁ ⇛ τ₂` (`H ⇒ H'`),
given by `K(Γ₂.hom) ⊗ Γ₁.hom`. -/
def tensor {K K' H H' : LinearMonoidalAutoequiv k C} {σ₁ σ₂ : LinearPseudonaturalIso K K'}
    {τ₁ τ₂ : LinearPseudonaturalIso H H'} (Γ₁ : InvertibleModification σ₁ σ₂)
    (Γ₂ : InvertibleModification τ₁ τ₂) : InvertibleModification (σ₁.tensor τ₁) (σ₂.tensor τ₂) :=
  hcomp (whiskerLeft K Γ₂) (whiskerRight Γ₁ H')

@[simp] theorem tensor_hom_hom {K K' H H' : LinearMonoidalAutoequiv k C}
    {σ₁ σ₂ : LinearPseudonaturalIso K K'} {τ₁ τ₂ : LinearPseudonaturalIso H H'}
    (Γ₁ : InvertibleModification σ₁ σ₂) (Γ₂ : InvertibleModification τ₁ τ₂) :
    (Γ₁.tensor Γ₂).hom.hom = K.equiv.functor.map Γ₂.hom.hom ⊗ₘ Γ₁.hom.hom := rfl

/-- Interchange modification (comparison constraint) between `σ.tensor τ` and `σ.tensorAlt τ`,
given by `σ.iso.app τ.obj`. -/
def interchange {K K' H H' : LinearMonoidalAutoequiv k C}
    (σ : LinearPseudonaturalIso K K') (τ : LinearPseudonaturalIso H H') :
    InvertibleModification (σ.tensor τ) (σ.tensorAlt τ) where
  hom := σ.iso.app τ.obj
  comm X := by
    let Y := H'.equiv.functor.obj X; let FK := K.equiv.functor; let FK' := K'.equiv.functor
    simp only [LinearPseudonaturalIso.tensor, LinearPseudonaturalIso.tensorAlt,
      LinearPseudonaturalIso.vcomp_obj, LinearPseudonaturalIso.vcomp_iso_hom_app,
      LinearPseudonaturalIso.whiskerLeft_obj, LinearPseudonaturalIso.whiskerLeft_iso_hom_app,
      LinearPseudonaturalIso.whiskerRight_obj, LinearPseudonaturalIso.whiskerRight_iso_hom_app,
      LinearMonoidalAutoequiv.comp_functor_obj, Functor.comp_obj, curriedTensor_obj_obj,
      Functor.flip_obj_obj, Iso.app_hom]
    have hcomp1 : (α_ (FK.obj τ.obj) (FK.obj Y) σ.obj).hom ≫
        (FK.obj τ.obj ◁ σ.iso.hom.app Y) ≫ (α_ (FK.obj τ.obj) σ.obj (FK'.obj Y)).inv ≫
        (σ.iso.hom.app τ.obj ▷ FK'.obj Y) =
        (Functor.LaxMonoidal.μ FK τ.obj Y ▷ σ.obj) ≫ σ.iso.hom.app (τ.obj ⊗ Y) ≫
        (σ.obj ◁ Functor.OplaxMonoidal.δ FK' τ.obj Y) ≫
        (α_ σ.obj (FK'.obj τ.obj) (FK'.obj Y)).inv := by
      have hcancel : (α_ σ.obj (FK'.obj τ.obj) (FK'.obj Y)).hom ≫
          (σ.obj ◁ Functor.LaxMonoidal.μ FK' τ.obj Y) ≫
          (σ.obj ◁ Functor.OplaxMonoidal.δ FK' τ.obj Y) ≫
          (α_ σ.obj (FK'.obj τ.obj) (FK'.obj Y)).inv =
          𝟙 ((FK' ⋙ tensorLeft σ.obj).obj τ.obj ⊗ FK'.obj Y) := by
        slice_lhs 2 3 =>
          rw [← MonoidalCategory.whiskerLeft_comp, Functor.Monoidal.μ_δ,
            MonoidalCategory.whiskerLeft_id]
        rw [Category.id_comp, Iso.hom_inv_id]; rfl
      have htc : (α_ (FK.obj τ.obj) (FK.obj Y) σ.obj).hom ≫ (FK.obj τ.obj ◁ σ.iso.hom.app Y) ≫
          (α_ (FK.obj τ.obj) σ.obj (FK'.obj Y)).inv ≫ (σ.iso.hom.app τ.obj ▷ FK'.obj Y) ≫
          (α_ σ.obj (FK'.obj τ.obj) (FK'.obj Y)).hom ≫
          (σ.obj ◁ Functor.LaxMonoidal.μ FK' τ.obj Y) =
          (Functor.LaxMonoidal.μ FK τ.obj Y ▷ σ.obj) ≫ σ.iso.hom.app (τ.obj ⊗ Y) :=
        (σ.tensor_compat τ.obj Y).symm
      rw [← Category.comp_id (σ.iso.hom.app τ.obj ▷ FK'.obj Y), ← hcancel, reassoc_of% htc]
    simp only [comp_whiskerRight, Category.assoc]
    erw [hcomp1]
    slice_lhs 4 5 => rw [← comp_whiskerRight, Functor.Monoidal.δ_μ, id_whiskerRight]
    rw [Category.id_comp]
    have hnat : (FK.map (τ.iso.hom.app X) ▷ σ.obj) ≫ σ.iso.hom.app (τ.obj ⊗ Y) =
        σ.iso.hom.app (H.equiv.functor.obj X ⊗ τ.obj) ≫ (σ.obj ◁ FK'.map (τ.iso.hom.app X)) :=
      σ.iso.hom.naturality (τ.iso.hom.app X)
    slice_lhs 3 4 => rw [hnat]
    slice_lhs 2 3 => rw [σ.tensor_compat (H.equiv.functor.obj X) τ.obj]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc]; rfl

/-- Associator modification `(σ.vcomp τ).vcomp υ ⇛ σ.vcomp (τ.vcomp υ)`. -/
def associator {F G H E : LinearMonoidalAutoequiv k C} (σ : LinearPseudonaturalIso F G)
    (τ : LinearPseudonaturalIso G H) (υ : LinearPseudonaturalIso H E) :
    InvertibleModification ((σ.vcomp τ).vcomp υ) (σ.vcomp (τ.vcomp υ)) where
  hom := α_ σ.obj τ.obj υ.obj
  comm X := by
    let FX := F.equiv.functor.obj X; let GX := G.equiv.functor.obj X
    let HX := H.equiv.functor.obj X; let EX := E.equiv.functor.obj X
    dsimp only [LinearPseudonaturalIso.vcomp_obj, LinearPseudonaturalIso.vcomp_iso_hom_app]
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    have hb1 : (σ.iso.hom.app X ▷ τ.obj) ▷ υ.obj = (α_ (FX ⊗ σ.obj) τ.obj υ.obj).hom ≫
        (σ.iso.hom.app X ▷ (τ.obj ⊗ υ.obj)) ≫ (α_ (σ.obj ⊗ GX) τ.obj υ.obj).inv := by
      rw [← associator_naturality_left_assoc]; simp [GX]
    have hb2 : (σ.obj ◁ τ.iso.hom.app X) ▷ υ.obj = (α_ σ.obj (GX ⊗ τ.obj) υ.obj).hom ≫
        (σ.obj ◁ (τ.iso.hom.app X ▷ υ.obj)) ≫ (α_ σ.obj (τ.obj ⊗ HX) υ.obj).inv := by
      rw [← associator_naturality_middle_assoc]; simp; rfl
    have hb3 : (σ.obj ⊗ τ.obj) ◁ υ.iso.hom.app X = (α_ σ.obj τ.obj (HX ⊗ υ.obj)).hom ≫
        (σ.obj ◁ (τ.obj ◁ υ.iso.hom.app X)) ≫ (α_ σ.obj τ.obj (υ.obj ⊗ EX)).inv := by
      rw [← associator_naturality_right_assoc]; simp; rfl
    rw [hb1, hb2, hb3]; simp only [Category.assoc]
    have hc1 : (α_ FX (σ.obj ⊗ τ.obj) υ.obj).inv ≫ (α_ FX σ.obj τ.obj).inv ▷ υ.obj ≫
        (α_ (FX ⊗ σ.obj) τ.obj υ.obj).hom = FX ◁ (α_ σ.obj τ.obj υ.obj).hom ≫
        (α_ FX σ.obj (τ.obj ⊗ υ.obj)).inv := by monoidal_coherence
    have hc2 : (α_ (σ.obj ⊗ GX) τ.obj υ.obj).inv ≫ (α_ σ.obj GX τ.obj).hom ▷ υ.obj ≫
        (α_ σ.obj (GX ⊗ τ.obj) υ.obj).hom = (α_ σ.obj GX (τ.obj ⊗ υ.obj)).hom ≫
        σ.obj ◁ (α_ GX τ.obj υ.obj).inv := by monoidal_coherence
    have hc3 : (α_ σ.obj (τ.obj ⊗ HX) υ.obj).inv ≫ (α_ σ.obj τ.obj HX).inv ▷ υ.obj ≫
        (α_ (σ.obj ⊗ τ.obj) HX υ.obj).hom ≫ (α_ σ.obj τ.obj (HX ⊗ υ.obj)).hom =
        σ.obj ◁ (α_ τ.obj HX υ.obj).hom := by monoidal_coherence
    have hc4 : (α_ σ.obj τ.obj (υ.obj ⊗ EX)).inv ≫ (α_ (σ.obj ⊗ τ.obj) υ.obj EX).inv ≫
        (α_ σ.obj τ.obj υ.obj).hom ▷ EX = σ.obj ◁ (α_ τ.obj υ.obj EX).inv ≫
        (α_ σ.obj (τ.obj ⊗ υ.obj) EX).inv := by monoidal_coherence
    slice_lhs 1 3 => rw [hc1]
    slice_lhs 4 6 => rw [hc2]
    slice_lhs 7 10 => rw [hc3]
    slice_lhs 9 11 => rw [hc4]

section ScalarAction

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Scalar `kˣ`-action on invertible modifications, scaling `hom` by `a : k` and `inv` by
`a⁻¹ : k`. -/
instance instSMulUnits {F G : LinearMonoidalAutoequiv k C}
    {σ τ : LinearPseudonaturalIso F G} : SMul kˣ (InvertibleModification σ τ) where
  smul a Γ :=
    { hom :=
        { hom := (a : k) • Γ.hom.hom
          inv := ((a⁻¹ : kˣ) : k) • Γ.hom.inv
          hom_inv_id := by
            rw [Linear.smul_comp, Linear.comp_smul, smul_smul, ← Units.val_mul,
              mul_inv_cancel, Units.val_one, one_smul, Γ.hom.hom_inv_id]
          inv_hom_id := by
            rw [Linear.smul_comp, Linear.comp_smul, smul_smul, ← Units.val_mul,
              inv_mul_cancel, Units.val_one, one_smul, Γ.hom.inv_hom_id] }
      comm X := by
        dsimp only
        rw [MonoidalLinear.smul_whiskerRight, Linear.comp_smul, Γ.comm X,
          MonoidalLinear.whiskerLeft_smul, Linear.smul_comp] }

@[simp] theorem smul_hom_hom {F G : LinearMonoidalAutoequiv k C} {σ τ : LinearPseudonaturalIso F G}
    (a : kˣ) (Γ : InvertibleModification σ τ) : (a • Γ).hom.hom = (a : k) • Γ.hom.hom := rfl
@[simp] theorem smul_hom_inv {F G : LinearMonoidalAutoequiv k C} {σ τ : LinearPseudonaturalIso F G}
    (a : kˣ) (Γ : InvertibleModification σ τ) :
    (a • Γ).hom.inv = ((a⁻¹ : kˣ) : k) • Γ.hom.inv := rfl

/-- Multiplicative `kˣ`-action on parallel invertible modifications. -/
instance instMulActionUnits {F G : LinearMonoidalAutoequiv k C}
    {σ τ : LinearPseudonaturalIso F G} : MulAction kˣ (InvertibleModification σ τ) where
  one_smul Γ := by ext; simp
  mul_smul a b Γ := by ext; simp [mul_smul]

/-- Vertical composition intertwines the `kˣ`-action on the left. -/
@[simp] theorem smul_vcomp {F G : LinearMonoidalAutoequiv k C} {σ τ υ : LinearPseudonaturalIso F G}
    (a : kˣ) (Γ₁ : InvertibleModification σ τ) (Γ₂ : InvertibleModification τ υ) :
    (a • Γ₁).vcomp Γ₂ = a • (Γ₁.vcomp Γ₂) := by ext; simp
/-- Vertical composition intertwines the `kˣ`-action on the right. -/
@[simp] theorem vcomp_smul {F G : LinearMonoidalAutoequiv k C} {σ τ υ : LinearPseudonaturalIso F G}
    (Γ₁ : InvertibleModification σ τ) (a : kˣ) (Γ₂ : InvertibleModification τ υ) :
    Γ₁.vcomp (a • Γ₂) = a • (Γ₁.vcomp Γ₂) := by ext; simp
/-- Inversion of modifications sends `a • Γ` to `a⁻¹ • Γ.symm`. -/
@[simp] theorem smul_symm {F G : LinearMonoidalAutoequiv k C} {σ τ : LinearPseudonaturalIso F G}
    (a : kˣ) (Γ : InvertibleModification σ τ) : (a • Γ).symm = a⁻¹ • Γ.symm := by ext; simp
/-- Left whiskering of modifications intertwines the `kˣ`-action. -/
@[simp] theorem whiskerLeft_smul (K : LinearMonoidalAutoequiv k C)
    {H H' : LinearMonoidalAutoequiv k C} {σ τ : LinearPseudonaturalIso H H'} (a : kˣ)
    (Γ : InvertibleModification σ τ) : whiskerLeft K (a • Γ) = a • whiskerLeft K Γ := by
  ext; simp; rfl
/-- Right whiskering of modifications intertwines the `kˣ`-action. -/
@[simp] theorem whiskerRight_smul {K K' : LinearMonoidalAutoequiv k C}
    {σ τ : LinearPseudonaturalIso K K'} (a : kˣ) (Γ : InvertibleModification σ τ)
    (H : LinearMonoidalAutoequiv k C) : whiskerRight (a • Γ) H = a • whiskerRight Γ H := by ext; rfl
/-- Horizontal composition of modifications intertwines the `kˣ`-action on the left. -/
@[simp] theorem smul_hcomp {F G H : LinearMonoidalAutoequiv k C}
    {σ₁ σ₂ : LinearPseudonaturalIso F G} {τ₁ τ₂ : LinearPseudonaturalIso G H} (a : kˣ)
    (Γ₁ : InvertibleModification σ₁ σ₂) (Γ₂ : InvertibleModification τ₁ τ₂) :
    (a • Γ₁).hcomp Γ₂ = a • (Γ₁.hcomp Γ₂) := by ext; simp [tensorHom_def]; rfl
/-- Horizontal composition of modifications intertwines the `kˣ`-action on the right. -/
@[simp] theorem hcomp_smul {F G H : LinearMonoidalAutoequiv k C}
    {σ₁ σ₂ : LinearPseudonaturalIso F G} {τ₁ τ₂ : LinearPseudonaturalIso G H}
    (Γ₁ : InvertibleModification σ₁ σ₂) (a : kˣ) (Γ₂ : InvertibleModification τ₁ τ₂) :
    Γ₁.hcomp (a • Γ₂) = a • (Γ₁.hcomp Γ₂) := by ext; simp [tensorHom_def]; rfl
/-- Tensor product of modifications intertwines the `kˣ`-action on the left. -/
@[simp] theorem smul_tensor {K K' H H' : LinearMonoidalAutoequiv k C}
    {σ₁ σ₂ : LinearPseudonaturalIso K K'} {τ₁ τ₂ : LinearPseudonaturalIso H H'} (a : kˣ)
    (Γ₁ : InvertibleModification σ₁ σ₂) (Γ₂ : InvertibleModification τ₁ τ₂) :
    (a • Γ₁).tensor Γ₂ = a • (Γ₁.tensor Γ₂) := by ext; simp [tensorHom_def]; rfl
/-- Tensor product of modifications intertwines the `kˣ`-action on the right. -/
@[simp] theorem tensor_smul {K K' H H' : LinearMonoidalAutoequiv k C}
    {σ₁ σ₂ : LinearPseudonaturalIso K K'} {τ₁ τ₂ : LinearPseudonaturalIso H H'}
    (Γ₁ : InvertibleModification σ₁ σ₂) (a : kˣ) (Γ₂ : InvertibleModification τ₁ τ₂) :
    Γ₁.tensor (a • Γ₂) = a • (Γ₁.tensor Γ₂) := by ext; simp [tensorHom_def]; rfl

/-- When the canonical map `k → End (𝟙_ C)` is injective, the `kˣ`-action on parallel invertible
modifications is free. -/
theorem smul_right_cancel_of_unitEnd_injective (hEnd : Function.Injective fun c : k ↦ c • 𝟙 (𝟙_ C))
    {F G : LinearMonoidalAutoequiv k C} {σ τ : LinearPseudonaturalIso F G} {a b : kˣ}
    (Γ : InvertibleModification σ τ) (h : a • Γ = b • Γ) : a = b := by
  have h1 : (a : k) • 𝟙 σ.obj = (b : k) • 𝟙 σ.obj := by
    simpa [Linear.smul_comp, Γ.hom.hom_inv_id] using
      congrArg (fun M : InvertibleModification σ τ ↦ M.hom.hom ≫ Γ.hom.inv) h
  exact Units.ext <| hEnd <| by
    simpa [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul,
      MonoidalCategory.whiskerLeft_id, σ.leftInv.inv_hom_id] using
      congrArg (fun f ↦ σ.leftInv.inv ≫ (σ.invObj ◁ f) ≫ σ.leftInv.hom) h1

/-- When `End (𝟙_ C) ≅ k` via `c ↦ c • 𝟙 (𝟙_ C)`, parallel invertible modifications form a
`kˣ`-torsor: any two parallel modifications differ by a unique unit in `kˣ`. -/
theorem existsUnique_smul_eq (hEnd : Function.Bijective fun c : k ↦ c • 𝟙 (𝟙_ C))
    {F G : LinearMonoidalAutoequiv k C} {σ τ : LinearPseudonaturalIso F G}
    (Γ₁ Γ₂ : InvertibleModification σ τ) : ∃! a : kˣ, a • Γ₁ = Γ₂ := by
  let φ : σ.obj ≅ σ.obj := Γ₂.hom ≪≫ Γ₁.hom.symm
  let ψ : 𝟙_ C ≅ 𝟙_ C := σ.leftInv.symm ≪≫ whiskerLeftIso σ.invObj φ ≪≫ σ.leftInv
  obtain ⟨a, ha⟩ := hEnd.2 ψ.hom; obtain ⟨b, hb⟩ := hEnd.2 ψ.inv
  have hab : a * b = 1 := hEnd.1 <| by
    simpa [Linear.smul_comp, Linear.comp_smul, smul_smul, mul_comm] using
      (congrArg₂ (· ≫ ·) ha hb).trans ψ.hom_inv_id
  have hba : b * a = 1 := hEnd.1 <| by
    simpa [Linear.smul_comp, Linear.comp_smul, smul_smul, mul_comm] using
      (congrArg₂ (· ≫ ·) hb ha).trans ψ.inv_hom_id
  let u : kˣ := ⟨a, b, hab, hba⟩
  have hφ : φ.hom = (u : k) • 𝟙 σ.obj := by
    apply σ.invObj_whiskerLeft_injective
    rw [show σ.invObj ◁ φ.hom = σ.leftInv.hom ≫ ψ.hom ≫ σ.leftInv.inv by simp [ψ], ← ha,
      Linear.smul_comp, Linear.comp_smul, Category.id_comp, σ.leftInv.hom_inv_id,
      MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id]
  have hu : u • Γ₁ = Γ₂ := by
    ext; simpa [φ, Linear.smul_comp] using (congrArg (· ≫ Γ₁.hom.hom) hφ).symm
  exact ⟨u, hu, fun v hv ↦ smul_right_cancel_of_unitEnd_injective hEnd.1 Γ₁ (hv.trans hu.symm)⟩

/-- When `End (𝟙_ C) ≅ k` via `c ↦ c • 𝟙 (𝟙_ C)`, any nonempty type of parallel invertible
modifications carries a `Torsor kˣ` structure. -/
@[instance_reducible]
def torsorOfUnitEndBijective (hEnd : Function.Bijective fun c : k ↦ c • 𝟙 (𝟙_ C))
    {F G : LinearMonoidalAutoequiv k C} {σ τ : LinearPseudonaturalIso F G}
    [Nonempty (InvertibleModification σ τ)] : Torsor kˣ (InvertibleModification σ τ) where
  sdiv Γ₁ Γ₂ := (existsUnique_smul_eq hEnd Γ₂ Γ₁).choose
  sdiv_smul' Γ₁ Γ₂ := (existsUnique_smul_eq hEnd Γ₂ Γ₁).choose_spec.1
  smul_sdiv' a Γ := ((existsUnique_smul_eq hEnd Γ (a • Γ)).choose_spec.2 a rfl).symm

end ScalarAction

end InvertibleModification

end LinearThreeGroup

/-! ### 3. `π`-Anomalous Actions -/

section AnomalousAction

variable (k : Type w) [CommRing k] (Q : Type uQ) [Group Q] (C : Type u) [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C]

/-- A `π`-anomalous action of a group `Q` on a `k`-linear monoidal category `C`, i.e., a
`kˣ`-linear monoidal 2-functor `3-Gr(Q, π) → 2-Aut_⊗(C)`. -/
structure AnomalousAction (π : NormalizedFourCocycle Q k) where
  /-- Assignment of a linear monoidal autoequivalence `act q` to each `q : Q`. -/
  act : Q → LinearMonoidalAutoequiv k C
  /-- Unit coherence 2-morphism `act 1 ⇒ id k C`. -/
  unit : LinearPseudonaturalIso (act 1) (LinearMonoidalAutoequiv.id k C)
  /-- Multiplication coherence 2-morphisms `(act q).comp (act r) ⇒ act (q * r)`. -/
  comp : ∀ q r : Q, LinearPseudonaturalIso ((act q).comp (act r)) (act (q * r))
  /-- Associator 3-morphisms between the two composites on `q, r, s : Q`. -/
  assoc : ∀ q r s : Q, InvertibleModification
    ((LinearPseudonaturalIso.vcomp (LinearPseudonaturalIso.whiskerLeft (act q) (comp r s))
        (comp q (r * s))).reassocSource.castTarget (congrArg act (mul_assoc q r s).symm))
    (LinearPseudonaturalIso.vcomp (LinearPseudonaturalIso.whiskerRight (comp q r) (act s))
      (comp (q * r) s))
  /-- Left unitor 3-morphisms `comp 1 q ⇛ (whiskerRight unit (act q)).vcomp (leftUnitorAuto _)`. -/
  leftUnitor : ∀ q : Q, InvertibleModification ((comp 1 q).castTarget (congrArg act (one_mul q)))
    (LinearPseudonaturalIso.vcomp (LinearPseudonaturalIso.whiskerRight unit (act q))
      (LinearPseudonaturalIso.leftUnitorAuto (act q)))
  /-- Right unitor 3-morphisms
  `comp q 1 ⇛ (whiskerLeft (act q) unit).vcomp (rightUnitorAuto _)`. -/
  rightUnitor : ∀ q : Q, InvertibleModification ((comp q 1).castTarget (congrArg act (mul_one q)))
    (LinearPseudonaturalIso.vcomp (LinearPseudonaturalIso.whiskerLeft (act q) unit)
      (LinearPseudonaturalIso.rightUnitorAuto (act q)))
  /-- Stasheff pentagonator coherence equation twisted by the 4-cocycle scalar `π.π q r s t`. -/
  pentagonator : ∀ q r s t : Q,
    ((Functor.LaxMonoidal.μ (act q).equiv.functor
          ((act r).equiv.functor.obj (comp s t).obj) (comp r (s * t)).obj ≫
        (act q).equiv.functor.map (assoc r s t).hom.hom ≫
        Functor.OplaxMonoidal.δ (act q).equiv.functor
          (comp r s).obj (comp (r * s) t).obj) ▷ (comp q (r * (s * t))).obj) ≫
      (((act q).equiv.functor.obj (comp r s).obj ⊗
          (act q).equiv.functor.obj (comp (r * s) t).obj) ◁
        eqToHom (congrArg (fun x ↦ (comp q x).obj) (mul_assoc r s t).symm)) ≫
      (α_ ((act q).equiv.functor.obj (comp r s).obj)
        ((act q).equiv.functor.obj (comp (r * s) t).obj) (comp q ((r * s) * t)).obj).hom ≫
      ((act q).equiv.functor.obj (comp r s).obj ◁ (assoc q (r * s) t).hom.hom) ≫
      (α_ ((act q).equiv.functor.obj (comp r s).obj) (comp q (r * s)).obj
        (comp (q * (r * s)) t).obj).inv ≫
      ((assoc q r s).hom.hom ▷ (comp (q * (r * s)) t).obj) ≫
      (((comp q r).obj ⊗ (comp (q * r) s).obj) ◁
        eqToHom (congrArg (fun x ↦ (comp x t).obj) (mul_assoc q r s).symm)) =
    (π.π q r s t : k) •
      ((α_ ((act q).equiv.functor.obj ((act r).equiv.functor.obj (comp s t).obj))
          ((act q).equiv.functor.obj (comp r (s * t)).obj) (comp q (r * (s * t))).obj).hom ≫
        ((act q).equiv.functor.obj ((act r).equiv.functor.obj (comp s t).obj) ◁
          (assoc q r (s * t)).hom.hom) ≫
        (α_ ((act q).equiv.functor.obj ((act r).equiv.functor.obj (comp s t).obj))
          (comp q r).obj (comp (q * r) (s * t)).obj).inv ≫
        ((comp q r).iso.hom.app (comp s t).obj ▷ (comp (q * r) (s * t)).obj) ≫
        (α_ (comp q r).obj ((act (q * r)).equiv.functor.obj (comp s t).obj)
          (comp (q * r) (s * t)).obj).hom ≫
        ((comp q r).obj ◁ (assoc (q * r) s t).hom.hom) ≫
        (α_ (comp q r).obj (comp (q * r) s).obj (comp ((q * r) * s) t).obj).inv)
  /-- Middle triangle coherence equation relating `assoc q 1 r`, `leftUnitor r`, and
  `rightUnitor q`. -/
  triangle : ∀ q r : Q,
    ((act q).equiv.functor.map ((leftUnitor r).hom.hom ≫ (ρ_ unit.obj).hom) ▷
        (comp q (1 * r)).obj) ≫
      ((act q).equiv.functor.obj unit.obj ◁
        eqToHom (congrArg (fun x ↦ (comp q x).obj) (one_mul r))) =
    (assoc q 1 r).hom.hom ≫
      (((rightUnitor q).hom.hom ≫ (ρ_ ((act q).equiv.functor.obj unit.obj)).hom) ▷
        (comp (q * 1) r).obj) ≫
      ((act q).equiv.functor.obj unit.obj ◁
        eqToHom (congrArg (fun x ↦ (comp x r).obj) (mul_one q)))
  /-- Left triangle coherence equation relating `assoc 1 q r`, `leftUnitor (q * r)`,
  `leftUnitor q`, and `unit.iso`. -/
  leftTriangle : ∀ q r : Q,
    ((act 1).equiv.functor.obj (comp q r).obj ◁
        ((leftUnitor (q * r)).hom.hom ≫ (ρ_ unit.obj).hom)) ≫
      unit.iso.hom.app (comp q r).obj =
    (assoc 1 q r).hom.hom ≫
      (((leftUnitor q).hom.hom ≫ (ρ_ unit.obj).hom) ▷ (comp (1 * q) r).obj) ≫
      (unit.obj ◁ eqToHom (congrArg (fun x ↦ (comp x r).obj) (one_mul q)))
  /-- Right triangle coherence equation relating `assoc q r 1`, `rightUnitor r`,
  `rightUnitor (q * r)`, and `(comp q r).iso`. -/
  rightTriangle : ∀ q r : Q,
    ((act q).equiv.functor.map
        ((rightUnitor r).hom.hom ≫ (ρ_ ((act r).equiv.functor.obj unit.obj)).hom) ▷
        (comp q (r * 1)).obj) ≫
      ((act q).equiv.functor.obj ((act r).equiv.functor.obj unit.obj) ◁
        eqToHom (congrArg (fun x ↦ (comp q x).obj) (mul_one r))) ≫
      (comp q r).iso.hom.app unit.obj =
    (assoc q r 1).hom.hom ≫
      ((comp q r).obj ◁
        ((rightUnitor (q * r)).hom.hom ≫ (ρ_ ((act (q * r)).equiv.functor.obj unit.obj)).hom))

namespace AnomalousAction

section

variable {k Q C} {π : NormalizedFourCocycle Q k}

/-- Underlying isomorphism `(α.comp 1 q).obj ≅ α.unit.obj` obtained from `α.leftUnitor q`. -/
def leftUnitorIso (α : AnomalousAction k Q C π) (q : Q) : (α.comp 1 q).obj ≅ α.unit.obj :=
  (α.leftUnitor q).hom ≪≫ ρ_ α.unit.obj

/-- Underlying isomorphism `(α.comp q 1).obj ≅ (α.act q).equiv.functor.obj α.unit.obj`
obtained from `α.rightUnitor q`. -/
def rightUnitorIso (α : AnomalousAction k Q C π) (q : Q) :
    (α.comp q 1).obj ≅ (α.act q).equiv.functor.obj α.unit.obj :=
  (α.rightUnitor q).hom ≪≫ ρ_ ((α.act q).equiv.functor.obj α.unit.obj)

/-- Underlying associator isomorphism on representing objects from `α.assoc q r s`. -/
def assocIso (α : AnomalousAction k Q C π) (q r s : Q) :
    (α.act q).equiv.functor.obj (α.comp r s).obj ⊗ (α.comp q (r * s)).obj ≅
      (α.comp q r).obj ⊗ (α.comp (q * r) s).obj :=
  (α.assoc q r s).hom

end

/-- The trivial `1`-anomalous action of `Q` on `C`. -/
def trivial : AnomalousAction k Q C (NormalizedFourCocycle.trivial Q k) where
  act _ := LinearMonoidalAutoequiv.id k C
  unit := LinearPseudonaturalIso.id (LinearMonoidalAutoequiv.id k C)
  comp _ _ := LinearPseudonaturalIso.leftUnitorAuto (LinearMonoidalAutoequiv.id k C)
  assoc q r s :=
    { hom := Iso.refl (𝟙_ C ⊗ 𝟙_ C)
      comm X := by
        simp only [LinearPseudonaturalIso.castTarget_iso_hom_app,
          LinearPseudonaturalIso.reassocSource_iso_hom_app,
          LinearPseudonaturalIso.vcomp_iso_hom_app, LinearPseudonaturalIso.whiskerLeft_iso_hom_app,
          LinearPseudonaturalIso.whiskerRight_iso_hom_app,
          LinearPseudonaturalIso.leftUnitorAuto_iso_hom_app,
          LinearPseudonaturalIso.reassocSource_obj, LinearPseudonaturalIso.vcomp_obj,
          LinearPseudonaturalIso.whiskerLeft_obj, LinearPseudonaturalIso.whiskerRight_obj,
          LinearPseudonaturalIso.leftUnitorAuto_obj, LinearMonoidalAutoequiv.comp_functor_obj,
          LinearMonoidalAutoequiv.id_functor_obj, LinearMonoidalAutoequiv.id_μ,
          LinearMonoidalAutoequiv.id_δ, Iso.refl_hom, Category.id_comp]
        erw [LinearMonoidalAutoequiv.id_functor_map, eqToHom_refl]
        simp only [MonoidalCategory.whiskerLeft_id]; monoidal_coherence }
  leftUnitor q :=
    { hom := (ρ_ (𝟙_ C)).symm
      comm X := by
        simp only [LinearPseudonaturalIso.castTarget_iso_hom_app,
          LinearPseudonaturalIso.vcomp_iso_hom_app, LinearPseudonaturalIso.whiskerRight_iso_hom_app,
          LinearPseudonaturalIso.leftUnitorAuto_iso_hom_app, LinearPseudonaturalIso.id_iso_hom_app,
          LinearPseudonaturalIso.whiskerRight_obj, LinearPseudonaturalIso.leftUnitorAuto_obj,
          LinearPseudonaturalIso.id_obj, LinearMonoidalAutoequiv.comp_functor_obj,
          LinearMonoidalAutoequiv.id_functor_obj, Iso.symm_hom]
        erw [eqToHom_refl]; simp only [MonoidalCategory.whiskerLeft_id]; monoidal_coherence }
  rightUnitor q :=
    { hom := (ρ_ (𝟙_ C)).symm
      comm X := by
        simp only [LinearPseudonaturalIso.castTarget_iso_hom_app,
          LinearPseudonaturalIso.vcomp_iso_hom_app, LinearPseudonaturalIso.whiskerLeft_iso_hom_app,
          LinearPseudonaturalIso.leftUnitorAuto_iso_hom_app,
          LinearPseudonaturalIso.rightUnitorAuto_iso_hom_app, LinearPseudonaturalIso.id_iso_hom_app,
          LinearPseudonaturalIso.whiskerLeft_obj, LinearPseudonaturalIso.leftUnitorAuto_obj,
          LinearPseudonaturalIso.rightUnitorAuto_obj, LinearPseudonaturalIso.id_obj,
          LinearMonoidalAutoequiv.comp_functor_obj, LinearMonoidalAutoequiv.id_functor_obj,
          LinearMonoidalAutoequiv.id_μ, LinearMonoidalAutoequiv.id_δ, Iso.symm_hom,
          Category.id_comp]
        erw [LinearMonoidalAutoequiv.id_functor_map, eqToHom_refl]
        simp only [MonoidalCategory.whiskerLeft_id]; monoidal_coherence }
  pentagonator q r s t := by
    simp only [NormalizedFourCocycle.trivial_π, Units.val_one,
      LinearPseudonaturalIso.leftUnitorAuto_obj, LinearPseudonaturalIso.leftUnitorAuto_iso_hom_app,
      LinearMonoidalAutoequiv.id_functor_obj, LinearMonoidalAutoequiv.id_μ,
      LinearMonoidalAutoequiv.id_δ, Iso.refl_hom, Category.id_comp]
    erw [LinearMonoidalAutoequiv.id_functor_map, eqToHom_refl]
    change ((𝟙 (𝟙_ C ⊗ 𝟙_ C) ≫ 𝟙 (𝟙_ C ⊗ 𝟙_ C)) ▷ 𝟙_ C) ≫ (𝟙_ C ⊗ 𝟙_ C) ◁ 𝟙 (𝟙_ C) ≫
        (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom ≫ 𝟙_ C ◁ 𝟙 (𝟙_ C ⊗ 𝟙_ C) ≫
        (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).inv ≫ 𝟙 (𝟙_ C ⊗ 𝟙_ C) ▷ 𝟙_ C ≫ (𝟙_ C ⊗ 𝟙_ C) ◁ 𝟙 (𝟙_ C) =
      ((1 : kˣ) : k) • ((α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom ≫ 𝟙_ C ◁ 𝟙 (𝟙_ C ⊗ 𝟙_ C) ≫
        (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).inv ≫ ((ρ_ (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).inv) ▷ 𝟙_ C ≫
        (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom ≫ 𝟙_ C ◁ 𝟙 (𝟙_ C ⊗ 𝟙_ C) ≫
        (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).inv)
    simp only [Units.val_one, one_smul, Category.id_comp, MonoidalCategory.whiskerLeft_id,
      id_whiskerRight]
    monoidal_coherence
  triangle q r := by
    change (((ρ_ (𝟙_ C)).inv ≫ (ρ_ (𝟙_ C)).hom) ▷ 𝟙_ C) ≫ (𝟙_ C ◁ 𝟙 (𝟙_ C)) =
      𝟙 (𝟙_ C ⊗ 𝟙_ C) ≫ (((ρ_ (𝟙_ C)).inv ≫ (ρ_ (𝟙_ C)).hom) ▷ 𝟙_ C) ≫ (𝟙_ C ◁ 𝟙 (𝟙_ C))
    simp
  leftTriangle q r := by
    simp only [LinearPseudonaturalIso.id_iso_hom_app]
    change (𝟙_ C ◁ ((ρ_ (𝟙_ C)).inv ≫ (ρ_ (𝟙_ C)).hom)) ≫ ((ρ_ (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).inv) =
      𝟙 (𝟙_ C ⊗ 𝟙_ C) ≫ (((ρ_ (𝟙_ C)).inv ≫ (ρ_ (𝟙_ C)).hom) ▷ 𝟙_ C) ≫ (𝟙_ C ◁ 𝟙 (𝟙_ C))
    simp only [Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, id_whiskerRight, Category.id_comp]
    monoidal_coherence
  rightTriangle q r := by
    simp only [LinearPseudonaturalIso.leftUnitorAuto_iso_hom_app]
    change (((ρ_ (𝟙_ C)).inv ≫ (ρ_ (𝟙_ C)).hom) ▷ 𝟙_ C) ≫ (𝟙_ C ◁ 𝟙 (𝟙_ C)) ≫
        ((ρ_ (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).inv) =
      𝟙 (𝟙_ C ⊗ 𝟙_ C) ≫ (𝟙_ C ◁ ((ρ_ (𝟙_ C)).inv ≫ (ρ_ (𝟙_ C)).hom))
    simp only [Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, id_whiskerRight, Category.id_comp]
    monoidal_coherence

section Twist

variable {k Q C} [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Twisting the associator 3-morphisms of a `π`-anomalous action `α` by a normalized
3-cochain `β : Q → Q → Q → kˣ` produces a `(π * coboundary β)`-anomalous action. -/
def twistAssoc {π : NormalizedFourCocycle Q k} (α : AnomalousAction k Q C π)
    (β : Q → Q → Q → kˣ) (h₁ : ∀ r s : Q, β 1 r s = 1) (h₂ : ∀ q s : Q, β q 1 s = 1)
    (h₃ : ∀ q r : Q, β q r 1 = 1) :
    AnomalousAction k Q C (π * NormalizedFourCocycle.coboundary β h₁ h₂ h₃) where
  act := α.act
  unit := α.unit
  comp := α.comp
  assoc q r s := β q r s • α.assoc q r s
  leftUnitor := α.leftUnitor
  rightUnitor := α.rightUnitor
  pentagonator q r s t := by
    let Fq := (α.act q).equiv.functor
    let c (a b : Q) := (α.comp a b).obj
    have hmap : ((Functor.LaxMonoidal.μ Fq ((α.act r).equiv.functor.obj (c s t)) (c r (s * t)) ≫
          Fq.map (β r s t • α.assoc r s t).hom.hom ≫
          Functor.OplaxMonoidal.δ Fq (c r s) (c (r * s) t)) ▷ c q (r * (s * t))) =
        (β r s t : k) • ((Functor.LaxMonoidal.μ Fq ((α.act r).equiv.functor.obj (c s t))
            (c r (s * t)) ≫ Fq.map (α.assoc r s t).hom.hom ≫
          Functor.OplaxMonoidal.δ Fq (c r s) (c (r * s) t)) ▷ c q (r * (s * t))) := by
      have hm : Fq.map (β r s t • α.assoc r s t).hom.hom =
          (β r s t : k) • Fq.map (α.assoc r s t).hom.hom := Functor.map_smul _ (β r s t : k) _
      erw [hm, Linear.smul_comp, Linear.comp_smul, MonoidalLinear.smul_whiskerRight]; rfl
    have hwl (a b d : Q) (Z : C) : Z ◁ (β a b d • α.assoc a b d).hom.hom =
        (β a b d : k) • (Z ◁ (α.assoc a b d).hom.hom) :=
      MonoidalLinear.whiskerLeft_smul Z (β a b d : k) _
    have hwr : (β q r s • α.assoc q r s).hom.hom ▷ c (q * (r * s)) t =
        (β q r s : k) • ((α.assoc q r s).hom.hom ▷ c (q * (r * s)) t) :=
      MonoidalLinear.smul_whiskerRight (β q r s : k) _ _
    erw [hmap, hwl q (r * s) t, hwl q r (s * t), hwl (q * r) s t, hwr]
    repeat (first | erw [Linear.smul_comp] | erw [Linear.comp_smul])
    erw [α.pentagonator q r s t]
    repeat erw [smul_smul]
    refine Eq.trans (congrArg (· • _) ?_) rfl
    simp only [NormalizedFourCocycle.mul_π, NormalizedFourCocycle.coboundary_π, Units.val_mul]
    simp only [← Units.val_mul]
    congr 1; refine Additive.ofMul.injective ?_; simp only [ofMul_mul, ofMul_inv]; abel
  triangle q r := by simpa [h₂ q r] using α.triangle q r
  leftTriangle q r := by simpa [h₁ q r] using α.leftTriangle q r
  rightTriangle q r := by simpa [h₃ q r] using α.rightTriangle q r

end Twist

end AnomalousAction

end AnomalousAction

end CategoryTheory.MonoidalCategory
