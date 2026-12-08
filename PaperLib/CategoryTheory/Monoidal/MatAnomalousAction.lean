/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Monoidal.CrossedProduct
public import PaperLib.CategoryTheory.Monoidal.MatMonoidalAutoequiv

/-!
# Matrix-Envelope Lifting of Anomalous Actions and Direct-Sum Twisted Crossed Products

This module lifts `π`-anomalous group actions from a `k`-linear monoidal category `C` to its
additive matrix envelope `Mat_ C`, and constructs the direct-sum twisted crossed product
`TwistedCrossedProduct A ω := Mat_ (HomogeneousCrossedProduct A ω)`
($\mathcal{C} \rtimes_\omega K = \bigoplus_{\sigma \in K} \mathcal{C}_\sigma$) with finite
biproducts across arbitrary `K`-degrees, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `CategoryTheory.MonoidalCategory.mapMatAssocIso`: diagonal monomial isomorphism lifting the
  associator modification isomorphism of an anomalous action to `Mat_ C`.
* `CategoryTheory.MonoidalCategory.AnomalousAction.mapMat`: lifts a `π`-anomalous action of `Q`
  on `C` to a `π`-anomalous action of `Q` on `Mat_ C`.
* `CategoryTheory.MonoidalCategory.TwistedCrossedProduct`: the direct-sum twisted crossed product
  $\mathcal{C} \rtimes_\omega K = \mathrm{Mat}(\bigsqcup_{\sigma \in K} \mathcal{C}_\sigma)$,
  inheriting `Preadditive`, `HasFiniteBiproducts`, `Linear k`, `MonoidalCategory`, and
  `MonoidalPreadditive` instances.
* `CategoryTheory.MonoidalCategory.TwistedCrossedProduct.ofHomog`, `ofPair`, `ofObj`, `ofGroup`:
  canonical embeddings of homogeneous objects, degree-`1` objects, and group elements into
  `TwistedCrossedProduct A ω`.
* `CategoryTheory.MonoidalCategory.TwistedCrossedProduct.ofGroupMulIso`, `ofGroupInvIso`,
  `ofGroupInvIsoLeft`: multiplicativity and two-sided invertibility isomorphisms for embedded
  group objects `[σ]`.

## Main results

* `CategoryTheory.MonoidalCategory.AnomalousAction.mapMat_act`, `mapMat_unit`, `mapMat_comp`:
  definitional projection lemmas for the lifted anomalous action.
* `CategoryTheory.MonoidalCategory.TwistedCrossedProduct.ofObj_eq_ofPair`, `ofGroup_eq_ofPair`:
  compatibility of the object and group embeddings with `ofPair`.
* `CategoryTheory.MonoidalCategory.TwistedCrossedProduct.hasBinaryBiproduct_ofPair`: existence
  of binary biproducts `[V, σ] ⊞ [W, τ]` across arbitrary degrees `σ, τ : K`.

## References

* P. Etingof, S. Gelaki, D. Nikshych, and V. Ostrik, *Tensor Categories*, Mathematical Surveys
  and Monographs, vol. 205, American Mathematical Society, 2015, `doi:10.1090/surv/205`.
* P. Etingof, D. Nikshych, and V. Ostrik, *Fusion categories and homotopy theory*, Quantum
  Topology **1** (2010), no. 3, 209–273, `doi:10.4171/qt/6`, `arXiv:0909.3140`.
* V. Turaev and A. Virelizier, *Monoidal Categories and Topological Field Theory*, Progress in
  Mathematics, vol. 322, Birkhäuser, 2017, `doi:10.1007/978-3-319-49834-8`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory

universe w uQ uG u v

namespace CategoryTheory.MonoidalCategory

section MatHelpers

private theorem dite_eq_of_eq {α : Type*} {P : Prop} [Decidable P]
    {f g : P → α} {z : α} (h : ∀ hp : P, f hp = g hp) :
    (if hp : P then f hp else z) = (if hp : P then g hp else z) := by
  split_ifs with hp
  · exact h hp
  · rfl

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Entry of a composite `f ≫ g` over a subsingleton middle index type with unique element `u`. -/
private theorem mat_comp_unit {M N P : Mat_ C} (f : M ⟶ N) (g : N ⟶ P)
    (u : N.ι) (hu : ∀ x : N.ι, x = u) (i : M.ι) (k : P.ι) : (f ≫ g) i k = f i u ≫ g u k :=
  (Mat_.comp_apply f g i k).trans (Fintype.sum_eq_single u fun x hx ↦ absurd (hu x) hx)

/-- Entry of a composite `f ≫ g` when the middle index type is definitionally `PUnit × PUnit`. -/
private theorem mat_comp_punit2 {M N P : Mat_ C} (f : M ⟶ N) (g : N ⟶ P)
    (u : N.ι) (i : M.ι) (k : P.ι) (hN : N.ι = (PUnit × PUnit) := by rfl) :
    (f ≫ g) i k = f i u ≫ g u k :=
  mat_comp_unit f g u (fun x ↦ by
    have : Subsingleton N.ι := hN ▸ inferInstanceAs (Subsingleton (PUnit × PUnit))
    exact Subsingleton.elim x u) i k

/-- Left congruence on matrix entries of a composite `f₁ ≫ g`. -/
private theorem mat_comp_congr_left {M N P : Mat_ C} {f₁ f₂ : M ⟶ N} (h : f₁ = f₂) (g : N ⟶ P)
    (i : M.ι) (k : P.ι) : (f₁ ≫ g) i k = (f₂ ≫ g) i k := by subst h; rfl

/-- Left-composing `f` into a `dite`-zero branch. -/
private theorem comp_if_zero {X Y Z : C} {P : Prop} [Decidable P]
    (f : X ⟶ Y) {g₁ : Y ⟶ Z} {g₂ : P → (Y ⟶ Z)}
    (h : g₁ = if hp : P then g₂ hp else 0) :
    f ≫ g₁ = if hp : P then f ≫ g₂ hp else 0 := by
  rw [h]; split_ifs <;> simp

/-- `(eqToHom (congrArg (Mat_.embedding C).obj h)) () () = eqToHom h`. -/
private theorem mat_embedding_eqToHom {X Y : C} (h : X = Y) :
    (eqToHom (congrArg (Mat_.embedding C).obj h) :
      (Mat_.embedding C).obj X ⟶ (Mat_.embedding C).obj Y) PUnit.unit PUnit.unit =
      eqToHom h := by
  subst h; exact Mat_.id_apply_self _ _

/-- Applying `F.mapMat_` to a monomial isomorphism `Mat_.isoOfEquiv e φ` produces the monomial
isomorphism with component isomorphisms `F.mapIso (φ r)`. -/
private theorem mapMat_map_isoOfEquiv (F : C ⥤ C) [F.Additive] {M N : Mat_ C}
    (e : M.ι ≃ N.ι) (φ : ∀ i, M.X i ≅ N.X (e i)) :
    F.mapMat_.map (Mat_.isoOfEquiv e φ).hom =
      (Mat_.isoOfEquiv (M := F.mapMat_.obj M) (N := F.mapMat_.obj N) e
        (fun i ↦ F.mapIso (φ i))).hom := by
  apply Mat_.hom_ext
  intro i j
  by_cases h : e i = j
  · subst h
    have hs1 := Mat_.isoOfEquiv_hom_apply_self e φ i
    have hs2 := Mat_.isoOfEquiv_hom_apply_self
      (M := F.mapMat_.obj M) (N := F.mapMat_.obj N) e (fun r ↦ F.mapIso (φ r)) i
    exact (congrArg F.map hs1).trans hs2.symm
  · have h10 := isoOfEquiv_hom_apply_of_ne e φ i j h
    have h20 := isoOfEquiv_hom_apply_of_ne
      (M := F.mapMat_.obj M) (N := F.mapMat_.obj N) e (fun r ↦ F.mapIso (φ r)) i j h
    change F.map _ = _
    exact ((congrArg F.map h10).trans (F.map_zero _ _)).trans h20.symm

variable [MonoidalCategory C]

/-- Diagonal entry of a right-whiskered morphism `f ▷ N` in `Mat_ C`. -/
private theorem mat_whiskerRight_diag_apply {M₁ M₂ N : Mat_ C} (f : M₁ ⟶ M₂)
    (p : M₁.ι) (q : M₂.ι) (u : N.ι) :
    (f ▷ N) (p, u) (q, u) = f p q ▷ N.X u := by
  change f p q ⊗ₘ (𝟙 N) u u = f p q ▷ N.X u
  rw [Mat_.id_apply_self, tensorHom_id]

/-- Diagonal entry of a left-whiskered morphism `M ◁ f` in `Mat_ C`. -/
private theorem mat_whiskerLeft_diag_apply {M N₁ N₂ : Mat_ C} (f : N₁ ⟶ N₂)
    (u : M.ι) (p : N₁.ι) (q : N₂.ι) :
    (M ◁ f) (u, p) (u, q) = M.X u ◁ f p q := by
  change (𝟙 M) u u ⊗ₘ f p q = M.X u ◁ f p q
  rw [Mat_.id_apply_self, id_tensorHom]

private theorem mat_associator_inv_self (M N P : Mat_ C) (p : (M.ι × N.ι) × P.ι) :
    (α_ M N P).inv (p.1.1, p.1.2, p.2) p = (α_ (M.X p.1.1) (N.X p.1.2) (P.X p.2)).inv :=
  (congrArg (fun e ↦ e.inv (p.1.1, p.1.2, p.2) p) (Mat_.associator_eq M N P)).trans
    (Mat_.isoOfEquiv_inv_apply_self (M := (M ⊗ N) ⊗ P) (N := M ⊗ N ⊗ P)
      (Equiv.prodAssoc M.ι N.ι P.ι) (fun r ↦ α_ (M.X r.1.1) (N.X r.1.2) (P.X r.2)) p)

private theorem mat_associator_inv_ne (M N P : Mat_ C) (p : M.ι × N.ι × P.ι)
    (q : (M.ι × N.ι) × P.ι) (h : (q.1.1, q.1.2, q.2) ≠ p) : (α_ M N P).inv p q = 0 :=
  (congrArg (fun e ↦ e.inv p q) (Mat_.associator_eq M N P)).trans
    (isoOfEquiv_inv_apply_of_ne (M := (M ⊗ N) ⊗ P) (N := M ⊗ N ⊗ P)
      (Equiv.prodAssoc M.ι N.ι P.ι) (fun r ↦ α_ (M.X r.1.1) (N.X r.1.2) (P.X r.2)) p q h)

private theorem mat_associator_inv_dite (M₁ M₂ M₃ : Mat_ C)
    (u₁ : M₁.ι) (u₂ : M₂.ι) (i j : M₃.ι) [Decidable (i = j)] :
    (α_ M₁ M₂ M₃).inv (u₁, (u₂, i)) ((u₁, u₂), j) =
      if h : i = j then
        (α_ (M₁.X u₁) (M₂.X u₂) (M₃.X i)).inv ≫
          (eqToHom (by subst h; rfl) :
            ((M₁.X u₁ ⊗ M₂.X u₂) ⊗ M₃.X i) ⟶ ((M₁.X u₁ ⊗ M₂.X u₂) ⊗ M₃.X j))
      else 0 := by
  by_cases h : i = j
  · subst h; simp only [↓reduceDIte, eqToHom_refl]
    exact (mat_associator_inv_self M₁ M₂ M₃ ((u₁, u₂), i)).trans (Category.comp_id _).symm
  · have hne : (u₁, (u₂, j)) ≠ (u₁, (u₂, i)) := fun heq ↦ h (congrArg (·.2.2) heq).symm
    simp only [h, ↓reduceDIte]
    exact mat_associator_inv_ne M₁ M₂ M₃ (u₁, (u₂, i)) ((u₁, u₂), j) hne

private theorem mat_rightUnitor_hom_unit (M : Mat_ C) (p : M.ι) :
    (ρ_ M).hom (p, PUnit.unit) p = (ρ_ (M.X p)).hom :=
  (congrArg (fun e ↦ e.hom (p, PUnit.unit) p) (Mat_.rightUnitor_eq M)).trans
    (Mat_.isoOfEquiv_hom_apply_self (M := M ⊗ 𝟙_ (Mat_ C)) (N := M)
      (Equiv.prodPUnit M.ι) (fun r ↦ ρ_ (M.X r.1)) (p, PUnit.unit))

omit [Preadditive C] in
/-- Distribute a triple composition over right whiskering and reassociate rightward. -/
private theorem comp3_whiskerRight_comp {W X Y Z A B : C}
    (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) (k : Z ⊗ A ⟶ B) :
    ((f ≫ g ≫ h) ▷ A) ≫ k = (f ▷ A) ≫ (g ▷ A) ≫ (h ▷ A) ≫ k := by
  simp only [comp_whiskerRight, Category.assoc]

omit [Preadditive C] in
/-- Reassociate the left-hand associator-modification chain rightward. -/
private theorem assoc_lhs_reassoc {X₀ X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ A : C}
    (a : X₀ ⟶ X₁ ⊗ A) (b : X₁ ⟶ X₂) (c : X₂ ⟶ X₃) (d : X₃ ⟶ X₄)
    (f : X₄ ⊗ A ⟶ X₅) (g : X₅ ⟶ X₆) (h : X₆ ⟶ X₇) (i : X₇ ⟶ X₈) (j : X₈ ⟶ X₉) :
    (((a ≫ ((b ≫ c ≫ d) ▷ A) ≫ f ≫ g ≫ h) ≫ i) ≫ j) =
      a ≫ (b ▷ A) ≫ (c ▷ A) ≫ (d ▷ A) ≫ f ≫ g ≫ h ≫ i ≫ j := by
  simp only [comp_whiskerRight, Category.assoc]

omit [Preadditive C] in
/-- Reassociate the left-hand associator-modification chain with a trailing morphism rightward. -/
private theorem assoc_lhs_reassoc_tail {X₀ X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ A : C}
    (a : X₀ ⟶ X₁ ⊗ A) (b : X₁ ⟶ X₂) (c : X₂ ⟶ X₃) (d : X₃ ⟶ X₄)
    (f : X₄ ⊗ A ⟶ X₅) (g : X₅ ⟶ X₆) (h : X₆ ⟶ X₇) (i : X₇ ⟶ X₈) (j : X₈ ⟶ X₉)
    (k : X₉ ⟶ X₁₀) :
    ((((a ≫ ((b ≫ c ≫ d) ▷ A) ≫ f ≫ g ≫ h) ≫ i) ≫ j) ≫ k) =
      a ≫ (b ▷ A) ≫ (c ▷ A) ≫ (d ▷ A) ≫ f ≫ g ≫ h ≫ i ≫ j ≫ k := by
  simp only [comp_whiskerRight, Category.assoc]

omit [Preadditive C] [MonoidalCategory C] in
private theorem comp4_reassoc {X₀ X₁ X₂ X₃ X₄ : C}
    (a : X₀ ⟶ X₁) (b : X₁ ⟶ X₂) (c : X₂ ⟶ X₃) (d : X₃ ⟶ X₄) :
    a ≫ b ≫ c ≫ d = ((a ≫ b) ≫ c) ≫ d := by
  simp only [Category.assoc]

omit [Preadditive C] [MonoidalCategory C] in
private theorem comp8_reassoc {X₀ X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ : C}
    (a : X₀ ⟶ X₁) (b : X₁ ⟶ X₂) (c : X₂ ⟶ X₃) (d : X₃ ⟶ X₄)
    (e : X₄ ⟶ X₅) (f : X₅ ⟶ X₆) (g : X₆ ⟶ X₇) (k : X₇ ⟶ X₈) :
    a ≫ b ≫ c ≫ d ≫ e ≫ f ≫ g ≫ k = (a ≫ b ≫ c ≫ d ≫ (e ≫ f) ≫ g) ≫ k := by
  simp only [Category.assoc]

omit [Preadditive C] in
private theorem rightUnitor_rhs_reassoc {X₀ X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ A : C}
    (a : X₀ ⟶ X₁) (b : X₁ ⟶ X₂ ⊗ A) (c : X₂ ⟶ X₃) (d : X₃ ⟶ X₄) (e : X₄ ⟶ X₅)
    (f : X₅ ⊗ A ⟶ X₆) (g : X₆ ⟶ X₇) (h : X₇ ⟶ X₈) (k : X₈ ⟶ X₉) :
    a ≫ b ≫ ((c ≫ d ≫ e) ▷ A) ≫ f ≫ g ≫ h ≫ k =
      a ≫ b ≫ (c ▷ A) ≫ (d ▷ A) ≫ (e ▷ A) ≫ f ≫ g ≫ h ≫ k := by
  simp only [comp_whiskerRight, Category.assoc]

omit [Preadditive C] in
private theorem rightUnitor_rhs_reassoc_tail {X₀ X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ A : C}
    (a : X₀ ⟶ X₁) (b : X₁ ⟶ X₂ ⊗ A) (c : X₂ ⟶ X₃) (d : X₃ ⟶ X₄) (e : X₄ ⟶ X₅)
    (f : X₅ ⊗ A ⟶ X₆) (g : X₆ ⟶ X₇) (h : X₇ ⟶ X₈) (k : X₈ ⟶ X₉) (l : X₉ ⟶ X₁₀) :
    a ≫ b ≫ (c ▷ A) ≫ (d ▷ A) ≫ (e ▷ A) ≫ f ≫ g ≫ h ≫ k ≫ l =
      (a ≫ b ≫ ((c ≫ d ≫ e) ▷ A) ≫ f ≫ (g ≫ h) ≫ k) ≫ l := by
  simp only [comp_whiskerRight, Category.assoc]

variable [MonoidalPreadditive C]

private theorem whiskerLeft_rightUnitor_hom_comp_apply (M N : Mat_ C) {Q : Mat_ C}
    (g : M ⊗ N ⟶ Q) (p : (M ⊗ N ⊗ 𝟙_ (Mat_ C)).ι) (k : Q.ι) :
    ((M ◁ (ρ_ N).hom) ≫ g) p k = (M.X p.1 ◁ (ρ_ (N.X p.2.1)).hom) ≫ g (p.1, p.2.1) k :=
  Mat_.whiskerLeft_isoOfEquiv_hom_comp_apply M (N₁ := N ⊗ 𝟙_ (Mat_ C)) (N₂ := N)
    (Equiv.prodPUnit N.ι) (fun r ↦ ρ_ (N.X r.1)) g p k

private theorem whiskerLeft_leftUnitor_inv_comp_apply (M N : Mat_ C) {Q : Mat_ C}
    (g : M ⊗ (𝟙_ (Mat_ C) ⊗ N) ⟶ Q) (p : (M ⊗ N).ι) (k : Q.ι) :
    ((M ◁ (λ_ N).inv) ≫ g) p k =
      (M.X p.1 ◁ (λ_ (N.X p.2)).inv) ≫ g (p.1, (PUnit.unit, p.2)) k := by
  rw [Mat_.comp_apply]
  refine (Fintype.sum_eq_single (p.1, (PUnit.unit, p.2)) fun ⟨i, ⟨⟨⟩, j⟩⟩ h ↦ ?_).trans ?_
  · by_cases hi : p.1 = i
    · subst hi
      have hj : j ≠ p.2 := fun h' ↦ h (by subst h'; rfl)
      have h0 : (λ_ N).inv p.2 (PUnit.unit, j) = 0 :=
        (congrArg (fun e ↦ e.inv p.2 (PUnit.unit, j)) (Mat_.leftUnitor_eq N)).trans
          (isoOfEquiv_inv_apply_of_ne (M := 𝟙_ (Mat_ C) ⊗ N) (N := N)
            (Equiv.punitProd N.ι) (fun r ↦ λ_ (N.X r.2)) p.2 (PUnit.unit, j) hj)
      simp [Mat_.whiskerLeft_apply, h0]
    · simp [Mat_.whiskerLeft_apply, hi]
  · have hs : (λ_ N).inv p.2 (PUnit.unit, p.2) = (λ_ (N.X p.2)).inv :=
      (congrArg (fun e ↦ e.inv p.2 (PUnit.unit, p.2)) (Mat_.leftUnitor_eq N)).trans
        (Mat_.isoOfEquiv_inv_apply_self (M := 𝟙_ (Mat_ C) ⊗ N) (N := N)
          (Equiv.punitProd N.ι) (fun r ↦ λ_ (N.X r.2)) (PUnit.unit, p.2))
    simp [Mat_.whiskerLeft_apply, hs, id_tensorHom]

end MatHelpers

section MatAnomalousActionLift

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C]

private theorem mapMatComp_obj {F G H : LinearMonoidalAutoequiv k C}
    (σ : LinearPseudonaturalIso (F.comp G) H) :
    σ.mapMatComp.obj = (Mat_.embedding C).obj σ.obj := rfl

private theorem mapMatComp_iso_hom_app {F G H : LinearMonoidalAutoequiv k C}
    (σ : LinearPseudonaturalIso (F.comp G) H) (M : Mat_ C) :
    σ.mapMatComp.iso.hom.app M =
      (matSwapIso (F.comp G).equiv.functor H.equiv.functor M σ.obj
        (fun i ↦ σ.iso.app (M.X i))).hom := by
  change (𝟙 _ ⊗ₘ 𝟙 _) ≫ (matSwapIso _ _ _ _ _).hom ≫ (𝟙 _ ⊗ₘ 𝟙 _) = _
  simp

private theorem mapMatUnit_obj {F : LinearMonoidalAutoequiv k C}
    (σ : LinearPseudonaturalIso F (LinearMonoidalAutoequiv.id k C)) :
    σ.mapMatUnit.obj = (Mat_.embedding C).obj σ.obj := rfl

private theorem mapMatUnit_iso_hom_app {F : LinearMonoidalAutoequiv k C}
    (σ : LinearPseudonaturalIso F (LinearMonoidalAutoequiv.id k C)) (M : Mat_ C) :
    σ.mapMatUnit.iso.hom.app M =
      (matSwapIso F.equiv.functor (LinearMonoidalAutoequiv.id k C).equiv.functor M σ.obj
        (fun i ↦ σ.iso.app (M.X i))).hom := by
  cases M
  change (𝟙 _ ⊗ₘ 𝟙 _) ≫ (matSwapIso _ _ _ _ _).hom ≫ (𝟙 _ ⊗ₘ 𝟙 _) = _
  simp

/-- Diagonal monomial isomorphism lifting an associator modification iso in `C` to `Mat_ C`. -/
@[expose]
def mapMatAssocIso {Q : Type uQ} [Group Q] {π : NormalizedFourCocycle Q k}
    (α : AnomalousAction k Q C π) (q r s : Q) :
    ((LinearPseudonaturalIso.vcomp
        (LinearPseudonaturalIso.whiskerLeft (α.act q).mapMat (α.comp r s).mapMatComp)
        (α.comp q (r * s)).mapMatComp).reassocSource.castTarget
      (congrArg (fun x ↦ (α.act x).mapMat) (mul_assoc q r s).symm)).obj ≅
    (LinearPseudonaturalIso.vcomp
      (LinearPseudonaturalIso.whiskerRight (α.comp q r).mapMatComp (α.act s).mapMat)
      (α.comp (q * r) s).mapMatComp).obj :=
  Mat_.isoOfEquiv
    (M := ((LinearPseudonaturalIso.vcomp
        (LinearPseudonaturalIso.whiskerLeft (α.act q).mapMat (α.comp r s).mapMatComp)
        (α.comp q (r * s)).mapMatComp).reassocSource.castTarget
      (congrArg (fun x ↦ (α.act x).mapMat) (mul_assoc q r s).symm)).obj)
    (N := (LinearPseudonaturalIso.vcomp
      (LinearPseudonaturalIso.whiskerRight (α.comp q r).mapMatComp (α.act s).mapMat)
      (α.comp (q * r) s).mapMatComp).obj)
    (Equiv.refl (PUnit × PUnit)) fun _ ↦ (α.assoc q r s).hom

private theorem mapMatAssocIso_hom_apply {Q : Type uQ} [Group Q] {π : NormalizedFourCocycle Q k}
    (α : AnomalousAction k Q C π) (q r s : Q) :
    (mapMatAssocIso α q r s).hom (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit) =
      (α.assoc q r s).hom.hom :=
  Mat_.isoOfEquiv_hom_apply_self
    (M := ((LinearPseudonaturalIso.vcomp
        (LinearPseudonaturalIso.whiskerLeft (α.act q).mapMat (α.comp r s).mapMatComp)
        (α.comp q (r * s)).mapMatComp).reassocSource.castTarget
      (congrArg (fun x ↦ (α.act x).mapMat) (mul_assoc q r s).symm)).obj)
    (N := (LinearPseudonaturalIso.vcomp
      (LinearPseudonaturalIso.whiskerRight (α.comp q r).mapMatComp (α.act s).mapMat)
      (α.comp (q * r) s).mapMatComp).obj)
    (Equiv.refl (PUnit × PUnit)) (fun _ ↦ (α.assoc q r s).hom) (PUnit.unit, PUnit.unit)

/-- Entrywise associator-modification naturality for the matrix-envelope lift
`AnomalousAction.mapMat`. -/
private theorem mapMatAssoc_comm {Q : Type uQ} [Group Q] {π : NormalizedFourCocycle Q k}
    (α : AnomalousAction k Q C π) (q r s : Q) (M : Mat_ C) :
    ((LinearPseudonaturalIso.vcomp
        (LinearPseudonaturalIso.whiskerLeft (α.act q).mapMat (α.comp r s).mapMatComp)
        (α.comp q (r * s)).mapMatComp).reassocSource.castTarget
      (congrArg (fun x ↦ (α.act x).mapMat) (mul_assoc q r s).symm)).iso.hom.app M ≫
      ((mapMatAssocIso α q r s).hom ▷ (α.act ((q * r) * s)).mapMat.equiv.functor.obj M) =
    ((((α.act q).mapMat.comp (α.act r).mapMat).comp (α.act s).mapMat).equiv.functor.obj M ◁
      (mapMatAssocIso α q r s).hom) ≫
      (LinearPseudonaturalIso.vcomp
        (LinearPseudonaturalIso.whiskerRight (α.comp q r).mapMatComp (α.act s).mapMat)
        (α.comp (q * r) s).mapMatComp).iso.hom.app M := by
  classical
  -- Step 1: Unfold the pseudonatural isomorphism components and reduce to `(i, j)` matrix entries.
  simp only [LinearPseudonaturalIso.castTarget_iso_hom_app,
    LinearPseudonaturalIso.reassocSource_iso_hom_app,
    LinearPseudonaturalIso.vcomp_iso_hom_app,
    LinearPseudonaturalIso.whiskerLeft_iso_hom_app,
    LinearPseudonaturalIso.whiskerRight_iso_hom_app,
    mapMatComp_iso_hom_app, mapMatComp_obj]
  refine (assoc_lhs_reassoc _ _ _ _ _ _ _ _ _).trans ?_
  simp only [LinearMonoidalAutoequiv.mapMat_μ, LinearMonoidalAutoequiv.mapMat_δ]
  apply Mat_.hom_ext
  intro p q'
  rcases p with ⟨(i : M.ι), ⟨⟨⟩, ⟨⟩⟩⟩; rcases q' with ⟨⟨⟨⟩, ⟨⟩⟩, (j : M.ι)⟩
  let eij (h : i = j) :
      (((α.comp q r).obj ⊗ (α.comp (q * r) s).obj) ⊗
        (α.act ((q * r) * s)).equiv.functor.obj (M.X i)) ⟶
      (((α.comp q r).obj ⊗ (α.comp (q * r) s).obj) ⊗
        (α.act ((q * r) * s)).equiv.functor.obj (M.X j)) :=
    eqToHom (by subst h; rfl)
  -- Step 2: Bridge the `(i, j)` diagonal entry via the base modification naturality in `C`.
  have hMid :
      (if h : i = j then
        (((LinearPseudonaturalIso.vcomp
            (LinearPseudonaturalIso.whiskerLeft (α.act q) (α.comp r s))
            (α.comp q (r * s))).reassocSource.castTarget
          (congrArg α.act (mul_assoc q r s).symm)).iso.hom.app (M.X i) ≫
        ((α.assoc q r s).hom.hom ▷ (α.act ((q * r) * s)).equiv.functor.obj (M.X i))) ≫
          eij h
      else 0) =
      if h : i = j then
        ((((α.act q).comp (α.act r)).comp (α.act s)).equiv.functor.obj (M.X i) ◁
            (α.assoc q r s).hom.hom ≫
          (LinearPseudonaturalIso.vcomp
            (LinearPseudonaturalIso.whiskerRight (α.comp q r) (α.act s))
            (α.comp (q * r) s)).iso.hom.app (M.X i)) ≫
          eij h
      else 0 := by
    by_cases h : i = j
    · subst h
      simp only [↓reduceDIte]
      exact congrArg (· ≫ eij rfl) ((α.assoc q r s).comm (M.X i))
    · simp only [h, ↓reduceDIte]
  let tgtM : Mat_ C :=
    (((Mat_.embedding C).obj (α.comp q r).obj ⊗
      (Mat_.embedding C).obj (α.comp (q * r) s).obj) ⊗
      (α.act ((q * r) * s)).mapMat.equiv.functor.obj M)
  refine Eq.trans ?_ (hMid.trans (Eq.symm ?_))
  · -- Step 3: Evaluate the left-hand monomial chain entrywise.
    simp only [LinearPseudonaturalIso.castTarget_iso_hom_app,
      LinearPseudonaturalIso.reassocSource_iso_hom_app,
      LinearPseudonaturalIso.vcomp_iso_hom_app,
      LinearPseudonaturalIso.whiskerLeft_iso_hom_app]
    have hRhs :
        (if h : i = j then
          (α_ (((α.act q).comp ((α.act r).comp (α.act s))).equiv.functor.obj (M.X i))
              ((α.act q).equiv.functor.obj (α.comp r s).obj) (α.comp q (r * s)).obj).inv ≫
            (Functor.LaxMonoidal.μ (α.act q).equiv.functor
                (((α.act r).comp (α.act s)).equiv.functor.obj (M.X i)) (α.comp r s).obj ▷
              (α.comp q (r * s)).obj) ≫
            ((α.act q).equiv.functor.map ((α.comp r s).iso.hom.app (M.X i)) ▷
              (α.comp q (r * s)).obj) ≫
            (Functor.OplaxMonoidal.δ (α.act q).equiv.functor (α.comp r s).obj
                ((α.act (r * s)).equiv.functor.obj (M.X i)) ▷
              (α.comp q (r * s)).obj) ≫
            (α_ ((α.act q).equiv.functor.obj (α.comp r s).obj)
                (((α.act q).comp (α.act (r * s))).equiv.functor.obj (M.X i))
                (α.comp q (r * s)).obj).hom ≫
            ((α.act q).equiv.functor.obj (α.comp r s).obj ◁
              (α.comp q (r * s)).iso.hom.app (M.X i)) ≫
            (α_ ((α.act q).equiv.functor.obj (α.comp r s).obj) (α.comp q (r * s)).obj
                ((α.act (q * (r * s))).equiv.functor.obj (M.X i))).inv ≫
            (((LinearPseudonaturalIso.whiskerLeft (α.act q) (α.comp r s)).vcomp
                  (α.comp q (r * s))).reassocSource.obj ◁
              eqToHom (congrArg (fun E ↦ E.equiv.functor.obj (M.X i))
                (congrArg α.act (mul_assoc q r s).symm))) ≫
            ((α.assoc q r s).hom.hom ▷ (α.act ((q * r) * s)).equiv.functor.obj (M.X i)) ≫
            eij h
        else 0) =
        (if h : i = j then
          ((((α_ (((α.act q).comp ((α.act r).comp (α.act s))).equiv.functor.obj (M.X i))
              (LinearPseudonaturalIso.whiskerLeft (α.act q) (α.comp r s)).obj
              (α.comp q (r * s)).obj).inv ≫
            ((Functor.LaxMonoidal.μ (α.act q).equiv.functor
                (((α.act r).comp (α.act s)).equiv.functor.obj (M.X i)) (α.comp r s).obj ≫
              (α.act q).equiv.functor.map ((α.comp r s).iso.hom.app (M.X i)) ≫
              Functor.OplaxMonoidal.δ (α.act q).equiv.functor (α.comp r s).obj
                ((α.act (r * s)).equiv.functor.obj (M.X i))) ▷
              (α.comp q (r * s)).obj) ≫
            (α_ (LinearPseudonaturalIso.whiskerLeft (α.act q) (α.comp r s)).obj
                (((α.act q).comp (α.act (r * s))).equiv.functor.obj (M.X i))
                (α.comp q (r * s)).obj).hom ≫
            ((LinearPseudonaturalIso.whiskerLeft (α.act q) (α.comp r s)).obj ◁
              (α.comp q (r * s)).iso.hom.app (M.X i)) ≫
            (α_ (LinearPseudonaturalIso.whiskerLeft (α.act q) (α.comp r s)).obj
                (α.comp q (r * s)).obj
                ((α.act (q * (r * s))).equiv.functor.obj (M.X i))).inv) ≫
            (((LinearPseudonaturalIso.whiskerLeft (α.act q) (α.comp r s)).vcomp
                  (α.comp q (r * s))).reassocSource.obj ◁
              eqToHom (congrArg (fun E ↦ E.equiv.functor.obj (M.X i))
                (congrArg α.act (mul_assoc q r s).symm)))) ≫
            ((α.assoc q r s).hom.hom ▷ (α.act ((q * r) * s)).equiv.functor.obj (M.X i))) ≫
            eij h
        else 0) := by
      by_cases h : i = j
      · simp only [h, ↓reduceDIte]
        exact (assoc_lhs_reassoc_tail _ _ _ _ _ _ _ _ _ _).symm
      · simp only [h, ↓reduceDIte]
        rfl
    refine Eq.trans ?_ hRhs
    refine (associator_inv_comp_apply
      ((α.act q).mapMat.equiv.functor.obj
        ((α.act r).mapMat.equiv.functor.obj ((α.act s).mapMat.equiv.functor.obj M)))
      ((α.act q).mapMat.equiv.functor.obj ((Mat_.embedding C).obj (α.comp r s).obj))
      ((Mat_.embedding C).obj (α.comp q (r * s)).obj) (Q := tgtM) _
      (i, (PUnit.unit, PUnit.unit)) ((PUnit.unit, PUnit.unit), j)).trans
        (comp_if_zero _ ?_)
    refine (Mat_.isoOfEquiv_hom_whiskerRight_comp_apply
      (M₁ := (α.act q).equiv.functor.mapMat_.obj
          ((α.act r).equiv.functor.mapMat_.obj ((α.act s).equiv.functor.mapMat_.obj M)) ⊗
        (α.act q).equiv.functor.mapMat_.obj ((Mat_.embedding C).obj (α.comp r s).obj))
      (M₂ := (α.act q).equiv.functor.mapMat_.obj
          (((α.act r).equiv.functor.mapMat_.obj ((α.act s).equiv.functor.mapMat_.obj M)) ⊗
            (Mat_.embedding C).obj (α.comp r s).obj))
      (Equiv.refl (M.ι × PUnit)) (fun _ ↦ Functor.Monoidal.μIso (α.act q).equiv.functor _ _)
      ((Mat_.embedding C).obj (α.comp q (r * s)).obj) (Q := tgtM) _
      ((i, PUnit.unit), PUnit.unit) ((PUnit.unit, PUnit.unit), j)).trans
        (comp_if_zero _ ?_)
    have h3eq : (α.act q).equiv.functor.mapMat_.map
        (matSwapIso ((α.act r).comp (α.act s)).equiv.functor (α.act (r * s)).equiv.functor M
          (α.comp r s).obj (fun k ↦ (α.comp r s).iso.app (M.X k))).hom =
        (Mat_.isoOfEquiv
          (M := (α.act q).equiv.functor.mapMat_.obj
            ((α.act r).equiv.functor.mapMat_.obj ((α.act s).equiv.functor.mapMat_.obj M) ⊗
              (Mat_.embedding C).obj (α.comp r s).obj))
          (N := (α.act q).equiv.functor.mapMat_.obj
            ((Mat_.embedding C).obj (α.comp r s).obj ⊗
              (α.act (r * s)).equiv.functor.mapMat_.obj M))
          (Equiv.prodComm M.ι PUnit)
          (fun r' ↦ (α.act q).equiv.functor.mapIso ((α.comp r s).iso.app (M.X r'.1)))).hom :=
      mapMat_map_isoOfEquiv (α.act q).equiv.functor
        (M := ((α.act r).comp (α.act s)).equiv.functor.mapMat_.obj M ⊗
          (Mat_.embedding C).obj (α.comp r s).obj)
        (N := (Mat_.embedding C).obj (α.comp r s).obj ⊗
          (α.act (r * s)).equiv.functor.mapMat_.obj M)
        (Equiv.prodComm M.ι PUnit)
        (fun r' ↦ (α.comp r s).iso.app (M.X r'.1))
    refine (mat_comp_congr_left (P := tgtM)
      (congrArg (· ▷ (Mat_.embedding C).obj (α.comp q (r * s)).obj) h3eq) _
      ((i, PUnit.unit), PUnit.unit) ((PUnit.unit, PUnit.unit), j)).trans ?_
    refine (Mat_.isoOfEquiv_hom_whiskerRight_comp_apply
      (M₁ := (α.act q).equiv.functor.mapMat_.obj
        ((α.act r).equiv.functor.mapMat_.obj ((α.act s).equiv.functor.mapMat_.obj M) ⊗
          (Mat_.embedding C).obj (α.comp r s).obj))
      (M₂ := (α.act q).equiv.functor.mapMat_.obj
        ((Mat_.embedding C).obj (α.comp r s).obj ⊗
          (α.act (r * s)).equiv.functor.mapMat_.obj M))
      (Equiv.prodComm M.ι PUnit)
      (fun r' ↦ (α.act q).equiv.functor.mapIso ((α.comp r s).iso.app (M.X r'.1)))
      ((Mat_.embedding C).obj (α.comp q (r * s)).obj) (Q := tgtM) _
      ((i, PUnit.unit), PUnit.unit) ((PUnit.unit, PUnit.unit), j)).trans
        (comp_if_zero _ ?_)
    refine (isoOfEquiv_inv_whiskerRight_comp_apply
      (M₁ := (α.act q).equiv.functor.mapMat_.obj ((Mat_.embedding C).obj (α.comp r s).obj) ⊗
        (α.act q).equiv.functor.mapMat_.obj ((α.act (r * s)).equiv.functor.mapMat_.obj M))
      (M₂ := (α.act q).equiv.functor.mapMat_.obj
        ((Mat_.embedding C).obj (α.comp r s).obj ⊗
          (α.act (r * s)).equiv.functor.mapMat_.obj M))
      (Equiv.refl (PUnit × M.ι)) (fun _ ↦ Functor.Monoidal.μIso (α.act q).equiv.functor _ _)
      ((Mat_.embedding C).obj (α.comp q (r * s)).obj) (Q := tgtM) _
      (PUnit.unit, i) PUnit.unit ((PUnit.unit, PUnit.unit), j)).trans
        (comp_if_zero _ ?_)
    refine (Mat_.associator_hom_comp_apply
      ((α.act q).equiv.functor.mapMat_.obj ((Mat_.embedding C).obj (α.comp r s).obj))
      ((α.act q).equiv.functor.mapMat_.obj ((α.act (r * s)).equiv.functor.mapMat_.obj M))
      ((Mat_.embedding C).obj (α.comp q (r * s)).obj) (Q := tgtM) _
      ((PUnit.unit, i), PUnit.unit) ((PUnit.unit, PUnit.unit), j)).trans
        (comp_if_zero _ ?_)
    refine (Mat_.whiskerLeft_isoOfEquiv_hom_comp_apply
      ((α.act q).equiv.functor.mapMat_.obj ((Mat_.embedding C).obj (α.comp r s).obj))
      (N₁ := (α.act q).equiv.functor.mapMat_.obj
          ((α.act (r * s)).equiv.functor.mapMat_.obj M) ⊗
        (Mat_.embedding C).obj (α.comp q (r * s)).obj)
      (N₂ := (Mat_.embedding C).obj (α.comp q (r * s)).obj ⊗
        (α.act (q * (r * s))).equiv.functor.mapMat_.obj M)
      (Equiv.prodComm M.ι PUnit)
      (fun r' ↦ (α.comp q (r * s)).iso.app (M.X r'.1)) (Q := tgtM) _
      (PUnit.unit, (i, PUnit.unit)) ((PUnit.unit, PUnit.unit), j)).trans
        (comp_if_zero _ ?_)
    refine (associator_inv_comp_apply
      ((α.act q).equiv.functor.mapMat_.obj ((Mat_.embedding C).obj (α.comp r s).obj))
      ((Mat_.embedding C).obj (α.comp q (r * s)).obj)
      ((α.act (q * (r * s))).equiv.functor.mapMat_.obj M) (Q := tgtM) _
      (PUnit.unit, (PUnit.unit, i)) ((PUnit.unit, PUnit.unit), j)).trans
        (comp_if_zero _ ?_)
    have htail : ∀ {a b : Q} (hab : a = b),
        (((LinearPseudonaturalIso.whiskerLeft (α.act q).mapMat (α.comp r s).mapMatComp).vcomp
              (α.comp q (r * s)).mapMatComp).reassocSource.obj ◁
            eqToHom (congrArg (fun E ↦ E.equiv.functor.obj M)
              (congrArg (fun x ↦ (α.act x).mapMat) hab)) ≫
          ((mapMatAssocIso α q r s).hom ▷ (α.act b).mapMat.equiv.functor.obj M))
          ((PUnit.unit, PUnit.unit), i) ((PUnit.unit, PUnit.unit), j) =
        if h : i = j then
          ((LinearPseudonaturalIso.whiskerLeft (α.act q) (α.comp r s)).vcomp
              (α.comp q (r * s))).reassocSource.obj ◁
            eqToHom (congrArg (fun E ↦ E.equiv.functor.obj (M.X i))
              (congrArg α.act hab)) ≫
          ((α.assoc q r s).hom.hom ▷ (α.act b).equiv.functor.obj (M.X i) ≫
            (eqToHom (by subst h; rfl) :
              (((α.comp q r).obj ⊗ (α.comp (q * r) s).obj) ⊗
                (α.act b).equiv.functor.obj (M.X i)) ⟶
              (((α.comp q r).obj ⊗ (α.comp (q * r) s).obj) ⊗
                (α.act b).equiv.functor.obj (M.X j))))
        else 0 := by
      rintro a _ rfl
      have h1 : (((LinearPseudonaturalIso.whiskerLeft (α.act q).mapMat
              (α.comp r s).mapMatComp).vcomp
                (α.comp q (r * s)).mapMatComp).reassocSource.obj ◁
            eqToHom (congrArg (fun E ↦ E.equiv.functor.obj M)
              (congrArg (fun x ↦ (α.act x).mapMat) (rfl : a = a))) ≫
          ((mapMatAssocIso α q r s).hom ▷ (α.act a).mapMat.equiv.functor.obj M)) =
          ((mapMatAssocIso α q r s).hom ▷ (α.act a).mapMat.equiv.functor.obj M) := by
        rw [eqToHom_refl, MonoidalCategory.whiskerLeft_id]
        exact Category.id_comp _
      refine (congrFun (congrFun h1 ((PUnit.unit, PUnit.unit), i))
        ((PUnit.unit, PUnit.unit), j)).trans ?_
      change ((mapMatAssocIso α q r s).hom (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit) ⊗ₘ
        (𝟙 ((α.act a).mapMat.equiv.functor.obj M)) i j) = _
      by_cases h : i = j
      · subst h
        simp only [↓reduceDIte, eqToHom_refl, MonoidalCategory.whiskerLeft_id, Category.id_comp]
        refine ((congrArg (· ⊗ₘ _) (mapMatAssocIso_hom_apply α q r s)).trans ?_).trans
          (Category.comp_id _).symm
        exact (congrArg (_ ⊗ₘ ·)
          (Mat_.id_apply_self ((α.act a).mapMat.equiv.functor.obj M) i)).trans
            (tensorHom_id _ _)
      · simp only [h, ↓reduceDIte]
        exact (congrArg (_ ⊗ₘ ·)
          (Mat_.id_apply_of_ne ((α.act a).mapMat.equiv.functor.obj M) i j h)).trans
          (MonoidalPreadditive.tensor_zero _)
    exact htail (mul_assoc q r s).symm
  · -- Step 4: Evaluate the right-hand monomial chain entrywise.
    simp only [LinearPseudonaturalIso.vcomp_iso_hom_app,
      LinearPseudonaturalIso.whiskerRight_iso_hom_app]
    conv_rhs =>
      arg 2; intro h
      dsimp only [LinearPseudonaturalIso.vcomp, LinearPseudonaturalIso.whiskerRight]
      simp only [Category.assoc]
    refine (Mat_.whiskerLeft_isoOfEquiv_hom_comp_apply
      ((((α.act q).mapMat.comp (α.act r).mapMat).comp (α.act s).mapMat).equiv.functor.obj M)
      (N₁ := ((LinearPseudonaturalIso.vcomp
          (LinearPseudonaturalIso.whiskerLeft (α.act q).mapMat (α.comp r s).mapMatComp)
          (α.comp q (r * s)).mapMatComp).reassocSource.castTarget
        (congrArg (fun x ↦ (α.act x).mapMat) (mul_assoc q r s).symm)).obj)
      (N₂ := (LinearPseudonaturalIso.vcomp
        (LinearPseudonaturalIso.whiskerRight (α.comp q r).mapMatComp (α.act s).mapMat)
        (α.comp (q * r) s).mapMatComp).obj)
      (Equiv.refl (PUnit × PUnit)) (fun _ ↦ (α.assoc q r s).hom) (Q := tgtM) _
      (i, (PUnit.unit, PUnit.unit)) ((PUnit.unit, PUnit.unit), j)).trans
        (comp_if_zero _ ?_)
    refine (associator_inv_comp_apply
      ((((α.act q).mapMat.comp (α.act r).mapMat).comp (α.act s).mapMat).equiv.functor.obj M)
      ((Mat_.embedding C).obj (α.comp q r).obj)
      ((Mat_.embedding C).obj (α.comp (q * r) s).obj) (Q := tgtM) _
      (i, (PUnit.unit, PUnit.unit)) ((PUnit.unit, PUnit.unit), j)).trans
        (comp_if_zero _ ?_)
    refine (Mat_.isoOfEquiv_hom_whiskerRight_comp_apply
      (M₁ := (((α.act q).mapMat.comp (α.act r).mapMat).comp
          (α.act s).mapMat).equiv.functor.obj M ⊗
        (Mat_.embedding C).obj (α.comp q r).obj)
      (M₂ := (Mat_.embedding C).obj (α.comp q r).obj ⊗
        ((α.act (q * r)).mapMat.comp (α.act s).mapMat).equiv.functor.obj M)
      (Equiv.prodComm M.ι PUnit)
      (fun r' ↦ (α.comp q r).iso.app ((α.act s).equiv.functor.obj (M.X r'.1)))
      ((Mat_.embedding C).obj (α.comp (q * r) s).obj) (Q := tgtM) _
      ((i, PUnit.unit), PUnit.unit) ((PUnit.unit, PUnit.unit), j)).trans
        (comp_if_zero _ ?_)
    refine (Mat_.associator_hom_comp_apply ((Mat_.embedding C).obj (α.comp q r).obj)
      (((α.act (q * r)).mapMat.comp (α.act s).mapMat).equiv.functor.obj M)
      ((Mat_.embedding C).obj (α.comp (q * r) s).obj) (Q := tgtM) _
      ((PUnit.unit, i), PUnit.unit) ((PUnit.unit, PUnit.unit), j)).trans
        (comp_if_zero _ ?_)
    refine (Mat_.whiskerLeft_isoOfEquiv_hom_comp_apply
      ((Mat_.embedding C).obj (α.comp q r).obj)
      (N₁ := (((α.act (q * r)).mapMat.comp (α.act s).mapMat).equiv.functor.obj M) ⊗
        (Mat_.embedding C).obj (α.comp (q * r) s).obj)
      (N₂ := (Mat_.embedding C).obj (α.comp (q * r) s).obj ⊗
        (α.act ((q * r) * s)).mapMat.equiv.functor.obj M)
      (Equiv.prodComm M.ι PUnit)
      (fun r' ↦ (α.comp (q * r) s).iso.app (M.X r'.1))
      (α_ ((Mat_.embedding C).obj (α.comp q r).obj)
        ((Mat_.embedding C).obj (α.comp (q * r) s).obj)
        ((α.act ((q * r) * s)).mapMat.equiv.functor.obj M)).inv
      (PUnit.unit, (i, PUnit.unit)) ((PUnit.unit, PUnit.unit), j)).trans
        (comp_if_zero _ ?_)
    by_cases h : i = j
    · subst h
      simp only [↓reduceDIte, eij, eqToHom_refl]
      exact (mat_associator_inv_self
        ((Mat_.embedding C).obj (α.comp q r).obj)
        ((Mat_.embedding C).obj (α.comp (q * r) s).obj)
        ((α.act ((q * r) * s)).mapMat.equiv.functor.obj M)
        ((PUnit.unit, PUnit.unit), i)).trans (Category.comp_id _).symm
    · have hne : (PUnit.unit, (PUnit.unit, j)) ≠ (PUnit.unit, (PUnit.unit, i)) :=
        fun heq ↦ h (congrArg (·.2.2) heq).symm
      simp only [h, ↓reduceDIte]
      exact mat_associator_inv_ne
        ((Mat_.embedding C).obj (α.comp q r).obj)
        ((Mat_.embedding C).obj (α.comp (q * r) s).obj)
        ((α.act ((q * r) * s)).mapMat.equiv.functor.obj M)
        (PUnit.unit, (PUnit.unit, i)) ((PUnit.unit, PUnit.unit), j) hne

/-- Stasheff pentagonator coherence for the matrix-envelope lift `AnomalousAction.mapMat`. -/
private theorem mapMat_pentagonator {Q : Type uQ} [Group Q] {π : NormalizedFourCocycle Q k}
    (α : AnomalousAction k Q C π) (q r s t : Q) :
    ((Functor.LaxMonoidal.μ (α.act q).mapMat.equiv.functor
          ((α.act r).mapMat.equiv.functor.obj (α.comp s t).mapMatComp.obj)
          (α.comp r (s * t)).mapMatComp.obj ≫
        (α.act q).mapMat.equiv.functor.map (mapMatAssocIso α r s t).hom ≫
        Functor.OplaxMonoidal.δ (α.act q).mapMat.equiv.functor
          (α.comp r s).mapMatComp.obj (α.comp (r * s) t).mapMatComp.obj) ▷
        (α.comp q (r * (s * t))).mapMatComp.obj) ≫
      (((α.act q).mapMat.equiv.functor.obj (α.comp r s).mapMatComp.obj ⊗
          (α.act q).mapMat.equiv.functor.obj (α.comp (r * s) t).mapMatComp.obj) ◁
        eqToHom (congrArg (fun x ↦ (α.comp q x).mapMatComp.obj) (mul_assoc r s t).symm)) ≫
      (α_ ((α.act q).mapMat.equiv.functor.obj (α.comp r s).mapMatComp.obj)
        ((α.act q).mapMat.equiv.functor.obj (α.comp (r * s) t).mapMatComp.obj)
        (α.comp q ((r * s) * t)).mapMatComp.obj).hom ≫
      ((α.act q).mapMat.equiv.functor.obj (α.comp r s).mapMatComp.obj ◁
        (mapMatAssocIso α q (r * s) t).hom) ≫
      (α_ ((α.act q).mapMat.equiv.functor.obj (α.comp r s).mapMatComp.obj)
        (α.comp q (r * s)).mapMatComp.obj (α.comp (q * (r * s)) t).mapMatComp.obj).inv ≫
      ((mapMatAssocIso α q r s).hom ▷ (α.comp (q * (r * s)) t).mapMatComp.obj) ≫
      (((α.comp q r).mapMatComp.obj ⊗ (α.comp (q * r) s).mapMatComp.obj) ◁
        eqToHom (congrArg (fun x ↦ (α.comp x t).mapMatComp.obj) (mul_assoc q r s).symm)) =
    (π.π q r s t : k) •
      ((α_ ((α.act q).mapMat.equiv.functor.obj
          ((α.act r).mapMat.equiv.functor.obj (α.comp s t).mapMatComp.obj))
        ((α.act q).mapMat.equiv.functor.obj (α.comp r (s * t)).mapMatComp.obj)
        (α.comp q (r * (s * t))).mapMatComp.obj).hom ≫
      (((α.act q).mapMat.equiv.functor.obj
          ((α.act r).mapMat.equiv.functor.obj (α.comp s t).mapMatComp.obj)) ◁
        (mapMatAssocIso α q r (s * t)).hom) ≫
      (α_ ((α.act q).mapMat.equiv.functor.obj
          ((α.act r).mapMat.equiv.functor.obj (α.comp s t).mapMatComp.obj))
        (α.comp q r).mapMatComp.obj (α.comp (q * r) (s * t)).mapMatComp.obj).inv ≫
      ((α.comp q r).mapMatComp.iso.hom.app (α.comp s t).mapMatComp.obj ▷
        (α.comp (q * r) (s * t)).mapMatComp.obj) ≫
      (α_ (α.comp q r).mapMatComp.obj
        ((α.act (q * r)).mapMat.equiv.functor.obj (α.comp s t).mapMatComp.obj)
        (α.comp (q * r) (s * t)).mapMatComp.obj).hom ≫
      ((α.comp q r).mapMatComp.obj ◁ (mapMatAssocIso α (q * r) s t).hom) ≫
      (α_ (α.comp q r).mapMatComp.obj (α.comp (q * r) s).mapMatComp.obj
        (α.comp ((q * r) * s) t).mapMatComp.obj).inv) := by
  -- Step 1: Distribute the leading whiskered triple composite and reduce to `(((), ()), ())`.
  refine (comp3_whiskerRight_comp _ _ _ _).trans ?_
  simp only [mapMatComp_iso_hom_app, mapMatComp_obj,
    LinearMonoidalAutoequiv.mapMat_μ, LinearMonoidalAutoequiv.mapMat_δ]
  apply Mat_.hom_ext
  intro p q'
  rcases p with ⟨⟨⟨⟩, ⟨⟩⟩, ⟨⟩⟩; rcases q' with ⟨⟨⟨⟩, ⟨⟩⟩, ⟨⟩⟩
  let tgt : Mat_ C :=
    (((Mat_.embedding C).obj (α.comp q r).obj ⊗
      (Mat_.embedding C).obj (α.comp (q * r) s).obj) ⊗
      (Mat_.embedding C).obj (α.comp ((q * r) * s) t).obj)
  refine Eq.trans ?_ ((α.pentagonator q r s t).trans (Eq.symm ?_))
  · -- Step 2: Evaluate the left-hand side of the pentagonator at `(((), ()), ())`.
    refine Eq.trans ?_ (comp3_whiskerRight_comp _ _ _ _).symm
    refine (Mat_.isoOfEquiv_hom_whiskerRight_comp_apply
      (M₁ := (α.act q).equiv.functor.mapMat_.obj
          ((α.act r).equiv.functor.mapMat_.obj ((Mat_.embedding C).obj (α.comp s t).obj)) ⊗
        (α.act q).equiv.functor.mapMat_.obj ((Mat_.embedding C).obj (α.comp r (s * t)).obj))
      (M₂ := (α.act q).equiv.functor.mapMat_.obj
          (((α.act r).equiv.functor.mapMat_.obj ((Mat_.embedding C).obj (α.comp s t).obj)) ⊗
            (Mat_.embedding C).obj (α.comp r (s * t)).obj))
      (Equiv.refl (PUnit × PUnit)) (fun _ ↦ Functor.Monoidal.μIso (α.act q).equiv.functor _ _)
      ((Mat_.embedding C).obj (α.comp q (r * (s * t))).obj) (Q := tgt) _
      ((PUnit.unit, PUnit.unit), PUnit.unit) ((PUnit.unit, PUnit.unit), PUnit.unit)).trans
        (congrArg _ ?_)
    refine (mat_comp_unit (P := tgt)
      ((α.act q).mapMat.equiv.functor.map (mapMatAssocIso α r s t).hom ▷
        (Mat_.embedding C).obj (α.comp q (r * (s * t))).obj) _
      ((PUnit.unit, PUnit.unit), PUnit.unit) (fun ⟨⟨⟨⟩, ⟨⟩⟩, ⟨⟩⟩ ↦ rfl)
      ((PUnit.unit, PUnit.unit), PUnit.unit) ((PUnit.unit, PUnit.unit), PUnit.unit)).trans
        (congrArg₂ (· ≫ ·) ?_ ?_)
    · refine (mat_whiskerRight_diag_apply _ _ _ _).trans ?_
      exact congrArg (· ▷ _)
        (congrArg (α.act q).equiv.functor.map (mapMatAssocIso_hom_apply α r s t))
    refine (mat_comp_unit (P := tgt)
      ((mapMatμIso (α.act q).equiv.functor ((Mat_.embedding C).obj (α.comp r s).obj)
          ((Mat_.embedding C).obj (α.comp (r * s) t).obj)).inv ▷
        (Mat_.embedding C).obj (α.comp q (r * (s * t))).obj) _
      ((PUnit.unit, PUnit.unit), PUnit.unit) (fun ⟨⟨⟨⟩, ⟨⟩⟩, ⟨⟩⟩ ↦ rfl)
      ((PUnit.unit, PUnit.unit), PUnit.unit) ((PUnit.unit, PUnit.unit), PUnit.unit)).trans
        (congrArg₂ (· ≫ ·) ?_ ?_)
    · refine (mat_whiskerRight_diag_apply _ _ _ _).trans ?_
      exact congrArg (· ▷ _) (Mat_.isoOfEquiv_inv_apply_self
        (M := (α.act q).equiv.functor.mapMat_.obj ((Mat_.embedding C).obj (α.comp r s).obj) ⊗
          (α.act q).equiv.functor.mapMat_.obj ((Mat_.embedding C).obj (α.comp (r * s) t).obj))
        (N := (α.act q).equiv.functor.mapMat_.obj
          ((Mat_.embedding C).obj (α.comp r s).obj ⊗
            (Mat_.embedding C).obj (α.comp (r * s) t).obj))
        (Equiv.refl (PUnit × PUnit)) (fun _ ↦ Functor.Monoidal.μIso (α.act q).equiv.functor _ _)
        (PUnit.unit, PUnit.unit))
    refine (mat_comp_unit (P := tgt)
      (((α.act q).mapMat.equiv.functor.obj ((Mat_.embedding C).obj (α.comp r s).obj) ⊗
          (α.act q).mapMat.equiv.functor.obj ((Mat_.embedding C).obj (α.comp (r * s) t).obj)) ◁
        eqToHom (congrArg (fun x ↦ (Mat_.embedding C).obj (α.comp q x).obj)
          (mul_assoc r s t).symm)) _
      ((PUnit.unit, PUnit.unit), PUnit.unit) (fun ⟨⟨⟨⟩, ⟨⟩⟩, ⟨⟩⟩ ↦ rfl)
      ((PUnit.unit, PUnit.unit), PUnit.unit) ((PUnit.unit, PUnit.unit), PUnit.unit)).trans
        (congrArg₂ (· ≫ ·) ?_ ?_)
    · refine (mat_whiskerLeft_diag_apply _ _ _ _).trans ?_
      exact congrArg (_ ◁ ·) (mat_embedding_eqToHom _)
    refine (Mat_.associator_hom_comp_apply
      ((α.act q).mapMat.equiv.functor.obj ((Mat_.embedding C).obj (α.comp r s).obj))
      ((α.act q).mapMat.equiv.functor.obj ((Mat_.embedding C).obj (α.comp (r * s) t).obj))
      ((Mat_.embedding C).obj (α.comp q ((r * s) * t)).obj) (Q := tgt) _
      ((PUnit.unit, PUnit.unit), PUnit.unit) ((PUnit.unit, PUnit.unit), PUnit.unit)).trans
        (congrArg _ ?_)
    refine (Mat_.whiskerLeft_isoOfEquiv_hom_comp_apply
      ((α.act q).mapMat.equiv.functor.obj ((Mat_.embedding C).obj (α.comp r s).obj))
      (N₁ := ((LinearPseudonaturalIso.vcomp
          (LinearPseudonaturalIso.whiskerLeft (α.act q).mapMat (α.comp (r * s) t).mapMatComp)
          (α.comp q ((r * s) * t)).mapMatComp).reassocSource.castTarget
        (congrArg (fun x ↦ (α.act x).mapMat) (mul_assoc q (r * s) t).symm)).obj)
      (N₂ := (LinearPseudonaturalIso.vcomp
        (LinearPseudonaturalIso.whiskerRight (α.comp q (r * s)).mapMatComp (α.act t).mapMat)
        (α.comp (q * (r * s)) t).mapMatComp).obj)
      (Equiv.refl (PUnit × PUnit)) (fun _ ↦ (α.assoc q (r * s) t).hom) (Q := tgt) _
      (PUnit.unit, (PUnit.unit, PUnit.unit)) ((PUnit.unit, PUnit.unit), PUnit.unit)).trans
        (congrArg _ ?_)
    refine (associator_inv_comp_apply
      ((α.act q).mapMat.equiv.functor.obj ((Mat_.embedding C).obj (α.comp r s).obj))
      ((Mat_.embedding C).obj (α.comp q (r * s)).obj)
      ((Mat_.embedding C).obj (α.comp (q * (r * s)) t).obj) (Q := tgt) _
      (PUnit.unit, (PUnit.unit, PUnit.unit)) ((PUnit.unit, PUnit.unit), PUnit.unit)).trans
        (congrArg _ ?_)
    refine (Mat_.isoOfEquiv_hom_whiskerRight_comp_apply
      (M₁ := ((LinearPseudonaturalIso.vcomp
          (LinearPseudonaturalIso.whiskerLeft (α.act q).mapMat (α.comp r s).mapMatComp)
          (α.comp q (r * s)).mapMatComp).reassocSource.castTarget
        (congrArg (fun x ↦ (α.act x).mapMat) (mul_assoc q r s).symm)).obj)
      (M₂ := (LinearPseudonaturalIso.vcomp
        (LinearPseudonaturalIso.whiskerRight (α.comp q r).mapMatComp (α.act s).mapMat)
        (α.comp (q * r) s).mapMatComp).obj)
      (Equiv.refl (PUnit × PUnit)) (fun _ ↦ (α.assoc q r s).hom)
      ((Mat_.embedding C).obj (α.comp (q * (r * s)) t).obj)
      ((((Mat_.embedding C).obj (α.comp q r).obj) ⊗
          ((Mat_.embedding C).obj (α.comp (q * r) s).obj)) ◁
        eqToHom (congrArg (fun x ↦ (Mat_.embedding C).obj (α.comp x t).obj)
          (mul_assoc q r s).symm))
      ((PUnit.unit, PUnit.unit), PUnit.unit) ((PUnit.unit, PUnit.unit), PUnit.unit)).trans
        (congrArg _ ?_)
    refine (mat_whiskerLeft_diag_apply _ _ _ _).trans ?_
    exact congrArg (_ ◁ ·) (mat_embedding_eqToHom _)
  · -- Step 3: Evaluate the right-hand side of the pentagonator at `(((), ()), ())`.
    refine (Mat_.smul_apply _ _ _ _).trans (congrArg ((π.π q r s t : k) • ·) ?_)
    refine (Mat_.associator_hom_comp_apply
      ((α.act q).mapMat.equiv.functor.obj
        ((α.act r).mapMat.equiv.functor.obj ((Mat_.embedding C).obj (α.comp s t).obj)))
      ((α.act q).mapMat.equiv.functor.obj ((Mat_.embedding C).obj (α.comp r (s * t)).obj))
      ((Mat_.embedding C).obj (α.comp q (r * (s * t))).obj) (Q := tgt) _
      ((PUnit.unit, PUnit.unit), PUnit.unit) ((PUnit.unit, PUnit.unit), PUnit.unit)).trans
        (congrArg _ ?_)
    refine (Mat_.whiskerLeft_isoOfEquiv_hom_comp_apply
      ((α.act q).mapMat.equiv.functor.obj
        ((α.act r).mapMat.equiv.functor.obj ((Mat_.embedding C).obj (α.comp s t).obj)))
      (N₁ := ((LinearPseudonaturalIso.vcomp
          (LinearPseudonaturalIso.whiskerLeft (α.act q).mapMat (α.comp r (s * t)).mapMatComp)
          (α.comp q (r * (s * t))).mapMatComp).reassocSource.castTarget
        (congrArg (fun x ↦ (α.act x).mapMat) (mul_assoc q r (s * t)).symm)).obj)
      (N₂ := (LinearPseudonaturalIso.vcomp
        (LinearPseudonaturalIso.whiskerRight (α.comp q r).mapMatComp (α.act (s * t)).mapMat)
        (α.comp (q * r) (s * t)).mapMatComp).obj)
      (Equiv.refl (PUnit × PUnit)) (fun _ ↦ (α.assoc q r (s * t)).hom) (Q := tgt) _
      (PUnit.unit, (PUnit.unit, PUnit.unit)) ((PUnit.unit, PUnit.unit), PUnit.unit)).trans
        (congrArg _ ?_)
    refine (associator_inv_comp_apply
      ((α.act q).mapMat.equiv.functor.obj
        ((α.act r).mapMat.equiv.functor.obj ((Mat_.embedding C).obj (α.comp s t).obj)))
      ((Mat_.embedding C).obj (α.comp q r).obj)
      ((Mat_.embedding C).obj (α.comp (q * r) (s * t)).obj) (Q := tgt) _
      (PUnit.unit, (PUnit.unit, PUnit.unit)) ((PUnit.unit, PUnit.unit), PUnit.unit)).trans
        (congrArg _ ?_)
    refine (Mat_.isoOfEquiv_hom_whiskerRight_comp_apply
      (M₁ := ((α.act q).mapMat.comp (α.act r).mapMat).equiv.functor.obj
          ((Mat_.embedding C).obj (α.comp s t).obj) ⊗ (Mat_.embedding C).obj (α.comp q r).obj)
      (M₂ := (Mat_.embedding C).obj (α.comp q r).obj ⊗
        (α.act (q * r)).mapMat.equiv.functor.obj ((Mat_.embedding C).obj (α.comp s t).obj))
      (Equiv.prodComm PUnit PUnit)
      (fun _ ↦ (α.comp q r).iso.app (α.comp s t).obj)
      ((Mat_.embedding C).obj (α.comp (q * r) (s * t)).obj) (Q := tgt) _
      ((PUnit.unit, PUnit.unit), PUnit.unit) ((PUnit.unit, PUnit.unit), PUnit.unit)).trans
        (congrArg _ ?_)
    refine (Mat_.associator_hom_comp_apply
      ((Mat_.embedding C).obj (α.comp q r).obj)
      ((α.act (q * r)).mapMat.equiv.functor.obj ((Mat_.embedding C).obj (α.comp s t).obj))
      ((Mat_.embedding C).obj (α.comp (q * r) (s * t)).obj) (Q := tgt) _
      ((PUnit.unit, PUnit.unit), PUnit.unit) ((PUnit.unit, PUnit.unit), PUnit.unit)).trans
        (congrArg _ ?_)
    refine (Mat_.whiskerLeft_isoOfEquiv_hom_comp_apply
      ((Mat_.embedding C).obj (α.comp q r).obj)
      (N₁ := ((LinearPseudonaturalIso.vcomp
          (LinearPseudonaturalIso.whiskerLeft (α.act (q * r)).mapMat (α.comp s t).mapMatComp)
          (α.comp (q * r) (s * t)).mapMatComp).reassocSource.castTarget
        (congrArg (fun x ↦ (α.act x).mapMat) (mul_assoc (q * r) s t).symm)).obj)
      (N₂ := (LinearPseudonaturalIso.vcomp
        (LinearPseudonaturalIso.whiskerRight (α.comp (q * r) s).mapMatComp (α.act t).mapMat)
        (α.comp ((q * r) * s) t).mapMatComp).obj)
      (Equiv.refl (PUnit × PUnit)) (fun _ ↦ (α.assoc (q * r) s t).hom)
      (α_ ((Mat_.embedding C).obj (α.comp q r).obj)
        ((Mat_.embedding C).obj (α.comp (q * r) s).obj)
        ((Mat_.embedding C).obj (α.comp ((q * r) * s) t).obj)).inv
      (PUnit.unit, (PUnit.unit, PUnit.unit)) ((PUnit.unit, PUnit.unit), PUnit.unit)).trans
        (congrArg _ ?_)
    exact mat_associator_inv_self
      ((Mat_.embedding C).obj (α.comp q r).obj)
      ((Mat_.embedding C).obj (α.comp (q * r) s).obj)
      ((Mat_.embedding C).obj (α.comp ((q * r) * s) t).obj)
      ((PUnit.unit, PUnit.unit), PUnit.unit)

/-- Diagonal monomial isomorphism lifting a left-unitor modification iso in `C` to `Mat_ C`. -/
@[expose]
def mapMatLeftUnitorIso {Q : Type uQ} [Group Q] {π : NormalizedFourCocycle Q k}
    (α : AnomalousAction k Q C π) (q : Q) :
    (((α.comp 1 q).mapMatComp).castTarget
      (congrArg (fun x ↦ (α.act x).mapMat) (one_mul q))).obj ≅
    (LinearPseudonaturalIso.vcomp
      (LinearPseudonaturalIso.whiskerRight α.unit.mapMatUnit (α.act q).mapMat)
      (LinearPseudonaturalIso.leftUnitorAuto (α.act q).mapMat)).obj :=
  Mat_.isoOfEquiv
    (M := (((α.comp 1 q).mapMatComp).castTarget
      (congrArg (fun x ↦ (α.act x).mapMat) (one_mul q))).obj)
    (N := (LinearPseudonaturalIso.vcomp
      (LinearPseudonaturalIso.whiskerRight α.unit.mapMatUnit (α.act q).mapMat)
      (LinearPseudonaturalIso.leftUnitorAuto (α.act q).mapMat)).obj)
    (Equiv.prodPUnit PUnit).symm fun _ ↦ (α.leftUnitor q).hom

private theorem mapMatLeftUnitorIso_hom_apply {Q : Type uQ} [Group Q]
    {π : NormalizedFourCocycle Q k} (α : AnomalousAction k Q C π) (q : Q) :
    (mapMatLeftUnitorIso α q).hom PUnit.unit (PUnit.unit, PUnit.unit) =
      (α.leftUnitor q).hom.hom :=
  Mat_.isoOfEquiv_hom_apply_self
    (M := (((α.comp 1 q).mapMatComp).castTarget
      (congrArg (fun x ↦ (α.act x).mapMat) (one_mul q))).obj)
    (N := (LinearPseudonaturalIso.vcomp
      (LinearPseudonaturalIso.whiskerRight α.unit.mapMatUnit (α.act q).mapMat)
      (LinearPseudonaturalIso.leftUnitorAuto (α.act q).mapMat)).obj)
    (Equiv.prodPUnit PUnit).symm (fun _ ↦ (α.leftUnitor q).hom) PUnit.unit

private theorem mapMatLeftUnitor_comp_rightUnitor_apply {Q : Type uQ} [Group Q]
    {π : NormalizedFourCocycle Q k} (α : AnomalousAction k Q C π) (q : Q) :
    ((mapMatLeftUnitorIso α q).hom ≫ (ρ_ α.unit.mapMatUnit.obj).hom) PUnit.unit PUnit.unit =
      (α.leftUnitor q).hom.hom ≫ (ρ_ α.unit.obj).hom :=
  (mat_comp_unit (mapMatLeftUnitorIso α q).hom (ρ_ α.unit.mapMatUnit.obj).hom
    (PUnit.unit, PUnit.unit) (fun ⟨⟨⟩, ⟨⟩⟩ ↦ rfl) PUnit.unit PUnit.unit).trans
    (congrArg₂ (· ≫ ·) (mapMatLeftUnitorIso_hom_apply α q)
      (mat_rightUnitor_hom_unit α.unit.mapMatUnit.obj PUnit.unit))

/-- Shared diagonal tail lemma for left- and right-unitor modification naturality. -/
private theorem mat_castTarget_unitor_tail {Q : Type uQ} [Group Q]
    {π : NormalizedFourCocycle Q k} (α : AnomalousAction k Q C π)
    {X : C} {Y : Mat_ C} (u : Y.ι) (f : (Mat_.embedding C).obj X ⟶ Y)
    (f' : X ⟶ Y.X u) (hf : f PUnit.unit u = f')
    {a b : Q} (hab : a = b) (M : Mat_ C) (i j : M.ι) [Decidable (i = j)] :
    (((Mat_.embedding C).obj X ◁
        eqToHom (congrArg (fun E ↦ E.equiv.functor.obj M)
          (congrArg (fun x ↦ (α.act x).mapMat) hab))) ≫
      (f ▷ (α.act b).mapMat.equiv.functor.obj M)) (PUnit.unit, i) (u, j) =
    if h : i = j then
      (X ◁ eqToHom (congrArg (fun E ↦ E.equiv.functor.obj (M.X i)) (congrArg α.act hab))) ≫
        ((f' ▷ (α.act b).equiv.functor.obj (M.X i)) ≫
          (eqToHom (by subst h; rfl) :
            (Y.X u ⊗ (α.act b).equiv.functor.obj (M.X i)) ⟶
            (Y.X u ⊗ (α.act b).equiv.functor.obj (M.X j))))
    else 0 := by
  subst hab
  have h1 : (((Mat_.embedding C).obj X ◁
        eqToHom (congrArg (fun E ↦ E.equiv.functor.obj M)
          (congrArg (fun x ↦ (α.act x).mapMat) (rfl : a = a)))) ≫
      (f ▷ (α.act a).mapMat.equiv.functor.obj M)) =
      (f ▷ (α.act a).mapMat.equiv.functor.obj M) := by
    rw [eqToHom_refl, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  refine (congrFun (congrFun h1 (PUnit.unit, i)) (u, j)).trans ?_
  change (f PUnit.unit u ⊗ₘ (𝟙 ((α.act a).mapMat.equiv.functor.obj M)) i j) = _
  by_cases h : i = j
  · subst h
    simp only [↓reduceDIte, eqToHom_refl, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    refine ((congrArg (· ⊗ₘ _) hf).trans ?_).trans (Category.comp_id _).symm
    exact (congrArg (_ ⊗ₘ ·)
      (Mat_.id_apply_self ((α.act a).mapMat.equiv.functor.obj M) i)).trans (tensorHom_id _ _)
  · simp only [h, ↓reduceDIte]
    exact (congrArg (_ ⊗ₘ ·)
      (Mat_.id_apply_of_ne ((α.act a).mapMat.equiv.functor.obj M) i j h)).trans
      (MonoidalPreadditive.tensor_zero _)

/-- Entrywise left-unitor modification naturality for the matrix-envelope lift
`AnomalousAction.mapMat`. -/
private theorem mapMatLeftUnitor_comm {Q : Type uQ} [Group Q] {π : NormalizedFourCocycle Q k}
    (α : AnomalousAction k Q C π) (q : Q) (M : Mat_ C) :
    (((α.comp 1 q).mapMatComp).castTarget
        (congrArg (fun x ↦ (α.act x).mapMat) (one_mul q))).iso.hom.app M ≫
      ((mapMatLeftUnitorIso α q).hom ▷ (α.act q).mapMat.equiv.functor.obj M) =
    (((α.act 1).mapMat.comp (α.act q).mapMat).equiv.functor.obj M ◁
        (mapMatLeftUnitorIso α q).hom) ≫
      (LinearPseudonaturalIso.vcomp
        (LinearPseudonaturalIso.whiskerRight α.unit.mapMatUnit (α.act q).mapMat)
        (LinearPseudonaturalIso.leftUnitorAuto (α.act q).mapMat)).iso.hom.app M := by
  classical
  simp only [LinearPseudonaturalIso.castTarget_iso_hom_app,
    LinearPseudonaturalIso.vcomp_iso_hom_app,
    LinearPseudonaturalIso.whiskerRight_iso_hom_app,
    LinearPseudonaturalIso.leftUnitorAuto_iso_hom_app,
    LinearPseudonaturalIso.whiskerRight_obj,
    LinearPseudonaturalIso.leftUnitorAuto_obj,
    LinearMonoidalAutoequiv.comp_functor_obj,
    LinearMonoidalAutoequiv.id_functor_obj,
    mapMatComp_iso_hom_app, mapMatComp_obj,
    mapMatUnit_iso_hom_app, mapMatUnit_obj,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  refine (Category.assoc _ _ _).trans ?_
  apply Mat_.hom_ext
  intro p q'
  rcases p with ⟨(i : M.ι), ⟨⟩⟩; rcases q' with ⟨⟨⟨⟩, ⟨⟩⟩, (j : M.ι)⟩
  let eij (h : i = j) :
      ((α.unit.obj ⊗ 𝟙_ C) ⊗ (α.act q).equiv.functor.obj (M.X i)) ⟶
      ((α.unit.obj ⊗ 𝟙_ C) ⊗ (α.act q).equiv.functor.obj (M.X j)) :=
    eqToHom (by subst h; rfl)
  have hMid :
      (if h : i = j then
        (((α.comp 1 q).castTarget (congrArg α.act (one_mul q))).iso.hom.app (M.X i) ≫
          ((α.leftUnitor q).hom.hom ▷ (α.act q).equiv.functor.obj (M.X i))) ≫ eij h
      else 0) =
      if h : i = j then
        ((((α.act 1).comp (α.act q)).equiv.functor.obj (M.X i) ◁ (α.leftUnitor q).hom.hom) ≫
          (LinearPseudonaturalIso.vcomp
            (LinearPseudonaturalIso.whiskerRight α.unit (α.act q))
            (LinearPseudonaturalIso.leftUnitorAuto (α.act q))).iso.hom.app (M.X i)) ≫ eij h
      else 0 :=
    dite_eq_of_eq fun h ↦ by
      subst h; exact congrArg (· ≫ eij rfl) ((α.leftUnitor q).comm (M.X i))
  let tgtM : Mat_ C :=
    (((Mat_.embedding C).obj α.unit.obj ⊗ 𝟙_ (Mat_ C)) ⊗
      (α.act q).mapMat.equiv.functor.obj M)
  refine Eq.trans ?_ (hMid.trans (Eq.symm ?_))
  · exact ((Mat_.isoOfEquiv_hom_comp_apply
        (M := ((α.act 1).comp (α.act q)).equiv.functor.mapMat_.obj M ⊗
          (Mat_.embedding C).obj (α.comp 1 q).obj)
        (N := (Mat_.embedding C).obj (α.comp 1 q).obj ⊗
          (α.act (1 * q)).equiv.functor.mapMat_.obj M)
        (Equiv.prodComm M.ι PUnit) (fun r' ↦ (α.comp 1 q).iso.app (M.X r'.1)) (P := tgtM) _
        (i, PUnit.unit) ((PUnit.unit, PUnit.unit), j)).trans
      (comp_if_zero _ (mat_castTarget_unitor_tail α (PUnit.unit, PUnit.unit)
        (mapMatLeftUnitorIso α q).hom (α.leftUnitor q).hom.hom
        (mapMatLeftUnitorIso_hom_apply α q) (one_mul q) M i j))).trans
      (dite_eq_of_eq fun h ↦ by
        simp only [LinearPseudonaturalIso.castTarget_iso_hom_app]
        exact comp4_reassoc _ _ _ _)
  · exact ((Mat_.whiskerLeft_isoOfEquiv_hom_comp_apply
        (((α.act 1).mapMat.comp (α.act q).mapMat).equiv.functor.obj M)
        (N₁ := (((α.comp 1 q).mapMatComp).castTarget
          (congrArg (fun x ↦ (α.act x).mapMat) (one_mul q))).obj)
        (N₂ := (LinearPseudonaturalIso.vcomp
          (LinearPseudonaturalIso.whiskerRight α.unit.mapMatUnit (α.act q).mapMat)
          (LinearPseudonaturalIso.leftUnitorAuto (α.act q).mapMat)).obj)
        (Equiv.prodPUnit PUnit).symm (fun _ ↦ (α.leftUnitor q).hom) (Q := tgtM) _
        (i, PUnit.unit) ((PUnit.unit, PUnit.unit), j)).trans (comp_if_zero _ (
      (associator_inv_comp_apply
        (((α.act 1).mapMat.comp (α.act q).mapMat).equiv.functor.obj M)
        ((Mat_.embedding C).obj α.unit.obj) (𝟙_ (Mat_ C)) (Q := tgtM) _
        (i, (PUnit.unit, PUnit.unit)) ((PUnit.unit, PUnit.unit), j)).trans (comp_if_zero _ (
      (Mat_.isoOfEquiv_hom_whiskerRight_comp_apply
        (M₁ := (α.act 1).equiv.functor.mapMat_.obj ((α.act q).mapMat.equiv.functor.obj M) ⊗
          (Mat_.embedding C).obj α.unit.obj)
        (M₂ := (Mat_.embedding C).obj α.unit.obj ⊗
          (LinearMonoidalAutoequiv.id k C).equiv.functor.mapMat_.obj
            ((α.act q).mapMat.equiv.functor.obj M))
        (Equiv.prodComm M.ι PUnit)
        (fun r' ↦ α.unit.iso.app ((α.act q).equiv.functor.obj (M.X r'.1)))
        (𝟙_ (Mat_ C)) (Q := tgtM) _
        ((i, PUnit.unit), PUnit.unit) ((PUnit.unit, PUnit.unit), j)).trans (comp_if_zero _ (
      (Mat_.associator_hom_comp_apply ((Mat_.embedding C).obj α.unit.obj)
        ((α.act q).mapMat.equiv.functor.obj M) (𝟙_ (Mat_ C)) (Q := tgtM) _
        ((PUnit.unit, i), PUnit.unit) ((PUnit.unit, PUnit.unit), j)).trans (comp_if_zero _ (
      (whiskerLeft_rightUnitor_hom_comp_apply ((Mat_.embedding C).obj α.unit.obj)
        ((α.act q).mapMat.equiv.functor.obj M) (Q := tgtM) _
        (PUnit.unit, (i, PUnit.unit)) ((PUnit.unit, PUnit.unit), j)).trans (comp_if_zero _ (
      (whiskerLeft_leftUnitor_inv_comp_apply ((Mat_.embedding C).obj α.unit.obj)
        ((α.act q).mapMat.equiv.functor.obj M) (Q := tgtM) _
        (PUnit.unit, i) ((PUnit.unit, PUnit.unit), j)).trans (comp_if_zero _
      (mat_associator_inv_dite ((Mat_.embedding C).obj α.unit.obj) (𝟙_ (Mat_ C))
        ((α.act q).mapMat.equiv.functor.obj M) PUnit.unit PUnit.unit i j))))))))))))).trans
      (dite_eq_of_eq fun h ↦ by
        simp only [LinearPseudonaturalIso.vcomp_iso_hom_app,
          LinearPseudonaturalIso.whiskerRight_iso_hom_app,
          LinearPseudonaturalIso.leftUnitorAuto_iso_hom_app,
          LinearPseudonaturalIso.whiskerRight_obj,
          LinearPseudonaturalIso.leftUnitorAuto_obj,
          LinearMonoidalAutoequiv.comp_functor_obj,
          LinearMonoidalAutoequiv.id_functor_obj,
          MonoidalCategory.whiskerLeft_comp]
        exact comp8_reassoc _ _ _ _ _ _ _ _)

/-- Diagonal monomial isomorphism lifting a right-unitor modification iso in `C` to `Mat_ C`. -/
@[expose]
def mapMatRightUnitorIso {Q : Type uQ} [Group Q] {π : NormalizedFourCocycle Q k}
    (α : AnomalousAction k Q C π) (q : Q) :
    (((α.comp q 1).mapMatComp).castTarget
      (congrArg (fun x ↦ (α.act x).mapMat) (mul_one q))).obj ≅
    (LinearPseudonaturalIso.vcomp
      (LinearPseudonaturalIso.whiskerLeft (α.act q).mapMat α.unit.mapMatUnit)
      (LinearPseudonaturalIso.rightUnitorAuto (α.act q).mapMat)).obj :=
  Mat_.isoOfEquiv
    (M := (((α.comp q 1).mapMatComp).castTarget
      (congrArg (fun x ↦ (α.act x).mapMat) (mul_one q))).obj)
    (N := (LinearPseudonaturalIso.vcomp
      (LinearPseudonaturalIso.whiskerLeft (α.act q).mapMat α.unit.mapMatUnit)
      (LinearPseudonaturalIso.rightUnitorAuto (α.act q).mapMat)).obj)
    (Equiv.prodPUnit PUnit).symm fun _ ↦ (α.rightUnitor q).hom

private theorem mapMatRightUnitorIso_hom_apply {Q : Type uQ} [Group Q]
    {π : NormalizedFourCocycle Q k} (α : AnomalousAction k Q C π) (q : Q) :
    (mapMatRightUnitorIso α q).hom PUnit.unit (PUnit.unit, PUnit.unit) =
      (α.rightUnitor q).hom.hom :=
  Mat_.isoOfEquiv_hom_apply_self
    (M := (((α.comp q 1).mapMatComp).castTarget
      (congrArg (fun x ↦ (α.act x).mapMat) (mul_one q))).obj)
    (N := (LinearPseudonaturalIso.vcomp
      (LinearPseudonaturalIso.whiskerLeft (α.act q).mapMat α.unit.mapMatUnit)
      (LinearPseudonaturalIso.rightUnitorAuto (α.act q).mapMat)).obj)
    (Equiv.prodPUnit PUnit).symm (fun _ ↦ (α.rightUnitor q).hom) PUnit.unit

private theorem mapMatRightUnitor_comp_rightUnitor_apply {Q : Type uQ} [Group Q]
    {π : NormalizedFourCocycle Q k} (α : AnomalousAction k Q C π) (q : Q) :
    ((mapMatRightUnitorIso α q).hom ≫
        (ρ_ ((α.act q).mapMat.equiv.functor.obj α.unit.mapMatUnit.obj)).hom) PUnit.unit PUnit.unit =
      (α.rightUnitor q).hom.hom ≫ (ρ_ ((α.act q).equiv.functor.obj α.unit.obj)).hom :=
  (mat_comp_unit (mapMatRightUnitorIso α q).hom
    (ρ_ ((α.act q).mapMat.equiv.functor.obj α.unit.mapMatUnit.obj)).hom
    (PUnit.unit, PUnit.unit) (fun ⟨⟨⟩, ⟨⟩⟩ ↦ rfl) PUnit.unit PUnit.unit).trans
    (congrArg₂ (· ≫ ·) (mapMatRightUnitorIso_hom_apply α q)
      (mat_rightUnitor_hom_unit ((α.act q).mapMat.equiv.functor.obj α.unit.mapMatUnit.obj)
        PUnit.unit))

/-- Entrywise right-unitor modification naturality for the matrix-envelope lift
`AnomalousAction.mapMat`. -/
private theorem mapMatRightUnitor_comm {Q : Type uQ} [Group Q] {π : NormalizedFourCocycle Q k}
    (α : AnomalousAction k Q C π) (q : Q) (M : Mat_ C) :
    (((α.comp q 1).mapMatComp).castTarget
        (congrArg (fun x ↦ (α.act x).mapMat) (mul_one q))).iso.hom.app M ≫
      ((mapMatRightUnitorIso α q).hom ▷ (α.act q).mapMat.equiv.functor.obj M) =
    (((α.act q).mapMat.comp (α.act 1).mapMat).equiv.functor.obj M ◁
        (mapMatRightUnitorIso α q).hom) ≫
      (LinearPseudonaturalIso.vcomp
        (LinearPseudonaturalIso.whiskerLeft (α.act q).mapMat α.unit.mapMatUnit)
        (LinearPseudonaturalIso.rightUnitorAuto (α.act q).mapMat)).iso.hom.app M := by
  classical
  simp only [LinearPseudonaturalIso.castTarget_iso_hom_app,
    LinearPseudonaturalIso.vcomp_iso_hom_app,
    LinearPseudonaturalIso.whiskerLeft_iso_hom_app,
    LinearPseudonaturalIso.rightUnitorAuto_iso_hom_app,
    LinearPseudonaturalIso.whiskerLeft_obj,
    LinearPseudonaturalIso.rightUnitorAuto_obj,
    LinearMonoidalAutoequiv.comp_functor_obj,
    LinearMonoidalAutoequiv.id_functor_obj,
    mapMatComp_iso_hom_app, mapMatComp_obj,
    mapMatUnit_iso_hom_app, mapMatUnit_obj,
    LinearMonoidalAutoequiv.mapMat_μ, LinearMonoidalAutoequiv.mapMat_δ,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (rightUnitor_rhs_reassoc _ _ _ _ _ _ _ _ _).symm)
  apply Mat_.hom_ext
  intro p q'
  rcases p with ⟨(i : M.ι), ⟨⟩⟩; rcases q' with ⟨⟨⟨⟩, ⟨⟩⟩, (j : M.ι)⟩
  let eij (h : i = j) :
      (((α.act q).equiv.functor.obj α.unit.obj ⊗ 𝟙_ C) ⊗ (α.act q).equiv.functor.obj (M.X i)) ⟶
      (((α.act q).equiv.functor.obj α.unit.obj ⊗ 𝟙_ C) ⊗ (α.act q).equiv.functor.obj (M.X j)) :=
    eqToHom (by subst h; rfl)
  have hMid :
      (if h : i = j then
        (((α.comp q 1).castTarget (congrArg α.act (mul_one q))).iso.hom.app (M.X i) ≫
          ((α.rightUnitor q).hom.hom ▷ (α.act q).equiv.functor.obj (M.X i))) ≫ eij h
      else 0) =
      if h : i = j then
        ((((α.act q).comp (α.act 1)).equiv.functor.obj (M.X i) ◁ (α.rightUnitor q).hom.hom) ≫
          (LinearPseudonaturalIso.vcomp
            (LinearPseudonaturalIso.whiskerLeft (α.act q) α.unit)
            (LinearPseudonaturalIso.rightUnitorAuto (α.act q))).iso.hom.app (M.X i)) ≫ eij h
      else 0 :=
    dite_eq_of_eq fun h ↦ by
      subst h; exact congrArg (· ≫ eij rfl) ((α.rightUnitor q).comm (M.X i))
  let tgtM : Mat_ C :=
    (((α.act q).mapMat.equiv.functor.obj ((Mat_.embedding C).obj α.unit.obj) ⊗ 𝟙_ (Mat_ C)) ⊗
      (α.act q).mapMat.equiv.functor.obj M)
  refine Eq.trans ?_ (hMid.trans (Eq.symm ?_))
  · exact ((Mat_.isoOfEquiv_hom_comp_apply
        (M := ((α.act q).comp (α.act 1)).equiv.functor.mapMat_.obj M ⊗
          (Mat_.embedding C).obj (α.comp q 1).obj)
        (N := (Mat_.embedding C).obj (α.comp q 1).obj ⊗
          (α.act (q * 1)).equiv.functor.mapMat_.obj M)
        (Equiv.prodComm M.ι PUnit) (fun r' ↦ (α.comp q 1).iso.app (M.X r'.1)) (P := tgtM) _
        (i, PUnit.unit) ((PUnit.unit, PUnit.unit), j)).trans
      (comp_if_zero _ (mat_castTarget_unitor_tail α (PUnit.unit, PUnit.unit)
        (mapMatRightUnitorIso α q).hom (α.rightUnitor q).hom.hom
        (mapMatRightUnitorIso_hom_apply α q) (mul_one q) M i j))).trans
      (dite_eq_of_eq fun h ↦ by
        simp only [LinearPseudonaturalIso.castTarget_iso_hom_app]
        exact comp4_reassoc _ _ _ _)
  · have h3eq : (α.act q).equiv.functor.mapMat_.map
        (matSwapIso (α.act 1).equiv.functor (LinearMonoidalAutoequiv.id k C).equiv.functor M
          α.unit.obj (fun k ↦ α.unit.iso.app (M.X k))).hom =
        (Mat_.isoOfEquiv
          (M := (α.act q).equiv.functor.mapMat_.obj
            ((α.act 1).equiv.functor.mapMat_.obj M ⊗ (Mat_.embedding C).obj α.unit.obj))
          (N := (α.act q).equiv.functor.mapMat_.obj
            ((Mat_.embedding C).obj α.unit.obj ⊗
              (LinearMonoidalAutoequiv.id k C).equiv.functor.mapMat_.obj M))
          (Equiv.prodComm M.ι PUnit)
          (fun r' ↦ (α.act q).equiv.functor.mapIso (α.unit.iso.app (M.X r'.1)))).hom :=
      mapMat_map_isoOfEquiv (α.act q).equiv.functor
        (M := (α.act 1).equiv.functor.mapMat_.obj M ⊗ (Mat_.embedding C).obj α.unit.obj)
        (N := (Mat_.embedding C).obj α.unit.obj ⊗
          (LinearMonoidalAutoequiv.id k C).equiv.functor.mapMat_.obj M)
        (Equiv.prodComm M.ι PUnit) (fun r' ↦ α.unit.iso.app (M.X r'.1))
    exact ((Mat_.whiskerLeft_isoOfEquiv_hom_comp_apply
        (((α.act q).mapMat.comp (α.act 1).mapMat).equiv.functor.obj M)
        (N₁ := (((α.comp q 1).mapMatComp).castTarget
          (congrArg (fun x ↦ (α.act x).mapMat) (mul_one q))).obj)
        (N₂ := (LinearPseudonaturalIso.vcomp
          (LinearPseudonaturalIso.whiskerLeft (α.act q).mapMat α.unit.mapMatUnit)
          (LinearPseudonaturalIso.rightUnitorAuto (α.act q).mapMat)).obj)
        (Equiv.prodPUnit PUnit).symm (fun _ ↦ (α.rightUnitor q).hom) (Q := tgtM) _
        (i, PUnit.unit) ((PUnit.unit, PUnit.unit), j)).trans (comp_if_zero _ (
      (associator_inv_comp_apply
        (((α.act q).mapMat.comp (α.act 1).mapMat).equiv.functor.obj M)
        ((α.act q).mapMat.equiv.functor.obj ((Mat_.embedding C).obj α.unit.obj))
        (𝟙_ (Mat_ C)) (Q := tgtM) _
        (i, (PUnit.unit, PUnit.unit)) ((PUnit.unit, PUnit.unit), j)).trans (comp_if_zero _ (
      (Mat_.isoOfEquiv_hom_whiskerRight_comp_apply
        (M₁ := (α.act q).equiv.functor.mapMat_.obj ((α.act 1).equiv.functor.mapMat_.obj M) ⊗
          (α.act q).equiv.functor.mapMat_.obj ((Mat_.embedding C).obj α.unit.obj))
        (M₂ := (α.act q).equiv.functor.mapMat_.obj
          ((α.act 1).equiv.functor.mapMat_.obj M ⊗ (Mat_.embedding C).obj α.unit.obj))
        (Equiv.refl (M.ι × PUnit)) (fun _ ↦ Functor.Monoidal.μIso (α.act q).equiv.functor _ _)
        (𝟙_ (Mat_ C)) (Q := tgtM) _
        ((i, PUnit.unit), PUnit.unit) ((PUnit.unit, PUnit.unit), j)).trans (comp_if_zero _ (
      (mat_comp_congr_left (P := tgtM) (congrArg (· ▷ 𝟙_ (Mat_ C)) h3eq) _
        ((i, PUnit.unit), PUnit.unit) ((PUnit.unit, PUnit.unit), j)).trans (
      (Mat_.isoOfEquiv_hom_whiskerRight_comp_apply
        (M₁ := (α.act q).equiv.functor.mapMat_.obj
          ((α.act 1).equiv.functor.mapMat_.obj M ⊗ (Mat_.embedding C).obj α.unit.obj))
        (M₂ := (α.act q).equiv.functor.mapMat_.obj
          ((Mat_.embedding C).obj α.unit.obj ⊗
            (LinearMonoidalAutoequiv.id k C).equiv.functor.mapMat_.obj M))
        (Equiv.prodComm M.ι PUnit)
        (fun r' ↦ (α.act q).equiv.functor.mapIso (α.unit.iso.app (M.X r'.1)))
        (𝟙_ (Mat_ C)) (Q := tgtM) _
        ((i, PUnit.unit), PUnit.unit) ((PUnit.unit, PUnit.unit), j)).trans (comp_if_zero _ (
      (isoOfEquiv_inv_whiskerRight_comp_apply
        (M₁ := (α.act q).equiv.functor.mapMat_.obj ((Mat_.embedding C).obj α.unit.obj) ⊗
          (α.act q).equiv.functor.mapMat_.obj M)
        (M₂ := (α.act q).equiv.functor.mapMat_.obj
          ((Mat_.embedding C).obj α.unit.obj ⊗ M))
        (Equiv.refl (PUnit × M.ι)) (fun _ ↦ Functor.Monoidal.μIso (α.act q).equiv.functor _ _)
        (𝟙_ (Mat_ C)) (Q := tgtM) _
        (PUnit.unit, i) PUnit.unit ((PUnit.unit, PUnit.unit), j)).trans (comp_if_zero _ (
      (Mat_.associator_hom_comp_apply
        ((α.act q).equiv.functor.mapMat_.obj ((Mat_.embedding C).obj α.unit.obj))
        ((α.act q).equiv.functor.mapMat_.obj M) (𝟙_ (Mat_ C)) (Q := tgtM) _
        ((PUnit.unit, i), PUnit.unit) ((PUnit.unit, PUnit.unit), j)).trans (comp_if_zero _ (
      (whiskerLeft_rightUnitor_hom_comp_apply
        ((α.act q).equiv.functor.mapMat_.obj ((Mat_.embedding C).obj α.unit.obj))
        ((α.act q).equiv.functor.mapMat_.obj M) (Q := tgtM) _
        (PUnit.unit, (i, PUnit.unit)) ((PUnit.unit, PUnit.unit), j)).trans (comp_if_zero _ (
      (whiskerLeft_leftUnitor_inv_comp_apply
        ((α.act q).equiv.functor.mapMat_.obj ((Mat_.embedding C).obj α.unit.obj))
        ((α.act q).equiv.functor.mapMat_.obj M) (Q := tgtM) _
        (PUnit.unit, i) ((PUnit.unit, PUnit.unit), j)).trans (comp_if_zero _
      (mat_associator_inv_dite
        ((α.act q).equiv.functor.mapMat_.obj ((Mat_.embedding C).obj α.unit.obj)) (𝟙_ (Mat_ C))
        ((α.act q).equiv.functor.mapMat_.obj M) PUnit.unit PUnit.unit i j)))))))))))))))))).trans
      (dite_eq_of_eq fun h ↦ by
        simp only [LinearPseudonaturalIso.vcomp_iso_hom_app,
          LinearPseudonaturalIso.whiskerLeft_iso_hom_app,
          LinearPseudonaturalIso.rightUnitorAuto_iso_hom_app,
          LinearPseudonaturalIso.whiskerLeft_obj,
          LinearPseudonaturalIso.rightUnitorAuto_obj,
          LinearMonoidalAutoequiv.comp_functor_obj,
          LinearMonoidalAutoequiv.id_functor_obj,
          MonoidalCategory.whiskerLeft_comp]
        exact rightUnitor_rhs_reassoc_tail _ _ _ _ _ _ _ _ _ _)

/-- Middle triangle coherence for the matrix-envelope lift `AnomalousAction.mapMat`. -/
private theorem mapMat_triangle {Q : Type uQ} [Group Q] {π : NormalizedFourCocycle Q k}
    (α : AnomalousAction k Q C π) (q r : Q) :
    ((α.act q).mapMat.equiv.functor.map
        ((mapMatLeftUnitorIso α r).hom ≫ (ρ_ α.unit.mapMatUnit.obj).hom) ▷
        (α.comp q (1 * r)).mapMatComp.obj) ≫
      ((α.act q).mapMat.equiv.functor.obj α.unit.mapMatUnit.obj ◁
        eqToHom (congrArg (fun x ↦ (α.comp q x).mapMatComp.obj) (one_mul r))) =
    (mapMatAssocIso α q 1 r).hom ≫
      (((mapMatRightUnitorIso α q).hom ≫
          (ρ_ ((α.act q).mapMat.equiv.functor.obj α.unit.mapMatUnit.obj)).hom) ▷
        (α.comp (q * 1) r).mapMatComp.obj) ≫
      ((α.act q).mapMat.equiv.functor.obj α.unit.mapMatUnit.obj ◁
        eqToHom (congrArg (fun x ↦ (α.comp x r).mapMatComp.obj) (mul_one q))) := by
  apply Mat_.hom_ext
  intro p q'
  rcases p with ⟨⟨⟩, ⟨⟩⟩; rcases q' with ⟨⟨⟩, ⟨⟩⟩
  refine Eq.trans ?_ ((α.triangle q r).trans (Eq.symm ?_))
  · refine Eq.trans (mat_comp_punit2 _ _ (PUnit.unit, PUnit.unit) _ _) (congrArg₂ (· ≫ ·) ?_ ?_)
    · refine (mat_whiskerRight_diag_apply _ _ _ _).trans ?_
      exact congrArg (· ▷ _)
        (congrArg (α.act q).equiv.functor.map (mapMatLeftUnitor_comp_rightUnitor_apply α r))
    · refine (mat_whiskerLeft_diag_apply _ _ _ _).trans ?_
      exact congrArg (_ ◁ ·) (mat_embedding_eqToHom _)
  · refine Eq.trans (mat_comp_punit2 _ _ (PUnit.unit, PUnit.unit) _ _) (congrArg₂ (· ≫ ·) ?_ ?_)
    · exact mapMatAssocIso_hom_apply α q 1 r
    · refine Eq.trans (mat_comp_punit2 _ _ (PUnit.unit, PUnit.unit) _ _) (congrArg₂ (· ≫ ·) ?_ ?_)
      · refine (mat_whiskerRight_diag_apply _ _ _ _).trans ?_
        exact congrArg (· ▷ _) (mapMatRightUnitor_comp_rightUnitor_apply α q)
      · refine (mat_whiskerLeft_diag_apply _ _ _ _).trans ?_
        exact congrArg (_ ◁ ·) (mat_embedding_eqToHom _)

/-- Left triangle coherence for the matrix-envelope lift `AnomalousAction.mapMat`. -/
private theorem mapMat_leftTriangle {Q : Type uQ} [Group Q] {π : NormalizedFourCocycle Q k}
    (α : AnomalousAction k Q C π) (q r : Q) :
    ((α.act 1).mapMat.equiv.functor.obj (α.comp q r).mapMatComp.obj ◁
        ((mapMatLeftUnitorIso α (q * r)).hom ≫ (ρ_ α.unit.mapMatUnit.obj).hom)) ≫
      α.unit.mapMatUnit.iso.hom.app (α.comp q r).mapMatComp.obj =
    (mapMatAssocIso α 1 q r).hom ≫
      (((mapMatLeftUnitorIso α q).hom ≫ (ρ_ α.unit.mapMatUnit.obj).hom) ▷
        (α.comp (1 * q) r).mapMatComp.obj) ≫
      (α.unit.mapMatUnit.obj ◁
        eqToHom (congrArg (fun x ↦ (α.comp x r).mapMatComp.obj) (one_mul q))) := by
  apply Mat_.hom_ext
  intro p q'
  rcases p with ⟨⟨⟩, ⟨⟩⟩; rcases q' with ⟨⟨⟩, ⟨⟩⟩
  refine Eq.trans ?_ ((α.leftTriangle q r).trans (Eq.symm ?_))
  · refine Eq.trans (mat_comp_punit2 _ _ (PUnit.unit, PUnit.unit) _ _) (congrArg₂ (· ≫ ·) ?_ ?_)
    · refine (mat_whiskerLeft_diag_apply _ _ _ _).trans ?_
      exact congrArg (_ ◁ ·) (mapMatLeftUnitor_comp_rightUnitor_apply α (q * r))
    · rw [mapMatUnit_iso_hom_app]
      exact Mat_.isoOfEquiv_hom_apply_self
        (M := (α.act 1).equiv.functor.mapMat_.obj (α.comp q r).mapMatComp.obj ⊗
          (Mat_.embedding C).obj α.unit.obj)
        (N := (Mat_.embedding C).obj α.unit.obj ⊗
          (LinearMonoidalAutoequiv.id k C).equiv.functor.mapMat_.obj (α.comp q r).mapMatComp.obj)
        (Equiv.prodComm PUnit PUnit) (fun _ ↦ α.unit.iso.app (α.comp q r).obj)
        (PUnit.unit, PUnit.unit)
  · refine Eq.trans (mat_comp_punit2 _ _ (PUnit.unit, PUnit.unit) _ _) (congrArg₂ (· ≫ ·) ?_ ?_)
    · exact mapMatAssocIso_hom_apply α 1 q r
    · refine Eq.trans (mat_comp_punit2 _ _ (PUnit.unit, PUnit.unit) _ _) (congrArg₂ (· ≫ ·) ?_ ?_)
      · refine (mat_whiskerRight_diag_apply _ _ _ _).trans ?_
        exact congrArg (· ▷ _) (mapMatLeftUnitor_comp_rightUnitor_apply α q)
      · refine (mat_whiskerLeft_diag_apply _ _ _ _).trans ?_
        exact congrArg (_ ◁ ·) (mat_embedding_eqToHom _)

/-- Right triangle coherence for the matrix-envelope lift `AnomalousAction.mapMat`. -/
private theorem mapMat_rightTriangle {Q : Type uQ} [Group Q] {π : NormalizedFourCocycle Q k}
    (α : AnomalousAction k Q C π) (q r : Q) :
    ((α.act q).mapMat.equiv.functor.map
        ((mapMatRightUnitorIso α r).hom ≫
          (ρ_ ((α.act r).mapMat.equiv.functor.obj α.unit.mapMatUnit.obj)).hom) ▷
        (α.comp q (r * 1)).mapMatComp.obj) ≫
      ((α.act q).mapMat.equiv.functor.obj
          ((α.act r).mapMat.equiv.functor.obj α.unit.mapMatUnit.obj) ◁
        eqToHom (congrArg (fun x ↦ (α.comp q x).mapMatComp.obj) (mul_one r))) ≫
      (α.comp q r).mapMatComp.iso.hom.app α.unit.mapMatUnit.obj =
    (mapMatAssocIso α q r 1).hom ≫
      ((α.comp q r).mapMatComp.obj ◁
        ((mapMatRightUnitorIso α (q * r)).hom ≫
          (ρ_ ((α.act (q * r)).mapMat.equiv.functor.obj α.unit.mapMatUnit.obj)).hom)) := by
  apply Mat_.hom_ext
  intro p q'
  rcases p with ⟨⟨⟩, ⟨⟩⟩; rcases q' with ⟨⟨⟩, ⟨⟩⟩
  refine Eq.trans ?_ ((α.rightTriangle q r).trans (Eq.symm ?_))
  · refine Eq.trans (mat_comp_punit2 _ _ (PUnit.unit, PUnit.unit) _ _) (congrArg₂ (· ≫ ·) ?_ ?_)
    · refine (mat_whiskerRight_diag_apply _ _ _ _).trans ?_
      exact congrArg (· ▷ _)
        (congrArg (α.act q).equiv.functor.map (mapMatRightUnitor_comp_rightUnitor_apply α r))
    · refine Eq.trans (mat_comp_punit2 _ _ (PUnit.unit, PUnit.unit) _ _) (congrArg₂ (· ≫ ·) ?_ ?_)
      · refine (mat_whiskerLeft_diag_apply _ _ _ _).trans ?_
        exact congrArg (_ ◁ ·) (mat_embedding_eqToHom _)
      · rw [mapMatComp_iso_hom_app]
        exact Mat_.isoOfEquiv_hom_apply_self
          (M := ((α.act q).comp (α.act r)).equiv.functor.mapMat_.obj α.unit.mapMatUnit.obj ⊗
            (Mat_.embedding C).obj (α.comp q r).obj)
          (N := (Mat_.embedding C).obj (α.comp q r).obj ⊗
            (α.act (q * r)).equiv.functor.mapMat_.obj α.unit.mapMatUnit.obj)
          (Equiv.prodComm PUnit PUnit) (fun _ ↦ (α.comp q r).iso.app α.unit.obj)
          (PUnit.unit, PUnit.unit)
  · refine Eq.trans (mat_comp_punit2 _ _ (PUnit.unit, PUnit.unit) _ _) (congrArg₂ (· ≫ ·) ?_ ?_)
    · exact mapMatAssocIso_hom_apply α q r 1
    · refine (mat_whiskerLeft_diag_apply _ _ _ _).trans ?_
      exact congrArg (_ ◁ ·) (mapMatRightUnitor_comp_rightUnitor_apply α (q * r))

/-- Lift a `π`-anomalous action `α` of a group `Q` on `C` to a `π`-anomalous action of `Q` on
the additive matrix envelope `Mat_ C`. -/
@[expose]
def AnomalousAction.mapMat {Q : Type uQ} [Group Q] {π : NormalizedFourCocycle Q k}
    (α : AnomalousAction k Q C π) : AnomalousAction k Q (Mat_ C) π where
  act q := (α.act q).mapMat
  unit := α.unit.mapMatUnit
  comp q r := (α.comp q r).mapMatComp
  assoc q r s :=
    { hom := mapMatAssocIso α q r s
      comm M := by exact mapMatAssoc_comm α q r s M }
  leftUnitor q :=
    { hom := mapMatLeftUnitorIso α q
      comm M := by exact mapMatLeftUnitor_comm α q M }
  rightUnitor q :=
    { hom := mapMatRightUnitorIso α q
      comm M := by exact mapMatRightUnitor_comm α q M }
  pentagonator q r s t := by exact mapMat_pentagonator α q r s t
  triangle q r := by exact mapMat_triangle α q r
  leftTriangle q r := by exact mapMat_leftTriangle α q r
  rightTriangle q r := by exact mapMat_rightTriangle α q r

@[simp]
theorem AnomalousAction.mapMat_act {Q : Type uQ} [Group Q] {π : NormalizedFourCocycle Q k}
    (α : AnomalousAction k Q C π) (q : Q) :
    α.mapMat.act q = (α.act q).mapMat :=
  rfl

@[simp]
theorem AnomalousAction.mapMat_unit {Q : Type uQ} [Group Q] {π : NormalizedFourCocycle Q k}
    (α : AnomalousAction k Q C π) :
    α.mapMat.unit = α.unit.mapMatUnit :=
  rfl

@[simp]
theorem AnomalousAction.mapMat_comp {Q : Type uQ} [Group Q] {π : NormalizedFourCocycle Q k}
    (α : AnomalousAction k Q C π) (q r : Q) :
    α.mapMat.comp q r = (α.comp q r).mapMatComp :=
  rfl

end MatAnomalousActionLift

/-! ### Direct-Sum Twisted Crossed Product `TwistedCrossedProduct` -/

section DirectSumCrossedProduct

variable {k : Type w} [CommRing k] {K : Type uG} [Group K]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The direct-sum twisted crossed product `k`-linear monoidal category
$\mathcal{C} \rtimes_\omega K = \bigoplus_{\sigma \in K} \mathcal{C}_\sigma$, constructed as the
additive matrix envelope `Mat_ (HomogeneousCrossedProduct A ω)` of the homogeneous `K`-graded
crossed product. Objects are finite direct sums $\bigoplus_{i \in I} [V_i, \sigma_i]$ of
homogeneous objects across arbitrary degrees `σ_i : K`, equipping `TwistedCrossedProduct A ω`
with `HasFiniteBiproducts`, `Preadditive`, `Linear k`, `MonoidalCategory`, and
`MonoidalPreadditive`. -/
abbrev TwistedCrossedProduct (A : MonoidalGroupAction k K C)
    (ω : NormalizedThreeCocycle K k) :=
  Mat_ (HomogeneousCrossedProduct A ω)

namespace TwistedCrossedProduct

variable (A : MonoidalGroupAction k K C) (ω : NormalizedThreeCocycle K k)

/-- The canonical strong monoidal `k`-linear embedding of the homogeneous subcategory
`HomogeneousCrossedProduct A ω` into the direct-sum twisted crossed product
`TwistedCrossedProduct A ω`. -/
abbrev ofHomog : HomogeneousCrossedProduct A ω ⥤ TwistedCrossedProduct A ω :=
  Mat_.embedding (HomogeneousCrossedProduct A ω)

/-- Embed a single homogeneous pair `[V, σ]` into the direct-sum twisted crossed product. -/
@[expose]
def ofPair (V : C) (σ : K) : TwistedCrossedProduct A ω :=
  (ofHomog A ω).obj ⟨V, σ⟩

/-- Embed an object `V : C` in degree `1` as `[V] = [V, 1]` in `TwistedCrossedProduct A ω`. -/
@[expose]
def ofObj (V : C) : TwistedCrossedProduct A ω :=
  (ofHomog A ω).obj (HomogeneousCrossedProduct.ofObj (A := A) (ω := ω) V)

/-- Embed a group element `σ : K` as the invertible object `[σ] = [𝟙_ C, σ]` in
`TwistedCrossedProduct A ω`. -/
@[expose]
def ofGroup (σ : K) : TwistedCrossedProduct A ω :=
  (ofHomog A ω).obj (HomogeneousCrossedProduct.ofGroup (A := A) (ω := ω) σ)

@[simp]
theorem ofObj_eq_ofPair (V : C) : ofObj A ω V = ofPair A ω V 1 :=
  rfl

@[simp]
theorem ofGroup_eq_ofPair (σ : K) : ofGroup A ω σ = ofPair A ω (𝟙_ C) σ :=
  rfl

/-- Finite biproducts exist in `TwistedCrossedProduct A ω`, including direct sums of homogeneous
objects of distinct degrees `[V, σ] ⊞ [W, τ]`. -/
theorem hasBinaryBiproduct_ofPair (V W : C) (σ τ : K) :
    Limits.HasBinaryBiproduct (ofPair A ω V σ) (ofPair A ω W τ) :=
  (Limits.hasBinaryBiproducts_of_finite_biproducts (TwistedCrossedProduct A ω)).has_binary_biproduct
    (ofPair A ω V σ) (ofPair A ω W τ)

/-- Multiplicativity isomorphism `[σ] ⊗ [τ] ≅ [σ * τ]` in `TwistedCrossedProduct A ω`. -/
@[expose]
def ofGroupMulIso (σ τ : K) : ofGroup A ω σ ⊗ ofGroup A ω τ ≅ ofGroup A ω (σ * τ) :=
  Mat_.embeddingTensorIso _ _ ≪≫
    (ofHomog A ω).mapIso (HomogeneousCrossedProduct.ofGroupMulIso (A := A) (ω := ω) σ τ)

/-- Right invertibility isomorphism `[σ] ⊗ [σ⁻¹] ≅ 𝟙_` in `TwistedCrossedProduct A ω`. -/
@[expose]
def ofGroupInvIso (σ : K) : ofGroup A ω σ ⊗ ofGroup A ω σ⁻¹ ≅ 𝟙_ (TwistedCrossedProduct A ω) :=
  Mat_.embeddingTensorIso _ _ ≪≫
    (ofHomog A ω).mapIso (HomogeneousCrossedProduct.ofGroupInvIso (A := A) (ω := ω) σ) ≪≫
    (Mat_.embeddingUnitIso (C := HomogeneousCrossedProduct A ω)).symm

/-- Left invertibility isomorphism `[σ⁻¹] ⊗ [σ] ≅ 𝟙_` in `TwistedCrossedProduct A ω`. -/
@[expose]
def ofGroupInvIsoLeft (σ : K) :
    ofGroup A ω σ⁻¹ ⊗ ofGroup A ω σ ≅ 𝟙_ (TwistedCrossedProduct A ω) :=
  Mat_.embeddingTensorIso _ _ ≪≫
    (ofHomog A ω).mapIso (HomogeneousCrossedProduct.ofGroupInvIsoLeft (A := A) (ω := ω) σ) ≪≫
    (Mat_.embeddingUnitIso (C := HomogeneousCrossedProduct A ω)).symm

end TwistedCrossedProduct

end DirectSumCrossedProduct

end CategoryTheory.MonoidalCategory
