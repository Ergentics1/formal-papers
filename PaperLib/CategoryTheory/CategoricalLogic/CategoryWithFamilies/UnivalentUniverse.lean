module

public import PaperLib.CategoryTheory.CategoricalLogic.CategoryWithFamilies.NaturalModelConnectives

/-!
# Internal Homotopy Type Theory and Tarski-Style Cumulative Lifts on Natural Models

This module defines internal homotopy type-theoretic operations, predicates, Tarski-style
cumulative universe lifts, Voevodsky's univalence predicate, and strict connective coherence on a
natural model `M : NaturalModel C` equipped with `Π`-, `Σ`-, and intensional identity structures
(`π`, `ς`, `ι`). It proves strict computation rules at reflexivity for the path operations and
substitution-stability laws for `transportFam`, `apMap`, `apFunc`, `precompArr`, `reflHtpy`,
`idIsEquiv`, `idEquiv`, the homotopy/equivalence/h-level/embedding predicates (`htpyPi`, `htpyArr`,
`secTy`, `retrTy`, `isEquivTy`, `equivTy`, `isContrTy`, `fiberTy`, `isContrMapTy`, `isPropTy`,
`isSetTy`, `isEmbTy`), and universe decoding (`univTy`, `decode`, `el`).

## Main definitions

* `PaperLib.CategoryTheory.NaturalModel.castExt`, `transportFam`, `invPath`, `concatPath`, `apMap`,
  `apFunc`, `apdMap`: context-cast morphisms, transport, path inversion/concatenation, `ap`/`apd`.
* `PaperLib.CategoryTheory.NaturalModel.htpyPi`, `htpyArr`, `reflHtpy`, `precompArr`,
  `postcompArr`, `secTy`, `retrTy`, `isEquivTy`, `equivTy`, `idIsEquiv`, `idEquiv`, `isContrTy`,
  `fiberTy`, `isContrMapTy`, `isPropTy`, `isSetTy`, `isEmbTy`, `htpyEqAp`, `htpyEq`, `HasFunExt`:
  homotopies, pre/postcomposition, equivalences, h-levels, embeddings, and function extensionality.
* `PaperLib.CategoryTheory.NaturalModel.toConstPUnit`, `CumulativeLift`,
  `CumulativeLift.liftTmEquiv`, `CumulativeLift.liftExtIso`, `CumulativeLift.famCodeEquiv`,
  `CumulativeLift.idToEquiv`, `CumulativeLift.IsUnivalent`, `CumulativeLift.liftBasedCtxMor`,
  `CumulativePi`, `CumulativeSigma`, `CumulativeId`, `CumulativeConnectives`: Tarski-style
  cumulative lifts, univalence, and strict connective compatibility.

## Main results

* `PaperLib.CategoryTheory.NaturalModel.castExt_eq_eqToHom`, `castExt_eq_liftSubEq`,
  `castExt_trans`, `castExt_symm`, `castExt_symm_left`, `transportFam_refl`, `invPath_refl`,
  `concatPath_refl_right`, `apMap_refl`, `apdMap_refl`, `app_reflHtpy`, `htpyEqAp_refl`,
  `CumulativeLift.idToEquivAp_refl`, `CumulativeLift.appArr_idToEquiv_refl`: cast groupoid and
  `refl` laws.
* `PaperLib.CategoryTheory.NaturalModel.transportFam_wk_val`, `apMap_wk_val`, `apFunc_wk_val`,
  `precompArr_wk_val`, `htpyPi_wk`, `htpyArr_wk`, `secTy_wk`, `retrTy_wk`, `isEquivTy_wk`,
  `equivTy_wk`, `reflHtpy_wk_val`, `idIsEquiv_wk_val`, `idEquiv_wk_val`, `isContrTy_wk`,
  `fiberTy_wk`, `isContrMapTy_wk`, `isPropTy_wk`, `isSetTy_wk`, `isEmbTy_wk`,
  `CumulativeLift.code_eq_codeEquiv`, `CumulativeLift.decode_eq_codeEquiv_symm`,
  `CumulativeLift.code_wk`: stability and decoding laws.
* `PaperLib.CategoryTheory.NaturalModel.CumulativePi.liftTm_lam_val`, `CumulativePi.liftTy_arr`,
  `CumulativeSigma.liftTm_pair_val`: derived preservation of `λ`-abstraction, arrows, and pairing.

## Implementation notes

* **Scope**: Provides internal definitions, strict `refl`-computation rules, and substitution
  stability for `transportFam`, `apMap`, `apFunc`, `precompArr`, the homotopy/equivalence/h-level/
  embedding predicates, and universe decoding (stability for `invPath`, `concatPath`, `apdMap`,
  `postcompArr`, `htpyEq`, and `idToEquiv` is omitted). Does not prove theorems *from*
  `IsUnivalent` or `HasFunExt`.
* **Equivalences**: `isEquivTy` is Joyal's bi-invertible equivalence `secTy × retrTy` in the HoTT
  Book eq. (2.4.10) and Rijke (2025, §9.2, Def. 9.2.1) (`RInv × LInv`) factor order (whereas HoTT
  Book §4.3 Def. 4.3.1 and Kapulkin–Lumsdaine 2021 Def. 3.1.1 use `LInv × RInv`; terminology
  follows Rijke 2025: §9.2 for `sec`/`retr`/`is-equiv`, Ch. 10 for contractibility and contractible
  maps, Ch. 12 for `isProp`/`isSet`, and Ch. 13 for `htpy-eq`/funext). `isContrMapTy` is defined
  separately without proving equivalence to `isEquivTy`.
* **Predicates & concatenation**: `HasFunExt` and `IsUnivalent` assert per-context `Nonempty`
  inhabitants. `concatPath` transports along the right path so `concatPath_refl_right` holds `=`.
* **Tarski-style universes**: `CumulativeLift` models a Tarski-style universe `(U, El)`
  (Martin-Löf 1984; cf. Voevodsky 2015 and `CategoryUniverse.toNaturalModel` in `NaturalModel.lean`;
  Kapulkin–Lumsdaine 2021, Def. 1.4.14) without a size/monomorphism constraint, so `M₀ = M₁` is
  formally permitted by the signature. Downstream, `isUnivalent_propCumulativeLift` (in
  `SetModelUniverse.lean`) witnesses `IsUnivalent` in the propositional (subsingleton) regime via
  `propext`, and `closedSmallCumulativeConnectives` (in `SetModelClosure.lean`) witnesses
  `CumulativeConnectives` non-degenerately.

## References

* P. Martin-Löf, *Intuitionistic Type Theory*, Notes by Giovanni Sambin, Bibliopolis, Naples,
  1984, ISBN 88-7088-105-9.
* The Univalent Foundations Program, *Homotopy Type Theory*, IAS, Princeton, NJ, 2013, Chs. 2–4
  (incl. eq. (2.4.10), Defs. 3.11.1, 4.2.4, 4.4.1 & Ch. 4 Notes) & §7.1 (Def. 7.1.1),
  arXiv:1308.0729.
* K. Kapulkin and P. LeFanu Lumsdaine, *The simplicial model of Univalent Foundations (after
  Voevodsky)*, JEMS **23** (2021), no. 6, 2071–2126, Defs. 1.4.14, 3.1.1, 3.1.3, Axiom 3.1.4 &
  Thm. 1.4.15, doi:10.4171/JEMS/1050.
* V. Voevodsky, *A C-system defined by a universe category*, Theory Appl. Categ. **30** (2015),
  no. 37, 1181–1214, doi:10.70930/tac/a8860iyd.
* V. Voevodsky, *The equivalence axiom and univalent models of type theory (Talk at CMU on
  February 4, 2010)*, 2014, arXiv:1402.5556 (background on univalence).
* E. Rijke, *Introduction to Homotopy Type Theory*, Cambridge University Press, 2025, §9.2
  (Def. 9.2.1), Ch. 10, Ch. 12 (Defs. 12.1.1, 12.3.1), Ch. 13 (Axiom 13.1.3) & Ch. 17,
  doi:10.1017/9781108933568.
* S. Awodey, *Natural models of homotopy type theory*, Math. Structures Comput. Sci. **28**
  (2018), 241–286, doi:10.1017/s0960129516000268, arXiv:1406.3219v4.
-/

public section

open CategoryTheory

namespace PaperLib.CategoryTheory

universe w v u

namespace NaturalModel

section CastExt

variable {C : Type u} [Category.{v} C] (M : NaturalModel.{w, v, u} C)

/-- Canonical context-cast morphism `M.ext Γ A₁ ⟶ M.ext Γ A₂` induced by `h : A₁ = A₂`
(equal to `eqToHom`; see `castExt_eq_eqToHom`). -/
def castExt {Γ : C} {A₁ A₂ : M.Ty Γ} (h : A₁ = A₂) : M.ext Γ A₁ ⟶ M.ext Γ A₂ :=
  M.cons (M.proj Γ A₁) ((M.var Γ A₁).cast (congrArg (uliftYoneda.{w}.map (M.proj Γ A₁) ≫ ·) h))

/-- Casting an extended context along `rfl` is the identity morphism. -/
@[simp, grind =] lemma castExt_rfl {Γ : C} (A : M.Ty Γ) :
    M.castExt (rfl : A = A) = 𝟙 (M.ext Γ A) := M.cons_proj_var Γ A

/-- `castExt h` coincides with `eqToHom (congrArg (M.ext Γ) h)`. -/
lemma castExt_eq_eqToHom {Γ : C} {A₁ A₂ : M.Ty Γ} (h : A₁ = A₂) :
    M.castExt h = eqToHom (congrArg (M.ext Γ) h) := by
  subst h
  exact M.castExt_rfl A₁

/-- Composing `castExt` with the weakening projection recovers the source projection. -/
@[reassoc (attr := simp), grind =] lemma castExt_proj {Γ : C} {A₁ A₂ : M.Ty Γ} (h : A₁ = A₂) :
    M.castExt h ≫ M.proj Γ A₂ = M.proj Γ A₁ := M.proj_cons _ _

/-- Action of `castExt` on the generic variable's underlying morphism. -/
@[reassoc (attr := simp), grind =] lemma castExt_var_val {Γ : C} {A₁ A₂ : M.Ty Γ} (h : A₁ = A₂) :
    uliftYoneda.{w}.map (M.castExt h) ≫ (M.var Γ A₂).val = (M.var Γ A₁).val := M.var_cons_val _ _

/-- `castExt h` coincides with `liftSubEq (𝟙 Γ)` along the identity-weakening equality. -/
lemma castExt_eq_liftSubEq {Γ : C} {A₁ A₂ : M.Ty Γ} (h : A₁ = A₂) :
    M.castExt h = M.liftSubEq (𝟙 Γ) ((M.wkTy_id A₂).trans h.symm) :=
  M.ext_hom (by rw [M.castExt_proj, M.liftSubEq_proj, Category.comp_id])
    (by rw [M.castExt_var_val, M.liftSubEq_var_val])

/-- Composition of context-cast morphisms along consecutive type equalities. -/
@[simp, grind =] lemma castExt_trans {Γ : C} {A₁ A₂ A₃ : M.Ty Γ} (h₁ : A₁ = A₂) (h₂ : A₂ = A₃) :
    M.castExt h₁ ≫ M.castExt h₂ = M.castExt (h₁.trans h₂) := by
  subst h₁ h₂
  simp

/-- Right inverse law for context-cast morphisms: `castExt h ≫ castExt h.symm = 𝟙`. -/
lemma castExt_symm {Γ : C} {A₁ A₂ : M.Ty Γ} (h : A₁ = A₂) :
    M.castExt h ≫ M.castExt h.symm = 𝟙 (M.ext Γ A₁) :=
  (M.castExt_trans h h.symm).trans (M.castExt_rfl A₁)

/-- Left inverse law for context-cast morphisms: `castExt h.symm ≫ castExt h = 𝟙`. -/
lemma castExt_symm_left {Γ : C} {A₁ A₂ : M.Ty Γ} (h : A₁ = A₂) :
    M.castExt h.symm ≫ M.castExt h = 𝟙 (M.ext Γ A₂) :=
  (M.castExt_trans h.symm h).trans (M.castExt_rfl A₂)

/-- Substituting a presheaf morphism along `sec a` after `proj` cancels both. -/
lemma wk_sec_proj_val {Γ : C} {A : M.Ty Γ} (a : M.Tm Γ A) {F : Cᵒᵖ ⥤ Type (max w v)}
    (t : uliftYoneda.{w}.obj Γ ⟶ F) :
    uliftYoneda.{w}.map (M.sec a) ≫ uliftYoneda.{w}.map (M.proj Γ A) ≫ t = t := by
  rw [← Category.assoc, ← Functor.map_comp, M.sec_proj, CategoryTheory.Functor.map_id,
    Category.id_comp]

/-- Substituting a presheaf morphism along `liftSub σ A` after `proj` commutes with `proj`. -/
lemma wk_liftSub_proj_val {Δ Γ : C} (σ : Δ ⟶ Γ) (A : M.Ty Γ) {F : Cᵒᵖ ⥤ Type (max w v)}
    (t : uliftYoneda.{w}.obj Γ ⟶ F) :
    uliftYoneda.{w}.map (M.liftSub σ A) ≫ uliftYoneda.{w}.map (M.proj Γ A) ≫ t =
      uliftYoneda.{w}.map (M.proj Δ (M.wkTy σ A)) ≫ uliftYoneda.{w}.map σ ≫ t := by
  rw [← Category.assoc, ← Functor.map_comp, M.liftSub_proj, Functor.map_comp, Category.assoc]

/-- Substituting a presheaf morphism along `castExt h` after `proj` simplifies to `proj`. -/
lemma wk_castExt_proj_val {Γ : C} {A₁ A₂ : M.Ty Γ} (h : A₁ = A₂) {F : Cᵒᵖ ⥤ Type (max w v)}
    (t : uliftYoneda.{w}.obj Γ ⟶ F) :
    uliftYoneda.{w}.map (M.castExt h) ≫ uliftYoneda.{w}.map (M.proj Γ A₂) ≫ t =
      uliftYoneda.{w}.map (M.proj Γ A₁) ≫ t := by
  rw [← Category.assoc, ← Functor.map_comp, M.castExt_proj]

/-- Weakening-substitution compatibility expressed via `castExt` along `M.wkTy σ A = A'`. -/
lemma wkTy_liftSub_proj_eq_castExt {Δ Γ : C} (σ : Δ ⟶ Γ) {A : M.Ty Γ} {A' : M.Ty Δ}
    (h : M.wkTy σ A = A') (B : M.Ty Γ) :
    M.wkTy (M.liftSub σ A) (M.wkTy (M.proj Γ A) B) =
      M.wkTy (M.castExt h) (M.wkTy (M.proj Δ A') (M.wkTy σ B)) := by
  rw [M.wkTy_liftSub_proj, ← M.wkTy_comp (M.castExt h), M.castExt_proj]

end CastExt

section ConnectiveHelpers

variable {C : Type u} [Category.{v} C]

/-- Congruence of `Π`-type formation across equal domains and `castExt`-related codomains. -/
lemma PiStructure.pi_congr {M : NaturalModel.{w, v, u} C} (π : M.PiStructure) {Γ : C}
    {A₁ A₂ : M.Ty Γ} (hA : A₁ = A₂) {B₁ : M.Ty (M.ext Γ A₁)} {B₂ : M.Ty (M.ext Γ A₂)}
    (hB : B₁ = M.wkTy (M.castExt hA) B₂) : π.pi A₁ B₁ = π.pi A₂ B₂ := by
  subst hA
  rw [M.castExt_rfl, M.wkTy_id] at hB
  rw [hB]

/-- Congruence of `Σ`-type formation across equal bases and `castExt`-related fibers. -/
lemma SigmaStructure.sigma_congr {M : NaturalModel.{w, v, u} C} (ς : M.SigmaStructure) {Γ : C}
    {A₁ A₂ : M.Ty Γ} (hA : A₁ = A₂) {B₁ : M.Ty (M.ext Γ A₁)} {B₂ : M.Ty (M.ext Γ A₂)}
    (hB : B₁ = M.wkTy (M.castExt hA) B₂) : ς.sigma A₁ B₁ = ς.sigma A₂ B₂ := by
  subst hA
  rw [M.castExt_rfl, M.wkTy_id] at hB
  rw [hB]

/-- Congruence of `idFunc` on `.val` across equal types. -/
lemma PiStructure.idFunc_val_congr {M : NaturalModel.{w, v, u} C} (π : M.PiStructure)
    {Γ : C} {A₁ A₂ : M.Ty Γ} (hA : A₁ = A₂) : (π.idFunc A₁).val = (π.idFunc A₂).val := by
  subst hA
  rfl

/-- Congruence of `compFunc` on `.val` across equal types and morphism values. -/
lemma PiStructure.compFunc_val_congr {M : NaturalModel.{w, v, u} C} (π : M.PiStructure)
    {Γ : C} {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : M.Ty Γ} (eX : X₁ = X₂) (eY : Y₁ = Y₂) (eZ : Z₁ = Z₂)
    {g₁ : M.Tm Γ (π.arr Y₁ Z₁)} {g₂ : M.Tm Γ (π.arr Y₂ Z₂)} (eg : g₁.val = g₂.val)
    {f₁ : M.Tm Γ (π.arr X₁ Y₁)} {f₂ : M.Tm Γ (π.arr X₂ Y₂)} (ef : f₁.val = f₂.val) :
    (π.compFunc g₁ f₁).val = (π.compFunc g₂ f₂).val := by
  subst eX eY eZ
  rw [Tm.ext eg, Tm.ext ef]

/-- Congruence of `lam` on `.val` across `castExt`-related domains, codomains, and bodies. -/
lemma PiStructure.lam_val_congr {M : NaturalModel.{w, v, u} C} (π : M.PiStructure)
    {Γ : C} {A₁ A₂ : M.Ty Γ} (hA : A₁ = A₂)
    {B₁ : M.Ty (M.ext Γ A₁)} {B₂ : M.Ty (M.ext Γ A₂)} (hB : B₁ = M.wkTy (M.castExt hA) B₂)
    {b₁ : M.Tm (M.ext Γ A₁) B₁} {b₂ : M.Tm (M.ext Γ A₂) B₂}
    (hb : b₁.val = uliftYoneda.{w}.map (M.castExt hA) ≫ b₂.val) :
    (π.lam b₁).val = (π.lam b₂).val := by
  subst hA
  rw [M.castExt_rfl, M.wkTy_id] at hB
  rw [M.castExt_rfl, CategoryTheory.Functor.map_id, Category.id_comp] at hb
  subst hB
  rw [Tm.ext hb]

private lemma app_val_congr {M : NaturalModel.{w, v, u} C} (π : M.PiStructure)
    {Γ : C} {A : M.Ty Γ} {B₁ B₂ : M.Ty (M.ext Γ A)} (hB : B₁ = B₂)
    {f₁ : M.Tm Γ (π.pi A B₁)} {f₂ : M.Tm Γ (π.pi A B₂)} (hf : f₁.val = f₂.val) :
    (π.app f₁).val = (π.app f₂).val := by
  subst hB
  rw [Tm.ext hf]

/-- Substitution stability of `idFunc` on `.val`. -/
lemma PiStructure.idFunc_wk_val {M : NaturalModel.{w, v, u} C} (π : M.PiStructure)
    {Δ Γ : C} (σ : Δ ⟶ Γ) (A : M.Ty Γ) :
    uliftYoneda.{w}.map σ ≫ (π.idFunc A).val = (π.idFunc (M.wkTy σ A)).val := by
  change uliftYoneda.{w}.map σ ≫ (π.lam (M.var Γ A)).val = (π.lam (M.var Δ (M.wkTy σ A))).val
  rw [π.lam_wk_val]
  exact π.lam_val_congr rfl (by rw [M.castExt_rfl, M.wkTy_id, M.wkTy_liftSub_proj])
    (by rw [M.castExt_rfl, CategoryTheory.Functor.map_id, Category.id_comp, Tm.wk_val,
      M.liftSub_var_val])

/-- Typed substitution stability of `idFunc`. -/
@[simp, grind =] lemma PiStructure.idFunc_wk {M : NaturalModel.{w, v, u} C} (π : M.PiStructure)
    {Δ Γ : C} (σ : Δ ⟶ Γ) (A : M.Ty Γ) :
    ((π.idFunc A).wk σ).cast (π.arr_wk σ A A) = π.idFunc (M.wkTy σ A) :=
  Tm.ext (π.idFunc_wk_val σ A)

/-- Applying a weakened function `f[p]` to the generic variable `var Γ A` recovers `π.app f`. -/
lemma PiStructure.appArr_wk_var {M : NaturalModel.{w, v, u} C} (π : M.PiStructure)
    {Γ : C} {A B : M.Ty Γ} (f : M.Tm Γ (π.arr A B)) :
    π.appArr ((f.wk (M.proj Γ A)).cast (π.arr_wk (M.proj Γ A) A B)) (M.var Γ A) = π.app f := by
  ext1
  refine (π.eval_val_congr (M.wkTy_liftSub_proj (M.proj Γ A) A B).symm
    (f₂ := (f.wk (M.proj Γ A)).cast (π.pi_wk (M.proj Γ A) A (M.wkTy (M.proj Γ A) B)))
    rfl (M.var Γ A)).trans ((congrArg (uliftYoneda.{w}.map (M.sec (M.var Γ A)) ≫ ·)
      (π.app_wk_val (M.proj Γ A) A (M.wkTy (M.proj Γ A) B) f)).symm.trans ?_)
  have hmor : M.sec (M.var Γ A) ≫ M.liftSub (M.proj Γ A) A = 𝟙 (M.ext Γ A) := M.ext_hom
    (by rw [Category.assoc, M.liftSub_proj, ← Category.assoc, M.sec_proj, Category.id_comp])
    (by rw [Functor.map_comp, Category.assoc, M.liftSub_var_val, M.sec_var_val,
      CategoryTheory.Functor.map_id, Category.id_comp])
  change uliftYoneda.{w}.map (M.sec (M.var Γ A)) ≫
    uliftYoneda.{w}.map (M.liftSub (M.proj Γ A) A) ≫ (π.app f).val = (π.app f).val
  rw [← Category.assoc, ← Functor.map_comp, hmor, CategoryTheory.Functor.map_id, Category.id_comp]

/-- Substitution stability of `compFunc` on `.val`. -/
lemma PiStructure.compFunc_wk_val {M : NaturalModel.{w, v, u} C} (π : M.PiStructure)
    {Δ Γ : C} (σ : Δ ⟶ Γ) {A B D : M.Ty Γ}
    (g : M.Tm Γ (π.arr B D)) (f : M.Tm Γ (π.arr A B)) :
    uliftYoneda.{w}.map σ ≫ (π.compFunc g f).val =
      (π.compFunc ((g.wk σ).cast (π.arr_wk σ B D)) ((f.wk σ).cast (π.arr_wk σ A B))).val := by
  rw [← π.lam_app (π.compFunc g f), π.app_compFunc]
  conv_rhs => rw [← π.lam_app (π.compFunc _ _), π.app_compFunc]
  rw [π.lam_wk_val]
  refine π.lam_val_congr rfl (by rw [M.castExt_rfl, M.wkTy_id, M.wkTy_liftSub_proj]) ?_
  rw [M.castExt_rfl, CategoryTheory.Functor.map_id, Category.id_comp, Tm.wk_val, π.appArr_wk_val]
  refine π.appArr_val_congr (M.wkTy_liftSub_proj σ A B) (M.wkTy_liftSub_proj σ A D)
    (M.wk_liftSub_proj_val σ A g.val) ?_
  rw [Tm.wk_val, π.appArr_wk_val]
  exact π.appArr_val_congr (M.wkTy_liftSub_proj σ A A) (M.wkTy_liftSub_proj σ A B)
    (M.wk_liftSub_proj_val σ A f.val) (M.liftSub_var_val σ A)

/-- Typed substitution stability of `compFunc`. -/
@[simp, grind =] lemma PiStructure.compFunc_wk {M : NaturalModel.{w, v, u} C} (π : M.PiStructure)
    {Δ Γ : C} (σ : Δ ⟶ Γ) {A B D : M.Ty Γ}
    (g : M.Tm Γ (π.arr B D)) (f : M.Tm Γ (π.arr A B)) :
    ((π.compFunc g f).wk σ).cast (π.arr_wk σ A D) =
      π.compFunc ((g.wk σ).cast (π.arr_wk σ B D)) ((f.wk σ).cast (π.arr_wk σ A B)) :=
  Tm.ext (π.compFunc_wk_val σ g f)

/-- Left unit law for internal function composition: `id_B ∘ f = f`. -/
@[simp, grind =] lemma PiStructure.compFunc_idFunc_left {M : NaturalModel.{w, v, u} C}
    (π : M.PiStructure) {Γ : C} {A B : M.Ty Γ} (f : M.Tm Γ (π.arr A B)) :
    π.compFunc (π.idFunc B) f = f := by
  rw [← π.lam_app (π.compFunc (π.idFunc B) f), π.app_compFunc, π.idFunc_wk, π.appArr_idFunc,
    π.appArr_wk_var, π.lam_app]

/-- Right unit law for internal function composition: `f ∘ id_A = f`. -/
@[simp, grind =] lemma PiStructure.compFunc_idFunc_right {M : NaturalModel.{w, v, u} C}
    (π : M.PiStructure) {Γ : C} {A B : M.Ty Γ} (f : M.Tm Γ (π.arr A B)) :
    π.compFunc f (π.idFunc A) = f := by
  rw [← π.lam_app (π.compFunc f (π.idFunc A)), π.app_compFunc, π.idFunc_wk, π.appArr_idFunc,
    π.appArr_wk_var, π.lam_app]

/-- Congruence of `refl` on `.val` across equal types and terms. -/
lemma IdFormation.refl_val_congr {M : NaturalModel.{w, v, u} C} (ι₀ : M.IdFormation)
    {Γ : C} {A₁ A₂ : M.Ty Γ} (hA : A₁ = A₂) {a₁ : M.Tm Γ A₁} {a₂ : M.Tm Γ A₂}
    (ha : a₁.val = a₂.val) : (ι₀.refl a₁).val = (ι₀.refl a₂).val := by
  subst hA
  rw [Tm.ext ha]

/-- Congruence of dependent pairing `pair` on `.val`. -/
lemma SigmaStructure.pair_val_congr {M : NaturalModel.{w, v, u} C} (ς : M.SigmaStructure)
    {Γ : C} {X₁ X₂ : M.Ty Γ} (eX : X₁ = X₂)
    {Y₁ : M.Ty (M.ext Γ X₁)} {Y₂ : M.Ty (M.ext Γ X₂)} (eY : Y₁ = M.wkTy (M.castExt eX) Y₂)
    {x₁ : M.Tm Γ X₁} {x₂ : M.Tm Γ X₂} (hx : x₁.val = x₂.val)
    {y₁ : M.Tm Γ (M.wkTy (M.sec x₁) Y₁)} {y₂ : M.Tm Γ (M.wkTy (M.sec x₂) Y₂)}
    (hy : y₁.val = y₂.val) : (ς.pair x₁ y₁).val = (ς.pair x₂ y₂).val := by
  subst eX
  rw [M.castExt_rfl, M.wkTy_id] at eY
  subst eY
  cases Tm.ext hx
  rw [Tm.ext hy]

/-- Congruence of non-dependent pairing `pairProd` on `.val`. -/
lemma SigmaStructure.pairProd_val_congr {M : NaturalModel.{w, v, u} C} (ς : M.SigmaStructure)
    {Γ : C} {X₁ X₂ Y₁ Y₂ : M.Ty Γ} (eX : X₁ = X₂) (eY : Y₁ = Y₂)
    {x₁ : M.Tm Γ X₁} {x₂ : M.Tm Γ X₂} (hx : x₁.val = x₂.val)
    {y₁ : M.Tm Γ Y₁} {y₂ : M.Tm Γ Y₂} (hy : y₁.val = y₂.val) :
    (ς.pairProd x₁ y₁).val = (ς.pairProd x₂ y₂).val := by
  subst eX eY
  rw [Tm.ext hx, Tm.ext hy]

/-- Substitution stability of `pairProd` on `.val`. -/
lemma SigmaStructure.pairProd_wk_val {M : NaturalModel.{w, v, u} C} (ς : M.SigmaStructure)
    {Δ Γ : C} (σ : Δ ⟶ Γ) {X Y : M.Ty Γ} (x : M.Tm Γ X) (y : M.Tm Γ Y) :
    uliftYoneda.{w}.map σ ≫ (ς.pairProd x y).val = (ς.pairProd (x.wk σ) (y.wk σ)).val :=
  (ς.pair_wk_val σ x (y.cast (M.wkTy_sec_proj x Y).symm)).trans
    (ς.pair_val_congr rfl (by rw [M.castExt_rfl, M.wkTy_id, M.wkTy_liftSub_proj]) rfl rfl)

end ConnectiveHelpers

section HoTTCore

variable {C : Type u} [Category.{v} C] {M : NaturalModel.{w, v, u} C}

/-- Transport `u : M.Tm Γ (P[sec a])` along `p : a =_A x` in `P : M.Ty (M.ext Γ A)`
(HoTT Book §2.3). -/
def transportFam (ι : M.IdStructure) {Γ : C} {A : M.Ty Γ}
    (P : M.Ty (M.ext Γ A)) {a x : M.Tm Γ A} (p : M.Tm Γ (ι.idTy A a x))
    (u : M.Tm Γ (M.wkTy (M.sec a) P)) : M.Tm Γ (M.wkTy (M.sec x) P) :=
  let P_based : M.Ty (ι.basedCtx a) := M.wkTy (M.proj (M.ext Γ A) (ι.basedFam a)) P
  have hsub (y : M.Tm Γ A) (q : M.Tm Γ (ι.idTy A a y)) :
      M.wkTy (ι.basedSub a y q) P_based = M.wkTy (M.sec y) P :=
    (M.wkTy_comp _ _ P).symm.trans (congrArg (fun τ ↦ M.wkTy τ P) (ι.basedSub_proj a y q))
  (ι.indId a P_based (u.cast (hsub a (ι.refl a)).symm) x p).cast (hsub x p)

/-- Strict computation rule for transport at reflexivity: `transportFam P (refl a) u = u`. -/
@[simp, grind =] lemma transportFam_refl (ι : M.IdStructure) {Γ : C} {A : M.Ty Γ}
    (P : M.Ty (M.ext Γ A)) {a : M.Tm Γ A} (u : M.Tm Γ (M.wkTy (M.sec a) P)) :
    transportFam ι P (ι.refl a) u = u := Tm.ext (by simp [transportFam])

/-- Congruence of `transportFam` on `.val`. -/
lemma transportFam_val_congr (ι : M.IdStructure) {Γ : C} {A₁ A₂ : M.Ty Γ}
    (hA : A₁ = A₂) {P₁ : M.Ty (M.ext Γ A₁)} {P₂ : M.Ty (M.ext Γ A₂)}
    (hP : P₁ = M.wkTy (M.castExt hA) P₂)
    {a₁ x₁ : M.Tm Γ A₁} {a₂ x₂ : M.Tm Γ A₂} (ha : a₁.val = a₂.val) (hx : x₁.val = x₂.val)
    {p₁ : M.Tm Γ (ι.idTy A₁ a₁ x₁)} {p₂ : M.Tm Γ (ι.idTy A₂ a₂ x₂)} (hp : p₁.val = p₂.val)
    {u₁ : M.Tm Γ (M.wkTy (M.sec a₁) P₁)} {u₂ : M.Tm Γ (M.wkTy (M.sec a₂) P₂)}
    (hu : u₁.val = u₂.val) :
    (transportFam ι P₁ p₁ u₁).val = (transportFam ι P₂ p₂ u₂).val := by
  subst hA
  rw [M.castExt_rfl, M.wkTy_id] at hP
  subst hP
  cases Tm.ext ha
  cases Tm.ext hx
  rw [Tm.ext hp, Tm.ext hu]

/-- Substitution stability of `transportFam` on `.val`. -/
lemma transportFam_wk_val (ι : M.IdStructure) {Δ Γ : C} (σ : Δ ⟶ Γ)
    {A : M.Ty Γ} (P : M.Ty (M.ext Γ A)) {a x : M.Tm Γ A} (p : M.Tm Γ (ι.idTy A a x))
    (u : M.Tm Γ (M.wkTy (M.sec a) P)) :
    uliftYoneda.{w}.map σ ≫ (transportFam ι P p u).val =
      (transportFam ι (M.wkTy (M.liftSub σ A) P) ((p.wk σ).cast (ι.idTy_wk σ A a x))
        ((u.wk σ).cast (M.wkTy_sec_liftSub σ a P))).val := by
  dsimp [transportFam]
  rw [ι.indId_wk_val]
  have hcongr : ∀ {P₁ P₂ : M.Ty (ι.basedCtx (a.wk σ))} (_ : P₁ = P₂)
      {d₁ : M.Tm Δ (M.wkTy (ι.basedSub (a.wk σ) (a.wk σ) (ι.refl (a.wk σ))) P₁)}
      {d₂ : M.Tm Δ (M.wkTy (ι.basedSub (a.wk σ) (a.wk σ) (ι.refl (a.wk σ))) P₂)}
      (_ : d₁.val = d₂.val),
      (ι.indId (a.wk σ) P₁ d₁ (x.wk σ) ((p.wk σ).cast (ι.idTy_wk σ A a x))).val =
        (ι.indId (a.wk σ) P₂ d₂ (x.wk σ) ((p.wk σ).cast (ι.idTy_wk σ A a x))).val := by
    rintro _ _ rfl _ _ hd
    rw [Tm.ext hd]
  exact hcongr (M.wkTy_eq_of_comp_eq (ι.liftBasedCtx_proj σ a) P) rfl

/-- Inverse identification `p⁻¹ : b =_A a` of `p : a =_A b` (HoTT Book Lemma 2.1.1). -/
def invPath (ι : M.IdStructure) {Γ : C} {A : M.Ty Γ} {a b : M.Tm Γ A}
    (p : M.Tm Γ (ι.idTy A a b)) : M.Tm Γ (ι.idTy A b a) :=
  let fam : M.Ty (M.ext Γ A) :=
    ι.idTy (M.wkTy (M.proj Γ A) A) (M.var Γ A) (a.wk (M.proj Γ A))
  have hsec (y : M.Tm Γ A) : M.wkTy (M.sec y) fam = ι.idTy A y a :=
    (ι.idTy_wk _ _ _ _).trans
      (ι.idTy_congr (M.wkTy_sec_proj y A) (M.sec_var_val y) (M.wk_sec_proj_val y a.val))
  (transportFam ι fam p ((ι.refl a).cast (hsec a).symm)).cast (hsec b)

/-- Strict computation rule for path inversion at reflexivity: `(refl a)⁻¹ = refl a`. -/
@[simp, grind =] lemma invPath_refl (ι : M.IdStructure) {Γ : C} {A : M.Ty Γ} (a : M.Tm Γ A) :
    invPath ι (ι.refl a) = ι.refl a := Tm.ext (by simp [invPath])

/-- One-sided path concatenation `p · q : a =_A c`, transporting `p : a =_A b` along
`q : b =_A c` in `y ↦ (a =_A y)` so that `p · refl b = p` holds strictly (`=`). -/
def concatPath (ι : M.IdStructure) {Γ : C} {A : M.Ty Γ} {a b c : M.Tm Γ A}
    (p : M.Tm Γ (ι.idTy A a b)) (q : M.Tm Γ (ι.idTy A b c)) : M.Tm Γ (ι.idTy A a c) :=
  (transportFam ι (ι.basedFam a) q (p.cast (ι.basedFam_sec a b).symm)).cast (ι.basedFam_sec a c)

/-- Strict right unit law for one-sided path concatenation: `p · refl b = p`. -/
@[simp, grind =] lemma concatPath_refl_right (ι : M.IdStructure) {Γ : C} {A : M.Ty Γ}
    {a b : M.Tm Γ A} (p : M.Tm Γ (ι.idTy A a b)) : concatPath ι p (ι.refl b) = p :=
  Tm.ext (by simp [concatPath])

/-- Action `ap_f(p) : f a =_B f x` of `f : A → B` on `p : a =_A x` (HoTT Book Lemma 2.2.1). -/
def apMap (π : M.PiStructure) (ι : M.IdStructure) {Γ : C} {A B : M.Ty Γ}
    (f : M.Tm Γ (π.arr A B)) {a x : M.Tm Γ A} (p : M.Tm Γ (ι.idTy A a x)) :
    M.Tm Γ (ι.idTy B (π.appArr f a) (π.appArr f x)) :=
  let fam : M.Ty (M.ext Γ A) :=
    ι.idTy (M.wkTy (M.proj Γ A) B) ((π.appArr f a).wk (M.proj Γ A)) (π.app f)
  have hsec (y : M.Tm Γ A) : M.wkTy (M.sec y) fam = ι.idTy B (π.appArr f a) (π.appArr f y) :=
    (ι.idTy_wk _ _ _ _).trans
      (ι.idTy_congr (M.wkTy_sec_proj y B) (M.wk_sec_proj_val y (π.appArr f a).val) rfl)
  (transportFam ι fam p ((ι.refl (π.appArr f a)).cast (hsec a).symm)).cast (hsec x)

/-- Strict computation rule for `apMap` at reflexivity: `ap_f(refl a) = refl (f a)`. -/
@[simp, grind =] lemma apMap_refl (π : M.PiStructure) (ι : M.IdStructure) {Γ : C} {A B : M.Ty Γ}
    (f : M.Tm Γ (π.arr A B)) (a : M.Tm Γ A) :
    apMap π ι f (ι.refl a) = ι.refl (π.appArr f a) := Tm.ext (by simp [apMap])

private lemma apMap_val_congr (π : M.PiStructure) (ι : M.IdStructure) {Γ : C}
    {A₁ A₂ B₁ B₂ : M.Ty Γ} (hA : A₁ = A₂) (hB : B₁ = B₂)
    {f₁ : M.Tm Γ (π.arr A₁ B₁)} {f₂ : M.Tm Γ (π.arr A₂ B₂)} (hf : f₁.val = f₂.val)
    {a₁ x₁ : M.Tm Γ A₁} {a₂ x₂ : M.Tm Γ A₂} (ha : a₁.val = a₂.val) (hx : x₁.val = x₂.val)
    {p₁ : M.Tm Γ (ι.idTy A₁ a₁ x₁)} {p₂ : M.Tm Γ (ι.idTy A₂ a₂ x₂)} (hp : p₁.val = p₂.val) :
    (apMap π ι f₁ p₁).val = (apMap π ι f₂ p₂).val := by
  subst hA hB
  cases Tm.ext hf
  cases Tm.ext ha
  cases Tm.ext hx
  rw [Tm.ext hp]

/-- Substitution stability of `apMap` on `.val`. -/
lemma apMap_wk_val (π : M.PiStructure) (ι : M.IdStructure) {Δ Γ : C} (σ : Δ ⟶ Γ)
    {A B : M.Ty Γ} (f : M.Tm Γ (π.arr A B)) {a x : M.Tm Γ A} (p : M.Tm Γ (ι.idTy A a x)) :
    uliftYoneda.{w}.map σ ≫ (apMap π ι f p).val =
      (apMap π ι ((f.wk σ).cast (π.arr_wk σ A B)) ((p.wk σ).cast (ι.idTy_wk σ A a x))).val := by
  dsimp only [apMap]
  rw [Tm.cast_val, transportFam_wk_val]
  refine transportFam_val_congr ι rfl ?_ rfl rfl rfl ?_
  · rw [M.castExt_rfl, M.wkTy_id, ι.idTy_wk]
    refine ι.idTy_congr (M.wkTy_liftSub_proj σ A B) ?_
      ((π.app_wk_val σ A (M.wkTy (M.proj Γ A) B) f).trans
        (app_val_congr π (M.wkTy_liftSub_proj σ A B) rfl))
    rw [Tm.wk_val, Tm.wk_val, M.wk_liftSub_proj_val, π.appArr_wk_val]
    rfl
  · rw [Tm.cast_val, Tm.wk_val, Tm.cast_val, ι.refl_wk_val]
    exact ι.toIdFormation.refl_val_congr rfl (π.appArr_wk_val σ f a)

/-- Internal function `ap_f : (x =_A y) → (f x =_B f y)`. -/
def apFunc (π : M.PiStructure) (ι : M.IdStructure) {Γ : C} {A B : M.Ty Γ}
    (f : M.Tm Γ (π.arr A B)) (x y : M.Tm Γ A) :
    M.Tm Γ (π.arr (ι.idTy A x y) (ι.idTy B (π.appArr f x) (π.appArr f y))) :=
  let I := ι.idTy A x y
  let pI := M.proj Γ I
  π.lamArr I ((apMap π ι ((f.wk pI).cast (π.arr_wk pI A B))
    ((M.var Γ I).cast (ι.idTy_wk pI A x y))).cast
      ((ι.idTy_congr rfl (π.appArr_wk_val pI f x).symm (π.appArr_wk_val pI f y).symm).trans
        (ι.idTy_wk pI B _ _).symm))

private lemma apFunc_val_congr (π : M.PiStructure) (ι : M.IdStructure) {Γ : C}
    {A₁ A₂ B₁ B₂ : M.Ty Γ} (hA : A₁ = A₂) (hB : B₁ = B₂)
    {f₁ : M.Tm Γ (π.arr A₁ B₁)} {f₂ : M.Tm Γ (π.arr A₂ B₂)} (hf : f₁.val = f₂.val)
    {x₁ y₁ : M.Tm Γ A₁} {x₂ y₂ : M.Tm Γ A₂} (hx : x₁.val = x₂.val) (hy : y₁.val = y₂.val) :
    (apFunc π ι f₁ x₁ y₁).val = (apFunc π ι f₂ x₂ y₂).val := by
  subst hA hB
  cases Tm.ext hf
  rw [Tm.ext hx, Tm.ext hy]

/-- Substitution stability of `apFunc` on `.val`. -/
lemma apFunc_wk_val (π : M.PiStructure) (ι : M.IdStructure) {Δ Γ : C} (σ : Δ ⟶ Γ)
    {A B : M.Ty Γ} (f : M.Tm Γ (π.arr A B)) (x y : M.Tm Γ A) :
    uliftYoneda.{w}.map σ ≫ (apFunc π ι f x y).val =
      (apFunc π ι ((f.wk σ).cast (π.arr_wk σ A B)) (x.wk σ) (y.wk σ)).val := by
  change uliftYoneda.{w}.map σ ≫ (π.lam _).val = (π.lam _).val
  rw [π.lam_wk_val]
  have hI := ι.idTy_wk σ A x y
  refine π.lam_val_congr hI
    ((M.wkTy_liftSub_proj_eq_castExt σ hI _).trans (congrArg (M.wkTy (M.castExt hI))
      (congrArg (M.wkTy (M.proj _ _)) ((ι.idTy_wk σ B _ _).trans
        (ι.idTy_congr rfl (π.appArr_wk_val σ f x) (π.appArr_wk_val σ f y)))))) ?_
  rw [Tm.wk_val, Tm.cast_val, apMap_wk_val, Tm.cast_val]
  refine (apMap_val_congr π ι (M.wkTy_liftSub_proj_eq_castExt σ hI A)
    (M.wkTy_liftSub_proj_eq_castExt σ hI B) ?_ ?_ ?_ ?_).trans
      (apMap_wk_val π ι (M.castExt hI) _ _).symm
  · simp only [Tm.cast_val, Tm.wk_val, M.wk_liftSub_proj_val, M.wk_castExt_proj_val]
  · simp only [Tm.wk_val, M.wk_liftSub_proj_val, M.wk_castExt_proj_val]
  · simp only [Tm.wk_val, M.wk_liftSub_proj_val, M.wk_castExt_proj_val]
  · simp only [Tm.cast_val, Tm.wk_val, M.liftSub_var_val, M.castExt_var_val]

/-- Dependent action on paths `apd_f(p) : transport P p (f a) =_{P(x)} f x` for
`f : M.Tm Γ (π.pi A P)` and `p : a =_A x` (HoTT Book Lemma 2.3.4). -/
def apdMap (π : M.PiStructure) (ι : M.IdStructure) {Γ : C} {A : M.Ty Γ}
    {P : M.Ty (M.ext Γ A)} (f : M.Tm Γ (π.pi A P)) {a x : M.Tm Γ A}
    (p : M.Tm Γ (ι.idTy A a x)) :
    M.Tm Γ (ι.idTy (M.wkTy (M.sec x) P) (transportFam ι P p (π.eval f a)) (π.eval f x)) :=
  let p₁ : ι.basedCtx a ⟶ M.ext Γ A := M.proj (M.ext Γ A) (ι.basedFam a)
  let σ : ι.basedCtx a ⟶ Γ := p₁ ≫ M.proj Γ A
  let x' : M.Tm (ι.basedCtx a) (M.wkTy σ A) :=
    ((M.var Γ A).wk p₁).cast (M.wkTy_comp p₁ (M.proj Γ A) A).symm
  have hp' : M.wkTy p₁ (ι.basedFam a) = ι.idTy (M.wkTy σ A) (a.wk σ) x' := by
    change M.wkTy p₁ (ι.idTy (M.wkTy (M.proj Γ A) A) (a.wk (M.proj Γ A)) (M.var Γ A)) = _
    rw [ι.idTy_wk]
    exact ι.idTy_congr (M.wkTy_comp p₁ (M.proj Γ A) A).symm
      (by simp only [Tm.wk_val, σ, Functor.map_comp, Category.assoc]) rfl
  let p' := (M.var (M.ext Γ A) (ι.basedFam a)).cast hp'
  let P' := M.wkTy (M.liftSub σ A) P
  let fa' := ((π.eval f a).wk σ).cast (M.wkTy_sec_liftSub σ a P)
  have hfx : M.wkTy p₁ P = M.wkTy (M.sec x') P' := by
    have hfx_mor : p₁ = M.sec x' ≫ M.liftSub σ A := M.ext_hom
      (by rw [Category.assoc, M.liftSub_proj, ← Category.assoc, M.sec_proj, Category.id_comp])
      (by
        rw [Functor.map_comp, Category.assoc, M.liftSub_var_val, M.sec_var_val]
        rfl)
    rw [hfx_mor, M.wkTy_comp]
  let Q := ι.idTy (M.wkTy (M.sec x') P') (transportFam ι P' p' fa') (((π.app f).wk p₁).cast hfx)
  have hsub : ∀ (y : M.Tm Γ A) (q : M.Tm Γ (ι.idTy A a y)),
      M.wkTy (ι.basedSub a y q) Q =
        ι.idTy (M.wkTy (M.sec y) P) (transportFam ι P q (π.eval f a)) (π.eval f y) := by
    intro y q
    dsimp [Q]
    rw [ι.idTy_wk]
    have hb_σ : ι.basedSub a y q ≫ σ = 𝟙 Γ := by rw [ι.basedSub_proj_assoc, M.sec_proj]
    have hwkId : ∀ {F : Cᵒᵖ ⥤ Type (max w v)} (t : uliftYoneda.{w}.obj Γ ⟶ F),
        uliftYoneda.{w}.map (ι.basedSub a y q) ≫ uliftYoneda.{w}.map σ ≫ t = t := fun t ↦ by
      rw [← Category.assoc, ← Functor.map_comp, hb_σ, CategoryTheory.Functor.map_id,
        Category.id_comp]
    refine ι.idTy_congr (by rw [← hfx, ← M.wkTy_comp, ι.basedSub_proj]) ?_
      (by
        change uliftYoneda.{w}.map (ι.basedSub a y q) ≫ uliftYoneda.{w}.map p₁ ≫ (π.app f).val =
          uliftYoneda.{w}.map (M.sec y) ≫ (π.app f).val
        rw [← Category.assoc, ← Functor.map_comp, ι.basedSub_proj])
    rw [Tm.wk_val, transportFam_wk_val]
    have hA : M.wkTy (ι.basedSub a y q) (M.wkTy σ A) = A := by rw [← M.wkTy_comp, hb_σ, M.wkTy_id]
    have hP_mor : M.liftSub (ι.basedSub a y q) (M.wkTy σ A) ≫ M.liftSub σ A = M.castExt hA :=
      M.ext_hom
        (by rw [Category.assoc, M.liftSub_proj, M.liftSub_proj_assoc, hb_σ, Category.comp_id,
          M.castExt_proj])
        (by rw [Functor.map_comp, Category.assoc, M.liftSub_var_val, M.liftSub_var_val,
          M.castExt_var_val])
    exact transportFam_val_congr ι hA
      ((M.wkTy_comp _ _ P).symm.trans (congrArg (fun τ ↦ M.wkTy τ P) hP_mor)) (hwkId a.val)
      (by simp only [x', p₁, Tm.wk_val, Tm.cast_val, ← Category.assoc, ← Functor.map_comp,
        ι.basedSub_proj, M.sec_var_val])
      (by simp only [p', Tm.cast_val, Tm.wk_val, ι.basedSub_var_val]) (hwkId (π.eval f a).val)
  (ι.indId a Q ((ι.refl (π.eval f a)).cast
    (Eq.symm (by rw [hsub a (ι.refl a), transportFam_refl]))) x p).cast (hsub x p)

/-- Strict computation rule for `apdMap` at reflexivity. -/
@[simp, grind =] lemma apdMap_refl (π : M.PiStructure) (ι : M.IdStructure) {Γ : C} {A : M.Ty Γ}
    {P : M.Ty (M.ext Γ A)} (f : M.Tm Γ (π.pi A P)) (a : M.Tm Γ A) :
    apdMap π ι f (ι.refl a) = (ι.refl (π.eval f a)).cast
      (congrArg (fun u ↦ ι.idTy (M.wkTy (M.sec a) P) u (π.eval f a))
        (transportFam_refl ι P (π.eval f a)).symm) :=
  Tm.ext (by simp [apdMap])

/-- Homotopy type `(f ~ g) := Π (x : A), f(x) =_{B(x)} g(x)` (HoTT Book Def. 2.4.1). -/
@[expose] def htpyPi (π : M.PiStructure) (ι : M.IdStructure) {Γ : C}
    {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)} (f g : M.Tm Γ (π.pi A B)) : M.Ty Γ :=
  π.pi A (ι.idTy B (π.app f) (π.app g))

/-- Non-dependent homotopy type `(f ~ g) := Π (x : A), f(x) =_B g(x)`. -/
abbrev htpyArr (π : M.PiStructure) (ι : M.IdStructure) {Γ : C}
    {A B : M.Ty Γ} (f g : M.Tm Γ (π.arr A B)) : M.Ty Γ :=
  htpyPi π ι f g

/-- Reflexivity homotopy `reflHtpy f : f ~ f`. -/
def reflHtpy (π : M.PiStructure) (ι : M.IdStructure) {Γ : C}
    {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)} (f : M.Tm Γ (π.pi A B)) : M.Tm Γ (htpyPi π ι f f) :=
  π.lam (ι.refl (π.app f))

/-- Uncurrying `reflHtpy π ι f` yields `ι.refl (π.app f)`. -/
@[simp, grind =] lemma app_reflHtpy (π : M.PiStructure) (ι : M.IdStructure) {Γ : C}
    {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)} (f : M.Tm Γ (π.pi A B)) :
    π.app (reflHtpy π ι f) = ι.refl (π.app f) := by exact π.app_lam _

/-- Congruence of `htpyPi` across `castExt`-related domains, codomains, and function values. -/
lemma htpyPi_congr (π : M.PiStructure) (ι : M.IdStructure) {Γ : C}
    {A₁ A₂ : M.Ty Γ} (hA : A₁ = A₂)
    {B₁ : M.Ty (M.ext Γ A₁)} {B₂ : M.Ty (M.ext Γ A₂)} (hB : B₁ = M.wkTy (M.castExt hA) B₂)
    {f₁ g₁ : M.Tm Γ (π.pi A₁ B₁)} {f₂ g₂ : M.Tm Γ (π.pi A₂ B₂)}
    (hf : f₁.val = f₂.val) (hg : g₁.val = g₂.val) : htpyPi π ι f₁ g₁ = htpyPi π ι f₂ g₂ := by
  subst hA
  rw [M.castExt_rfl, M.wkTy_id] at hB
  subst hB
  rw [Tm.ext hf, Tm.ext hg]

/-- Substitution stability of dependent homotopy types `htpyPi`. -/
lemma htpyPi_wk (π : M.PiStructure) (ι : M.IdStructure) {Δ Γ : C} (σ : Δ ⟶ Γ)
    {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)} (f g : M.Tm Γ (π.pi A B)) :
    M.wkTy σ (htpyPi π ι f g) =
      htpyPi π ι ((f.wk σ).cast (π.pi_wk σ A B)) ((g.wk σ).cast (π.pi_wk σ A B)) := by
  rw [htpyPi, htpyPi, π.pi_wk, ι.idTy_wk]
  exact congrArg (π.pi _) (ι.idTy_congr rfl (π.app_wk_val σ A B f) (π.app_wk_val σ A B g))

/-- Congruence of `htpyArr`. -/
lemma htpyArr_congr (π : M.PiStructure) (ι : M.IdStructure) {Γ : C}
    {A₁ A₂ B₁ B₂ : M.Ty Γ} (hA : A₁ = A₂) (hB : B₁ = B₂)
    {f₁ g₁ : M.Tm Γ (π.arr A₁ B₁)} {f₂ g₂ : M.Tm Γ (π.arr A₂ B₂)}
    (hf : f₁.val = f₂.val) (hg : g₁.val = g₂.val) : htpyArr π ι f₁ g₁ = htpyArr π ι f₂ g₂ := by
  subst hA hB
  rw [Tm.ext hf, Tm.ext hg]

/-- Substitution stability of `htpyArr`. -/
lemma htpyArr_wk (π : M.PiStructure) (ι : M.IdStructure) {Δ Γ : C} (σ : Δ ⟶ Γ)
    {A B : M.Ty Γ} (f g : M.Tm Γ (π.arr A B)) :
    M.wkTy σ (htpyArr π ι f g) =
      htpyArr π ι ((f.wk σ).cast (π.arr_wk σ A B)) ((g.wk σ).cast (π.arr_wk σ A B)) :=
  (htpyPi_wk π ι σ f g).trans (htpyPi_congr π ι rfl
    (by rw [M.castExt_rfl, M.wkTy_id, M.wkTy_liftSub_proj]) rfl rfl)

/-- Precomposition function `(- ∘ f) : (B → X) → (A → X)`. -/
def precompArr (π : M.PiStructure) {Γ : C} {A B : M.Ty Γ}
    (f : M.Tm Γ (π.arr A B)) (X : M.Ty Γ) : M.Tm Γ (π.arr (π.arr B X) (π.arr A X)) :=
  let pBX := M.proj Γ (π.arr B X)
  π.lamArr (π.arr B X) ((π.compFunc ((M.var Γ (π.arr B X)).cast (π.arr_wk pBX B X))
    ((f.wk pBX).cast (π.arr_wk pBX A B))).cast (π.arr_wk pBX A X).symm)

/-- Applying `precompArr f X` to `g` yields `g ∘ f`. -/
@[simp, grind =] lemma appArr_precompArr (π : M.PiStructure) {Γ : C} {A B : M.Ty Γ}
    (f : M.Tm Γ (π.arr A B)) (X : M.Ty Γ) (g : M.Tm Γ (π.arr B X)) :
    π.appArr (precompArr π f X) g = π.compFunc g f := Tm.ext <| by
  rw [precompArr, π.appArr_lamArr, Tm.cast_val, Tm.wk_val, Tm.cast_val, π.compFunc_wk_val]
  exact π.compFunc_val_congr (M.wkTy_sec_proj g A) (M.wkTy_sec_proj g B) (M.wkTy_sec_proj g X)
    (by simp only [Tm.cast_val, Tm.wk_val, M.sec_var_val])
    (by simp only [Tm.cast_val, Tm.wk_val, M.wk_sec_proj_val])

/-- Substitution stability of precomposition `precompArr` on `.val`. -/
lemma precompArr_wk_val (π : M.PiStructure) {Δ Γ : C} (σ : Δ ⟶ Γ)
    {A B : M.Ty Γ} (f : M.Tm Γ (π.arr A B)) (X : M.Ty Γ) :
    uliftYoneda.{w}.map σ ≫ (precompArr π f X).val =
      (precompArr π ((f.wk σ).cast (π.arr_wk σ A B)) (M.wkTy σ X)).val := by
  change uliftYoneda.{w}.map σ ≫ (π.lam _).val = (π.lam _).val
  rw [π.lam_wk_val]
  have hBX := π.arr_wk σ B X
  refine π.lam_val_congr hBX ((M.wkTy_liftSub_proj_eq_castExt σ hBX _).trans
    (congrArg (M.wkTy (M.castExt hBX)) (congrArg (M.wkTy (M.proj _ _)) (π.arr_wk σ A X)))) ?_
  rw [Tm.wk_val, Tm.cast_val, π.compFunc_wk_val, Tm.cast_val, π.compFunc_wk_val]
  exact π.compFunc_val_congr (M.wkTy_liftSub_proj_eq_castExt σ hBX A)
    (M.wkTy_liftSub_proj_eq_castExt σ hBX B) (M.wkTy_liftSub_proj_eq_castExt σ hBX X)
    (by simp only [Tm.cast_val, Tm.wk_val, M.liftSub_var_val, M.castExt_var_val])
    (by simp only [Tm.cast_val, Tm.wk_val, M.wk_liftSub_proj_val, M.wk_castExt_proj_val])

/-- Postcomposition function `(f ∘ -) : (X → A) → (X → B)`. -/
def postcompArr (π : M.PiStructure) {Γ : C} {A B : M.Ty Γ}
    (X : M.Ty Γ) (f : M.Tm Γ (π.arr A B)) : M.Tm Γ (π.arr (π.arr X A) (π.arr X B)) :=
  let pXA := M.proj Γ (π.arr X A)
  π.lamArr (π.arr X A) ((π.compFunc ((f.wk pXA).cast (π.arr_wk pXA A B))
    ((M.var Γ (π.arr X A)).cast (π.arr_wk pXA X A))).cast (π.arr_wk pXA X B).symm)

/-- Applying `postcompArr X f` to `g` yields `f ∘ g`. -/
@[simp, grind =] lemma appArr_postcompArr (π : M.PiStructure) {Γ : C} {A B : M.Ty Γ}
    (X : M.Ty Γ) (f : M.Tm Γ (π.arr A B)) (g : M.Tm Γ (π.arr X A)) :
    π.appArr (postcompArr π X f) g = π.compFunc f g := Tm.ext <| by
  rw [postcompArr, π.appArr_lamArr, Tm.cast_val, Tm.wk_val, Tm.cast_val, π.compFunc_wk_val]
  exact π.compFunc_val_congr (M.wkTy_sec_proj g X) (M.wkTy_sec_proj g A) (M.wkTy_sec_proj g B)
    (by simp only [Tm.cast_val, Tm.wk_val, M.wk_sec_proj_val])
    (by simp only [Tm.cast_val, Tm.wk_val, M.sec_var_val])

/-- Type of sections `sec(f) := Σ (g : B → A), (f ∘ g) ~ id_B` of `f : A → B`
(Rijke 2025, §9.2, Def. 9.2.1). -/
@[expose] def secTy (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Γ : C} {A B : M.Ty Γ} (f : M.Tm Γ (π.arr A B)) : M.Ty Γ :=
  let pBA := M.proj Γ (π.arr B A)
  ς.sigma (π.arr B A) (htpyArr π ι (π.compFunc ((f.wk pBA).cast (π.arr_wk pBA A B))
    ((M.var Γ (π.arr B A)).cast (π.arr_wk pBA B A))) (π.idFunc (M.wkTy pBA B)))

/-- Type of retractions `retr(f) := Σ (h : B → A), (h ∘ f) ~ id_A` of `f : A → B`
(Rijke 2025, §9.2, Def. 9.2.1). -/
@[expose] def retrTy (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Γ : C} {A B : M.Ty Γ} (f : M.Tm Γ (π.arr A B)) : M.Ty Γ :=
  let pBA := M.proj Γ (π.arr B A)
  ς.sigma (π.arr B A) (htpyArr π ι (π.compFunc ((M.var Γ (π.arr B A)).cast (π.arr_wk pBA B A))
    ((f.wk pBA).cast (π.arr_wk pBA A B))) (π.idFunc (M.wkTy pBA A)))

/-- Joyal's bi-invertibility equivalence predicate `isEquiv(f) := sec(f) × retr(f)` on `f : A → B`
in the HoTT Book eq. (2.4.10) and Rijke (2025, §9.2, Def. 9.2.1) (`RInv × LInv`) factor order
(HoTT Book §4.3 Def. 4.3.1 and Kapulkin–Lumsdaine 2021 Def. 3.1.1 use `LInv × RInv`). -/
@[expose] def isEquivTy (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Γ : C} {A B : M.Ty Γ} (f : M.Tm Γ (π.arr A B)) : M.Ty Γ :=
  ς.prod (secTy π ς ι f) (retrTy π ς ι f)

/-- Type of equivalences `(A ≃ B) := Σ (f : A → B), isEquiv(f)` in context `Γ`. -/
@[expose] def equivTy (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Γ : C} (A B : M.Ty Γ) : M.Ty Γ :=
  let pAB := M.proj Γ (π.arr A B)
  ς.sigma (π.arr A B) (isEquivTy π ς ι ((M.var Γ (π.arr A B)).cast (π.arr_wk pAB A B)))

/-- Congruence of `isEquivTy` across equal domains, codomains, and function values. -/
lemma isEquivTy_congr (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Γ : C} {A₁ A₂ B₁ B₂ : M.Ty Γ} (hA : A₁ = A₂) (hB : B₁ = B₂)
    {f₁ : M.Tm Γ (π.arr A₁ B₁)} {f₂ : M.Tm Γ (π.arr A₂ B₂)} (hf : f₁.val = f₂.val) :
    isEquivTy π ς ι f₁ = isEquivTy π ς ι f₂ := by
  subst hA hB
  rw [Tm.ext hf]

private lemma htpy_comp_id_wk (π : M.PiStructure) (ι : M.IdStructure) {Δ Γ : C} (σ : Δ ⟶ Γ)
    {X Y W : M.Ty Γ} {W' : M.Ty Δ} (hW : M.wkTy σ W = W')
    {g₁ : M.Tm (M.ext Γ W) (π.arr (M.wkTy (M.proj Γ W) Y) (M.wkTy (M.proj Γ W) X))}
    {f₁ : M.Tm (M.ext Γ W) (π.arr (M.wkTy (M.proj Γ W) X) (M.wkTy (M.proj Γ W) Y))}
    {g₂ : M.Tm (M.ext Δ W') (π.arr (M.wkTy (M.proj Δ W') (M.wkTy σ Y))
      (M.wkTy (M.proj Δ W') (M.wkTy σ X)))}
    {f₂ : M.Tm (M.ext Δ W') (π.arr (M.wkTy (M.proj Δ W') (M.wkTy σ X))
      (M.wkTy (M.proj Δ W') (M.wkTy σ Y)))}
    (hg : uliftYoneda.{w}.map (M.liftSub σ W) ≫ g₁.val =
      uliftYoneda.{w}.map (M.castExt hW) ≫ g₂.val)
    (hf : uliftYoneda.{w}.map (M.liftSub σ W) ≫ f₁.val =
      uliftYoneda.{w}.map (M.castExt hW) ≫ f₂.val) :
    M.wkTy (M.liftSub σ W) (htpyArr π ι (π.compFunc g₁ f₁) (π.idFunc (M.wkTy (M.proj Γ W) X))) =
      M.wkTy (M.castExt hW)
        (htpyArr π ι (π.compFunc g₂ f₂) (π.idFunc (M.wkTy (M.proj Δ W') (M.wkTy σ X)))) := by
  rw [htpyArr_wk, htpyArr_wk]
  have hX := M.wkTy_liftSub_proj_eq_castExt σ hW X
  have hY := M.wkTy_liftSub_proj_eq_castExt σ hW Y
  refine htpyArr_congr π ι hX hX ?_ ?_
  · rw [Tm.cast_val, Tm.wk_val, π.compFunc_wk_val, Tm.cast_val, Tm.wk_val, π.compFunc_wk_val]
    exact π.compFunc_val_congr hX hY hX hg hf
  · rw [Tm.cast_val, Tm.wk_val, π.idFunc_wk_val, Tm.cast_val, Tm.wk_val, π.idFunc_wk_val]
    exact π.idFunc_val_congr hX

/-- Substitution stability of `secTy`. -/
lemma secTy_wk (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Δ Γ : C} (σ : Δ ⟶ Γ) {A B : M.Ty Γ} (f : M.Tm Γ (π.arr A B)) :
    M.wkTy σ (secTy π ς ι f) = secTy π ς ι ((f.wk σ).cast (π.arr_wk σ A B)) := by
  rw [secTy, secTy, ς.sigma_wk]
  exact ς.sigma_congr (π.arr_wk σ B A) (htpy_comp_id_wk π ι σ (π.arr_wk σ B A)
    (by simp only [Tm.cast_val, Tm.wk_val, M.wk_liftSub_proj_val, M.wk_castExt_proj_val])
    (by simp only [Tm.cast_val, M.liftSub_var_val, M.castExt_var_val]))

/-- Substitution stability of `retrTy`. -/
lemma retrTy_wk (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Δ Γ : C} (σ : Δ ⟶ Γ) {A B : M.Ty Γ} (f : M.Tm Γ (π.arr A B)) :
    M.wkTy σ (retrTy π ς ι f) = retrTy π ς ι ((f.wk σ).cast (π.arr_wk σ A B)) := by
  rw [retrTy, retrTy, ς.sigma_wk]
  exact ς.sigma_congr (π.arr_wk σ B A) (htpy_comp_id_wk π ι σ (π.arr_wk σ B A)
    (by simp only [Tm.cast_val, M.liftSub_var_val, M.castExt_var_val])
    (by simp only [Tm.cast_val, Tm.wk_val, M.wk_liftSub_proj_val, M.wk_castExt_proj_val]))

/-- Substitution stability of `isEquivTy`. -/
lemma isEquivTy_wk (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Δ Γ : C} (σ : Δ ⟶ Γ) {A B : M.Ty Γ} (f : M.Tm Γ (π.arr A B)) :
    M.wkTy σ (isEquivTy π ς ι f) = isEquivTy π ς ι ((f.wk σ).cast (π.arr_wk σ A B)) := by
  rw [isEquivTy, isEquivTy, ς.prod_wk, secTy_wk, retrTy_wk]

/-- Substitution stability of `equivTy`. -/
lemma equivTy_wk (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Δ Γ : C} (σ : Δ ⟶ Γ) (A B : M.Ty Γ) :
    M.wkTy σ (equivTy π ς ι A B) = equivTy π ς ι (M.wkTy σ A) (M.wkTy σ B) := by
  rw [equivTy, equivTy, ς.sigma_wk]
  refine ς.sigma_congr (π.arr_wk σ A B) ?_
  rw [isEquivTy_wk, isEquivTy_wk]
  exact isEquivTy_congr π ς ι (M.wkTy_liftSub_proj_eq_castExt σ (π.arr_wk σ A B) A)
    (M.wkTy_liftSub_proj_eq_castExt σ (π.arr_wk σ A B) B)
    (by simp only [Tm.cast_val, Tm.wk_val, M.liftSub_var_val, M.castExt_var_val])

private lemma idIsEquiv_sec_htpy (π : M.PiStructure) (ι : M.IdStructure) {Γ : C} (A : M.Ty Γ) :
    M.wkTy (M.sec (π.idFunc A))
      (htpyArr π ι ((M.var Γ (π.arr A A)).cast (π.arr_wk (M.proj Γ (π.arr A A)) A A))
        (π.idFunc (M.wkTy (M.proj Γ (π.arr A A)) A))) =
      htpyArr π ι (π.idFunc A) (π.idFunc A) := by
  rw [htpyArr_wk]
  refine htpyArr_congr π ι (M.wkTy_sec_proj (π.idFunc A) A) (M.wkTy_sec_proj (π.idFunc A) A) ?_ ?_
  · rw [Tm.cast_val, Tm.wk_val, Tm.cast_val, M.sec_var_val]
  · rw [Tm.cast_val, Tm.wk_val, π.idFunc_wk_val]
    exact π.idFunc_val_congr (M.wkTy_sec_proj (π.idFunc A) A)

/-- Canonical witness that `π.idFunc A` is an equivalence (`isEquiv(id_A)`). -/
def idIsEquiv (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure) {Γ : C}
    (A : M.Ty Γ) : M.Tm Γ (isEquivTy π ς ι (π.idFunc A)) :=
  ς.pairProd
    (ς.pair (π.idFunc A) ((reflHtpy π ι (π.idFunc A)).cast
      (Eq.symm (by rw [π.idFunc_wk, π.compFunc_idFunc_left, idIsEquiv_sec_htpy]))))
    (ς.pair (π.idFunc A) ((reflHtpy π ι (π.idFunc A)).cast
      (Eq.symm (by rw [π.idFunc_wk, π.compFunc_idFunc_right, idIsEquiv_sec_htpy]))))

/-- Canonical identity equivalence `idEquiv A : M.Tm Γ (equivTy π ς ι A A)`. -/
@[expose] def idEquiv (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Γ : C} (A : M.Ty Γ) : M.Tm Γ (equivTy π ς ι A A) :=
  ς.pair (π.idFunc A) ((idIsEquiv π ς ι A).cast ((isEquivTy_wk π ς ι _ _).trans
    (isEquivTy_congr π ς ι (M.wkTy_sec_proj _ A) (M.wkTy_sec_proj _ A)
      (by rw [Tm.cast_val, Tm.wk_val, Tm.cast_val, M.sec_var_val]))).symm)

/-- Substitution stability of `reflHtpy` on `.val`. -/
lemma reflHtpy_wk_val (π : M.PiStructure) (ι : M.IdStructure) {Δ Γ : C}
    (σ : Δ ⟶ Γ) {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)} (f : M.Tm Γ (π.pi A B)) :
    uliftYoneda.{w}.map σ ≫ (reflHtpy π ι f).val =
      (reflHtpy π ι ((f.wk σ).cast (π.pi_wk σ A B))).val := by
  rw [reflHtpy, reflHtpy, π.lam_wk_val]
  refine π.lam_val_congr rfl ?_ ?_
  · rw [M.castExt_rfl, M.wkTy_id, ι.idTy_wk]
    exact ι.idTy_congr rfl (π.app_wk_val σ A B f) (π.app_wk_val σ A B f)
  · rw [M.castExt_rfl, CategoryTheory.Functor.map_id, Category.id_comp, Tm.wk_val, ι.refl_wk_val]
    exact ι.toIdFormation.refl_val_congr rfl (π.app_wk_val σ A B f)

private lemma idIsEquiv_pair_wk_val (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Δ Γ : C} (σ : Δ ⟶ Γ) (A : M.Ty Γ) {B₁ : M.Ty (M.ext Γ (π.arr A A))}
    {B₂ : M.Ty (M.ext Δ (π.arr (M.wkTy σ A) (M.wkTy σ A)))}
    {b₁ : M.Tm Γ (M.wkTy (M.sec (π.idFunc A)) B₁)}
    {b₂ : M.Tm Δ (M.wkTy (M.sec (π.idFunc (M.wkTy σ A))) B₂)}
    (hB : M.wkTy (M.liftSub σ (π.arr A A)) B₁ = M.wkTy (M.castExt (π.arr_wk σ A A)) B₂)
    (hb₁ : b₁.val = (reflHtpy π ι (π.idFunc A)).val)
    (hb₂ : b₂.val = (reflHtpy π ι (π.idFunc (M.wkTy σ A))).val) :
    uliftYoneda.{w}.map σ ≫ (ς.pair (π.idFunc A) b₁).val =
      (ς.pair (π.idFunc (M.wkTy σ A)) b₂).val := by
  refine (ς.pair_wk_val σ _ _).trans (ς.pair_val_congr (π.arr_wk σ A A) hB (π.idFunc_wk_val σ A) ?_)
  rw [Tm.cast_val, Tm.wk_val, hb₁, hb₂, reflHtpy_wk_val]
  exact (show ∀ {C₁ C₂ : M.Ty (M.ext Δ (M.wkTy σ A))} (_ : C₁ = C₂)
      {g₁ : M.Tm Δ (π.pi (M.wkTy σ A) C₁)} {g₂ : M.Tm Δ (π.pi (M.wkTy σ A) C₂)}
      (_ : g₁.val = g₂.val), (reflHtpy π ι g₁).val = (reflHtpy π ι g₂).val by
    rintro _ _ rfl _ _ eg
    rw [Tm.ext eg]) (M.wkTy_liftSub_proj σ A A) (π.idFunc_wk_val σ A)

/-- Substitution stability of `idIsEquiv` on `.val`. -/
lemma idIsEquiv_wk_val (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Δ Γ : C} (σ : Δ ⟶ Γ) (A : M.Ty Γ) :
    uliftYoneda.{w}.map σ ≫ (idIsEquiv π ς ι A).val = (idIsEquiv π ς ι (M.wkTy σ A)).val := by
  unfold idIsEquiv
  have hId := (by
    simp only [Tm.cast_val, Tm.wk_val, π.idFunc_wk_val]
    exact π.idFunc_val_congr (M.wkTy_liftSub_proj_eq_castExt σ (π.arr_wk σ A A) A) :
    uliftYoneda.{w}.map (M.liftSub σ (π.arr A A)) ≫
      (((π.idFunc A).wk (M.proj Γ (π.arr A A))).cast (π.arr_wk _ A A)).val =
    uliftYoneda.{w}.map (M.castExt (π.arr_wk σ A A)) ≫
      (((π.idFunc (M.wkTy σ A)).wk (M.proj Δ (π.arr (M.wkTy σ A) (M.wkTy σ A)))).cast
        (π.arr_wk _ _ _)).val)
  have hVar : uliftYoneda.{w}.map (M.liftSub σ (π.arr A A)) ≫
      ((M.var Γ (π.arr A A)).cast (π.arr_wk _ A A)).val =
      uliftYoneda.{w}.map (M.castExt (π.arr_wk σ A A)) ≫
      ((M.var Δ (π.arr (M.wkTy σ A) (M.wkTy σ A))).cast (π.arr_wk _ _ _)).val := by
    simp only [Tm.cast_val, M.liftSub_var_val, M.castExt_var_val]
  exact (ς.pairProd_wk_val σ _ _).trans (ς.pairProd_val_congr
    ((secTy_wk π ς ι σ (π.idFunc A)).trans (by rw [π.idFunc_wk]))
    ((retrTy_wk π ς ι σ (π.idFunc A)).trans (by rw [π.idFunc_wk]))
    (idIsEquiv_pair_wk_val π ς ι σ A (htpy_comp_id_wk π ι σ (π.arr_wk σ A A) hId hVar) rfl rfl)
    (idIsEquiv_pair_wk_val π ς ι σ A (htpy_comp_id_wk π ι σ (π.arr_wk σ A A) hVar hId) rfl rfl))

/-- Substitution stability of `idEquiv` on `.val`. -/
lemma idEquiv_wk_val (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Δ Γ : C} (σ : Δ ⟶ Γ) (A : M.Ty Γ) :
    uliftYoneda.{w}.map σ ≫ (idEquiv π ς ι A).val = (idEquiv π ς ι (M.wkTy σ A)).val := by
  rw [idEquiv, idEquiv, ς.pair_wk_val]
  refine ς.pair_val_congr (π.arr_wk σ A A) ?_ (π.idFunc_wk_val σ A)
    (by simp only [Tm.cast_val, Tm.wk_val, idIsEquiv_wk_val])
  rw [isEquivTy_wk, isEquivTy_wk]
  have hA := M.wkTy_liftSub_proj_eq_castExt σ (π.arr_wk σ A A) A
  exact isEquivTy_congr π ς ι hA hA
    (by simp only [Tm.cast_val, Tm.wk_val, M.liftSub_var_val, M.castExt_var_val])

private abbrev diagId (ι : M.IdStructure) {Γ : C} (A : M.Ty Γ) :
    M.Ty (M.ext (M.ext Γ A) (M.wkTy (M.proj Γ A) A)) :=
  let pA := M.proj Γ A
  let pAA := M.proj (M.ext Γ A) (M.wkTy pA A)
  ι.idTy (M.wkTy pAA (M.wkTy pA A)) ((M.var Γ A).wk pAA) (M.var (M.ext Γ A) (M.wkTy pA A))

/-- Internal contractibility type `isContr(A) := Σ (a : A), Π (x : A), a =_A x`
(HoTT Book Def. 3.11.1; Rijke 2025, Ch. 10). -/
@[expose] def isContrTy (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Γ : C} (A : M.Ty Γ) : M.Ty Γ :=
  ς.sigma A (π.pi (M.wkTy (M.proj Γ A) A)
    (ι.idTy (M.wkTy (M.proj (M.ext Γ A) (M.wkTy (M.proj Γ A) A)) (M.wkTy (M.proj Γ A) A))
      ((M.var Γ A).wk (M.proj (M.ext Γ A) (M.wkTy (M.proj Γ A) A)))
      (M.var (M.ext Γ A) (M.wkTy (M.proj Γ A) A))))

/-- Homotopy fiber `fib_f(b) := Σ (a : A), f(a) =_B b` of `f : A → B` over `b : B`
(HoTT Book Def. 4.2.4; Rijke 2025, Ch. 10). -/
@[expose] def fiberTy (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Γ : C} {A B : M.Ty Γ} (f : M.Tm Γ (π.arr A B)) (b : M.Tm Γ B) : M.Ty Γ :=
  ς.sigma A (ι.idTy (M.wkTy (M.proj Γ A) B) (π.app f) (b.wk (M.proj Γ A)))

/-- Contractible map predicate `isContrMap(f) := Π (b : B), isContr(fib_f(b))`
(HoTT Book Def. 4.4.1 & Ch. 4 Notes crediting Voevodsky; Rijke 2025, Ch. 10). -/
@[expose] def isContrMapTy (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Γ : C} {A B : M.Ty Γ} (f : M.Tm Γ (π.arr A B)) : M.Ty Γ :=
  π.pi B (isContrTy π ς ι
    (fiberTy π ς ι ((f.wk (M.proj Γ B)).cast (π.arr_wk (M.proj Γ B) A B)) (M.var Γ B)))

/-- Proposition (`(-1)`-type) predicate `Π (x y : A), isContr(x =_A y)`
(HoTT Book Def. 7.1.1 for `(-1)`-types; Rijke 2025, Ch. 12, Def. 12.1.1). -/
@[expose] def isPropTy (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Γ : C} (A : M.Ty Γ) : M.Ty Γ :=
  π.pi A (π.pi (M.wkTy (M.proj Γ A) A) (isContrTy π ς ι
    (ι.idTy (M.wkTy (M.proj (M.ext Γ A) (M.wkTy (M.proj Γ A) A)) (M.wkTy (M.proj Γ A) A))
      ((M.var Γ A).wk (M.proj (M.ext Γ A) (M.wkTy (M.proj Γ A) A)))
      (M.var (M.ext Γ A) (M.wkTy (M.proj Γ A) A)))))

/-- Set (`0`-type) predicate `Π (x y : A), isProp(x =_A y)`
(HoTT Book Def. 7.1.1 for `0`-types; Rijke 2025, Ch. 12, Def. 12.3.1). -/
@[expose] def isSetTy (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Γ : C} (A : M.Ty Γ) : M.Ty Γ :=
  π.pi A (π.pi (M.wkTy (M.proj Γ A) A) (isPropTy π ς ι
    (ι.idTy (M.wkTy (M.proj (M.ext Γ A) (M.wkTy (M.proj Γ A) A)) (M.wkTy (M.proj Γ A) A))
      ((M.var Γ A).wk (M.proj (M.ext Γ A) (M.wkTy (M.proj Γ A) A)))
      (M.var (M.ext Γ A) (M.wkTy (M.proj Γ A) A)))))

/-- Embedding predicate `isEmb(f) := Π (x y : A), isEquiv(ap_f : (x =_A y) → (f x =_B f y))`
(HoTT Book §4.6; Rijke 2025). -/
@[expose] def isEmbTy (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Γ : C} {A B : M.Ty Γ} (f : M.Tm Γ (π.arr A B)) : M.Ty Γ :=
  let pA := M.proj Γ A
  let pAA := M.proj (M.ext Γ A) (M.wkTy pA A)
  let σ : M.ext (M.ext Γ A) (M.wkTy pA A) ⟶ Γ := pAA ≫ pA
  π.pi A (π.pi (M.wkTy pA A) (isEquivTy π ς ι (apFunc π ι ((f.wk σ).cast (π.arr_wk σ A B))
    (((M.var Γ A).wk pAA).cast (M.wkTy_comp pAA pA A).symm)
    ((M.var (M.ext Γ A) (M.wkTy pA A)).cast (M.wkTy_comp pAA pA A).symm))))

private lemma diagId_wk (ι : M.IdStructure) {Δ Γ : C} (σ : Δ ⟶ Γ) (A : M.Ty Γ) :
    M.wkTy (M.liftSub (M.liftSub σ A) (M.wkTy (M.proj Γ A) A)) (diagId ι A) =
      M.wkTy (M.castExt (M.wkTy_liftSub_proj σ A A)) (diagId ι (M.wkTy σ A)) := by
  have hAA := M.wkTy_liftSub_proj σ A A
  rw [diagId, diagId, ι.idTy_wk, ι.idTy_wk]
  refine ι.idTy_congr ((M.wkTy_liftSub_proj_eq_castExt (M.liftSub σ A) hAA _).trans
    (congrArg (M.wkTy (M.castExt hAA)) (congrArg (M.wkTy (M.proj _ _)) hAA))) ?_ ?_
  · simp only [Tm.wk_val, M.wk_liftSub_proj_val, M.liftSub_var_val, M.wk_castExt_proj_val]
  · simp only [Tm.wk_val, M.liftSub_var_val, M.castExt_var_val]

/-- Substitution stability of `isContrTy`. -/
lemma isContrTy_wk (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Δ Γ : C} (σ : Δ ⟶ Γ) (A : M.Ty Γ) :
    M.wkTy σ (isContrTy π ς ι A) = isContrTy π ς ι (M.wkTy σ A) := by
  rw [isContrTy, isContrTy, ς.sigma_wk, π.pi_wk]
  exact congrArg (ς.sigma _) (π.pi_congr (M.wkTy_liftSub_proj σ A A) (diagId_wk ι σ A))

/-- Substitution stability of `fiberTy`. -/
lemma fiberTy_wk (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Δ Γ : C} (σ : Δ ⟶ Γ) {A B : M.Ty Γ} (f : M.Tm Γ (π.arr A B)) (b : M.Tm Γ B) :
    M.wkTy σ (fiberTy π ς ι f b) = fiberTy π ς ι ((f.wk σ).cast (π.arr_wk σ A B)) (b.wk σ) := by
  rw [fiberTy, fiberTy, ς.sigma_wk, ι.idTy_wk]
  exact congrArg (ς.sigma _) (ι.idTy_congr (M.wkTy_liftSub_proj σ A B)
    ((π.app_wk_val σ A (M.wkTy (M.proj Γ A) B) f).trans
      (app_val_congr π (M.wkTy_liftSub_proj σ A B) rfl))
    (by simp only [Tm.wk_val, M.wk_liftSub_proj_val]))

private lemma fiberTy_congr (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Γ : C} {A₁ A₂ B₁ B₂ : M.Ty Γ} (hA : A₁ = A₂) (hB : B₁ = B₂)
    {f₁ : M.Tm Γ (π.arr A₁ B₁)} {f₂ : M.Tm Γ (π.arr A₂ B₂)} (hf : f₁.val = f₂.val)
    {b₁ : M.Tm Γ B₁} {b₂ : M.Tm Γ B₂} (hb : b₁.val = b₂.val) :
    fiberTy π ς ι f₁ b₁ = fiberTy π ς ι f₂ b₂ := by
  subst hA hB
  rw [Tm.ext hf, Tm.ext hb]

/-- Substitution stability of `isContrMapTy`. -/
lemma isContrMapTy_wk (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Δ Γ : C} (σ : Δ ⟶ Γ) {A B : M.Ty Γ} (f : M.Tm Γ (π.arr A B)) :
    M.wkTy σ (isContrMapTy π ς ι f) = isContrMapTy π ς ι ((f.wk σ).cast (π.arr_wk σ A B)) := by
  rw [isContrMapTy, isContrMapTy, π.pi_wk, isContrTy_wk, fiberTy_wk]
  exact congrArg (π.pi _) (congrArg (isContrTy π ς ι)
    (fiberTy_congr π ς ι (M.wkTy_liftSub_proj σ B A) (M.wkTy_liftSub_proj σ B B)
      (by simp only [Tm.cast_val, Tm.wk_val, M.wk_liftSub_proj_val]) (M.liftSub_var_val σ B)))

/-- Substitution stability of `isPropTy`. -/
lemma isPropTy_wk (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Δ Γ : C} (σ : Δ ⟶ Γ) (A : M.Ty Γ) :
    M.wkTy σ (isPropTy π ς ι A) = isPropTy π ς ι (M.wkTy σ A) := by
  rw [isPropTy, isPropTy, π.pi_wk, π.pi_wk]
  exact congrArg (π.pi _) (π.pi_congr (M.wkTy_liftSub_proj σ A A)
    (by rw [isContrTy_wk, isContrTy_wk, diagId_wk ι σ A]))

/-- Substitution stability of `isSetTy`. -/
lemma isSetTy_wk (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Δ Γ : C} (σ : Δ ⟶ Γ) (A : M.Ty Γ) :
    M.wkTy σ (isSetTy π ς ι A) = isSetTy π ς ι (M.wkTy σ A) := by
  rw [isSetTy, isSetTy, π.pi_wk, π.pi_wk]
  exact congrArg (π.pi _) (π.pi_congr (M.wkTy_liftSub_proj σ A A)
    (by rw [isPropTy_wk, isPropTy_wk, diagId_wk ι σ A]))

/-- Substitution stability of `isEmbTy`. -/
lemma isEmbTy_wk (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Δ Γ : C} (σ : Δ ⟶ Γ) {A B : M.Ty Γ} (f : M.Tm Γ (π.arr A B)) :
    M.wkTy σ (isEmbTy π ς ι f) = isEmbTy π ς ι ((f.wk σ).cast (π.arr_wk σ A B)) := by
  rw [isEmbTy, isEmbTy, π.pi_wk, π.pi_wk]
  let pA := M.proj Γ A
  let pAA := M.proj (M.ext Γ A) (M.wkTy pA A)
  let pA' := M.proj Δ (M.wkTy σ A)
  let pAA' := M.proj (M.ext Δ (M.wkTy σ A)) (M.wkTy pA' (M.wkTy σ A))
  let σ₂ := M.liftSub (M.liftSub σ A) (M.wkTy pA A)
  have hAA := M.wkTy_liftSub_proj σ A A
  refine congrArg (π.pi _) (π.pi_congr hAA ?_)
  rw [isEquivTy_wk, isEquivTy_wk]
  have hmor : σ₂ ≫ pAA ≫ pA = M.castExt hAA ≫ (pAA' ≫ pA') ≫ σ := by
    rw [M.liftSub_proj_assoc, M.liftSub_proj, ← Category.assoc, ← Category.assoc,
      ← Category.assoc, M.castExt_proj]
  have hmap {F : Cᵒᵖ ⥤ Type (max w v)} (t : uliftYoneda.{w}.obj Γ ⟶ F) :
      uliftYoneda.{w}.map σ₂ ≫ uliftYoneda.{w}.map (pAA ≫ pA) ≫ t =
      uliftYoneda.{w}.map (M.castExt hAA) ≫ uliftYoneda.{w}.map (pAA' ≫ pA') ≫
        uliftYoneda.{w}.map σ ≫ t := by
    rw [← Category.assoc, ← Functor.map_comp, hmor, Functor.map_comp, Functor.map_comp,
      Category.assoc, Category.assoc]
  have hx : uliftYoneda.{w}.map σ₂ ≫ uliftYoneda.{w}.map pAA ≫ (M.var Γ A).val =
      uliftYoneda.{w}.map (M.castExt hAA) ≫ uliftYoneda.{w}.map pAA' ≫ (M.var Δ (M.wkTy σ A)).val :=
    by rw [M.wk_liftSub_proj_val, M.liftSub_var_val, M.wk_castExt_proj_val]
  have hy : uliftYoneda.{w}.map σ₂ ≫ (M.var (M.ext Γ A) (M.wkTy pA A)).val =
      uliftYoneda.{w}.map (M.castExt hAA) ≫ (M.var (M.ext Δ (M.wkTy σ A)) _).val := by
    rw [M.liftSub_var_val, M.castExt_var_val]
  have hAp (u₁' : M.Tm _ (M.wkTy (pAA ≫ pA) A)) (u₂' : M.Tm _ (M.wkTy (pAA' ≫ pA') (M.wkTy σ A)))
      (hu : uliftYoneda.{w}.map σ₂ ≫ u₁'.val = uliftYoneda.{w}.map (M.castExt hAA) ≫ u₂'.val) :
      uliftYoneda.{w}.map σ₂ ≫ (π.appArr ((f.wk (pAA ≫ pA)).cast (π.arr_wk _ A B)) u₁').val =
      uliftYoneda.{w}.map (M.castExt hAA) ≫
        (π.appArr ((((f.wk σ).cast (π.arr_wk σ A B)).wk (pAA' ≫ pA')).cast (π.arr_wk _ _ _))
          u₂').val :=
    (π.appArr_wk_val σ₂ _ u₁').trans ((π.appArr_val_congr (hmap A) (hmap B) (hmap f.val) hu).trans
      (π.appArr_wk_val (M.castExt hAA) _ u₂').symm)
  refine isEquivTy_congr π ς ι
    ((ι.idTy_wk _ _ _ _).trans ((ι.idTy_congr (hmap A) hx hy).trans (ι.idTy_wk _ _ _ _).symm))
    ((ι.idTy_wk _ _ _ _).trans
      ((ι.idTy_congr (hmap B) (hAp _ _ hx) (hAp _ _ hy)).trans (ι.idTy_wk _ _ _ _).symm))
    (by
      rw [Tm.cast_val, Tm.wk_val, apFunc_wk_val, Tm.cast_val, Tm.wk_val, apFunc_wk_val]
      exact apFunc_val_congr π ι (hmap A) (hmap B) (hmap f.val) hx hy)

/-- Pointwise evaluation `htpyEqAp p : f ~ g` of `p : f =_{Π A B} g`
(HoTT Book §2.9; Rijke 2025, Ch. 13). -/
def htpyEqAp (π : M.PiStructure) (ι : M.IdStructure) {Γ : C}
    {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)} {f g : M.Tm Γ (π.pi A B)}
    (p : M.Tm Γ (ι.idTy (π.pi A B) f g)) : M.Tm Γ (htpyPi π ι f g) :=
  let P := π.pi A B
  let pP := M.proj Γ P
  let fam : M.Ty (M.ext Γ P) :=
    htpyPi π ι ((f.wk pP).cast (π.pi_wk pP A B)) ((M.var Γ P).cast (π.pi_wk pP A B))
  have hsec (h : M.Tm Γ P) : M.wkTy (M.sec h) fam = htpyPi π ι f h := by
    rw [htpyPi_wk]
    refine htpyPi_congr π ι (M.wkTy_sec_proj h A) ?_ (M.wk_sec_proj_val h f.val)
      (by rw [Tm.cast_val, Tm.wk_val, Tm.cast_val, M.sec_var_val])
    exact (M.wkTy_comp _ _ B).symm.trans (congrArg (fun τ ↦ M.wkTy τ B) (M.ext_hom
      (by rw [Category.assoc, M.liftSub_proj, M.liftSub_proj_assoc, M.sec_proj, Category.comp_id,
        M.castExt_proj])
      (by rw [Functor.map_comp, Category.assoc, M.liftSub_var_val, M.liftSub_var_val,
        M.castExt_var_val])))
  (transportFam ι fam p ((reflHtpy π ι f).cast (hsec f).symm)).cast (hsec g)

/-- Strict computation rule for `htpyEqAp` at reflexivity: `htpyEqAp (refl f) = reflHtpy f`. -/
@[simp, grind =] lemma htpyEqAp_refl (π : M.PiStructure) (ι : M.IdStructure) {Γ : C}
    {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)} (f : M.Tm Γ (π.pi A B)) :
    htpyEqAp π ι (ι.refl f) = reflHtpy π ι f := Tm.ext (by simp [htpyEqAp])

/-- Canonical identification-to-homotopy map `htpyEq : (f =_{Π A B} g) → (f ~ g)`
(HoTT Book §2.9 `happly`; Rijke 2025, Ch. 13 `htpy-eq`). -/
def htpyEq (π : M.PiStructure) (ι : M.IdStructure) {Γ : C}
    {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)} (f g : M.Tm Γ (π.pi A B)) :
    M.Tm Γ (π.arr (ι.idTy (π.pi A B) f g) (htpyPi π ι f g)) :=
  let I := ι.idTy (π.pi A B) f g
  let pI := M.proj Γ I
  π.lamArr I ((htpyEqAp π ι ((M.var Γ I).cast ((ι.idTy_wk pI _ _ _).trans
    (ι.idTy_congr (π.pi_wk pI A B) rfl rfl)))).cast (htpyPi_wk π ι pI f g).symm)

/-- Context-wise function extensionality predicate on `(M, π, ς, ι)`: for every context `Γ`,
dependent function space `π.pi A B`, and pair `f, g`, `htpyEq f g` has an inhabitant of the
bi-invertible equivalence predicate `isEquivTy`
(HoTT Book §2.9; Rijke 2025, Ch. 13, Axiom 13.1.3). -/
@[expose] def HasFunExt (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure) : Prop :=
  ∀ {Γ : C} (A : M.Ty Γ) (B : M.Ty (M.ext Γ A)) (f g : M.Tm Γ (π.pi A B)),
    Nonempty (M.Tm Γ (isEquivTy π ς ι (htpyEq π ι f g)))

end HoTTCore

section CumulativeUniverse

variable {C : Type u} [Category.{v} C]

/-- Canonical terminal natural transformation from a representable `uliftYoneda.{w}.obj Γ` into
the constant terminal presheaf `(Functor.const Cᵒᵖ).obj PUnit`. -/
@[expose] def toConstPUnit (Γ : C) :
    uliftYoneda.{w}.obj Γ ⟶ (Functor.const Cᵒᵖ).obj PUnit.{max w v + 1} where
  app _ := TypeCat.ofHom fun _ ↦ PUnit.unit

/-- Precomposing `toConstPUnit Γ` with `uliftYoneda.{w}.map σ` yields `toConstPUnit Δ`. -/
@[reassoc (attr := simp)] lemma comp_toConstPUnit {Δ Γ : C} (σ : Δ ⟶ Γ) :
    uliftYoneda.{w}.map σ ≫ toConstPUnit.{w} Γ = toConstPUnit.{w} Δ :=
  NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

/-- A Tarski-style cumulative universe lift between natural models `M₀` and `M₁` over `C`:
a pullback square `(liftTmMor, liftTyMor)` between typing projections and a global universe
constant `uPt : (Functor.const Cᵒᵖ).obj PUnit ⟶ M₁.tyObj` whose `M₁`-terms in context `Γ` classify
`M₀`-types naturally in `Γ` (Martin-Löf 1984; cf. Voevodsky 2015 and
`CategoryUniverse.toNaturalModel`; Kapulkin–Lumsdaine 2021, Def. 1.4.14; `M₀ = M₁` is formally
permitted by the signature without a size constraint). -/
structure CumulativeLift (M₀ M₁ : NaturalModel.{w, v, u} C) where
  /-- Morphism of type presheaves `M₀.tyObj ⟶ M₁.tyObj`. -/
  liftTyMor : M₀.tyObj ⟶ M₁.tyObj
  /-- Morphism of term presheaves `M₀.tmObj ⟶ M₁.tmObj`. -/
  liftTmMor : M₀.tmObj ⟶ M₁.tmObj
  /-- The typing projections of `M₀` and `M₁` form a pullback square, ensuring that lifting a type
  from `M₀` to `M₁` preserves its fibers of terms up to canonical bijection. -/
  isPullback_lift : IsPullback liftTmMor M₀.tp M₁.tp liftTyMor
  /-- Global universe type constant `U₀ : (Functor.const Cᵒᵖ).obj PUnit ⟶ M₁.tyObj`. -/
  uPt : (Functor.const Cᵒᵖ).obj PUnit.{max w v + 1} ⟶ M₁.tyObj
  /-- Classification bijection between `M₀`-types in context `Γ` and `M₁`-terms of `U₀` in `Γ`. -/
  codeEquiv (Γ : C) : M₀.Ty Γ ≃ M₁.Tm Γ (toConstPUnit.{w} Γ ≫ uPt)
  /-- Naturality of `codeEquiv` under context substitution `σ : Δ ⟶ Γ`. -/
  code_wk_val {Δ Γ : C} (σ : Δ ⟶ Γ) (A : M₀.Ty Γ) :
    uliftYoneda.{w}.map σ ≫ (codeEquiv Γ A).val = (codeEquiv Δ (M₀.wkTy σ A)).val

namespace CumulativeLift

variable {M₀ M₁ : NaturalModel.{w, v, u} C} (L : CumulativeLift M₀ M₁)

/-- Lift an `M₀`-type `A : M₀.Ty Γ` into `M₁`. -/
abbrev liftTy {Γ : C} (A : M₀.Ty Γ) : M₁.Ty Γ := A ≫ L.liftTyMor

/-- Lifting a type commutes strictly with context substitution. -/
lemma liftTy_wk {Δ Γ : C} (σ : Δ ⟶ Γ) (A : M₀.Ty Γ) :
    M₁.wkTy σ (L.liftTy A) = L.liftTy (M₀.wkTy σ A) := (Category.assoc _ A L.liftTyMor).symm

/-- Lift an `M₀`-term `t : M₀.Tm Γ A` to an `M₁`-term of `L.liftTy A`. -/
@[expose] def liftTm {Γ : C} {A : M₀.Ty Γ} (t : M₀.Tm Γ A) : M₁.Tm Γ (L.liftTy A) where
  val := t.val ≫ L.liftTmMor
  over := by rw [Category.assoc, L.isPullback_lift.w, ← Category.assoc, t.over]

/-- Underlying morphism of a lifted term `L.liftTm t`. -/
@[simp, grind =] lemma liftTm_val {Γ : C} {A : M₀.Ty Γ} (t : M₀.Tm Γ A) :
    (L.liftTm t).val = t.val ≫ L.liftTmMor := rfl

/-- Lifting a term commutes strictly with context substitution. -/
lemma liftTm_wk {Δ Γ : C} (σ : Δ ⟶ Γ) {A : M₀.Ty Γ} (t : M₀.Tm Γ A) :
    ((L.liftTm t).wk σ).cast (L.liftTy_wk σ A) = L.liftTm (t.wk σ) :=
  Tm.ext (Category.assoc _ t.val L.liftTmMor).symm

/-- Canonical bijection `M₀.Tm Γ A ≃ M₁.Tm Γ (L.liftTy A)` induced by `L.isPullback_lift`. -/
noncomputable def liftTmEquiv (Γ : C) (A : M₀.Ty Γ) : M₀.Tm Γ A ≃ M₁.Tm Γ (L.liftTy A) where
  toFun := L.liftTm
  invFun t' :=
    ⟨L.isPullback_lift.lift t'.val A t'.over, L.isPullback_lift.lift_snd t'.val A t'.over⟩
  left_inv t := Tm.ext (L.isPullback_lift.hom_ext
    (L.isPullback_lift.lift_fst _ _ _) (by rw [L.isPullback_lift.lift_snd, t.over]))
  right_inv t' := Tm.ext (L.isPullback_lift.lift_fst t'.val A t'.over)

/-- Composing the pullback inverse `(liftTmEquiv Γ A).symm t'` with `liftTmMor` recovers `t'`. -/
lemma liftTmEquiv_symm_val_comp {Γ : C} {A : M₀.Ty Γ} (t' : M₁.Tm Γ (L.liftTy A)) :
    ((L.liftTmEquiv Γ A).symm t').val ≫ L.liftTmMor = t'.val := L.isPullback_lift.lift_fst _ _ _

/-- Forward context morphism `M₀.ext Γ A ⟶ M₁.ext Γ (L.liftTy A)` in `C`. -/
def liftExtTo (Γ : C) (A : M₀.Ty Γ) : M₀.ext Γ A ⟶ M₁.ext Γ (L.liftTy A) :=
  M₁.cons (M₀.proj Γ A) ((L.liftTm (M₀.var Γ A)).cast (L.liftTy_wk _ A).symm)

/-- Inverse context morphism `M₁.ext Γ (L.liftTy A) ⟶ M₀.ext Γ A` in `C`. -/
noncomputable def liftExtFrom (Γ : C) (A : M₀.Ty Γ) : M₁.ext Γ (L.liftTy A) ⟶ M₀.ext Γ A :=
  M₀.cons (M₁.proj Γ (L.liftTy A))
    ((L.liftTmEquiv _ _).symm ((M₁.var Γ (L.liftTy A)).cast (L.liftTy_wk _ A)))

/-- Compatibility of `liftExtTo` with weakening projections. -/
@[reassoc (attr := simp), grind =] lemma liftExtTo_proj (Γ : C) (A : M₀.Ty Γ) :
    L.liftExtTo Γ A ≫ M₁.proj Γ (L.liftTy A) = M₀.proj Γ A := M₁.proj_cons _ _

/-- Compatibility of `liftExtFrom` with weakening projections. -/
@[reassoc (attr := simp), grind =] lemma liftExtFrom_proj (Γ : C) (A : M₀.Ty Γ) :
    L.liftExtFrom Γ A ≫ M₀.proj Γ A = M₁.proj Γ (L.liftTy A) := M₀.proj_cons _ _

/-- Action of `liftExtTo` on the generic variable's underlying morphism. -/
@[reassoc (attr := simp), grind =] lemma liftExtTo_var_val (Γ : C) (A : M₀.Ty Γ) :
    uliftYoneda.{w}.map (L.liftExtTo Γ A) ≫ (M₁.var Γ (L.liftTy A)).val =
      (M₀.var Γ A).val ≫ L.liftTmMor := M₁.var_cons_val _ _

/-- Action of `liftExtFrom` on the lifted generic variable's underlying morphism. -/
@[reassoc (attr := simp), grind =] lemma liftExtFrom_var_val (Γ : C) (A : M₀.Ty Γ) :
    uliftYoneda.{w}.map (L.liftExtFrom Γ A) ≫ (M₀.var Γ A).val ≫ L.liftTmMor =
      (M₁.var Γ (L.liftTy A)).val :=
  ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ L.liftTmMor) (M₀.var_cons_val _ _))).trans (L.isPullback_lift.lift_fst _ _ _)

/-- Canonical isomorphism `M₀.ext Γ A ≅ M₁.ext Γ (L.liftTy A)` over `Γ` in `C`. -/
noncomputable def liftExtIso (Γ : C) (A : M₀.Ty Γ) : M₀.ext Γ A ≅ M₁.ext Γ (L.liftTy A) where
  hom := L.liftExtTo Γ A
  inv := L.liftExtFrom Γ A
  hom_inv_id := M₀.ext_hom
    (by rw [Category.assoc, L.liftExtFrom_proj, L.liftExtTo_proj, Category.id_comp])
    (by
      rw [Functor.map_comp, Category.assoc, CategoryTheory.Functor.map_id, Category.id_comp,
        liftExtFrom, M₀.var_cons_val]
      exact L.isPullback_lift.hom_ext
        (by rw [Category.assoc, L.liftTmEquiv_symm_val_comp, Tm.cast_val, L.liftExtTo_var_val])
        (by rw [Category.assoc, Tm.over, ← Category.assoc, ← Functor.map_comp,
          L.liftExtTo_proj, (M₀.var Γ A).over]))
  inv_hom_id := M₁.ext_hom
    (by rw [Category.assoc, L.liftExtTo_proj, L.liftExtFrom_proj, Category.id_comp])
    (by rw [Functor.map_comp, Category.assoc, L.liftExtTo_var_val, L.liftExtFrom_var_val,
      CategoryTheory.Functor.map_id, Category.id_comp])

/-- Left-right inverse identity `liftExtTo ≫ liftExtFrom = 𝟙`. -/
lemma liftExtTo_liftExtFrom (Γ : C) (A : M₀.Ty Γ) :
    L.liftExtTo Γ A ≫ L.liftExtFrom Γ A = 𝟙 (M₀.ext Γ A) := (L.liftExtIso Γ A).hom_inv_id

/-- Right-left inverse identity `liftExtFrom ≫ liftExtTo = 𝟙`. -/
lemma liftExtFrom_liftExtTo (Γ : C) (A : M₀.Ty Γ) :
    L.liftExtFrom Γ A ≫ L.liftExtTo Γ A = 𝟙 (M₁.ext Γ (L.liftTy A)) := (L.liftExtIso Γ A).inv_hom_id

/-- Compatibility of sections with `liftExtTo`. -/
lemma sec_liftExtTo {Γ : C} {A : M₀.Ty Γ} (a : M₀.Tm Γ A) :
    M₀.sec a ≫ L.liftExtTo Γ A = M₁.sec (L.liftTm a) := M₁.ext_hom
  (by rw [Category.assoc, L.liftExtTo_proj, M₀.sec_proj, M₁.sec_proj])
  (by rw [Functor.map_comp, Category.assoc, L.liftExtTo_var_val, ← Category.assoc, M₀.sec_var_val,
    M₁.sec_var_val, L.liftTm_val])

/-- Compatibility of sections with `liftExtFrom`. -/
lemma sec_liftExtFrom {Γ : C} {A : M₀.Ty Γ} (a : M₀.Tm Γ A) :
    M₁.sec (L.liftTm a) ≫ L.liftExtFrom Γ A = M₀.sec a := by
  rw [← L.sec_liftExtTo a, Category.assoc, L.liftExtTo_liftExtFrom, Category.comp_id]

/-- Semantic universe type `U₀ : M₁.Ty Γ` in context `Γ`. -/
abbrev univTy (Γ : C) : M₁.Ty Γ := toConstPUnit.{w} Γ ≫ L.uPt

/-- Substitution stability of the universe type `univTy`. -/
@[grind =] lemma univTy_wk {Δ Γ : C} (σ : Δ ⟶ Γ) : M₁.wkTy σ (L.univTy Γ) = L.univTy Δ :=
  comp_toConstPUnit_assoc σ L.uPt

/-- Code `code A : M₁.Tm Γ (L.univTy Γ)` of an `M₀`-type `A : M₀.Ty Γ`. -/
def code {Γ : C} (A : M₀.Ty Γ) : M₁.Tm Γ (L.univTy Γ) := L.codeEquiv Γ A

/-- `L.code A` equals `L.codeEquiv Γ A`. -/
lemma code_eq_codeEquiv {Γ : C} (A : M₀.Ty Γ) : L.code A = L.codeEquiv Γ A := by rfl

/-- Substitution stability of `code` under context morphisms `σ : Δ ⟶ Γ`. -/
lemma code_wk {Δ Γ : C} (σ : Δ ⟶ Γ) (A : M₀.Ty Γ) :
    ((L.code A).wk σ).cast (L.univTy_wk σ) = L.code (M₀.wkTy σ A) := Tm.ext (L.code_wk_val σ A)

/-- Decode `decode c : M₀.Ty Γ` of a universe code `c : M₁.Tm Γ (L.univTy Γ)`. -/
def decode {Γ : C} (c : M₁.Tm Γ (L.univTy Γ)) : M₀.Ty Γ := (L.codeEquiv Γ).symm c

/-- `L.decode c` equals `(L.codeEquiv Γ).symm c`. -/
lemma decode_eq_codeEquiv_symm {Γ : C} (c : M₁.Tm Γ (L.univTy Γ)) :
    L.decode c = (L.codeEquiv Γ).symm c := by rfl

/-- Decoding a code recovers the original small type. -/
@[simp, grind =] lemma decode_code {Γ : C} (A : M₀.Ty Γ) :
    L.decode (L.code A) = A := (L.codeEquiv Γ).symm_apply_apply A

/-- Coding a decoded small type recovers the original code. -/
@[simp, grind =] lemma code_decode {Γ : C} (c : M₁.Tm Γ (L.univTy Γ)) :
    L.code (L.decode c) = c := (L.codeEquiv Γ).apply_symm_apply c

/-- Substitution stability of `decode`. -/
lemma decode_wk {Δ Γ : C} (σ : Δ ⟶ Γ) (c : M₁.Tm Γ (L.univTy Γ)) :
    M₀.wkTy σ (L.decode c) = L.decode ((c.wk σ).cast (L.univTy_wk σ)) :=
  (L.codeEquiv Δ).injective <| Tm.ext <| by
    rw [← L.code_eq_codeEquiv, ← L.code_eq_codeEquiv, L.code_decode, L.code_eq_codeEquiv,
      ← L.code_wk_val σ (L.decode c)]
    exact congrArg (uliftYoneda.{w}.map σ ≫ ·) (congrArg Tm.val (L.code_decode c))

/-- Semantic type `el c : M₁.Ty Γ` classified by a universe code `c : M₁.Tm Γ (L.univTy Γ)`. -/
@[expose] def el {Γ : C} (c : M₁.Tm Γ (L.univTy Γ)) : M₁.Ty Γ := L.liftTy (L.decode c)

/-- Applying `el` to `code A` yields `L.liftTy A`. -/
@[simp, grind =] lemma el_code {Γ : C} (A : M₀.Ty Γ) :
    L.el (L.code A) = L.liftTy A := congrArg L.liftTy (L.decode_code A)

/-- Substitution stability of `el`. -/
lemma el_wk {Δ Γ : C} (σ : Δ ⟶ Γ) (c : M₁.Tm Γ (L.univTy Γ)) :
    M₁.wkTy σ (L.el c) = L.el ((c.wk σ).cast (L.univTy_wk σ)) :=
  (L.liftTy_wk σ (L.decode c)).trans (congrArg L.liftTy (L.decode_wk σ c))

/-- Canonical bijection between `M₀`-type families `M₀.Ty (M₀.ext Γ X)` over `X` and internal
`M₁`-type-family codes `M₁.Tm Γ (π₁.arr (L.liftTy X) (L.univTy Γ))`. -/
noncomputable def famCodeEquiv (π₁ : M₁.PiStructure) (Γ : C) (X : M₀.Ty Γ) :
    M₀.Ty (M₀.ext Γ X) ≃ M₁.Tm Γ (π₁.arr (L.liftTy X) (L.univTy Γ)) where
  toFun B :=
    π₁.lamArr (L.liftTy X) ((L.code (M₀.wkTy (L.liftExtFrom Γ X) B)).cast (L.univTy_wk _).symm)
  invFun P := M₀.wkTy (L.liftExtTo Γ X) (L.decode ((π₁.app P).cast (L.univTy_wk _)))
  left_inv B := by
    simp only [π₁.app_lamArr, Tm.cast_rfl, L.decode_code, ← M₀.wkTy_comp,
      L.liftExtTo_liftExtFrom, M₀.wkTy_id]
  right_inv P := (π₁.equiv (L.liftTy X) _).injective <| Tm.ext <| by
    change (π₁.app (π₁.lam _)).val = (π₁.app P).val
    rw [π₁.app_lam, Tm.cast_val, ← M₀.wkTy_comp, L.liftExtFrom_liftExtTo, M₀.wkTy_id,
      L.code_decode, Tm.cast_val]

/-- Pointwise evaluation `idToEquivAp : M₁.Tm Γ (equivTy (el c₁) (el c₂))` of an identification
`p : c₁ =_{U₀} c₂` of universe codes. -/
def idToEquivAp (π₁ : M₁.PiStructure) (ς₁ : M₁.SigmaStructure) (ι₁ : M₁.IdStructure)
    {Γ : C} {c₁ c₂ : M₁.Tm Γ (L.univTy Γ)} (p : M₁.Tm Γ (ι₁.idTy (L.univTy Γ) c₁ c₂)) :
    M₁.Tm Γ (equivTy π₁ ς₁ ι₁ (L.el c₁) (L.el c₂)) :=
  let pU := M₁.proj Γ (L.univTy Γ)
  let fam := equivTy π₁ ς₁ ι₁ (M₁.wkTy pU (L.el c₁))
    (L.el ((M₁.var Γ (L.univTy Γ)).cast (L.univTy_wk pU)))
  have hsec (y : M₁.Tm Γ (L.univTy Γ)) :
      M₁.wkTy (M₁.sec y) fam = equivTy π₁ ς₁ ι₁ (L.el c₁) (L.el y) :=
    ((equivTy_wk π₁ ς₁ ι₁ _ _ _).trans (by rw [M₁.wkTy_sec_proj, L.el_wk])).trans
      (congrArg (equivTy π₁ ς₁ ι₁ (L.el c₁)) (congrArg L.el (Tm.ext (M₁.sec_var_val y))))
  (transportFam ι₁ fam p ((idEquiv π₁ ς₁ ι₁ (L.el c₁)).cast (hsec c₁).symm)).cast (hsec c₂)

/-- Strict computation rule for `idToEquivAp` at reflexivity. -/
@[simp, grind =] lemma idToEquivAp_refl (π₁ : M₁.PiStructure) (ς₁ : M₁.SigmaStructure)
    (ι₁ : M₁.IdStructure) {Γ : C} (c : M₁.Tm Γ (L.univTy Γ)) :
    L.idToEquivAp π₁ ς₁ ι₁ (ι₁.refl c) = idEquiv π₁ ς₁ ι₁ (L.el c) :=
  Tm.ext (by simp only [idToEquivAp, Tm.cast_val, transportFam_refl])

/-- Canonical map `idToEquiv : (c₁ =_{U₀} c₂) → (el c₁ ≃ el c₂)` sending `refl c₁` to
`idEquiv (el c₁)` (HoTT Book §2.10; Kapulkin–Lumsdaine 2021, Def. 3.1.3). -/
def idToEquiv (π₁ : M₁.PiStructure) (ς₁ : M₁.SigmaStructure) (ι₁ : M₁.IdStructure)
    {Γ : C} (c₁ c₂ : M₁.Tm Γ (L.univTy Γ)) :
    M₁.Tm Γ (π₁.arr (ι₁.idTy (L.univTy Γ) c₁ c₂) (equivTy π₁ ς₁ ι₁ (L.el c₁) (L.el c₂))) :=
  let I := ι₁.idTy (L.univTy Γ) c₁ c₂
  let pI := M₁.proj Γ I
  have hId : M₁.wkTy pI I = ι₁.idTy (L.univTy (M₁.ext Γ I))
      ((c₁.wk pI).cast (L.univTy_wk pI)) ((c₂.wk pI).cast (L.univTy_wk pI)) :=
    (ι₁.idTy_wk pI (L.univTy Γ) c₁ c₂).trans (ι₁.idTy_congr (L.univTy_wk pI) rfl rfl)
  π₁.lamArr I ((L.idToEquivAp π₁ ς₁ ι₁ ((M₁.var Γ I).cast hId)).cast
    (by rw [equivTy_wk, L.el_wk, L.el_wk]))

/-- Applying `idToEquiv c c` to `refl c` strictly yields `idEquiv (el c)`. -/
@[simp, grind =] lemma appArr_idToEquiv_refl (π₁ : M₁.PiStructure) (ς₁ : M₁.SigmaStructure)
    (ι₁ : M₁.IdStructure) {Γ : C} (c : M₁.Tm Γ (L.univTy Γ)) :
    π₁.appArr (L.idToEquiv π₁ ς₁ ι₁ c c) (ι₁.refl c) = idEquiv π₁ ς₁ ι₁ (L.el c) := Tm.ext <| by
  rw [idToEquiv, π₁.appArr_lamArr, Tm.cast_val, Tm.wk_val, Tm.cast_val]
  dsimp only [idToEquivAp]
  rw [Tm.cast_val, transportFam_wk_val]
  let I := ι₁.idTy (L.univTy Γ) c c
  let pI := M₁.proj Γ I
  let cWk := (c.wk pI).cast (L.univTy_wk pI)
  have hId : M₁.wkTy pI I = ι₁.idTy (L.univTy (M₁.ext Γ I)) cWk cWk :=
    (ι₁.idTy_wk pI (L.univTy Γ) c c).trans (ι₁.idTy_congr (L.univTy_wk pI) rfl rfl)
  have hrefl : (((M₁.var Γ I).cast hId).wk (M₁.sec (ι₁.refl c))).cast
      (ι₁.idTy_wk (M₁.sec (ι₁.refl c)) (L.univTy (M₁.ext Γ I)) cWk cWk) =
      ι₁.refl (cWk.wk (M₁.sec (ι₁.refl c))) := Tm.ext <| by
    rw [Tm.cast_val, Tm.wk_val, Tm.cast_val, M₁.sec_var_val]
    exact (ι₁.toIdFormation.refl_val_congr (L.univTy_wk (M₁.sec (ι₁.refl c)))
      (M₁.wk_sec_proj_val (ι₁.refl c) c.val)).symm
  rw [hrefl, transportFam_refl, Tm.cast_val, Tm.wk_val, Tm.cast_val, idEquiv_wk_val]
  exact congrArg (fun X ↦ (idEquiv π₁ ς₁ ι₁ X).val)
    ((L.el_wk _ _).trans (congrArg L.el (Tm.ext (M₁.wk_sec_proj_val (ι₁.refl c) c.val))))

/-- Voevodsky's univalence predicate on a cumulative lift `L : CumulativeLift M₀ M₁`, stated with
Joyal's bi-invertible equivalences (`isEquivTy = secTy × retrTy`; HoTT Book eq. (2.4.10);
Rijke 2025, §9.2, Def. 9.2.1; cf. Kapulkin–Lumsdaine 2021, Defs. 3.1.1 & 3.1.3, Axiom 3.1.4): for
every context `Γ` and pair of universe codes `c₁, c₂ : M₁.Tm Γ (L.univTy Γ)`, `idToEquiv c₁ c₂`
has an inhabitant of `isEquivTy` in `M₁`. -/
@[expose] def IsUnivalent (π₁ : M₁.PiStructure) (ς₁ : M₁.SigmaStructure) (ι₁ : M₁.IdStructure) :
    Prop :=
  ∀ {Γ : C} (c₁ c₂ : M₁.Tm Γ (L.univTy Γ)),
    Nonempty (M₁.Tm Γ (isEquivTy π₁ ς₁ ι₁ (L.idToEquiv π₁ ς₁ ι₁ c₁ c₂)))

end CumulativeLift

/-- Strict type- and term-level preservation of dependent products (`Π`) across `L`. -/
structure CumulativePi {M₀ M₁ : NaturalModel.{w, v, u} C} (L : CumulativeLift M₀ M₁)
    (π₀ : M₀.PiStructure) (π₁ : M₁.PiStructure) : Prop where
  /-- `L.liftTy` commutes strictly with `Π`-formation. -/
  liftTy_pi {Γ : C} (A : M₀.Ty Γ) (B : M₀.Ty (M₀.ext Γ A)) :
    L.liftTy (π₀.pi A B) = π₁.pi (L.liftTy A) (M₁.wkTy (L.liftExtFrom Γ A) (L.liftTy B))
  /-- `L.liftTm` commutes strictly with `Π`-application (`app`). -/
  liftTm_app_val {Γ : C} {A : M₀.Ty Γ} {B : M₀.Ty (M₀.ext Γ A)} (f : M₀.Tm Γ (π₀.pi A B)) :
    uliftYoneda.{w}.map (L.liftExtFrom Γ A) ≫ (L.liftTm (π₀.app f)).val =
      (π₁.app ((L.liftTm f).cast (liftTy_pi A B))).val

/-- `L.liftTy` commutes strictly with non-dependent arrow types `arr` under `CumulativePi`. -/
lemma CumulativePi.liftTy_arr {M₀ M₁ : NaturalModel.{w, v, u} C} {L : CumulativeLift M₀ M₁}
    {π₀ : M₀.PiStructure} {π₁ : M₁.PiStructure} (hπ : CumulativePi L π₀ π₁)
    {Γ : C} (S A : M₀.Ty Γ) : L.liftTy (π₀.arr S A) = π₁.arr (L.liftTy S) (L.liftTy A) := by
  rw [hπ.liftTy_pi, L.liftTy_wk, ← M₀.wkTy_comp, L.liftExtFrom_proj, ← L.liftTy_wk]

/-- `L.liftTm` commutes strictly with `λ`-abstraction as a consequence of `CumulativePi`. -/
lemma CumulativePi.liftTm_lam_val {M₀ M₁ : NaturalModel.{w, v, u} C} {L : CumulativeLift M₀ M₁}
    {π₀ : M₀.PiStructure} {π₁ : M₁.PiStructure} (hπ : CumulativePi L π₀ π₁)
    {Γ : C} {A : M₀.Ty Γ} {B : M₀.Ty (M₀.ext Γ A)} (b : M₀.Tm (M₀.ext Γ A) B) :
    (L.liftTm (π₀.lam b)).val = (π₁.lam ((L.liftTm b).wk (L.liftExtFrom Γ A))).val := by
  have happ : π₁.app ((L.liftTm (π₀.lam b)).cast (hπ.liftTy_pi A B)) =
      (L.liftTm b).wk (L.liftExtFrom Γ A) := Tm.ext <| by
    rw [← hπ.liftTm_app_val (π₀.lam b), π₀.app_lam]
    rfl
  exact congrArg Tm.val ((π₁.equiv _ _).injective (happ.trans (π₁.app_lam _).symm))

/-- Strict type- and term-level preservation of strong dependent sums (`Σ`) across `L`. -/
structure CumulativeSigma {M₀ M₁ : NaturalModel.{w, v, u} C} (L : CumulativeLift M₀ M₁)
    (ς₀ : M₀.SigmaStructure) (ς₁ : M₁.SigmaStructure) : Prop where
  /-- `L.liftTy` commutes strictly with `Σ`-formation. -/
  liftTy_sigma {Γ : C} (A : M₀.Ty Γ) (B : M₀.Ty (M₀.ext Γ A)) :
    L.liftTy (ς₀.sigma A B) = ς₁.sigma (L.liftTy A) (M₁.wkTy (L.liftExtFrom Γ A) (L.liftTy B))
  /-- `L.liftTm` commutes strictly with first projection (`fst`). -/
  liftTm_fst {Γ : C} {A : M₀.Ty Γ} {B : M₀.Ty (M₀.ext Γ A)} (p : M₀.Tm Γ (ς₀.sigma A B)) :
    L.liftTm (ς₀.fst p) = ς₁.fst ((L.liftTm p).cast (liftTy_sigma A B))
  /-- `L.liftTm` commutes strictly with second projection (`snd`). -/
  liftTm_snd_val {Γ : C} {A : M₀.Ty Γ} {B : M₀.Ty (M₀.ext Γ A)} (p : M₀.Tm Γ (ς₀.sigma A B)) :
    (L.liftTm (ς₀.snd p)).val = (ς₁.snd ((L.liftTm p).cast (liftTy_sigma A B))).val

/-- `L.liftTm` commutes strictly with dependent pairing as a consequence of `CumulativeSigma`. -/
lemma CumulativeSigma.liftTm_pair_val {M₀ M₁ : NaturalModel.{w, v, u} C}
    {L : CumulativeLift M₀ M₁} {ς₀ : M₀.SigmaStructure} {ς₁ : M₁.SigmaStructure}
    (hς : CumulativeSigma L ς₀ ς₁) {Γ : C} {A : M₀.Ty Γ} {B : M₀.Ty (M₀.ext Γ A)}
    (a : M₀.Tm Γ A) (b : M₀.Tm Γ (M₀.wkTy (M₀.sec a) B)) :
    (L.liftTm (ς₀.pair a b)).val =
      (ς₁.pair (L.liftTm a) ((L.liftTm b).cast
        (((L.liftTy_wk (M₀.sec a) B).symm.trans
          (congrArg (fun τ ↦ M₁.wkTy τ (L.liftTy B)) (L.sec_liftExtFrom a).symm)).trans
          (M₁.wkTy_comp (M₁.sec (L.liftTm a)) (L.liftExtFrom Γ A) (L.liftTy B))))).val := by
  let q := (L.liftTm (ς₀.pair a b)).cast (hς.liftTy_sigma A B)
  have hf : ς₁.fst q = L.liftTm a := by rw [← hς.liftTm_fst, ς₀.fst_pair]
  have hs : (ς₁.snd q).val = (L.liftTm b).val := by
    rw [← hς.liftTm_snd_val, L.liftTm_val, ς₀.snd_pair_val, L.liftTm_val]
  exact congrArg Tm.val ((ς₁.pair_fst_snd q).symm.trans (ς₁.pair_congr hf hs))

/-- Pulling back `L.liftTy (ι₀.basedFam a)` along `L.liftExtFrom Γ A` yields
`ι₁.basedFam (L.liftTm a)`. -/
lemma CumulativeLift.liftTy_basedFam {M₀ M₁ : NaturalModel.{w, v, u} C}
    (L : CumulativeLift M₀ M₁) (ι₀ : M₀.IdFormation) (ι₁ : M₁.IdFormation)
    {Γ : C} {A : M₀.Ty Γ} (a : M₀.Tm Γ A)
    (hId : L.liftTy (ι₀.basedFam a) = ι₁.idTy (L.liftTy (M₀.wkTy (M₀.proj Γ A) A))
      (L.liftTm (a.wk (M₀.proj Γ A))) (L.liftTm (M₀.var Γ A))) :
    M₁.wkTy (L.liftExtFrom Γ A) (L.liftTy (ι₀.basedFam a)) = ι₁.basedFam (L.liftTm a) := by
  rw [hId, ι₁.idTy_wk]
  refine ι₁.idTy_congr
    (by rw [L.liftTy_wk, ← M₀.wkTy_comp, L.liftExtFrom_proj, L.liftTy_wk]) ?_
    (L.liftExtFrom_var_val Γ A)
  change uliftYoneda.{w}.map (L.liftExtFrom Γ A) ≫ uliftYoneda.{w}.map (M₀.proj Γ A) ≫
    a.val ≫ L.liftTmMor = uliftYoneda.{w}.map (M₁.proj Γ (L.liftTy A)) ≫ a.val ≫ L.liftTmMor
  rw [← Category.assoc, ← Functor.map_comp, L.liftExtFrom_proj]

/-- Canonical context-comparison morphism `ι₁.basedCtx (L.liftTm a) ⟶ ι₀.basedCtx a`. -/
@[expose] noncomputable def CumulativeLift.liftBasedCtxMor
    {M₀ M₁ : NaturalModel.{w, v, u} C} (L : CumulativeLift M₀ M₁)
    (ι₀ : M₀.IdFormation) (ι₁ : M₁.IdFormation) {Γ : C} {A : M₀.Ty Γ} (a : M₀.Tm Γ A)
    (hFam : M₁.wkTy (L.liftExtFrom Γ A) (L.liftTy (ι₀.basedFam a)) = ι₁.basedFam (L.liftTm a)) :
    ι₁.basedCtx (L.liftTm a) ⟶ ι₀.basedCtx a :=
  M₁.castExt hFam.symm ≫ M₁.liftSub (L.liftExtFrom Γ A) (L.liftTy (ι₀.basedFam a)) ≫
    L.liftExtFrom (M₀.ext Γ A) (ι₀.basedFam a)

/-- Compatibility of `liftBasedCtxMor` with the reflexivity section `basedSub a a (refl a)`. -/
lemma CumulativeLift.wkTy_basedSub_liftBasedCtxMor
    {M₀ M₁ : NaturalModel.{w, v, u} C} (L : CumulativeLift M₀ M₁)
    (ι₀ : M₀.IdFormation) (ι₁ : M₁.IdFormation) {Γ : C} {A : M₀.Ty Γ} (a : M₀.Tm Γ A)
    (P : M₀.Ty (ι₀.basedCtx a))
    (hFam : M₁.wkTy (L.liftExtFrom Γ A) (L.liftTy (ι₀.basedFam a)) = ι₁.basedFam (L.liftTm a))
    (hRefl : (L.liftTm (ι₀.refl a)).val = (ι₁.refl (L.liftTm a)).val) :
    L.liftTy (M₀.wkTy (ι₀.basedSub a a (ι₀.refl a)) P) =
      M₁.wkTy (ι₁.basedSub (L.liftTm a) (L.liftTm a) (ι₁.refl (L.liftTm a)))
        (M₁.wkTy (L.liftBasedCtxMor ι₀ ι₁ a hFam) (L.liftTy P)) := by
  rw [← M₁.wkTy_comp, L.liftTy_wk]
  have hproj : (ι₁.basedSub (L.liftTm a) (L.liftTm a) (ι₁.refl (L.liftTm a)) ≫
      L.liftBasedCtxMor ι₀ ι₁ a hFam) ≫ M₀.proj (M₀.ext Γ A) (ι₀.basedFam a) =
      ι₀.basedSub a a (ι₀.refl a) ≫ M₀.proj (M₀.ext Γ A) (ι₀.basedFam a) := by
    simp only [CumulativeLift.liftBasedCtxMor, Category.assoc, L.liftExtFrom_proj, M₁.liftSub_proj,
      M₁.castExt_proj_assoc, ι₁.basedSub_proj_assoc, L.sec_liftExtFrom, ι₀.basedSub_proj]
  refine congrArg (fun ρ ↦ L.liftTy (M₀.wkTy ρ P)) (M₀.ext_hom hproj ?_).symm
  refine L.isPullback_lift.hom_ext ?_ ?_
  · simp only [CumulativeLift.liftBasedCtxMor, Functor.map_comp, Category.assoc,
      L.liftExtFrom_var_val, M₁.liftSub_var_val, M₁.castExt_var_val, ι₁.basedSub_var_val]
    rw [← Category.assoc, ι₀.basedSub_var_val, ← L.liftTm_val, hRefl]
  · rw [Category.assoc, (M₀.var _ _).over, Category.assoc, (M₀.var _ _).over]
    exact (M₀.wkTy_comp _ _ _).symm.trans
      ((congrArg (fun ρ ↦ M₀.wkTy ρ (ι₀.basedFam a)) hproj).trans (M₀.wkTy_comp _ _ _))

/-- Strict type- and term-level preservation of intensional identity types (`Id`) across `L`. -/
structure CumulativeId {M₀ M₁ : NaturalModel.{w, v, u} C} (L : CumulativeLift M₀ M₁)
    (ι₀ : M₀.IdStructure) (ι₁ : M₁.IdStructure) : Prop where
  /-- `L.liftTy` commutes strictly with identity type formation. -/
  liftTy_idTy {Γ : C} (A : M₀.Ty Γ) (a b : M₀.Tm Γ A) :
    L.liftTy (ι₀.idTy A a b) = ι₁.idTy (L.liftTy A) (L.liftTm a) (L.liftTm b)
  /-- `L.liftTm` commutes strictly with `refl`. -/
  liftTm_refl_val {Γ : C} {A : M₀.Ty Γ} (a : M₀.Tm Γ A) :
    (L.liftTm (ι₀.refl a)).val = (ι₁.refl (L.liftTm a)).val
  /-- `L.liftTm` commutes strictly with based path induction (`indId`). -/
  liftTm_indId_val {Γ : C} {A : M₀.Ty Γ} (a : M₀.Tm Γ A)
      (P : M₀.Ty (ι₀.basedCtx a))
      (d : M₀.Tm Γ (M₀.wkTy (ι₀.basedSub a a (ι₀.refl a)) P))
      (x : M₀.Tm Γ A) (p : M₀.Tm Γ (ι₀.idTy A a x)) :
    (L.liftTm (ι₀.indId a P d x p)).val =
      (ι₁.indId (L.liftTm a)
        (M₁.wkTy (L.liftBasedCtxMor ι₀.toIdFormation ι₁.toIdFormation a
          (L.liftTy_basedFam ι₀.toIdFormation ι₁.toIdFormation a (liftTy_idTy _ _ _)))
          (L.liftTy P))
        ((L.liftTm d).cast (L.wkTy_basedSub_liftBasedCtxMor ι₀.toIdFormation
          ι₁.toIdFormation a P _ (liftTm_refl_val a)))
        (L.liftTm x) ((L.liftTm p).cast (liftTy_idTy A a x))).val

/-- Bundled strict type- and term-level compatibility of `Π`, `Σ`, and `Id` connectives across a
cumulative lift `L : CumulativeLift M₀ M₁` (non-degenerate witness in `SetModelClosure.lean`). -/
structure CumulativeConnectives {M₀ M₁ : NaturalModel.{w, v, u} C}
    (L : CumulativeLift M₀ M₁)
    (π₀ : M₀.PiStructure) (ς₀ : M₀.SigmaStructure) (ι₀ : M₀.IdStructure)
    (π₁ : M₁.PiStructure) (ς₁ : M₁.SigmaStructure) (ι₁ : M₁.IdStructure) : Prop
    extends CumulativePi L π₀ π₁, CumulativeSigma L ς₀ ς₁, CumulativeId L ι₀ ι₁

end CumulativeUniverse

end NaturalModel

end PaperLib.CategoryTheory
