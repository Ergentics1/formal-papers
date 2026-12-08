module

public import PaperLib.CategoryTheory.CategoricalLogic.CategoryWithFamilies.UnivalentUniverse

/-!
# Homotopy Pushout Universal Property, Locality, and Cumulative Base Connectives

This module extends the internal homotopy type-theoretic structures on natural models with:
* the **non-dependent** internal universal property of homotopy pushouts (`HomotopyPushoutUP`,
  HoTT Book §6.8, Def. 6.8.1 & Lemma 6.8.2 — `Nonempty`-truncated existence of a
  bi-invertibility witness (section and retraction) for `coconeMap`, as opposed to a dependent HIT
  elimination schema as in Lumsdaine–Shulman 2020);
* internal locality/orthogonality predicates (`isMapLocalTy`, `isFamLocalTy`,
  Rijke–Shulman–Spitters 2020, Def. 2.1) with their substitution-stability laws;
* modular per-connective strict type- and term-level cumulative lift preservation
  (`CumulativeEmpty`, `CumulativeUnit`, `CumulativeBool`, `CumulativeCoprod`, `CumulativeNat`,
  `CumulativePushout`, following Kapulkin–Lumsdaine 2021, Def. 1.4.14 & Thm. 1.4.15);
* the abstract univalence obstruction theorems (`eq_idEquiv_of_isUnivalent_eqReflection` and
  `eq_idFunc_of_isUnivalent_eqReflection`, inspired by HoTT Book Example 3.1.9; cf.
  Hofmann–Streicher 1998).

## Main definitions

* `PaperLib.CategoryTheory.NaturalModel.isEquivOfStrictInv`, `involIsEquiv`, `involEquiv`:
  internal bi-invertibility witnesses from strict two-sided inverses and involutions.
* `PaperLib.CategoryTheory.NaturalModel.whiskerLeftHtpy`, `coconeTy`, `mkCocone`, `coconeMap`,
  `HomotopyPushoutFormation`, `HomotopyPushoutUP`: internal cocone types, postcomposition map,
  substitution-natural cocone data, and non-dependent homotopy pushout universal property.
* `PaperLib.CategoryTheory.NaturalModel.isMapLocalTy`, `isFamLocalTy`: internal locality
  predicates for single maps and indexed families of maps.
* `PaperLib.CategoryTheory.NaturalModel.CumulativeLift.liftExtCast`, `CumulativeEmpty`,
  `CumulativeUnit`, `CumulativeBool`, `CumulativeCoprod`, `CumulativeNat`, `CumulativePushout`:
  strict cumulative compatibility for base connectives and pushout universal-property structures.

## Main results

* `PaperLib.CategoryTheory.NaturalModel.PiStructure.compFunc_assoc`, `fst_isEquivOfStrictInv`,
  `snd_isEquivOfStrictInv`, `fst_involEquiv`, `app_whiskerLeftHtpy`, `fst_mkCocone`,
  `snd_mkCocone_val`, `coconeTy_wk`, `fst_cocone_wk`, `fst_appArr_coconeMap_wk`,
  `isMapLocalTy_wk`, `isFamLocalTy_wk`, `CumulativeUnit.liftTm_star`: associativity of internal
  composition, cocone and locality substitution laws, and automatic unit preservation.
* `PaperLib.CategoryTheory.NaturalModel.eq_idEquiv_of_isUnivalent_eqReflection`,
  `PaperLib.CategoryTheory.NaturalModel.eq_idFunc_of_isUnivalent_eqReflection`: in any univalent
  lift whose universe loop space is subsingleton and whose identity types over `L.el c ≃ L.el c`
  reflect term equality, every self-equivalence equals `idEquiv` and every strict involution equals
  `idFunc`.

## Implementation notes

* **Non-dependent universal property (not a dependent HIT)**: `HomotopyPushoutUP.isPushout`
  asserts `Nonempty`-truncated existence of an internal equivalence witness for `coconeMap` per
  context `Γ` and target `Y`. There is no chosen recursor (hence no substitution-stability axiom
  for the inverse), and point/path computation rules hold only propositionally inside the section
  homotopy. Contrast with dependent HIT elimination schemas in Lumsdaine–Shulman (2020).
* **Span legs & `.val`-level equalities**: Span legs are internal function terms `f : S → A`,
  `g : S → B`; term-preservation laws are stated on `.val` (equivalent to typed equations via
  `Tm.ext`).
* **Witnesses**: Non-degenerate witnesses of `HomotopyPushoutUP` (0-truncated set quotient pushouts,
  together with a counterexample showing a non-pushout cocone fails `isPushout`) are constructed in
  `SetModelUniverse.lean`, and non-degenerate witnesses of all six `Cumulative*` structures are
  constructed in `SetModelBase.lean`.

## References

* The Univalent Foundations Program, *Homotopy Type Theory: Univalent Foundations of Mathematics*,
  Institute for Advanced Study, Princeton, NJ, 2013, §6.8 (Def. 6.8.1, Lemma 6.8.2) &
  Example 3.1.9, arXiv:1308.0729.
* K. Kapulkin and P. LeFanu Lumsdaine, *The simplicial model of Univalent Foundations (after
  Voevodsky)*, JEMS **23** (2021), no. 6, 2071–2126, Def. 1.4.14 & Thm. 1.4.15,
  doi:10.4171/JEMS/1050.
* P. LeFanu Lumsdaine and M. Shulman, *Semantics of higher inductive types*, Math. Proc. Cambridge
  Philos. Soc. **169** (2020), no. 1, 159–208, doi:10.1017/s030500411900015x, arXiv:1705.07088.
* E. Rijke, M. Shulman, and B. Spitters, *Modalities in homotopy type theory*, Log. Methods
  Comput. Sci. **16** (2020), no. 1, Paper No. 2, Def. 2.1, doi:10.23638/LMCS-16(1:2)2020.
* M. Hofmann and T. Streicher, *The groupoid interpretation of type theory*, in *Twenty-Five Years
  of Constructive Type Theory*, Oxford Logic Guides **36**, Oxford University Press, 1998,
  pp. 83–111, doi:10.1093/oso/9780198501275.003.0008.
* S. Awodey, *Natural models of homotopy type theory*, Math. Structures Comput. Sci. **28**
  (2018), 241–286, doi:10.1017/s0960129516000268, arXiv:1406.3219v4.
-/

public section

open CategoryTheory

namespace PaperLib.CategoryTheory

universe w v u

namespace NaturalModel

section PushoutAndLocality

variable {C : Type u} [Category.{v} C] {M : NaturalModel.{w, v, u} C}

/-- Strict associativity of internal function composition `compFunc`. -/
@[simp, grind =] lemma PiStructure.compFunc_assoc (π : M.PiStructure) {Γ : C} {A B D E : M.Ty Γ}
    (h : M.Tm Γ (π.arr D E)) (g : M.Tm Γ (π.arr B D)) (f : M.Tm Γ (π.arr A B)) :
    π.compFunc (π.compFunc h g) f = π.compFunc h (π.compFunc g f) := by
  have hext : ∀ u₁ u₂ : M.Tm Γ (π.arr A E),
      π.appArr ((u₁.wk (M.proj Γ A)).cast (π.arr_wk (M.proj Γ A) A E)) (M.var Γ A) =
      π.appArr ((u₂.wk (M.proj Γ A)).cast (π.arr_wk (M.proj Γ A) A E)) (M.var Γ A) → u₁ = u₂ := by
    intro u₁ u₂ huv
    rw [π.appArr_wk_var, π.appArr_wk_var] at huv
    exact (π.equiv A (M.wkTy (M.proj Γ A) E)).injective huv
  apply hext
  simp only [π.compFunc_wk, π.appArr_compFunc]

private lemma fst_sigma_val_congr (ς : M.SigmaStructure) {Γ : C} {U₁ U₂ : M.Ty Γ} (eU : U₁ = U₂)
    {V₁ : M.Ty (M.ext Γ U₁)} {V₂ : M.Ty (M.ext Γ U₂)} (eV : V₁ = M.wkTy (M.castExt eU) V₂)
    {q₁ : M.Tm Γ (ς.sigma U₁ V₁)} {q₂ : M.Tm Γ (ς.sigma U₂ V₂)} (hq : q₁.val = q₂.val) :
    (ς.fst q₁).val = (ς.fst q₂).val := by
  subst eU
  rw [M.castExt_rfl, M.wkTy_id] at eV
  subst eV
  cases Tm.ext hq
  rfl

private lemma snd_sigma_val_congr (ς : M.SigmaStructure) {Γ : C} {U₁ U₂ : M.Ty Γ} (eU : U₁ = U₂)
    {V₁ : M.Ty (M.ext Γ U₁)} {V₂ : M.Ty (M.ext Γ U₂)} (eV : V₁ = M.wkTy (M.castExt eU) V₂)
    {q₁ : M.Tm Γ (ς.sigma U₁ V₁)} {q₂ : M.Tm Γ (ς.sigma U₂ V₂)} (hq : q₁.val = q₂.val) :
    (ς.snd q₁).val = (ς.snd q₂).val := by
  subst eU
  rw [M.castExt_rfl, M.wkTy_id] at eV
  subst eV
  cases Tm.ext hq
  rfl

/-- Congruence of `fstProd` on `.val` across equal product types and term values. -/
lemma SigmaStructure.fstProd_val_congr (ς : M.SigmaStructure) {Γ : C}
    {X₁ X₂ Y₁ Y₂ : M.Ty Γ} (eX : X₁ = X₂) (eY : Y₁ = Y₂)
    {p₁ : M.Tm Γ (ς.prod X₁ Y₁)} {p₂ : M.Tm Γ (ς.prod X₂ Y₂)} (hp : p₁.val = p₂.val) :
    (ς.fstProd p₁).val = (ς.fstProd p₂).val := by
  subst eX eY
  cases Tm.ext hp
  rfl

/-- Congruence of `sndProd` on `.val` across equal product types and term values. -/
lemma SigmaStructure.sndProd_val_congr (ς : M.SigmaStructure) {Γ : C}
    {X₁ X₂ Y₁ Y₂ : M.Ty Γ} (eX : X₁ = X₂) (eY : Y₁ = Y₂)
    {p₁ : M.Tm Γ (ς.prod X₁ Y₁)} {p₂ : M.Tm Γ (ς.prod X₂ Y₂)} (hp : p₁.val = p₂.val) :
    (ς.sndProd p₁).val = (ς.sndProd p₂).val := by
  subst eX eY
  cases Tm.ext hp
  rfl

/-- Substitution stability of `fstProd` on `.val`. -/
lemma SigmaStructure.fstProd_wk_val (ς : M.SigmaStructure) {Δ Γ : C} (σ : Δ ⟶ Γ)
    {X Y : M.Ty Γ} (p : M.Tm Γ (ς.prod X Y)) :
    uliftYoneda.{w}.map σ ≫ (ς.fstProd p).val =
      (ς.fstProd ((p.wk σ).cast (ς.prod_wk σ X Y))).val :=
  (ς.fst_wk_val σ X (M.wkTy (M.proj Γ X) Y) p).trans
    (fst_sigma_val_congr ς rfl (by rw [M.castExt_rfl, M.wkTy_id, M.wkTy_liftSub_proj]) rfl)

/-- Substitution stability of `sndProd` on `.val`. -/
lemma SigmaStructure.sndProd_wk_val (ς : M.SigmaStructure) {Δ Γ : C} (σ : Δ ⟶ Γ)
    {X Y : M.Ty Γ} (p : M.Tm Γ (ς.prod X Y)) :
    uliftYoneda.{w}.map σ ≫ (ς.sndProd p).val =
      (ς.sndProd ((p.wk σ).cast (ς.prod_wk σ X Y))).val :=
  (ς.snd_wk_val σ X (M.wkTy (M.proj Γ X) Y) p).trans
    (snd_sigma_val_congr ς rfl (by rw [M.castExt_rfl, M.wkTy_id, M.wkTy_liftSub_proj]) rfl)

/-- Any internal map `f : A → B` with a strict two-sided inverse `g : B → A` is internally
bi-invertible (`isEquiv(f)`). -/
def isEquivOfStrictInv (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Γ : C} {A B : M.Ty Γ} (f : M.Tm Γ (π.arr A B)) (g : M.Tm Γ (π.arr B A))
    (hsec : π.compFunc f g = π.idFunc B) (hretr : π.compFunc g f = π.idFunc A) :
    M.Tm Γ (isEquivTy π ς ι f) :=
  let pBA := M.proj Γ (π.arr B A)
  have hsecEq : M.wkTy (M.sec g) (htpyArr π ι (π.compFunc ((f.wk pBA).cast (π.arr_wk pBA A B))
      ((M.var Γ (π.arr B A)).cast (π.arr_wk pBA B A))) (π.idFunc (M.wkTy pBA B))) =
      htpyArr π ι (π.idFunc B) (π.idFunc B) := by
    rw [htpyArr_wk]
    refine htpyArr_congr π ι (M.wkTy_sec_proj g B) (M.wkTy_sec_proj g B) ?_ ?_
    · rw [Tm.cast_val, Tm.wk_val, π.compFunc_wk_val]
      exact (π.compFunc_val_congr (M.wkTy_sec_proj g B) (M.wkTy_sec_proj g A) (M.wkTy_sec_proj g B)
        (M.wk_sec_proj_val g f.val)
        (by rw [Tm.cast_val, Tm.wk_val, Tm.cast_val, M.sec_var_val])).trans (congrArg Tm.val hsec)
    · rw [Tm.cast_val, Tm.wk_val, π.idFunc_wk_val]
      exact π.idFunc_val_congr (M.wkTy_sec_proj g B)
  have hretrEq : M.wkTy (M.sec g) (htpyArr π ι (π.compFunc ((M.var Γ (π.arr B A)).cast
      (π.arr_wk pBA B A)) ((f.wk pBA).cast (π.arr_wk pBA A B))) (π.idFunc (M.wkTy pBA A))) =
      htpyArr π ι (π.idFunc A) (π.idFunc A) := by
    rw [htpyArr_wk]
    refine htpyArr_congr π ι (M.wkTy_sec_proj g A) (M.wkTy_sec_proj g A) ?_ ?_
    · rw [Tm.cast_val, Tm.wk_val, π.compFunc_wk_val]
      exact (π.compFunc_val_congr (M.wkTy_sec_proj g A) (M.wkTy_sec_proj g B) (M.wkTy_sec_proj g A)
        (by rw [Tm.cast_val, Tm.wk_val, Tm.cast_val, M.sec_var_val])
        (M.wk_sec_proj_val g f.val)).trans (congrArg Tm.val hretr)
    · rw [Tm.cast_val, Tm.wk_val, π.idFunc_wk_val]
      exact π.idFunc_val_congr (M.wkTy_sec_proj g A)
  ς.pairProd (ς.pair g ((reflHtpy π ι (π.idFunc B)).cast hsecEq.symm))
    (ς.pair g ((reflHtpy π ι (π.idFunc A)).cast hretrEq.symm))

/-- The section function packaged by `isEquivOfStrictInv f g` is `g`. -/
@[simp, grind =] lemma fst_isEquivOfStrictInv (π : M.PiStructure) (ς : M.SigmaStructure)
    (ι : M.IdStructure) {Γ : C} {A B : M.Ty Γ} (f : M.Tm Γ (π.arr A B)) (g : M.Tm Γ (π.arr B A))
    (hsec : π.compFunc f g = π.idFunc B) (hretr : π.compFunc g f = π.idFunc A) :
    ς.fst (ς.fstProd (isEquivOfStrictInv π ς ι f g hsec hretr)) = g := by
  exact (congrArg ς.fst (ς.fstProd_pairProd _ _)).trans (ς.fst_pair _ _)

/-- The retraction function packaged by `isEquivOfStrictInv f g` is `g`. -/
@[simp, grind =] lemma snd_isEquivOfStrictInv (π : M.PiStructure) (ς : M.SigmaStructure)
    (ι : M.IdStructure) {Γ : C} {A B : M.Ty Γ} (f : M.Tm Γ (π.arr A B)) (g : M.Tm Γ (π.arr B A))
    (hsec : π.compFunc f g = π.idFunc B) (hretr : π.compFunc g f = π.idFunc A) :
    ς.fst (ς.sndProd (isEquivOfStrictInv π ς ι f g hsec hretr)) = g := by
  exact (congrArg ς.fst (ς.sndProd_pairProd _ _)).trans (ς.fst_pair _ _)

/-- Every self-inverse endomorphism `f : A → A` (`f ∘ f = id_A`) is internally bi-invertible. -/
def involIsEquiv (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Γ : C} {A : M.Ty Γ} (f : M.Tm Γ (π.arr A A))
    (hinv : π.compFunc f f = π.idFunc A) : M.Tm Γ (isEquivTy π ς ι f) :=
  isEquivOfStrictInv π ς ι f f hinv hinv

/-- Self-equivalence `(f, involIsEquiv f hinv) : A ≃ A` induced by an involution `f ∘ f = id_A`. -/
@[expose] def involEquiv (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Γ : C} {A : M.Ty Γ} (f : M.Tm Γ (π.arr A A))
    (hinv : π.compFunc f f = π.idFunc A) : M.Tm Γ (equivTy π ς ι A A) :=
  have heq : M.wkTy (M.sec f)
      (isEquivTy π ς ι ((M.var Γ (π.arr A A)).cast (π.arr_wk (M.proj Γ (π.arr A A)) A A))) =
      isEquivTy π ς ι f := by
    rw [isEquivTy_wk]
    exact isEquivTy_congr π ς ι (M.wkTy_sec_proj f A) (M.wkTy_sec_proj f A)
      (by rw [Tm.cast_val, Tm.wk_val, Tm.cast_val, M.sec_var_val])
  ς.pair f ((involIsEquiv π ς ι f hinv).cast heq.symm)

/-- The underlying function of `involEquiv f hinv` is `f`. -/
@[simp, grind =] lemma fst_involEquiv (π : M.PiStructure) (ς : M.SigmaStructure)
    (ι : M.IdStructure) {Γ : C} {A : M.Ty Γ} (f : M.Tm Γ (π.arr A A))
    (hinv : π.compFunc f f = π.idFunc A) : ς.fst (involEquiv π ς ι f hinv) = f := ς.fst_pair _ _

/-- Left whiskering `h · H : (h ∘ u) ~ (h ∘ v)` of a homotopy `H : u ~ v` by `h : X → Y`. -/
def whiskerLeftHtpy (π : M.PiStructure) (ι : M.IdStructure) {Γ : C}
    {S X Y : M.Ty Γ} (h : M.Tm Γ (π.arr X Y)) {u v : M.Tm Γ (π.arr S X)}
    (H : M.Tm Γ (htpyArr π ι u v)) : M.Tm Γ (htpyArr π ι (π.compFunc h u) (π.compFunc h v)) :=
  let pS := M.proj Γ S
  let hWk := (h.wk pS).cast (π.arr_wk pS X Y)
  have happ : ∀ k : M.Tm Γ (π.arr S X), π.appArr hWk (π.app k) = π.app (π.compFunc h k) :=
    fun k ↦ by rw [π.app_compFunc, π.appArr_wk_var]
  π.lam ((apMap π ι hWk (π.app H)).cast (by rw [happ u, happ v]))

/-- Uncurrying `whiskerLeftHtpy h H` applies `apMap` of the weakened `h` to `π.app H`. -/
@[simp, grind =] lemma app_whiskerLeftHtpy (π : M.PiStructure) (ι : M.IdStructure) {Γ : C}
    {S X Y : M.Ty Γ} (h : M.Tm Γ (π.arr X Y)) {u v : M.Tm Γ (π.arr S X)}
    (H : M.Tm Γ (htpyArr π ι u v)) :
    π.app (whiskerLeftHtpy π ι h H) =
      (apMap π ι ((h.wk (M.proj Γ S)).cast (π.arr_wk (M.proj Γ S) X Y)) (π.app H)).cast
        (congrArg₂ (ι.idTy (M.wkTy (M.proj Γ S) Y))
          ((congrArg (π.appArr ((h.wk (M.proj Γ S)).cast (π.arr_wk (M.proj Γ S) X Y)))
            (π.appArr_wk_var u).symm).trans (π.app_compFunc h u).symm)
          ((congrArg (π.appArr ((h.wk (M.proj Γ S)).cast (π.arr_wk (M.proj Γ S) X Y)))
            (π.appArr_wk_var v).symm).trans (π.app_compFunc h v).symm)) := by
  rw [whiskerLeftHtpy, π.app_lam]

/-- Internal cocone type
`cocone_{f,g}(X) := Σ (ij : (A → X) × (B → X)), (pr₁ ij ∘ f) ~ (pr₂ ij ∘ g)`
(HoTT Book Def. 6.8.1). -/
@[expose] def coconeTy (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Γ : C} {S A B : M.Ty Γ} (f : M.Tm Γ (π.arr S A)) (g : M.Tm Γ (π.arr S B))
    (X : M.Ty Γ) : M.Ty Γ :=
  let IJ := ς.prod (π.arr A X) (π.arr B X)
  let pIJ := M.proj Γ IJ
  let ijVar := (M.var Γ IJ).cast (ς.prod_wk pIJ (π.arr A X) (π.arr B X))
  let iVar := (ς.fstProd ijVar).cast (π.arr_wk pIJ A X)
  let jVar := (ς.sndProd ijVar).cast (π.arr_wk pIJ B X)
  let fWk := (f.wk pIJ).cast (π.arr_wk pIJ S A)
  let gWk := (g.wk pIJ).cast (π.arr_wk pIJ S B)
  ς.sigma IJ (htpyArr π ι (π.compFunc iVar fWk) (π.compFunc jVar gWk))

/-- Substituting the homotopy fiber of `coconeTy` along `sec ij` yields
`(pr₁ ij ∘ f) ~ (pr₂ ij ∘ g)`. -/
lemma coconeTy_sec_htpy (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Γ : C} {S A B X : M.Ty Γ} (f : M.Tm Γ (π.arr S A)) (g : M.Tm Γ (π.arr S B))
    (ij : M.Tm Γ (ς.prod (π.arr A X) (π.arr B X))) :
    M.wkTy (M.sec ij) (htpyArr π ι
      (π.compFunc
        ((ς.fstProd ((M.var Γ (ς.prod (π.arr A X) (π.arr B X))).cast
          (ς.prod_wk (M.proj Γ (ς.prod (π.arr A X) (π.arr B X))) (π.arr A X) (π.arr B X)))).cast
          (π.arr_wk (M.proj Γ (ς.prod (π.arr A X) (π.arr B X))) A X))
        ((f.wk (M.proj Γ (ς.prod (π.arr A X) (π.arr B X)))).cast
          (π.arr_wk (M.proj Γ (ς.prod (π.arr A X) (π.arr B X))) S A)))
      (π.compFunc
        ((ς.sndProd ((M.var Γ (ς.prod (π.arr A X) (π.arr B X))).cast
          (ς.prod_wk (M.proj Γ (ς.prod (π.arr A X) (π.arr B X))) (π.arr A X) (π.arr B X)))).cast
          (π.arr_wk (M.proj Γ (ς.prod (π.arr A X) (π.arr B X))) B X))
        ((g.wk (M.proj Γ (ς.prod (π.arr A X) (π.arr B X)))).cast
          (π.arr_wk (M.proj Γ (ς.prod (π.arr A X) (π.arr B X))) S B)))) =
      htpyArr π ι (π.compFunc (ς.fstProd ij) f) (π.compFunc (ς.sndProd ij) g) := by
  let IJ := ς.prod (π.arr A X) (π.arr B X)
  let pIJ := M.proj Γ IJ
  let ijVar := (M.var Γ IJ).cast (ς.prod_wk pIJ (π.arr A X) (π.arr B X))
  rw [htpyArr_wk]
  refine htpyArr_congr π ι (M.wkTy_sec_proj ij S) (M.wkTy_sec_proj ij X) ?_ ?_
  · rw [Tm.cast_val, Tm.wk_val, π.compFunc_wk_val]
    exact π.compFunc_val_congr (M.wkTy_sec_proj ij S) (M.wkTy_sec_proj ij A) (M.wkTy_sec_proj ij X)
      ((ς.fstProd_wk_val (M.sec ij) ijVar).trans (ς.fstProd_val_congr (M.wkTy_sec_proj ij _)
        (M.wkTy_sec_proj ij _) (M.sec_var_val ij)))
      (M.wk_sec_proj_val ij f.val)
  · rw [Tm.cast_val, Tm.wk_val, π.compFunc_wk_val]
    exact π.compFunc_val_congr (M.wkTy_sec_proj ij S) (M.wkTy_sec_proj ij B) (M.wkTy_sec_proj ij X)
      ((ς.sndProd_wk_val (M.sec ij) ijVar).trans (ς.sndProd_val_congr (M.wkTy_sec_proj ij _)
        (M.wkTy_sec_proj ij _) (M.sec_var_val ij)))
      (M.wk_sec_proj_val ij g.val)

/-- Assemble a cocone `(i : A → X, j : B → X, H : i ∘ f ~ j ∘ g)` into a term of `coconeTy`. -/
def mkCocone (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Γ : C} {S A B X : M.Ty Γ} (f : M.Tm Γ (π.arr S A)) (g : M.Tm Γ (π.arr S B))
    (i : M.Tm Γ (π.arr A X)) (j : M.Tm Γ (π.arr B X))
    (H : M.Tm Γ (htpyArr π ι (π.compFunc i f) (π.compFunc j g))) : M.Tm Γ (coconeTy π ς ι f g X) :=
  let ij := ς.pairProd i j
  ς.pair ij (H.cast ((coconeTy_sec_htpy π ς ι f g ij).trans
    (by rw [ς.fstProd_pairProd, ς.sndProd_pairProd])).symm)

/-- The leg pair of `mkCocone f g i j H` is `ς.pairProd i j`. -/
@[simp, grind =] lemma fst_mkCocone (π : M.PiStructure) (ς : M.SigmaStructure)
    (ι : M.IdStructure) {Γ : C} {S A B X : M.Ty Γ} (f : M.Tm Γ (π.arr S A))
    (g : M.Tm Γ (π.arr S B)) (i : M.Tm Γ (π.arr A X)) (j : M.Tm Γ (π.arr B X))
    (H : M.Tm Γ (htpyArr π ι (π.compFunc i f) (π.compFunc j g))) :
    ς.fst (mkCocone π ς ι f g i j H) = ς.pairProd i j := by
  exact ς.fst_pair _ _

/-- The underlying morphism of the homotopy component of `mkCocone f g i j H` is `H.val`. -/
@[simp, grind =] lemma snd_mkCocone_val (π : M.PiStructure) (ς : M.SigmaStructure)
    (ι : M.IdStructure) {Γ : C} {S A B X : M.Ty Γ} (f : M.Tm Γ (π.arr S A))
    (g : M.Tm Γ (π.arr S B)) (i : M.Tm Γ (π.arr A X)) (j : M.Tm Γ (π.arr B X))
    (H : M.Tm Γ (htpyArr π ι (π.compFunc i f) (π.compFunc j g))) :
    (ς.snd (mkCocone π ς ι f g i j H)).val = H.val := by
  exact ς.snd_pair_val _ _

private lemma coconeTy_wk_body (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Δ Γ : C} (σ : Δ ⟶ Γ) {S A B : M.Ty Γ} (f : M.Tm Γ (π.arr S A)) (g : M.Tm Γ (π.arr S B))
    (X : M.Ty Γ) :
    let IJ := ς.prod (π.arr A X) (π.arr B X)
    let hIJ : M.wkTy σ IJ = ς.prod (π.arr (M.wkTy σ A) (M.wkTy σ X))
        (π.arr (M.wkTy σ B) (M.wkTy σ X)) := by rw [ς.prod_wk, π.arr_wk, π.arr_wk]
    M.wkTy (M.liftSub σ IJ) (htpyArr π ι
      (π.compFunc ((ς.fstProd ((M.var Γ IJ).cast (ς.prod_wk _ _ _))).cast (π.arr_wk _ A X))
        ((f.wk _).cast (π.arr_wk _ S A)))
      (π.compFunc ((ς.sndProd ((M.var Γ IJ).cast (ς.prod_wk _ _ _))).cast (π.arr_wk _ B X))
        ((g.wk _).cast (π.arr_wk _ S B)))) =
    M.wkTy (M.castExt hIJ) (htpyArr π ι
      (π.compFunc ((ς.fstProd ((M.var Δ _).cast (ς.prod_wk _ _ _))).cast (π.arr_wk _ _ _))
        ((((f.wk σ).cast (π.arr_wk σ S A)).wk _).cast (π.arr_wk _ _ _)))
      (π.compFunc ((ς.sndProd ((M.var Δ _).cast (ς.prod_wk _ _ _))).cast (π.arr_wk _ _ _))
        ((((g.wk σ).cast (π.arr_wk σ S B)).wk _).cast (π.arr_wk _ _ _)))) := by
  intro IJ hIJ
  rw [htpyArr_wk, htpyArr_wk]
  have hL (Z : M.Ty Γ) := M.wkTy_liftSub_proj_eq_castExt σ hIJ Z
  have hArr (Z : M.Ty Γ) := (hL (π.arr Z X)).trans
    (congrArg (fun W ↦ M.wkTy (M.castExt hIJ) (M.wkTy (M.proj Δ _) W)) (π.arr_wk σ Z X))
  refine htpyArr_congr π ι (hL S) (hL X) ?_ ?_
  · rw [Tm.cast_val, Tm.wk_val, π.compFunc_wk_val, Tm.cast_val, Tm.wk_val, π.compFunc_wk_val]
    refine π.compFunc_val_congr (hL S) (hL A) (hL X) ?_
      (by simp only [Tm.cast_val, Tm.wk_val, M.wk_liftSub_proj_val, M.wk_castExt_proj_val])
    exact (ς.fstProd_wk_val (M.liftSub σ IJ) _).trans
      ((ς.fstProd_val_congr (hArr A) (hArr B)
        (by simp only [Tm.cast_val, Tm.wk_val, M.liftSub_var_val, M.castExt_var_val])).trans
        (ς.fstProd_wk_val (M.castExt hIJ) _).symm)
  · rw [Tm.cast_val, Tm.wk_val, π.compFunc_wk_val, Tm.cast_val, Tm.wk_val, π.compFunc_wk_val]
    refine π.compFunc_val_congr (hL S) (hL B) (hL X) ?_
      (by simp only [Tm.cast_val, Tm.wk_val, M.wk_liftSub_proj_val, M.wk_castExt_proj_val])
    exact (ς.sndProd_wk_val (M.liftSub σ IJ) _).trans
      ((ς.sndProd_val_congr (hArr A) (hArr B)
        (by simp only [Tm.cast_val, Tm.wk_val, M.liftSub_var_val, M.castExt_var_val])).trans
        (ς.sndProd_wk_val (M.castExt hIJ) _).symm)

/-- Substitution stability of the internal cocone type `coconeTy`. -/
lemma coconeTy_wk (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Δ Γ : C} (σ : Δ ⟶ Γ) {S A B : M.Ty Γ}
    (f : M.Tm Γ (π.arr S A)) (g : M.Tm Γ (π.arr S B)) (X : M.Ty Γ) :
    M.wkTy σ (coconeTy π ς ι f g X) = coconeTy π ς ι ((f.wk σ).cast (π.arr_wk σ S A))
      ((g.wk σ).cast (π.arr_wk σ S B)) (M.wkTy σ X) := by
  dsimp [coconeTy]
  rw [ς.sigma_wk]
  exact ς.sigma_congr (by rw [ς.prod_wk, π.arr_wk, π.arr_wk]) (coconeTy_wk_body π ς ι σ f g X)

/-- First projection of a substituted cocone agrees with substituting its leg pair. -/
lemma fst_cocone_wk (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Δ Γ : C} (σ : Δ ⟶ Γ) {S A B X : M.Ty Γ}
    (f : M.Tm Γ (π.arr S A)) (g : M.Tm Γ (π.arr S B)) (c : M.Tm Γ (coconeTy π ς ι f g X)) :
    ((ς.fst c).wk σ).cast ((ς.prod_wk σ (π.arr A X) (π.arr B X)).trans
        (congrArg₂ ς.prod (π.arr_wk σ A X) (π.arr_wk σ B X))) =
      ς.fst ((c.wk σ).cast (coconeTy_wk π ς ι σ f g X)) := by
  ext1
  exact (ς.fst_wk_val σ _ _ c).trans (fst_sigma_val_congr ς
    (by rw [ς.prod_wk, π.arr_wk, π.arr_wk]) (coconeTy_wk_body π ς ι σ f g X) rfl)

private lemma fst_cocone_val_congr (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Γ : C} {S₁ S₂ A₁ A₂ B₁ B₂ Y₁ Y₂ : M.Ty Γ}
    (eS : S₁ = S₂) (eA : A₁ = A₂) (eB : B₁ = B₂) (eY : Y₁ = Y₂)
    {f₁ : M.Tm Γ (π.arr S₁ A₁)} {f₂ : M.Tm Γ (π.arr S₂ A₂)} (ef : f₁.val = f₂.val)
    {g₁ : M.Tm Γ (π.arr S₁ B₁)} {g₂ : M.Tm Γ (π.arr S₂ B₂)} (eg : g₁.val = g₂.val)
    {c₁ : M.Tm Γ (coconeTy π ς ι f₁ g₁ Y₁)} {c₂ : M.Tm Γ (coconeTy π ς ι f₂ g₂ Y₂)}
    (ec : c₁.val = c₂.val) : (ς.fst c₁).val = (ς.fst c₂).val := by
  subst eS eA eB eY
  cases Tm.ext ef
  cases Tm.ext eg
  cases Tm.ext ec
  rfl

/-- Postcomposition map `coconeMap : (X → Y) → cocone_{f,g}(Y)` sending
`h ↦ (h ∘ i, h ∘ j, h · H)` (HoTT Book Lemma 6.8.2). -/
@[expose] def coconeMap (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Γ : C} {S A B X : M.Ty Γ} (f : M.Tm Γ (π.arr S A)) (g : M.Tm Γ (π.arr S B))
    (i : M.Tm Γ (π.arr A X)) (j : M.Tm Γ (π.arr B X))
    (H : M.Tm Γ (htpyArr π ι (π.compFunc i f) (π.compFunc j g))) (Y : M.Ty Γ) :
    M.Tm Γ (π.arr (π.arr X Y) (coconeTy π ς ι f g Y)) :=
  let pXY := M.proj Γ (π.arr X Y)
  let hVar := (M.var Γ (π.arr X Y)).cast (π.arr_wk pXY X Y)
  let fWk := (f.wk pXY).cast (π.arr_wk pXY S A)
  let gWk := (g.wk pXY).cast (π.arr_wk pXY S B)
  let iWk := (i.wk pXY).cast (π.arr_wk pXY A X)
  let jWk := (j.wk pXY).cast (π.arr_wk pXY B X)
  have hHty : M.wkTy pXY (htpyArr π ι (π.compFunc i f) (π.compFunc j g)) =
      htpyArr π ι (π.compFunc iWk fWk) (π.compFunc jWk gWk) := by
    rw [htpyArr_wk, π.compFunc_wk, π.compFunc_wk]
  have hWhisker : htpyArr π ι (π.compFunc hVar (π.compFunc iWk fWk))
      (π.compFunc hVar (π.compFunc jWk gWk)) =
      htpyArr π ι (π.compFunc (π.compFunc hVar iWk) fWk)
        (π.compFunc (π.compFunc hVar jWk) gWk) := by rw [π.compFunc_assoc, π.compFunc_assoc]
  let body := mkCocone π ς ι fWk gWk (π.compFunc hVar iWk) (π.compFunc hVar jWk)
    ((whiskerLeftHtpy π ι hVar ((H.wk pXY).cast hHty)).cast hWhisker)
  π.lamArr (π.arr X Y) (body.cast (coconeTy_wk π ς ι pXY f g Y).symm)

/-- Extracting the legs of a weakened `coconeMap` applied to `h` yields `(h ∘ i[σ], h ∘ j[σ])`. -/
lemma fst_appArr_coconeMap_wk (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Δ Γ : C} (σ : Δ ⟶ Γ) {S A B X Y : M.Ty Γ} (f : M.Tm Γ (π.arr S A)) (g : M.Tm Γ (π.arr S B))
    (i : M.Tm Γ (π.arr A X)) (j : M.Tm Γ (π.arr B X))
    (H : M.Tm Γ (htpyArr π ι (π.compFunc i f) (π.compFunc j g)))
    (h : M.Tm Δ (π.arr (M.wkTy σ X) (M.wkTy σ Y))) :
    ς.fst ((π.appArr
      (((coconeMap π ς ι f g i j H Y).wk σ).cast (π.arr_wk σ (π.arr X Y) (coconeTy π ς ι f g Y)))
      (h.cast (π.arr_wk σ X Y).symm)).cast (coconeTy_wk π ς ι σ f g Y)) =
      ς.pairProd (π.compFunc h ((i.wk σ).cast (π.arr_wk σ A X)))
        (π.compFunc h ((j.wk σ).cast (π.arr_wk σ B X))) := by
  let pXY := M.proj Γ (π.arr X Y)
  let hVar := (M.var Γ (π.arr X Y)).cast (π.arr_wk pXY X Y)
  let fWk := (f.wk pXY).cast (π.arr_wk pXY S A)
  let gWk := (g.wk pXY).cast (π.arr_wk pXY S B)
  let iWk := (i.wk pXY).cast (π.arr_wk pXY A X)
  let jWk := (j.wk pXY).cast (π.arr_wk pXY B X)
  let body := mkCocone π ς ι fWk gWk (π.compFunc hVar iWk) (π.compFunc hVar jWk)
    ((whiskerLeftHtpy π ι hVar ((H.wk pXY).cast
      (by rw [htpyArr_wk, π.compFunc_wk, π.compFunc_wk]))).cast
      (by rw [π.compFunc_assoc, π.compFunc_assoc]))
  let h' : M.Tm Δ (M.wkTy σ (π.arr X Y)) := h.cast (π.arr_wk σ X Y).symm
  let τ : Δ ⟶ M.ext Γ (π.arr X Y) := M.sec h' ≫ M.liftSub σ (π.arr X Y)
  have hτ_proj : τ ≫ pXY = σ := by
    dsimp [τ, pXY]
    rw [Category.assoc, M.liftSub_proj, ← Category.assoc, M.sec_proj, Category.id_comp]
  have hτ_var : uliftYoneda.{w}.map τ ≫ (M.var Γ (π.arr X Y)).val = h.val := by
    dsimp [τ]
    rw [Functor.map_comp, Category.assoc, M.liftSub_var_val, M.sec_var_val]
    rfl
  have hτ_val : ∀ {F : Cᵒᵖ ⥤ Type (max w v)} (t : uliftYoneda.{w}.obj Γ ⟶ F),
      uliftYoneda.{w}.map τ ≫ uliftYoneda.{w}.map pXY ≫ t = uliftYoneda.{w}.map σ ≫ t :=
    fun t ↦ by rw [← Category.assoc, ← Functor.map_comp, hτ_proj]
  have hτ_ty : ∀ Z : M.Ty Γ, M.wkTy τ (M.wkTy pXY Z) = M.wkTy σ Z :=
    fun Z ↦ by rw [← M.wkTy_comp, hτ_proj]
  have happ_val : (π.appArr (((coconeMap π ς ι f g i j H Y).wk σ).cast
      (π.arr_wk σ (π.arr X Y) (coconeTy π ς ι f g Y))) h').val =
      uliftYoneda.{w}.map τ ≫ body.val := by
    refine (π.eval_val_congr (M.wkTy_liftSub_proj σ (π.arr X Y) (coconeTy π ς ι f g Y)).symm
      (f₂ := ((coconeMap π ς ι f g i j H Y).wk σ).cast (π.pi_wk σ _ _)) rfl h').trans ?_
    change uliftYoneda.{w}.map (M.sec h') ≫ (π.equiv _ _ _).val = _
    rw [← π.app_wk_val σ (π.arr X Y) (M.wkTy pXY (coconeTy π ς ι f g Y)), ← Category.assoc,
      ← Functor.map_comp]
    change uliftYoneda.{w}.map τ ≫ (π.app (coconeMap π ς ι f g i j H Y)).val = _
    dsimp only [coconeMap]
    rw [π.app_lamArr, Tm.cast_val]
  have hstep : (ς.fst ((body.wk τ).cast (coconeTy_wk π ς ι τ fWk gWk (M.wkTy pXY Y)))).val =
      (ς.fst ((π.appArr (((coconeMap π ς ι f g i j H Y).wk σ).cast (π.arr_wk σ _ _))
        (h.cast (π.arr_wk σ X Y).symm)).cast (coconeTy_wk π ς ι σ f g Y))).val :=
    fst_cocone_val_congr π ς ι (hτ_ty S) (hτ_ty A) (hτ_ty B) (hτ_ty Y)
      (hτ_val f.val) (hτ_val g.val) happ_val.symm
  ext1
  refine hstep.symm.trans ((congrArg Tm.val (fst_cocone_wk π ς ι τ fWk gWk body)).symm.trans ?_)
  rw [Tm.cast_val, Tm.wk_val, show ς.fst body = ς.pairProd (π.compFunc hVar iWk)
    (π.compFunc hVar jWk) from ς.fst_pair _ _, ς.pairProd_wk_val]
  refine ς.pairProd_val_congr (by rw [π.arr_wk, hτ_ty A, hτ_ty Y])
    (by rw [π.arr_wk, hτ_ty B, hτ_ty Y]) ?_ ?_
  · rw [Tm.wk_val, π.compFunc_wk_val]
    exact π.compFunc_val_congr (hτ_ty A) (hτ_ty X) (hτ_ty Y) hτ_var (hτ_val i.val)
  · rw [Tm.wk_val, π.compFunc_wk_val]
    exact π.compFunc_val_congr (hτ_ty B) (hτ_ty X) (hτ_ty Y) hτ_var (hτ_val j.val)

/-- Substitution-natural homotopy cocone data `(pushout, inl, inr, glue)` over every span
`(f : S → A, g : S → B)` in `M`, prior to imposing the universal property `HomotopyPushoutUP`. -/
structure HomotopyPushoutFormation (M : NaturalModel.{w, v, u} C)
    (π : M.PiStructure) (ι : M.IdStructure) where
  /-- Underlying apex type `pushout f g` of a cocone over `(f : S → A, g : S → B)`. -/
  pushout {Γ : C} {S A B : M.Ty Γ} (f : M.Tm Γ (π.arr S A)) (g : M.Tm Γ (π.arr S B)) : M.Ty Γ
  /-- Substitution stability of `pushout`. -/
  pushout_wk {Δ Γ : C} (σ : Δ ⟶ Γ) {S A B : M.Ty Γ} (f : M.Tm Γ (π.arr S A))
      (g : M.Tm Γ (π.arr S B)) : M.wkTy σ (pushout f g) =
      pushout ((f.wk σ).cast (π.arr_wk σ S A)) ((g.wk σ).cast (π.arr_wk σ S B))
  /-- Left cocone leg `inl : A → pushout f g`. -/
  inl {Γ : C} {S A B : M.Ty Γ} (f : M.Tm Γ (π.arr S A)) (g : M.Tm Γ (π.arr S B)) :
    M.Tm Γ (π.arr A (pushout f g))
  /-- Right cocone leg `inr : B → pushout f g`. -/
  inr {Γ : C} {S A B : M.Ty Γ} (f : M.Tm Γ (π.arr S A)) (g : M.Tm Γ (π.arr S B)) :
    M.Tm Γ (π.arr B (pushout f g))
  /-- Substitution stability of `inl`. -/
  inl_wk_val {Δ Γ : C} (σ : Δ ⟶ Γ) {S A B : M.Ty Γ} (f : M.Tm Γ (π.arr S A))
      (g : M.Tm Γ (π.arr S B)) : uliftYoneda.{w}.map σ ≫ (inl f g).val =
      (inl ((f.wk σ).cast (π.arr_wk σ S A)) ((g.wk σ).cast (π.arr_wk σ S B))).val
  /-- Substitution stability of `inr`. -/
  inr_wk_val {Δ Γ : C} (σ : Δ ⟶ Γ) {S A B : M.Ty Γ} (f : M.Tm Γ (π.arr S A))
      (g : M.Tm Γ (π.arr S B)) : uliftYoneda.{w}.map σ ≫ (inr f g).val =
      (inr ((f.wk σ).cast (π.arr_wk σ S A)) ((g.wk σ).cast (π.arr_wk σ S B))).val
  /-- Canonical homotopy `glue : (inl ∘ f) ~ (inr ∘ g)`. -/
  glue {Γ : C} {S A B : M.Ty Γ} (f : M.Tm Γ (π.arr S A)) (g : M.Tm Γ (π.arr S B)) :
    M.Tm Γ (htpyArr π ι (π.compFunc (inl f g) f) (π.compFunc (inr f g) g))
  /-- Substitution stability of `glue`. -/
  glue_wk_val {Δ Γ : C} (σ : Δ ⟶ Γ) {S A B : M.Ty Γ} (f : M.Tm Γ (π.arr S A))
      (g : M.Tm Γ (π.arr S B)) : uliftYoneda.{w}.map σ ≫ (glue f g).val =
      (glue ((f.wk σ).cast (π.arr_wk σ S A)) ((g.wk σ).cast (π.arr_wk σ S B))).val

/-- Non-dependent internal universal property of homotopy pushouts on `M`
(HoTT Book §6.8, Lemma 6.8.2, whose proof in the book uses function extensionality): for every
context `Γ`, span `(f, g)`, and target `Y : M.Ty Γ`, `coconeMap (inl, inr, glue, Y)` admits an
internal bi-invertibility witness (`Nonempty`).

This encodes the `Nonempty`-truncated non-dependent universal property without a chosen recursor
or strict point computation rules; see Lumsdaine–Shulman (2020) for dependent HIT elimination
schemas. `SetModelUniverse.lean` also proves that a non-pushout cocone fails `isPushout`. -/
structure HomotopyPushoutUP (M : NaturalModel.{w, v, u} C)
    (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    extends M.HomotopyPushoutFormation π ι where
  /-- Non-dependent universal property of `pushout f g` for every target `Y : M.Ty Γ`. -/
  isPushout {Γ : C} {S A B : M.Ty Γ}
      (f : M.Tm Γ (π.arr S A)) (g : M.Tm Γ (π.arr S B)) (Y : M.Ty Γ) :
    Nonempty (M.Tm Γ (isEquivTy π ς ι (coconeMap π ς ι f g (inl f g) (inr f g) (glue f g) Y)))

/-- Internal locality predicate `isLocal_f(X) := isEquiv(precomp(f, X))`
(Rijke–Shulman–Spitters 2020, Def. 2.1). -/
@[expose] def isMapLocalTy (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Γ : C} {A B : M.Ty Γ} (f : M.Tm Γ (π.arr A B)) (X : M.Ty Γ) : M.Ty Γ :=
  isEquivTy π ς ι (precompArr π f X)

/-- Internal locality predicate `Π (i : I), isEquiv(precomp(f_i, X))` for an `I`-indexed family
of maps (Rijke–Shulman–Spitters 2020, Def. 2.1). -/
@[expose] def isFamLocalTy (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Γ : C} {I : M.Ty Γ} {A B : M.Ty (M.ext Γ I)}
    (f : M.Tm (M.ext Γ I) (π.arr A B)) (X : M.Ty Γ) : M.Ty Γ :=
  π.pi I (isMapLocalTy π ς ι f (M.wkTy (M.proj Γ I) X))

/-- Substitution stability of the single-map locality predicate `isMapLocalTy`. -/
lemma isMapLocalTy_wk (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Δ Γ : C} (σ : Δ ⟶ Γ) {A B : M.Ty Γ} (f : M.Tm Γ (π.arr A B)) (X : M.Ty Γ) :
    M.wkTy σ (isMapLocalTy π ς ι f X) =
      isMapLocalTy π ς ι ((f.wk σ).cast (π.arr_wk σ A B)) (M.wkTy σ X) := by
  dsimp [isMapLocalTy]
  rw [isEquivTy_wk]
  exact isEquivTy_congr π ς ι (π.arr_wk σ B X) (π.arr_wk σ A X) (precompArr_wk_val π σ f X)

/-- Substitution stability of the family locality predicate `isFamLocalTy`. -/
lemma isFamLocalTy_wk (π : M.PiStructure) (ς : M.SigmaStructure) (ι : M.IdStructure)
    {Δ Γ : C} (σ : Δ ⟶ Γ) {I : M.Ty Γ} {A B : M.Ty (M.ext Γ I)}
    (f : M.Tm (M.ext Γ I) (π.arr A B)) (X : M.Ty Γ) :
    M.wkTy σ (isFamLocalTy π ς ι f X) =
      isFamLocalTy π ς ι ((f.wk (M.liftSub σ I)).cast (π.arr_wk (M.liftSub σ I) A B))
        (M.wkTy σ X) := by
  dsimp [isFamLocalTy]
  rw [π.pi_wk]
  congr 1
  rw [isMapLocalTy_wk, M.wkTy_liftSub_proj]

end PushoutAndLocality

section CumulativeBase

variable {C : Type u} [Category.{v} C]

/-- Context-comparison morphism `M₁.ext Γ A₁ ⟶ M₀.ext Γ A₀` induced by `h : L.liftTy A₀ = A₁`
and `L.liftExtFrom`. -/
@[expose] noncomputable def CumulativeLift.liftExtCast {M₀ M₁ : NaturalModel.{w, v, u} C}
    (L : CumulativeLift M₀ M₁) {Γ : C} {A₀ : M₀.Ty Γ} {A₁ : M₁.Ty Γ}
    (h : L.liftTy A₀ = A₁) : M₁.ext Γ A₁ ⟶ M₀.ext Γ A₀ :=
  M₁.castExt h.symm ≫ L.liftExtFrom Γ A₀

/-- Pulling back `L.liftTy P` along `M₁.sec a₁ ≫ L.liftExtCast h` agrees with
`L.liftTy (M₀.wkTy (M₀.sec a₀) P)` whenever `(L.liftTm a₀).cast h = a₁`. -/
lemma CumulativeLift.wkTy_sec_liftExtCast {M₀ M₁ : NaturalModel.{w, v, u} C}
    (L : CumulativeLift M₀ M₁) {Γ : C} {A₀ : M₀.Ty Γ} {A₁ : M₁.Ty Γ}
    (h : L.liftTy A₀ = A₁) (P : M₀.Ty (M₀.ext Γ A₀))
    {a₀ : M₀.Tm Γ A₀} {a₁ : M₁.Tm Γ A₁} (ha : (L.liftTm a₀).cast h = a₁) :
    L.liftTy (M₀.wkTy (M₀.sec a₀) P) =
      M₁.wkTy (M₁.sec a₁) (M₁.wkTy (L.liftExtCast h) (L.liftTy P)) := by
  have hsec : M₁.sec a₁ ≫ M₁.castExt h.symm = M₁.sec (L.liftTm a₀) := by
    refine M₁.ext_hom (by simp [Category.assoc]) ?_
    rw [Functor.map_comp, Category.assoc, M₁.castExt_var_val, M₁.sec_var_val, M₁.sec_var_val]
    exact (congrArg Tm.val ha).symm
  rw [liftExtCast, ← M₁.wkTy_comp, ← Category.assoc, hsec, L.sec_liftExtFrom, L.liftTy_wk]

/-- Compatibility of `liftExtCast` with `CoprodFormation.inlSub` for pulling back a motive. -/
lemma CumulativeLift.wkTy_inlSub_liftExtCast {M₀ M₁ : NaturalModel.{w, v, u} C}
    (L : CumulativeLift M₀ M₁) (κ₀ : M₀.CoprodFormation) (κ₁ : M₁.CoprodFormation)
    {Γ : C} {A B : M₀.Ty Γ} (P : M₀.Ty (M₀.ext Γ (κ₀.coprod A B)))
    (hAB : L.liftTy (κ₀.coprod A B) = κ₁.coprod (L.liftTy A) (L.liftTy B))
    (hWk : L.liftTy (κ₀.coprod (M₀.wkTy (M₀.proj Γ A) A) (M₀.wkTy (M₀.proj Γ A) B)) =
      κ₁.coprod (L.liftTy (M₀.wkTy (M₀.proj Γ A) A)) (L.liftTy (M₀.wkTy (M₀.proj Γ A) B)))
    (hinl : (L.liftTm (κ₀.inl (M₀.wkTy (M₀.proj Γ A) B) (M₀.var Γ A))).cast hWk =
      κ₁.inl (L.liftTy (M₀.wkTy (M₀.proj Γ A) B)) (L.liftTm (M₀.var Γ A))) :
    M₁.wkTy (L.liftExtFrom Γ A) (L.liftTy (M₀.wkTy (κ₀.inlSub A B) P)) =
      M₁.wkTy (κ₁.inlSub (L.liftTy A) (L.liftTy B))
        (M₁.wkTy (L.liftExtCast hAB) (L.liftTy P)) := by
  dsimp only [CumulativeLift.liftExtCast]
  rw [← L.liftTy_wk (κ₀.inlSub A B), ← M₁.wkTy_comp, ← M₁.wkTy_comp]
  have hproj : (L.liftExtFrom Γ A ≫ κ₀.inlSub A B) ≫ M₀.proj Γ (κ₀.coprod A B) =
      (κ₁.inlSub (L.liftTy A) (L.liftTy B) ≫ M₁.castExt hAB.symm ≫
        L.liftExtFrom Γ (κ₀.coprod A B)) ≫ M₀.proj Γ (κ₀.coprod A B) := by
    rw [Category.assoc, Category.assoc, Category.assoc, L.liftExtFrom_proj, M₁.castExt_proj]
    change L.liftExtFrom Γ A ≫ M₀.cons (M₀.proj Γ A) _ ≫ M₀.proj Γ (κ₀.coprod A B) =
      M₁.cons (M₁.proj Γ (L.liftTy A)) _ ≫ M₁.proj Γ (κ₁.coprod (L.liftTy A) (L.liftTy B))
    rw [M₀.proj_cons, M₁.proj_cons, L.liftExtFrom_proj]
  refine congrArg (fun τ ↦ M₁.wkTy τ (L.liftTy P)) (M₀.ext_hom hproj ?_)
  refine L.isPullback_lift.hom_ext ?_ ?_
  · simp only [Functor.map_comp, Category.assoc, L.liftExtFrom_var_val, M₁.castExt_var_val]
    rw [← Category.assoc (uliftYoneda.{w}.map (κ₀.inlSub A B))]
    change uliftYoneda.{w}.map (L.liftExtFrom Γ A) ≫
        (uliftYoneda.{w}.map (M₀.cons _ _) ≫ (M₀.var _ _).val) ≫ L.liftTmMor =
      uliftYoneda.{w}.map (M₁.cons _ _) ≫ (M₁.var _ _).val
    rw [M₀.var_cons_val, M₁.var_cons_val, Tm.cast_val, Tm.cast_val]
    change uliftYoneda.{w}.map (L.liftExtFrom Γ A) ≫
      (L.liftTm (κ₀.inl (M₀.wkTy (M₀.proj Γ A) B) (M₀.var Γ A))).val = _
    rw [← Tm.cast_val hWk _, hinl, κ₁.inl_wk_val]
    refine κ₁.inl_val_congr ?_ ?_ (L.liftExtFrom_var_val Γ A)
    · rw [L.liftTy_wk, ← M₀.wkTy_comp, L.liftExtFrom_proj, ← L.liftTy_wk]
    · rw [L.liftTy_wk, ← M₀.wkTy_comp, L.liftExtFrom_proj, ← L.liftTy_wk]
  · rw [Category.assoc, (M₀.var _ _).over, Category.assoc, (M₀.var _ _).over]
    change uliftYoneda.{w}.map _ ≫ uliftYoneda.{w}.map _ ≫ _ =
      uliftYoneda.{w}.map _ ≫ uliftYoneda.{w}.map _ ≫ _
    rw [← Category.assoc, ← Functor.map_comp, ← Category.assoc, ← Functor.map_comp, hproj]

/-- Compatibility of `liftExtCast` with `CoprodFormation.inrSub` for pulling back a motive. -/
lemma CumulativeLift.wkTy_inrSub_liftExtCast {M₀ M₁ : NaturalModel.{w, v, u} C}
    (L : CumulativeLift M₀ M₁) (κ₀ : M₀.CoprodFormation) (κ₁ : M₁.CoprodFormation)
    {Γ : C} {A B : M₀.Ty Γ} (P : M₀.Ty (M₀.ext Γ (κ₀.coprod A B)))
    (hAB : L.liftTy (κ₀.coprod A B) = κ₁.coprod (L.liftTy A) (L.liftTy B))
    (hWk : L.liftTy (κ₀.coprod (M₀.wkTy (M₀.proj Γ B) A) (M₀.wkTy (M₀.proj Γ B) B)) =
      κ₁.coprod (L.liftTy (M₀.wkTy (M₀.proj Γ B) A)) (L.liftTy (M₀.wkTy (M₀.proj Γ B) B)))
    (hinr : (L.liftTm (κ₀.inr (M₀.wkTy (M₀.proj Γ B) A) (M₀.var Γ B))).cast hWk =
      κ₁.inr (L.liftTy (M₀.wkTy (M₀.proj Γ B) A)) (L.liftTm (M₀.var Γ B))) :
    M₁.wkTy (L.liftExtFrom Γ B) (L.liftTy (M₀.wkTy (κ₀.inrSub A B) P)) =
      M₁.wkTy (κ₁.inrSub (L.liftTy A) (L.liftTy B))
        (M₁.wkTy (L.liftExtCast hAB) (L.liftTy P)) := by
  dsimp only [CumulativeLift.liftExtCast]
  rw [← L.liftTy_wk (κ₀.inrSub A B), ← M₁.wkTy_comp, ← M₁.wkTy_comp]
  have hproj : (L.liftExtFrom Γ B ≫ κ₀.inrSub A B) ≫ M₀.proj Γ (κ₀.coprod A B) =
      (κ₁.inrSub (L.liftTy A) (L.liftTy B) ≫ M₁.castExt hAB.symm ≫
        L.liftExtFrom Γ (κ₀.coprod A B)) ≫ M₀.proj Γ (κ₀.coprod A B) := by
    rw [Category.assoc, Category.assoc, Category.assoc, L.liftExtFrom_proj, M₁.castExt_proj]
    change L.liftExtFrom Γ B ≫ M₀.cons (M₀.proj Γ B) _ ≫ M₀.proj Γ (κ₀.coprod A B) =
      M₁.cons (M₁.proj Γ (L.liftTy B)) _ ≫ M₁.proj Γ (κ₁.coprod (L.liftTy A) (L.liftTy B))
    rw [M₀.proj_cons, M₁.proj_cons, L.liftExtFrom_proj]
  refine congrArg (fun τ ↦ M₁.wkTy τ (L.liftTy P)) (M₀.ext_hom hproj ?_)
  refine L.isPullback_lift.hom_ext ?_ ?_
  · simp only [Functor.map_comp, Category.assoc, L.liftExtFrom_var_val, M₁.castExt_var_val]
    rw [← Category.assoc (uliftYoneda.{w}.map (κ₀.inrSub A B))]
    change uliftYoneda.{w}.map (L.liftExtFrom Γ B) ≫
        (uliftYoneda.{w}.map (M₀.cons _ _) ≫ (M₀.var _ _).val) ≫ L.liftTmMor =
      uliftYoneda.{w}.map (M₁.cons _ _) ≫ (M₁.var _ _).val
    rw [M₀.var_cons_val, M₁.var_cons_val, Tm.cast_val, Tm.cast_val]
    change uliftYoneda.{w}.map (L.liftExtFrom Γ B) ≫
      (L.liftTm (κ₀.inr (M₀.wkTy (M₀.proj Γ B) A) (M₀.var Γ B))).val = _
    rw [← Tm.cast_val hWk _, hinr, κ₁.inr_wk_val]
    refine κ₁.inr_val_congr ?_ ?_ (L.liftExtFrom_var_val Γ B)
    · rw [L.liftTy_wk, ← M₀.wkTy_comp, L.liftExtFrom_proj, ← L.liftTy_wk]
    · rw [L.liftTy_wk, ← M₀.wkTy_comp, L.liftExtFrom_proj, ← L.liftTy_wk]
  · rw [Category.assoc, (M₀.var _ _).over, Category.assoc, (M₀.var _ _).over]
    change uliftYoneda.{w}.map _ ≫ uliftYoneda.{w}.map _ ≫ _ =
      uliftYoneda.{w}.map _ ≫ uliftYoneda.{w}.map _ ≫ _
    rw [← Category.assoc, ← Functor.map_comp, ← Category.assoc, ← Functor.map_comp, hproj]

/-- Compatibility of `liftExtCast` with `NatFormation.stepSuccSub` for pulling back a motive. -/
lemma CumulativeLift.wkTy_stepSuccSub_liftExtCast {M₀ M₁ : NaturalModel.{w, v, u} C}
    (L : CumulativeLift M₀ M₁) (ν₀ : M₀.NatFormation) (ν₁ : M₁.NatFormation)
    {Γ : C} (P : M₀.Ty (M₀.ext Γ (ν₀.natTy Γ)))
    (hN : L.liftTy (ν₀.natTy Γ) = ν₁.natTy Γ)
    (hNWk : L.liftTy (ν₀.natTy (M₀.ext Γ (ν₀.natTy Γ))) = ν₁.natTy (M₀.ext Γ (ν₀.natTy Γ)))
    (hSucc : (L.liftTm (ν₀.succ ((M₀.var Γ (ν₀.natTy Γ)).cast (ν₀.natTy_wk _)))).cast hNWk =
      ν₁.succ ((L.liftTm ((M₀.var Γ (ν₀.natTy Γ)).cast (ν₀.natTy_wk _))).cast hNWk)) :
    M₁.wkTy (M₁.liftSub (L.liftExtCast hN) (L.liftTy P) ≫
        L.liftExtFrom (M₀.ext Γ (ν₀.natTy Γ)) P)
      (L.liftTy (M₀.wkTy (ν₀.stepSuccSub P) P)) =
    M₁.wkTy (ν₁.stepSuccSub (M₁.wkTy (L.liftExtCast hN) (L.liftTy P)))
      (M₁.wkTy (L.liftExtCast hN) (L.liftTy P)) := by
  let τ := L.liftExtCast hN
  let P₁ := M₁.wkTy τ (L.liftTy P)
  change M₁.wkTy (M₁.liftSub τ (L.liftTy P) ≫ L.liftExtFrom (M₀.ext Γ (ν₀.natTy Γ)) P)
      (L.liftTy (M₀.wkTy (ν₀.stepSuccSub P) P)) = M₁.wkTy (ν₁.stepSuccSub P₁) P₁
  rw [← L.liftTy_wk (ν₀.stepSuccSub P), ← M₁.wkTy_comp]
  dsimp only [P₁]
  rw [← M₁.wkTy_comp]
  have hτProj : τ ≫ M₀.proj Γ (ν₀.natTy Γ) = M₁.proj Γ (ν₁.natTy Γ) := by
    dsimp [τ, CumulativeLift.liftExtCast]
    rw [Category.assoc, L.liftExtFrom_proj, M₁.castExt_proj]
  have hproj : ((M₁.liftSub τ (L.liftTy P) ≫ L.liftExtFrom (M₀.ext Γ (ν₀.natTy Γ)) P) ≫
        ν₀.stepSuccSub P) ≫ M₀.proj Γ (ν₀.natTy Γ) =
      (ν₁.stepSuccSub P₁ ≫ τ) ≫ M₀.proj Γ (ν₀.natTy Γ) := by
    rw [Category.assoc, Category.assoc, Category.assoc, hτProj]
    change M₁.liftSub τ (L.liftTy P) ≫ L.liftExtFrom (M₀.ext Γ (ν₀.natTy Γ)) P ≫
        M₀.cons (M₀.proj _ P ≫ M₀.proj Γ (ν₀.natTy Γ)) _ ≫ M₀.proj Γ (ν₀.natTy Γ) =
      M₁.cons (M₁.proj _ P₁ ≫ M₁.proj Γ (ν₁.natTy Γ)) _ ≫ M₁.proj Γ (ν₁.natTy Γ)
    rw [M₀.proj_cons, M₁.proj_cons, L.liftExtFrom_proj_assoc, M₁.liftSub_proj_assoc, hτProj]
  refine congrArg (fun ρ ↦ M₁.wkTy ρ (L.liftTy P)) (M₀.ext_hom hproj ?_)
  refine L.isPullback_lift.hom_ext ?_ ?_
  · simp only [Functor.map_comp, Category.assoc]
    have hτVar : uliftYoneda.{w}.map τ ≫ (M₀.var Γ (ν₀.natTy Γ)).val ≫ L.liftTmMor =
        (M₁.var Γ (ν₁.natTy Γ)).val := by
      dsimp [τ, CumulativeLift.liftExtCast]
      rw [Functor.map_comp, Category.assoc, L.liftExtFrom_var_val, M₁.castExt_var_val]
    have hvarL : uliftYoneda.{w}.map (ν₀.stepSuccSub P) ≫ (M₀.var Γ (ν₀.natTy Γ)).val =
        uliftYoneda.{w}.map (M₀.proj _ P) ≫
          (ν₀.succ ((M₀.var Γ (ν₀.natTy Γ)).cast (ν₀.natTy_wk _))).val := by
      change uliftYoneda.{w}.map (M₀.cons _ _) ≫ (M₀.var _ _).val = _
      rw [M₀.var_cons_val, Tm.cast_val, Tm.wk_val]
    have hvarR : uliftYoneda.{w}.map (ν₁.stepSuccSub P₁) ≫ (M₁.var Γ (ν₁.natTy Γ)).val =
        uliftYoneda.{w}.map (M₁.proj _ P₁) ≫
          (ν₁.succ ((M₁.var Γ (ν₁.natTy Γ)).cast (ν₁.natTy_wk _))).val := by
      change uliftYoneda.{w}.map (M₁.cons _ _) ≫ (M₁.var _ _).val = _
      rw [M₁.var_cons_val, Tm.cast_val, Tm.wk_val]
    rw [hτVar, hvarR, ← Category.assoc (uliftYoneda.{w}.map (ν₀.stepSuccSub P)), hvarL,
      Category.assoc, ← Category.assoc (uliftYoneda.{w}.map (L.liftExtFrom _ P)),
      ← Functor.map_comp, L.liftExtFrom_proj,
      ← Category.assoc (uliftYoneda.{w}.map (M₁.liftSub τ (L.liftTy P))),
      ← Functor.map_comp, M₁.liftSub_proj, Functor.map_comp, Category.assoc]
    change uliftYoneda.{w}.map (M₁.proj _ P₁) ≫ uliftYoneda.{w}.map τ ≫
      (L.liftTm (ν₀.succ ((M₀.var Γ (ν₀.natTy Γ)).cast (ν₀.natTy_wk _)))).val = _
    rw [← Tm.cast_val hNWk _, hSucc, ν₁.succ_wk_val]
    have hnEq : ((((L.liftTm ((M₀.var Γ (ν₀.natTy Γ)).cast (ν₀.natTy_wk _))).cast
        hNWk).wk τ).cast (ν₁.natTy_wk τ)) =
        (M₁.var Γ (ν₁.natTy Γ)).cast (ν₁.natTy_wk _) := by
      ext1
      rw [Tm.cast_val, Tm.wk_val, Tm.cast_val, L.liftTm_val, Tm.cast_val, hτVar, Tm.cast_val]
    rw [hnEq]
  · rw [Category.assoc, (M₀.var Γ (ν₀.natTy Γ)).over, Category.assoc _ (M₀.var _ _).val,
      (M₀.var Γ (ν₀.natTy Γ)).over]
    change uliftYoneda.{w}.map _ ≫ uliftYoneda.{w}.map _ ≫ _ =
      uliftYoneda.{w}.map _ ≫ uliftYoneda.{w}.map _ ≫ _
    rw [← Category.assoc, ← Functor.map_comp, ← Category.assoc, ← Functor.map_comp, hproj]

/-- Strict type- and eliminator-level cumulative compatibility for the empty type (`𝟎`)
(following Kapulkin–Lumsdaine 2021, Def. 1.4.14 & Thm. 1.4.15). -/
structure CumulativeEmpty {M₀ M₁ : NaturalModel.{w, v, u} C} (L : CumulativeLift M₀ M₁)
    (ε₀ : M₀.EmptyStructure) (ε₁ : M₁.EmptyStructure) : Prop where
  /-- `L.liftTy` preserves `emptyTy`. -/
  liftTy_emptyTy (Γ : C) : L.liftTy (ε₀.emptyTy Γ) = ε₁.emptyTy Γ
  /-- `L.liftTm` preserves dependent `indEmpty`. -/
  liftTm_indEmpty_val {Γ : C} (P : M₀.Ty (M₀.ext Γ (ε₀.emptyTy Γ))) (e : M₀.Tm Γ (ε₀.emptyTy Γ)) :
    (L.liftTm (ε₀.indEmpty P e)).val =
      (ε₁.indEmpty (M₁.wkTy (L.liftExtCast (liftTy_emptyTy Γ)) (L.liftTy P))
        ((L.liftTm e).cast (liftTy_emptyTy Γ))).val

/-- Strict cumulative compatibility for the unit type (`𝟏`); `star` preservation is automatic
(following Kapulkin–Lumsdaine 2021, Def. 1.4.14 & Thm. 1.4.15). -/
structure CumulativeUnit {M₀ M₁ : NaturalModel.{w, v, u} C} (L : CumulativeLift M₀ M₁)
    (υ₀ : M₀.UnitStructure) (υ₁ : M₁.UnitStructure) : Prop where
  /-- `L.liftTy` preserves `unitTy`. -/
  liftTy_unitTy (Γ : C) : L.liftTy (υ₀.unitTy Γ) = υ₁.unitTy Γ

/-- Strict preservation of `star` follows automatically from `CumulativeUnit` and strict `η`. -/
lemma CumulativeUnit.liftTm_star {M₀ M₁ : NaturalModel.{w, v, u} C} {L : CumulativeLift M₀ M₁}
    {υ₀ : M₀.UnitStructure} {υ₁ : M₁.UnitStructure} (hu : CumulativeUnit L υ₀ υ₁) (Γ : C) :
    (L.liftTm (υ₀.star Γ)).cast (hu.liftTy_unitTy Γ) = υ₁.star Γ := (υ₁.subsingleton_tm Γ).elim _ _

/-- Strict type-, constructor-, and eliminator-level cumulative compatibility for booleans (`𝟐`)
(following Kapulkin–Lumsdaine 2021, Def. 1.4.14 & Thm. 1.4.15). -/
structure CumulativeBool {M₀ M₁ : NaturalModel.{w, v, u} C} (L : CumulativeLift M₀ M₁)
    (β₀ : M₀.BoolStructure) (β₁ : M₁.BoolStructure) : Prop where
  /-- `L.liftTy` preserves `boolTy`. -/
  liftTy_boolTy (Γ : C) : L.liftTy (β₀.boolTy Γ) = β₁.boolTy Γ
  /-- `L.liftTm` preserves `btrue`. -/
  liftTm_btrue (Γ : C) : (L.liftTm (β₀.btrue Γ)).cast (liftTy_boolTy Γ) = β₁.btrue Γ
  /-- `L.liftTm` preserves `bfalse`. -/
  liftTm_bfalse (Γ : C) : (L.liftTm (β₀.bfalse Γ)).cast (liftTy_boolTy Γ) = β₁.bfalse Γ
  /-- `L.liftTm` preserves dependent `indBool`. -/
  liftTm_indBool_val {Γ : C} (P : M₀.Ty (M₀.ext Γ (β₀.boolTy Γ)))
      (pt : M₀.Tm Γ (M₀.wkTy (M₀.sec (β₀.btrue Γ)) P))
      (pf : M₀.Tm Γ (M₀.wkTy (M₀.sec (β₀.bfalse Γ)) P))
      (b : M₀.Tm Γ (β₀.boolTy Γ)) :
    (L.liftTm (β₀.indBool P pt pf b)).val =
      (β₁.indBool (M₁.wkTy (L.liftExtCast (liftTy_boolTy Γ)) (L.liftTy P))
        ((L.liftTm pt).cast (L.wkTy_sec_liftExtCast (liftTy_boolTy Γ) P (liftTm_btrue Γ)))
        ((L.liftTm pf).cast (L.wkTy_sec_liftExtCast (liftTy_boolTy Γ) P (liftTm_bfalse Γ)))
        ((L.liftTm b).cast (liftTy_boolTy Γ))).val

/-- Strict type-, constructor-, and eliminator-level cumulative compatibility for coproducts
(following Kapulkin–Lumsdaine 2021, Def. 1.4.14 & Thm. 1.4.15). -/
structure CumulativeCoprod {M₀ M₁ : NaturalModel.{w, v, u} C} (L : CumulativeLift M₀ M₁)
    (κ₀ : M₀.CoprodStructure) (κ₁ : M₁.CoprodStructure) : Prop where
  /-- `L.liftTy` preserves `coprod`. -/
  liftTy_coprod {Γ : C} (A B : M₀.Ty Γ) :
    L.liftTy (κ₀.coprod A B) = κ₁.coprod (L.liftTy A) (L.liftTy B)
  /-- `L.liftTm` preserves `inl`. -/
  liftTm_inl {Γ : C} {A : M₀.Ty Γ} (B : M₀.Ty Γ) (a : M₀.Tm Γ A) :
    (L.liftTm (κ₀.inl B a)).cast (liftTy_coprod A B) = κ₁.inl (L.liftTy B) (L.liftTm a)
  /-- `L.liftTm` preserves `inr`. -/
  liftTm_inr {Γ : C} (A : M₀.Ty Γ) {B : M₀.Ty Γ} (b : M₀.Tm Γ B) :
    (L.liftTm (κ₀.inr A b)).cast (liftTy_coprod A B) = κ₁.inr (L.liftTy A) (L.liftTm b)
  /-- `L.liftTm` preserves dependent `indCoprod`. -/
  liftTm_indCoprod_val {Γ : C} {A B : M₀.Ty Γ} (P : M₀.Ty (M₀.ext Γ (κ₀.coprod A B)))
      (pl : M₀.Tm (M₀.ext Γ A) (M₀.wkTy (κ₀.inlSub A B) P))
      (pr : M₀.Tm (M₀.ext Γ B) (M₀.wkTy (κ₀.inrSub A B) P))
      (s : M₀.Tm Γ (κ₀.coprod A B)) :
    (L.liftTm (κ₀.indCoprod P pl pr s)).val =
      (κ₁.indCoprod (M₁.wkTy (L.liftExtCast (liftTy_coprod A B)) (L.liftTy P))
        (((L.liftTm pl).wk (L.liftExtFrom Γ A)).cast
          (L.wkTy_inlSub_liftExtCast κ₀.toCoprodFormation κ₁.toCoprodFormation P
            (liftTy_coprod A B) (liftTy_coprod _ _) (liftTm_inl _ _)))
        (((L.liftTm pr).wk (L.liftExtFrom Γ B)).cast
          (L.wkTy_inrSub_liftExtCast κ₀.toCoprodFormation κ₁.toCoprodFormation P
            (liftTy_coprod A B) (liftTy_coprod _ _) (liftTm_inr _ _)))
        ((L.liftTm s).cast (liftTy_coprod A B))).val

/-- Strict type-, constructor-, and eliminator-level cumulative compatibility for `ℕ`
(following Kapulkin–Lumsdaine 2021, Def. 1.4.14 & Thm. 1.4.15). -/
structure CumulativeNat {M₀ M₁ : NaturalModel.{w, v, u} C} (L : CumulativeLift M₀ M₁)
    (ν₀ : M₀.NatStructure) (ν₁ : M₁.NatStructure) : Prop where
  /-- `L.liftTy` preserves `natTy`. -/
  liftTy_natTy (Γ : C) : L.liftTy (ν₀.natTy Γ) = ν₁.natTy Γ
  /-- `L.liftTm` preserves `zero`. -/
  liftTm_zero (Γ : C) : (L.liftTm (ν₀.zero Γ)).cast (liftTy_natTy Γ) = ν₁.zero Γ
  /-- `L.liftTm` preserves `succ`. -/
  liftTm_succ {Γ : C} (n : M₀.Tm Γ (ν₀.natTy Γ)) :
    (L.liftTm (ν₀.succ n)).cast (liftTy_natTy Γ) = ν₁.succ ((L.liftTm n).cast (liftTy_natTy Γ))
  /-- `L.liftTm` preserves dependent `indNat`. -/
  liftTm_indNat_val {Γ : C} (P : M₀.Ty (M₀.ext Γ (ν₀.natTy Γ)))
      (pz : M₀.Tm Γ (M₀.wkTy (M₀.sec (ν₀.zero Γ)) P))
      (ps : M₀.Tm (ν₀.stepCtx P) (M₀.wkTy (ν₀.stepSuccSub P) P))
      (n : M₀.Tm Γ (ν₀.natTy Γ)) :
    (L.liftTm (ν₀.indNat P pz ps n)).val =
      (ν₁.indNat (M₁.wkTy (L.liftExtCast (liftTy_natTy Γ)) (L.liftTy P))
        ((L.liftTm pz).cast (L.wkTy_sec_liftExtCast (liftTy_natTy Γ) P (liftTm_zero Γ)))
        (((L.liftTm ps).wk (M₁.liftSub (L.liftExtCast (liftTy_natTy Γ)) (L.liftTy P) ≫
          L.liftExtFrom (M₀.ext Γ (ν₀.natTy Γ)) P)).cast
          (L.wkTy_stepSuccSub_liftExtCast ν₀.toNatFormation ν₁.toNatFormation P
            (liftTy_natTy Γ) (liftTy_natTy _) (liftTm_succ _)))
        ((L.liftTm n).cast (liftTy_natTy Γ))).val

/-- Strict type- and cocone-level cumulative compatibility between homotopy pushout universal
property structures `p₀` and `p₁` across a cumulative lift `L : CumulativeLift M₀ M₁`
(following Kapulkin–Lumsdaine 2021, Def. 1.4.14 & Thm. 1.4.15). -/
structure CumulativePushout {M₀ M₁ : NaturalModel.{w, v, u} C} (L : CumulativeLift M₀ M₁)
    {π₀ : M₀.PiStructure} {ς₀ : M₀.SigmaStructure} {ι₀ : M₀.IdStructure}
    {π₁ : M₁.PiStructure} {ς₁ : M₁.SigmaStructure} {ι₁ : M₁.IdStructure}
    (hπ : CumulativePi L π₀ π₁)
    (p₀ : M₀.HomotopyPushoutUP π₀ ς₀ ι₀) (p₁ : M₁.HomotopyPushoutUP π₁ ς₁ ι₁) : Prop where
  /-- `L.liftTy` preserves `pushout`. -/
  liftTy_pushout {Γ : C} {S A B : M₀.Ty Γ} (f : M₀.Tm Γ (π₀.arr S A)) (g : M₀.Tm Γ (π₀.arr S B)) :
    L.liftTy (p₀.pushout f g) =
      p₁.pushout ((L.liftTm f).cast (hπ.liftTy_arr S A)) ((L.liftTm g).cast (hπ.liftTy_arr S B))
  /-- `L.liftTm` preserves `inl`. -/
  liftTm_inl_val {Γ : C} {S A B : M₀.Ty Γ} (f : M₀.Tm Γ (π₀.arr S A)) (g : M₀.Tm Γ (π₀.arr S B)) :
    (L.liftTm (p₀.inl f g)).val =
      (p₁.inl ((L.liftTm f).cast (hπ.liftTy_arr S A)) ((L.liftTm g).cast (hπ.liftTy_arr S B))).val
  /-- `L.liftTm` preserves `inr`. -/
  liftTm_inr_val {Γ : C} {S A B : M₀.Ty Γ} (f : M₀.Tm Γ (π₀.arr S A)) (g : M₀.Tm Γ (π₀.arr S B)) :
    (L.liftTm (p₀.inr f g)).val =
      (p₁.inr ((L.liftTm f).cast (hπ.liftTy_arr S A)) ((L.liftTm g).cast (hπ.liftTy_arr S B))).val
  /-- `L.liftTm` preserves `glue`. -/
  liftTm_glue_val {Γ : C} {S A B : M₀.Ty Γ} (f : M₀.Tm Γ (π₀.arr S A)) (g : M₀.Tm Γ (π₀.arr S B)) :
    (L.liftTm (p₀.glue f g)).val =
      (p₁.glue ((L.liftTm f).cast (hπ.liftTy_arr S A)) ((L.liftTm g).cast (hπ.liftTy_arr S B))).val

end CumulativeBase

section UnivalenceObstruction

variable {C : Type u} [Category.{v} C]

/-- Semantic univalence obstruction for self-equivalences (inspired by HoTT Book Example 3.1.9;
cf. Hofmann–Streicher 1998): in any univalent cumulative lift `L`, if the universe loop space
`c = c` is subsingleton and identity types over `L.el c ≃ L.el c` satisfy equality reflection
(`hrefl`), then every internal self-equivalence `e : L.el c ≃ L.el c` equals `idEquiv (L.el c)`. -/
theorem eq_idEquiv_of_isUnivalent_eqReflection
    {M₀ M₁ : NaturalModel.{w, v, u} C} (L : CumulativeLift M₀ M₁)
    (π₁ : M₁.PiStructure) (ς₁ : M₁.SigmaStructure) (ι₁ : M₁.IdStructure)
    (huniv : L.IsUnivalent π₁ ς₁ ι₁) {Γ : C} (c : M₁.Tm Γ (L.univTy Γ))
    (hsub : Subsingleton (M₁.Tm Γ (ι₁.idTy (L.univTy Γ) c c)))
    (hrefl : ∀ {x y : M₁.Tm Γ (equivTy π₁ ς₁ ι₁ (L.el c) (L.el c))},
      M₁.Tm Γ (ι₁.idTy (equivTy π₁ ς₁ ι₁ (L.el c) (L.el c)) x y) → x = y)
    (e : M₁.Tm Γ (equivTy π₁ ς₁ ι₁ (L.el c) (L.el c))) :
    e = idEquiv π₁ ς₁ ι₁ (L.el c) := by
  obtain ⟨heqv⟩ := huniv (Γ := Γ) c c
  let secPair := ς₁.fstProd heqv
  let g := ς₁.fst secPair
  let H := ς₁.snd secPair
  let pBA := M₁.proj Γ (π₁.arr (equivTy π₁ ς₁ ι₁ (L.el c) (L.el c)) (ι₁.idTy (L.univTy Γ) c c))
  have hHty : M₁.wkTy (M₁.sec g)
      (htpyArr π₁ ι₁
        (π₁.compFunc (((L.idToEquiv π₁ ς₁ ι₁ c c).wk pBA).cast (π₁.arr_wk pBA _ _))
          ((M₁.var Γ _).cast (π₁.arr_wk pBA _ _))) (π₁.idFunc (M₁.wkTy pBA _))) =
      htpyArr π₁ ι₁ (π₁.compFunc (L.idToEquiv π₁ ς₁ ι₁ c c) g)
        (π₁.idFunc (equivTy π₁ ς₁ ι₁ (L.el c) (L.el c))) := by
    rw [htpyArr_wk]
    refine htpyArr_congr π₁ ι₁ (M₁.wkTy_sec_proj g _) (M₁.wkTy_sec_proj g _) ?_ ?_
    · rw [Tm.cast_val, Tm.wk_val, π₁.compFunc_wk_val]
      exact π₁.compFunc_val_congr (M₁.wkTy_sec_proj g _) (M₁.wkTy_sec_proj g _)
        (M₁.wkTy_sec_proj g _) (M₁.wk_sec_proj_val g (L.idToEquiv π₁ ς₁ ι₁ c c).val)
        (by
          rw [Tm.cast_val, Tm.wk_val, Tm.cast_val]
          exact M₁.sec_var_val g)
    · rw [Tm.cast_val, Tm.wk_val, π₁.idFunc_wk_val]
      exact π₁.idFunc_val_congr (M₁.wkTy_sec_proj g _)
  have hg_refl : π₁.appArr g e = ι₁.refl c := hsub.elim _ _
  have hp_ty : M₁.wkTy (M₁.sec e)
      (ι₁.idTy (M₁.wkTy (M₁.proj Γ _) (equivTy π₁ ς₁ ι₁ (L.el c) (L.el c)))
        (π₁.app (π₁.compFunc (L.idToEquiv π₁ ς₁ ι₁ c c) g))
        (π₁.app (π₁.idFunc (equivTy π₁ ς₁ ι₁ (L.el c) (L.el c))))) =
      ι₁.idTy (equivTy π₁ ς₁ ι₁ (L.el c) (L.el c)) (idEquiv π₁ ς₁ ι₁ (L.el c)) e := by
    rw [ι₁.idTy_wk]
    have hlhs : π₁.appArr (π₁.compFunc (L.idToEquiv π₁ ς₁ ι₁ c c) g) e =
        idEquiv π₁ ς₁ ι₁ (L.el c) := by
      rw [π₁.appArr_compFunc, hg_refl, L.appArr_idToEquiv_refl]
    exact ι₁.idTy_congr (M₁.wkTy_sec_proj e _) (congrArg Tm.val hlhs)
      (congrArg Tm.val (π₁.appArr_idFunc e))
  exact (hrefl ((π₁.eval (H.cast hHty) e).cast hp_ty)).symm

/-- Semantic univalence obstruction for involutions (corollary of
`eq_idEquiv_of_isUnivalent_eqReflection`, inspired by HoTT Book Example 3.1.9; cf.
Hofmann–Streicher 1998): in any univalent cumulative lift whose universe loop space `c = c` is
subsingleton and whose identity types over `L.el c ≃ L.el c` satisfy equality reflection (`hrefl`),
every strict involution `f : L.el c → L.el c` (`f ∘ f = id`) equals `π₁.idFunc (L.el c)`. -/
theorem eq_idFunc_of_isUnivalent_eqReflection
    {M₀ M₁ : NaturalModel.{w, v, u} C} (L : CumulativeLift M₀ M₁)
    (π₁ : M₁.PiStructure) (ς₁ : M₁.SigmaStructure) (ι₁ : M₁.IdStructure)
    (huniv : L.IsUnivalent π₁ ς₁ ι₁) {Γ : C} (c : M₁.Tm Γ (L.univTy Γ))
    (hsub : Subsingleton (M₁.Tm Γ (ι₁.idTy (L.univTy Γ) c c)))
    (hrefl : ∀ {x y : M₁.Tm Γ (equivTy π₁ ς₁ ι₁ (L.el c) (L.el c))},
      M₁.Tm Γ (ι₁.idTy (equivTy π₁ ς₁ ι₁ (L.el c) (L.el c)) x y) → x = y)
    (f : M₁.Tm Γ (π₁.arr (L.el c) (L.el c))) (hinv : π₁.compFunc f f = π₁.idFunc (L.el c)) :
    f = π₁.idFunc (L.el c) := by
  have heq := eq_idEquiv_of_isUnivalent_eqReflection L π₁ ς₁ ι₁ huniv c hsub hrefl
    (involEquiv π₁ ς₁ ι₁ f hinv)
  exact (fst_involEquiv π₁ ς₁ ι₁ f hinv).symm.trans
    ((congrArg ς₁.fst heq).trans (ς₁.fst_pair (π₁.idFunc (L.el c)) _))

end UnivalenceObstruction

end NaturalModel

end PaperLib.CategoryTheory
