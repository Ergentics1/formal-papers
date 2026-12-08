module

public import Mathlib.Algebra.Module.Projective
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import TauCeti.AlgebraicTopology.Cohomology.Relative
public import TauCeti.AlgebraicTopology.Cohomology.Triple
public import TauCeti.AlgebraicTopology.Singular.Triple

import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import TauCeti.Algebra.Homology.LinearYoneda
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Basic

/-!
# Topological triple cohomology naturality and Kronecker compatibility

This module supplies naturality of the relative singular cohomology connecting homomorphism of a
topological triple `B ⊆ A ⊆ X` (`TauCeti.TopTriple.singularCohomologyδ_naturality`), together
with the general compatibility between the Kronecker pairing and the connecting homomorphisms of a
degreewise split short exact sequence of chain complexes (`TauCeti.ChainComplex.kronecker_δ`).

## Main definitions and results

- `TauCeti.TopTriple.singularCohomologyδ_naturality`: naturality of the connecting homomorphism
  `TauCeti.TopTriple.singularCohomologyδ`.
- `TauCeti.ChainComplex.kronecker_δ`: compatibility of the Kronecker pairing with connecting
  morphisms for any degreewise split short exact sequence of chain complexes.
- `TauCeti.TopTriple.singularCohomology_kronecker_δ`: compatibility of the Kronecker pairing with
  the connecting homomorphism of a topological triple.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite

universe w

namespace TauCeti

section TripleCohomology

variable {k : Type w} [CommRing k] (T : TopTriple.{w}) (R M : ModuleCat.{w} k)

instance isSplitMono_singularChainComplexShortComplex_f [Module.Projective k R] (i : ℕ) :
    IsSplitMono ((T.singularChainComplexShortComplex R).f.f i) := by
  have hS := T.shortExact_singularChainComplexShortComplex R
  have : (HomologicalComplex.eval (ModuleCat.{w} k) (ComplexShape.down ℕ) i).PreservesHomology := {}
  have hi := hS.exact.map (HomologicalComplex.eval (ModuleCat.{w} k) (ComplexShape.down ℕ) i)
  have hproj : Projective (((TopTriple.outerPair.obj T).singularChainComplex R).X i) :=
    SSetPair.projective_chainComplex_X R (TopPair.toSSetPair.obj (TopTriple.outerPair.obj T)) i
  have := hS.epi_g
  have hepi : Epi ((T.singularChainComplexShortComplex R).g.f i) :=
    Functor.map_epi (HomologicalComplex.eval (ModuleCat.{w} k) (ComplexShape.down ℕ) i)
      (T.singularChainComplexShortComplex R).g
  have := hS.mono_f
  have : Mono ((T.singularChainComplexShortComplex R).map
      (HomologicalComplex.eval (ModuleCat.{w} k) (ComplexShape.down ℕ) i)).f :=
    Functor.map_mono (HomologicalComplex.eval (ModuleCat.{w} k) (ComplexShape.down ℕ) i)
      (T.singularChainComplexShortComplex R).f
  let s : ((TopTriple.outerPair.obj T).singularChainComplex R).X i ⟶
      ((TopTriple.totalPair.obj T).singularChainComplex R).X i :=
    @Projective.factorThru _ _ _ _ _ hproj (𝟙 _) ((T.singularChainComplexShortComplex R).g.f i)
      hepi
  have hs : s ≫ (T.singularChainComplexShortComplex R).g.f i = 𝟙 _ :=
    @Projective.factorThru_comp _ _ _ _ _ hproj (𝟙 _)
      ((T.singularChainComplexShortComplex R).g.f i) hepi
  exact (ShortComplex.Splitting.ofExactOfSection _ hi s hs inferInstance).isSplitMono_f

@[reassoc]
lemma TopTriple.singularCohomologyδ_naturality {T' : TopTriple.{w}} (φ : T ⟶ T')
    (n m : ℕ) (h : n + 1 = m := by lia) :
    TopTriple.singularCohomologyδ T' R k M n m h ≫
        TopPair.singularCohomologyMap (TopTriple.outerPair.map φ) m =
      TopPair.singularCohomologyMap (TopTriple.innerPair.map φ) n ≫
        TopTriple.singularCohomologyδ T R k M n m h := by
  let Sφ : TopTriple.singularCochainComplexShortComplex T' R k M ⟶
      TopTriple.singularCochainComplexShortComplex T R k M :=
    { τ₁ := TopPair.singularCochainComplexMap (TopTriple.outerPair.map φ)
      τ₂ := TopPair.singularCochainComplexMap (TopTriple.totalPair.map φ)
      τ₃ := TopPair.singularCochainComplexMap (TopTriple.innerPair.map φ)
      comm₁₂ := (TopPair.singularCochainComplexMap_comp _ _).symm.trans
        ((congrArg (fun g ↦ TopPair.singularCochainComplexMap (R := R) (k := k) (M := M) g)
          (TopTriple.totalToOuter.naturality φ).symm).trans
          (TopPair.singularCochainComplexMap_comp _ _))
      comm₂₃ := (TopPair.singularCochainComplexMap_comp _ _).symm.trans
        ((congrArg (fun g ↦ TopPair.singularCochainComplexMap (R := R) (k := k) (M := M) g)
          (TopTriple.innerToTotal.naturality φ).symm).trans
          (TopPair.singularCochainComplexMap_comp _ _)) }
  exact HomologicalComplex.HomologySequence.δ_naturality Sφ
    (TopTriple.shortExact_singularCochainComplexShortComplex T' R k M)
    (TopTriple.shortExact_singularCochainComplexShortComplex T R k M) n m (by simpa)

end TripleCohomology

section KroneckerDelta

/-- **Compatibility of the Kronecker pairing with connecting morphisms**: for a degreewise split
short exact sequence of chain complexes `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0`, evaluating `δ* β` on a homology
class in `H_{m+1}(X₃)` agrees with evaluating `β` on its image under `δ : H_{m+1}(X₃) ⟶ H_m(X₁)`.
-/
theorem ChainComplex.kronecker_δ {k : Type w} [CommRing k]
    {S : ShortComplex (ChainComplex (ModuleCat.{w} k) ℕ)} (hS : S.ShortExact)
    [∀ i, IsSplitMono (S.f.f i)] (M : ModuleCat.{w} k) (m : ℕ)
    (β : (S.X₁.linearYonedaObj k M).homology m) :
    hS.δ (m + 1) m rfl ≫ TauCeti.ChainComplex.kronecker k S.X₁ M m β =
      TauCeti.ChainComplex.kronecker k S.X₃ M (m + 1)
        ((TauCeti.ChainComplex.shortExact_map_linearYonedaFunctor k M hS).δ m (m + 1)
          (by simp) β) := by
  let Sstar := S.op.map (TauCeti.ChainComplex.linearYonedaFunctor k M)
  let hSstar := TauCeti.ChainComplex.shortExact_map_linearYonedaFunctor k M hS
  obtain ⟨φ, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ m β
  let f₁ : S.X₁.X m ⟶ M := (S.X₁.linearYonedaObj k M).iCycles m φ
  have hf₁ : S.X₁.d (m + 1) m ≫ f₁ = 0 :=
    TauCeti.ChainComplex.d_comp_linearYonedaObj_iCycles m (m + 1) φ
  let f₂ : S.X₂.X m ⟶ M := retraction (S.f.f m) ≫ f₁
  have hf₂_res : S.f.f m ≫ f₂ = f₁ := IsSplitMono.id_assoc _ _
  let x₁ : ModuleCat.of k k ⟶ Sstar.X₃.X m :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton k ((S.X₁.linearYonedaObj k M).X m) f₁)
  have hx₁_one : (x₁ 1 : S.X₁.X m ⟶ M) = f₁ := one_smul k f₁
  have hx₁ : x₁ ≫ Sstar.X₃.d m (m + 1) = 0 := by
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change S.X₁.d (m + 1) m ≫ x₁ 1 = 0
    rw [hx₁_one, hf₁]
  let x₂ : ModuleCat.of k k ⟶ Sstar.X₂.X m :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton k ((S.X₂.linearYonedaObj k M).X m) f₂)
  have hx₂_one : (x₂ 1 : S.X₂.X m ⟶ M) = f₂ := one_smul k f₂
  have hx₂ : x₂ ≫ Sstar.g.f m = x₁ := by
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change S.f.f m ≫ x₂ 1 = x₁ 1
    rw [hx₂_one, hx₁_one, hf₂_res]
  have hx₂d : (x₂ ≫ Sstar.X₂.d m (m + 1)) ≫ Sstar.g.f (m + 1) = 0 := by
    rw [Category.assoc, ← Sstar.g.comm, ← Category.assoc, hx₂, hx₁]
  let hExStar := hSstar.exact.map
    (HomologicalComplex.eval (ModuleCat.{w} k) (ComplexShape.up ℕ) (m + 1))
  have : Mono (Sstar.map
      (HomologicalComplex.eval (ModuleCat.{w} k) (ComplexShape.up ℕ) (m + 1))).f := by
    have := hSstar.mono_f
    exact Functor.map_mono (HomologicalComplex.eval (ModuleCat.{w} k) (ComplexShape.up ℕ) (m + 1))
      Sstar.f
  let x₃ : ModuleCat.of k k ⟶ Sstar.X₁.X (m + 1) :=
    hExStar.lift (x₂ ≫ Sstar.X₂.d m (m + 1)) hx₂d
  have hx₃ : x₃ ≫ Sstar.f.f (m + 1) = x₂ ≫ Sstar.X₂.d m (m + 1) :=
    hExStar.lift_f (x₂ ≫ Sstar.X₂.d m (m + 1)) hx₂d
  let f₃ : S.X₃.X (m + 1) ⟶ M := x₃ 1
  have hf₃ : S.g.f (m + 1) ≫ f₃ = S.X₂.d (m + 1) m ≫ f₂ := by
    have hcomp := ConcreteCategory.congr_hom hx₃ 1
    change S.g.f (m + 1) ≫ x₃ 1 = S.X₂.d (m + 1) m ≫ x₂ 1 at hcomp
    rwa [hx₂_one] at hcomp
  have hrel_up : (ComplexShape.up ℕ).Rel m (m + 1) := by simp
  have hnext_up : (ComplexShape.up ℕ).next (m + 1) = m + 2 := by simp
  have hδstar_eq := hSstar.δ_eq m (m + 1) hrel_up x₁ hx₁ x₂ hx₂ x₃ hx₃ (m + 2) hnext_up
  have hφ_eq : Sstar.X₃.liftCycles x₁ (m + 1) (by simp) hx₁ 1 = φ := by
    apply HomologicalComplex.moduleCat_iCycles_injective
    have hli : Sstar.X₃.iCycles m (Sstar.X₃.liftCycles x₁ (m + 1) (by simp) hx₁ 1) = x₁ 1 :=
      ConcreteCategory.congr_hom (Sstar.X₃.liftCycles_i x₁ (m + 1) (by simp) hx₁) 1
    exact hli.trans hx₁_one
  have hx₃_cyc : x₃ ≫ Sstar.X₁.d (m + 1) (m + 2) = 0 := by
    have : Mono (Sstar.f.f (m + 2)) := by
      have := hSstar.mono_f
      exact Functor.map_mono
        (HomologicalComplex.eval (ModuleCat.{w} k) (ComplexShape.up ℕ) (m + 2)) Sstar.f
    rw [← cancel_mono (Sstar.f.f (m + 2)), Category.assoc, ← Sstar.f.comm, reassoc_of% hx₃,
      HomologicalComplex.d_comp_d, comp_zero, zero_comp]
  let c₃ : ((S.X₃.linearYonedaObj k M).cycles (m + 1) : ModuleCat.{w} k) :=
    Sstar.X₁.liftCycles x₃ (m + 2) hnext_up hx₃_cyc 1
  have hδstar_val : hSstar.δ m (m + 1) hrel_up ((S.X₁.linearYonedaObj k M).homologyπ m φ) =
      (S.X₃.linearYonedaObj k M).homologyπ (m + 1) c₃ := by
    have hcomp := ConcreteCategory.congr_hom hδstar_eq 1
    change (hSstar.δ m (m + 1) hrel_up)
      ((Sstar.X₃.homologyπ m) (Sstar.X₃.liftCycles x₁ (m + 1) (by simp) hx₁ 1)) =
      (S.X₃.linearYonedaObj k M).homologyπ (m + 1) c₃ at hcomp
    rw [hφ_eq] at hcomp
    exact hcomp
  rw [hδstar_val]
  -- Now compare both sides on every cycle `z` in `S.X₃.homology (m + 1)`.
  rw [← cancel_epi (S.X₃.homologyπ (m + 1))]
  ext z
  have hz_cyc : S.X₃.d (m + 1) m (S.X₃.iCycles (m + 1) z) = 0 :=
    ConcreteCategory.congr_hom (S.X₃.iCycles_d (m + 1) m) z
  let y₃ : ModuleCat.of k k ⟶ S.X₃.X (m + 1) :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton k _ (S.X₃.iCycles (m + 1) z))
  have hy₃ : y₃ ≫ S.X₃.d (m + 1) m = 0 := by
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    simp [y₃, hz_cyc]
  have := hS.epi_g
  have hepi_g : Epi (S.g.f (m + 1)) :=
    Functor.map_epi (HomologicalComplex.eval (ModuleCat.{w} k) (ComplexShape.down ℕ) (m + 1))
      S.g
  obtain ⟨w₂, hw₂⟩ := (ModuleCat.epi_iff_surjective (S.g.f (m + 1))).mp hepi_g
    (S.X₃.iCycles (m + 1) z)
  let y₂ : ModuleCat.of k k ⟶ S.X₂.X (m + 1) :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton k _ w₂)
  have hy₂ : y₂ ≫ S.g.f (m + 1) = y₃ := by
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    simp [y₂, y₃, hw₂]
  have hy₂d : (y₂ ≫ S.X₂.d (m + 1) m) ≫ S.g.f m = 0 := by
    rw [Category.assoc, ← S.g.comm, ← Category.assoc, hy₂, hy₃]
  let hEx := hS.exact.map (HomologicalComplex.eval (ModuleCat.{w} k) (ComplexShape.down ℕ) m)
  have : Mono (S.map (HomologicalComplex.eval (ModuleCat.{w} k) (ComplexShape.down ℕ) m)).f := by
    have := hS.mono_f
    exact Functor.map_mono (HomologicalComplex.eval (ModuleCat.{w} k) (ComplexShape.down ℕ) m) S.f
  let y₁ : ModuleCat.of k k ⟶ S.X₁.X m := hEx.lift (y₂ ≫ S.X₂.d (m + 1) m) hy₂d
  have hy₁ : y₁ ≫ S.f.f m = y₂ ≫ S.X₂.d (m + 1) m := hEx.lift_f _ _
  have hrel_down : (ComplexShape.down ℕ).Rel (m + 1) m := by simp
  have hnext_down : (ComplexShape.down ℕ).next m = m - 1 := by
    cases m
    · simp
    · simp
  have hnext_m : (ComplexShape.down ℕ).next (m + 1) = m := by simp
  have hδ_eq := hS.δ_eq (m + 1) m hrel_down y₃ hy₃ y₂ hy₂ y₁ hy₁ (m - 1) hnext_down
  have hz_eq : S.X₃.liftCycles y₃ m hnext_m hy₃ 1 = z := by
    apply HomologicalComplex.moduleCat_iCycles_injective
    have hli := ConcreteCategory.congr_hom (S.X₃.liftCycles_i y₃ m hnext_m hy₃) 1
    exact hli.trans (one_smul k _)
  have hlhs : (S.X₃.homologyπ (m + 1) ≫ hS.δ (m + 1) m rfl ≫
      TauCeti.ChainComplex.kronecker k S.X₁ M m ((S.X₁.linearYonedaObj k M).homologyπ m φ)) z =
      f₁ (y₁ 1) := by
    have h3 : S.X₃.homologyπ (m + 1) z =
        (S.X₃.liftCycles y₃ m hnext_m hy₃ ≫ S.X₃.homologyπ (m + 1)) 1 := by
      simp [hz_eq]
    change (TauCeti.ChainComplex.kronecker k S.X₁ M m ((S.X₁.linearYonedaObj k M).homologyπ m φ))
      (hS.δ (m + 1) m rfl (S.X₃.homologyπ (m + 1) z)) = _
    rw [h3, ← ConcreteCategory.comp_apply]
    change ((S.X₃.liftCycles y₃ m hnext_m hy₃ ≫ S.X₃.homologyπ (m + 1) ≫
      hS.δ (m + 1) m hrel_down) ≫
      TauCeti.ChainComplex.kronecker k S.X₁ M m ((S.X₁.linearYonedaObj k M).homologyπ m φ)) 1 = _
    have hy₁_cyc : y₁ ≫ S.X₁.d m (m - 1) = 0 := by
      have : Mono (S.f.f (m - 1)) := by
        have := hS.mono_f
        exact Functor.map_mono
          (HomologicalComplex.eval (ModuleCat.{w} k) (ComplexShape.down ℕ) (m - 1)) S.f
      rw [← cancel_mono (S.f.f (m - 1)), Category.assoc, ← S.f.comm, reassoc_of% hy₁,
        HomologicalComplex.d_comp_d, comp_zero, zero_comp]
    rw [hδ_eq, Category.assoc]
    change (TauCeti.ChainComplex.kronecker k S.X₁ M m
      ((S.X₁.linearYonedaObj k M).homologyπ m φ))
      (S.X₁.homologyπ m (S.X₁.liftCycles y₁ (m - 1) hnext_down hy₁_cyc 1)) = _
    rw [← ConcreteCategory.comp_apply, TauCeti.ChainComplex.kronecker_homologyπ]
    change (S.X₁.liftCycles y₁ (m - 1) hnext_down hy₁_cyc ≫ S.X₁.iCycles m ≫ f₁) 1 = _
    rw [HomologicalComplex.liftCycles_i_assoc]
    rfl
  have hrhs : (S.X₃.homologyπ (m + 1) ≫
      TauCeti.ChainComplex.kronecker k S.X₃ M (m + 1)
        ((S.X₃.linearYonedaObj k M).homologyπ (m + 1) c₃)) z =
      f₃ (S.X₃.iCycles (m + 1) z) := by
    change (TauCeti.ChainComplex.kronecker k S.X₃ M (m + 1)
      ((S.X₃.linearYonedaObj k M).homologyπ (m + 1) c₃)) (S.X₃.homologyπ (m + 1) z) = _
    rw [← ConcreteCategory.comp_apply, TauCeti.ChainComplex.kronecker_homologyπ]
    let g₃ : S.X₃.X (m + 1) ⟶ M := (S.X₃.linearYonedaObj k M).iCycles (m + 1) c₃
    have hg₃ : g₃ = f₃ :=
      ConcreteCategory.congr_hom (Sstar.X₁.liftCycles_i x₃ (m + 2) hnext_up hx₃_cyc) 1
    change g₃ (S.X₃.iCycles (m + 1) z) = _
    rw [hg₃]
  change (S.X₃.homologyπ (m + 1) ≫ hS.δ (m + 1) m rfl ≫
      TauCeti.ChainComplex.kronecker k S.X₁ M m ((S.X₁.linearYonedaObj k M).homologyπ m φ)) z =
    (S.X₃.homologyπ (m + 1) ≫
      TauCeti.ChainComplex.kronecker k S.X₃ M (m + 1)
        ((S.X₃.linearYonedaObj k M).homologyπ (m + 1) c₃)) z
  rw [hlhs, hrhs]
  have hy₁_val : S.f.f m (y₁ 1) = S.X₂.d (m + 1) m w₂ := by
    have := ConcreteCategory.congr_hom hy₁ 1
    simpa [y₂] using this
  have h1 : f₁ (y₁ 1) = f₂ (S.f.f m (y₁ 1)) := by
    change f₁ (y₁ 1) = (S.f.f m ≫ f₂) (y₁ 1)
    rw [hf₂_res]
  rw [h1, hy₁_val]
  change f₂ (S.X₂.d (m + 1) m w₂) = f₃ (S.X₃.iCycles (m + 1) z)
  have h2 : f₂ (S.X₂.d (m + 1) m w₂) = (S.g.f (m + 1) ≫ f₃) w₂ := by
    change (S.X₂.d (m + 1) m ≫ f₂) w₂ = (S.g.f (m + 1) ≫ f₃) w₂
    rw [hf₃]
  rw [h2, ConcreteCategory.comp_apply, hw₂]

/-- **Compatibility of the Kronecker pairing with the connecting morphism of a topological triple**:
`⟨δ* β, x⟩ = ⟨β, δ x⟩` for `β ∈ Hᵐ(A, B; R, M)` and `x ∈ H_{m+1}(X, A; R)`. -/
theorem TopTriple.singularCohomology_kronecker_δ {k : Type w} [CommRing k] (T : TopTriple.{w})
    (R M : ModuleCat.{w} k) (m : ℕ)
    (β : (TopTriple.innerPair.obj T).singularCohomology R k M m) :
    T.singularHomologyδ R (m + 1) m rfl ≫
        (TopTriple.innerPair.obj T).singularKronecker k m β =
      (TopTriple.outerPair.obj T).singularKronecker k (m + 1)
        (T.singularCohomologyδ R k M m (m + 1) rfl β) := by
  have hS := T.shortExact_singularChainComplexShortComplex R
  have : ∀ i, IsSplitMono ((T.singularChainComplexShortComplex R).f.f i) :=
    T.isSplitMono_singularChainComplexMap_innerToTotal_f R
  rw [TopTriple.singularHomologyδ_def T R (m + 1) m rfl, TopPair.singularKronecker_def,
    TopPair.singularKronecker_def]
  exact ChainComplex.kronecker_δ hS M m β

end KroneckerDelta

end TauCeti
