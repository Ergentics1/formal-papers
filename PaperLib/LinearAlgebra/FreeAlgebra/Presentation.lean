module

public import PaperLib.LinearAlgebra.FreeAlgebra.AugmentedFiltration.Coordinates
public import PaperLib.LinearAlgebra.FreeAlgebra.GeneratingSet
public import PaperLib.RingTheory.FilteredAlgebra.Basic.Exhaustive

import Mathlib.Algebra.MonoidAlgebra.Cardinal

/-!
# Presentation Independence, Weighted Gradings, and Right-Letter Decomposition of Free Algebras

Building on `PaperLib.LinearAlgebra.FreeAlgebra.GeneratingSet`,
`PaperLib.LinearAlgebra.FreeAlgebra.AugmentedFiltration.Coordinates`, and
`PaperLib.RingTheory.FilteredAlgebra.Basic.Exhaustive`, this module develops three structural
pillars for free associative algebras `FreeAlgebra R X` and associative finite presentations:

1. **Presentation independence, quotient permanence, and countability of
   `Algebra.IsAssocFinitelyPresented`**: every associatively finitely presented `R`-algebra is of
   finite type (`Algebra.IsAssocFinitelyPresented.finiteType`); every subsingleton algebra is
   associatively finitely presented (`Algebra.IsAssocFinitelyPresented.subsingleton`); finite
   generation of the two-sided kernel ideal is independent of the choice of finite presentation
   (`Algebra.IsAssocFinitelyPresented.exists_finset_ker_eq_span`); associative finite presentation
   passes to quotients by finitely generated two-sided ideals
   (`Algebra.IsAssocFinitelyPresented.of_surjective_ker_eq_span`) and to arbitrary quotients of
   left-Noetherian rings (`Algebra.IsAssocFinitelyPresented.of_surjective_of_isNoetherianRing`);
   free algebras over countable data are countable (`FreeAlgebra.countable_of_countable`), yielding
   countability of pairwise non-isomorphic families and a countable set of isomorphism
   representatives (`Algebra.countable_of_pairwise_nonisomorphic_isAssocFinitelyPresented`,
   `Algebra.exists_countable_rep_isAssocFinitelyPresented`).
2. **Weighted `ℕ`-grading and weighted filtration on `FreeAlgebra R X`**: for any weight function
   `w : X → ℕ`, `FreeMonoid.weightedLength w` defines the additive word weight, generating an
   internal `ℕ`-grading `FreeAlgebra.weightedGrade R w` with homogeneous projections
   `FreeAlgebra.weightedProj R w`, `GradedAlgebra` instance
   `FreeAlgebra.instGradedAlgebraWeightedGrade`, and (over a commutative ring `R`) an exhaustive
   increasing ring filtration `FreeAlgebra.weightedFiltration R w` whose associated graded algebra
   is canonically isomorphic to `FreeAlgebra R X` (`FreeAlgebra.weightedAssociatedGradedEquiv`).
3. **Right-letter free left-module decomposition of the augmentation ideal**: for each generator
   `i : X`, the `R`-linear map `FreeAlgebra.rightLetterCoord R i` extracts the coefficient of words
   ending in `i`, behaves left-linearly on products whose right factor has zero constant term
   (`FreeAlgebra.rightLetterCoord_mul_of_coeff_one_eq_zero`), and on finite alphabets yields the
   unique left-module basis decomposition `∑ i, rightLetterCoord R i b * ι R i = b`
   (`FreeAlgebra.sum_rightLetterCoord_mul_ι`, `FreeAlgebra.rightLetterCoord_sum_mul_ι`).
4. **Concrete `[Nontrivial]` separation witnesses**: explicit witnesses over `ℚ` on `Fin 2` for
   the non-uniform weight `w = ![1, 2]` and for `FreeAlgebra.rightLetterCoord`.

## Main declarations

- `Algebra.IsAssocFinitelyPresented.finiteType`,
  `Algebra.IsAssocFinitelyPresented.subsingleton`,
  `Algebra.IsAssocFinitelyPresented.exists_finset_ker_eq_span`,
  `Algebra.IsAssocFinitelyPresented.of_surjective_ker_eq_span`,
  `Algebra.IsAssocFinitelyPresented.of_surjective_of_isNoetherianRing`,
  `FreeAlgebra.countable_of_countable`,
  `Algebra.countable_of_pairwise_nonisomorphic_isAssocFinitelyPresented`,
  `Algebra.exists_countable_rep_isAssocFinitelyPresented`.
- `FreeMonoid.weightedLength`, `FreeMonoid.weightedLength_def`,
  `FreeMonoid.weightedLength_one`, `FreeMonoid.weightedLength_of`,
  `FreeMonoid.weightedLength_mul`, `FreeMonoid.weightedLength_eq_zero_iff_of_pos`.
- `FreeAlgebra.weightedGrade`, `FreeAlgebra.weightedGrade_def`,
  `FreeAlgebra.mem_weightedGrade_iff`, `FreeAlgebra.basisFreeMonoid_mem_weightedGrade`,
  `FreeAlgebra.ι_mem_weightedGrade`, `FreeAlgebra.algebraMap_mem_weightedGrade_zero`,
  `FreeAlgebra.one_mem_weightedGrade_zero`, `FreeAlgebra.instGradedMonoidWeightedGrade`,
  `FreeAlgebra.weightedProj`, `FreeAlgebra.coeff_weightedProj`,
  `FreeAlgebra.weightedProj_mem_weightedGrade`,
  `FreeAlgebra.weightedProj_of_mem_weightedGrade`,
  `FreeAlgebra.instGradedAlgebraWeightedGrade`, `FreeAlgebra.coeff_decompose_weightedGrade`,
  `FreeAlgebra.mem_weightedGrade_zero_iff_of_pos`.
- `FreeAlgebra.weightedFiltration`, `FreeAlgebra.weightedFiltration_def`,
  `FreeAlgebra.mem_weightedFiltration_iff`, `FreeAlgebra.weightedFiltration_mono`,
  `FreeAlgebra.weightedGrade_le_weightedFiltration`,
  `FreeAlgebra.instGradedMonoidWeightedFiltration`,
  `FreeAlgebra.instIsRingFiltrationWeightedFiltration`,
  `FreeAlgebra.instIsExhaustiveWeightedFiltration`,
  `FreeAlgebra.weightedAssociatedGradedEquiv`,
  `FreeAlgebra.weightedAssociatedGradedEquiv_of_mem_weightedGrade`,
  `FreeAlgebra.weightedAssociatedGradedEquiv_ι`,
  `FreeAlgebra.weightedAssociatedGradedEquiv_symm_symbol`.
- `FreeAlgebra.rightLetterCoord`, `FreeAlgebra.coeff_rightLetterCoord`,
  `FreeAlgebra.rightLetterCoord_algebraMap`, `FreeAlgebra.rightLetterCoord_one`,
  `FreeAlgebra.rightLetterCoord_ι`,
  `FreeAlgebra.rightLetterCoord_mul_of_coeff_one_eq_zero`,
  `FreeAlgebra.rightLetterCoord_mul_ι`, `FreeAlgebra.sum_rightLetterCoord_mul_ι`,
  `FreeAlgebra.rightLetterCoord_sum_mul_ι`.
- `FreeAlgebra.weightedGrade_rat_fin2_witness`, `FreeAlgebra.rightLetterCoord_rat_fin2_witness`.
-/

public section

open scoped DirectSum

/-! ### 1. Presentation independence, quotient permanence, and countability -/

section PresentationIndependence

namespace Algebra

section BasicProperties

variable {R A : Type*} [CommRing R] [Semiring A] [Algebra R A]

/-- Every associatively finitely presented $R$-algebra is of finite type over $R$. -/
theorem IsAssocFinitelyPresented.finiteType
    (hA : Algebra.IsAssocFinitelyPresented R A) : Algebra.FiniteType R A := by
  classical
  obtain ⟨S, hSfin, hSgen⟩ := hA.exists_finite_isGeneratingSet
  obtain ⟨s, rfl⟩ := hSfin.exists_finset_coe
  exact ⟨⟨s, Algebra.isGeneratingSet_iff_adjoin_eq_top.mp hSgen⟩⟩

/-- Every subsingleton $R$-algebra is associatively finitely presented over $R$. -/
theorem IsAssocFinitelyPresented.subsingleton [Subsingleton A] :
    Algebra.IsAssocFinitelyPresented R A := by
  let φ : FreeAlgebra R (Fin 0) →ₐ[R] A := FreeAlgebra.lift R Fin.elim0
  refine ⟨0, φ, {1}, fun a ↦ ⟨0, Subsingleton.elim _ a⟩, ?_⟩
  refine le_antisymm (fun x _ ↦ ?_) (TwoSidedIdeal.span_le.mpr ?_)
  · have h1 : (1 : FreeAlgebra R (Fin 0)) ∈
        TwoSidedIdeal.span (({1} : Finset (FreeAlgebra R (Fin 0))) :
          Set (FreeAlgebra R (Fin 0))) :=
      TwoSidedIdeal.subset_span (by simp)
    simpa only [mul_one] using TwoSidedIdeal.mul_mem_left _ x 1 h1
  · intro z _
    rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
    exact Subsingleton.elim _ _

/-- **Presentation independence of associative finite presentation**: if $A$ is associatively
finitely presented over a commutative ring $R$, then the two-sided ideal kernel of *every*
surjective $R$-algebra homomorphism `φ : FreeAlgebra R (Fin n) →ₐ[R] A` is finitely generated as a
two-sided ideal. -/
theorem IsAssocFinitelyPresented.exists_finset_ker_eq_span
    (hA : Algebra.IsAssocFinitelyPresented R A) {n : ℕ}
    {φ : FreeAlgebra R (Fin n) →ₐ[R] A} (hφ : Function.Surjective φ) :
    ∃ s : Finset (FreeAlgebra R (Fin n)),
      TwoSidedIdeal.ker φ = TwoSidedIdeal.span (s : Set (FreeAlgebra R (Fin n))) := by
  classical
  rcases hA with ⟨m, θ, t, hθ, hkerθ⟩
  choose f hf using fun j : Fin m ↦ hφ (θ (FreeAlgebra.ι R j))
  choose g hg using fun i : Fin n ↦ hθ (φ (FreeAlgebra.ι R i))
  let α : FreeAlgebra R (Fin m) →ₐ[R] FreeAlgebra R (Fin n) := FreeAlgebra.lift R f
  let β : FreeAlgebra R (Fin n) →ₐ[R] FreeAlgebra R (Fin m) := FreeAlgebra.lift R g
  have hφα : φ.comp α = θ := by
    refine FreeAlgebra.hom_ext (funext fun j ↦ ?_)
    simp [α, hf j]
  have hθβ : θ.comp β = φ := by
    refine FreeAlgebra.hom_ext (funext fun i ↦ ?_)
    simp [β, hg i]
  let s : Finset (FreeAlgebra R (Fin n)) :=
    (Finset.univ.image fun i : Fin n ↦
        FreeAlgebra.ι R i - α (β (FreeAlgebra.ι R i))) ∪ t.image α
  let J : TwoSidedIdeal (FreeAlgebra R (Fin n)) :=
    TwoSidedIdeal.span (s : Set (FreeAlgebra R (Fin n)))
  have hdiff : ∀ x : FreeAlgebra R (Fin n), x - α (β x) ∈ J := by
    intro x
    induction x using FreeAlgebra.induction with
    | grade0 r =>
      have h0 : algebraMap R (FreeAlgebra R (Fin n)) r -
          α (β (algebraMap R (FreeAlgebra R (Fin n)) r)) = 0 := by
        simp [AlgHom.commutes]
      rw [h0]
      exact J.zero_mem
    | grade1 i =>
      refine TwoSidedIdeal.subset_span ?_
      rw [Finset.mem_coe, Finset.mem_union]
      exact Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    | mul x y ihx ihy =>
      have hid : x * y - α (β (x * y)) =
          (x - α (β x)) * y + α (β x) * (y - α (β y)) := by
        rw [map_mul, map_mul, sub_mul, mul_sub, sub_add_sub_cancel]
      rw [hid]
      exact J.add_mem (J.mul_mem_right _ _ ihx) (J.mul_mem_left _ _ ihy)
    | add x y ihx ihy =>
      have hid : (x + y) - α (β (x + y)) = (x - α (β x)) + (y - α (β y)) := by
        rw [map_add, map_add]
        abel
      rw [hid]
      exact J.add_mem ihx ihy
  have hα_mem : ∀ y ∈ TwoSidedIdeal.ker θ, α y ∈ J := by
    intro y hy
    rw [hkerθ] at hy
    induction hy using TwoSidedIdeal.span_induction with
    | mem z hz =>
      refine TwoSidedIdeal.subset_span ?_
      rw [Finset.mem_coe, Finset.mem_union]
      exact Or.inr (Finset.mem_image_of_mem α (Finset.mem_coe.mp hz))
    | zero =>
      rw [map_zero]
      exact J.zero_mem
    | add u v _ _ ihu ihv =>
      rw [map_add]
      exact J.add_mem ihu ihv
    | neg u _ ihu =>
      rw [map_neg]
      exact J.neg_mem ihu
    | left_absorb a u _ ihu =>
      rw [map_mul]
      exact J.mul_mem_left _ _ ihu
    | right_absorb b u _ ihu =>
      rw [map_mul]
      exact J.mul_mem_right _ _ ihu
  refine ⟨s, le_antisymm (fun x hx ↦ ?_) (TwoSidedIdeal.span_le.mpr ?_)⟩
  · have hβx : β x ∈ TwoSidedIdeal.ker θ := by
      rw [TwoSidedIdeal.mem_ker] at hx ⊢
      have hcomp := AlgHom.congr_fun hθβ x
      simpa only [AlgHom.comp_apply, hx] using hcomp
    have hsum : (x - α (β x)) + α (β x) = x := sub_add_cancel x (α (β x))
    rw [← hsum]
    exact J.add_mem (hdiff x) (hα_mem (β x) hβx)
  · intro z hz
    rw [Finset.mem_coe, Finset.mem_union] at hz
    rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
    rcases hz with hz | hz
    · rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
      have h1 : φ (α (β (FreeAlgebra.ι R i))) = θ (β (FreeAlgebra.ι R i)) :=
        AlgHom.congr_fun hφα (β (FreeAlgebra.ι R i))
      have h2 : θ (β (FreeAlgebra.ι R i)) = φ (FreeAlgebra.ι R i) :=
        AlgHom.congr_fun hθβ (FreeAlgebra.ι R i)
      have hneg : φ (FreeAlgebra.ι R i - α (β (FreeAlgebra.ι R i))) =
          φ (FreeAlgebra.ι R i) + φ (-(α (β (FreeAlgebra.ι R i)))) := by
        rw [← map_add, sub_eq_add_neg]
      have hadd : φ (α (β (FreeAlgebra.ι R i))) + φ (-(α (β (FreeAlgebra.ι R i)))) = 0 := by
        rw [← map_add, add_neg_cancel, map_zero]
      rw [hneg, ← h2, ← h1, hadd]
    · rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
      have hwker : w ∈ TwoSidedIdeal.ker θ := by
        rw [hkerθ]
        exact TwoSidedIdeal.subset_span (Finset.mem_coe.mpr hw)
      have h1 : φ (α w) = θ w := AlgHom.congr_fun hφα w
      rw [h1, (TwoSidedIdeal.mem_ker θ).mp hwker]

end BasicProperties

section Quotients

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Semiring B] [Algebra R B]

/-- Associative finite presentation passes to any quotient `f : A →ₐ[R] B` whose two-sided ideal
kernel is generated by a finite subset of $A$. -/
theorem IsAssocFinitelyPresented.of_surjective_ker_eq_span
    (hA : Algebra.IsAssocFinitelyPresented R A) {f : A →ₐ[R] B}
    (hf : Function.Surjective f) {s : Finset A}
    (hker : TwoSidedIdeal.ker f = TwoSidedIdeal.span (s : Set A)) :
    Algebra.IsAssocFinitelyPresented R B := by
  classical
  rcases hA with ⟨n, φ, t, hφ, hkerφ⟩
  choose lift hlift using fun a : A ↦ hφ a
  let u : Finset (FreeAlgebra R (Fin n)) := t ∪ s.image lift
  refine ⟨n, f.comp φ, u, hf.comp hφ, le_antisymm ?_ (TwoSidedIdeal.span_le.mpr ?_)⟩
  · let J : TwoSidedIdeal (FreeAlgebra R (Fin n)) :=
      TwoSidedIdeal.span (u : Set (FreeAlgebra R (Fin n)))
    have hkerφ_le : TwoSidedIdeal.ker φ ≤ J := by
      rw [hkerφ]
      refine TwoSidedIdeal.span_le.mpr fun z hz ↦ ?_
      refine TwoSidedIdeal.subset_span ?_
      rw [Finset.mem_coe, Finset.mem_union]
      exact Or.inl (Finset.mem_coe.mp hz)
    have hpre : ∀ a ∈ TwoSidedIdeal.ker f, ∃ p ∈ J, φ p = a := by
      intro a ha
      rw [hker] at ha
      induction ha using TwoSidedIdeal.span_induction with
      | mem b hb =>
        refine ⟨lift b, TwoSidedIdeal.subset_span ?_, hlift b⟩
        rw [Finset.mem_coe, Finset.mem_union]
        exact Or.inr (Finset.mem_image_of_mem lift (Finset.mem_coe.mp hb))
      | zero => exact ⟨0, J.zero_mem, map_zero φ⟩
      | add x y _ _ ihx ihy =>
        rcases ihx with ⟨px, hpx, rfl⟩
        rcases ihy with ⟨py, hpy, rfl⟩
        exact ⟨px + py, J.add_mem hpx hpy, map_add φ px py⟩
      | neg x _ ihx =>
        rcases ihx with ⟨px, hpx, rfl⟩
        exact ⟨-px, J.neg_mem hpx, map_neg φ px⟩
      | left_absorb c x _ ihx =>
        rcases ihx with ⟨px, hpx, rfl⟩
        exact ⟨lift c * px, J.mul_mem_left _ _ hpx, by rw [map_mul, hlift c]⟩
      | right_absorb c x _ ihx =>
        rcases ihx with ⟨px, hpx, rfl⟩
        exact ⟨px * lift c, J.mul_mem_right _ _ hpx, by rw [map_mul, hlift c]⟩
    intro x hx
    rw [TwoSidedIdeal.mem_ker, AlgHom.comp_apply] at hx
    obtain ⟨p, hpJ, hφp⟩ := hpre (φ x) ((TwoSidedIdeal.mem_ker f).mpr hx)
    have hdiff : x - p ∈ TwoSidedIdeal.ker φ := by
      rw [TwoSidedIdeal.mem_ker, map_sub, hφp, sub_self]
    have hsum : (x - p) + p = x := sub_add_cancel x p
    rw [← hsum]
    exact J.add_mem (hkerφ_le hdiff) hpJ
  · intro z hz
    rw [Finset.mem_coe, Finset.mem_union] at hz
    rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker, AlgHom.comp_apply]
    rcases hz with hz | hz
    · have hzker : z ∈ TwoSidedIdeal.ker φ := by
        rw [hkerφ]
        exact TwoSidedIdeal.subset_span (Finset.mem_coe.mpr hz)
      rw [(TwoSidedIdeal.mem_ker φ).mp hzker, map_zero]
    · rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
      rw [hlift a]
      have haker : a ∈ TwoSidedIdeal.ker f := by
        rw [hker]
        exact TwoSidedIdeal.subset_span (Finset.mem_coe.mpr ha)
      exact (TwoSidedIdeal.mem_ker f).mp haker

/-- Every quotient of a left-Noetherian associatively finitely presented $R$-algebra is again
associatively finitely presented over $R$. -/
theorem IsAssocFinitelyPresented.of_surjective_of_isNoetherianRing [IsNoetherianRing A]
    (hA : Algebra.IsAssocFinitelyPresented R A) {f : A →ₐ[R] B}
    (hf : Function.Surjective f) :
    Algebra.IsAssocFinitelyPresented R B := by
  obtain ⟨s, hs⟩ := Ideal.fg_of_isNoetherianRing (TwoSidedIdeal.ker f).asIdeal
  refine hA.of_surjective_ker_eq_span hf (s := s) (le_antisymm ?_ ?_)
  · intro a ha
    have ha' : a ∈ Ideal.span (s : Set A) := by
      rw [hs, TwoSidedIdeal.mem_asIdeal]
      exact ha
    clear ha
    induction ha' using Submodule.span_induction with
    | mem x hx => exact TwoSidedIdeal.subset_span hx
    | zero => exact TwoSidedIdeal.zero_mem _
    | add x y _ _ ihx ihy => exact TwoSidedIdeal.add_mem _ ihx ihy
    | smul c x _ ihx => exact TwoSidedIdeal.mul_mem_left _ c x ihx
  · refine TwoSidedIdeal.span_le.mpr fun x hx ↦ ?_
    rw [SetLike.mem_coe, ← TwoSidedIdeal.mem_asIdeal, ← hs]
    exact Ideal.subset_span hx

end Quotients

end Algebra

section Countability

/-- If both the scalar commutative semiring `R` and the alphabet `X` are countable, then
`FreeAlgebra R X` is countable. -/
theorem FreeAlgebra.countable_of_countable {R X : Type*} [CommSemiring R] [Countable R]
    [Countable X] : Countable (FreeAlgebra R X) := by
  have : Countable (FreeMonoid X) :=
    Countable.of_equiv (List X) FreeMonoid.toListEquiv.symm
  exact Countable.of_equiv (MonoidAlgebra R (FreeMonoid X))
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := R) (X := X)).toEquiv.symm

namespace Algebra

/-- Any family of pairwise non-isomorphic associatively finitely presented algebras over a countable
commutative ring $R$ has a countable index type. -/
theorem countable_of_pairwise_nonisomorphic_isAssocFinitelyPresented {R : Type*} [CommRing R]
    [Countable R] {ι : Type*} {A : ι → Type*} [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)]
    (hfp : ∀ i, Algebra.IsAssocFinitelyPresented R (A i))
    (hne : ∀ i j, i ≠ j → IsEmpty (A i ≃ₐ[R] A j)) :
    Countable ι := by
  have hcode : ∀ i : ι, ∃ p : Σ n : ℕ, Finset (FreeAlgebra R (Fin n) × FreeAlgebra R (Fin n)),
      Nonempty (RingQuot (fun x y : FreeAlgebra R (Fin p.1) ↦ (x, y) ∈ p.2) ≃ₐ[R] A i) := by
    intro i
    obtain ⟨n, s, he⟩ := (Algebra.isAssocFinitelyPresented_iff_exists_ringQuot_finset).mp (hfp i)
    exact ⟨⟨n, s⟩, he⟩
  choose code hcode_eq using hcode
  have : ∀ n : ℕ, Countable (FreeAlgebra R (Fin n)) := fun n ↦
    FreeAlgebra.countable_of_countable
  have : Countable (Σ n : ℕ, Finset (FreeAlgebra R (Fin n) × FreeAlgebra R (Fin n))) :=
    inferInstance
  refine Function.Injective.countable (f := code) fun i j hij ↦ ?_
  by_contra hneij
  obtain ⟨ei⟩ := hcode_eq i
  obtain ⟨ej⟩ := hcode_eq j
  have ecode :
      RingQuot (fun x y : FreeAlgebra R (Fin (code i).1) ↦ (x, y) ∈ (code i).2) ≃ₐ[R]
        RingQuot (fun x y : FreeAlgebra R (Fin (code j).1) ↦ (x, y) ∈ (code j).2) := by
    rw [hij]
  exact (hne i j hneij).false ((ei.symm.trans ecode).trans ej)

/-- Over any countable commutative ring `R : Type u`, there exists a countable family of
associatively finitely presented `R`-algebras in `Type u` representing every associatively finitely
presented `R`-algebra in `Type v` up to `R`-algebra isomorphism. -/
theorem exists_countable_rep_isAssocFinitelyPresented.{u, v} (R : Type u) [CommRing R]
    [Countable R] :
    ∃ (κ : Type u) (_ : Countable κ) (Rep : κ → Type u) (_ : ∀ k, Ring (Rep k))
      (_ : ∀ k, Algebra R (Rep k)),
      (∀ k, Algebra.IsAssocFinitelyPresented R (Rep k)) ∧
        ∀ (A : Type v) [Semiring A] [Algebra R A],
          Algebra.IsAssocFinitelyPresented R A → ∃ k, Nonempty (Rep k ≃ₐ[R] A) := by
  let κ : Type u :=
    Σ n : ULift.{u} ℕ, Finset (FreeAlgebra R (Fin n.down) × FreeAlgebra R (Fin n.down))
  have : ∀ n : ULift.{u} ℕ, Countable (FreeAlgebra R (Fin n.down)) := fun n ↦
    FreeAlgebra.countable_of_countable
  have hκ : Countable κ := inferInstance
  let Rep : κ → Type u := fun k ↦
    RingQuot (fun x y : FreeAlgebra R (Fin k.1.down) ↦ (x, y) ∈ k.2)
  refine ⟨κ, hκ, Rep, fun k ↦ inferInstance, fun k ↦ inferInstance, fun k ↦ ?_,
    fun A _ _ hA ↦ ?_⟩
  · exact Algebra.isAssocFinitelyPresented_ringQuot_finset k.2
  · obtain ⟨n, s, he⟩ := (Algebra.isAssocFinitelyPresented_iff_exists_ringQuot_finset).mp hA
    exact ⟨⟨ULift.up n, s⟩, he⟩

end Algebra

end Countability

end PresentationIndependence

/-! ### 2. Weighted `ℕ`-grading and weighted filtration on `FreeAlgebra R X` -/

section WeightedLength

namespace FreeMonoid

variable {X : Type*}

/-- The weighted length of a word `u : FreeMonoid X` with respect to generator weights `w : X → ℕ`,
defined as the sum of weights of its letters. -/
@[expose] def weightedLength (w : X → ℕ) (u : FreeMonoid X) : ℕ :=
  (u.toList.map w).sum

/-- Definitional unfolding of `FreeMonoid.weightedLength`. -/
theorem weightedLength_def (w : X → ℕ) (u : FreeMonoid X) :
    weightedLength w u = (u.toList.map w).sum :=
  rfl

@[simp, grind =]
theorem weightedLength_one (w : X → ℕ) :
    weightedLength w (1 : FreeMonoid X) = 0 :=
  rfl

@[simp, grind =]
theorem weightedLength_of (w : X → ℕ) (x : X) :
    weightedLength w (FreeMonoid.of x) = w x := by
  simp [weightedLength]

@[simp, grind =]
theorem weightedLength_mul (w : X → ℕ) (u v : FreeMonoid X) :
    weightedLength w (u * v) = weightedLength w u + weightedLength w v := by
  simp [weightedLength, FreeMonoid.toList_mul]

/-- When every generator has strictly positive weight, a word has weighted length `0` if and only if
it is the empty word `1`. -/
theorem weightedLength_eq_zero_iff_of_pos {w : X → ℕ} (hw : ∀ x, 0 < w x) {u : FreeMonoid X} :
    weightedLength w u = 0 ↔ u = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ weightedLength_one w⟩
  cases hlist : u.toList with
  | nil => exact FreeMonoid.ext hlist
  | cons a l =>
    rw [weightedLength_def, hlist, List.map_cons, List.sum_cons] at h
    have ha : 0 < w a := hw a
    omega

end FreeMonoid

end WeightedLength

namespace FreeAlgebra

section WeightedGrading

variable {R X : Type*} [CommSemiring R]

variable (R) in
/-- The `n`-th weighted homogeneous submodule of `FreeAlgebra R X` with respect to generator weights
`w : X → ℕ`, consisting of elements supported on words of weighted length `n`. -/
@[expose] noncomputable def weightedGrade (w : X → ℕ) (n : ℕ) :
    Submodule R (FreeAlgebra R X) where
  carrier := {x | ∀ u : FreeMonoid X, FreeMonoid.weightedLength w u ≠ n → coeff u x = 0}
  zero_mem' u _ := map_zero (coeff (R := R) u)
  add_mem' hx hy u hu := by rw [map_add, hx u hu, hy u hu, add_zero]
  smul_mem' r x hx u hu := by rw [map_smul, hx u hu, smul_zero]

variable (R) in
/-- Definitional characterization of `FreeAlgebra.weightedGrade R w n`. -/
theorem weightedGrade_def (w : X → ℕ) (n : ℕ) :
    (weightedGrade R w n : Set (FreeAlgebra R X)) =
      {x | ∀ u : FreeMonoid X, FreeMonoid.weightedLength w u ≠ n → coeff u x = 0} :=
  rfl

@[simp, grind =]
theorem mem_weightedGrade_iff {w : X → ℕ} {n : ℕ} {x : FreeAlgebra R X} :
    x ∈ weightedGrade R w n ↔
      ∀ u : FreeMonoid X, FreeMonoid.weightedLength w u ≠ n → coeff u x = 0 :=
  Iff.rfl

variable (R) in
/-- A word-basis vector `basisFreeMonoid R X u` of weighted length `n` lies in
`weightedGrade R w n`. -/
theorem basisFreeMonoid_mem_weightedGrade (w : X → ℕ) {n : ℕ} {u : FreeMonoid X}
    (hu : FreeMonoid.weightedLength w u = n) :
    basisFreeMonoid R X u ∈ weightedGrade R w n := by
  intro v hv
  refine coeff_basisFreeMonoid_of_ne fun heq ↦ hv ?_
  rw [← heq, hu]

variable (R) in
/-- Every generator `ι R x` lies in `weightedGrade R w (w x)`. -/
theorem ι_mem_weightedGrade (w : X → ℕ) (x : X) :
    ι R x ∈ weightedGrade R w (w x) := by
  have hι : ι R x = basisFreeMonoid R X (FreeMonoid.of x) := by simp
  rw [hι]
  exact basisFreeMonoid_mem_weightedGrade R w (FreeMonoid.weightedLength_of w x)

variable (R) in
/-- Every scalar `algebraMap R (FreeAlgebra R X) r` lies in `weightedGrade R w 0`. -/
theorem algebraMap_mem_weightedGrade_zero (w : X → ℕ) (r : R) :
    algebraMap R (FreeAlgebra R X) r ∈ weightedGrade R w 0 := by
  intro u hu
  rw [coeff_algebraMap_eq_ite]
  refine ite_eq_right_iff.mpr fun hnil ↦ False.elim (hu ?_)
  rw [FreeMonoid.weightedLength_def, hnil, List.map_nil, List.sum_nil]

variable (R) in
/-- `1 : FreeAlgebra R X` lies in `weightedGrade R w 0`. -/
theorem one_mem_weightedGrade_zero (w : X → ℕ) :
    (1 : FreeAlgebra R X) ∈ weightedGrade R w 0 := by
  simpa only [map_one] using algebraMap_mem_weightedGrade_zero R w 1

variable (R) in
/-- `FreeAlgebra.weightedGrade R w` is a multiplicative graded monoid of `R`-submodules. -/
instance instGradedMonoidWeightedGrade (w : X → ℕ) :
    SetLike.GradedMonoid (weightedGrade R w) where
  one_mem := one_mem_weightedGrade_zero R w
  mul_mem {i j x y} hx hy := by
    intro u hu
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hsplit : FreeMonoid.ofList (u.toList.take k) * FreeMonoid.ofList (u.toList.drop k) = u :=
      FreeMonoid.ext (List.take_append_drop k u.toList)
    have hsum : FreeMonoid.weightedLength w (FreeMonoid.ofList (u.toList.take k)) +
        FreeMonoid.weightedLength w (FreeMonoid.ofList (u.toList.drop k)) =
        FreeMonoid.weightedLength w u := by
      rw [← FreeMonoid.weightedLength_mul, hsplit]
    by_cases h1 : FreeMonoid.weightedLength w (FreeMonoid.ofList (u.toList.take k)) = i
    · have h2 : FreeMonoid.weightedLength w (FreeMonoid.ofList (u.toList.drop k)) ≠ j := by
        omega
      rw [hy _ h2, mul_zero]
    · rw [hx _ h1, zero_mul]

variable (R) in
/-- The `R`-linear projection onto the `n`-th weighted homogeneous component `weightedGrade R w n`,
retaining only words of weighted length `n`. -/
noncomputable def weightedProj (w : X → ℕ) (n : ℕ) :
    FreeAlgebra R X →ₗ[R] FreeAlgebra R X :=
  (basisFreeMonoid R X).constr R fun u ↦
    if FreeMonoid.weightedLength w u = n then basisFreeMonoid R X u else 0

/-- Extracting word coordinates from `weightedProj R w n x` keeps words of weighted length `n` and
kills all others. -/
@[simp, grind =]
theorem coeff_weightedProj (w : X → ℕ) (n : ℕ) (u : FreeMonoid X) (x : FreeAlgebra R X) :
    coeff u (weightedProj R w n x) =
      if FreeMonoid.weightedLength w u = n then coeff u x else 0 := by
  classical
  have h := LinearMap.congr_fun
    (f := (coeff u).comp (weightedProj R w n))
    (g := if FreeMonoid.weightedLength w u = n then coeff u else 0)
    ((basisFreeMonoid R X).ext fun v ↦ by
      simp only [LinearMap.comp_apply, weightedProj, Module.Basis.constr_basis]
      by_cases hv : FreeMonoid.weightedLength w v = n <;>
        by_cases hu : FreeMonoid.weightedLength w u = n
      · simp [hv, hu]
      · simp [hv, hu, show v.toList ≠ u.toList from fun heq ↦ hu (FreeMonoid.ext heq ▸ hv)]
      · simp [hv, hu, show v.toList ≠ u.toList from fun heq ↦ hv (FreeMonoid.ext heq ▸ hu)]
      · simp [hv, hu]) x
  simpa [apply_ite (fun f : FreeAlgebra R X →ₗ[R] R ↦ f x)] using h

/-- The image of `weightedProj R w n` always lies in `weightedGrade R w n`. -/
theorem weightedProj_mem_weightedGrade (w : X → ℕ) (n : ℕ) (x : FreeAlgebra R X) :
    weightedProj R w n x ∈ weightedGrade R w n := by
  intro u hu
  rw [coeff_weightedProj, ite_eq_right_iff.mpr fun h ↦ False.elim (hu h)]

/-- `weightedProj R w n` acts as the identity on `weightedGrade R w n`. -/
theorem weightedProj_of_mem_weightedGrade {w : X → ℕ} {n : ℕ} {x : FreeAlgebra R X}
    (hx : x ∈ weightedGrade R w n) :
    weightedProj R w n x = x := by
  refine ext_coeff fun u ↦ ?_
  rw [coeff_weightedProj]
  split_ifs with hu
  · rfl
  · exact (hx u hu).symm

/-- `weightedProj R w n` vanishes on `weightedGrade R w m` whenever `m ≠ n`. -/
theorem weightedProj_of_mem_weightedGrade_ne {w : X → ℕ} {m n : ℕ} {x : FreeAlgebra R X}
    (hx : x ∈ weightedGrade R w m) (hmn : m ≠ n) :
    weightedProj R w n x = 0 := by
  refine ext_coeff fun u ↦ ?_
  rw [coeff_weightedProj, map_zero]
  split_ifs with hu
  · exact hx u (hu.symm ▸ hmn.symm)
  · rfl

variable (R) in
/-- Canonical `R`-algebra decomposition homomorphism sending each generator `ι R x` into
weighted degree `w x` of `⨁ n : ℕ, weightedGrade R w n`. -/
private noncomputable def weightedDecomposeHom (w : X → ℕ) :
    FreeAlgebra R X →ₐ[R] ⨁ n : ℕ, weightedGrade R w n :=
  lift R fun x ↦ DirectSum.of (fun n : ℕ ↦ ↥(weightedGrade R w n)) (w x)
    ⟨ι R x, ι_mem_weightedGrade R w x⟩

private theorem weightedDecomposeHom_ι (w : X → ℕ) (x : X) :
    weightedDecomposeHom R w (ι R x) =
      DirectSum.of (fun n : ℕ ↦ ↥(weightedGrade R w n)) (w x)
        ⟨ι R x, ι_mem_weightedGrade R w x⟩ :=
  lift_ι_apply _ x

private theorem weightedDecomposeHom_basisFreeMonoid (w : X → ℕ) (u : FreeMonoid X) :
    weightedDecomposeHom R w (basisFreeMonoid R X u) =
      DirectSum.of (fun n : ℕ ↦ ↥(weightedGrade R w n)) (FreeMonoid.weightedLength w u)
        ⟨basisFreeMonoid R X u, basisFreeMonoid_mem_weightedGrade R w rfl⟩ := by
  induction u using FreeMonoid.inductionOn' with
  | one =>
    have h1 : basisFreeMonoid R X (1 : FreeMonoid X) = 1 := by simp
    have hlen : FreeMonoid.weightedLength w (1 : FreeMonoid X) = 0 :=
      FreeMonoid.weightedLength_one w
    conv_lhs => rw [h1, map_one]
    exact DirectSum.of_eq_of_gradedMonoid_eq (Sigma.subtype_ext hlen.symm h1.symm)
  | of_mul a v ih =>
    have hmul : basisFreeMonoid R X (FreeMonoid.of a * v) = ι R a * basisFreeMonoid R X v := by
      simp
    have hlen : FreeMonoid.weightedLength w (FreeMonoid.of a * v) =
        w a + FreeMonoid.weightedLength w v := by
      rw [FreeMonoid.weightedLength_mul, FreeMonoid.weightedLength_of]
    conv_lhs => rw [hmul, map_mul, ih, weightedDecomposeHom_ι]
    rw [DirectSum.of_mul_of]
    exact DirectSum.of_eq_of_gradedMonoid_eq (Sigma.subtype_ext hlen.symm hmul.symm)

variable (R) in
/-- `FreeAlgebra R X` is internally `ℕ`-graded by `FreeAlgebra.weightedGrade R w`. -/
noncomputable instance instGradedAlgebraWeightedGrade (w : X → ℕ) :
    GradedAlgebra (weightedGrade R w) :=
  GradedAlgebra.ofAlgHom (weightedGrade R w)
    (lift R fun x ↦ DirectSum.of (fun n : ℕ ↦ ↥(weightedGrade R w n)) (w x)
      ⟨ι R x, ι_mem_weightedGrade R w x⟩)
    (by
      ext x
      simp)
    (fun n x ↦ by
      rcases x with ⟨x, hx⟩
      dsimp only [Subtype.coe_mk]
      change weightedDecomposeHom R w x = _
      have hrepr : x = ∑ u ∈ ((basisFreeMonoid R X).repr x).support,
          coeff u x • basisFreeMonoid R X u := by
        conv_lhs => rw [← (basisFreeMonoid R X).linearCombination_repr x]
        rw [Finsupp.linearCombination_apply, Finsupp.sum]
        simp only [repr_basisFreeMonoid_apply]
      have hlen : ∀ u ∈ ((basisFreeMonoid R X).repr x).support,
          FreeMonoid.weightedLength w u = n := fun u hu ↦ by
        by_contra hne
        exact (Finsupp.mem_support_iff.mp hu) (by rw [repr_basisFreeMonoid_apply]; exact hx u hne)
      conv_lhs => rw [hrepr]
      rw [map_sum]
      let g : FreeMonoid X → ↥(weightedGrade R w n) := fun u ↦
        if hu : FreeMonoid.weightedLength w u = n then
          ⟨coeff u x • basisFreeMonoid R X u,
            Submodule.smul_mem _ _ (basisFreeMonoid_mem_weightedGrade R w hu)⟩
        else 0
      have hterm : ∀ u ∈ ((basisFreeMonoid R X).repr x).support,
          weightedDecomposeHom R w (coeff u x • basisFreeMonoid R X u) =
            DirectSum.of (fun k : ℕ ↦ ↥(weightedGrade R w k)) n (g u) := by
        intro u hu
        have hlu : FreeMonoid.weightedLength w u = n := hlen u hu
        rw [map_smul, weightedDecomposeHom_basisFreeMonoid, ← DirectSum.of_smul]
        refine DirectSum.of_eq_of_gradedMonoid_eq (Sigma.subtype_ext hlu ?_)
        change coeff u x • basisFreeMonoid R X u = (g u : FreeAlgebra R X)
        simp only [g, hlu, ↓reduceDIte]
      rw [Finset.sum_congr rfl hterm, ← map_sum]
      congr 1
      refine Subtype.ext ?_
      rw [Submodule.coe_sum]
      refine (Finset.sum_congr rfl fun u hu ↦ ?_).trans hrepr.symm
      simp only [g, hlen u hu, ↓reduceDIte])

/-- The `n`-th graded component of `x : FreeAlgebra R X` in the `weightedGrade R w` decomposition
has the same word coordinates as `weightedProj R w n x`. -/
@[simp]
theorem coeff_decompose_weightedGrade (w : X → ℕ) (n : ℕ) (u : FreeMonoid X)
    (x : FreeAlgebra R X) :
    coeff u ((DirectSum.decompose (weightedGrade R w) x n : weightedGrade R w n) :
      FreeAlgebra R X) = if FreeMonoid.weightedLength w u = n then coeff u x else 0 := by
  classical
  have hproj : ((DirectSum.decompose (weightedGrade R w) x n : weightedGrade R w n) :
      FreeAlgebra R X) = weightedProj R w n x := by
    have hsum : x = ∑ k ∈ (DirectSum.decompose (weightedGrade R w) x).support,
        ((DirectSum.decompose (weightedGrade R w) x k : weightedGrade R w k) :
          FreeAlgebra R X) :=
      (DirectSum.sum_support_decompose (weightedGrade R w) x).symm
    conv_rhs => rw [hsum, map_sum]
    by_cases hn : n ∈ (DirectSum.decompose (weightedGrade R w) x).support
    · rw [Finset.sum_eq_single n]
      · exact (weightedProj_of_mem_weightedGrade
          (DirectSum.decompose (weightedGrade R w) x n).2).symm
      · intro k _ hkn
        exact weightedProj_of_mem_weightedGrade_ne
          (DirectSum.decompose (weightedGrade R w) x k).2 hkn
      · intro hnot; exact False.elim (hnot hn)
    · have hzero : DirectSum.decompose (weightedGrade R w) x n = 0 :=
        DFinsupp.notMem_support_iff.mp hn
      rw [hzero, ZeroMemClass.coe_zero]
      symm
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkn : k ≠ n := fun h ↦ hn (h ▸ hk)
      exact weightedProj_of_mem_weightedGrade_ne
        (DirectSum.decompose (weightedGrade R w) x k).2 hkn
  rw [hproj, coeff_weightedProj]

/-- When all generator weights are strictly positive, the degree-`0` weighted homogeneous component
consists precisely of the scalar multiples `algebraMap R (FreeAlgebra R X) r`. -/
theorem mem_weightedGrade_zero_iff_of_pos {w : X → ℕ} (hw : ∀ i, 0 < w i)
    {x : FreeAlgebra R X} :
    x ∈ weightedGrade R w 0 ↔ ∃ r : R, x = algebraMap R (FreeAlgebra R X) r := by
  refine ⟨fun hx ↦ ⟨coeff (1 : FreeMonoid X) x, ext_coeff fun u ↦ ?_⟩, ?_⟩
  · rw [coeff_algebraMap_eq_ite]
    by_cases hu : u.toList = []
    · have hu1 : u = 1 := FreeMonoid.ext hu
      simp [hu1]
    · have hu1 : u ≠ 1 := fun h ↦ hu (by rw [h, FreeMonoid.toList_one])
      have hne : FreeMonoid.weightedLength w u ≠ 0 :=
        mt (FreeMonoid.weightedLength_eq_zero_iff_of_pos hw).mp hu1
      simp [hu, hx u hne]
  · rintro ⟨r, rfl⟩
    exact algebraMap_mem_weightedGrade_zero R w r

end WeightedGrading

section WeightedFiltration

variable {R X : Type*} [CommRing R]

variable (R) in
/-- The `n`-th step of the ascending weighted filtration on `FreeAlgebra R X`, consisting of
elements supported on words of weighted length at most `n`. -/
@[expose] noncomputable def weightedFiltration (w : X → ℕ) (n : ℕ) :
    Submodule R (FreeAlgebra R X) where
  carrier := {x | ∀ u : FreeMonoid X, n < FreeMonoid.weightedLength w u → coeff u x = 0}
  zero_mem' u _ := map_zero (coeff (R := R) u)
  add_mem' hx hy u hu := by rw [map_add, hx u hu, hy u hu, add_zero]
  smul_mem' r x hx u hu := by rw [map_smul, hx u hu, smul_zero]

variable (R) in
/-- Definitional characterization of `FreeAlgebra.weightedFiltration R w n`. -/
theorem weightedFiltration_def (w : X → ℕ) (n : ℕ) :
    (weightedFiltration R w n : Set (FreeAlgebra R X)) =
      {x | ∀ u : FreeMonoid X, n < FreeMonoid.weightedLength w u → coeff u x = 0} :=
  rfl

@[simp, grind =]
theorem mem_weightedFiltration_iff {w : X → ℕ} {n : ℕ} {x : FreeAlgebra R X} :
    x ∈ weightedFiltration R w n ↔
      ∀ u : FreeMonoid X, n < FreeMonoid.weightedLength w u → coeff u x = 0 :=
  Iff.rfl

variable (R) in
/-- `FreeAlgebra.weightedFiltration R w` is monotone in the degree bound `n`. -/
theorem weightedFiltration_mono (w : X → ℕ) : Monotone (weightedFiltration R w) :=
  fun _ _ hmn _ hx u hu ↦ hx u (lt_of_le_of_lt hmn hu)

variable (R) in
/-- `weightedGrade R w k` is contained in `weightedFiltration R w n` whenever `k ≤ n`. -/
theorem weightedGrade_le_weightedFiltration (w : X → ℕ) {k n : ℕ} (hkn : k ≤ n) :
    weightedGrade R w k ≤ weightedFiltration R w n :=
  fun _ hx u hu ↦ hx u (by omega)

variable (R) in
/-- `FreeAlgebra.weightedFiltration R w` is a multiplicative graded monoid of `R`-submodules. -/
instance instGradedMonoidWeightedFiltration (w : X → ℕ) :
    SetLike.GradedMonoid (weightedFiltration R w) where
  one_mem := weightedGrade_le_weightedFiltration R w le_rfl (one_mem_weightedGrade_zero R w)
  mul_mem {m n x y} hx hy := by
    intro u hu
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hsplit : FreeMonoid.ofList (u.toList.take k) * FreeMonoid.ofList (u.toList.drop k) = u :=
      FreeMonoid.ext (List.take_append_drop k u.toList)
    have hsum : FreeMonoid.weightedLength w (FreeMonoid.ofList (u.toList.take k)) +
        FreeMonoid.weightedLength w (FreeMonoid.ofList (u.toList.drop k)) =
        FreeMonoid.weightedLength w u := by
      rw [← FreeMonoid.weightedLength_mul, hsplit]
    by_cases hm : m < FreeMonoid.weightedLength w (FreeMonoid.ofList (u.toList.take k))
    · rw [hx _ hm, zero_mul]
    · have hn : n < FreeMonoid.weightedLength w (FreeMonoid.ofList (u.toList.drop k)) := by
        omega
      rw [hy _ hn, mul_zero]

variable (R) in
/-- `FreeAlgebra.weightedFiltration R w` is an increasing ring filtration on `FreeAlgebra R X`. -/
instance instIsRingFiltrationWeightedFiltration (w : X → ℕ) :
    IsRingFiltration (weightedFiltration R w)
      (Algebra.Filtration.prev (weightedFiltration R w)) :=
  Algebra.Filtration.isRingFiltration (weightedFiltration_mono R w)

variable (R) in
/-- `FreeAlgebra.weightedFiltration R w` is an exhaustive filtration on `FreeAlgebra R X`. -/
instance instIsExhaustiveWeightedFiltration (w : X → ℕ) :
    Algebra.Filtration.IsExhaustive (weightedFiltration R w) := by
  rw [Algebra.Filtration.isExhaustive_iff_forall_exists_mem (weightedFiltration_mono R w)]
  intro x
  let S := ((basisFreeMonoid R X).repr x).support
  refine ⟨S.sup (FreeMonoid.weightedLength w), fun u hu ↦ ?_⟩
  by_contra hne
  have huS : u ∈ S := Finsupp.mem_support_iff.mpr (by rwa [repr_basisFreeMonoid_apply])
  have hle : FreeMonoid.weightedLength w u ≤ S.sup (FreeMonoid.weightedLength w) :=
    Finset.le_sup (f := FreeMonoid.weightedLength w) huS
  omega

variable (R) in
private noncomputable def weightedAssociatedGradedTo (w : X → ℕ) :
    FreeAlgebra R X →ₐ[R] Algebra.Filtration.AssociatedGraded (weightedFiltration R w) :=
  lift R fun i ↦
    Algebra.Filtration.symbol (weightedFiltration R w) (w i)
      ⟨ι R i, weightedGrade_le_weightedFiltration R w le_rfl (ι_mem_weightedGrade R w i)⟩

private theorem weightedAssociatedGradedTo_ι (w : X → ℕ) (i : X) :
    weightedAssociatedGradedTo R w (ι R i) =
      Algebra.Filtration.symbol (weightedFiltration R w) (w i)
        ⟨ι R i, weightedGrade_le_weightedFiltration R w le_rfl (ι_mem_weightedGrade R w i)⟩ :=
  lift_ι_apply _ i

private theorem weightedAssociatedGradedTo_basisFreeMonoid (w : X → ℕ) (u : FreeMonoid X) :
    weightedAssociatedGradedTo R w (basisFreeMonoid R X u) =
      Algebra.Filtration.symbol (weightedFiltration R w) (FreeMonoid.weightedLength w u)
        ⟨basisFreeMonoid R X u,
          weightedGrade_le_weightedFiltration R w le_rfl
            (basisFreeMonoid_mem_weightedGrade R w rfl)⟩ := by
  induction u using FreeMonoid.inductionOn' with
  | one =>
    have h1 : basisFreeMonoid R X (1 : FreeMonoid X) = 1 := by simp
    conv_lhs => rw [h1, map_one]
    rw [← Algebra.Filtration.symbol_one (weightedFiltration R w)]
    change Algebra.Filtration.symbol (weightedFiltration R w) 0 ⟨1, _⟩ =
      Algebra.Filtration.symbol (weightedFiltration R w) 0 ⟨basisFreeMonoid R X 1, _⟩
    exact congrArg (Algebra.Filtration.symbol (weightedFiltration R w) 0) (Subtype.ext h1.symm)
  | of_mul a v ih =>
    have hmul : basisFreeMonoid R X (FreeMonoid.of a * v) = ι R a * basisFreeMonoid R X v := by
      simp
    have hlen : FreeMonoid.weightedLength w (FreeMonoid.of a * v) =
        w a + FreeMonoid.weightedLength w v := by
      rw [FreeMonoid.weightedLength_mul, FreeMonoid.weightedLength_of]
    conv_lhs => rw [hmul, map_mul, ih, weightedAssociatedGradedTo_ι]
    rw [Algebra.Filtration.symbol_mul_symbol]
    have hcongr : ∀ {m n : ℕ} (hmn : m = n) {a b : FreeAlgebra R X}
        (ha : a ∈ weightedFiltration R w m) (hb : b ∈ weightedFiltration R w n),
        a = b →
          Algebra.Filtration.symbol (weightedFiltration R w) m ⟨a, ha⟩ =
            Algebra.Filtration.symbol (weightedFiltration R w) n ⟨b, hb⟩ := by
      intro m n hmn a b ha hb hab
      subst hmn; subst hab; rfl
    exact hcongr hlen.symm _ _ hmul.symm

private theorem weightedAssociatedGradedTo_of_mem_weightedGrade {w : X → ℕ} {n : ℕ}
    {x : FreeAlgebra R X} (hx : x ∈ weightedGrade R w n) :
    weightedAssociatedGradedTo R w x =
      Algebra.Filtration.symbol (weightedFiltration R w) n
        ⟨x, weightedGrade_le_weightedFiltration R w le_rfl hx⟩ := by
  have hrepr : x = ∑ u ∈ ((basisFreeMonoid R X).repr x).support,
      coeff u x • basisFreeMonoid R X u := by
    conv_lhs => rw [← (basisFreeMonoid R X).linearCombination_repr x]
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    simp only [repr_basisFreeMonoid_apply]
  have hlen : ∀ u ∈ ((basisFreeMonoid R X).repr x).support,
      FreeMonoid.weightedLength w u = n := fun u hu ↦ by
    by_contra hne
    exact (Finsupp.mem_support_iff.mp hu) (by rw [repr_basisFreeMonoid_apply]; exact hx u hne)
  conv_lhs => rw [hrepr]
  rw [map_sum]
  let g : FreeMonoid X → ↥(weightedFiltration R w n) := fun u ↦
    if hu : FreeMonoid.weightedLength w u = n then
      ⟨coeff u x • basisFreeMonoid R X u,
        Submodule.smul_mem _ _
          (weightedGrade_le_weightedFiltration R w le_rfl
            (basisFreeMonoid_mem_weightedGrade R w hu))⟩
    else 0
  have hterm : ∀ u ∈ ((basisFreeMonoid R X).repr x).support,
      weightedAssociatedGradedTo R w (coeff u x • basisFreeMonoid R X u) =
        Algebra.Filtration.symbol (weightedFiltration R w) n (g u) := by
    intro u hu
    have hlu : FreeMonoid.weightedLength w u = n := hlen u hu
    rw [map_smul, weightedAssociatedGradedTo_basisFreeMonoid, ← map_smul]
    have hcongr : ∀ {m k : ℕ} (hmk : m = k) {a b : FreeAlgebra R X}
        (ha : a ∈ weightedFiltration R w m) (hb : b ∈ weightedFiltration R w k),
        a = b →
          Algebra.Filtration.symbol (weightedFiltration R w) m ⟨a, ha⟩ =
            Algebra.Filtration.symbol (weightedFiltration R w) k ⟨b, hb⟩ := by
      intro m k hmk a b ha hb hab
      subst hmk; subst hab; rfl
    refine hcongr hlu _ _ ?_
    change coeff u x • basisFreeMonoid R X u = (g u : FreeAlgebra R X)
    simp only [g, hlu, ↓reduceDIte]
  rw [Finset.sum_congr rfl hterm, ← map_sum]
  congr 1
  refine Subtype.ext ?_
  rw [Submodule.coe_sum]
  refine (Finset.sum_congr rfl fun u hu ↦ ?_).trans hrepr.symm
  simp only [g, hlen u hu, ↓reduceDIte]

private theorem weightedProj_eq_zero_of_mem_prev {w : X → ℕ} {n : ℕ} {x : FreeAlgebra R X}
    (hx : x ∈ Algebra.Filtration.prev (weightedFiltration R w) n) :
    weightedProj R w n x = 0 := by
  cases n with
  | zero =>
    rw [Algebra.Filtration.prev_zero, Submodule.mem_bot] at hx
    rw [hx, map_zero]
  | succ k =>
    rw [Algebra.Filtration.prev_succ] at hx
    refine ext_coeff fun u ↦ ?_
    rw [coeff_weightedProj, map_zero]
    split_ifs with hu
    · exact hx u (by omega)
    · rfl

private theorem weightedProj_mul_of_mem_weightedFiltration {w : X → ℕ} {i j : ℕ}
    {x y : FreeAlgebra R X}
    (hx : x ∈ weightedFiltration R w i) (hy : y ∈ weightedFiltration R w j) :
    weightedProj R w (i + j) (x * y) = weightedProj R w i x * weightedProj R w j y := by
  refine ext_coeff fun u ↦ ?_
  rw [coeff_weightedProj, coeff_mul, coeff_mul]
  by_cases hu : FreeMonoid.weightedLength w u = i + j
  · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hu)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [coeff_weightedProj, coeff_weightedProj]
    have hsplit : FreeMonoid.ofList (u.toList.take k) * FreeMonoid.ofList (u.toList.drop k) = u :=
      FreeMonoid.ext (List.take_append_drop k u.toList)
    have hsum : FreeMonoid.weightedLength w (FreeMonoid.ofList (u.toList.take k)) +
        FreeMonoid.weightedLength w (FreeMonoid.ofList (u.toList.drop k)) = i + j := by
      rw [← FreeMonoid.weightedLength_mul, hsplit, hu]
    by_cases h1 : FreeMonoid.weightedLength w (FreeMonoid.ofList (u.toList.take k)) = i
    · have h2 : FreeMonoid.weightedLength w (FreeMonoid.ofList (u.toList.drop k)) = j := by
        omega
      simp [h1, h2]
    · by_cases hlt : i < FreeMonoid.weightedLength w (FreeMonoid.ofList (u.toList.take k))
      · simp [h1, hx _ hlt]
      · have hgt : j < FreeMonoid.weightedLength w (FreeMonoid.ofList (u.toList.drop k)) := by
          omega
        simp [h1, hy _ hgt]
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hu h)]
    symm
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [coeff_weightedProj, coeff_weightedProj]
    have hsplit : FreeMonoid.ofList (u.toList.take k) * FreeMonoid.ofList (u.toList.drop k) = u :=
      FreeMonoid.ext (List.take_append_drop k u.toList)
    have hsum : FreeMonoid.weightedLength w (FreeMonoid.ofList (u.toList.take k)) +
        FreeMonoid.weightedLength w (FreeMonoid.ofList (u.toList.drop k)) =
        FreeMonoid.weightedLength w u := by
      rw [← FreeMonoid.weightedLength_mul, hsplit]
    split_ifs with h1 h2
    · exact False.elim (hu (by omega))
    · simp
    · simp
    · simp

variable (R) in
private noncomputable def weightedAssociatedGradedFromPiece (w : X → ℕ) (n : ℕ) :
    Algebra.Filtration.GradedPiece (weightedFiltration R w) n →ₗ[R] FreeAlgebra R X :=
  Submodule.liftQ ((Algebra.Filtration.prev (weightedFiltration R w) n).comap
      (weightedFiltration R w n).subtype)
    ((weightedProj R w n).comp (weightedFiltration R w n).subtype)
    (fun _ hx ↦ LinearMap.mem_ker.mpr (weightedProj_eq_zero_of_mem_prev hx))

variable (R) in
private noncomputable def weightedAssociatedGradedFromLin (w : X → ℕ) :
    Algebra.Filtration.AssociatedGraded (weightedFiltration R w) →ₗ[R] FreeAlgebra R X :=
  DirectSum.toModule R ℕ (FreeAlgebra R X) (weightedAssociatedGradedFromPiece R w)

private theorem weightedAssociatedGradedFromLin_symbol (w : X → ℕ) (n : ℕ)
    (x : weightedFiltration R w n) :
    weightedAssociatedGradedFromLin R w
      (Algebra.Filtration.symbol (weightedFiltration R w) n x) = weightedProj R w n x.1 := by
  change (DirectSum.toModule R ℕ (FreeAlgebra R X) (weightedAssociatedGradedFromPiece R w))
    (DirectSum.lof R ℕ _ n (Algebra.Filtration.principalSymbol (weightedFiltration R w) n x)) = _
  rw [DirectSum.toModule_lof, weightedAssociatedGradedFromPiece]
  rfl

variable (R) in
private noncomputable def weightedAssociatedGradedFrom (w : X → ℕ) :
    Algebra.Filtration.AssociatedGraded (weightedFiltration R w) →ₐ[R] FreeAlgebra R X :=
  AlgHom.ofLinearMap (weightedAssociatedGradedFromLin R w)
    (by
      rw [← Algebra.Filtration.symbol_one (weightedFiltration R w),
        weightedAssociatedGradedFromLin_symbol]
      exact weightedProj_of_mem_weightedGrade (one_mem_weightedGrade_zero R w))
    (fun u v ↦ by
      refine DirectSum.induction_on u (by simp) (fun i a ↦ ?_)
        (fun x y ihx ihy ↦ by rw [add_mul, map_add, map_add, ihx, ihy, add_mul])
      obtain ⟨x, rfl⟩ := Algebra.Filtration.principalSymbol_surjective (weightedFiltration R w) i a
      refine DirectSum.induction_on v (by simp) (fun j b ↦ ?_)
        (fun y z ihy ihz ↦ by rw [mul_add, map_add, map_add, ihy, ihz, mul_add])
      obtain ⟨y, rfl⟩ := Algebra.Filtration.principalSymbol_surjective (weightedFiltration R w) j b
      have hx : DirectSum.of (Algebra.Filtration.GradedPiece (weightedFiltration R w)) i
          (Algebra.Filtration.principalSymbol (weightedFiltration R w) i x) =
          Algebra.Filtration.symbol (weightedFiltration R w) i x := by
        rw [← DirectSum.lof_eq_of R, Algebra.Filtration.lof_principalSymbol]
      have hy : DirectSum.of (Algebra.Filtration.GradedPiece (weightedFiltration R w)) j
          (Algebra.Filtration.principalSymbol (weightedFiltration R w) j y) =
          Algebra.Filtration.symbol (weightedFiltration R w) j y := by
        rw [← DirectSum.lof_eq_of R, Algebra.Filtration.lof_principalSymbol]
      rw [hx, hy, Algebra.Filtration.symbol_mul_symbol,
        weightedAssociatedGradedFromLin_symbol, weightedAssociatedGradedFromLin_symbol,
        weightedAssociatedGradedFromLin_symbol]
      exact weightedProj_mul_of_mem_weightedFiltration x.2 y.2)

variable (R) in
/-- Canonical $R$-algebra isomorphism identifying `FreeAlgebra R X` with the associated graded
algebra of its ascending weighted filtration `FreeAlgebra.weightedFiltration R w`. -/
noncomputable def weightedAssociatedGradedEquiv (w : X → ℕ) :
    FreeAlgebra R X ≃ₐ[R] Algebra.Filtration.AssociatedGraded (weightedFiltration R w) :=
  AlgEquiv.ofAlgHom (weightedAssociatedGradedTo R w) (weightedAssociatedGradedFrom R w)
    (by
      apply AlgHom.toLinearMap_injective
      refine DirectSum.linearMap_ext R fun n ↦ LinearMap.ext fun a ↦ ?_
      obtain ⟨x, rfl⟩ := Algebra.Filtration.principalSymbol_surjective (weightedFiltration R w) n a
      change weightedAssociatedGradedTo R w
        (weightedAssociatedGradedFromLin R w
          (Algebra.Filtration.symbol (weightedFiltration R w) n x)) =
        Algebra.Filtration.symbol (weightedFiltration R w) n x
      rw [weightedAssociatedGradedFromLin_symbol,
        weightedAssociatedGradedTo_of_mem_weightedGrade (weightedProj_mem_weightedGrade w n x.1),
        ← sub_eq_zero, ← map_sub, Algebra.Filtration.symbol_eq_zero_iff]
      cases n with
      | zero =>
        rw [Algebra.Filtration.prev_zero, Submodule.mem_bot, Submodule.coe_sub, sub_eq_zero]
        refine ext_coeff fun u ↦ ?_
        rw [coeff_weightedProj]
        split_ifs with hu
        · rfl
        · exact (x.2 u (Nat.pos_of_ne_zero hu)).symm
      | succ k =>
        rw [Algebra.Filtration.prev_succ]
        intro u hu
        rw [Submodule.coe_sub, map_sub, coeff_weightedProj]
        split_ifs with hlen
        · exact sub_self _
        · rw [zero_sub, neg_eq_zero]
          exact x.2 u (by omega))
    (by
      refine FreeAlgebra.hom_ext (funext fun i ↦ ?_)
      simp only [Function.comp_apply, AlgHom.comp_apply, AlgHom.id_apply,
        weightedAssociatedGradedTo_ι]
      change weightedAssociatedGradedFromLin R w
        (Algebra.Filtration.symbol (weightedFiltration R w) (w i)
          ⟨ι R i, weightedGrade_le_weightedFiltration R w le_rfl (ι_mem_weightedGrade R w i)⟩) =
        ι R i
      rw [weightedAssociatedGradedFromLin_symbol]
      exact weightedProj_of_mem_weightedGrade (ι_mem_weightedGrade R w i))

/-- On any weighted homogeneous element `x ∈ weightedGrade R w n`, `weightedAssociatedGradedEquiv`
sends `x` to its degree-`n` symbol in `AssociatedGraded (weightedFiltration R w)`. -/
theorem weightedAssociatedGradedEquiv_of_mem_weightedGrade (w : X → ℕ) {n : ℕ}
    {x : FreeAlgebra R X} (hx : x ∈ weightedGrade R w n) :
    weightedAssociatedGradedEquiv R w x =
      Algebra.Filtration.symbol (weightedFiltration R w) n
        ⟨x, weightedGrade_le_weightedFiltration R w le_rfl hx⟩ :=
  weightedAssociatedGradedTo_of_mem_weightedGrade hx

/-- Evaluation of `weightedAssociatedGradedEquiv R w` on a generator `ι R i`. -/
@[simp, grind =]
theorem weightedAssociatedGradedEquiv_ι (w : X → ℕ) (i : X) :
    weightedAssociatedGradedEquiv R w (ι R i) =
      Algebra.Filtration.symbol (weightedFiltration R w) (w i)
        ⟨ι R i, weightedGrade_le_weightedFiltration R w le_rfl (ι_mem_weightedGrade R w i)⟩ :=
  weightedAssociatedGradedEquiv_of_mem_weightedGrade w (ι_mem_weightedGrade R w i)

/-- The inverse of `weightedAssociatedGradedEquiv R w` evaluates a degree-`n` symbol of
`x : weightedFiltration R w n` to the degree-`n` weighted homogeneous projection
`weightedProj R w n x.1`. -/
@[simp, grind =]
theorem weightedAssociatedGradedEquiv_symm_symbol (w : X → ℕ) {n : ℕ}
    (x : weightedFiltration R w n) :
    (weightedAssociatedGradedEquiv R w).symm
      (Algebra.Filtration.symbol (weightedFiltration R w) n x) = weightedProj R w n x.1 :=
  weightedAssociatedGradedFromLin_symbol w n x

end WeightedFiltration

/-! ### 3. Right-letter free left-module decomposition of the augmentation ideal -/

section RightLetterCoord

variable {R X : Type*} [CommSemiring R]

variable (R) in
/-- For a generator `i : X`, the `R`-linear right-letter coordinate operator
`FreeAlgebra R X →ₗ[R] FreeAlgebra R X` sending a word basis vector `e_{v * i}` to `e_v` and
killing all words not ending with `i`. -/
noncomputable def rightLetterCoord (i : X) : FreeAlgebra R X →ₗ[R] FreeAlgebra R X := by
  classical
  exact (basisFreeMonoid R X).constr R fun u ↦
    match u.toList.reverse with
    | [] => 0
    | a :: l => if a = i then basisFreeMonoid R X (FreeMonoid.ofList l.reverse) else 0

/-- For every word `v : FreeMonoid X`, the `v`-coordinate of `rightLetterCoord R i x` equals the
`(v * FreeMonoid.of i)`-coordinate of `x`. -/
@[simp, grind =]
theorem coeff_rightLetterCoord (i : X) (v : FreeMonoid X) (x : FreeAlgebra R X) :
    coeff v (rightLetterCoord R i x) = coeff (v * FreeMonoid.of i) x := by
  classical
  refine LinearMap.congr_fun
    (f := (coeff v).comp (rightLetterCoord R i))
    (g := coeff (v * FreeMonoid.of i))
    ((basisFreeMonoid R X).ext fun u ↦ ?_) x
  simp only [LinearMap.comp_apply, rightLetterCoord, Module.Basis.constr_basis,
    coeff_basisFreeMonoid]
  have hvi : (v * FreeMonoid.of i).toList = v.toList ++ [i] := by
    simp [FreeMonoid.toList_mul]
  cases hrev : u.toList.reverse with
  | nil =>
    have hunil : u.toList = [] := List.reverse_eq_nil_iff.mp hrev
    simp [hunil, hvi]
  | cons a l =>
    have hu : u.toList = l.reverse ++ [a] := by
      have h := congrArg List.reverse hrev
      simpa [List.reverse_reverse, List.reverse_cons] using h
    rw [hu, hvi]
    by_cases hai : a = i
    · subst hai
      simp only [↓reduceIte, coeff_basisFreeMonoid, List.append_cancel_right_eq]
    · have hne : l.reverse ++ [a] ≠ v.toList ++ [i] := by
        intro heq
        have hlast := congrArg List.reverse heq
        simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
          List.cons.injEq] at hlast
        exact hai hlast.1
      simp [hai, hne]

@[simp, grind =]
theorem rightLetterCoord_algebraMap (i : X) (r : R) :
    rightLetterCoord R i (algebraMap R (FreeAlgebra R X) r) = 0 := by
  refine ext_coeff fun v ↦ ?_
  rw [coeff_rightLetterCoord, coeff_algebraMap_eq_ite, map_zero]
  refine ite_eq_right_iff.mpr fun hnil ↦ ?_
  have hlen := congrArg List.length hnil
  simp [FreeMonoid.toList_mul] at hlen

@[simp, grind =]
theorem rightLetterCoord_one (i : X) :
    rightLetterCoord R i (1 : FreeAlgebra R X) = 0 := by
  simpa only [map_one] using rightLetterCoord_algebraMap (R := R) i 1

@[simp, grind =]
theorem rightLetterCoord_ι [DecidableEq X] (j i : X) :
    rightLetterCoord R j (ι R i) = if i = j then 1 else 0 := by
  refine ext_coeff fun v ↦ ?_
  rw [coeff_rightLetterCoord, coeff_ι_eq_ite]
  have hvj : (v * FreeMonoid.of j).toList = v.toList ++ [j] := by
    simp [FreeMonoid.toList_mul]
  rw [hvj]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl), coeff_one_eq_ite]
    by_cases hv : v.toList = []
    · simp [hv]
    · have hne : v.toList ++ [i] ≠ [i] := by
        intro heq
        have hlen := congrArg List.length heq
        simp only [List.length_append, List.length_singleton, Nat.add_eq_right] at hlen
        exact hv (List.length_eq_zero_iff.mp hlen)
      simp [hv, hne]
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hij h), map_zero]
    refine ite_eq_right_iff.mpr fun heq ↦ False.elim (hij ?_)
    have hrev := congrArg List.reverse heq
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.cons.injEq] at hrev
    exact hrev.1.symm

/-- Left-module linearity of `rightLetterCoord R i` on products whose right factor has zero constant
term: if `coeff 1 b = 0`, then `rightLetterCoord R i (a * b) = a * rightLetterCoord R i b`. -/
theorem rightLetterCoord_mul_of_coeff_one_eq_zero (i : X) {a b : FreeAlgebra R X}
    (hb : coeff (1 : FreeMonoid X) b = 0) :
    rightLetterCoord R i (a * b) = a * rightLetterCoord R i b := by
  refine ext_coeff fun v ↦ ?_
  rw [coeff_rightLetterCoord, coeff_mul, coeff_mul]
  have hvlen : (v * FreeMonoid.of i).toList.length = v.toList.length + 1 := by
    simp [FreeMonoid.toList_mul]
  rw [hvlen, Finset.sum_range_succ]
  have hlast : coeff (FreeMonoid.ofList ((v * FreeMonoid.of i).toList.drop
      (v.toList.length + 1))) b = 0 := by
    have hdrop : (v * FreeMonoid.of i).toList.drop (v.toList.length + 1) = [] := by
      rw [← hvlen, List.drop_length]
    rw [hdrop]
    exact hb
  rw [hlast, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have hle : k ≤ v.toList.length := Nat.le_of_lt_succ hk
  have hvi : (v * FreeMonoid.of i).toList = v.toList ++ [i] := by
    simp [FreeMonoid.toList_mul]
  have htake : (v * FreeMonoid.of i).toList.take k = v.toList.take k := by
    rw [hvi, List.take_append_of_le_length hle]
  have hdrop : FreeMonoid.ofList ((v * FreeMonoid.of i).toList.drop k) =
      FreeMonoid.ofList (v.toList.drop k) * FreeMonoid.of i := by
    apply FreeMonoid.ext
    rw [hvi, FreeMonoid.toList_ofList, FreeMonoid.toList_mul, FreeMonoid.toList_ofList,
      FreeMonoid.toList_of, List.drop_append_of_le_length hle]
  rw [htake, hdrop, coeff_rightLetterCoord]

/-- Applying `rightLetterCoord R j` to `a * ι R i` recovers `a` when `i = j` and `0` otherwise. -/
@[simp, grind =]
theorem rightLetterCoord_mul_ι [DecidableEq X] (j i : X) (a : FreeAlgebra R X) :
    rightLetterCoord R j (a * ι R i) = if i = j then a else 0 := by
  have h1 : coeff (1 : FreeMonoid X) (ι R i) = 0 := by
    simp
  rw [rightLetterCoord_mul_of_coeff_one_eq_zero j h1, rightLetterCoord_ι]
  split_ifs <;> simp

/-- **Right-letter free left-module decomposition**: over a finite alphabet `X`, every element
`b : FreeAlgebra R X` with zero constant term decomposes as
`∑ i : X, rightLetterCoord R i b * ι R i = b`. -/
theorem sum_rightLetterCoord_mul_ι [Fintype X] {b : FreeAlgebra R X}
    (hb : coeff (1 : FreeMonoid X) b = 0) :
    ∑ i : X, rightLetterCoord R i b * ι R i = b := by
  classical
  refine ext_coeff fun u ↦ ?_
  cases hrev : u.toList.reverse with
  | nil =>
    have hu1 : u = 1 := FreeMonoid.ext (List.reverse_eq_nil_iff.mp hrev)
    rw [hu1, hb, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [coeff_mul]
    simp
  | cons a l =>
    have hu : u = FreeMonoid.ofList l.reverse * FreeMonoid.of a := by
      apply FreeMonoid.ext
      have h := congrArg List.reverse hrev
      simpa [FreeMonoid.toList_mul, List.reverse_reverse, List.reverse_cons] using h
    rw [map_sum]
    have hterm : ∀ i : X,
        coeff u (rightLetterCoord R i b * ι R i) =
          if i = a then coeff u b else 0 := by
      intro i
      rw [coeff_mul]
      have hulen : u.toList.length = l.reverse.length + 1 := by
        rw [hu]
        simp [FreeMonoid.toList_mul]
      rw [hulen, Finset.sum_range_succ, Finset.sum_range_succ]
      have hinit : ∑ k ∈ Finset.range l.reverse.length,
          coeff (FreeMonoid.ofList (u.toList.take k)) (rightLetterCoord R i b) *
            coeff (FreeMonoid.ofList (u.toList.drop k)) (ι R i) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        have hdrop_len : (u.toList.drop k).length ≠ 1 := by
          rw [List.length_drop, hulen]
          omega
        have hne : u.toList.drop k ≠ [i] := fun heq ↦
          hdrop_len (by rw [heq, List.length_singleton])
        rw [coeff_ι_eq_ite, FreeMonoid.toList_ofList,
          ite_eq_right_iff.mpr fun h ↦ False.elim (hne h), mul_zero]
      have hlast : coeff (FreeMonoid.ofList (u.toList.drop (l.reverse.length + 1))) (ι R i) =
          0 := by
        rw [coeff_ι_eq_ite, FreeMonoid.toList_ofList, ← hulen, List.drop_length]
        simp
      rw [hinit, zero_add, hlast, mul_zero, add_zero]
      have htake : FreeMonoid.ofList (u.toList.take l.reverse.length) =
          FreeMonoid.ofList l.reverse := by
        apply FreeMonoid.ext
        rw [hu, FreeMonoid.toList_ofList, FreeMonoid.toList_ofList, FreeMonoid.toList_mul,
          FreeMonoid.toList_ofList, List.take_left]
      have hdrop : u.toList.drop l.reverse.length = [a] := by
        rw [hu, FreeMonoid.toList_mul, FreeMonoid.toList_ofList, FreeMonoid.toList_of,
          List.drop_left]
      rw [htake, coeff_ι_eq_ite, FreeMonoid.toList_ofList, hdrop]
      by_cases hia : i = a
      · subst hia
        simp [coeff_rightLetterCoord, ← hu]
      · have hne : ([a] : List X) ≠ [i] := fun h ↦ hia (List.cons.inj h).1.symm
        simp [hne, hia]
    simp [hterm]

/-- Uniqueness of coefficients in the right-letter decomposition over a finite alphabet `X`:
`rightLetterCoord R j (∑ i : X, f i * ι R i) = f j`. -/
theorem rightLetterCoord_sum_mul_ι [Fintype X] (j : X)
    (f : X → FreeAlgebra R X) :
    rightLetterCoord R j (∑ i : X, f i * ι R i) = f j := by
  classical
  rw [map_sum]
  simp

end RightLetterCoord

/-! ### 4. Concrete `[Nontrivial]` separation witnesses -/

section SeparationWitnesses

/-- Concrete witness over `ℚ` on `Fin 2` with non-uniform weights `w = ![1, 2]`: the element
`ι ℚ 0 ^ 2 + ι ℚ 1` lies in `weightedGrade ℚ w 2`, while `ι ℚ 0` does not. -/
theorem weightedGrade_rat_fin2_witness :
    let w : Fin 2 → ℕ := ![1, 2]
    ι ℚ (0 : Fin 2) ^ 2 + ι ℚ (1 : Fin 2) ∈ weightedGrade ℚ w 2 ∧
      ι ℚ (0 : Fin 2) ∉ weightedGrade ℚ w 2 := by
  intro w
  refine ⟨?_, ?_⟩
  · have h0 : ι ℚ (0 : Fin 2) ∈ weightedGrade ℚ w 1 := ι_mem_weightedGrade ℚ w 0
    have h0sq : ι ℚ (0 : Fin 2) ^ 2 ∈ weightedGrade ℚ w 2 := by
      rw [sq]
      exact SetLike.mul_mem_graded h0 h0
    have h1 : ι ℚ (1 : Fin 2) ∈ weightedGrade ℚ w 2 := ι_mem_weightedGrade ℚ w 1
    exact (weightedGrade ℚ w 2).add_mem h0sq h1
  · intro hmem
    have hzero : coeff (FreeMonoid.of (0 : Fin 2)) (ι ℚ (0 : Fin 2)) = 0 :=
      hmem (FreeMonoid.of 0) (by decide)
    rw [coeff_of_ι_self] at hzero
    exact one_ne_zero hzero

/-- Concrete witness for `rightLetterCoord` on `FreeAlgebra ℚ (Fin 2)`: on
`x = ι ℚ 0 * ι ℚ 1 + ι ℚ 1 * ι ℚ 0`, the right-letter coordinates at `1` and `0` extract `ι ℚ 0`
and `ι ℚ 1` respectively (which are distinct). -/
theorem rightLetterCoord_rat_fin2_witness :
    let x : FreeAlgebra ℚ (Fin 2) := ι ℚ 0 * ι ℚ 1 + ι ℚ 1 * ι ℚ 0
    rightLetterCoord ℚ (1 : Fin 2) x = ι ℚ 0 ∧
      rightLetterCoord ℚ (0 : Fin 2) x = ι ℚ 1 ∧
      rightLetterCoord ℚ (1 : Fin 2) x ≠ rightLetterCoord ℚ (0 : Fin 2) x := by
  intro x
  have h1 : rightLetterCoord ℚ (1 : Fin 2) x = ι ℚ 0 := by
    simp [x]
  have h0 : rightLetterCoord ℚ (0 : Fin 2) x = ι ℚ 1 := by
    simp [x]
  refine ⟨h1, h0, ?_⟩
  rw [h1, h0]
  intro heq
  have hc := congrArg (coeff (R := ℚ) (FreeMonoid.of (0 : Fin 2))) heq
  simp at hc

end SeparationWitnesses

end FreeAlgebra
