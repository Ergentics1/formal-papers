module

public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.DiagonalBraiding
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient

/-!
# Woronowicz–Kharchenko Nichols Radical and Graded Nichols Algebra Quotient

Over a commutative ring `R`, the intersection of the kernels of `ε ∘ ∂_w` over all finite words
`w : List I` forms the Woronowicz–Kharchenko Nichols radical `NicholsAlgebra.nicholsRadical q`: a
homogeneous two-sided ideal of `FreeAlgebra R I` disjoint from `FreeAlgebra.degreeLeSubmodule R I 1`
(`T^0(V) ⊕ T^1(V)`), contained in `FreeAlgebra.augFiltration R I 2` (`⨁_{n ≥ 2} T^n(V)`), and
universally maximal among all `R`-submodules contained in `ker(ε)` and stable under every braided
skew derivation `∂_k`.

Quotienting `FreeAlgebra R I` by `NicholsAlgebra.nicholsIdeal q` constructs the `ℕ`-graded Nichols
algebra `NicholsAlgebra q` (`NicholsAlgebra.nicholsHomogeneousSubmodule`,
`NicholsAlgebra.instGradedAlgebra`, `NicholsAlgebra.nicholsHomogeneousProj`) with canonical quotient
map `NicholsAlgebra.mk q`, counit `NicholsAlgebra.counit q`, universal `R`-algebra lift
`NicholsAlgebra.lift q`, canonical low-degree `R`-linear isomorphisms
`R ≃ₗ[R] 𝔅^0(q)` (`NicholsAlgebra.nicholsHomogeneousZeroLinearEquiv`) and
`T^1(V) ≃ₗ[R] 𝔅^1(q)` / `(I →₀ R) ≃ₗ[R] 𝔅^1(q)` (`NicholsAlgebra.nicholsHomogeneousOneLinearEquiv`,
`NicholsAlgebra.finsuppEquivNicholsHomogeneousOne`), linearly independent generators
`NicholsAlgebra.ι q`, graded descended braiding twists and skew derivations
(`NicholsAlgebra.nicholsRowTwist`, `NicholsAlgebra.nicholsColTwist`,
`NicholsAlgebra.nicholsSkewDeriv`) with common kernel `𝔅^0(q) = R · 1`, and the characteristic-free
pure-power vanishing criterion `NicholsAlgebra.ι q i ^ n = 0 ↔ QAnalogue.qFactorial (q i i) n = 0`.

## Main declarations

- `NicholsAlgebra.nicholsRadical`, `NicholsAlgebra.nicholsRadical_maximal`,
  `NicholsAlgebra.homogeneousProj_mem_nicholsRadical`,
  `NicholsAlgebra.degreeLeSubmodule_one_inf_nicholsRadical`,
  `NicholsAlgebra.nicholsIdeal`, `NicholsAlgebra.nicholsIdeal_isHomogeneous`,
  `NicholsAlgebra.nicholsIdeal_le_augFiltration_two`:
  Woronowicz–Kharchenko Nichols radical, universal maximality, homogeneity, low-degree
  disjointness, and containment in `FreeAlgebra.augFiltration R I 2`.
- `NicholsAlgebra`, `NicholsAlgebra.mk`, `NicholsAlgebra.ι`, `NicholsAlgebra.linearIndependent_ι`,
  `NicholsAlgebra.lift`, `NicholsAlgebra.counit`:
  Nichols algebra quotient, generator embedding, universal lift, and augmentation counit.
- `NicholsAlgebra.nicholsHomogeneousSubmodule`, `NicholsAlgebra.instGradedAlgebra`,
  `NicholsAlgebra.nicholsHomogeneousProj`, `NicholsAlgebra.nicholsHomogeneousQuotientLinearEquiv`,
  `NicholsAlgebra.nicholsHomogeneousZeroLinearEquiv`,
  `NicholsAlgebra.nicholsHomogeneousOneLinearEquiv`,
  `NicholsAlgebra.finsuppEquivNicholsHomogeneousOne`:
  internal `ℕ`-grading `𝔅(q) = ⨁_{n ≥ 0} 𝔅^n(q)`, graded projections, quotient characterization
  `T^n(V) / (ℐ(q) ∩ T^n(V)) ≃ₗ[R] 𝔅^n(q)`, and degree-`0`/`1` `R`-linear isomorphisms.
- `NicholsAlgebra.nicholsRowTwist`, `NicholsAlgebra.nicholsColTwist`,
  `NicholsAlgebra.nicholsSkewDeriv`, `NicholsAlgebra.forall_nicholsSkewDeriv_eq_zero_iff`,
  `NicholsAlgebra.forall_nicholsSkewDeriv_eq_zero_iff_mem_homogeneousSubmodule_zero`,
  `NicholsAlgebra.ι_pow_mem_nicholsRadical_iff`, `NicholsAlgebra.ι_pow_eq_zero_iff`:
  graded descended operators, scalar kernel characterization, and pure-power vanishing criterion.
-/

@[expose] public section

open scoped DirectSum Matrix

namespace NicholsAlgebra

/-! ### 1. Woronowicz–Kharchenko Nichols radical -/

section NicholsRadical

variable {I R : Type*} [CommRing R]

/-- The Woronowicz–Kharchenko Nichols radical of `FreeAlgebra R I` associated to `q : Matrix I I R`,
consisting of all elements annihilated by `ε ∘ ∂_w` for every word `w : List I`. -/
noncomputable def nicholsRadical (q : Matrix I I R) : Submodule R (FreeAlgebra R I) where
  carrier := {u | ∀ w : List I, FreeAlgebra.algebraMapInv (iteratedSkewDeriv q w u) = 0}
  zero_mem' _ := by rw [map_zero, map_zero]
  add_mem' hu hv w := by rw [map_add, map_add, hu w, hv w, add_zero]
  smul_mem' _ _ hu w := by rw [map_smul, map_smul, hu w, smul_zero]

theorem nicholsRadical_def (q : Matrix I I R) :
    nicholsRadical q =
      { carrier := {u | ∀ w : List I, FreeAlgebra.algebraMapInv (iteratedSkewDeriv q w u) = 0}
        zero_mem' := fun _ ↦ by rw [map_zero, map_zero]
        add_mem' := fun hu hv w ↦ by rw [map_add, map_add, hu w, hv w, add_zero]
        smul_mem' := fun _ _ hu w ↦ by rw [map_smul, map_smul, hu w, smul_zero] } := rfl

/-- Membership in `nicholsRadical q` unfolded as vanishing of `ε ∘ ∂_w` on all words `w`. -/
@[grind =] theorem mem_nicholsRadical_iff {q : Matrix I I R} {u : FreeAlgebra R I} :
    u ∈ nicholsRadical q ↔
      ∀ w : List I, FreeAlgebra.algebraMapInv (iteratedSkewDeriv q w u) = 0 := Iff.rfl

/-- `nicholsRadical q` is contained in the augmentation ideal `ker(FreeAlgebra.algebraMapInv)`. -/
theorem algebraMapInv_eq_zero_of_mem_nicholsRadical {q : Matrix I I R} {u : FreeAlgebra R I}
    (hu : u ∈ nicholsRadical q) : FreeAlgebra.algebraMapInv u = 0 := hu []

/-- `nicholsRadical q` is stable under every braided skew derivation `skewDeriv q k`. -/
theorem skewDeriv_mem_nicholsRadical {q : Matrix I I R} (k : I) {u : FreeAlgebra R I}
    (hu : u ∈ nicholsRadical q) : skewDeriv q k u ∈ nicholsRadical q := fun w ↦ by
  simpa [iteratedSkewDeriv_concat_apply] using hu (w ++ [k])

/-- Recursive one-step characterization of membership in `nicholsRadical q`:
`u ∈ nicholsRadical q` iff `ε(u) = 0` and `∂_k(u) ∈ nicholsRadical q` for all `k : I`. -/
theorem mem_nicholsRadical_iff_step {q : Matrix I I R} {u : FreeAlgebra R I} :
    u ∈ nicholsRadical q ↔
      FreeAlgebra.algebraMapInv u = 0 ∧ ∀ k : I, skewDeriv q k u ∈ nicholsRadical q := by
  refine ⟨fun hu ↦ ⟨hu [], fun k ↦ skewDeriv_mem_nicholsRadical k hu⟩, fun ⟨h0, hstep⟩ w ↦ ?_⟩
  induction w using List.reverseRecOn with
  | nil => exact h0
  | append_singleton w k _ => simpa [iteratedSkewDeriv_concat_apply] using hstep k w

/-- `nicholsRadical q` is stable under every row braiding endomorphism `rowTwist q i`. -/
theorem rowTwist_mem_nicholsRadical {q : Matrix I I R} (i : I) {u : FreeAlgebra R I}
    (hu : u ∈ nicholsRadical q) : rowTwist q i u ∈ nicholsRadical q := fun w ↦ by
  rw [iteratedSkewDeriv_rowTwist, map_smul, algebraMapInv_rowTwist, hu w, smul_zero]

/-- `nicholsRadical q` is stable under every column braiding endomorphism `colTwist q k`. -/
theorem colTwist_mem_nicholsRadical {q : Matrix I I R} (k : I) {u : FreeAlgebra R I}
    (hu : u ∈ nicholsRadical q) : colTwist q k u ∈ nicholsRadical q := fun w ↦ by
  rw [iteratedSkewDeriv_colTwist, map_smul, algebraMapInv_colTwist, hu w, smul_zero]

/-- Left ideal absorption of `nicholsRadical q`: if `u ∈ nicholsRadical q`, then
`a * u ∈ nicholsRadical q` for all `a : FreeAlgebra R I`. -/
theorem mul_mem_nicholsRadical_left {q : Matrix I I R} (a : FreeAlgebra R I)
    {u : FreeAlgebra R I} (hu : u ∈ nicholsRadical q) : a * u ∈ nicholsRadical q := by
  intro w
  induction w using List.reverseRecOn generalizing a u with
  | nil =>
    have hu0 : FreeAlgebra.algebraMapInv u = 0 := hu []
    simp only [iteratedSkewDeriv_nil, LinearMap.id_apply, map_mul, hu0, mul_zero]
  | append_singleton w k ih =>
    rw [iteratedSkewDeriv_concat_apply, skewDeriv_mul, map_add, map_add, ih _ hu,
      ih _ (skewDeriv_mem_nicholsRadical k hu), add_zero]

/-- Right ideal absorption of `nicholsRadical q`: if `u ∈ nicholsRadical q`, then
`u * b ∈ nicholsRadical q` for all `b : FreeAlgebra R I`. -/
theorem mul_mem_nicholsRadical_right {q : Matrix I I R} {u : FreeAlgebra R I}
    (hu : u ∈ nicholsRadical q) (b : FreeAlgebra R I) : u * b ∈ nicholsRadical q := by
  intro w
  induction w using List.reverseRecOn generalizing u b with
  | nil =>
    have hu0 : FreeAlgebra.algebraMapInv u = 0 := hu []
    simp only [iteratedSkewDeriv_nil, LinearMap.id_apply, map_mul, hu0, zero_mul]
  | append_singleton w k ih =>
    rw [iteratedSkewDeriv_concat_apply, skewDeriv_mul, map_add, map_add,
      ih (skewDeriv_mem_nicholsRadical k hu) _, ih (colTwist_mem_nicholsRadical k hu) _, add_zero]

/-- Universal maximality of `nicholsRadical q`: every `R`-submodule `J` of `FreeAlgebra R I`
contained in `ker(algebraMapInv)` and invariant under `skewDeriv q k` for all `k` satisfies
`J ≤ nicholsRadical q`. -/
theorem nicholsRadical_maximal {q : Matrix I I R} (J : Submodule R (FreeAlgebra R I))
    (hcounit : ∀ u ∈ J, FreeAlgebra.algebraMapInv u = 0)
    (hstable : ∀ k : I, ∀ u ∈ J, skewDeriv q k u ∈ J) : J ≤ nicholsRadical q := by
  intro u hu w
  have hw_mem : ∀ v : List I, ∀ x ∈ J, iteratedSkewDeriv q v x ∈ J := fun v ↦ by
    induction v with
    | nil => intro x hx; simpa using hx
    | cons k v ih => intro x hx; exact hstable k _ (ih x hx)
  exact hcounit _ (hw_mem w u hu)

/-- Homogeneous projections preserve `nicholsRadical q`. -/
theorem homogeneousProj_mem_nicholsRadical {q : Matrix I I R} (n : ℕ) {u : FreeAlgebra R I}
    (hu : u ∈ nicholsRadical q) :
    FreeAlgebra.homogeneousProj R I n u ∈ nicholsRadical q := by
  intro w
  rcases lt_trichotomy w.length n with hlt | heq | hgt
  · have hmem := iteratedSkewDeriv_mem_homogeneousSubmodule_sub q w (Nat.le_of_lt hlt)
      (FreeAlgebra.homogeneousProj_mem_homogeneousSubmodule n u)
    rw [FreeAlgebra.algebraMapInv_eq_coeff_one]
    exact (FreeAlgebra.mem_homogeneousSubmodule_iff_coeff.mp hmem) 1 (by simp; omega)
  · subst heq
    have hproj := homogeneousProj_iteratedSkewDeriv q w 0 u
    rw [Nat.zero_add] at hproj
    rw [← hproj, FreeAlgebra.algebraMapInv_eq_coeff_one, FreeAlgebra.coeff_homogeneousProj]
    have huw : FreeAlgebra.algebraMapInv (iteratedSkewDeriv q w u) = 0 := hu w
    simp [← FreeAlgebra.algebraMapInv_eq_coeff_one, huw]
  · rw [iteratedSkewDeriv_eq_zero_of_lt_length q w hgt
      (FreeAlgebra.homogeneousProj_mem_homogeneousSubmodule n u), map_zero]

/-- An element `u : FreeAlgebra R I` belongs to `nicholsRadical q` if and only if all of its
homogeneous components `FreeAlgebra.homogeneousProj R I n u` belong to `nicholsRadical q`. -/
theorem mem_nicholsRadical_iff_homogeneousProj {q : Matrix I I R} {u : FreeAlgebra R I} :
    u ∈ nicholsRadical q ↔
      ∀ n : ℕ, FreeAlgebra.homogeneousProj R I n u ∈ nicholsRadical q := by
  refine ⟨fun hu n ↦ homogeneousProj_mem_nicholsRadical n hu, fun h w ↦ ?_⟩
  have hproj := homogeneousProj_iteratedSkewDeriv q w 0 u
  rw [Nat.zero_add] at hproj
  have hw0 : FreeAlgebra.algebraMapInv
      (iteratedSkewDeriv q w (FreeAlgebra.homogeneousProj R I w.length u)) = 0 := h w.length w
  rw [← hproj, FreeAlgebra.algebraMapInv_eq_coeff_one, FreeAlgebra.coeff_homogeneousProj] at hw0
  simpa [← FreeAlgebra.algebraMapInv_eq_coeff_one] using hw0

@[simp, grind =] theorem algebraMap_mem_nicholsRadical_iff {q : Matrix I I R} {r : R} :
    algebraMap R (FreeAlgebra R I) r ∈ nicholsRadical q ↔ r = 0 :=
  ⟨fun hr ↦ by simpa using hr [], fun hr ↦ by subst hr; exact (nicholsRadical q).zero_mem⟩

/-- Over a nontrivial commutative ring `R`, no generator `FreeAlgebra.ι R i` lies in
`nicholsRadical q`. -/
theorem ι_notMem_nicholsRadical [Nontrivial R] (q : Matrix I I R) (i : I) :
    FreeAlgebra.ι R i ∉ nicholsRadical q := by
  intro hi
  have h1 : (1 : R) = 0 := by simpa [iteratedSkewDeriv_cons_apply] using hi [i]
  exact one_ne_zero h1

@[simp] theorem one_inf_nicholsRadical (q : Matrix I I R) :
    (1 : Submodule R (FreeAlgebra R I)) ⊓ nicholsRadical q = ⊥ := by
  rw [eq_bot_iff]
  intro u hu
  rcases Submodule.mem_inf.mp hu with ⟨hu0, hur⟩
  rw [Submodule.mem_bot]
  obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hu0
  rw [algebraMap_mem_nicholsRadical_iff.mp hur, map_zero]

/-- Degree-`0` disjointness: `homogeneousSubmodule R I 0 ⊓ nicholsRadical q = ⊥`. -/
theorem homogeneousSubmodule_zero_inf_nicholsRadical (q : Matrix I I R) :
    FreeAlgebra.homogeneousSubmodule R I 0 ⊓ nicholsRadical q = ⊥ := by
  rw [FreeAlgebra.homogeneousSubmodule_zero, one_inf_nicholsRadical]

/-- Degree-`1` disjointness: `homogeneousSubmodule R I 1 ⊓ nicholsRadical q = ⊥`. -/
@[simp] theorem homogeneousSubmodule_one_inf_nicholsRadical (q : Matrix I I R) :
    FreeAlgebra.homogeneousSubmodule R I 1 ⊓ nicholsRadical q = ⊥ := by
  rw [eq_bot_iff]
  intro u hu
  rcases Submodule.mem_inf.mp hu with ⟨hu1, hur⟩
  rw [Submodule.mem_bot]
  rw [FreeAlgebra.homogeneousSubmodule_one, Finsupp.mem_span_range_iff_exists_finsupp] at hu1
  obtain ⟨c, rfl⟩ := hu1
  have hc : c = 0 := by
    ext a; classical
    by_cases ha_mem : a ∈ c.support
    · have ha : FreeAlgebra.algebraMapInv (iteratedSkewDeriv q [a] _) = 0 := hur [a]
      simp only [iteratedSkewDeriv_cons_apply, iteratedSkewDeriv_nil, LinearMap.id_apply,
        Finsupp.sum, map_sum, map_smul, smul_eq_mul] at ha
      rw [Finset.sum_eq_single a] at ha
      · simpa using ha
      · intro b _ hba; simp [skewDeriv_ι_of_ne q hba]
      · intro hnot; exact False.elim (hnot ha_mem)
    · exact Finsupp.notMem_support_iff.mp ha_mem
  simp [hc]

/-- Direct-sum low-degree disjointness `(T^0(V) ⊕ T^1(V)) ∩ ℐ(q) = 0`:
`FreeAlgebra.degreeLeSubmodule R I 1 ⊓ nicholsRadical q = ⊥`. -/
@[simp] theorem degreeLeSubmodule_one_inf_nicholsRadical (q : Matrix I I R) :
    FreeAlgebra.degreeLeSubmodule R I 1 ⊓ nicholsRadical q = ⊥ := by
  rw [eq_bot_iff]
  intro u hu
  rcases Submodule.mem_inf.mp hu with ⟨hdeg, hur⟩
  rw [Submodule.mem_bot]
  have hsum := FreeAlgebra.sum_homogeneousProj_of_mem_degreeLeSubmodule hdeg
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hsum
  have h0 : FreeAlgebra.homogeneousProj R I 0 u = 0 := by
    rw [← Submodule.mem_bot (R := R), ← homogeneousSubmodule_zero_inf_nicholsRadical q]
    exact ⟨FreeAlgebra.homogeneousProj_mem_homogeneousSubmodule 0 u,
      homogeneousProj_mem_nicholsRadical 0 hur⟩
  have h1 : FreeAlgebra.homogeneousProj R I 1 u = 0 := by
    rw [← Submodule.mem_bot (R := R), ← homogeneousSubmodule_one_inf_nicholsRadical q]
    exact ⟨FreeAlgebra.homogeneousProj_mem_homogeneousSubmodule 1 u,
      homogeneousProj_mem_nicholsRadical 1 hur⟩
  rw [← hsum, h0, h1, add_zero]

/-- Every element of `nicholsRadical q` has vanishing word coordinates in degrees `< 2`
(`ℐ(q) ⊆ ⨁_{n ≥ 2} T^n(V)`). -/
theorem nicholsRadical_le_augFiltration_two (q : Matrix I I R) :
    nicholsRadical q ≤ (FreeAlgebra.augFiltration R I 2).restrictScalars R := by
  intro u hu
  rw [Submodule.restrictScalars_mem, FreeAlgebra.mem_augFiltration_iff]
  intro w hw
  rcases hlen : w.toList.length with _ | _ | m
  · have h0 : FreeAlgebra.homogeneousProj R I 0 u = 0 := by
      rw [← Submodule.mem_bot (R := R), ← homogeneousSubmodule_zero_inf_nicholsRadical q]
      exact ⟨FreeAlgebra.homogeneousProj_mem_homogeneousSubmodule 0 u,
        homogeneousProj_mem_nicholsRadical 0 hu⟩
    have hc := congrArg (FreeAlgebra.coeff w) h0
    simpa [hlen] using hc
  · have h1 : FreeAlgebra.homogeneousProj R I 1 u = 0 := by
      rw [← Submodule.mem_bot (R := R), ← homogeneousSubmodule_one_inf_nicholsRadical q]
      exact ⟨FreeAlgebra.homogeneousProj_mem_homogeneousSubmodule 1 u,
        homogeneousProj_mem_nicholsRadical 1 hu⟩
    have hc := congrArg (FreeAlgebra.coeff w) h1
    simpa [hlen] using hc
  · omega

/-- The Woronowicz–Kharchenko Nichols radical bundled as a two-sided `Ideal (FreeAlgebra R I)`. -/
noncomputable def nicholsIdeal (q : Matrix I I R) : Ideal (FreeAlgebra R I) where
  carrier := nicholsRadical q
  zero_mem' := (nicholsRadical q).zero_mem
  add_mem' := (nicholsRadical q).add_mem
  smul_mem' a _ hu := mul_mem_nicholsRadical_left a hu

theorem nicholsIdeal_def (q : Matrix I I R) :
    nicholsIdeal q =
      { carrier := nicholsRadical q
        zero_mem' := (nicholsRadical q).zero_mem
        add_mem' := (nicholsRadical q).add_mem
        smul_mem' := fun a _ hu ↦ mul_mem_nicholsRadical_left a hu } := rfl

@[simp, grind =] theorem mem_nicholsIdeal_iff {q : Matrix I I R} {u : FreeAlgebra R I} :
    u ∈ nicholsIdeal q ↔ u ∈ nicholsRadical q := Iff.rfl

/-- `nicholsIdeal q` is a two-sided ideal of `FreeAlgebra R I`. -/
instance instIsTwoSidedNicholsIdeal (q : Matrix I I R) :
    (nicholsIdeal q).IsTwoSided := ⟨fun {_} b ha ↦ mul_mem_nicholsRadical_right (q := q) ha b⟩

/-- `nicholsIdeal q` is homogeneous with respect to `FreeAlgebra.homogeneousSubmodule R I`. -/
theorem nicholsIdeal_isHomogeneous (q : Matrix I I R) :
    (nicholsIdeal q).IsHomogeneous (FreeAlgebra.homogeneousSubmodule R I) :=
  fun n _ hu ↦ homogeneousProj_mem_nicholsRadical n hu

/-- Containment `nicholsIdeal q ≤ FreeAlgebra.augFiltration R I 2` (`ℐ(q) ⊆ ⨁_{n ≥ 2} T^n(V)`). -/
theorem nicholsIdeal_le_augFiltration_two (q : Matrix I I R) :
    nicholsIdeal q ≤ FreeAlgebra.augFiltration R I 2 :=
  fun _ hu ↦ nicholsRadical_le_augFiltration_two q hu

end NicholsRadical

end NicholsAlgebra

/-- The Nichols algebra `NicholsAlgebra q` associated to a diagonal braiding matrix
`q : Matrix I I R` over a commutative ring `R`, defined as the quotient of `FreeAlgebra R I`
by the two-sided Woronowicz–Kharchenko Nichols ideal `NicholsAlgebra.nicholsIdeal q`. -/
def NicholsAlgebra {I R : Type*} [CommRing R] (q : Matrix I I R) : Type _ :=
  FreeAlgebra R I ⧸ NicholsAlgebra.nicholsIdeal q

namespace NicholsAlgebra

/-! ### 2. Nichols algebra quotient, counit, and internal `ℕ`-grading -/

section NicholsAlgebraAPI

variable {I R : Type*} [CommRing R]

/-- Ring structure on `NicholsAlgebra q`. -/
noncomputable instance instRing (q : Matrix I I R) : Ring (NicholsAlgebra q) :=
  Ideal.Quotient.ring (nicholsIdeal q)

/-- `R`-algebra structure on `NicholsAlgebra q`. -/
noncomputable instance instAlgebra (q : Matrix I I R) : Algebra R (NicholsAlgebra q) :=
  Ideal.Quotient.algebra R

/-- `Inhabited` instance on `NicholsAlgebra q` defaulted at `0`. -/
noncomputable instance instInhabited (q : Matrix I I R) : Inhabited (NicholsAlgebra q) := ⟨0⟩

/-- Over a nontrivial commutative ring `R`, `NicholsAlgebra q` is nontrivial. -/
instance instNontrivial [Nontrivial R] (q : Matrix I I R) : Nontrivial (NicholsAlgebra q) := by
  change Nontrivial (FreeAlgebra R I ⧸ nicholsIdeal q)
  rw [Ideal.Quotient.nontrivial_iff]
  intro htop
  have h1 : algebraMap R (FreeAlgebra R I) 1 ∈ nicholsRadical q := by
    rw [map_one, ← mem_nicholsIdeal_iff, htop]; exact Submodule.mem_top
  exact one_ne_zero (algebraMap_mem_nicholsRadical_iff.mp h1)

/-- Canonical surjective `R`-algebra quotient morphism `FreeAlgebra R I →ₐ[R] NicholsAlgebra q`. -/
noncomputable def mk (q : Matrix I I R) : FreeAlgebra R I →ₐ[R] NicholsAlgebra q :=
  Ideal.Quotient.mkₐ R (nicholsIdeal q)

theorem mk_def (q : Matrix I I R) : mk q = Ideal.Quotient.mkₐ R (nicholsIdeal q) := rfl

/-- Surjectivity of the quotient map `NicholsAlgebra.mk q`. -/
theorem mk_surjective (q : Matrix I I R) : Function.Surjective (mk q) :=
  Ideal.Quotient.mkₐ_surjective R (nicholsIdeal q)

@[simp, grind =] theorem mk_eq_zero_iff {q : Matrix I I R} {u : FreeAlgebra R I} :
    mk q u = 0 ↔ u ∈ nicholsRadical q := Ideal.Quotient.eq_zero_iff_mem

theorem mk_eq_mk_iff {q : Matrix I I R} {u v : FreeAlgebra R I} :
    mk q u = mk q v ↔ u - v ∈ nicholsRadical q := Ideal.Quotient.mk_eq_mk_iff_sub_mem u v

/-- Extensionality of `R`-algebra homomorphisms out of `NicholsAlgebra q`. -/
@[ext] theorem algHom_ext {q : Matrix I I R} {A : Type*} [Semiring A] [Algebra R A]
    {f g : NicholsAlgebra q →ₐ[R] A} (h : f.comp (mk q) = g.comp (mk q)) : f = g :=
  Ideal.Quotient.algHom_ext _ h

/-- The `i`-th degree-`1` braided generator of `NicholsAlgebra q`. -/
noncomputable def ι (q : Matrix I I R) (i : I) : NicholsAlgebra q := mk q (FreeAlgebra.ι R i)

theorem ι_def (q : Matrix I I R) (i : I) : ι q i = mk q (FreeAlgebra.ι R i) := rfl

@[simp, grind =] theorem mk_ι (q : Matrix I I R) (i : I) : mk q (FreeAlgebra.ι R i) = ι q i := rfl

/-- Over a nontrivial commutative ring `R`, every generator `NicholsAlgebra.ι q i` is nonzero. -/
@[simp] theorem ι_ne_zero [Nontrivial R] (q : Matrix I I R) (i : I) : ι q i ≠ 0 := by
  rw [ι_def, Ne, mk_eq_zero_iff]; exact ι_notMem_nicholsRadical q i

/-- `R`-linear independence of the degree-`1` generators `NicholsAlgebra.ι q`. -/
theorem linearIndependent_ι (q : Matrix I I R) : LinearIndependent R (ι q) := by
  rw [linearIndependent_iff_injective_finsuppLinearCombination, injective_iff_map_eq_zero]
  intro l hl
  have hcomb : mk q (Finsupp.linearCombination R (FreeAlgebra.ι R) l) =
      Finsupp.linearCombination R (ι q) l := by
    simp [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  rw [← hcomb, mk_eq_zero_iff] at hl
  have hdeg1 : Finsupp.linearCombination R (FreeAlgebra.ι R) l ∈
      FreeAlgebra.homogeneousSubmodule R I 1 := by
    rw [FreeAlgebra.homogeneousSubmodule_one, ← Finsupp.range_linearCombination]; exact ⟨l, rfl⟩
  have hzero : Finsupp.linearCombination R (FreeAlgebra.ι R) l = 0 := by
    rw [← Submodule.mem_bot (R := R), ← homogeneousSubmodule_one_inf_nicholsRadical q]
    exact Submodule.mem_inf.mpr ⟨hdeg1, hl⟩
  ext a; classical
  have hc := congrArg (FreeAlgebra.coeff (FreeMonoid.of a)) hzero
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
    FreeAlgebra.coeff_ι_eq_ite, FreeMonoid.toList_of, smul_eq_mul, map_zero] at hc
  by_cases ha : a ∈ l.support
  · rw [Finset.sum_eq_single a] at hc
    · simpa using hc
    · intro b _ hba; simp [Ne.symm hba]
    · intro hnot; exact False.elim (hnot ha)
  · exact Finsupp.notMem_support_iff.mp ha

/-- Over a nontrivial commutative ring `R`, the generator map `NicholsAlgebra.ι q` is injective. -/
theorem ι_injective [Nontrivial R] (q : Matrix I I R) : Function.Injective (ι q) :=
  (linearIndependent_ι q).injective

/-- Universal `R`-algebra lift from `NicholsAlgebra q` for any `R`-algebra morphism
`f : FreeAlgebra R I →ₐ[R] A` annihilating `nicholsRadical q`. -/
noncomputable def lift (q : Matrix I I R) {A : Type*} [Semiring A] [Algebra R A]
    (f : FreeAlgebra R I →ₐ[R] A) (hf : ∀ u ∈ nicholsRadical q, f u = 0) :
    NicholsAlgebra q →ₐ[R] A := Ideal.Quotient.liftₐ (nicholsIdeal q) f hf

theorem lift_def (q : Matrix I I R) {A : Type*} [Semiring A] [Algebra R A]
    (f : FreeAlgebra R I →ₐ[R] A) (hf : ∀ u ∈ nicholsRadical q, f u = 0) :
    lift q f hf = Ideal.Quotient.liftₐ (nicholsIdeal q) f hf := rfl

@[simp, grind =] theorem lift_mk (q : Matrix I I R) {A : Type*} [Semiring A] [Algebra R A]
    (f : FreeAlgebra R I →ₐ[R] A) (hf : ∀ u ∈ nicholsRadical q, f u = 0)
    (u : FreeAlgebra R I) : lift q f hf (mk q u) = f u := rfl

@[simp, grind =] theorem lift_ι (q : Matrix I I R) {A : Type*} [Semiring A] [Algebra R A]
    (f : FreeAlgebra R I →ₐ[R] A) (hf : ∀ u ∈ nicholsRadical q, f u = 0) (i : I) :
    lift q f hf (ι q i) = f (FreeAlgebra.ι R i) := rfl

/-- Uniqueness of `NicholsAlgebra.lift q` with respect to composition with `NicholsAlgebra.mk q`. -/
theorem lift_unique (q : Matrix I I R) {A : Type*} [Semiring A] [Algebra R A]
    (f : FreeAlgebra R I →ₐ[R] A) (hf : ∀ u ∈ nicholsRadical q, f u = 0)
    (g : NicholsAlgebra q →ₐ[R] A) (hg : g.comp (mk q) = f) : g = lift q f hf := by
  apply algHom_ext; rw [hg]; ext a; rfl

/-- Augmentation counit `ε : NicholsAlgebra q →ₐ[R] R` descended from
`FreeAlgebra.algebraMapInv`. -/
noncomputable def counit (q : Matrix I I R) : NicholsAlgebra q →ₐ[R] R :=
  lift q FreeAlgebra.algebraMapInv fun _ hu ↦ algebraMapInv_eq_zero_of_mem_nicholsRadical hu

theorem counit_def (q : Matrix I I R) :
    counit q = lift q FreeAlgebra.algebraMapInv
      (fun _ hu ↦ algebraMapInv_eq_zero_of_mem_nicholsRadical hu) := rfl

@[simp, grind =] theorem counit_mk (q : Matrix I I R) (u : FreeAlgebra R I) :
    counit q (mk q u) = FreeAlgebra.algebraMapInv u := rfl

@[grind =] theorem counit_algebraMap (q : Matrix I I R) (r : R) :
    counit q (algebraMap R (NicholsAlgebra q) r) = r := by
  rw [← AlgHom.commutes (mk q), counit_mk, FreeAlgebra.algebraMap_leftInverse]

@[simp, grind =] theorem counit_ι (q : Matrix I I R) (i : I) : counit q (ι q i) = 0 := by
  classical simp [← mk_ι, FreeAlgebra.algebraMapInv]

/-- The `n`-th homogeneous component `𝔅^n(q)` of `NicholsAlgebra q`, defined as the image of
`FreeAlgebra.homogeneousSubmodule R I n` along `NicholsAlgebra.mk q`. -/
@[no_expose] noncomputable def nicholsHomogeneousSubmodule (q : Matrix I I R) (n : ℕ) :
    Submodule R (NicholsAlgebra q) :=
  TauCeti.GradedAlgebra.quotientPiece (FreeAlgebra.homogeneousSubmodule R I) (nicholsIdeal q) n

theorem nicholsHomogeneousSubmodule_def (q : Matrix I I R) (n : ℕ) :
    nicholsHomogeneousSubmodule q n =
      (FreeAlgebra.homogeneousSubmodule R I n).map (mk q).toLinearMap :=
  TauCeti.GradedAlgebra.quotientPiece_def (FreeAlgebra.homogeneousSubmodule R I) (nicholsIdeal q) n

@[simp, grind =] theorem mem_nicholsHomogeneousSubmodule_iff {q : Matrix I I R} {n : ℕ}
    {x : NicholsAlgebra q} :
    x ∈ nicholsHomogeneousSubmodule q n ↔
      ∃ u ∈ FreeAlgebra.homogeneousSubmodule R I n, mk q u = x := by
  rw [nicholsHomogeneousSubmodule_def]; exact Submodule.mem_map

/-- `NicholsAlgebra.mk q` maps `FreeAlgebra.homogeneousSubmodule R I n` into
`nicholsHomogeneousSubmodule q n`. -/
theorem mk_mem_nicholsHomogeneousSubmodule (q : Matrix I I R) {n : ℕ} {u : FreeAlgebra R I}
    (hu : u ∈ FreeAlgebra.homogeneousSubmodule R I n) :
    mk q u ∈ nicholsHomogeneousSubmodule q n :=
  mem_nicholsHomogeneousSubmodule_iff.mpr ⟨u, hu, rfl⟩

/-- `1` lies in `nicholsHomogeneousSubmodule q 0`. -/
theorem one_mem_nicholsHomogeneousSubmodule_zero (q : Matrix I I R) :
    (1 : NicholsAlgebra q) ∈ nicholsHomogeneousSubmodule q 0 :=
  mem_nicholsHomogeneousSubmodule_iff.mpr
    ⟨1, by rw [FreeAlgebra.homogeneousSubmodule_zero]; exact Submodule.one_le.mp le_rfl,
      map_one (mk q)⟩

/-- Every scalar `algebraMap R (NicholsAlgebra q) r` lies in `nicholsHomogeneousSubmodule q 0`. -/
theorem algebraMap_mem_nicholsHomogeneousSubmodule_zero (q : Matrix I I R) (r : R) :
    algebraMap R (NicholsAlgebra q) r ∈ nicholsHomogeneousSubmodule q 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ r (one_mem_nicholsHomogeneousSubmodule_zero q)

/-- Every generator `ι q i` lies in `nicholsHomogeneousSubmodule q 1`. -/
theorem ι_mem_nicholsHomogeneousSubmodule_one (q : Matrix I I R) (i : I) :
    ι q i ∈ nicholsHomogeneousSubmodule q 1 :=
  mem_nicholsHomogeneousSubmodule_iff.mpr
    ⟨FreeAlgebra.ι R i, FreeAlgebra.ι_mem_homogeneousSubmodule_one R I i, rfl⟩

/-- `SetLike.GradedMonoid` instance for `nicholsHomogeneousSubmodule q`. -/
noncomputable instance instSetLikeGradedMonoidNicholsHomogeneousSubmodule (q : Matrix I I R) :
    SetLike.GradedMonoid (nicholsHomogeneousSubmodule q) :=
  inferInstanceAs (SetLike.GradedMonoid
    (TauCeti.GradedAlgebra.quotientPiece (FreeAlgebra.homogeneousSubmodule R I) (nicholsIdeal q)))

/-- Generator power `ι q i ^ n` belongs to `nicholsHomogeneousSubmodule q n`. -/
theorem ι_pow_mem_nicholsHomogeneousSubmodule (q : Matrix I I R) (i : I) (n : ℕ) :
    ι q i ^ n ∈ nicholsHomogeneousSubmodule q n := by
  simpa using SetLike.pow_mem_graded n (ι_mem_nicholsHomogeneousSubmodule_one q i)

/-- Internal `ℕ`-graded `R`-algebra structure on `NicholsAlgebra q`:
`NicholsAlgebra q = ⨁_{n ≥ 0} nicholsHomogeneousSubmodule q n`. -/
@[no_expose] noncomputable instance instGradedAlgebra (q : Matrix I I R) :
    GradedAlgebra (nicholsHomogeneousSubmodule q) :=
  TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece
    (FreeAlgebra.homogeneousSubmodule R I) (nicholsIdeal q) (nicholsIdeal_isHomogeneous q)

/-- Canonical `R`-algebra decomposition morphism of `NicholsAlgebra q` into the direct sum of its
homogeneous components `nicholsHomogeneousSubmodule q`. -/
@[no_expose] noncomputable def nicholsGradedDecomposeHom (q : Matrix I I R) :
    NicholsAlgebra q →ₐ[R] ⨁ n : ℕ, ↥(nicholsHomogeneousSubmodule q n) :=
  (DirectSum.decomposeAlgEquiv (nicholsHomogeneousSubmodule q)).toAlgHom

/-- Canonical `R`-linear projection of `NicholsAlgebra q` onto its degree-`n` homogeneous
component `nicholsHomogeneousSubmodule q n`. -/
noncomputable def nicholsHomogeneousProj (q : Matrix I I R) (n : ℕ) :
    NicholsAlgebra q →ₗ[R] NicholsAlgebra q :=
  GradedAlgebra.proj (nicholsHomogeneousSubmodule q) n

theorem nicholsHomogeneousProj_def (q : Matrix I I R) (n : ℕ) :
    nicholsHomogeneousProj q n = GradedAlgebra.proj (nicholsHomogeneousSubmodule q) n := rfl

@[simp, grind =] theorem nicholsHomogeneousProj_mk (q : Matrix I I R) (n : ℕ)
    (u : FreeAlgebra R I) :
    nicholsHomogeneousProj q n (mk q u) = mk q (FreeAlgebra.homogeneousProj R I n u) := by
  refine LinearMap.congr_fun
    (f := (nicholsHomogeneousProj q n).comp (mk q).toLinearMap)
    (g := (mk q).toLinearMap.comp (FreeAlgebra.homogeneousProj R I n))
    ((FreeAlgebra.basisFreeMonoid R I).ext fun w ↦ ?_) u
  have hw : mk q (FreeAlgebra.basisFreeMonoid R I w) ∈
      nicholsHomogeneousSubmodule q w.toList.length :=
    mk_mem_nicholsHomogeneousSubmodule q
      (FreeAlgebra.basisFreeMonoid_mem_homogeneousSubmodule R I rfl)
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, nicholsHomogeneousProj_def,
    GradedAlgebra.proj_apply, FreeAlgebra.homogeneousProj_basisFreeMonoid]
  by_cases hlen : w.toList.length = n
  · subst hlen
    simp only [↓reduceIte]
    exact DirectSum.decompose_of_mem_same (nicholsHomogeneousSubmodule q) hw
  · simp only [hlen, ↓reduceIte, map_zero]
    exact DirectSum.decompose_of_mem_ne (nicholsHomogeneousSubmodule q) hw hlen

/-- Canonical `R`-linear surjection `T^n(V) →ₗ[R] 𝔅^n(q)` induced by `NicholsAlgebra.mk q`. -/
noncomputable def mkHomogeneousLinearMap (q : Matrix I I R) (n : ℕ) :
    FreeAlgebra.homogeneousSubmodule R I n →ₗ[R] nicholsHomogeneousSubmodule q n :=
  ((mk q).toLinearMap.domRestrict (FreeAlgebra.homogeneousSubmodule R I n)).codRestrict
    (nicholsHomogeneousSubmodule q n) fun u ↦ mk_mem_nicholsHomogeneousSubmodule q u.2

@[simp, grind =] theorem coe_mkHomogeneousLinearMap (q : Matrix I I R) (n : ℕ)
    (u : FreeAlgebra.homogeneousSubmodule R I n) :
    (mkHomogeneousLinearMap q n u : NicholsAlgebra q) = mk q u.1 := rfl

/-- Kernel identification `ker(mkHomogeneousLinearMap q n) = ℐ(q) ∩ T^n(V)`. -/
theorem ker_mkHomogeneousLinearMap (q : Matrix I I R) (n : ℕ) :
    (nicholsRadical q).comap (FreeAlgebra.homogeneousSubmodule R I n).subtype =
      LinearMap.ker (mkHomogeneousLinearMap q n) := by
  ext u
  rw [Submodule.mem_comap, LinearMap.mem_ker, Subtype.ext_iff, coe_mkHomogeneousLinearMap,
    ZeroMemClass.coe_zero, mk_eq_zero_iff]
  rfl

/-- Surjectivity of `mkHomogeneousLinearMap q n : T^n(V) →ₗ[R] 𝔅^n(q)`. -/
theorem surjective_mkHomogeneousLinearMap (q : Matrix I I R) (n : ℕ) :
    Function.Surjective (mkHomogeneousLinearMap q n) := by
  rintro ⟨x, hx⟩
  obtain ⟨u, hu, rfl⟩ := mem_nicholsHomogeneousSubmodule_iff.mp hx
  exact ⟨⟨u, hu⟩, rfl⟩

/-- Canonical `R`-linear map `T^n(V) / (ℐ(q) ∩ T^n(V)) →ₗ[R] 𝔅^n(q)` descended from
`mkHomogeneousLinearMap q n`. -/
noncomputable def nicholsHomogeneousQuotientToLinearMap (q : Matrix I I R) (n : ℕ) :
    (FreeAlgebra.homogeneousSubmodule R I n ⧸
      (nicholsRadical q).comap (FreeAlgebra.homogeneousSubmodule R I n).subtype) →ₗ[R]
      nicholsHomogeneousSubmodule q n where
  toFun := QuotientAddGroup.lift
    ((nicholsRadical q).comap (FreeAlgebra.homogeneousSubmodule R I n).subtype).toAddSubgroup
    (mkHomogeneousLinearMap q n).toAddMonoidHom
    fun _ hu ↦ Subtype.ext (mk_eq_zero_iff.mpr hu)
  map_add' := map_add _
  map_smul' r x := by
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact map_smul (mkHomogeneousLinearMap q n) r u

/-- Canonical `R`-linear isomorphism `T^n(V) / (ℐ(q) ∩ T^n(V)) ≃ₗ[R] 𝔅^n(q)` identifying the
`n`-th homogeneous component of `NicholsAlgebra q` as the homogeneous quotient of `T^n(V)`. -/
noncomputable def nicholsHomogeneousQuotientLinearEquiv (q : Matrix I I R) (n : ℕ) :
    (FreeAlgebra.homogeneousSubmodule R I n ⧸
      (nicholsRadical q).comap (FreeAlgebra.homogeneousSubmodule R I n).subtype) ≃ₗ[R]
      nicholsHomogeneousSubmodule q n :=
  LinearEquiv.ofBijective (nicholsHomogeneousQuotientToLinearMap q n)
    ⟨fun x y hxy ↦ by
        obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        rw [Submodule.Quotient.eq, Submodule.mem_comap]
        exact mk_eq_mk_iff.mp (congrArg Subtype.val hxy),
      fun y ↦ by
        obtain ⟨u, rfl⟩ := surjective_mkHomogeneousLinearMap q n y
        exact ⟨Submodule.Quotient.mk u, rfl⟩⟩

@[simp, grind =] theorem nicholsHomogeneousQuotientLinearEquiv_mk (q : Matrix I I R) (n : ℕ)
    (u : FreeAlgebra.homogeneousSubmodule R I n) :
    (nicholsHomogeneousQuotientLinearEquiv q n (Submodule.Quotient.mk u) : NicholsAlgebra q) =
      mk q u.1 := rfl

/-- Canonical `R`-linear isomorphism `R ≃ₗ[R] nicholsHomogeneousSubmodule q 0` (`R ≃ 𝔅^0(q)`). -/
noncomputable def nicholsHomogeneousZeroLinearEquiv (q : Matrix I I R) :
    R ≃ₗ[R] nicholsHomogeneousSubmodule q 0 where
  toFun r :=
    ⟨algebraMap R (NicholsAlgebra q) r, algebraMap_mem_nicholsHomogeneousSubmodule_zero q r⟩
  map_add' r s := Subtype.ext (map_add _ r s)
  map_smul' r s := Subtype.ext (by
    change algebraMap R (NicholsAlgebra q) (r • s) = r • algebraMap R (NicholsAlgebra q) s
    rw [smul_eq_mul, map_mul, Algebra.smul_def])
  invFun x := counit q x.1
  left_inv r := counit_algebraMap q r
  right_inv x := by
    rcases x with ⟨x, hx⟩
    obtain ⟨u, hu, rfl⟩ := mem_nicholsHomogeneousSubmodule_iff.mp hx
    rw [FreeAlgebra.homogeneousSubmodule_zero] at hu
    obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hu
    exact Subtype.ext (by
      change algebraMap R (NicholsAlgebra q) (counit q (mk q (algebraMap R _ r))) =
        mk q (algebraMap R _ r)
      rw [AlgHom.commutes (mk q) r, counit_algebraMap])

@[simp, grind =] theorem nicholsHomogeneousZeroLinearEquiv_apply (q : Matrix I I R) (r : R) :
    (nicholsHomogeneousZeroLinearEquiv q r : NicholsAlgebra q) =
      algebraMap R (NicholsAlgebra q) r := rfl

@[simp, grind =] theorem nicholsHomogeneousZeroLinearEquiv_symm_apply (q : Matrix I I R)
    (x : nicholsHomogeneousSubmodule q 0) :
    (nicholsHomogeneousZeroLinearEquiv q).symm x = counit q x.1 := rfl

/-- Canonical `R`-linear isomorphism `FreeAlgebra.homogeneousSubmodule R I 1 ≃ₗ[R]
nicholsHomogeneousSubmodule q 1` (`T^1(V) ≃ 𝔅^1(q)`). -/
noncomputable def nicholsHomogeneousOneLinearEquiv (q : Matrix I I R) :
    FreeAlgebra.homogeneousSubmodule R I 1 ≃ₗ[R] nicholsHomogeneousSubmodule q 1 :=
  LinearEquiv.ofBijective (mkHomogeneousLinearMap q 1)
    ⟨fun u v huv ↦ Subtype.ext <| by
        have hsub : mk q (u.1 - v.1) = 0 := by
          rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val huv
        have hbot : u.1 - v.1 ∈ FreeAlgebra.homogeneousSubmodule R I 1 ⊓ nicholsRadical q :=
          ⟨sub_mem u.2 v.2, mk_eq_zero_iff.mp hsub⟩
        rw [homogeneousSubmodule_one_inf_nicholsRadical, Submodule.mem_bot] at hbot
        exact sub_eq_zero.mp hbot,
      surjective_mkHomogeneousLinearMap q 1⟩

@[simp, grind =] theorem nicholsHomogeneousOneLinearEquiv_apply (q : Matrix I I R)
    (u : FreeAlgebra.homogeneousSubmodule R I 1) :
    (nicholsHomogeneousOneLinearEquiv q u : NicholsAlgebra q) = mk q u.1 := rfl

/-- Canonical `R`-linear isomorphism `(I →₀ R) ≃ₗ[R] nicholsHomogeneousSubmodule q 1`
(`V = ⨁_{i ∈ I} R x_i ≃ 𝔅^1(q)`). -/
noncomputable def finsuppEquivNicholsHomogeneousOne (q : Matrix I I R) :
    (I →₀ R) ≃ₗ[R] nicholsHomogeneousSubmodule q 1 :=
  LinearEquiv.ofBijective
    ((Finsupp.linearCombination R (ι q)).codRestrict (nicholsHomogeneousSubmodule q 1) fun c ↦ by
      have hmem : Finsupp.linearCombination R (FreeAlgebra.ι R) c ∈
          FreeAlgebra.homogeneousSubmodule R I 1 := by
        rw [FreeAlgebra.homogeneousSubmodule_one, ← Finsupp.range_linearCombination]
        exact ⟨c, rfl⟩
      refine mem_nicholsHomogeneousSubmodule_iff.mpr
        ⟨Finsupp.linearCombination R (FreeAlgebra.ι R) c, hmem, ?_⟩
      simp [Finsupp.linearCombination_apply, Finsupp.sum, map_sum])
    ⟨fun c₁ c₂ h ↦
        (linearIndependent_iff_injective_finsuppLinearCombination.mp (linearIndependent_ι q))
          (congrArg Subtype.val h),
      fun ⟨x, hx⟩ ↦ by
        obtain ⟨u, hu, rfl⟩ := mem_nicholsHomogeneousSubmodule_iff.mp hx
        rw [FreeAlgebra.homogeneousSubmodule_one, ← Finsupp.range_linearCombination] at hu
        obtain ⟨c, rfl⟩ := hu
        exact ⟨c, Subtype.ext (by simp [Finsupp.linearCombination_apply, Finsupp.sum, map_sum])⟩⟩

@[simp, grind =] theorem finsuppEquivNicholsHomogeneousOne_apply (q : Matrix I I R) (c : I →₀ R) :
    (finsuppEquivNicholsHomogeneousOne q c : NicholsAlgebra q) =
      Finsupp.linearCombination R (ι q) c := rfl

@[grind =] theorem finsuppEquivNicholsHomogeneousOne_single (q : Matrix I I R) (i : I)
    (r : R) :
    (finsuppEquivNicholsHomogeneousOne q (Finsupp.single i r) : NicholsAlgebra q) =
      r • ι q i := by simp

/-! ### 3. Descended graded operators and pure-power vanishing -/

/-- Row braiding endomorphism descended to `NicholsAlgebra q`. -/
noncomputable def nicholsRowTwist (q : Matrix I I R) (i : I) :
    NicholsAlgebra q →ₐ[R] NicholsAlgebra q :=
  lift q ((mk q).comp (rowTwist q i)) fun _ hu ↦
    mk_eq_zero_iff.mpr (rowTwist_mem_nicholsRadical i hu)

theorem nicholsRowTwist_def (q : Matrix I I R) (i : I) :
    nicholsRowTwist q i =
      lift q ((mk q).comp (rowTwist q i)) fun _ hu ↦
        mk_eq_zero_iff.mpr (rowTwist_mem_nicholsRadical i hu) := rfl

@[simp, grind =] theorem nicholsRowTwist_mk (q : Matrix I I R) (i : I) (u : FreeAlgebra R I) :
    nicholsRowTwist q i (mk q u) = mk q (rowTwist q i u) := rfl

@[simp, grind =] theorem nicholsRowTwist_ι (q : Matrix I I R) (i a : I) :
    nicholsRowTwist q i (ι q a) = q i a • ι q a := by
  rw [← mk_ι, nicholsRowTwist_mk, rowTwist_ι, map_smul, mk_ι]

/-- `nicholsRowTwist q i` preserves every homogeneous component
`nicholsHomogeneousSubmodule q n`. -/
theorem nicholsRowTwist_mem_homogeneousSubmodule (q : Matrix I I R) (i : I) {n : ℕ}
    {x : NicholsAlgebra q} (hx : x ∈ nicholsHomogeneousSubmodule q n) :
    nicholsRowTwist q i x ∈ nicholsHomogeneousSubmodule q n := by
  obtain ⟨u, hu, rfl⟩ := mem_nicholsHomogeneousSubmodule_iff.mp hx
  exact mem_nicholsHomogeneousSubmodule_iff.mpr
    ⟨rowTwist q i u, rowTwist_mem_homogeneousSubmodule q i hu, rfl⟩

@[simp, grind =] theorem nicholsHomogeneousProj_nicholsRowTwist (q : Matrix I I R) (i : I) (n : ℕ)
    (x : NicholsAlgebra q) :
    nicholsHomogeneousProj q n (nicholsRowTwist q i x) =
      nicholsRowTwist q i (nicholsHomogeneousProj q n x) := by
  obtain ⟨u, rfl⟩ := mk_surjective q x
  rw [nicholsRowTwist_mk, nicholsHomogeneousProj_mk, homogeneousProj_rowTwist,
    ← nicholsRowTwist_mk, ← nicholsHomogeneousProj_mk]

/-- Column braiding endomorphism descended to `NicholsAlgebra q`. -/
noncomputable def nicholsColTwist (q : Matrix I I R) (k : I) :
    NicholsAlgebra q →ₐ[R] NicholsAlgebra q :=
  lift q ((mk q).comp (colTwist q k)) fun _ hu ↦
    mk_eq_zero_iff.mpr (colTwist_mem_nicholsRadical k hu)

theorem nicholsColTwist_def (q : Matrix I I R) (k : I) :
    nicholsColTwist q k =
      lift q ((mk q).comp (colTwist q k)) fun _ hu ↦
        mk_eq_zero_iff.mpr (colTwist_mem_nicholsRadical k hu) := rfl

@[simp, grind =] theorem nicholsColTwist_mk (q : Matrix I I R) (k : I) (u : FreeAlgebra R I) :
    nicholsColTwist q k (mk q u) = mk q (colTwist q k u) := rfl

@[simp, grind =] theorem nicholsColTwist_ι (q : Matrix I I R) (k a : I) :
    nicholsColTwist q k (ι q a) = q a k • ι q a := by
  rw [← mk_ι, nicholsColTwist_mk, colTwist_ι, map_smul, mk_ι]

/-- `nicholsColTwist q k` preserves every homogeneous component
`nicholsHomogeneousSubmodule q n`. -/
theorem nicholsColTwist_mem_homogeneousSubmodule (q : Matrix I I R) (k : I) {n : ℕ}
    {x : NicholsAlgebra q} (hx : x ∈ nicholsHomogeneousSubmodule q n) :
    nicholsColTwist q k x ∈ nicholsHomogeneousSubmodule q n := by
  obtain ⟨u, hu, rfl⟩ := mem_nicholsHomogeneousSubmodule_iff.mp hx
  exact mem_nicholsHomogeneousSubmodule_iff.mpr
    ⟨colTwist q k u, colTwist_mem_homogeneousSubmodule q k hu, rfl⟩

@[simp, grind =] theorem nicholsHomogeneousProj_nicholsColTwist (q : Matrix I I R) (k : I) (n : ℕ)
    (x : NicholsAlgebra q) :
    nicholsHomogeneousProj q n (nicholsColTwist q k x) =
      nicholsColTwist q k (nicholsHomogeneousProj q n x) := by
  obtain ⟨u, rfl⟩ := mk_surjective q x
  rw [nicholsColTwist_mk, nicholsHomogeneousProj_mk, homogeneousProj_colTwist,
    ← nicholsColTwist_mk, ← nicholsHomogeneousProj_mk]

/-- The `k`-th left braided skew derivation descended to `NicholsAlgebra q`. -/
noncomputable def nicholsSkewDeriv (q : Matrix I I R) (k : I) :
    NicholsAlgebra q →ₗ[R] NicholsAlgebra q where
  toFun := QuotientAddGroup.lift (nicholsIdeal q).toAddSubgroup
    ((mk q).toLinearMap.comp (skewDeriv q k)).toAddMonoidHom fun _ hu ↦
      mk_eq_zero_iff.mpr (skewDeriv_mem_nicholsRadical k hu)
  map_add' := map_add _
  map_smul' r x := by
    obtain ⟨u, rfl⟩ := mk_surjective q x
    change mk q (skewDeriv q k (r • u)) = r • mk q (skewDeriv q k u)
    rw [map_smul, map_smul]

@[simp, grind =] theorem nicholsSkewDeriv_mk (q : Matrix I I R) (k : I) (u : FreeAlgebra R I) :
    nicholsSkewDeriv q k (mk q u) = mk q (skewDeriv q k u) := rfl

@[simp, grind =] theorem nicholsSkewDeriv_algebraMap (q : Matrix I I R) (k : I) (r : R) :
    nicholsSkewDeriv q k (algebraMap R (NicholsAlgebra q) r) = 0 := by
  rw [← AlgHom.commutes (mk q), nicholsSkewDeriv_mk, skewDeriv_algebraMap, map_zero]

@[simp, grind =] theorem nicholsSkewDeriv_ι_self (q : Matrix I I R) (k : I) :
    nicholsSkewDeriv q k (ι q k) = 1 := by
  rw [← mk_ι, nicholsSkewDeriv_mk, skewDeriv_ι_self, map_one]

/-- `nicholsSkewDeriv q k` vanishes on `ι q a` whenever `a ≠ k`. -/
theorem nicholsSkewDeriv_ι_of_ne (q : Matrix I I R) {k a : I} (h : a ≠ k) :
    nicholsSkewDeriv q k (ι q a) = 0 := by
  rw [← mk_ι, nicholsSkewDeriv_mk, skewDeriv_ι_of_ne q h, map_zero]

/-- `nicholsSkewDeriv q k` vanishes on `nicholsHomogeneousSubmodule q 0`. -/
theorem nicholsSkewDeriv_eq_zero_of_mem_homogeneousSubmodule_zero (q : Matrix I I R) (k : I)
    {x : NicholsAlgebra q} (hx : x ∈ nicholsHomogeneousSubmodule q 0) :
    nicholsSkewDeriv q k x = 0 := by
  obtain ⟨u, hu, rfl⟩ := mem_nicholsHomogeneousSubmodule_iff.mp hx
  rw [nicholsSkewDeriv_mk, skewDeriv_eq_zero_of_mem_homogeneousSubmodule_zero q k hu, map_zero]

/-- `nicholsSkewDeriv q k` maps `nicholsHomogeneousSubmodule q (n + 1)` into
`nicholsHomogeneousSubmodule q n`. -/
theorem nicholsSkewDeriv_mem_homogeneousSubmodule (q : Matrix I I R) (k : I) {n : ℕ}
    {x : NicholsAlgebra q} (hx : x ∈ nicholsHomogeneousSubmodule q (n + 1)) :
    nicholsSkewDeriv q k x ∈ nicholsHomogeneousSubmodule q n := by
  obtain ⟨u, hu, rfl⟩ := mem_nicholsHomogeneousSubmodule_iff.mp hx
  exact mem_nicholsHomogeneousSubmodule_iff.mpr
    ⟨skewDeriv q k u, skewDeriv_mem_homogeneousSubmodule q k hu, rfl⟩

@[simp, grind =] theorem nicholsHomogeneousProj_nicholsSkewDeriv (q : Matrix I I R) (k : I) (n : ℕ)
    (x : NicholsAlgebra q) :
    nicholsHomogeneousProj q n (nicholsSkewDeriv q k x) =
      nicholsSkewDeriv q k (nicholsHomogeneousProj q (n + 1) x) := by
  obtain ⟨u, rfl⟩ := mk_surjective q x
  rw [nicholsSkewDeriv_mk, nicholsHomogeneousProj_mk, homogeneousProj_skewDeriv,
    ← nicholsSkewDeriv_mk, ← nicholsHomogeneousProj_mk]

/-- Braided Leibniz rule for `nicholsSkewDeriv q k` on `NicholsAlgebra q`. -/
theorem nicholsSkewDeriv_mul (q : Matrix I I R) (k : I) (x y : NicholsAlgebra q) :
    nicholsSkewDeriv q k (x * y) =
      nicholsSkewDeriv q k x * y + nicholsColTwist q k x * nicholsSkewDeriv q k y := by
  obtain ⟨u, rfl⟩ := mk_surjective q x; obtain ⟨v, rfl⟩ := mk_surjective q y
  rw [← map_mul, nicholsSkewDeriv_mk, skewDeriv_mul, map_add, map_mul, map_mul,
    nicholsSkewDeriv_mk, nicholsSkewDeriv_mk, nicholsColTwist_mk]

/-- The common kernel of all descended braided skew derivations `nicholsSkewDeriv q k` on
`NicholsAlgebra q` is precisely the degree-`0` scalar subalgebra `Set.range (algebraMap R _)`. -/
theorem forall_nicholsSkewDeriv_eq_zero_iff (q : Matrix I I R) (x : NicholsAlgebra q) :
    (∀ k : I, nicholsSkewDeriv q k x = 0) ↔
      ∃ r : R, algebraMap R (NicholsAlgebra q) r = x := by
  refine ⟨fun hx ↦ ?_, fun ⟨r, hr⟩ k ↦ hr ▸ nicholsSkewDeriv_algebraMap q k r⟩
  obtain ⟨u, rfl⟩ := mk_surjective q x
  refine ⟨FreeAlgebra.algebraMapInv u, ?_⟩
  rw [← AlgHom.commutes (mk q), eq_comm, mk_eq_mk_iff, mem_nicholsRadical_iff_step]
  refine ⟨by rw [map_sub, FreeAlgebra.algebraMap_leftInverse, sub_self], fun k ↦ ?_⟩
  rw [map_sub, skewDeriv_algebraMap, sub_zero, ← mk_eq_zero_iff, ← nicholsSkewDeriv_mk]
  exact hx k

/-- Equivalent graded formulation `⋂_{k ∈ I} ker(∂̄_k) = 𝔅^0(q)`: an element `x : NicholsAlgebra q`
is annihilated by every `nicholsSkewDeriv q k` iff `x ∈ nicholsHomogeneousSubmodule q 0`. -/
theorem forall_nicholsSkewDeriv_eq_zero_iff_mem_homogeneousSubmodule_zero (q : Matrix I I R)
    (x : NicholsAlgebra q) :
    (∀ k : I, nicholsSkewDeriv q k x = 0) ↔ x ∈ nicholsHomogeneousSubmodule q 0 := by
  rw [forall_nicholsSkewDeriv_eq_zero_iff]
  refine ⟨fun ⟨r, hr⟩ ↦ hr ▸ algebraMap_mem_nicholsHomogeneousSubmodule_zero q r, fun hx ↦ ?_⟩
  obtain ⟨u, hu, rfl⟩ := mem_nicholsHomogeneousSubmodule_iff.mp hx
  rw [FreeAlgebra.homogeneousSubmodule_zero] at hu
  obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hu
  exact ⟨r, (AlgHom.commutes (mk q) r).symm⟩

/-- Exact pure-power criterion in `FreeAlgebra R I`: `FreeAlgebra.ι R i ^ n` lies in
`nicholsRadical q` if and only if the $q$-factorial `[n]_{q_{i,i}}!` vanishes in `R`. -/
@[simp, grind =] theorem ι_pow_mem_nicholsRadical_iff (q : Matrix I I R) (i : I) (n : ℕ) :
    FreeAlgebra.ι R i ^ n ∈ nicholsRadical q ↔ QAnalogue.qFactorial (q i i) n = 0 := by
  classical
  rw [mem_nicholsRadical_iff]
  refine ⟨fun h ↦ ?_, fun h w ↦ ?_⟩
  · have hrep := h (List.replicate n i)
    rwa [algebraMapInv_iteratedSkewDeriv_replicate_ι_pow] at hrep
  · rw [algebraMapInv_iteratedSkewDeriv_ι_pow]
    split_ifs
    · exact h
    · rfl

/-- Exact pure-power vanishing criterion in `NicholsAlgebra q`: `ι q i ^ n = 0` if and only if
`QAnalogue.qFactorial (q i i) n = 0`. -/
@[simp, grind =] theorem ι_pow_eq_zero_iff (q : Matrix I I R) (i : I) (n : ℕ) :
    ι q i ^ n = 0 ↔ QAnalogue.qFactorial (q i i) n = 0 := by
  rw [ι_def, ← map_pow, mk_eq_zero_iff, ι_pow_mem_nicholsRadical_iff]

/-- Non-vacuity and separation witness over `ℤ` on `Fin 2`: for the constant-`(-1)` diagonal
braiding matrix, the generator `ι _ 0` lies in homogeneous degree `1` outside degree `0`, whereas
`ι _ 0 ^ 2 = 0` in `NicholsAlgebra`. -/
theorem exists_int_nicholsHomogeneous_separation :
    let q : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun _ _ ↦ -1
    ι q 0 ∈ nicholsHomogeneousSubmodule q 1 ∧
      ι q 0 ∉ nicholsHomogeneousSubmodule q 0 ∧
      ι q 0 ^ 2 = 0 := by
  intro q
  refine ⟨ι_mem_nicholsHomogeneousSubmodule_one q 0, fun h0 ↦ ?_, ?_⟩
  · have hk :=
      (forall_nicholsSkewDeriv_eq_zero_iff_mem_homogeneousSubmodule_zero q (ι q 0)).mpr h0 0
    rw [nicholsSkewDeriv_ι_self] at hk
    exact one_ne_zero hk
  · rw [ι_pow_eq_zero_iff]
    decide

end NicholsAlgebraAPI

end NicholsAlgebra
