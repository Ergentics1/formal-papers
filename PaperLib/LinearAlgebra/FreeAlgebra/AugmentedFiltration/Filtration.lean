module

public import PaperLib.LinearAlgebra.FreeAlgebra.AugmentedFiltration.Grading
public import TauCeti.RingTheory.Ideal.IsAugmentation

/-!
# Augmentation Ideal, `I`-Adic Filtration, Direct-Sum Splittings, and Krull Intersection

Building on `PaperLib.LinearAlgebra.FreeAlgebra.AugmentedFiltration.Grading`, this module
develops the augmentation ideal, descending word-length filtration, degree-truncation and
augmentation direct-sum splittings, ideal-power identification, Krull intersection theorem, and
concrete `ℤ`-coefficients separation witnesses for `FreeAlgebra R X`:

1. **Augmentation ideal and descending filtration over `[CommSemiring R]`**:
   `FreeAlgebra.algebraMapInv` coincides with the empty-word coordinate `FreeAlgebra.coeff R 1`
   (`FreeAlgebra.algebraMapInv_eq_coeff_one`); its kernel `FreeAlgebra.augIdeal` is spanned as a
   left (and two-sided) ideal by `Set.range (ι R)` (`FreeAlgebra.augIdeal_eq_span_range_ι`), has
   `n`-th power equal to `FreeAlgebra.augFiltration R X n`
   (`FreeAlgebra.augIdeal_pow_eq_augFiltration`), yields the direct-sum truncation splitting
   `FreeAlgebra.equivDegreeLeProdAugFiltration`, and satisfies the Krull intersection identity
   `(⨅ n, augIdeal R X ^ n) = ⊥` (`FreeAlgebra.iInf_augIdeal_pow`).
2. **Augmentation splitting over `[CommRing R]`**: `FreeAlgebra.augIdeal R X` complements the
   scalar submodule (`FreeAlgebra.augIdeal_isAugmentation`) with canonical `R`-linear splitting
   `FreeAlgebra R X ≃ₗ[R] R × augIdeal R X` (`FreeAlgebra.equivProdAugIdeal`).
3. **Concrete separation witnesses**: over `ℤ`, explicit degree-`2` generator products witness
   non-commutativity and strict separation `augIdeal ℤ (Fin 2) ^ 3 < augIdeal ℤ (Fin 2) ^ 2`.

## Main declarations

- `FreeAlgebra.algebraMapInv_eq_coeff_one`, `FreeAlgebra.augIdeal`, `FreeAlgebra.augIdeal_def`,
  `FreeAlgebra.instIsTwoSidedAugIdeal`, `FreeAlgebra.mem_augIdeal_iff`,
  `FreeAlgebra.ι_mem_augIdeal`, `FreeAlgebra.basisFreeMonoid_mem_augIdeal_iff`,
  `FreeAlgebra.augIdeal_eq_span_range_ι`.
- `FreeAlgebra.augFiltration`, `FreeAlgebra.mem_augFiltration_iff`,
  `FreeAlgebra.augFiltration_zero`, `FreeAlgebra.augFiltration_one_eq_augIdeal`,
  `FreeAlgebra.augFiltration_antitone`, `FreeAlgebra.mul_mem_augFiltration`,
  `FreeAlgebra.augFiltration_mul_le`, `FreeAlgebra.instIsTwoSidedAugFiltration`,
  `FreeAlgebra.iInf_augFiltration`.
- `FreeAlgebra.truncLeLinearMap`, `FreeAlgebra.truncGtLinearMap`,
  `FreeAlgebra.equivDegreeLeProdAugFiltration`, `FreeAlgebra.augIdeal_pow_eq_augFiltration`,
  `FreeAlgebra.mem_augIdeal_pow_iff_coeff_eq_zero`, `FreeAlgebra.iInf_augIdeal_pow`.
- `FreeAlgebra.augIdeal_isAugmentation`, `FreeAlgebra.equivProdAugIdeal`,
  `FreeAlgebra.equivProdAugIdeal_def`.
- `FreeAlgebra.ι_mul_ι_ne_comm_int`, `FreeAlgebra.ι_mul_ι_mem_augIdeal_sq_int`,
  `FreeAlgebra.ι_mul_ι_notMem_augIdeal_cube_int`, `FreeAlgebra.augIdeal_cube_lt_sq_int`.
-/

@[expose] public section

namespace FreeAlgebra

/-! ### 1. Augmentation ideal, `I`-adic filtration, and Krull intersection -/

section AugmentationSemiring

variable (R X : Type*) [CommSemiring R]

variable {R X} in
/-- The augmentation counit `FreeAlgebra.algebraMapInv` evaluates the empty-word coordinate
`FreeAlgebra.coeff 1`. -/
@[simp, grind =]
theorem algebraMapInv_eq_coeff_one (x : FreeAlgebra R X) :
    algebraMapInv x = coeff (1 : FreeMonoid X) x := by
  induction x using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 a => classical simp [algebraMapInv]
  | mul x y ihx ihy =>
    rw [map_mul, ihx, ihy, coeff_mul (1 : FreeMonoid X) x y]; simp
  | add x y ihx ihy => rw [map_add, map_add, ihx, ihy]

/-- The augmentation ideal of `FreeAlgebra R X`, defined as the kernel of the augmentation counit
`FreeAlgebra.algebraMapInv : FreeAlgebra R X →ₐ[R] R`. -/
def augIdeal : Ideal (FreeAlgebra R X) :=
  RingHom.ker (algebraMapInv : FreeAlgebra R X →ₐ[R] R)

theorem augIdeal_def :
    augIdeal R X = RingHom.ker (algebraMapInv : FreeAlgebra R X →ₐ[R] R) :=
  rfl

/-- `FreeAlgebra.augIdeal R X` is a two-sided ideal of `FreeAlgebra R X`. -/
instance instIsTwoSidedAugIdeal : (augIdeal R X).IsTwoSided :=
  inferInstanceAs (RingHom.ker (algebraMapInv : FreeAlgebra R X →ₐ[R] R)).IsTwoSided

variable {R X}

@[simp, grind =]
theorem mem_augIdeal_iff {x : FreeAlgebra R X} :
    x ∈ augIdeal R X ↔ coeff (1 : FreeMonoid X) x = 0 := by
  rw [augIdeal_def, RingHom.mem_ker, algebraMapInv_eq_coeff_one]

@[simp, grind =]
theorem coeff_one_ι (a : X) :
    coeff (1 : FreeMonoid X) (ι R a) = 0 := by
  classical simp

/-- Every generator `ι R a` belongs to `FreeAlgebra.augIdeal R X`. -/
theorem ι_mem_augIdeal (a : X) :
    ι R a ∈ augIdeal R X := by
  simp

/-- Over a nontrivial commutative semiring `R`, a word-basis vector `basisFreeMonoid R X w`
belongs to `augIdeal R X` if and only if `w ≠ 1`. -/
theorem basisFreeMonoid_mem_augIdeal_iff [Nontrivial R] {w : FreeMonoid X} :
    basisFreeMonoid R X w ∈ augIdeal R X ↔ w ≠ 1 := by
  classical
  rw [mem_augIdeal_iff, coeff_basisFreeMonoid, FreeMonoid.toList_one]
  by_cases hw : w = 1
  · subst hw; simp
  · simp [hw, show w.toList ≠ [] from fun hnil ↦ hw (FreeMonoid.ext hnil)]

variable (R X) in
/-- Over any commutative semiring `R`, the augmentation ideal `augIdeal R X` equals the left ideal
spanned by `Set.range (FreeAlgebra.ι R)` (every nonempty word factors at its last letter). -/
theorem augIdeal_eq_span_range_ι :
    augIdeal R X = Ideal.span (Set.range (ι R : X → FreeAlgebra R X)) := by
  refine le_antisymm (fun x hx ↦ ?_) (Ideal.span_le.mpr ?_)
  · rw [mem_augIdeal_iff] at hx
    have hbasis : ∀ w : FreeMonoid X, w ≠ 1 →
        basisFreeMonoid R X w ∈ Ideal.span (Set.range (ι R : X → FreeAlgebra R X)) := by
      intro w hw
      rcases w.toList.eq_nil_or_concat' with hnil | ⟨u, a, hua⟩
      · exact False.elim (hw (FreeMonoid.ext hnil))
      · have hw_eq : w = FreeMonoid.ofList u * FreeMonoid.of a := FreeMonoid.ext hua
        have hprod : basisFreeMonoid R X w = basisFreeMonoid R X (FreeMonoid.ofList u) * ι R a := by
          rw [hw_eq]; simp
        rw [hprod]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨a, rfl⟩)
    rw [← (basisFreeMonoid R X).linearCombination_repr x, Finsupp.linearCombination_apply,
      Finsupp.sum]
    refine sum_mem fun w _ ↦ ?_
    by_cases hw1 : w = 1
    · subst hw1; simp [repr_basisFreeMonoid_apply, hx]
    · rw [Algebra.smul_def]
      exact Ideal.mul_mem_left _ _ (hbasis w hw1)
  · rintro _ ⟨a, rfl⟩
    exact ι_mem_augIdeal a

variable (R X) in
/-- The `n`-th stage of the descending augmentation filtration on `FreeAlgebra R X`, consisting of
elements whose word-basis coordinates vanish on all words of length strictly less than `n`. -/
noncomputable def augFiltration (n : ℕ) : Ideal (FreeAlgebra R X) where
  carrier := {x | ∀ w : FreeMonoid X, w.toList.length < n → coeff w x = 0}
  zero_mem' w _ := map_zero (coeff (R := R) w)
  add_mem' hx hy w hw := by rw [map_add, hx w hw, hy w hw, add_zero]
  smul_mem' a x hx w hw := by
    rw [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [hx (FreeMonoid.ofList (w.toList.drop k)) (by rw [List.length_drop]; omega), mul_zero]

@[simp, grind =]
theorem mem_augFiltration_iff {n : ℕ} {x : FreeAlgebra R X} :
    x ∈ augFiltration R X n ↔
      ∀ w : FreeMonoid X, w.toList.length < n → coeff w x = 0 :=
  Iff.rfl

variable (R X) in
@[simp, grind =]
theorem augFiltration_zero :
    augFiltration R X 0 = ⊤ :=
  eq_top_iff.mpr fun _ _ _ hw ↦ False.elim (Nat.not_lt_zero _ hw)

variable (R X) in
/-- At stage `1`, `augFiltration R X 1` coincides with `augIdeal R X`. -/
@[simp, grind =]
theorem augFiltration_one_eq_augIdeal :
    augFiltration R X 1 = augIdeal R X := by
  ext x
  rw [mem_augFiltration_iff, mem_augIdeal_iff]
  refine ⟨fun h ↦ h 1 (by simp), fun h w hw ↦ ?_⟩
  rwa [show w = 1 from FreeMonoid.ext (List.length_eq_zero_iff.mp (Nat.lt_one_iff.mp hw))]

variable (R X) in
/-- `FreeAlgebra.augFiltration R X` is antitone in `n`. -/
theorem augFiltration_antitone : Antitone (augFiltration R X) :=
  fun _ _ hmn _ hx w hw ↦ hx w (lt_of_lt_of_le hw hmn)

/-- `augFiltration` is submultiplicative: `x ∈ augFiltration R X m` and `y ∈ augFiltration R X n`
imply `x * y ∈ augFiltration R X (m + n)`. -/
theorem mul_mem_augFiltration {m n : ℕ} {x y : FreeAlgebra R X}
    (hx : x ∈ augFiltration R X m) (hy : y ∈ augFiltration R X n) :
    x * y ∈ augFiltration R X (m + n) := by
  intro w hw
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  by_cases hkm : k < m
  · rw [hx (FreeMonoid.ofList (w.toList.take k)) (by rw [List.length_take]; omega), zero_mul]
  · rw [hy (FreeMonoid.ofList (w.toList.drop k)) (by rw [List.length_drop]; omega), mul_zero]

variable (R X) in
/-- Ideal product inclusion for the descending augmentation filtration:
`augFiltration R X m * augFiltration R X n ≤ augFiltration R X (m + n)`. -/
theorem augFiltration_mul_le (m n : ℕ) :
    augFiltration R X m * augFiltration R X n ≤ augFiltration R X (m + n) :=
  Ideal.mul_le.mpr fun _ hx _ hy ↦ mul_mem_augFiltration hx hy

/-- Right ideal absorption of `augFiltration R X n`: for any `x ∈ augFiltration R X n` and any
`a : FreeAlgebra R X`, `x * a ∈ augFiltration R X n`. -/
theorem mul_right_mem_augFiltration {n : ℕ} {x : FreeAlgebra R X}
    (hx : x ∈ augFiltration R X n) (a : FreeAlgebra R X) :
    x * a ∈ augFiltration R X n := by
  have ha : a ∈ augFiltration R X 0 := by rw [augFiltration_zero]; trivial
  simpa using mul_mem_augFiltration hx ha

variable (R X) in
/-- Each filtration stage `FreeAlgebra.augFiltration R X n` is a two-sided ideal. -/
instance instIsTwoSidedAugFiltration (n : ℕ) : (augFiltration R X n).IsTwoSided :=
  ⟨fun {_} b ha ↦ mul_right_mem_augFiltration ha b⟩

variable (R X) in
/-- Separation of the augmentation filtration over any commutative semiring `R`: the infimum of
`augFiltration R X n` over all `n : ℕ` is `⊥`. -/
@[simp]
theorem iInf_augFiltration :
    (⨅ n : ℕ, augFiltration R X n) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  apply ext_coeff fun w ↦ ?_
  rw [map_zero]
  exact ((Submodule.mem_iInf _).mp hx (w.toList.length + 1)) w (Nat.lt_succ_self _)

private theorem coeff_constr_ite (p : FreeMonoid X → Prop) [DecidablePred p]
    (w : FreeMonoid X) (x : FreeAlgebra R X) :
    coeff w
      ((basisFreeMonoid R X).constr R (fun v ↦ if p v then basisFreeMonoid R X v else 0) x) =
      if p w then coeff w x else 0 := by
  classical
  have h := LinearMap.congr_fun
    (f := (coeff w).comp ((basisFreeMonoid R X).constr R fun v ↦
      if p v then basisFreeMonoid R X v else 0))
    (g := if p w then coeff w else 0) ((basisFreeMonoid R X).ext fun v ↦ by
      simp only [LinearMap.comp_apply, Module.Basis.constr_basis]
      by_cases hv : p v <;> by_cases hw : p w
      · simp [hv, hw]
      · simp [hv, hw, show v.toList ≠ w.toList from fun heq ↦ hw (FreeMonoid.ext heq ▸ hv)]
      · simp [hv, hw, show v.toList ≠ w.toList from fun heq ↦ hv (FreeMonoid.ext heq ▸ hw)]
      · simp [hv, hw]) x
  simpa [apply_ite (fun f : FreeAlgebra R X →ₗ[R] R ↦ f x)] using h

variable (R X) in
/-- Linear truncation of `FreeAlgebra R X` onto words of length at most `n`. -/
noncomputable def truncLeLinearMap (n : ℕ) : FreeAlgebra R X →ₗ[R] FreeAlgebra R X :=
  (basisFreeMonoid R X).constr R fun w ↦ if w.toList.length ≤ n then basisFreeMonoid R X w else 0

variable (R X) in
/-- Linear truncation of `FreeAlgebra R X` onto words of length strictly greater than `n`. -/
noncomputable def truncGtLinearMap (n : ℕ) : FreeAlgebra R X →ₗ[R] FreeAlgebra R X :=
  (basisFreeMonoid R X).constr R fun w ↦ if n < w.toList.length then basisFreeMonoid R X w else 0

@[simp, grind =]
theorem coeff_truncLeLinearMap (n : ℕ) (w : FreeMonoid X) (x : FreeAlgebra R X) :
    coeff w (truncLeLinearMap R X n x) = if w.toList.length ≤ n then coeff w x else 0 :=
  coeff_constr_ite _ w x

@[simp, grind =]
theorem coeff_truncGtLinearMap (n : ℕ) (w : FreeMonoid X) (x : FreeAlgebra R X) :
    coeff w (truncGtLinearMap R X n x) = if n < w.toList.length then coeff w x else 0 :=
  coeff_constr_ite _ w x

/-- Decomposition of any `x : FreeAlgebra R X` into its `≤ n` and `> n` word-length truncations. -/
theorem truncLeLinearMap_add_truncGtLinearMap (n : ℕ) (x : FreeAlgebra R X) :
    truncLeLinearMap R X n x + truncGtLinearMap R X n x = x := by
  apply ext_coeff fun w ↦ ?_
  rw [map_add, coeff_truncLeLinearMap, coeff_truncGtLinearMap]
  by_cases hw : w.toList.length ≤ n
  · simp [hw, not_lt.mpr hw]
  · simp [hw, not_le.mp hw]

variable (R X) in
/-- Canonical `R`-linear direct-sum splitting of `FreeAlgebra R X` into words of length `≤ n`
(`degreeLeSubmodule R X n`) and words of length `≥ n + 1` (`augFiltration R X (n + 1)`), valid over
any commutative semiring `R`. -/
noncomputable def equivDegreeLeProdAugFiltration (n : ℕ) :
    FreeAlgebra R X ≃ₗ[R]
      degreeLeSubmodule R X n × ↥(augFiltration R X (n + 1)) where
  toFun x :=
    (⟨truncLeLinearMap R X n x, fun w hw ↦ by
        rw [coeff_truncLeLinearMap]
        exact ite_eq_right_iff.mpr fun hle ↦ False.elim (not_le.mpr hw hle)⟩,
     ⟨truncGtLinearMap R X n x, fun w hw ↦ by
        rw [coeff_truncGtLinearMap]
        exact ite_eq_right_iff.mpr fun _ ↦ False.elim (by omega)⟩)
  invFun p := p.1.1 + p.2.1
  map_add' x y := by ext <;> simp
  map_smul' r x := by ext <;> simp
  left_inv x := truncLeLinearMap_add_truncGtLinearMap n x
  right_inv := fun ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ ↦ by
    have hu_le : truncLeLinearMap R X n u = u := ext_coeff fun w ↦ by
      rw [coeff_truncLeLinearMap]; split_ifs with hw
      · rfl
      · exact (hu w (not_le.mp hw)).symm
    have hv_le : truncLeLinearMap R X n v = 0 := ext_coeff fun w ↦ by
      rw [coeff_truncLeLinearMap, map_zero]; split_ifs with hw
      · exact hv w (Nat.lt_succ_of_le hw)
      · rfl
    have hu_gt : truncGtLinearMap R X n u = 0 := ext_coeff fun w ↦ by
      rw [coeff_truncGtLinearMap, map_zero]; split_ifs with hw
      · exact hu w hw
      · rfl
    have hv_gt : truncGtLinearMap R X n v = v := ext_coeff fun w ↦ by
      rw [coeff_truncGtLinearMap]; split_ifs with hw
      · rfl
      · exact (hv w (by omega)).symm
    ext
    · simp [hu_le, hv_le]
    · simp [hu_gt, hv_gt]

@[simp, grind =]
theorem equivDegreeLeProdAugFiltration_symm_apply (n : ℕ)
    (p : degreeLeSubmodule R X n × ↥(augFiltration R X (n + 1))) :
    (equivDegreeLeProdAugFiltration R X n).symm p = p.1.1 + p.2.1 :=
  rfl

@[simp, grind =]
theorem coeff_equivDegreeLeProdAugFiltration_fst (n : ℕ) (w : FreeMonoid X)
    (x : FreeAlgebra R X) :
    coeff w ((equivDegreeLeProdAugFiltration R X n x).1 : FreeAlgebra R X) =
      if w.toList.length ≤ n then coeff w x else 0 :=
  coeff_truncLeLinearMap n w x

@[simp, grind =]
theorem coeff_equivDegreeLeProdAugFiltration_snd (n : ℕ) (w : FreeMonoid X)
    (x : FreeAlgebra R X) :
    coeff w ((equivDegreeLeProdAugFiltration R X n x).2 : FreeAlgebra R X) =
      if n < w.toList.length then coeff w x else 0 :=
  coeff_truncGtLinearMap n w x

variable (R X) in
/-- Every word-basis vector `basisFreeMonoid R X w` of word length at least `n` belongs to
`augIdeal R X ^ n`. -/
theorem basisFreeMonoid_mem_augIdeal_pow {n : ℕ} {w : FreeMonoid X}
    (hw : n ≤ w.toList.length) :
    basisFreeMonoid R X w ∈ augIdeal R X ^ n := by
  induction n generalizing w with
  | zero =>
    rw [Submodule.pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  | succ k ih =>
    cases hw_list : w.toList with
    | nil =>
      rw [hw_list, List.length_nil] at hw
      exact False.elim (Nat.not_succ_le_zero k hw)
    | cons a u =>
      have hw_eq : w = FreeMonoid.of a * FreeMonoid.ofList u := FreeMonoid.ext hw_list
      have hlen : k ≤ (FreeMonoid.ofList u).toList.length := by
        rw [hw_list, List.length_cons] at hw
        exact Nat.le_of_succ_le_succ hw
      have hprod : basisFreeMonoid R X w = ι R a * basisFreeMonoid R X (FreeMonoid.ofList u) := by
        rw [hw_eq]; simp
      rw [Ideal.IsTwoSided.pow_succ, hprod]
      exact Ideal.mul_mem_mul (ι_mem_augIdeal a) (ih hlen)

variable (R X) in
/-- Over any commutative semiring `R`, the `n`-th power of `augIdeal R X` coincides with
`augFiltration R X n`. -/
theorem augIdeal_pow_eq_augFiltration (n : ℕ) :
    augIdeal R X ^ n = augFiltration R X n := by
  refine le_antisymm ?_ (fun x hx ↦ ?_)
  · induction n with
    | zero => rw [Submodule.pow_zero, Ideal.one_eq_top, augFiltration_zero]
    | succ k ih =>
      rw [Ideal.IsTwoSided.pow_succ, show k + 1 = 1 + k from Nat.add_comm k 1]
      refine Ideal.mul_le.mpr fun u hu v hv ↦ ?_
      rw [← augFiltration_one_eq_augIdeal] at hu
      exact mul_mem_augFiltration hu (ih hv)
  · rw [← (basisFreeMonoid R X).linearCombination_repr x, Finsupp.linearCombination_apply,
      Finsupp.sum]
    refine sum_mem fun w _ ↦ ?_
    by_cases hw : w.toList.length < n
    · simp [repr_basisFreeMonoid_apply, hx w hw]
    · rw [Algebra.smul_def]
      exact Ideal.mul_mem_left _ _ (basisFreeMonoid_mem_augIdeal_pow R X (not_lt.mp hw))

/-- Characterization of `x ∈ augIdeal R X ^ n` by vanishing of word coordinates of length `< n`. -/
theorem mem_augIdeal_pow_iff_coeff_eq_zero {n : ℕ} {x : FreeAlgebra R X} :
    x ∈ augIdeal R X ^ n ↔
      ∀ w : FreeMonoid X, w.toList.length < n → coeff w x = 0 := by
  rw [augIdeal_pow_eq_augFiltration, mem_augFiltration_iff]

variable (R X) in
/-- **Krull intersection theorem for free associative algebras**: over any commutative semiring `R`
(and in particular any commutative ring `R`) and for any generator alphabet `X`, the intersection
of all powers of `FreeAlgebra.augIdeal R X` is `⊥`. -/
@[simp]
theorem iInf_augIdeal_pow :
    (⨅ n : ℕ, augIdeal R X ^ n) = ⊥ := by
  simp only [augIdeal_pow_eq_augFiltration, iInf_augFiltration]

end AugmentationSemiring

/-! ### 2. Augmentation splitting over commutative rings -/

section AugmentationCommRing

variable (R X : Type*) [CommRing R]

/-- Over a commutative ring `R`, `FreeAlgebra.augIdeal R X` is an augmentation ideal in Mathlib's
sense `Ideal.IsAugmentation`, complementing the scalar submodule `1 : Submodule R _`. -/
theorem augIdeal_isAugmentation :
    (augIdeal R X).IsAugmentation R :=
  AlgHom.isAugmentation_ker (algebraMapInv : FreeAlgebra R X →ₐ[R] R)

/-- Canonical `R`-linear splitting `FreeAlgebra R X ≃ₗ[R] R × augIdeal R X` sending `x` to
`(coeff 1 x, x - algebraMap R _ (coeff 1 x))`. -/
noncomputable def equivProdAugIdeal :
    FreeAlgebra R X ≃ₗ[R] R × ↥(augIdeal R X) :=
  AlgHom.equivProdKer (algebraMapInv : FreeAlgebra R X →ₐ[R] R)

theorem equivProdAugIdeal_def :
    equivProdAugIdeal R X =
      AlgHom.equivProdKer (algebraMapInv : FreeAlgebra R X →ₐ[R] R) :=
  rfl

@[simp, grind =]
theorem equivProdAugIdeal_apply_fst (x : FreeAlgebra R X) :
    (equivProdAugIdeal R X x).1 = coeff (1 : FreeMonoid X) x := by
  change (AlgHom.equivProdKer (algebraMapInv : FreeAlgebra R X →ₐ[R] R) x).1 = _
  rw [AlgHom.equivProdKer_apply_fst, algebraMapInv_eq_coeff_one]

@[simp, grind =]
theorem coe_equivProdAugIdeal_apply_snd (x : FreeAlgebra R X) :
    ((equivProdAugIdeal R X x).2 : FreeAlgebra R X) =
      x - algebraMap R (FreeAlgebra R X) (coeff (1 : FreeMonoid X) x) := by
  change ((AlgHom.equivProdKer (algebraMapInv : FreeAlgebra R X →ₐ[R] R) x).2 : FreeAlgebra R X) = _
  rw [AlgHom.coe_equivProdKer_apply_snd, algebraMapInv_eq_coeff_one]

@[simp, grind =]
theorem equivProdAugIdeal_symm_apply (p : R × ↥(augIdeal R X)) :
    (equivProdAugIdeal R X).symm p = algebraMap R (FreeAlgebra R X) p.1 + p.2 :=
  AlgHom.equivProdKer_symm_apply (algebraMapInv : FreeAlgebra R X →ₐ[R] R) p

end AugmentationCommRing

/-! ### 3. Authentic separation witnesses over `ℤ` -/

section SeparationWitnesses

/-- Over `ℤ`, for any two distinct letters `x₀ ≠ x₁` in an alphabet `X`, the degree-`2` generator
products `ι ℤ x₀ * ι ℤ x₁` and `ι ℤ x₁ * ι ℤ x₀` do not commute. -/
theorem ι_mul_ι_ne_comm_int {X : Type*} {x₀ x₁ : X} (hne : x₀ ≠ x₁) :
    ι ℤ x₀ * ι ℤ x₁ ≠ ι ℤ x₁ * ι ℤ x₀ := by
  classical
  intro h
  have hc := congrArg (coeff (R := ℤ) (FreeMonoid.ofList [x₀, x₁])) h
  have hp01 : ι ℤ x₀ * ι ℤ x₁ = (([x₀, x₁] : List X).map (ι ℤ)).prod := by simp
  have hp10 : ι ℤ x₁ * ι ℤ x₀ = (([x₁, x₀] : List X).map (ι ℤ)).prod := by simp
  rw [hp01, hp10, coeff_list_prod_map_ι, coeff_list_prod_map_ι] at hc
  have hlist : ([x₁, x₀] : List X) ≠ [x₀, x₁] := fun hl ↦ hne (List.cons.inj hl).1.symm
  simp only [↓reduceIte, hlist] at hc
  exact one_ne_zero hc

/-- Over `ℤ`, for any letters `x₀, x₁ : X`, the degree-`2` product `ι ℤ x₀ * ι ℤ x₁` lies in
`augIdeal ℤ X ^ 2`. -/
theorem ι_mul_ι_mem_augIdeal_sq_int {X : Type*} (x₀ x₁ : X) :
    ι ℤ x₀ * ι ℤ x₁ ∈ augIdeal ℤ X ^ 2 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, Ideal.IsTwoSided.pow_succ, Submodule.pow_one]
  exact Ideal.mul_mem_mul (ι_mem_augIdeal x₀) (ι_mem_augIdeal x₁)

/-- Over `ℤ`, for any letters `x₀, x₁ : X`, the degree-`2` product `ι ℤ x₀ * ι ℤ x₁` does not lie
in `augIdeal ℤ X ^ 3`. -/
theorem ι_mul_ι_notMem_augIdeal_cube_int {X : Type*} (x₀ x₁ : X) :
    ι ℤ x₀ * ι ℤ x₁ ∉ augIdeal ℤ X ^ 3 := by
  classical
  rw [mem_augIdeal_pow_iff_coeff_eq_zero]
  intro h
  have h1 := h (FreeMonoid.ofList [x₀, x₁]) (by simp)
  have hprod : ι ℤ x₀ * ι ℤ x₁ = (([x₀, x₁] : List X).map (ι ℤ)).prod := by simp
  rw [hprod, coeff_list_prod_map_ι] at h1
  simp only [↓reduceIte] at h1
  exact one_ne_zero h1

/-- Strict filtration inclusion `augIdeal ℤ (Fin 2) ^ 3 < augIdeal ℤ (Fin 2) ^ 2`. -/
theorem augIdeal_cube_lt_sq_int :
    augIdeal ℤ (Fin 2) ^ 3 < augIdeal ℤ (Fin 2) ^ 2 := by
  refine lt_of_le_of_ne ?_ fun heq ↦
    ι_mul_ι_notMem_augIdeal_cube_int (0 : Fin 2) 1 (heq ▸ ι_mul_ι_mem_augIdeal_sq_int 0 1)
  rw [augIdeal_pow_eq_augFiltration, augIdeal_pow_eq_augFiltration]
  exact augFiltration_antitone ℤ (Fin 2) (by decide)

end SeparationWitnesses

end FreeAlgebra
