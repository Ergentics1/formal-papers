module

public import PaperLib.LinearAlgebra.FreeAlgebra.AugmentedFiltration.Coordinates
public import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# Canonical `ℕ`-Grading and Ascending Degree Filtration of Free Algebras

Building on `PaperLib.LinearAlgebra.FreeAlgebra.AugmentedFiltration.Coordinates`, this module
constructs the internal `ℕ`-grading by word length and the exhaustive ascending degree filtration on
`FreeAlgebra R X` over an arbitrary commutative semiring `R`:

1. **Internal `ℕ`-grading**: `FreeAlgebra.homogeneousSubmodule R X n` defines the `n`-th
   homogeneous component as the `n`-th power of the `R`-linear span of `ι R`, characterizes
   membership by vanishing of `FreeAlgebra.coeff w` off word length `n`
   (`FreeAlgebra.mem_homogeneousSubmodule_iff_coeff`), equips `FreeAlgebra R X` with its canonical
   `GradedAlgebra` instance via `FreeAlgebra.gradedDecomposeHom`, and provides the degree-`n`
   projections `FreeAlgebra.homogeneousProj`.
2. **Ascending degree filtration**: `FreeAlgebra.degreeLeSubmodule R X n` consists of elements
   supported on words of length at most `n`; it is monotone, filtered under multiplication
   (`FreeAlgebra.degreeLeSubmodule_mul_le`), equals the finite supremum of homogeneous components
   up to degree `n` (`FreeAlgebra.degreeLeSubmodule_eq_sup_homogeneousSubmodule`), and is exhaustive
   (`FreeAlgebra.iSup_degreeLeSubmodule`).

## Main declarations

- `FreeAlgebra.homogeneousSubmodule`, `FreeAlgebra.homogeneousSubmodule_def`,
  `FreeAlgebra.homogeneousSubmodule_zero`, `FreeAlgebra.homogeneousSubmodule_one`,
  `FreeAlgebra.homogeneousSubmodule_mul`, `FreeAlgebra.instGradedMonoidHomogeneousSubmodule`,
  `FreeAlgebra.basisFreeMonoid_mem_homogeneousSubmodule`,
  `FreeAlgebra.homogeneousSubmodule_eq_span_basisFreeMonoid`.
- `FreeAlgebra.gradedDecomposeHom`, `FreeAlgebra.gradedDecomposeHom_def`,
  `FreeAlgebra.gradedAlgebra`, `FreeAlgebra.homogeneousProj`, `FreeAlgebra.homogeneousProj_def`,
  `FreeAlgebra.homogeneousProj_mem_homogeneousSubmodule`, `FreeAlgebra.coeff_homogeneousProj`,
  `FreeAlgebra.mem_homogeneousSubmodule_iff_coeff`.
- `FreeAlgebra.degreeLeSubmodule`, `FreeAlgebra.mem_degreeLeSubmodule_iff`,
  `FreeAlgebra.degreeLeSubmodule_mono`, `FreeAlgebra.mul_mem_degreeLeSubmodule`,
  `FreeAlgebra.degreeLeSubmodule_mul_le`,
  `FreeAlgebra.degreeLeSubmodule_eq_sup_homogeneousSubmodule`, `FreeAlgebra.iSup_degreeLeSubmodule`.
-/

@[expose] public section

open scoped DirectSum

namespace FreeAlgebra

section GradingAndDegreeFiltration

variable (R X : Type*) [CommSemiring R]

/-- The `n`-th homogeneous submodule of `FreeAlgebra R X`, defined as the `n`-th power of the
`R`-linear span of the generators `ι R x`. -/
noncomputable def homogeneousSubmodule (n : ℕ) : Submodule R (FreeAlgebra R X) :=
  LinearMap.range (Finsupp.linearCombination R (ι R)) ^ n

theorem homogeneousSubmodule_def (n : ℕ) :
    homogeneousSubmodule R X n = LinearMap.range (Finsupp.linearCombination R (ι R)) ^ n :=
  rfl

@[simp, grind =]
theorem homogeneousSubmodule_zero :
    homogeneousSubmodule R X 0 = 1 :=
  pow_zero _

/-- The degree-`1` homogeneous submodule is the `R`-linear span of `Set.range (ι R)`. -/
theorem homogeneousSubmodule_one :
    homogeneousSubmodule R X 1 = Submodule.span R (Set.range (ι R)) := by
  rw [homogeneousSubmodule_def, pow_one, Finsupp.range_linearCombination]

/-- Multiplicativity of `FreeAlgebra.homogeneousSubmodule` across word degrees. -/
theorem homogeneousSubmodule_mul (m n : ℕ) :
    homogeneousSubmodule R X m * homogeneousSubmodule R X n =
      homogeneousSubmodule R X (m + n) :=
  (pow_add _ m n).symm

/-- Multiplicative graded-monoid instance on `FreeAlgebra.homogeneousSubmodule R X`. -/
instance instGradedMonoidHomogeneousSubmodule :
    SetLike.GradedMonoid (homogeneousSubmodule R X) :=
  inferInstanceAs (SetLike.GradedMonoid (LinearMap.range (Finsupp.linearCombination R (ι R)) ^ ·))

/-- Every generator `ι R x` belongs to `homogeneousSubmodule R X 1`. -/
theorem ι_mem_homogeneousSubmodule_one (x : X) :
    ι R x ∈ homogeneousSubmodule R X 1 := by
  rw [homogeneousSubmodule_one]
  exact Submodule.subset_span ⟨x, rfl⟩

/-- Every word-basis vector `basisFreeMonoid R X w` of word length `n` belongs to
`homogeneousSubmodule R X n`. -/
theorem basisFreeMonoid_mem_homogeneousSubmodule {n : ℕ} {w : FreeMonoid X}
    (hw : w.toList.length = n) :
    basisFreeMonoid R X w ∈ homogeneousSubmodule R X n := by
  subst hw
  induction w using FreeMonoid.inductionOn' with
  | one =>
    simp only [TauCeti.basisFreeMonoid_apply, FreeMonoid.toList_one, List.map_nil, List.prod_nil,
      List.length_nil, homogeneousSubmodule_zero]
    exact (Submodule.one_le (P := (1 : Submodule R (FreeAlgebra R X)))).mp le_rfl
  | of_mul a u ih =>
    have hmul : basisFreeMonoid R X (FreeMonoid.of a * u) = ι R a * basisFreeMonoid R X u := by
      simp
    rw [FreeMonoid.toList_of_mul, List.length_cons, homogeneousSubmodule_def, pow_succ', hmul]
    exact Submodule.mul_mem_mul ⟨Finsupp.single a 1, by simp⟩ ih

/-- `homogeneousSubmodule R X n` equals the `R`-linear span of word-basis vectors of length `n`. -/
theorem homogeneousSubmodule_eq_span_basisFreeMonoid (n : ℕ) :
    homogeneousSubmodule R X n =
      Submodule.span R {x : FreeAlgebra R X |
        ∃ w : FreeMonoid X, w.toList.length = n ∧ basisFreeMonoid R X w = x} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · induction n with
    | zero =>
      rw [homogeneousSubmodule_zero, Submodule.one_le]
      exact Submodule.subset_span ⟨1, rfl, by simp⟩
    | succ k ih =>
      rw [homogeneousSubmodule_def, pow_succ', ← homogeneousSubmodule_def,
        Finsupp.range_linearCombination]
      refine Submodule.mul_le.mpr fun y hy z hz ↦ ?_
      replace hz := ih hz
      induction hy using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨a, rfl⟩ := hu
        induction hz using Submodule.span_induction with
        | mem v hv =>
          obtain ⟨w, hw, rfl⟩ := hv
          refine Submodule.subset_span ⟨FreeMonoid.of a * w, ?_, by simp⟩
          rw [FreeMonoid.toList_of_mul, List.length_cons, hw]
        | zero => simp
        | add _ _ _ _ ih₁ ih₂ => rw [mul_add]; exact add_mem ih₁ ih₂
        | smul r _ _ ihv => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ihv
      | zero => simp
      | add _ _ _ _ ih₁ ih₂ => rw [add_mul]; exact add_mem ih₁ ih₂
      | smul r _ _ ihu => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ihu
  · rintro _ ⟨w, hw, rfl⟩
    exact basisFreeMonoid_mem_homogeneousSubmodule R X hw

/-- Canonical `R`-algebra decomposition homomorphism sending each generator `ι R x` into degree `1`
of `⨁ i : ℕ, homogeneousSubmodule R X i`. -/
noncomputable def gradedDecomposeHom :
    FreeAlgebra R X →ₐ[R] ⨁ i : ℕ, homogeneousSubmodule R X i :=
  lift R fun x ↦ DirectSum.of (fun i : ℕ ↦ ↥(homogeneousSubmodule R X i)) 1
    ⟨ι R x, ι_mem_homogeneousSubmodule_one R X x⟩

theorem gradedDecomposeHom_def :
    gradedDecomposeHom R X = lift R fun x ↦
      DirectSum.of (fun i : ℕ ↦ ↥(homogeneousSubmodule R X i)) 1
        ⟨ι R x, ι_mem_homogeneousSubmodule_one R X x⟩ :=
  rfl

@[simp, grind =]
theorem gradedDecomposeHom_ι (x : X) :
    gradedDecomposeHom R X (ι R x) =
      DirectSum.of (fun i : ℕ ↦ ↥(homogeneousSubmodule R X i)) 1
        ⟨ι R x, ι_mem_homogeneousSubmodule_one R X x⟩ :=
  lift_ι_apply _ x

variable {R X} in
/-- `FreeAlgebra R X` is internally `ℕ`-graded by `FreeAlgebra.homogeneousSubmodule R X`. -/
noncomputable instance gradedAlgebra : GradedAlgebra (homogeneousSubmodule R X) :=
  GradedAlgebra.ofAlgHom (homogeneousSubmodule R X) (gradedDecomposeHom R X)
    (by ext x; simp)
    fun i x ↦ by
      obtain ⟨x, hx⟩ := x
      dsimp only [Subtype.coe_mk]
      induction hx using Submodule.pow_induction_on_left' with
      | algebraMap r =>
        rw [AlgHom.commutes, DirectSum.algebraMap_apply]; rfl
      | add u v j hu hv ihu ihv =>
        rw [map_add, ihu, ihv, ← map_add]; rfl
      | mem_mul m hm j u hu ih =>
        obtain ⟨f, rfl⟩ := hm
        induction f using Finsupp.induction_linear with
        | zero =>
          simp only [map_zero, zero_mul]
          exact (map_zero (DirectSum.of (fun k : ℕ ↦ ↥(homogeneousSubmodule R X k)) j.succ)).symm
        | add f₁ f₂ hf₁ hf₂ =>
          have h1 : gradedDecomposeHom R X
              ((Finsupp.linearCombination R (ι R) (f₁ + f₂)) * u) =
              gradedDecomposeHom R X (Finsupp.linearCombination R (ι R) f₁ * u) +
                gradedDecomposeHom R X (Finsupp.linearCombination R (ι R) f₂ * u) := by
            rw [map_add, add_mul, map_add]
          rw [h1, hf₁, hf₂, ← map_add]
          congr 1
          exact Subtype.ext (by simp [add_mul])
        | single a r =>
          have hlin : Finsupp.linearCombination R (ι R) (Finsupp.single a r) * u =
              r • (ι R a * u) := by simp [Finsupp.linearCombination_single]
          have h1 : gradedDecomposeHom R X
              (Finsupp.linearCombination R (ι R) (Finsupp.single a r) * u) =
              r • (gradedDecomposeHom R X (ι R a) * gradedDecomposeHom R X u) := by
            rw [hlin, map_smul, map_mul]
          rw [h1, ih, gradedDecomposeHom_ι, DirectSum.of_mul_of, ← DirectSum.of_smul]
          exact DirectSum.of_eq_of_gradedMonoid_eq (Sigma.subtype_ext (add_comm 1 j) hlin.symm)

/-- The canonical `R`-linear projection of `FreeAlgebra R X` onto its degree-`n` homogeneous
component inside `FreeAlgebra R X`. -/
noncomputable def homogeneousProj (n : ℕ) : FreeAlgebra R X →ₗ[R] FreeAlgebra R X :=
  GradedAlgebra.proj (homogeneousSubmodule R X) n

theorem homogeneousProj_def (n : ℕ) :
    homogeneousProj R X n = GradedAlgebra.proj (homogeneousSubmodule R X) n :=
  rfl

variable {R X}

/-- The image of `homogeneousProj R X n` lies in `homogeneousSubmodule R X n`. -/
theorem homogeneousProj_mem_homogeneousSubmodule (n : ℕ) (x : FreeAlgebra R X) :
    homogeneousProj R X n x ∈ homogeneousSubmodule R X n :=
  (DirectSum.decompose (homogeneousSubmodule R X) x n).2

@[simp, grind =]
theorem homogeneousProj_list_prod_map_ι (n : ℕ) (l : List X) :
    homogeneousProj R X n (l.map (ι R)).prod =
      if l.length = n then (l.map (ι R)).prod else 0 := by
  have hw := basisFreeMonoid_mem_homogeneousSubmodule R X (w := FreeMonoid.ofList l) rfl
  simp only [TauCeti.basisFreeMonoid_apply] at hw
  rw [homogeneousProj_def, GradedAlgebra.proj_apply]
  split_ifs with h
  · subst h; exact DirectSum.decompose_of_mem_same (homogeneousSubmodule R X) hw
  · exact DirectSum.decompose_of_mem_ne (homogeneousSubmodule R X) hw h

/-- Action of `homogeneousProj R X n` on word-basis elements `basisFreeMonoid R X w`. -/
@[grind =]
theorem homogeneousProj_basisFreeMonoid (n : ℕ) (w : FreeMonoid X) :
    homogeneousProj R X n (basisFreeMonoid R X w) =
      if w.toList.length = n then basisFreeMonoid R X w else 0 := by
  simp

/-- Action of `homogeneousProj R X n` on scalars `algebraMap R (FreeAlgebra R X) r`. -/
@[simp, grind =]
theorem homogeneousProj_algebraMap (n : ℕ) (r : R) :
    homogeneousProj R X n (algebraMap R (FreeAlgebra R X) r) =
      if n = 0 then algebraMap R (FreeAlgebra R X) r else 0 := by
  have h1 : algebraMap R (FreeAlgebra R X) r = r • (([] : List X).map (ι R)).prod := by
    simp [Algebra.algebraMap_eq_smul_one]
  rw [h1, map_smul, homogeneousProj_list_prod_map_ι, List.length_nil]
  by_cases hn : n = 0
  · subst hn; simp
  · simp [Ne.symm hn, hn]

/-- Action of `homogeneousProj R X n` on generators `ι R x`. -/
@[simp, grind =]
theorem homogeneousProj_ι (n : ℕ) (x : X) :
    homogeneousProj R X n (ι R x) = if n = 1 then ι R x else 0 := by
  have hx : ι R x = (([x] : List X).map (ι R)).prod := by simp
  rw [hx, homogeneousProj_list_prod_map_ι, List.length_singleton]
  by_cases hn : n = 1
  · subst hn; simp
  · simp [Ne.symm hn, hn]

/-- `coeff w` of `homogeneousProj R X n x` selects `coeff w x` when `w` has length `n` and
vanishes otherwise. -/
@[simp, grind =]
theorem coeff_homogeneousProj (n : ℕ) (w : FreeMonoid X) (x : FreeAlgebra R X) :
    coeff w (homogeneousProj R X n x) =
      if w.toList.length = n then coeff w x else 0 := by
  classical
  have h := LinearMap.congr_fun (f := (coeff w).comp (homogeneousProj R X n))
    (g := if w.toList.length = n then coeff w else 0) ((basisFreeMonoid R X).ext fun v ↦ by
      simp only [LinearMap.comp_apply, homogeneousProj_basisFreeMonoid]
      by_cases hlen : v.toList.length = n <;> by_cases hn : w.toList.length = n
      · simp [hlen, hn]
      · simp [hlen, hn, show v.toList ≠ w.toList from fun heq ↦ hn (heq ▸ hlen)]
      · simp [hlen, hn, show v.toList ≠ w.toList from fun heq ↦ hlen (heq ▸ hn)]
      · simp [hlen, hn]) x
  simpa [apply_ite (fun f : FreeAlgebra R X →ₗ[R] R ↦ f x)] using h

/-- Membership in `homogeneousSubmodule R X n` is equivalent to vanishing of all word coordinates
outside word length `n`. -/
theorem mem_homogeneousSubmodule_iff_coeff {n : ℕ} {x : FreeAlgebra R X} :
    x ∈ homogeneousSubmodule R X n ↔
      ∀ w : FreeMonoid X, w.toList.length ≠ n → coeff w x = 0 := by
  refine ⟨fun hx w hw ↦ ?_, fun h ↦ ?_⟩
  · have hproj : homogeneousProj R X n x = x := by
      rw [homogeneousProj_def, GradedAlgebra.proj_apply]
      exact DirectSum.decompose_of_mem_same (homogeneousSubmodule R X) hx
    rw [← hproj, coeff_homogeneousProj, ite_eq_right_iff.mpr fun hlen ↦ False.elim (hw hlen)]
  · have hproj : homogeneousProj R X n x = x := ext_coeff fun w ↦ by
      rw [coeff_homogeneousProj]
      split_ifs with hw
      · rfl
      · exact (h w hw).symm
    rw [← hproj]
    exact homogeneousProj_mem_homogeneousSubmodule n x

variable (R X) in
/-- The ascending word-length filtration submodule of `FreeAlgebra R X` consisting of elements
supported on words of length at most `n`. -/
noncomputable def degreeLeSubmodule (n : ℕ) : Submodule R (FreeAlgebra R X) where
  carrier := {x | ∀ w : FreeMonoid X, n < w.toList.length → coeff w x = 0}
  zero_mem' w _ := map_zero (coeff (R := R) w)
  add_mem' hx hy w hw := by rw [map_add, hx w hw, hy w hw, add_zero]
  smul_mem' r x hx w hw := by rw [map_smul, hx w hw, smul_zero]

@[simp, grind =]
theorem mem_degreeLeSubmodule_iff {n : ℕ} {x : FreeAlgebra R X} :
    x ∈ degreeLeSubmodule R X n ↔
      ∀ w : FreeMonoid X, n < w.toList.length → coeff w x = 0 :=
  Iff.rfl

/-- `FreeAlgebra.degreeLeSubmodule R X` is monotone in the degree bound `n`. -/
theorem degreeLeSubmodule_mono : Monotone (degreeLeSubmodule R X) :=
  fun _ _ hmn _ hx w hw ↦ hx w (lt_of_le_of_lt hmn hw)

/-- The multiplicative identity `1` belongs to `degreeLeSubmodule R X n` for every `n : ℕ`. -/
theorem one_mem_degreeLeSubmodule (n : ℕ) :
    (1 : FreeAlgebra R X) ∈ degreeLeSubmodule R X n := by
  classical
  intro w hw
  have hne : w.toList ≠ [] := fun hnil ↦ Nat.not_lt_zero n (by rwa [hnil, List.length_nil] at hw)
  simp [hne]

/-- `algebraMap R (FreeAlgebra R X) r` belongs to `degreeLeSubmodule R X n` for every `n : ℕ`. -/
theorem algebraMap_mem_degreeLeSubmodule (n : ℕ) (r : R) :
    algebraMap R (FreeAlgebra R X) r ∈ degreeLeSubmodule R X n := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact (degreeLeSubmodule R X n).smul_mem r (one_mem_degreeLeSubmodule n)

/-- Every generator `ι R a` belongs to `degreeLeSubmodule R X 1`. -/
theorem ι_mem_degreeLeSubmodule_one (a : X) :
    ι R a ∈ degreeLeSubmodule R X 1 := by
  classical
  intro w hw
  have hne : w.toList ≠ [a] := fun hsing ↦
    lt_irrefl 1 (by rwa [hsing, List.length_singleton] at hw)
  simp [hne]

/-- Multiplication is filtered with respect to `degreeLeSubmodule`: if `x` has degree `≤ m` and
`y` has degree `≤ n`, then `x * y` has degree `≤ m + n`. -/
theorem mul_mem_degreeLeSubmodule {m n : ℕ} {x y : FreeAlgebra R X}
    (hx : x ∈ degreeLeSubmodule R X m) (hy : y ∈ degreeLeSubmodule R X n) :
    x * y ∈ degreeLeSubmodule R X (m + n) := by
  intro w hw
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  by_cases hkm : m < k
  · rw [hx (FreeMonoid.ofList (w.toList.take k)) (by rw [List.length_take]; omega), zero_mul]
  · rw [hy (FreeMonoid.ofList (w.toList.drop k)) (by rw [List.length_drop]; omega), mul_zero]

variable (R X) in
/-- Submodule product inclusion for the ascending degree filtration:
`degreeLeSubmodule R X m * degreeLeSubmodule R X n ≤ degreeLeSubmodule R X (m + n)`. -/
theorem degreeLeSubmodule_mul_le (m n : ℕ) :
    degreeLeSubmodule R X m * degreeLeSubmodule R X n ≤ degreeLeSubmodule R X (m + n) :=
  Submodule.mul_le.mpr fun _ hx _ hy ↦ mul_mem_degreeLeSubmodule hx hy

/-- `homogeneousSubmodule R X k` is contained in `degreeLeSubmodule R X n` whenever `k ≤ n`. -/
theorem homogeneousSubmodule_le_degreeLeSubmodule {k n : ℕ} (hkn : k ≤ n) :
    homogeneousSubmodule R X k ≤ degreeLeSubmodule R X n :=
  fun _ hx w hw ↦ (mem_homogeneousSubmodule_iff_coeff.mp hx) w (by omega)

/-- Every `x ∈ degreeLeSubmodule R X n` equals the sum of its homogeneous projections up to
degree `n`. -/
theorem sum_homogeneousProj_of_mem_degreeLeSubmodule {n : ℕ} {x : FreeAlgebra R X}
    (hx : x ∈ degreeLeSubmodule R X n) :
    ∑ k ∈ Finset.range (n + 1), homogeneousProj R X k x = x := by
  apply ext_coeff fun w ↦ ?_
  rw [map_sum]
  by_cases hw : w.toList.length ≤ n
  · rw [Finset.sum_eq_single w.toList.length]
    · simp
    · intro k _ hne; simp [Ne.symm hne]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hw)))
  · rw [hx w (not_le.mp hw)]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    simp [show w.toList.length ≠ k by omega]

variable (R X) in
/-- `degreeLeSubmodule R X n` is the supremum of `homogeneousSubmodule R X k` for `k ≤ n`. -/
theorem degreeLeSubmodule_eq_sup_homogeneousSubmodule (n : ℕ) :
    degreeLeSubmodule R X n =
      (Finset.range (n + 1)).sup (homogeneousSubmodule R X) := by
  refine le_antisymm (fun x hx ↦ ?_) (Finset.sup_le fun k hk ↦
    homogeneousSubmodule_le_degreeLeSubmodule (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
  rw [← sum_homogeneousProj_of_mem_degreeLeSubmodule hx]
  exact sum_mem fun k hk ↦ (Finset.le_sup (f := homogeneousSubmodule R X) hk)
    (homogeneousProj_mem_homogeneousSubmodule k x)

variable (R X) in
/-- Exhaustiveness of the ascending degree filtration: the supremum of `degreeLeSubmodule R X n`
over all `n : ℕ` is `⊤`. -/
@[simp]
theorem iSup_degreeLeSubmodule :
    (⨆ n : ℕ, degreeLeSubmodule R X n) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [← (basisFreeMonoid R X).linearCombination_repr x, Finsupp.linearCombination_apply,
    Finsupp.sum]
  refine sum_mem fun w _ ↦ Submodule.smul_mem _ _ ?_
  exact Submodule.mem_iSup_of_mem w.toList.length
    (homogeneousSubmodule_le_degreeLeSubmodule le_rfl
      (basisFreeMonoid_mem_homogeneousSubmodule R X rfl))

end GradingAndDegreeFiltration

end FreeAlgebra
