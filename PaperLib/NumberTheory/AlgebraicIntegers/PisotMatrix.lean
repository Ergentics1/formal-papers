module

public import PaperLib.LinearAlgebra.Matrix.PerronPrimitive
public import PaperLib.NumberTheory.AlgebraicIntegers.PisotSalem
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs

import Mathlib.FieldTheory.Galois.Infinite

/-!
# Bounded Matrix Orbits, Milne's Galois Subspace Descent, and Primitive Pisot Matrices

This module develops three foundational matrix-theoretic and Galois-theoretic components
complementing `PaperLib.NumberTheory.AlgebraicIntegers.PisotSalem`:
1. **Bounded Rational Matrix Orbits**: the predicate `Matrix.IsBoundedRatOrbit` for rational row
   vectors `u : A → ℚ` under powers of an integer matrix `M : Matrix A A ℤ`, together with positive
   witnesses (identity and `2 × 2` swap matrices) and the unbounded `2 • 1` witness via Archimedean
   power growth.
2. **Milne's Galois Subspace Descent**: coordinatewise scalar extension `Matrix.scalarExtendVec`,
   coordinatewise Galois action `Matrix.galoisActVec`, Galois-invariant subspaces
   `Matrix.IsGaloisInvariantSubspace`, the `k`-rational intersection `Matrix.rationalSubspace`, and
   Milne's spanning and equal-dimension descent theorems over any Galois field extension `K / k` and
   finite index type `A`.
3. **Strictly Positive, Primitive, and Pisot Matrices**: entrywise strict positivity
   `Matrix.IsStrictlyPositive`, strictly monotone ring-homomorphism invariance of
   `Matrix.IsPrimitive`, the `2 × 2` integer Fibonacci matrix `Matrix.fibonacciMatrix`, uniqueness
   of Pisot eigenvalues (`Matrix.IsPisotEigenvalue.unique`), and the spectral bridge showing that
   every Pisot eigenvalue is a `TauCeti.IsPisot` number and hence a `Real.IsPerron` number.

## Main declarations

* `Matrix.IsBoundedRatOrbit`, `Matrix.isBoundedRatOrbit_iff`: boundedness of rational row-vector
  orbits under powers of `M : Matrix A A ℤ`.
* `Matrix.scalarExtendVec`, `Matrix.galoisActVec`, `Matrix.IsGaloisInvariantSubspace`,
  `Matrix.rationalSubspace`, `Matrix.span_scalarExtendVec_rationalSubspace_eq`,
  `Matrix.finiteDimensional_rationalSubspace`, `Matrix.finrank_rationalSubspace_eq`: Milne's Galois
  subspace descent on `A → K`.
* `Matrix.IsStrictlyPositive`, `Matrix.isPrimitive_map_iff`, `Matrix.isPrimitive_map_intCast_iff`,
  `Matrix.isPrimitive_map_natCast_iff_exists_isStrictlyPositive`: entrywise strict positivity and
  functoriality of matrix primitivity.
* `Matrix.fibonacciMatrix`, `Matrix.isPrimitive_fibonacciMatrix`, `Matrix.IsPisotEigenvalue`,
  `Matrix.IsPisotMatrix`, `Matrix.IsPisotEigenvalue.unique`, `Matrix.IsPisotEigenvalue.isPisot`,
  `Matrix.IsPisotEigenvalue.isPerron`, `Matrix.isPisotEigenvalue_fibonacciMatrix`,
  `Matrix.isPisotMatrix_fibonacciMatrix`: spectral theory and witnesses for Pisot matrices.
-/

@[expose] public section

section BoundedRatOrbits

namespace Matrix

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- A rational row vector `u : A → ℚ` has a *bounded rational orbit* under `M : Matrix A A ℤ` if
there exists `B : ℝ` such that `|((u ᵥ* (M.map Int.cast) ^ n) a : ℝ)| ≤ B` for all `n : ℕ` and
`a : A`. -/
def IsBoundedRatOrbit (M : Matrix A A ℤ) (u : A → ℚ) : Prop :=
  ∃ B : ℝ, ∀ n : ℕ, ∀ a : A, |(((u ᵥ* (M.map (Int.cast : ℤ → ℚ)) ^ n) a : ℚ) : ℝ)| ≤ B

/-- Unfolding characterization of `Matrix.IsBoundedRatOrbit`. -/
@[simp, grind =]
theorem isBoundedRatOrbit_iff {M : Matrix A A ℤ} {u : A → ℚ} :
    M.IsBoundedRatOrbit u ↔
      ∃ B : ℝ, ∀ n : ℕ, ∀ a : A, |(((u ᵥ* (M.map (Int.cast : ℤ → ℚ)) ^ n) a : ℚ) : ℝ)| ≤ B :=
  Iff.rfl

/-- Every rational row vector `u : A → ℚ` has a bounded rational orbit under the identity matrix
`1 : Matrix A A ℤ`. -/
theorem isBoundedRatOrbit_one (u : A → ℚ) : (1 : Matrix A A ℤ).IsBoundedRatOrbit u := by
  refine ⟨∑ a : A, |(u a : ℝ)|, fun n a ↦ ?_⟩
  have hmap : ((1 : Matrix A A ℤ).map (Int.cast : ℤ → ℚ)) ^ n = 1 := by simp
  rw [hmap, vecMul_one]
  exact Finset.single_le_sum (f := fun b : A ↦ |(u b : ℝ)|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a)

/-- On `Fin 2`, the rational row vector `![1, 2]` has a bounded rational orbit under the swap
matrix `Matrix.of ![![0, 1], ![1, 0]]`. -/
theorem isBoundedRatOrbit_swap_fin_two :
    (Matrix.of ![![0, 1], ![1, 0]] : Matrix (Fin 2) (Fin 2) ℤ).IsBoundedRatOrbit ![1, 2] := by
  let S : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![0, 1], ![1, 0]]
  have hmap : (Matrix.of ![![0, 1], ![1, 0]] : Matrix (Fin 2) (Fin 2) ℤ).map
      (Int.cast : ℤ → ℚ) = S := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hsq : S ^ 2 = 1 := by
    ext i j
    rw [sq, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [S]
  have hpow : ∀ n : ℕ, S ^ n = 1 ∨ S ^ n = S := fun n ↦ by
    induction n with
    | zero => exact Or.inl (pow_zero S)
    | succ k ih =>
      exact ih.elim (fun hk ↦ Or.inr (by rw [pow_succ, hk, one_mul]))
        (fun hk ↦ Or.inl (by rw [pow_succ, hk, ← sq, hsq]))
  refine ⟨2, fun n a ↦ ?_⟩
  rw [hmap]
  rcases hpow n with hn | hn <;> rw [hn]
  · rw [vecMul_one]
    fin_cases a <;> norm_num
  · fin_cases a <;> norm_num [S, vecMul, dotProduct, Fin.sum_univ_two]

/-- On `Fin 2`, the rational row vector `![1, 0]` does not have a bounded rational orbit under
`(2 : ℤ) • 1`. -/
theorem not_isBoundedRatOrbit_two_smul_one :
    ¬ ((2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)).IsBoundedRatOrbit ![1, 0] := by
  rintro ⟨B, hB⟩
  have hpow : ∀ n : ℕ,
      ((![1, 0] ᵥ* (((2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)).map (Int.cast : ℤ → ℚ)) ^ n) 0 :
        ℝ) = (2 : ℝ) ^ n := fun n ↦ by
    have h1 :
        ((2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)).map (Int.cast : ℤ → ℚ) = (2 : ℚ) • 1 := by
      ext i j
      simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> norm_num
    rw [h1, smul_pow, one_pow, vecMul_smul, vecMul_one]
    simp
  refine one_ne_zero (Complex.eq_zero_of_one_lt_norm_of_pow_mul_norm_le (μ := 2) (by simp)
    (C := B) fun n ↦ ?_)
  rw [norm_one, mul_one, Complex.norm_ofNat]
  have hn := hB n 0
  rwa [hpow n, abs_of_pos (by positivity)] at hn

end Matrix

end BoundedRatOrbits

section GaloisSubspaceDescent

namespace Matrix

variable {k K A : Type*} [Field k] [Field K] [Algebra k K]

variable (k K A) in
/-- Coordinatewise scalar extension `(A → k) →ₗ[k] (A → K)` given by `w ↦ algebraMap k K ∘ w`. -/
def scalarExtendVec : (A → k) →ₗ[k] (A → K) where
  toFun w a := algebraMap k K (w a)
  map_add' w₁ w₂ := by ext a; simp
  map_smul' c w := by ext a; simp [Algebra.smul_def]

/-- Definitional characterization of `Matrix.scalarExtendVec` on functions. -/
theorem scalarExtendVec_def (w : A → k) :
    scalarExtendVec k K A w = fun a ↦ algebraMap k K (w a) := rfl

/-- Coordinate evaluation of `Matrix.scalarExtendVec`. -/
@[simp, grind =]
theorem scalarExtendVec_apply (w : A → k) (a : A) :
    scalarExtendVec k K A w a = algebraMap k K (w a) := rfl

/-- Coordinatewise scalar extension `Matrix.scalarExtendVec` is injective. -/
theorem scalarExtendVec_injective : Function.Injective (scalarExtendVec k K A) :=
  fun _ _ h ↦ funext fun a ↦ (algebraMap k K).injective (congr_fun h a)

/-- Coordinatewise action of a `k`-algebra automorphism `σ : Gal(K/k)` on a vector `v : A → K`,
given by `(σ • v) a = σ (v a)`. -/
def galoisActVec (σ : Gal(K/k)) : (A → K) →ₗ[k] (A → K) where
  toFun v a := σ (v a)
  map_add' v₁ v₂ := by ext a; simp
  map_smul' c v := by ext a; simp

/-- Definitional characterization of `Matrix.galoisActVec` on vectors. -/
theorem galoisActVec_def (σ : Gal(K/k)) (v : A → K) :
    galoisActVec σ v = fun a ↦ σ (v a) := rfl

/-- Coordinate evaluation of `Matrix.galoisActVec`. -/
@[simp, grind =]
theorem galoisActVec_apply (σ : Gal(K/k)) (v : A → K) (a : A) :
    galoisActVec σ v a = σ (v a) := rfl

/-- Every Galois automorphism fixes vectors in the image of `Matrix.scalarExtendVec`. -/
@[simp, grind =]
theorem galoisActVec_scalarExtendVec (σ : Gal(K/k)) (w : A → k) :
    galoisActVec σ (scalarExtendVec k K A w) = scalarExtendVec k K A w := by
  ext a
  simp

/-- For a Galois extension `K / k`, a vector `v : A → K` is fixed by every `σ : Gal(K/k)` if and
only if `v` lies in the range of `Matrix.scalarExtendVec`. -/
theorem forall_galoisActVec_eq_iff_mem_range_scalarExtendVec [IsGalois k K] {v : A → K} :
    (∀ σ : Gal(K/k), galoisActVec σ v = v) ↔ v ∈ Set.range (scalarExtendVec k K A) := by
  refine ⟨fun hv ↦ ?_, fun ⟨w, hw⟩ σ ↦ hw ▸ galoisActVec_scalarExtendVec σ w⟩
  choose w₀ hw₀ using fun a : A ↦
    (InfiniteGalois.mem_range_algebraMap_iff_fixed (x := v a)).mpr fun σ ↦ congr_fun (hv σ) a
  exact ⟨w₀, funext hw₀⟩

variable (k) in
/-- A `K`-linear subspace `F : Submodule K (A → K)` is *Galois-invariant* over `k` if
`galoisActVec σ v ∈ F` for every `σ : Gal(K/k)` and `v ∈ F`. -/
def IsGaloisInvariantSubspace (F : Submodule K (A → K)) : Prop :=
  ∀ (σ : Gal(K/k)) ⦃v : A → K⦄, v ∈ F → galoisActVec σ v ∈ F

/-- Unfolding characterization of `Matrix.IsGaloisInvariantSubspace`. -/
@[simp, grind =]
theorem isGaloisInvariantSubspace_iff {F : Submodule K (A → K)} :
    IsGaloisInvariantSubspace k F ↔
      ∀ (σ : Gal(K/k)) ⦃v : A → K⦄, v ∈ F → galoisActVec σ v ∈ F :=
  Iff.rfl

variable (k K A) in
/-- The full vector space `⊤ : Submodule K (A → K)` is Galois-invariant over `k`. -/
theorem isGaloisInvariantSubspace_top : IsGaloisInvariantSubspace k (⊤ : Submodule K (A → K)) :=
  fun _ _ _ ↦ Submodule.mem_top

/-- The coordinate line `ℂ ∙ ![(1 : ℂ), 0]` in `Fin 2 → ℂ` is Galois-invariant over `ℝ`. -/
theorem isGaloisInvariantSubspace_span_e0_fin_two :
    IsGaloisInvariantSubspace ℝ (Submodule.span ℂ {![(1 : ℂ), 0]}) := fun σ v hv ↦ by
  rw [Submodule.mem_span_singleton] at hv ⊢
  rcases hv with ⟨c, rfl⟩
  exact ⟨σ c, by ext i; fin_cases i <;> simp [galoisActVec_apply]⟩

/-- The coordinate line `ℂ ∙ ![(1 : ℂ), 0]` in `Fin 2 → ℂ` is nonzero. -/
theorem span_e0_fin_two_ne_bot :
    Submodule.span ℂ {![(1 : ℂ), 0]} ≠ (⊥ : Submodule ℂ (Fin 2 → ℂ)) := by
  rw [ne_eq, Submodule.span_singleton_eq_bot]
  intro h
  simpa using congr_fun h 0

/-- The coordinate line `ℂ ∙ ![(1 : ℂ), 0]` in `Fin 2 → ℂ` is proper. -/
theorem span_e0_fin_two_ne_top :
    Submodule.span ℂ {![(1 : ℂ), 0]} ≠ (⊤ : Submodule ℂ (Fin 2 → ℂ)) := fun h ↦ by
  have hmem : ![(0 : ℂ), 1] ∈ Submodule.span ℂ {![(1 : ℂ), 0]} := h ▸ Submodule.mem_top
  rw [Submodule.mem_span_singleton] at hmem
  rcases hmem with ⟨c, hc⟩
  simpa using congr_fun hc 1

/-- The complex line `ℂ ∙ ![Complex.I, 1]` in `Fin 2 → ℂ` is not Galois-invariant over `ℝ`. -/
theorem not_isGaloisInvariantSubspace_span_fin_two :
    ¬ IsGaloisInvariantSubspace ℝ (Submodule.span ℂ {![Complex.I, (1 : ℂ)]}) := fun h ↦ by
  have hmem := h Complex.conjAe (Submodule.subset_span (Set.mem_singleton _))
  rw [Submodule.mem_span_singleton] at hmem
  rcases hmem with ⟨c, hc⟩
  have h0 := congr_fun hc 0
  have h1 := congr_fun hc 1
  simp only [Pi.smul_apply, smul_eq_mul, cons_val_zero, cons_val_one, galoisActVec_apply,
    Complex.conjAe_coe, map_one, Complex.conj_I, mul_one] at h0 h1
  rw [h1, one_mul] at h0
  have hre := congr_arg Complex.re (congr_arg (· * Complex.I) h0)
  simp at hre
  linarith

variable (k) in
/-- The *`k`-rational intersection subspace* `F_k ≤ (A → k)` of `F : Submodule K (A → K)`. -/
def rationalSubspace (F : Submodule K (A → K)) : Submodule k (A → k) :=
  (F.restrictScalars k).comap (scalarExtendVec k K A)

/-- Definitional characterization of `Matrix.rationalSubspace` as a preimage submodule. -/
theorem rationalSubspace_def (F : Submodule K (A → K)) :
    rationalSubspace k F = (F.restrictScalars k).comap (scalarExtendVec k K A) := rfl

/-- Membership in `Matrix.rationalSubspace k F` is membership of the scalar extension in `F`. -/
@[simp, grind =]
theorem mem_rationalSubspace_iff {F : Submodule K (A → K)} {w : A → k} :
    w ∈ rationalSubspace k F ↔ scalarExtendVec k K A w ∈ F := Iff.rfl

/-- The `k`-rational intersection subspace of `⊥ : Submodule K (A → K)` is `⊥`. -/
@[simp]
theorem rationalSubspace_bot :
    rationalSubspace k (⊥ : Submodule K (A → K)) = ⊥ := by
  ext w
  rw [mem_rationalSubspace_iff, Submodule.mem_bot, Submodule.mem_bot,
    ← map_zero (scalarExtendVec k K A)]
  exact scalarExtendVec_injective.eq_iff

/-- The `k`-rational intersection subspace of `⊤ : Submodule K (A → K)` is `⊤`. -/
@[simp]
theorem rationalSubspace_top :
    rationalSubspace k (⊤ : Submodule K (A → K)) = ⊤ := by
  ext w
  simp

/-- Every nonzero Galois-invariant subspace `F ≤ (A → K)` over a finite index type `A` contains the
scalar extension of a `k`-rational vector `w₀ ∈ rationalSubspace k F` with `w₀ a₀ = 1` at some
coordinate `a₀ : A`. -/
theorem exists_mem_rationalSubspace_apply_eq_one_of_ne_bot [Finite A] [IsGalois k K]
    {F : Submodule K (A → K)} (hF : IsGaloisInvariantSubspace k F) (hne : F ≠ ⊥) :
    ∃ (a₀ : A) (w₀ : A → k), w₀ ∈ rationalSubspace k F ∧ w₀ a₀ = 1 := by
  classical
  cases nonempty_fintype A
  let supp : (A → K) → Finset A := fun w ↦ Finset.univ.filter fun a ↦ w a ≠ 0
  obtain ⟨u₀, hu₀F, hu₀0⟩ := (Submodule.ne_bot_iff F).mp hne
  have hPex : ∃ n, ∃ u ∈ F, u ≠ 0 ∧ (supp u).card = n := ⟨(supp u₀).card, u₀, hu₀F, hu₀0, rfl⟩
  obtain ⟨u, huF, hu0, hucard⟩ := Nat.find_spec hPex
  have hsupp_ne : (supp u).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ hu0 <|
    funext fun a ↦ Decidable.byContradiction fun hua ↦
      Finset.notMem_empty a (hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ a, hua⟩)
  obtain ⟨a₀, ha₀⟩ := hsupp_ne
  have hua₀ : u a₀ ≠ 0 := (Finset.mem_filter.mp ha₀).2
  let v : A → K := (u a₀)⁻¹ • u
  have hvF : v ∈ F := F.smul_mem (u a₀)⁻¹ huF
  have hva₀ : v a₀ = 1 := inv_mul_cancel₀ hua₀
  have hvsupp : supp v = supp u := by ext a; simp [supp, v, inv_ne_zero hua₀]
  have hvfixed : ∀ σ : Gal(K/k), galoisActVec σ v = v := fun σ ↦ by
    let d : A → K := galoisActVec σ v - v
    have hdF : d ∈ F := F.sub_mem (hF σ hvF) hvF
    have hdsupp : supp d ⊂ supp v := Finset.ssubset_iff_subset_ne.mpr
      ⟨fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ a,
        fun hva ↦ (Finset.mem_filter.mp ha).2 (by simp [d, hva])⟩, fun h_eq ↦ by
        have ha₀v : a₀ ∈ supp d := h_eq ▸ hvsupp.symm ▸ ha₀
        exact (Finset.mem_filter.mp ha₀v).2 (by simp [d, hva₀])⟩
    have hdcard : (supp d).card < Nat.find hPex := hucard ▸ hvsupp ▸ Finset.card_lt_card hdsupp
    exact sub_eq_zero.mp (Decidable.byContradiction fun hd_ne ↦
      Nat.find_min hPex hdcard ⟨d, hdF, hd_ne, rfl⟩)
  obtain ⟨w₀, hw₀⟩ := forall_galoisActVec_eq_iff_mem_range_scalarExtendVec.mp hvfixed
  refine ⟨a₀, w₀, mem_rationalSubspace_iff.mpr (hw₀.symm ▸ hvF), (algebraMap k K).injective ?_⟩
  have hw₀a₀ := congr_fun hw₀ a₀
  rw [scalarExtendVec_apply] at hw₀a₀
  rw [hw₀a₀, hva₀, map_one]

/-- For a commutative ring `R`, submodule `M ≤ (A → R)`, coordinate `a₀ : A`, and `v₀ ∈ M` with
`v₀ a₀ = 1`, `M` is linearly equivalent to `R × (M ⊓ ker (proj a₀))`. -/
def decompCoordEquiv {R : Type*} [CommRing R] {M : Submodule R (A → R)} {a₀ : A} {v₀ : A → R}
    (hv₀ : v₀ ∈ M) (ha₀ : v₀ a₀ = 1) :
    (R × ↥(M ⊓ LinearMap.ker (LinearMap.proj (R := R) a₀))) ≃ₗ[R] ↥M where
  toFun p := ⟨p.1 • v₀ + p.2.1, M.add_mem (M.smul_mem p.1 hv₀) p.2.2.1⟩
  map_add' p q := by ext a; simp [add_smul, add_add_add_comm]
  map_smul' c p := by ext a; simp [mul_smul, smul_add]
  invFun x :=
    (x.1 a₀, ⟨x.1 - (x.1 a₀) • v₀, M.sub_mem x.2 (M.smul_mem (x.1 a₀) hv₀), by simp [ha₀]⟩)
  left_inv := fun ⟨_, ⟨u, _, hua₀⟩⟩ ↦ by
    have h0 : u a₀ = 0 := hua₀
    ext <;> simp [ha₀, h0]
  right_inv x := by ext a; simp

/-- Forward evaluation of `Matrix.decompCoordEquiv`. -/
@[simp, grind =]
theorem decompCoordEquiv_apply {R : Type*} [CommRing R]
    {M : Submodule R (A → R)} {a₀ : A} {v₀ : A → R} (hv₀ : v₀ ∈ M) (ha₀ : v₀ a₀ = 1)
    (p : R × ↥(M ⊓ LinearMap.ker (LinearMap.proj (R := R) a₀))) :
    (decompCoordEquiv hv₀ ha₀ p : A → R) = p.1 • v₀ + p.2.1 := rfl

/-- Inverse evaluation of `Matrix.decompCoordEquiv`. -/
@[simp, grind =]
theorem decompCoordEquiv_symm_apply {R : Type*} [CommRing R]
    {M : Submodule R (A → R)} {a₀ : A} {v₀ : A → R} (hv₀ : v₀ ∈ M) (ha₀ : v₀ a₀ = 1) (x : ↥M) :
    (decompCoordEquiv hv₀ ha₀).symm x =
      (x.1 a₀, ⟨x.1 - (x.1 a₀) • v₀, M.sub_mem x.2 (M.smul_mem (x.1 a₀) hv₀), by simp [ha₀]⟩) :=
  rfl

/-- Intersecting a Galois-invariant subspace with `ker (proj a₀)` preserves Galois invariance. -/
theorem IsGaloisInvariantSubspace.inf_ker_proj {F : Submodule K (A → K)}
    (hF : IsGaloisInvariantSubspace k F) (a₀ : A) :
    IsGaloisInvariantSubspace k (F ⊓ LinearMap.ker (LinearMap.proj (R := K) a₀)) := by
  intro σ v hv
  rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.proj_apply] at hv ⊢
  exact ⟨hF σ hv.1, by rw [galoisActVec_apply, hv.2, map_zero]⟩

/-- `Matrix.rationalSubspace` commutes with intersecting with `ker (proj a₀)`. -/
theorem rationalSubspace_inf_ker_proj (F : Submodule K (A → K)) (a₀ : A) :
    rationalSubspace k (F ⊓ LinearMap.ker (LinearMap.proj (R := K) a₀)) =
      rationalSubspace k F ⊓ LinearMap.ker (LinearMap.proj (R := k) a₀) := by
  ext w
  simp only [mem_rationalSubspace_iff, Submodule.mem_inf, LinearMap.mem_ker,
    LinearMap.proj_apply, scalarExtendVec_apply, map_eq_zero]

private lemma galoisSubspaceDescent_aux [Finite A] [IsGalois k K] :
    ∀ (d : ℕ) (F : Submodule K (A → K)), IsGaloisInvariantSubspace k F → Module.finrank K F = d →
      Submodule.span K (scalarExtendVec k K A '' (rationalSubspace k F : Set (A → k))) = F ∧
        ∃ (hfd : FiniteDimensional k (rationalSubspace k F)),
          have := hfd; Module.finrank k (rationalSubspace k F) = d := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro F hF hd
    by_cases hbot : F = ⊥
    · subst hbot
      exact ⟨by simp, ⟨inferInstance, by
        rw [← hd, rationalSubspace_bot, finrank_bot, finrank_bot]⟩⟩
    · obtain ⟨a₀, w₀, hw₀F, hw₀a₀⟩ := exists_mem_rationalSubspace_apply_eq_one_of_ne_bot hF hbot
      let v₀ : A → K := scalarExtendVec k K A w₀
      have hv₀a₀ : v₀ a₀ = 1 := by simp [v₀, hw₀a₀]
      let F' : Submodule K (A → K) := F ⊓ LinearMap.ker (LinearMap.proj (R := K) a₀)
      have hd' : d = 1 + Module.finrank K F' := by
        rw [← hd, ← (decompCoordEquiv (M := F) hw₀F hv₀a₀).finrank_eq, Module.finrank_prod,
          Module.finrank_self]
      obtain ⟨hspan', hfd', hfinrank'⟩ :=
        ih (Module.finrank K F') (by omega) F' (hF.inf_ker_proj a₀) rfl
      have hrat_eq := rationalSubspace_inf_ker_proj (k := k) F a₀
      refine ⟨le_antisymm (by rw [Submodule.span_le]; rintro _ ⟨w, hw, rfl⟩; exact hw)
        (fun x hxF ↦ ?_), ?_⟩
      · have hx' : x - (x a₀) • v₀ ∈ F' :=
          ⟨F.sub_mem hxF (F.smul_mem (x a₀) hw₀F), by simp [hv₀a₀]⟩
        rw [(add_sub_cancel ((x a₀) • v₀) x).symm]
        refine Submodule.add_mem _
          (Submodule.smul_mem _ (x a₀) (Submodule.subset_span ⟨w₀, hw₀F, rfl⟩)) ?_
        exact (hspan' ▸ Submodule.span_mono (R := K)
          (Set.image_mono (f := scalarExtendVec k K A) (hrat_eq ▸ inf_le_left))) hx'
      · have : FiniteDimensional k (rationalSubspace k F') := hfd'
        have : FiniteDimensional k
            ↥(rationalSubspace k F ⊓ LinearMap.ker (LinearMap.proj (R := k) a₀)) :=
          hrat_eq ▸ inferInstance
        let ek := decompCoordEquiv hw₀F hw₀a₀
        have hfd : FiniteDimensional k (rationalSubspace k F) := LinearEquiv.finiteDimensional ek
        exact ⟨hfd, by
          rw [← ek.finrank_eq, Module.finrank_prod, Module.finrank_self, ← hrat_eq,
            hfinrank', hd']⟩

/-- **Milne's Galois subspace descent (spanning)**: if `F ≤ (A → K)` is a Galois-invariant
`K`-subspace, then `F` is spanned over `K` by the image of its `k`-rational intersection
`rationalSubspace k F`. -/
theorem span_scalarExtendVec_rationalSubspace_eq [Finite A] [IsGalois k K]
    {F : Submodule K (A → K)} (hF : IsGaloisInvariantSubspace k F) :
    Submodule.span K (scalarExtendVec k K A '' (rationalSubspace k F : Set (A → k))) = F :=
  (galoisSubspaceDescent_aux (Module.finrank K F) F hF rfl).1

/-- If `F ≤ (A → K)` is a Galois-invariant `K`-subspace, then its `k`-rational intersection
`rationalSubspace k F ≤ (A → k)` is finite-dimensional over `k`. -/
theorem finiteDimensional_rationalSubspace [Finite A] [IsGalois k K]
    {F : Submodule K (A → K)} (hF : IsGaloisInvariantSubspace k F) :
    FiniteDimensional k (rationalSubspace k F) :=
  (galoisSubspaceDescent_aux (Module.finrank K F) F hF rfl).2.1

/-- **Milne's Galois subspace descent (dimension)**: if `F ≤ (A → K)` is a Galois-invariant
`K`-subspace, then `Module.finrank k (rationalSubspace k F) = Module.finrank K F`. -/
theorem finrank_rationalSubspace_eq [Finite A] [IsGalois k K]
    {F : Submodule K (A → K)} (hF : IsGaloisInvariantSubspace k F) :
    Module.finrank k (rationalSubspace k F) = Module.finrank K F :=
  (galoisSubspaceDescent_aux (Module.finrank K F) F hF rfl).2.2

end Matrix

end GaloisSubspaceDescent

section PrimitivePisotMatrices

open Polynomial

namespace Matrix

variable {m n A R S : Type*}

/-- A matrix `M : Matrix m n R` is *entrywise strictly positive* if `0 < M i j` for all `i, j`. -/
def IsStrictlyPositive [Zero R] [LT R] (M : Matrix m n R) : Prop := ∀ i j, 0 < M i j

/-- Unfolding characterization of `Matrix.IsStrictlyPositive`. -/
@[simp, grind =]
theorem isStrictlyPositive_iff [Zero R] [LT R] {M : Matrix m n R} :
    M.IsStrictlyPositive ↔ ∀ i j, 0 < M i j := Iff.rfl

/-- Matrix transposition preserves entrywise strict positivity. -/
theorem IsStrictlyPositive.transpose [Zero R] [LT R] {M : Matrix m n R}
    (hM : M.IsStrictlyPositive) : Mᵀ.IsStrictlyPositive := fun i j ↦ hM j i

/-- A square matrix `M : Matrix A A R` over a linearly ordered ring is primitive
(`Matrix.IsPrimitive`) if and only if `M` is entrywise nonnegative and some positive power `M ^ k`
(`0 < k`) is entrywise strictly positive (`Matrix.IsStrictlyPositive`). -/
theorem isPrimitive_iff_nonneg_and_exists_isStrictlyPositive [Ring R] [LinearOrder R]
    [Fintype A] [DecidableEq A] {M : Matrix A A R} :
    M.IsPrimitive ↔ (∀ i j, 0 ≤ M i j) ∧ ∃ k > 0, (M ^ k).IsStrictlyPositive := by
  simp [Matrix.isPrimitive_iff]

/-- Every entrywise strictly positive square matrix over a linearly ordered ring is primitive. -/
theorem IsStrictlyPositive.isPrimitive [Ring R] [LinearOrder R] [Fintype A] [DecidableEq A]
    {M : Matrix A A R} (hM : M.IsStrictlyPositive) : M.IsPrimitive :=
  ⟨fun i j ↦ (hM i j).le, 1, zero_lt_one, fun i j ↦ by simpa only [pow_one] using hM i j⟩

/-- Strictly monotone ring homomorphisms preserve and reflect `Matrix.IsPrimitive`. -/
theorem isPrimitive_map_iff [Ring R] [LinearOrder R] [Ring S] [LinearOrder S]
    [Fintype A] [DecidableEq A] {M : Matrix A A R} (f : R →+* S) (hf : StrictMono f) :
    (M.map f).IsPrimitive ↔ M.IsPrimitive := by
  have h0_le : ∀ x : R, 0 ≤ f x ↔ 0 ≤ x := fun x ↦ by rw [← map_zero f, hf.le_iff_le]
  have h0_lt : ∀ x : R, 0 < f x ↔ 0 < x := fun x ↦ by rw [← map_zero f, hf.lt_iff_lt]
  have hpow : ∀ k : ℕ, (M.map f) ^ k = (M ^ k).map f := fun k ↦ by
    simpa [RingHom.mapMatrix_apply] using (map_pow f.mapMatrix M k).symm
  simp only [Matrix.isPrimitive_iff, Matrix.map_apply, h0_le, hpow, h0_lt]

/-- Casting an integer matrix `M : Matrix A A ℤ` to any strictly ordered ring `R` preserves and
reflects `Matrix.IsPrimitive`. -/
@[simp]
theorem isPrimitive_map_intCast_iff [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    [Fintype A] [DecidableEq A] {M : Matrix A A ℤ} :
    (M.map (Int.cast : ℤ → R)).IsPrimitive ↔ M.IsPrimitive :=
  isPrimitive_map_iff (Int.castRingHom R) Int.cast_strictMono

/-- For a natural-number matrix `M : Matrix A A ℕ` and any strictly ordered ring `R`, the cast
matrix `M.map (Nat.cast : ℕ → R)` is primitive (`Matrix.IsPrimitive`) if and only if some positive
power `M ^ k` (`0 < k`) is entrywise strictly positive (`Matrix.IsStrictlyPositive`). -/
@[simp]
theorem isPrimitive_map_natCast_iff_exists_isStrictlyPositive [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R]
    [Fintype A] [DecidableEq A] {M : Matrix A A ℕ} :
    (M.map (Nat.cast : ℕ → R)).IsPrimitive ↔ ∃ k > 0, (M ^ k).IsStrictlyPositive := by
  have hpow : ∀ k : ℕ, (M.map (Nat.cast : ℕ → R)) ^ k = (M ^ k).map (Nat.cast : ℕ → R) :=
    fun k ↦ by
      simpa [RingHom.mapMatrix_apply] using (map_pow (Nat.castRingHom R).mapMatrix M k).symm
  simp only [Matrix.isPrimitive_iff, Matrix.map_apply, Nat.cast_nonneg, implies_true, true_and,
    hpow, Nat.cast_pos, isStrictlyPositive_iff]

/-- For `M : Matrix A A ℕ`, primitivity of `M.map (Nat.cast : ℕ → ℝ)` is equivalent to primitivity
of `M.map (Nat.cast : ℕ → ℤ)`. -/
theorem isPrimitive_map_natCast_real_iff_int [Fintype A] [DecidableEq A] {M : Matrix A A ℕ} :
    (M.map (Nat.cast : ℕ → ℝ)).IsPrimitive ↔ (M.map (Nat.cast : ℕ → ℤ)).IsPrimitive := by
  rw [isPrimitive_map_natCast_iff_exists_isStrictlyPositive,
    isPrimitive_map_natCast_iff_exists_isStrictlyPositive]

/-- The `2 × 2` integer Fibonacci matrix `Matrix.of ![![1, 1], ![1, 0]]`. -/
def fibonacciMatrix : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 1], ![1, 0]]

/-- Definitional expansion of `Matrix.fibonacciMatrix`. -/
theorem fibonacciMatrix_def : fibonacciMatrix = Matrix.of ![![1, 1], ![1, 0]] := rfl

/-- The `(0, 0)` entry of `Matrix.fibonacciMatrix` is `1`. -/
@[simp] theorem fibonacciMatrix_zero_zero : fibonacciMatrix 0 0 = 1 := rfl

/-- The `(0, 1)` entry of `Matrix.fibonacciMatrix` is `1`. -/
@[simp] theorem fibonacciMatrix_zero_one : fibonacciMatrix 0 1 = 1 := rfl

/-- The `(1, 0)` entry of `Matrix.fibonacciMatrix` is `1`. -/
@[simp] theorem fibonacciMatrix_one_zero : fibonacciMatrix 1 0 = 1 := rfl

/-- The `(1, 1)` entry of `Matrix.fibonacciMatrix` is `0`. -/
@[simp] theorem fibonacciMatrix_one_one : fibonacciMatrix 1 1 = 0 := rfl

/-- `Matrix.fibonacciMatrix` is symmetric. -/
@[simp]
theorem transpose_fibonacciMatrix : fibonacciMatrixᵀ = fibonacciMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The trace of `Matrix.fibonacciMatrix` is `1`. -/
@[simp]
theorem trace_fibonacciMatrix : fibonacciMatrix.trace = 1 := by decide

/-- The determinant of `Matrix.fibonacciMatrix` is `-1`. -/
@[simp]
theorem det_fibonacciMatrix : fibonacciMatrix.det = -1 := by decide

/-- The characteristic polynomial of `Matrix.fibonacciMatrix` is `X ^ 2 - X - 1`. -/
@[simp]
theorem charpoly_fibonacciMatrix : fibonacciMatrix.charpoly = X ^ 2 - X - 1 := by
  rw [charpoly_fin_two, trace_fibonacciMatrix, det_fibonacciMatrix]
  simp
  ring

/-- The square of `Matrix.fibonacciMatrix` is entrywise strictly positive. -/
theorem isStrictlyPositive_fibonacciMatrix_sq : (fibonacciMatrix ^ 2).IsStrictlyPositive := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

/-- The integer Fibonacci matrix `Matrix.fibonacciMatrix` is primitive (`Matrix.IsPrimitive`). -/
@[simp]
theorem isPrimitive_fibonacciMatrix : fibonacciMatrix.IsPrimitive :=
  ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> decide, 2, by decide,
    isStrictlyPositive_fibonacciMatrix_sq⟩

/-- The Fibonacci matrix `Matrix.fibonacciMatrix` is not itself entrywise strictly positive. -/
theorem not_isStrictlyPositive_fibonacciMatrix : ¬ fibonacciMatrix.IsStrictlyPositive :=
  fun h ↦ lt_irrefl 0 (h 1 1)

/-- The `2 × 2` zero matrix over `ℤ` is not entrywise strictly positive. -/
theorem not_isStrictlyPositive_zero_fin_two :
    ¬ (0 : Matrix (Fin 2) (Fin 2) ℤ).IsStrictlyPositive :=
  fun h ↦ lt_irrefl 0 (h 0 0)

/-- The `2 × 2` identity matrix over `ℤ` is not primitive (`¬ IsPrimitive 1`). -/
theorem not_isPrimitive_one_fin_two_int : ¬ (1 : Matrix (Fin 2) (Fin 2) ℤ).IsPrimitive := by
  rintro ⟨_, k, _, hk⟩
  rw [one_pow] at hk
  exact lt_irrefl 0 (hk 0 1)

section PisotMatrix

variable [Fintype A] [DecidableEq A]

/-- A real number `β : ℝ` is a *Pisot eigenvalue* of `M : Matrix A A ℤ` if `1 < β`, `β` has
algebraic multiplicity `1` as a root of the real characteristic polynomial of `M`, and every other
complex root `z ≠ (β : ℂ)` of the characteristic polynomial of `M` satisfies `‖z‖ < 1`. -/
def IsPisotEigenvalue (M : Matrix A A ℤ) (β : ℝ) : Prop :=
  1 < β ∧ (M.map (Int.cast : ℤ → ℝ)).charpoly.rootMultiplicity β = 1 ∧
    ∀ z ∈ (M.map (Int.cast : ℤ → ℂ)).charpoly.roots, z ≠ (β : ℂ) → ‖z‖ < 1

/-- Unfolding characterization of `Matrix.IsPisotEigenvalue`. -/
@[simp, grind =]
theorem isPisotEigenvalue_iff {M : Matrix A A ℤ} {β : ℝ} :
    M.IsPisotEigenvalue β ↔
      1 < β ∧ (M.map (Int.cast : ℤ → ℝ)).charpoly.rootMultiplicity β = 1 ∧
        ∀ z ∈ (M.map (Int.cast : ℤ → ℂ)).charpoly.roots, z ≠ (β : ℂ) → ‖z‖ < 1 :=
  Iff.rfl

/-- A square integer matrix `M : Matrix A A ℤ` is a *Pisot matrix* if it admits a Pisot eigenvalue
`β > 1`. -/
def IsPisotMatrix (M : Matrix A A ℤ) : Prop := ∃ β : ℝ, M.IsPisotEigenvalue β

/-- Unfolding characterization of `Matrix.IsPisotMatrix`. -/
@[simp, grind =]
theorem isPisotMatrix_iff {M : Matrix A A ℤ} :
    M.IsPisotMatrix ↔ ∃ β : ℝ, M.IsPisotEigenvalue β :=
  Iff.rfl

private lemma charpoly_map_intCast (R : Type*) [CommRing R] (M : Matrix A A ℤ) :
    (M.map (Int.cast : ℤ → R)).charpoly = M.charpoly.map (algebraMap ℤ R) := by
  simpa using M.charpoly_map (algebraMap ℤ R)

private lemma IsPisotEigenvalue.isRoot_charpoly {M : Matrix A A ℤ} {β : ℝ}
    (h : M.IsPisotEigenvalue β) : IsRoot (M.map (Int.cast : ℤ → ℝ)).charpoly β :=
  (rootMultiplicity_pos (M.map (Int.cast : ℤ → ℝ)).charpoly_monic.ne_zero).mp
    (h.2.1 ▸ zero_lt_one)

/-- The Pisot eigenvalue of a Pisot matrix is unique. -/
theorem IsPisotEigenvalue.unique {M : Matrix A A ℤ} {β₁ β₂ : ℝ} (h₁ : M.IsPisotEigenvalue β₁)
    (h₂ : M.IsPisotEigenvalue β₂) : β₁ = β₂ := by
  by_contra hne
  have hroot₂ := h₂.isRoot_charpoly
  rw [charpoly_map_intCast, IsRoot.def, eval_map_algebraMap] at hroot₂
  have hroot₂_C : (β₂ : ℂ) ∈ (M.map (Int.cast : ℤ → ℂ)).charpoly.roots := by
    rw [mem_roots (M.map (Int.cast : ℤ → ℂ)).charpoly_monic.ne_zero, charpoly_map_intCast,
      IsRoot.def, eval_map_algebraMap]
    simpa [hroot₂] using aeval_algebraMap_apply ℂ β₂ M.charpoly
  have hlt : ‖(β₂ : ℂ)‖ < 1 := h₁.2.2 (β₂ : ℂ) hroot₂_C (by exact_mod_cast Ne.symm hne)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans h₂.1)] at hlt
  exact (h₂.1.trans hlt).false

/-- Every real root of the characteristic polynomial of `M : Matrix A A ℤ` is integral over `ℤ`. -/
theorem isIntegral_of_isRoot_charpoly_map_intCast {M : Matrix A A ℤ} {β : ℝ}
    (hroot : IsRoot (M.map (Int.cast : ℤ → ℝ)).charpoly β) : IsIntegral ℤ β := by
  rw [charpoly_map_intCast, IsRoot.def, eval_map_algebraMap] at hroot
  exact ⟨M.charpoly, M.charpoly_monic, hroot⟩

/-- For any real root `β` of the characteristic polynomial of `M : Matrix A A ℤ`, `minpoly ℤ β`
divides `M.charpoly`. -/
theorem minpoly_dvd_charpoly_of_isRoot {M : Matrix A A ℤ} {β : ℝ}
    (hroot : IsRoot (M.map (Int.cast : ℤ → ℝ)).charpoly β) : minpoly ℤ β ∣ M.charpoly := by
  refine minpoly.isIntegrallyClosed_dvd (isIntegral_of_isRoot_charpoly_map_intCast hroot) ?_
  rwa [charpoly_map_intCast, IsRoot.def, eval_map_algebraMap] at hroot

/-- **Pisot eigenvalue integrality**: if `M : Matrix A A ℤ` has Pisot eigenvalue `β`, then `β` is a
Pisot number (`TauCeti.IsPisot β`). -/
theorem IsPisotEigenvalue.isPisot {M : Matrix A A ℤ} {β : ℝ}
    (h : M.IsPisotEigenvalue β) : TauCeti.IsPisot β := by
  have hroot := h.isRoot_charpoly
  have hint := isIntegral_of_isRoot_charpoly_map_intCast hroot
  refine TauCeti.isPisot_iff_rootSet_minpoly_rat.mpr ⟨h.1, hint, fun γ hγ hne ↦ h.2.2 γ ?_ hne⟩
  rw [hint.rootSet_minpoly_rat_eq, Monic.mem_rootSet (minpoly.monic hint)] at hγ
  rw [charpoly_map_intCast, mem_roots (M.charpoly_monic.map (algebraMap ℤ ℂ)).ne_zero,
    IsRoot.def, eval_map_algebraMap]
  exact aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly_dvd_charpoly_of_isRoot hroot) hγ

/-- Every Pisot eigenvalue of an integer matrix `M : Matrix A A ℤ` is a Perron number. -/
theorem IsPisotEigenvalue.isPerron {M : Matrix A A ℤ} {β : ℝ}
    (h : M.IsPisotEigenvalue β) : β.IsPerron :=
  h.isPisot.isPerron

/-- The integer Fibonacci matrix `Matrix.fibonacciMatrix` has Pisot eigenvalue `Real.goldenRatio`
(`(1 + Real.sqrt 5) / 2`), simultaneously witnessing `Matrix.IsPrimitive` and
`Matrix.IsPisotEigenvalue`. -/
theorem isPisotEigenvalue_fibonacciMatrix :
    fibonacciMatrix.IsPisotEigenvalue Real.goldenRatio := by
  have hfac_R : (X ^ 2 - X - 1 : ℝ[X]) = (X - C Real.goldenRatio) * (X - C Real.goldenConj) := by
    calc (X ^ 2 - X - 1 : ℝ[X])
        = X ^ 2 - C (Real.goldenRatio + Real.goldenConj) * X +
            C (Real.goldenRatio * Real.goldenConj) := by
          rw [Real.goldenRatio_add_goldenConj, Real.goldenRatio_mul_goldenConj]
          simp
          ring
      _ = (X - C Real.goldenRatio) * (X - C Real.goldenConj) := by
          simp only [map_add, map_mul]
          ring
  have hfac_C :
      (X ^ 2 - X - 1 : ℂ[X]) =
        (X - C (Real.goldenRatio : ℂ)) * (X - C (Real.goldenConj : ℂ)) := by
    calc (X ^ 2 - X - 1 : ℂ[X])
        = X ^ 2 - C ((Real.goldenRatio + Real.goldenConj : ℝ) : ℂ) * X +
            C ((Real.goldenRatio * Real.goldenConj : ℝ) : ℂ) := by
          rw [Real.goldenRatio_add_goldenConj, Real.goldenRatio_mul_goldenConj]
          simp
          ring
      _ = (X - C (Real.goldenRatio : ℂ)) * (X - C (Real.goldenConj : ℂ)) := by
          simp only [Complex.ofReal_add, Complex.ofReal_mul, map_add, map_mul]
          ring
  refine ⟨Real.one_lt_goldenRatio, ?_, fun z hz hne ↦ ?_⟩
  · have hmap :
        (fibonacciMatrix.map (Int.cast : ℤ → ℝ)).charpoly =
          (X - C Real.goldenRatio) * (X - C Real.goldenConj) := by
      rw [charpoly_map_intCast, charpoly_fibonacciMatrix, ← hfac_R]
      simp
    have hnot : ¬ IsRoot (X - C Real.goldenConj) Real.goldenRatio := by
      rw [IsRoot.def, eval_sub, eval_X, eval_C]
      linarith [Real.one_lt_goldenRatio, Real.goldenConj_neg]
    rw [hmap, rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
      rootMultiplicity_X_sub_C_self, rootMultiplicity_eq_zero hnot]
  · have hmap :
        (fibonacciMatrix.map (Int.cast : ℤ → ℂ)).charpoly =
          (X - C (Real.goldenRatio : ℂ)) * (X - C (Real.goldenConj : ℂ)) := by
      rw [charpoly_map_intCast, charpoly_fibonacciMatrix, ← hfac_C]
      simp
    rw [hmap, roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)), roots_X_sub_C,
      roots_X_sub_C, Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact (hne rfl).elim
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact ⟨Real.neg_one_lt_goldenConj, Real.goldenConj_neg.trans zero_lt_one⟩

/-- The integer Fibonacci matrix `Matrix.fibonacciMatrix` is a primitive Pisot matrix. -/
theorem isPisotMatrix_fibonacciMatrix : fibonacciMatrix.IsPisotMatrix :=
  ⟨Real.goldenRatio, isPisotEigenvalue_fibonacciMatrix⟩

/-- The `2 × 2` identity matrix `1 : Matrix (Fin 2) (Fin 2) ℤ` is not a Pisot matrix. -/
theorem not_isPisotMatrix_one_fin_two : ¬ (1 : Matrix (Fin 2) (Fin 2) ℤ).IsPisotMatrix := by
  rintro ⟨β, hβ1, hmult, _⟩
  let I₂ := ((1 : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ))
  have h1 : I₂ = 1 := by
    ext i j
    simp [I₂]
  have h0 : I₂.charpoly.rootMultiplicity β = 0 := rootMultiplicity_eq_zero <| by
    rw [h1, charpoly_one, Fintype.card_fin, IsRoot.def, eval_pow, eval_sub, eval_X, eval_one]
    exact pow_ne_zero 2 (sub_ne_zero.mpr hβ1.ne')
  exact absurd (h0.symm.trans hmult) zero_ne_one

/-- The real number `2` is not a Pisot eigenvalue of `1 : Matrix (Fin 2) (Fin 2) ℤ`. -/
theorem not_isPisotEigenvalue_one_fin_two :
    ¬ (1 : Matrix (Fin 2) (Fin 2) ℤ).IsPisotEigenvalue 2 :=
  fun h ↦ not_isPisotMatrix_one_fin_two ⟨2, h⟩

end PisotMatrix

end Matrix

end PrimitivePisotMatrices
