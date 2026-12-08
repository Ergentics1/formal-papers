module

public import PaperLib.Algebra.LieSuperalgebra.Conformal

/-!
# Conformal Linear Maps and Conformal Derivations

This module develops conformal linear maps `Chom(M, N)` and conformal endomorphisms
`Cend(R) = Chom(R, R)` over a characteristic-zero field `K`, the formal evaluation `f_λ(x)`, the
modes `[f_{(m)} g]` of the general linear `λ`-bracket on `Cend(R)`, left and right composition
with conformal automorphisms, the graded `K[X]`-submodule of conformal derivations `CDer(R)`,
homogeneous degree-`θ` sets of generalized conformal derivations `GDer(R)`, conformal
quasiderivations `QDer(R)`, conformal centroids `C(R)`, conformal quasicentroids `QC(R)`, and
central conformal derivations `ZDer(R)`, and the adjoint representation `ad : R →ₗ[K[X]] Cend(R)`.

## Main declarations

- `LieConformalSuperalgebra.ConformalLinearMap`: conformal linear maps `Chom(M, N)` equipped with
  their `ZMod 2`-grading `chomGrading`, `K[X]`-module structure, and formal evaluation `evalLambda`.
- `LieConformalSuperalgebra.ConformalLinearMap.gcBracketMode`: the `m`-th mode `[f_{(m)} g]` of
  the general linear `λ`-bracket on `Cend(R)`.
- `LieConformalSuperalgebra.cderSubmodule`: the graded `K[X]`-submodule `CDer(R)` of conformal
  derivations in `Cend(R)`.
- `LieConformalSuperalgebra.gderAt`, `qderAt`, `centroidAt`, `quasicentroidAt`, `zderAt`:
  homogeneous degree-`θ` sets of generalized conformal derivations, conformal quasiderivations,
  conformal centroids, conformal quasicentroids, and central conformal derivations in `Cend(R)`.
- `LieConformalSuperalgebra.adHom`, `LieConformalSuperalgebra.ker_adHom`: the `K[X]`-linear
  adjoint representation `ad : R →ₗ[K[X]] Cend(R)` and equality `ker ad = center ℛ`.
-/

@[expose] public section

namespace LieConformalSuperalgebra

open Superalgebra
open LieSuperalgebra (LieConformalSuperalgebra)
open LieSuperalgebra.LieConformalSuperalgebra
open scoped Polynomial

/-! ### Conformal linear maps `Chom(M, N)` -/

/-- A conformal linear map `f = {f_{(n)}}_{n ≥ 0} ∈ Chom(M, N)` between `ZMod 2`-graded
`K[X]`-modules with even translation operators. -/
structure ConformalLinearMap (K : Type*) {M N : Type*} [Field K] [CharZero K]
    [AddCommGroup M] [Module K M] [Module K[X] M] [IsScalarTower K K[X] M]
    [AddCommGroup N] [Module K N] [Module K[X] N] [IsScalarTower K K[X] N]
    (ℳ : ZMod 2 → Submodule K M) (𝒩 : ZMod 2 → Submodule K N) where
  /-- The `n`-th mode `f_{(n)} : M →ₗ[K] N`. -/
  nMap : ℕ → M →ₗ[K] N
  /-- Local finiteness: `f_{(n)}(x) = 0` for sufficiently large `n`. -/
  nMap_eventually_zero : ∀ x : M, ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n → nMap n x = 0
  /-- Commutation with the translation operator `∂ = X • ·`:
  `∂_N f_{(n)} - f_{(n)} ∂_M = -n f_{(n-1)}`. -/
  partial_comm :
    ∀ (n : ℕ) (x : M),
      (Polynomial.X : K[X]) • nMap n x - nMap n ((Polynomial.X : K[X]) • x) =
        if n = 0 then 0 else -((n : K) • nMap (n - 1) x)

section ChomModule

variable {K M N : Type*} [Field K] [CharZero K]
variable [AddCommGroup M] [Module K M] [Module K[X] M] [IsScalarTower K K[X] M]
variable [AddCommGroup N] [Module K N] [Module K[X] N] [IsScalarTower K K[X] N]
variable {ℳ : ZMod 2 → Submodule K M} {𝒩 : ZMod 2 → Submodule K N}

@[ext]
theorem ConformalLinearMap.ext {f g : ConformalLinearMap K ℳ 𝒩}
    (h : ∀ (n : ℕ) (x : M), f.nMap n x = g.nMap n x) : f = g := by
  cases f
  cases g
  congr 1
  ext n x
  exact h n x

instance : Zero (ConformalLinearMap K ℳ 𝒩) where
  zero :=
    { nMap := fun _ ↦ 0
      nMap_eventually_zero := fun _ ↦ ⟨0, fun _ _ ↦ rfl⟩
      partial_comm := fun n _ ↦ by split_ifs <;> simp }

instance : Add (ConformalLinearMap K ℳ 𝒩) where
  add f g :=
    { nMap := fun n ↦ f.nMap n + g.nMap n
      nMap_eventually_zero := fun x ↦ by
        obtain ⟨N1, h1⟩ := f.nMap_eventually_zero x
        obtain ⟨N2, h2⟩ := g.nMap_eventually_zero x
        refine ⟨max N1 N2, fun n hn ↦ ?_⟩
        simp [h1 n (le_of_max_le_left hn), h2 n (le_of_max_le_right hn)]
      partial_comm := fun n x ↦ by
        simp only [LinearMap.add_apply, smul_add]
        have h1 := f.partial_comm n x
        have h2 := g.partial_comm n x
        split_ifs at h1 h2 ⊢
        · rw [← sub_add_sub_comm, h1, h2, add_zero]
        · rw [← sub_add_sub_comm, h1, h2]
          abel }

instance : Neg (ConformalLinearMap K ℳ 𝒩) where
  neg f :=
    { nMap := fun n ↦ -f.nMap n
      nMap_eventually_zero := fun x ↦ by
        obtain ⟨N0, h0⟩ := f.nMap_eventually_zero x
        exact ⟨N0, fun n hn ↦ by simp [h0 n hn]⟩
      partial_comm := fun n x ↦ by
        simp only [LinearMap.neg_apply, smul_neg]
        have h1 := f.partial_comm n x
        calc -(Polynomial.X • f.nMap n x) - -f.nMap n (Polynomial.X • x)
            = -(Polynomial.X • f.nMap n x - f.nMap n (Polynomial.X • x)) := by abel
          _ = _ := by
            rw [h1]
            split_ifs <;> simp only [neg_zero, neg_neg] }

instance : Sub (ConformalLinearMap K ℳ 𝒩) where
  sub f g :=
    { nMap := fun n ↦ f.nMap n - g.nMap n
      nMap_eventually_zero := fun x ↦ by
        obtain ⟨N1, h1⟩ := f.nMap_eventually_zero x
        obtain ⟨N2, h2⟩ := g.nMap_eventually_zero x
        refine ⟨max N1 N2, fun n hn ↦ ?_⟩
        simp [h1 n (le_of_max_le_left hn), h2 n (le_of_max_le_right hn)]
      partial_comm := fun n x ↦ by
        simp only [LinearMap.sub_apply, smul_sub]
        have h1 := f.partial_comm n x
        have h2 := g.partial_comm n x
        split_ifs at h1 h2 ⊢
        · rw [sub_sub_sub_comm, h1, h2, sub_zero]
        · rw [sub_sub_sub_comm, h1, h2]
          abel }

instance : SMul ℕ (ConformalLinearMap K ℳ 𝒩) where
  smul k f :=
    { nMap := fun n ↦ k • f.nMap n
      nMap_eventually_zero := fun x ↦ by
        obtain ⟨N0, h0⟩ := f.nMap_eventually_zero x
        exact ⟨N0, fun n hn ↦ by simp [h0 n hn]⟩
      partial_comm := fun n x ↦ by
        simp only [LinearMap.smul_apply, smul_comm (Polynomial.X : K[X]) k, ← smul_sub]
        rw [f.partial_comm n x]
        split_ifs <;> simp [smul_neg, smul_comm k] }

instance : SMul ℤ (ConformalLinearMap K ℳ 𝒩) where
  smul k f :=
    { nMap := fun n ↦ k • f.nMap n
      nMap_eventually_zero := fun x ↦ by
        obtain ⟨N0, h0⟩ := f.nMap_eventually_zero x
        exact ⟨N0, fun n hn ↦ by simp [h0 n hn]⟩
      partial_comm := fun n x ↦ by
        simp only [LinearMap.smul_apply, smul_comm (Polynomial.X : K[X]) k, ← smul_sub]
        rw [f.partial_comm n x]
        split_ifs <;> simp [smul_neg, smul_comm k] }

instance : SMul K (ConformalLinearMap K ℳ 𝒩) where
  smul c f :=
    { nMap := fun n ↦ c • f.nMap n
      nMap_eventually_zero := fun x ↦ by
        obtain ⟨N0, h0⟩ := f.nMap_eventually_zero x
        exact ⟨N0, fun n hn ↦ by simp [h0 n hn]⟩
      partial_comm := fun n x ↦ by
        simp only [LinearMap.smul_apply, smul_comm (Polynomial.X : K[X]) c, ← smul_sub]
        rw [f.partial_comm n x]
        split_ifs <;> simp [smul_neg, smul_comm c] }

@[simp, grind =]
theorem ConformalLinearMap.zero_nMap (n : ℕ) (x : M) :
    (0 : ConformalLinearMap K ℳ 𝒩).nMap n x = 0 := rfl

@[simp, grind =]
theorem ConformalLinearMap.add_nMap (f g : ConformalLinearMap K ℳ 𝒩) (n : ℕ) (x : M) :
    (f + g).nMap n x = f.nMap n x + g.nMap n x := rfl

@[simp, grind =]
theorem ConformalLinearMap.neg_nMap (f : ConformalLinearMap K ℳ 𝒩) (n : ℕ) (x : M) :
    (-f).nMap n x = -f.nMap n x := rfl

@[simp, grind =]
theorem ConformalLinearMap.sub_nMap (f g : ConformalLinearMap K ℳ 𝒩) (n : ℕ) (x : M) :
    (f - g).nMap n x = f.nMap n x - g.nMap n x := rfl

@[simp, grind =]
theorem ConformalLinearMap.smul_nMap (c : K) (f : ConformalLinearMap K ℳ 𝒩) (n : ℕ) (x : M) :
    (c • f).nMap n x = c • f.nMap n x := rfl

instance : AddCommGroup (ConformalLinearMap K ℳ 𝒩) :=
  Function.Injective.addCommGroup ConformalLinearMap.nMap
    (fun _ _ h ↦ ConformalLinearMap.ext fun n x ↦ DFunLike.congr_fun (congrFun h n) x)
    (by ext n x; rfl) (fun _ _ ↦ by ext n x; rfl) (fun _ ↦ by ext n x; rfl)
    (fun _ _ ↦ by ext n x; rfl) (fun _ _ ↦ by ext n x; rfl) (fun _ _ ↦ by ext n x; rfl)

instance : Module K (ConformalLinearMap K ℳ 𝒩) :=
  Function.Injective.module K
    { toFun := ConformalLinearMap.nMap
      map_zero' := by ext n x; rfl
      map_add' := fun _ _ ↦ by ext n x; rfl }
    (fun _ _ h ↦ ConformalLinearMap.ext fun n x ↦ DFunLike.congr_fun (congrFun h n) x)
    (fun _ _ ↦ by ext n x; rfl)

/-- The `K`-linear translation endomorphism `∂ : Chom(M, N) →ₗ[K] Chom(M, N)` defined by
`(∂ f)_{(n)} = -n f_{(n-1)}`. -/
def ConformalLinearMap.partialEndo :
    ConformalLinearMap K ℳ 𝒩 →ₗ[K] ConformalLinearMap K ℳ 𝒩 where
  toFun f :=
    { nMap := fun n ↦ if n = 0 then 0 else -((n : K) • f.nMap (n - 1))
      nMap_eventually_zero := fun x ↦ by
        obtain ⟨N0, h0⟩ := f.nMap_eventually_zero x
        refine ⟨N0 + 1, fun n hn ↦ ?_⟩
        split_ifs with hn0
        · rfl
        · simp [h0 (n - 1) (by omega)]
      partial_comm := fun n x ↦ by
        cases n with
        | zero => simp
        | succ m =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel, LinearMap.neg_apply, LinearMap.smul_apply]
          rw [smul_neg, smul_comm (Polynomial.X : K[X]) ((m + 1 : ℕ) : K)]
          have heq : -(((m + 1 : ℕ) : K) • ((Polynomial.X : K[X]) • f.nMap m x)) -
              -(((m + 1 : ℕ) : K) • f.nMap m ((Polynomial.X : K[X]) • x)) =
            -(((m + 1 : ℕ) : K) •
              ((Polynomial.X : K[X]) • f.nMap m x - f.nMap m ((Polynomial.X : K[X]) • x))) := by
            rw [smul_sub]
            abel
          rw [heq, f.partial_comm m x]
          split_ifs with hm
          · simp [hm]
          · simp [neg_neg] }
  map_add' f g := ConformalLinearMap.ext fun n x ↦ by
    change (if n = 0 then (0 : M →ₗ[K] N) else -((n : K) • (f + g).nMap (n - 1))) x =
      (if n = 0 then (0 : M →ₗ[K] N) else -((n : K) • f.nMap (n - 1))) x +
        (if n = 0 then (0 : M →ₗ[K] N) else -((n : K) • g.nMap (n - 1))) x
    split_ifs
    · simp
    · simp only [LinearMap.neg_apply, LinearMap.smul_apply, add_nMap, smul_add]
      abel
  map_smul' c f := ConformalLinearMap.ext fun n x ↦ by
    change (if n = 0 then (0 : M →ₗ[K] N) else -((n : K) • (c • f).nMap (n - 1))) x =
      (c • (if n = 0 then (0 : M →ₗ[K] N) else -((n : K) • f.nMap (n - 1)))) x
    split_ifs <;> simp [smul_neg, smul_comm c]

noncomputable instance : Module K[X] (ConformalLinearMap K ℳ 𝒩) :=
  Module.compHom (ConformalLinearMap K ℳ 𝒩)
    (Polynomial.aeval (R := K) (ConformalLinearMap.partialEndo (ℳ := ℳ) (𝒩 := 𝒩))).toRingHom

noncomputable instance : IsScalarTower K K[X] (ConformalLinearMap K ℳ 𝒩) where
  smul_assoc c p f := by
    have h1 : (c • p) • f =
        (Polynomial.aeval (R := K)
          (ConformalLinearMap.partialEndo (ℳ := ℳ) (𝒩 := 𝒩))) (c • p) f := rfl
    have h2 : p • f =
        (Polynomial.aeval (R := K)
          (ConformalLinearMap.partialEndo (ℳ := ℳ) (𝒩 := 𝒩))) p f := rfl
    rw [h1, h2, map_smul, LinearMap.smul_apply]

/-- Action of `X ∈ K[X]` on `f ∈ Chom(M, N)`: `(X • f)_{(n)}(x) = -n f_{(n-1)}(x)`. -/
@[simp, grind =]
theorem ConformalLinearMap.partial_nMap (f : ConformalLinearMap K ℳ 𝒩) (n : ℕ) (x : M) :
    ((Polynomial.X : K[X]) • f).nMap n x =
      if n = 0 then 0 else -((n : K) • f.nMap (n - 1) x) := by
  have h : (Polynomial.X : K[X]) • f =
      ConformalLinearMap.partialEndo (ℳ := ℳ) (𝒩 := 𝒩) f := by
    have h1 : (Polynomial.X : K[X]) • f =
        (Polynomial.aeval (R := K)
          (ConformalLinearMap.partialEndo (ℳ := ℳ) (𝒩 := 𝒩))) Polynomial.X f := rfl
    rw [h1, Polynomial.aeval_X]
  rw [h]
  change (if n = 0 then (0 : M →ₗ[K] N) else -((n : K) • f.nMap (n - 1))) x = _
  split_ifs <;> rfl

/-- Formal evaluation `f_λ(x) = ∑ n, (n!)⁻¹ • f_{(n)}(x) λⁿ` of a conformal linear map. -/
noncomputable def ConformalLinearMap.evalLambda (f : ConformalLinearMap K ℳ 𝒩) (x : M) :
    ConfPoly N :=
  Finsupp.onFinset
    (Finset.range (Classical.choose (f.nMap_eventually_zero x)))
    (fun n ↦ (n.factorial : K)⁻¹ • f.nMap n x)
    (fun n hn ↦ by
      simp only [Finset.mem_range]
      by_contra! hle
      have h0 := Classical.choose_spec (f.nMap_eventually_zero x) n hle
      exact hn (by simp [h0]))

/-- Degree-`n` coefficient of `f.evalLambda x`. -/
@[simp, grind =]
theorem ConformalLinearMap.evalLambda_apply (f : ConformalLinearMap K ℳ 𝒩) (x : M) (n : ℕ) :
    f.evalLambda x n = (n.factorial : K)⁻¹ • f.nMap n x :=
  Finsupp.onFinset_apply

@[simp, grind =]
theorem ConformalLinearMap.evalLambda_zero (x : M) :
    (0 : ConformalLinearMap K ℳ 𝒩).evalLambda x = 0 := by
  ext n
  simp

@[simp, grind =]
theorem ConformalLinearMap.evalLambda_add (f g : ConformalLinearMap K ℳ 𝒩) (x : M) :
    (f + g).evalLambda x = f.evalLambda x + g.evalLambda x := by
  ext n
  simp [smul_add]

@[simp, grind =]
theorem ConformalLinearMap.evalLambda_neg (f : ConformalLinearMap K ℳ 𝒩) (x : M) :
    (-f).evalLambda x = -f.evalLambda x := by
  ext n
  simp

@[simp, grind =]
theorem ConformalLinearMap.evalLambda_sub (f g : ConformalLinearMap K ℳ 𝒩) (x : M) :
    (f - g).evalLambda x = f.evalLambda x - g.evalLambda x := by
  ext n
  simp [smul_sub]

@[simp, grind =]
theorem ConformalLinearMap.evalLambda_smul (c : K) (f : ConformalLinearMap K ℳ 𝒩) (x : M) :
    (c • f).evalLambda x = c • f.evalLambda x := by
  ext n
  simp [smul_comm c]

/-- Evaluation of `∂ f = X • f`: `(∂ f)_λ(x) = -λ f_λ(x)`. -/
@[simp, grind =]
theorem ConformalLinearMap.evalLambda_partial (f : ConformalLinearMap K ℳ 𝒩) (x : M) :
    ((Polynomial.X : K[X]) • f).evalLambda x = -(f.evalLambda x).shiftLambda := by
  ext n
  cases n with
  | zero => simp
  | succ m =>
    simp only [evalLambda_apply, partial_nMap, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceIte, Nat.add_sub_cancel, Finsupp.coe_neg, Pi.neg_apply, ConfPoly.shiftLambda_succ,
      Nat.factorial_succ, Nat.cast_mul, mul_inv_rev]
    rw [smul_neg]
    congr 1
    rw [← smul_smul, inv_smul_smul₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))]

/-- Vanishing of `f.evalLambda` for all `x` characterizes `f = 0`. -/
theorem ConformalLinearMap.evalLambda_eq_zero_iff {f : ConformalLinearMap K ℳ 𝒩} :
    (∀ x : M, f.evalLambda x = 0) ↔ f = 0 := by
  refine ⟨fun h ↦ ConformalLinearMap.ext fun n x ↦ ?_, fun h x ↦ by simp [h]⟩
  have hn := DFunLike.congr_fun (h x) n
  simp only [evalLambda_apply, Finsupp.coe_zero, Pi.zero_apply, smul_eq_zero, inv_eq_zero,
    Nat.cast_eq_zero, Nat.factorial_ne_zero, false_or] at hn
  exact hn

/-! ### `ZMod 2`-grading on `Chom(M, N)` -/

/-- The `ZMod 2`-grading `Chom(M, N)_θ` of parity-`θ` conformal linear maps. -/
def ConformalLinearMap.chomGrading (ℳ : ZMod 2 → Submodule K M)
    (𝒩 : ZMod 2 → Submodule K N) :
    ZMod 2 → Submodule K (ConformalLinearMap K ℳ 𝒩) :=
  fun θ ↦
    { carrier := {f : ConformalLinearMap K ℳ 𝒩 |
        ∀ (n : ℕ) ⦃i : ZMod 2⦄ ⦃x : M⦄, x ∈ ℳ i → f.nMap n x ∈ 𝒩 (i + θ)}
      add_mem' := fun hf hg n _ _ hx ↦ (𝒩 _).add_mem (hf n hx) (hg n hx)
      zero_mem' := fun _ _ _ _ ↦ (𝒩 _).zero_mem
      smul_mem' := fun c {_} hf n _ _ hx ↦ (𝒩 _).smul_mem c (hf n hx) }

/-- Membership in `chomGrading ℳ 𝒩 θ`. -/
@[simp, grind =]
theorem ConformalLinearMap.mem_chomGrading_iff (ℳ : ZMod 2 → Submodule K M)
    (𝒩 : ZMod 2 → Submodule K N) {θ : ZMod 2} {f : ConformalLinearMap K ℳ 𝒩} :
    f ∈ ConformalLinearMap.chomGrading ℳ 𝒩 θ ↔
      ∀ (n : ℕ) ⦃i : ZMod 2⦄ ⦃x : M⦄, x ∈ ℳ i → f.nMap n x ∈ 𝒩 (i + θ) := Iff.rfl

section ChomGrading

variable [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩]

/-- Homogeneous component of `f ∈ Chom(M, N)` of parity `θ`. -/
def ConformalLinearMap.chomComponent [IsEvenTranslation K ℳ] [IsEvenTranslation K 𝒩]
    (θ : ZMod 2) (f : ConformalLinearMap K ℳ 𝒩) :
    ConformalLinearMap K ℳ 𝒩 where
  nMap n :=
    proj 𝒩 0 ∘ₗ f.nMap n ∘ₗ proj ℳ (0 - θ) + proj 𝒩 1 ∘ₗ f.nMap n ∘ₗ proj ℳ (1 - θ)
  nMap_eventually_zero x := by
    obtain ⟨N0, h0⟩ := f.nMap_eventually_zero (proj ℳ (0 - θ) x)
    obtain ⟨N1, h1⟩ := f.nMap_eventually_zero (proj ℳ (1 - θ) x)
    refine ⟨max N0 N1, fun n hn ↦ ?_⟩
    simp only [LinearMap.add_apply, LinearMap.comp_apply]
    rw [h0 n (le_of_max_le_left hn), h1 n (le_of_max_le_right hn)]
    simp
  partial_comm n x := by
    simp only [LinearMap.add_apply, LinearMap.comp_apply, smul_add]
    have hc0 := congrArg (proj 𝒩 0) (f.partial_comm n (proj ℳ (0 - θ) x))
    have hc1 := congrArg (proj 𝒩 1) (f.partial_comm n (proj ℳ (1 - θ) x))
    rw [map_sub] at hc0 hc1
    rw [← proj_partial_eq 𝒩 0, ← proj_partial_eq 𝒩 1,
      proj_partial_eq ℳ (0 - θ) x, proj_partial_eq ℳ (1 - θ) x,
      ← sub_add_sub_comm, hc0, hc1]
    split_ifs with hn
    · simp
    · simp only [map_neg, map_smul]
      abel

theorem ConformalLinearMap.chomComponent_mem [IsEvenTranslation K ℳ] [IsEvenTranslation K 𝒩]
    (θ : ZMod 2) (f : ConformalLinearMap K ℳ 𝒩) :
    f.chomComponent θ ∈ ConformalLinearMap.chomGrading ℳ 𝒩 θ := by
  rw [ConformalLinearMap.mem_chomGrading_iff]
  intro n i x hx
  simp only [chomComponent, LinearMap.add_apply, LinearMap.comp_apply]
  have h00 : (0 : ZMod 2) - 0 = 0 := by decide
  have h10 : (1 : ZMod 2) - 0 = 1 := by decide
  have h01 : (0 : ZMod 2) - 1 = 1 := by decide
  have h11 : (1 : ZMod 2) - 1 = 0 := by decide
  have h0p0 : (0 : ZMod 2) + 0 = 0 := by decide
  have h0p1 : (0 : ZMod 2) + 1 = 1 := by decide
  have h1p0 : (1 : ZMod 2) + 0 = 1 := by decide
  have h1p1 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one θ with rfl | rfl
  · rw [h00, h10, h0p0, proj_of_mem_ne ℳ (j := 1) hx (by decide), map_zero, map_zero, add_zero]
    exact proj_mem 𝒩 0 _
  · rw [h01, h11, h0p1, proj_of_mem_ne ℳ (j := 1) hx (by decide), map_zero, map_zero, zero_add]
    exact proj_mem 𝒩 1 _
  · rw [h00, h10, h1p0, proj_of_mem_ne ℳ (j := 0) hx (by decide), map_zero, map_zero, zero_add]
    exact proj_mem 𝒩 1 _
  · rw [h01, h11, h1p1, proj_of_mem_ne ℳ (j := 0) hx (by decide), map_zero, map_zero, add_zero]
    exact proj_mem 𝒩 0 _

variable [IsEvenTranslation K ℳ] [IsEvenTranslation K 𝒩]

theorem ConformalLinearMap.chomComponent_zero_add_one (f : ConformalLinearMap K ℳ 𝒩) :
    f.chomComponent 0 + f.chomComponent 1 = f := by
  ext n x
  simp only [add_nMap, chomComponent, LinearMap.add_apply, LinearMap.comp_apply, sub_zero]
  have hx : proj ℳ 0 x + proj ℳ 1 x = x := proj_zero_add_proj_one ℳ x
  have h10 : (1 : ZMod 2) - 1 = 0 := by decide
  have h01 : (0 : ZMod 2) - 1 = 1 := by decide
  rw [h01, h10]
  calc
    (proj 𝒩 0 (f.nMap n (proj ℳ 0 x)) + proj 𝒩 1 (f.nMap n (proj ℳ 1 x))) +
        (proj 𝒩 0 (f.nMap n (proj ℳ 1 x)) + proj 𝒩 1 (f.nMap n (proj ℳ 0 x)))
      = (proj 𝒩 0 (f.nMap n (proj ℳ 0 x)) + proj 𝒩 1 (f.nMap n (proj ℳ 0 x))) +
          (proj 𝒩 0 (f.nMap n (proj ℳ 1 x)) + proj 𝒩 1 (f.nMap n (proj ℳ 1 x))) := by abel
    _ = f.nMap n (proj ℳ 0 x) + f.nMap n (proj ℳ 1 x) := by
          rw [proj_zero_add_proj_one 𝒩, proj_zero_add_proj_one 𝒩]
    _ = f.nMap n x := by rw [← map_add, hx]

noncomputable instance : DirectSum.Decomposition (ConformalLinearMap.chomGrading ℳ 𝒩) where
  decompose' f :=
    DirectSum.of (fun θ ↦ ↥(ConformalLinearMap.chomGrading ℳ 𝒩 θ)) 0
        ⟨f.chomComponent 0, f.chomComponent_mem 0⟩ +
      DirectSum.of (fun θ ↦ ↥(ConformalLinearMap.chomGrading ℳ 𝒩 θ)) 1
        ⟨f.chomComponent 1, f.chomComponent_mem 1⟩
  left_inv f := by
    simp only [map_add, DirectSum.coeAddMonoidHom_of]
    exact f.chomComponent_zero_add_one
  right_inv d := by
    have hd_eq : d =
        DirectSum.of (fun θ ↦ ↥(ConformalLinearMap.chomGrading ℳ 𝒩 θ)) 0 (d 0) +
          DirectSum.of (fun θ ↦ ↥(ConformalLinearMap.chomGrading ℳ 𝒩 θ)) 1 (d 1) := by
      ext θ : 1
      rcases eq_zero_or_eq_one θ with rfl | rfl
      · simp [DirectSum.of_eq_of_ne (1 : ZMod 2) (0 : ZMod 2) _ (by decide)]
      · simp [DirectSum.of_eq_of_ne (0 : ZMod 2) (1 : ZMod 2) _ (by decide)]
    have hcoe : (DirectSum.coeAddMonoidHom (ConformalLinearMap.chomGrading ℳ 𝒩)) d =
        (d 0 : ConformalLinearMap K ℳ 𝒩) + (d 1 : ConformalLinearMap K ℳ 𝒩) := by
      conv_lhs => rw [hd_eq]
      rw [map_add, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]
    ext θ : 1
    rcases eq_zero_or_eq_one θ with rfl | rfl
    · simp only [DirectSum.add_apply, DirectSum.of_eq_same,
        DirectSum.of_eq_of_ne (1 : ZMod 2) (0 : ZMod 2) _ (by decide), add_zero]
      ext n x
      have hd0 := (ConformalLinearMap.mem_chomGrading_iff ℳ 𝒩).mp (d 0).2 n (proj_mem ℳ 0 x)
      have hd0' := (ConformalLinearMap.mem_chomGrading_iff ℳ 𝒩).mp (d 0).2 n (proj_mem ℳ 1 x)
      have hd1 := (ConformalLinearMap.mem_chomGrading_iff ℳ 𝒩).mp (d 1).2 n (proj_mem ℳ 0 x)
      have hd1' := (ConformalLinearMap.mem_chomGrading_iff ℳ 𝒩).mp (d 1).2 n (proj_mem ℳ 1 x)
      simp only [hcoe, ConformalLinearMap.chomComponent, ConformalLinearMap.add_nMap,
        LinearMap.add_apply, LinearMap.comp_apply, sub_zero, map_add]
      rw [proj_of_mem_same 𝒩 (by simpa using hd0),
        proj_of_mem_ne 𝒩 (by simpa using hd1) (by decide),
        add_zero, proj_of_mem_same 𝒩 (by simpa using hd0'),
        proj_of_mem_ne 𝒩 (by simpa using hd1') (by decide), add_zero, ← map_add,
        proj_zero_add_proj_one ℳ x]
    · simp only [DirectSum.add_apply, DirectSum.of_eq_same,
        DirectSum.of_eq_of_ne (0 : ZMod 2) (1 : ZMod 2) _ (by decide), zero_add]
      ext n x
      have hd0 := (ConformalLinearMap.mem_chomGrading_iff ℳ 𝒩).mp (d 0).2 n (proj_mem ℳ 0 x)
      have hd0' := (ConformalLinearMap.mem_chomGrading_iff ℳ 𝒩).mp (d 0).2 n (proj_mem ℳ 1 x)
      have hd1 := (ConformalLinearMap.mem_chomGrading_iff ℳ 𝒩).mp (d 1).2 n (proj_mem ℳ 0 x)
      have hd1' := (ConformalLinearMap.mem_chomGrading_iff ℳ 𝒩).mp (d 1).2 n (proj_mem ℳ 1 x)
      have h1p1 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [h1p1] at hd1'
      simp only [hcoe, ConformalLinearMap.chomComponent, ConformalLinearMap.add_nMap,
        LinearMap.add_apply, LinearMap.comp_apply, map_add]
      have h01 : (0 : ZMod 2) - 1 = 1 := by decide
      have h11 : (1 : ZMod 2) - 1 = 0 := by decide
      rw [h01, h11, proj_of_mem_ne 𝒩 (by simpa using hd0') (by decide),
        proj_of_mem_same 𝒩 hd1', zero_add,
        proj_of_mem_ne 𝒩 (by simpa using hd0) (by decide),
        proj_of_mem_same 𝒩 (by simpa using hd1), zero_add, ← map_add,
        add_comm (proj ℳ 1 x) (proj ℳ 0 x), proj_zero_add_proj_one ℳ x]

instance : IsEvenTranslation K (ConformalLinearMap.chomGrading ℳ 𝒩) where
  partial_mem_grading {θ f} hf := by
    rw [ConformalLinearMap.mem_chomGrading_iff] at hf ⊢
    intro n i x hx
    rw [ConformalLinearMap.partial_nMap]
    split_ifs
    · exact (𝒩 (i + θ)).zero_mem
    · exact (𝒩 (i + θ)).neg_mem ((𝒩 (i + θ)).smul_mem _ (hf (n - 1) hx))

end ChomGrading

end ChomModule

/-! ### Conformal endomorphisms, general linear `λ`-bracket, and derivations -/

section CendAndDerivations

variable {K R : Type*} [Field K] [CharZero K] [AddCommGroup R] [Module K R]
variable [Module K[X] R] [IsScalarTower K K[X] R]
variable (ℛ : ZMod 2 → Submodule K R) [DirectSum.Decomposition ℛ] [LieConformalSuperalgebra K ℛ]

/-- Post-composition `σ ∘ f` of a conformal endomorphism `f ∈ Cend(R)` with an automorphism
`σ : ConformalAut K ℛ`. -/
noncomputable def ConformalLinearMap.compAutLeft (σ : ConformalAut K ℛ)
    (f : ConformalLinearMap K ℛ ℛ) : ConformalLinearMap K ℛ ℛ where
  nMap n := (σ.toLinearEquiv.toLinearMap.restrictScalars K).comp (f.nMap n)
  nMap_eventually_zero a := by
    obtain ⟨N0, h0⟩ := f.nMap_eventually_zero a
    exact ⟨N0, fun n hn ↦ by simp [h0 n hn]⟩
  partial_comm n a := by
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearEquiv.coe_coe]
    rw [← σ.toLinearEquiv.map_smul (Polynomial.X : K[X]), ← map_sub, f.partial_comm n a]
    split_ifs
    · simp
    · simp only [map_neg]
      exact congrArg Neg.neg
        ((σ.toLinearEquiv.toLinearMap.restrictScalars K).map_smul (n : K) (f.nMap (n - 1) a))

/-- Pre-composition `f ∘ σ` of a conformal endomorphism `f ∈ Cend(R)` with an automorphism
`σ : ConformalAut K ℛ`. -/
noncomputable def ConformalLinearMap.compAutRight (f : ConformalLinearMap K ℛ ℛ)
    (σ : ConformalAut K ℛ) : ConformalLinearMap K ℛ ℛ where
  nMap n := (f.nMap n).comp (σ.toLinearEquiv.toLinearMap.restrictScalars K)
  nMap_eventually_zero a := f.nMap_eventually_zero (σ.toLinearEquiv a)
  partial_comm n a := by
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearEquiv.coe_coe]
    rw [σ.toLinearEquiv.map_smul (Polynomial.X : K[X]) a, f.partial_comm n (σ.toLinearEquiv a)]

@[simp, grind =]
theorem ConformalLinearMap.compAutLeft_nMap (σ : ConformalAut K ℛ)
    (f : ConformalLinearMap K ℛ ℛ) (n : ℕ) (a : R) :
    (ConformalLinearMap.compAutLeft ℛ σ f).nMap n a = σ.toLinearEquiv (f.nMap n a) := rfl

@[simp, grind =]
theorem ConformalLinearMap.compAutRight_nMap (f : ConformalLinearMap K ℛ ℛ)
    (σ : ConformalAut K ℛ) (n : ℕ) (a : R) :
    (ConformalLinearMap.compAutRight ℛ f σ).nMap n a = f.nMap n (σ.toLinearEquiv a) := rfl

@[simp, grind =]
theorem ConformalLinearMap.compAutLeft_evalLambda (σ : ConformalAut K ℛ)
    (f : ConformalLinearMap K ℛ ℛ) (a : R) :
    (ConformalLinearMap.compAutLeft ℛ σ f).evalLambda a =
      (f.evalLambda a).mapCoeff (σ.toLinearEquiv.toLinearMap.restrictScalars K) := by
  ext n
  simp only [evalLambda_apply, ConfPoly.mapCoeff_apply, LinearMap.restrictScalars_apply,
    LinearEquiv.coe_coe, compAutLeft_nMap]
  exact ((σ.toLinearEquiv.toLinearMap.restrictScalars K).map_smul
    (n.factorial : K)⁻¹ (f.nMap n a)).symm

@[simp, grind =]
theorem ConformalLinearMap.compAutRight_evalLambda (f : ConformalLinearMap K ℛ ℛ)
    (σ : ConformalAut K ℛ) (a : R) :
    (ConformalLinearMap.compAutRight ℛ f σ).evalLambda a = f.evalLambda (σ.toLinearEquiv a) := by
  ext n
  simp only [evalLambda_apply, compAutRight_nMap]

end CendAndDerivations

section CompModes

variable {K R : Type*} [Field K] [CharZero K] [AddCommGroup R] [Module K R]
variable [Module K[X] R] [IsScalarTower K K[X] R]
variable (ℛ : ZMod 2 → Submodule K R)

/-- Apply `f_λ` on the right to a univariate conformal polynomial `p(μ) = ∑ n, pₙ μⁿ`, producing the
bivariate conformal polynomial `f_λ(p(μ)) = ∑ m n, (m!)⁻¹ • f_{(m)}(pₙ) λᵐ μⁿ`. -/
noncomputable def ConformalLinearMap.evalOnConfPolyRight (f : ConformalLinearMap K ℛ ℛ)
    (p : ConfPoly R) : BivConfPoly R :=
  Finsupp.onFinset
    (p.support.biUnion fun n ↦
      (Finset.range (Classical.choose (f.nMap_eventually_zero (p n)))).image fun m ↦ (m, n))
    (fun mn ↦ (mn.1.factorial : K)⁻¹ • f.nMap mn.1 (p mn.2))
    (fun mn hmn ↦ by
      simp only [Finset.mem_biUnion, Finsupp.mem_support_iff, Finset.mem_image, Finset.mem_range]
      have hp : p mn.2 ≠ 0 := fun h0 ↦ hmn (by simp [h0])
      refine ⟨mn.2, hp, mn.1, ?_, rfl⟩
      by_contra! hle
      have h0 := Classical.choose_spec (f.nMap_eventually_zero (p mn.2)) mn.1 hle
      exact hmn (by simp [h0]))

@[simp, grind =]
theorem ConformalLinearMap.evalOnConfPolyRight_apply (f : ConformalLinearMap K ℛ ℛ)
    (p : ConfPoly R) (m n : ℕ) :
    f.evalOnConfPolyRight ℛ p (m, n) = (m.factorial : K)⁻¹ • f.nMap m (p n) :=
  Finsupp.onFinset_apply

/-- Apply `f_λ` coefficientwise to a bivariate conformal polynomial `q(λ, μ)`. -/
noncomputable def ConformalLinearMap.evalOnBivConfPoly (f : ConformalLinearMap K ℛ ℛ)
    (q : BivConfPoly R) : BivConfPoly R :=
  Finsupp.onFinset
    (q.support.biUnion fun ab ↦
      (Finset.range (Classical.choose (f.nMap_eventually_zero (q ab)))).image
        fun r ↦ (r + ab.1, ab.2))
    (fun mn ↦ ∑ r ∈ Finset.range (mn.1 + 1),
      (r.factorial : K)⁻¹ • f.nMap r (q (mn.1 - r, mn.2)))
    (fun mn hmn ↦ by
      simp only [Finset.mem_biUnion, Finsupp.mem_support_iff, Finset.mem_image, Finset.mem_range]
      by_contra! hall
      apply hmn
      apply Finset.sum_eq_zero
      intro r hr
      have hr_le : r ≤ mn.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      by_cases hq : q (mn.1 - r, mn.2) = 0
      · simp [hq]
      · by_cases hlt : r < Classical.choose (f.nMap_eventually_zero (q (mn.1 - r, mn.2)))
        · exact False.elim (hall (mn.1 - r, mn.2) hq r hlt
            (Prod.ext (Nat.add_sub_cancel' hr_le) rfl))
        · have h0 := Classical.choose_spec (f.nMap_eventually_zero (q (mn.1 - r, mn.2))) r
            (by omega)
          simp [h0])

@[simp, grind =]
theorem ConformalLinearMap.evalOnBivConfPoly_apply (f : ConformalLinearMap K ℛ ℛ)
    (q : BivConfPoly R) (m n : ℕ) :
    f.evalOnBivConfPoly ℛ q (m, n) =
      ∑ r ∈ Finset.range (m + 1), (r.factorial : K)⁻¹ • f.nMap r (q (m - r, n)) :=
  Finsupp.onFinset_apply

/-- Left composition mode
`(f ∘_m g)_{(n)}(a) = ∑ r ≤ m, (-1)^{m-r} m.choose r f_{(r)}(g_{(m-r+n)}(a))`,
so that `(f_λ g)_{μ-λ}(a) = ∑ m n, (m! n!)⁻¹ • (f ∘_m g)_{(n)}(a) λᵐ μⁿ`. -/
def ConformalLinearMap.leftCompMode (f g : ConformalLinearMap K ℛ ℛ) (m : ℕ) :
    ConformalLinearMap K ℛ ℛ where
  nMap n :=
    ∑ r ∈ Finset.range (m + 1),
      ((-1 : K) ^ (m - r) * (m.choose r : K)) • ((f.nMap r).comp (g.nMap (m - r + n)))
  nMap_eventually_zero a := by
    obtain ⟨Ng, hNg⟩ := g.nMap_eventually_zero a
    refine ⟨Ng, fun n hn ↦ ?_⟩
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
    apply Finset.sum_eq_zero
    intro r _
    rw [hNg (m - r + n) (by omega), map_zero, smul_zero]
  partial_comm n a := by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      Finset.smul_sum, ← Finset.sum_sub_distrib]
    have hterm : ∀ r ∈ Finset.range (m + 1),
        ((-1 : K) ^ (m - r) * (m.choose r : K)) •
          ((Polynomial.X : K[X]) • f.nMap r (g.nMap (m - r + n) a) -
            f.nMap r (g.nMap (m - r + n) ((Polynomial.X : K[X]) • a))) =
        (if r = 0 then 0 else
          ((-1 : K) ^ (m - r) * (m.choose r : K)) •
            (-((r : K) • f.nMap (r - 1) (g.nMap (m - r + n) a)))) +
        (if m - r + n = 0 then 0 else
          ((-1 : K) ^ (m - r) * (m.choose r : K)) •
            (-(((m - r + n : ℕ) : K) • f.nMap r (g.nMap (m - r + n - 1) a)))) := by
      intro r _
      have hsplit : (Polynomial.X : K[X]) • f.nMap r (g.nMap (m - r + n) a) -
          f.nMap r (g.nMap (m - r + n) ((Polynomial.X : K[X]) • a)) =
        ((Polynomial.X : K[X]) • f.nMap r (g.nMap (m - r + n) a) -
          f.nMap r ((Polynomial.X : K[X]) • g.nMap (m - r + n) a)) +
        f.nMap r ((Polynomial.X : K[X]) • g.nMap (m - r + n) a -
          g.nMap (m - r + n) ((Polynomial.X : K[X]) • a)) := by
        rw [map_sub, sub_add_sub_cancel]
      rw [hsplit, smul_add, f.partial_comm r, g.partial_comm (m - r + n) a]
      congr 1
      · split_ifs <;> simp
      · split_ifs <;> simp
    have hterm' : ∀ r ∈ Finset.range (m + 1),
        ((Polynomial.X : K[X]) •
            (((-1 : K) ^ (m - r) * (m.choose r : K)) • f.nMap r (g.nMap (m - r + n) a)) -
          ((-1 : K) ^ (m - r) * (m.choose r : K)) •
            f.nMap r (g.nMap (m - r + n) ((Polynomial.X : K[X]) • a))) =
        ((-1 : K) ^ (m - r) * (m.choose r : K)) •
          ((Polynomial.X : K[X]) • f.nMap r (g.nMap (m - r + n) a) -
            f.nMap r (g.nMap (m - r + n) ((Polynomial.X : K[X]) • a))) := by
      intro r _
      rw [smul_sub, smul_comm ((-1 : K) ^ (m - r) * (m.choose r : K)) (Polynomial.X : K[X])]
    rw [Finset.sum_congr rfl hterm', Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    cases n with
    | zero =>
      rw [Finset.sum_range_succ' _ m, Finset.sum_range_succ _ m, Nat.sub_self]
      simp only [add_zero, ↓reduceIte]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro r hr
      have hr_lt : r < m := Finset.mem_range.mp hr
      have h1 : r + 1 ≠ 0 := Nat.succ_ne_zero r
      have h2 : m - r ≠ 0 := by omega
      have hidx : m - r - 1 = m - (r + 1) := by omega
      simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel, smul_neg, smul_smul, hidx]
      rw [← neg_add, neg_eq_zero, ← add_smul, ← zero_smul K (f.nMap r (g.nMap (m - (r + 1)) a))]
      refine congrArg (fun c : K ↦ c • f.nMap r (g.nMap (m - (r + 1)) a)) ?_
      have hpow : (-1 : K) ^ (m - r) = -((-1 : K) ^ (m - (r + 1))) := by
        have hsub : m - r = (m - (r + 1)) + 1 := by omega
        rw [hsub, pow_succ]
        ring
      have hch : m.choose (r + 1) * (r + 1) = m.choose r * (m - r) :=
        Nat.choose_succ_right_eq m r
      have hchK : (m.choose (r + 1) : K) * ((r + 1 : ℕ) : K) =
          (m.choose r : K) * ((m - r : ℕ) : K) := by exact_mod_cast hch
      calc
        (-1 : K) ^ (m - (r + 1)) * (m.choose (r + 1) : K) * ((r + 1 : ℕ) : K) +
            (-1 : K) ^ (m - r) * (m.choose r : K) * ((m - r : ℕ) : K)
          = (-1 : K) ^ (m - (r + 1)) *
              ((m.choose (r + 1) : K) * ((r + 1 : ℕ) : K) -
                (m.choose r : K) * ((m - r : ℕ) : K)) := by rw [hpow]; ring
        _ = 0 := by rw [hchK, sub_self, mul_zero]
    | succ n' =>
      have hne : ∀ r : ℕ, m - r + (n' + 1) ≠ 0 := fun _ ↦ by omega
      have hsubn : ∀ r : ℕ, m - r + (n' + 1) - 1 = m - r + n' := fun _ ↦ by omega
      have hne1 : ∀ k : ℕ, k + 1 ≠ 0 := Nat.succ_ne_zero
      simp only [hne, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, hsubn]
      rw [Finset.sum_range_succ' _ m]
      simp only [hne1, ↓reduceIte, add_zero, Nat.add_sub_cancel]
      have hsplit2 :
          ∑ r ∈ Finset.range (m + 1),
            ((-1 : K) ^ (m - r) * (m.choose r : K)) •
              (-(((m - r + (n' + 1) : ℕ) : K) • f.nMap r (g.nMap (m - r + n') a))) =
          (∑ r ∈ Finset.range (m + 1),
            ((-1 : K) ^ (m - r) * (m.choose r : K)) •
              (-(((m - r : ℕ) : K) • f.nMap r (g.nMap (m - r + n') a)))) +
          ∑ r ∈ Finset.range (m + 1),
            -(((n' + 1 : ℕ) : K) •
              (((-1 : K) ^ (m - r) * (m.choose r : K)) • f.nMap r (g.nMap (m - r + n') a))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        push_cast
        rw [add_smul, neg_add, smul_add, smul_neg, smul_neg,
          smul_comm ((-1 : K) ^ (m - r) * (m.choose r : K)) ((n' : K) + 1)]
      rw [hsplit2, ← add_assoc, Finset.sum_neg_distrib]
      have hcancel :
          (∑ x ∈ Finset.range m,
            ((-1 : K) ^ (m - (x + 1)) * (m.choose (x + 1) : K)) •
              (-(((x + 1 : ℕ) : K) • f.nMap x (g.nMap (m - (x + 1) + (n' + 1)) a)))) +
          (∑ r ∈ Finset.range (m + 1),
            ((-1 : K) ^ (m - r) * (m.choose r : K)) •
              (-(((m - r : ℕ) : K) • f.nMap r (g.nMap (m - r + n') a)))) = 0 := by
        rw [add_comm, Finset.sum_range_succ, Nat.sub_self, Nat.cast_zero, zero_smul, neg_zero,
          smul_zero, add_zero, ← Finset.sum_add_distrib]
        apply Finset.sum_eq_zero
        intro r hr
        have hr_lt : r < m := Finset.mem_range.mp hr
        simp only [smul_neg, smul_smul, ← neg_add, neg_eq_zero]
        have hidx : m - (r + 1) + (n' + 1) = m - r + n' := by omega
        rw [hidx, ← add_smul, ← zero_smul K (f.nMap r (g.nMap (m - r + n') a))]
        refine congrArg (fun c : K ↦ c • f.nMap r (g.nMap (m - r + n') a)) ?_
        have hpow : (-1 : K) ^ (m - r) = -((-1 : K) ^ (m - (r + 1))) := by
          have hsub : m - r = (m - (r + 1)) + 1 := by omega
          rw [hsub, pow_succ]
          ring
        have hch : m.choose (r + 1) * (r + 1) = m.choose r * (m - r) :=
          Nat.choose_succ_right_eq m r
        have hchK : (m.choose (r + 1) : K) * ((r + 1 : ℕ) : K) =
            (m.choose r : K) * ((m - r : ℕ) : K) := by exact_mod_cast hch
        calc
          (-1 : K) ^ (m - r) * (m.choose r : K) * ((m - r : ℕ) : K) +
              (-1 : K) ^ (m - (r + 1)) * (m.choose (r + 1) : K) * ((r + 1 : ℕ) : K)
            = (-1 : K) ^ (m - (r + 1)) *
                ((m.choose (r + 1) : K) * ((r + 1 : ℕ) : K) -
                  (m.choose r : K) * ((m - r : ℕ) : K)) := by rw [hpow]; ring
        _ = 0 := by rw [hchK, sub_self, mul_zero]
      rw [hcancel, zero_add]

/-- Right composition mode
`(g ∘'_m f)_{(n)}(a) = ∑ r ≤ m, (-1)^{m-r} m.choose r g_{(m-r+n)}(f_{(r)}(a))`,
so that `g_{μ-λ}(f_λ(a)) = ∑ m n, (m! n!)⁻¹ • (g ∘'_m f)_{(n)}(a) λᵐ μⁿ`. -/
def ConformalLinearMap.rightCompMode (f g : ConformalLinearMap K ℛ ℛ) (m : ℕ) :
    ConformalLinearMap K ℛ ℛ where
  nMap n :=
    ∑ r ∈ Finset.range (m + 1),
      ((-1 : K) ^ (m - r) * (m.choose r : K)) • ((g.nMap (m - r + n)).comp (f.nMap r))
  nMap_eventually_zero a := by
    refine ⟨(Finset.range (m + 1)).sup
      (fun r ↦ Classical.choose (g.nMap_eventually_zero (f.nMap r a))), fun n hn ↦ ?_⟩
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
    apply Finset.sum_eq_zero
    intro r hr
    have hle : Classical.choose (g.nMap_eventually_zero (f.nMap r a)) ≤ m - r + n := by
      have hsup := Finset.le_sup (f := fun r ↦
        Classical.choose (g.nMap_eventually_zero (f.nMap r a))) hr
      omega
    rw [Classical.choose_spec (g.nMap_eventually_zero (f.nMap r a)) (m - r + n) hle, smul_zero]
  partial_comm n a := by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      Finset.smul_sum, ← Finset.sum_sub_distrib]
    have hterm : ∀ r ∈ Finset.range (m + 1),
        ((-1 : K) ^ (m - r) * (m.choose r : K)) •
          ((Polynomial.X : K[X]) • g.nMap (m - r + n) (f.nMap r a) -
            g.nMap (m - r + n) (f.nMap r ((Polynomial.X : K[X]) • a))) =
        (if m - r + n = 0 then 0 else
          ((-1 : K) ^ (m - r) * (m.choose r : K)) •
            (-(((m - r + n : ℕ) : K) • g.nMap (m - r + n - 1) (f.nMap r a)))) +
        (if r = 0 then 0 else
          ((-1 : K) ^ (m - r) * (m.choose r : K)) •
            (-((r : K) • g.nMap (m - r + n) (f.nMap (r - 1) a)))) := by
      intro r _
      have hsplit : (Polynomial.X : K[X]) • g.nMap (m - r + n) (f.nMap r a) -
          g.nMap (m - r + n) (f.nMap r ((Polynomial.X : K[X]) • a)) =
        ((Polynomial.X : K[X]) • g.nMap (m - r + n) (f.nMap r a) -
          g.nMap (m - r + n) ((Polynomial.X : K[X]) • f.nMap r a)) +
        g.nMap (m - r + n) ((Polynomial.X : K[X]) • f.nMap r a -
          f.nMap r ((Polynomial.X : K[X]) • a)) := by
        rw [map_sub, sub_add_sub_cancel]
      rw [hsplit, smul_add, g.partial_comm (m - r + n), f.partial_comm r a]
      congr 1
      · split_ifs <;> simp
      · split_ifs <;> simp
    have hterm' : ∀ r ∈ Finset.range (m + 1),
        ((Polynomial.X : K[X]) •
            (((-1 : K) ^ (m - r) * (m.choose r : K)) • g.nMap (m - r + n) (f.nMap r a)) -
          ((-1 : K) ^ (m - r) * (m.choose r : K)) •
            g.nMap (m - r + n) (f.nMap r ((Polynomial.X : K[X]) • a))) =
        ((-1 : K) ^ (m - r) * (m.choose r : K)) •
          ((Polynomial.X : K[X]) • g.nMap (m - r + n) (f.nMap r a) -
            g.nMap (m - r + n) (f.nMap r ((Polynomial.X : K[X]) • a))) := by
      intro r _
      rw [smul_sub, smul_comm ((-1 : K) ^ (m - r) * (m.choose r : K)) (Polynomial.X : K[X])]
    rw [Finset.sum_congr rfl hterm', Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    cases n with
    | zero =>
      rw [Finset.sum_range_succ _ m, Nat.sub_self, Finset.sum_range_succ' _ m]
      simp only [add_zero, ↓reduceIte]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro r hr
      have hr_lt : r < m := Finset.mem_range.mp hr
      have h1 : r + 1 ≠ 0 := Nat.succ_ne_zero r
      have h2 : m - r ≠ 0 := by omega
      have hidx : m - r - 1 = m - (r + 1) := by omega
      simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel, smul_neg, smul_smul, hidx]
      rw [← neg_add, neg_eq_zero, ← add_smul, ← zero_smul K (g.nMap (m - (r + 1)) (f.nMap r a))]
      refine congrArg (fun c : K ↦ c • g.nMap (m - (r + 1)) (f.nMap r a)) ?_
      have hpow : (-1 : K) ^ (m - r) = -((-1 : K) ^ (m - (r + 1))) := by
        have hsub : m - r = (m - (r + 1)) + 1 := by omega
        rw [hsub, pow_succ]
        ring
      have hch : m.choose (r + 1) * (r + 1) = m.choose r * (m - r) :=
        Nat.choose_succ_right_eq m r
      have hchK : (m.choose (r + 1) : K) * ((r + 1 : ℕ) : K) =
          (m.choose r : K) * ((m - r : ℕ) : K) := by exact_mod_cast hch
      calc
        (-1 : K) ^ (m - r) * (m.choose r : K) * ((m - r : ℕ) : K) +
            (-1 : K) ^ (m - (r + 1)) * (m.choose (r + 1) : K) * ((r + 1 : ℕ) : K)
          = (-1 : K) ^ (m - (r + 1)) *
              ((m.choose (r + 1) : K) * ((r + 1 : ℕ) : K) -
                (m.choose r : K) * ((m - r : ℕ) : K)) := by rw [hpow]; ring
        _ = 0 := by rw [hchK, sub_self, mul_zero]
    | succ n' =>
      have hne : ∀ r : ℕ, m - r + (n' + 1) ≠ 0 := fun _ ↦ by omega
      have hsubn : ∀ r : ℕ, m - r + (n' + 1) - 1 = m - r + n' := fun _ ↦ by omega
      have hne1 : ∀ k : ℕ, k + 1 ≠ 0 := Nat.succ_ne_zero
      simp only [hne, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, hsubn]
      rw [add_comm (∑ r ∈ Finset.range (m + 1), _), Finset.sum_range_succ' _ m]
      simp only [hne1, ↓reduceIte, add_zero, Nat.add_sub_cancel]
      have hsplit2 :
          ∑ r ∈ Finset.range (m + 1),
            ((-1 : K) ^ (m - r) * (m.choose r : K)) •
              (-(((m - r + (n' + 1) : ℕ) : K) • g.nMap (m - r + n') (f.nMap r a))) =
          (∑ r ∈ Finset.range (m + 1),
            ((-1 : K) ^ (m - r) * (m.choose r : K)) •
              (-(((m - r : ℕ) : K) • g.nMap (m - r + n') (f.nMap r a)))) +
          ∑ r ∈ Finset.range (m + 1),
            -(((n' + 1 : ℕ) : K) •
              (((-1 : K) ^ (m - r) * (m.choose r : K)) • g.nMap (m - r + n') (f.nMap r a))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        push_cast
        rw [add_smul, neg_add, smul_add, smul_neg, smul_neg,
          smul_comm ((-1 : K) ^ (m - r) * (m.choose r : K)) ((n' : K) + 1)]
      rw [hsplit2, ← add_assoc, Finset.sum_neg_distrib]
      have hcancel :
          (∑ r ∈ Finset.range (m + 1),
            ((-1 : K) ^ (m - r) * (m.choose r : K)) •
              (-(((m - r : ℕ) : K) • g.nMap (m - r + n') (f.nMap r a)))) +
          (∑ x ∈ Finset.range m,
            ((-1 : K) ^ (m - (x + 1)) * (m.choose (x + 1) : K)) •
              (-(((x + 1 : ℕ) : K) • g.nMap (m - (x + 1) + (n' + 1)) (f.nMap x a)))) = 0 := by
        rw [Finset.sum_range_succ, Nat.sub_self, Nat.cast_zero, zero_smul, neg_zero, smul_zero,
          add_zero, ← Finset.sum_add_distrib]
        apply Finset.sum_eq_zero
        intro r hr
        have hr_lt : r < m := Finset.mem_range.mp hr
        simp only [smul_neg, smul_smul, ← neg_add, neg_eq_zero]
        have hidx : m - (r + 1) + (n' + 1) = m - r + n' := by omega
        rw [hidx, ← add_smul, ← zero_smul K (g.nMap (m - r + n') (f.nMap r a))]
        refine congrArg (fun c : K ↦ c • g.nMap (m - r + n') (f.nMap r a)) ?_
        have hpow : (-1 : K) ^ (m - r) = -((-1 : K) ^ (m - (r + 1))) := by
          have hsub : m - r = (m - (r + 1)) + 1 := by omega
          rw [hsub, pow_succ]
          ring
        have hch : m.choose (r + 1) * (r + 1) = m.choose r * (m - r) :=
          Nat.choose_succ_right_eq m r
        have hchK : (m.choose (r + 1) : K) * ((r + 1 : ℕ) : K) =
            (m.choose r : K) * ((m - r : ℕ) : K) := by exact_mod_cast hch
        calc
          (-1 : K) ^ (m - r) * (m.choose r : K) * ((m - r : ℕ) : K) +
              (-1 : K) ^ (m - (r + 1)) * (m.choose (r + 1) : K) * ((r + 1 : ℕ) : K)
            = (-1 : K) ^ (m - (r + 1)) *
                ((m.choose (r + 1) : K) * ((r + 1 : ℕ) : K) -
                  (m.choose r : K) * ((m - r : ℕ) : K)) := by rw [hpow]; ring
        _ = 0 := by rw [hchK, sub_self, mul_zero]
      rw [add_comm (∑ x ∈ Finset.range m, _), hcancel, zero_add]

@[simp, grind =]
theorem ConformalLinearMap.leftCompMode_nMap (f g : ConformalLinearMap K ℛ ℛ) (m n : ℕ) (a : R) :
    (ConformalLinearMap.leftCompMode ℛ f g m).nMap n a =
      ∑ r ∈ Finset.range (m + 1),
        ((-1 : K) ^ (m - r) * (m.choose r : K)) • f.nMap r (g.nMap (m - r + n) a) := by
  simp [ConformalLinearMap.leftCompMode]

@[simp, grind =]
theorem ConformalLinearMap.rightCompMode_nMap (f g : ConformalLinearMap K ℛ ℛ) (m n : ℕ) (a : R) :
    (ConformalLinearMap.rightCompMode ℛ f g m).nMap n a =
      ∑ r ∈ Finset.range (m + 1),
        ((-1 : K) ^ (m - r) * (m.choose r : K)) • g.nMap (m - r + n) (f.nMap r a) := by
  simp [ConformalLinearMap.rightCompMode]

/-- Evaluation of `(m!)⁻¹ • (leftCompMode ℛ f g m).evalLambda a n` matches
`f_λ(g_{μ-λ}(a))` at `(m, n)`. -/
theorem ConformalLinearMap.leftCompMode_evalLambda_eq (f g : ConformalLinearMap K ℛ ℛ)
    (a : R) (m n : ℕ) :
    (m.factorial : K)⁻¹ • (ConformalLinearMap.leftCompMode ℛ f g m).evalLambda a n =
      f.evalOnBivConfPoly ℛ ((g.evalLambda a).evalAtSub K) (m, n) := by
  simp only [evalLambda_apply, leftCompMode_nMap, evalOnBivConfPoly_apply, ConfPoly.evalAtSub_apply,
    Finset.smul_sum, map_smul, smul_smul]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_le : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  refine congrArg (fun c : K ↦ c • f.nMap r (g.nMap (m - r + n) a)) ?_
  have hnat1 : (m - r).factorial * r.factorial * m.choose r = m.factorial := by
    have h1 := Nat.add_choose_mul_factorial_mul_factorial (m - r) r
    rw [Nat.sub_add_cancel hr_le] at h1
    linarith [mul_comm (m.choose r) ((m - r).factorial * r.factorial)]
  have hnat2 : (m - r).factorial * n.factorial * (m - r + n).choose (m - r) =
      (m - r + n).factorial := by
    have h1 := Nat.add_choose_mul_factorial_mul_factorial (m - r) n
    have hch : (m - r + n).choose (m - r) = (m - r + n).choose n := by
      simpa [Nat.add_sub_cancel_left] using (Nat.choose_symm (Nat.le_add_right (m - r) n)).symm
    rw [hch]
    linarith [mul_comm ((m - r + n).choose n) ((m - r).factorial * n.factorial)]
  have hm_fac : (m.factorial : K) =
      ((m - r).factorial : K) * (r.factorial : K) * (m.choose r : K) := by exact_mod_cast hnat1.symm
  have hmrn_fac : ((m - r + n).factorial : K) =
      ((m - r).factorial : K) * (n.factorial : K) * ((m - r + n).choose (m - r) : K) := by
    exact_mod_cast hnat2.symm
  have hne1 : ((m - r).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne2 : (r.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne3 : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne4 : (m.choose r : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hr_le).ne'
  have hne5 : ((m - r + n).choose (m - r) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right _ _)).ne'
  rw [hm_fac, hmrn_fac]
  field_simp [hne1, hne2, hne3, hne4, hne5]

end CompModes

section BracketMode

variable {K R : Type*} [Field K] [CharZero K] [AddCommGroup R] [Module K R]
variable [Module K[X] R] [IsScalarTower K K[X] R]
variable (ℛ : ZMod 2 → Submodule K R)

/-- The `m`-th mode `[f_{(m)} g] ∈ Cend(R)` of the general linear `λ`-bracket on `Cend(R)`. -/
noncomputable def ConformalLinearMap.gcBracketMode
    [DirectSum.Decomposition ℛ] [IsEvenTranslation K ℛ]
    (f g : ConformalLinearMap K ℛ ℛ) (m : ℕ) :
    ConformalLinearMap K ℛ ℛ :=
  ∑ i : ZMod 2, ∑ j : ZMod 2,
    (ConformalLinearMap.leftCompMode ℛ
        (proj (ConformalLinearMap.chomGrading ℛ ℛ) i f)
        (proj (ConformalLinearMap.chomGrading ℛ ℛ) j g) m -
      Superalgebra.koszulSign i j •
        ConformalLinearMap.rightCompMode ℛ
          (proj (ConformalLinearMap.chomGrading ℛ ℛ) i f)
          (proj (ConformalLinearMap.chomGrading ℛ ℛ) j g) m)

/-- On homogeneous `f ∈ Cend(R)_i` and `g ∈ Cend(R)_j`, `gcBracketMode` simplifies to
`leftCompMode f g m - (-1)^{ij} rightCompMode f g m`. -/
theorem ConformalLinearMap.gcBracketMode_of_mem
    [DirectSum.Decomposition ℛ] [IsEvenTranslation K ℛ] {i j : ZMod 2}
    {f g : ConformalLinearMap K ℛ ℛ}
    (hf : f ∈ ConformalLinearMap.chomGrading ℛ ℛ i)
    (hg : g ∈ ConformalLinearMap.chomGrading ℛ ℛ j) (m : ℕ) :
    ConformalLinearMap.gcBracketMode ℛ f g m =
      ConformalLinearMap.leftCompMode ℛ f g m -
        Superalgebra.koszulSign i j • ConformalLinearMap.rightCompMode ℛ f g m := by
  unfold ConformalLinearMap.gcBracketMode
  have hleft0 : ∀ x : ConformalLinearMap K ℛ ℛ, ConformalLinearMap.leftCompMode ℛ x 0 m = 0 := by
    intro x; ext n a; simp [ConformalLinearMap.leftCompMode]
  have hright0 : ∀ x : ConformalLinearMap K ℛ ℛ, ConformalLinearMap.rightCompMode ℛ x 0 m = 0 := by
    intro x; ext n a; simp [ConformalLinearMap.rightCompMode]
  have hleft0' : ∀ y : ConformalLinearMap K ℛ ℛ, ConformalLinearMap.leftCompMode ℛ 0 y m = 0 := by
    intro y; ext n a; simp [ConformalLinearMap.leftCompMode]
  have hright0' : ∀ y : ConformalLinearMap K ℛ ℛ, ConformalLinearMap.rightCompMode ℛ 0 y m = 0 := by
    intro y; ext n a; simp [ConformalLinearMap.rightCompMode]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · rw [proj_of_mem_same _ hf, proj_of_mem_same _ hg]
    · intro j' _ hj'
      rw [proj_of_mem_ne _ hg hj'.symm, hleft0, hright0, smul_zero, sub_self]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  · intro i' _ hi'
    apply Finset.sum_eq_zero
    intro j' _
    rw [proj_of_mem_ne _ hf hi'.symm, hleft0', hright0', smul_zero, sub_self]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

end BracketMode

section BracketAndDerivations

variable {K R : Type*} [Field K] [CharZero K] [AddCommGroup R] [Module K R]
variable [Module K[X] R] [IsScalarTower K K[X] R]
variable (ℛ : ZMod 2 → Submodule K R) [DirectSum.Decomposition ℛ] [LieConformalSuperalgebra K ℛ]

/-! ### Conformal derivations, generalized derivations, centroids, and `ad` -/

/-- Predicate asserting that `f ∈ Cend(R)_θ` is a conformal derivation of degree `θ`. -/
def IsConformalDerivationAt (θ : ZMod 2) (f : ConformalLinearMap K ℛ ℛ) : Prop :=
  f ∈ ConformalLinearMap.chomGrading ℛ ℛ θ ∧
    ∀ ⦃i : ZMod 2⦄ ⦃a : R⦄ (b : R), a ∈ ℛ i →
      f.evalOnConfPolyRight ℛ (lambdaBracket ℛ a b) =
        bracketRightPoly ℛ (f.evalLambda a) b +
          Superalgebra.koszulSign θ i • bracketRightVarPoly ℛ a (f.evalLambda b)

/-- Homogeneous conformal derivations of degree `θ` as a `K[X]`-submodule of `Cend(R)`. -/
noncomputable def isConformalDerivationAtSubmodule (θ : ZMod 2) :
    Submodule K[X] (ConformalLinearMap K ℛ ℛ) where
  carrier := {f | IsConformalDerivationAt ℛ θ f}
  add_mem' {f g} := fun ⟨hf0, hf⟩ ⟨hg0, hg⟩ ↦
    ⟨(ConformalLinearMap.chomGrading ℛ ℛ θ).add_mem hf0 hg0, fun i a b ha ↦ by
      ext ⟨m, n⟩
      simp only [ConformalLinearMap.evalOnConfPolyRight_apply, ConformalLinearMap.add_nMap,
        smul_add, Finsupp.coe_add, Pi.add_apply, bracketRightPoly_apply,
        ConformalLinearMap.evalLambda_add, bracketRightVarPoly_apply, Finsupp.coe_smul,
        Pi.smul_apply]
      have h1 := DFunLike.congr_fun (hf b ha) (m, n)
      have h2 := DFunLike.congr_fun (hg b ha) (m, n)
      simp only [ConformalLinearMap.evalOnConfPolyRight_apply, Finsupp.coe_add, Pi.add_apply,
        bracketRightPoly_apply, bracketRightVarPoly_apply, Finsupp.coe_smul,
        Pi.smul_apply] at h1 h2
      rw [h1, h2, add_add_add_comm, ← Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← smul_add, ← LinearMap.add_apply, ← map_add]
      · rw [← smul_add, ← smul_add, ← map_add]⟩
  zero_mem' := ⟨(ConformalLinearMap.chomGrading ℛ ℛ θ).zero_mem, fun i a b _ ↦ by
    ext ⟨m, n⟩
    simp⟩
  smul_mem' p {f} := fun ⟨hf0, hf⟩ ↦ by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [add_smul]
      exact ⟨(ConformalLinearMap.chomGrading ℛ ℛ θ).add_mem hp.1 hq.1, fun i a b ha ↦ by
        ext ⟨m, n⟩
        have h1 := DFunLike.congr_fun (hp.2 b ha) (m, n)
        have h2 := DFunLike.congr_fun (hq.2 b ha) (m, n)
        simp only [ConformalLinearMap.evalOnConfPolyRight_apply, ConformalLinearMap.add_nMap,
          smul_add, Finsupp.coe_add, Pi.add_apply, bracketRightPoly_apply,
          ConformalLinearMap.evalLambda_add, bracketRightVarPoly_apply, Finsupp.coe_smul,
          Pi.smul_apply] at h1 h2 ⊢
        rw [h1, h2, add_add_add_comm, ← Finset.sum_add_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← smul_add, ← LinearMap.add_apply, ← map_add]
        · rw [← smul_add, ← smul_add, ← map_add]⟩
    | monomial k c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_smul]
      suffices hX : ∀ (r : ℕ), IsConformalDerivationAt ℛ θ ((Polynomial.X ^ r : K[X]) • f) by
        obtain ⟨hr0, hr⟩ := hX k
        rw [← Polynomial.algebraMap_eq, algebraMap_smul K[X] c]
        exact ⟨(ConformalLinearMap.chomGrading ℛ ℛ θ).smul_mem c hr0, fun i a b ha ↦ by
          ext ⟨m, n⟩
          have h1 := DFunLike.congr_fun (hr b ha) (m, n)
          simp only [ConformalLinearMap.evalOnConfPolyRight_apply, ConformalLinearMap.smul_nMap,
            Finsupp.coe_add, Pi.add_apply, bracketRightPoly_apply,
            ConformalLinearMap.evalLambda_smul, Finsupp.coe_smul, Pi.smul_apply,
            bracketRightVarPoly_apply, map_smul] at h1 ⊢
          rw [smul_comm (m.factorial : K)⁻¹ c, h1, smul_add,
            smul_comm c (Superalgebra.koszulSign θ i), Finset.smul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [smul_comm c, LinearMap.smul_apply]
          · rw [smul_comm (n.factorial : K)⁻¹ c]⟩
      intro r
      induction r with
      | zero => simpa using ⟨hf0, hf⟩
      | succ r ihr =>
        rw [pow_succ', mul_smul]
        obtain ⟨hr0, hr⟩ := ihr
        refine ⟨IsEvenTranslation.partial_mem_grading hr0, fun i a b ha ↦ ?_⟩
        ext ⟨m, n⟩
        cases m with
        | zero => simp
        | succ m' =>
          have hprev := DFunLike.congr_fun (hr b ha) (m', n)
          simp only [ConformalLinearMap.evalOnConfPolyRight_apply,
            ConformalLinearMap.partial_nMap, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            ↓reduceIte, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, mul_inv_rev,
            smul_neg, Finsupp.coe_add, Pi.add_apply, bracketRightPoly_apply,
            ConformalLinearMap.evalLambda_partial, Finsupp.coe_neg, Pi.neg_apply,
            bracketRightVarPoly_apply, Finsupp.coe_smul, Pi.smul_apply, map_neg] at hprev ⊢
          rw [← smul_smul, inv_smul_smul₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m')), hprev,
            neg_add]
          rw [Finset.sum_range_succ _ (m' + 1), Nat.sub_self, ConfPoly.shiftLambda_zero,
            ConfPoly.shiftLambda_succ, map_zero, neg_zero, LinearMap.zero_apply, smul_zero,
            add_zero]
          congr 1
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk_le : k ≤ m' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hsub : m' + 1 - k = (m' - k) + 1 := by omega
          rw [hsub, ConfPoly.shiftLambda_succ, ← smul_neg, LinearMap.neg_apply]

/-- Graded `K[X]`-submodule `CDer(R) = CDer(R)_0 ⊕ CDer(R)_1` of conformal derivations. -/
noncomputable def cderSubmodule : Submodule K[X] (ConformalLinearMap K ℛ ℛ) :=
  isConformalDerivationAtSubmodule ℛ 0 ⊔ isConformalDerivationAtSubmodule ℛ 1

/-- Homogeneous generalized conformal derivations of degree `θ`. -/
def gderAt (θ : ZMod 2) : Set (ConformalLinearMap K ℛ ℛ) :=
  {f ∈ ConformalLinearMap.chomGrading ℛ ℛ θ |
    ∃ f' ∈ ConformalLinearMap.chomGrading ℛ ℛ θ,
      ∃ f'' ∈ ConformalLinearMap.chomGrading ℛ ℛ θ,
        ∀ ⦃i : ZMod 2⦄ ⦃a : R⦄ (b : R), a ∈ ℛ i →
          bracketRightPoly ℛ (f.evalLambda a) b +
            Superalgebra.koszulSign θ i • bracketRightVarPoly ℛ a (f'.evalLambda b) =
              f''.evalOnConfPolyRight ℛ (lambdaBracket ℛ a b)}

/-- Homogeneous conformal quasiderivations of degree `θ`. -/
def qderAt (θ : ZMod 2) : Set (ConformalLinearMap K ℛ ℛ) :=
  {f ∈ ConformalLinearMap.chomGrading ℛ ℛ θ |
    ∃ f' ∈ ConformalLinearMap.chomGrading ℛ ℛ θ,
      ∀ ⦃i : ZMod 2⦄ ⦃a : R⦄ (b : R), a ∈ ℛ i →
        bracketRightPoly ℛ (f.evalLambda a) b +
          Superalgebra.koszulSign θ i • bracketRightVarPoly ℛ a (f.evalLambda b) =
            f'.evalOnConfPolyRight ℛ (lambdaBracket ℛ a b)}

/-- Homogeneous conformal centroids of degree `θ`. -/
def centroidAt (θ : ZMod 2) : Set (ConformalLinearMap K ℛ ℛ) :=
  {f ∈ ConformalLinearMap.chomGrading ℛ ℛ θ |
    ∀ ⦃i : ZMod 2⦄ ⦃a : R⦄ (b : R), a ∈ ℛ i →
      bracketRightPoly ℛ (f.evalLambda a) b =
        Superalgebra.koszulSign θ i • bracketRightVarPoly ℛ a (f.evalLambda b) ∧
      Superalgebra.koszulSign θ i • bracketRightVarPoly ℛ a (f.evalLambda b) =
        f.evalOnConfPolyRight ℛ (lambdaBracket ℛ a b)}

/-- Homogeneous conformal quasicentroids of degree `θ`. -/
def quasicentroidAt (θ : ZMod 2) : Set (ConformalLinearMap K ℛ ℛ) :=
  {f ∈ ConformalLinearMap.chomGrading ℛ ℛ θ |
    ∀ ⦃i : ZMod 2⦄ ⦃a : R⦄ (b : R), a ∈ ℛ i →
      bracketRightPoly ℛ (f.evalLambda a) b =
        Superalgebra.koszulSign θ i • bracketRightVarPoly ℛ a (f.evalLambda b)}

/-- Homogeneous central conformal derivations of degree `θ`. -/
def zderAt (θ : ZMod 2) : Set (ConformalLinearMap K ℛ ℛ) :=
  {f ∈ ConformalLinearMap.chomGrading ℛ ℛ θ |
    ∀ (a b : R),
      bracketRightPoly ℛ (f.evalLambda a) b = 0 ∧
      f.evalOnConfPolyRight ℛ (lambdaBracket ℛ a b) = 0}

/-- The adjoint conformal linear map `ad(a) ∈ Cend(R)` defined by `ad(a)_{(n)}(b) = a_{(n)} b`. -/
def ad (a : R) : ConformalLinearMap K ℛ ℛ where
  nMap n := nProd (K := K) (ℛ := ℛ) n a
  nMap_eventually_zero b := nProd_eventually_zero (K := K) (ℛ := ℛ) a b
  partial_comm n b := by
    have hdecomp_a : proj ℛ 0 a + proj ℛ 1 a = a := proj_zero_add_proj_one ℛ a
    have hdecomp_b : proj ℛ 0 b + proj ℛ 1 b = b := proj_zero_add_proj_one ℛ b
    suffices hhom :
        ∀ ⦃i j : ZMod 2⦄ ⦃x y : R⦄, x ∈ ℛ i → y ∈ ℛ j →
          (Polynomial.X : K[X]) • nProd (K := K) (ℛ := ℛ) n x y -
            nProd (K := K) (ℛ := ℛ) n x ((Polynomial.X : K[X]) • y) =
          if n = 0 then 0 else -((n : K) • nProd (K := K) (ℛ := ℛ) (n - 1) x y) by
      have h00 := hhom (proj_mem ℛ 0 a) (proj_mem ℛ 0 b)
      have h01 := hhom (proj_mem ℛ 0 a) (proj_mem ℛ 1 b)
      have h10 := hhom (proj_mem ℛ 1 a) (proj_mem ℛ 0 b)
      have h11 := hhom (proj_mem ℛ 1 a) (proj_mem ℛ 1 b)
      rw [← hdecomp_a, ← hdecomp_b]
      simp only [map_add, LinearMap.add_apply, smul_add]
      split_ifs at h00 h01 h10 h11 ⊢
      · rw [sub_eq_zero] at h00 h01 h10 h11 ⊢
        rw [h00, h01, h10, h11]
      · rw [sub_eq_iff_eq_add] at h00 h01 h10 h11 ⊢
        rw [h00, h01, h10, h11]
        abel
    intro i j x y hx hy
    obtain ⟨N1, hN1_van, hN1_eq⟩ := nProd_skew (K := K) (ℛ := ℛ) n hx hy
    obtain ⟨N2, hN2_van, hN2_eq⟩ :=
      nProd_skew (K := K) (ℛ := ℛ) n hx (IsEvenTranslation.partial_mem_grading hy)
    obtain ⟨N3, hN3_van, hN3_eq⟩ := nProd_skew (K := K) (ℛ := ℛ) (n - 1) hx hy
    let N := max (max N1 N2) N3 + 1
    have hN1_le : N1 ≤ N :=
      le_trans (le_trans (le_max_left N1 N2) (le_max_left _ N3)) (Nat.le_succ _)
    have hN2_le : N2 ≤ N :=
      le_trans (le_trans (le_max_right N1 N2) (le_max_left _ N3)) (Nat.le_succ _)
    have hN3_le : N3 ≤ N := le_trans (le_max_right _ N3) (Nat.le_succ _)
    have hN1' : nProd (K := K) (ℛ := ℛ) n x y =
        -(Superalgebra.koszulSign i j •
          ∑ k ∈ Finset.range N,
            ((-1 : K) ^ (k + n) * (k.factorial : K)⁻¹) •
              ((Polynomial.X ^ k : K[X]) • nProd (K := K) (ℛ := ℛ) (n + k) y x)) := by
      rw [hN1_eq]
      congr 2
      apply Finset.sum_subset
        (fun _ hk ↦ Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk) hN1_le))
      intro k _ hk_not
      simp only [Finset.mem_range, not_lt] at hk_not
      rw [hN1_van k hk_not, smul_zero, smul_zero]
    have hN2' : nProd (K := K) (ℛ := ℛ) n x ((Polynomial.X : K[X]) • y) =
        -(Superalgebra.koszulSign i j •
          ∑ k ∈ Finset.range N,
            ((-1 : K) ^ (k + n) * (k.factorial : K)⁻¹) •
              ((Polynomial.X ^ k : K[X]) •
                nProd (K := K) (ℛ := ℛ) (n + k) ((Polynomial.X : K[X]) • y) x)) := by
      rw [hN2_eq]
      congr 2
      apply Finset.sum_subset
        (fun _ hk ↦ Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk) hN2_le))
      intro k _ hk_not
      simp only [Finset.mem_range, not_lt] at hk_not
      rw [hN2_van k hk_not, smul_zero, smul_zero]
    rw [hN1', hN2', smul_neg, sub_neg_eq_add,
      smul_comm (Polynomial.X : K[X]) (Superalgebra.koszulSign i j), ← smul_neg, ← smul_add,
      Finset.smul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    have hsum_terms :
        ∑ k ∈ Finset.range N,
          (-((Polynomial.X : K[X]) •
              (((-1 : K) ^ (k + n) * (k.factorial : K)⁻¹) •
                ((Polynomial.X ^ k : K[X]) • nProd (K := K) (ℛ := ℛ) (n + k) y x))) +
            ((-1 : K) ^ (k + n) * (k.factorial : K)⁻¹) •
              ((Polynomial.X ^ k : K[X]) •
                nProd (K := K) (ℛ := ℛ) (n + k) ((Polynomial.X : K[X]) • y) x)) =
        if n = 0 then 0 else
          ((n : K) •
            ∑ k ∈ Finset.range N,
              ((-1 : K) ^ (k + (n - 1)) * (k.factorial : K)⁻¹) •
                ((Polynomial.X ^ k : K[X]) • nProd (K := K) (ℛ := ℛ) (n - 1 + k) y x)) := by
      have hrew : ∀ k ∈ Finset.range N,
          (-((Polynomial.X : K[X]) •
              (((-1 : K) ^ (k + n) * (k.factorial : K)⁻¹) •
                ((Polynomial.X ^ k : K[X]) • nProd (K := K) (ℛ := ℛ) (n + k) y x))) +
            ((-1 : K) ^ (k + n) * (k.factorial : K)⁻¹) •
              ((Polynomial.X ^ k : K[X]) •
                nProd (K := K) (ℛ := ℛ) (n + k) ((Polynomial.X : K[X]) • y) x)) =
          (-(((-1 : K) ^ (k + n) * (k.factorial : K)⁻¹) •
              ((Polynomial.X ^ (k + 1) : K[X]) • nProd (K := K) (ℛ := ℛ) (n + k) y x))) +
          (if n + k = 0 then 0 else
            -((((n + k : ℕ) : K) * (-1 : K) ^ (k + n) * (k.factorial : K)⁻¹) •
              ((Polynomial.X ^ k : K[X]) • nProd (K := K) (ℛ := ℛ) (n + k - 1) y x))) := by
        intro k _
        rw [smul_comm (Polynomial.X : K[X]), ← mul_smul, ← pow_succ',
          partial_nProd (K := K) (ℛ := ℛ) (n + k) y x]
        congr 1
        split_ifs
        · simp
        · have hcomm :
              (Polynomial.X ^ k : K[X]) • (((n + k : ℕ) : K) • ((nProd ℛ (n + k - 1)) y) x) =
                ((n + k : ℕ) : K) • ((Polynomial.X ^ k : K[X]) • ((nProd ℛ (n + k - 1)) y) x) :=
            (smul_comm ((n + k : ℕ) : K) (Polynomial.X ^ k : K[X]) _).symm
          rw [smul_neg, hcomm, smul_neg, smul_smul]
          refine congrArg (fun c : K ↦
            -(c • ((Polynomial.X ^ k : K[X]) • nProd (K := K) (ℛ := ℛ) (n + k - 1) y x))) ?_
          ring
      rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib]
      cases n with
      | zero =>
        simp only [zero_add, ↓reduceIte]
        rw [Finset.sum_range_succ, Finset.sum_range_succ']
        simp only [↓reduceIte, add_zero]
        have htop : nProd (K := K) (ℛ := ℛ) (max (max N1 N2) N3) y x = 0 := by
          simpa using hN1_van (max (max N1 N2) N3) (le_trans (le_max_left _ _) (le_max_left _ _))
        rw [htop, smul_zero, smul_zero, neg_zero, add_zero, ← Finset.sum_add_distrib]
        apply Finset.sum_eq_zero
        intro k _
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel]
        rw [neg_add_eq_sub, sub_eq_zero, ← neg_smul]
        refine congrArg (fun c : K ↦
          c • ((Polynomial.X ^ (k + 1) : K[X]) • nProd (K := K) (ℛ := ℛ) k y x)) ?_
        have hpow : (-1 : K) ^ (k + 1) = -((-1 : K) ^ k) := by
          rw [pow_succ]
          ring
        have hfac : ((k + 1).factorial : K) = ((k + 1 : ℕ) : K) * (k.factorial : K) := by
          exact_mod_cast Nat.factorial_succ k
        have hne1 : ((k + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        have hne2 : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        rw [hpow, hfac]
        field_simp [hne1, hne2]
      | succ n' =>
        have hne : ∀ k : ℕ, n' + 1 + k ≠ 0 := fun _ ↦ by omega
        simp only [hne, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, Finset.smul_sum]
        have hsplit2 :
            (∑ k ∈ Finset.range N,
              -((((n' + 1 + k : ℕ) : K) * (-1 : K) ^ (k + (n' + 1)) * (k.factorial : K)⁻¹) •
                ((Polynomial.X ^ k : K[X]) • nProd (K := K) (ℛ := ℛ) (n' + 1 + k - 1) y x))) =
            (∑ k ∈ Finset.range N,
              -(((k : K) * (-1 : K) ^ (k + (n' + 1)) * (k.factorial : K)⁻¹) •
                ((Polynomial.X ^ k : K[X]) • nProd (K := K) (ℛ := ℛ) (n' + k) y x))) +
            (∑ k ∈ Finset.range N,
              ((n' + 1 : ℕ) : K) •
                (((-1 : K) ^ (k + n') * (k.factorial : K)⁻¹) •
                  ((Polynomial.X ^ k : K[X]) • nProd (K := K) (ℛ := ℛ) (n' + k) y x))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hsub : n' + 1 + k - 1 = n' + k := by omega
          rw [hsub]
          push_cast
          have hpow : (-1 : K) ^ (k + (n' + 1)) = -((-1 : K) ^ (k + n')) := by
            have hidx : k + (n' + 1) = (k + n') + 1 := by omega
            rw [hidx, pow_succ]
            ring
          rw [hpow, smul_smul, ← neg_smul, ← neg_smul, ← add_smul]
          refine congrArg (fun c : K ↦
            c • ((Polynomial.X ^ k : K[X]) • nProd (K := K) (ℛ := ℛ) (n' + k) y x)) ?_
          ring
        rw [hsplit2, ← add_assoc]
        have hcancel :
            (∑ r ∈ Finset.range N,
              (-(((-1 : K) ^ (r + (n' + 1)) * (r.factorial : K)⁻¹) •
                ((Polynomial.X ^ (r + 1) : K[X]) • nProd (K := K) (ℛ := ℛ) (n' + 1 + r) y x)))) +
            (∑ k ∈ Finset.range N,
              -(((k : K) * (-1 : K) ^ (k + (n' + 1)) * (k.factorial : K)⁻¹) •
                ((Polynomial.X ^ k : K[X]) • nProd (K := K) (ℛ := ℛ) (n' + k) y x))) = 0 := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ', Nat.cast_zero, zero_mul, zero_mul,
            zero_smul, neg_zero, add_zero]
          have htop : nProd (K := K) (ℛ := ℛ) (n' + 1 + max (max N1 N2) N3) y x = 0 :=
            hN1_van _ (le_trans (le_max_left _ _) (le_max_left _ _))
          rw [htop, smul_zero, smul_zero, neg_zero, add_zero, ← Finset.sum_add_distrib]
          apply Finset.sum_eq_zero
          intro k _
          have hidx : n' + 1 + k = n' + (k + 1) := by omega
          rw [hidx, neg_add_eq_sub, sub_eq_zero, ← neg_smul]
          refine congrArg (fun c : K ↦
            c • ((Polynomial.X ^ (k + 1) : K[X]) • nProd (K := K) (ℛ := ℛ) (n' + (k + 1)) y x)) ?_
          have hpow : (-1 : K) ^ (k + 1 + (n' + 1)) = -((-1 : K) ^ (k + (n' + 1))) := by
            have hidx2 : k + 1 + (n' + 1) = (k + (n' + 1)) + 1 := by omega
            rw [hidx2, pow_succ]
            ring
          have hfac : ((k + 1).factorial : K) = ((k + 1 : ℕ) : K) * (k.factorial : K) := by
            exact_mod_cast Nat.factorial_succ k
          have hne1 : ((k + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
          have hne2 : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
          rw [hpow, hfac]
          field_simp [hne1, hne2]
        rw [hcancel, zero_add]
    rw [hsum_terms]
    split_ifs with hn0
    · simp
    · simp only [← neg_smul, smul_comm (Superalgebra.koszulSign i j) ((n : K))]
      have hN3' : nProd (K := K) (ℛ := ℛ) (n - 1) x y =
          -(Superalgebra.koszulSign i j •
            ∑ k ∈ Finset.range N,
              ((-1 : K) ^ (k + (n - 1)) * (k.factorial : K)⁻¹) •
                ((Polynomial.X ^ k : K[X]) • nProd (K := K) (ℛ := ℛ) (n - 1 + k) y x)) := by
        rw [hN3_eq]
        congr 2
        apply Finset.sum_subset
          (fun _ hk ↦ Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk) hN3_le))
        intro k _ hk_not
        simp only [Finset.mem_range, not_lt] at hk_not
        rw [hN3_van k hk_not, smul_zero, smul_zero]
      rw [hN3', smul_neg, neg_smul, neg_neg]

@[simp, grind =]
theorem ad_nMap (a : R) (n : ℕ) (b : R) :
    (ad ℛ a).nMap n b = nProd (K := K) (ℛ := ℛ) n a b := by
  simp [ad]

@[simp, grind =]
theorem ad_evalLambda (a b : R) :
    (ad ℛ a).evalLambda b = lambdaBracket ℛ a b := by
  ext n
  simp

/-- The `K[X]`-linear adjoint map `ad : R →ₗ[K[X]] Cend(R)`. -/
noncomputable def adHom : R →ₗ[K[X]] ConformalLinearMap K ℛ ℛ where
  toFun := ad ℛ
  map_add' a b := ConformalLinearMap.ext fun n c ↦ by simp
  map_smul' p a := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [RingHom.id_apply] at hp hq ⊢
      rw [add_smul, add_smul, ← hp, ← hq]
      exact ConformalLinearMap.ext fun n b ↦ by simp
    | monomial k c =>
      simp only [RingHom.id_apply]
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      suffices hX : ∀ (r : ℕ) (x : R),
          ad ℛ ((Polynomial.X ^ r : K[X]) • x) = (Polynomial.X ^ r : K[X]) • ad ℛ x by
        have hC1 : (Polynomial.C c : K[X]) • ((Polynomial.X ^ k : K[X]) • a) =
            c • ((Polynomial.X ^ k : K[X]) • a) := algebraMap_smul K[X] c _
        have hC2 : (Polynomial.C c : K[X]) • ((Polynomial.X ^ k : K[X]) • ad ℛ a) =
            c • ((Polynomial.X ^ k : K[X]) • ad ℛ a) := algebraMap_smul K[X] c _
        rw [mul_smul, mul_smul, hC1, hC2, ← hX k a]
        exact ConformalLinearMap.ext fun n b ↦ by simp
      intro r
      induction r with
      | zero => intro x; simp
      | succ r ihr =>
        intro x
        rw [pow_succ', mul_smul, mul_smul, ← ihr x]
        exact ConformalLinearMap.ext fun n b ↦ by
          simp [partial_nProd (K := K) (ℛ := ℛ)]

/-- The kernel of `adHom : R →ₗ[K[X]] Cend(R)` equals `center ℛ`. -/
theorem ker_adHom : LinearMap.ker (adHom ℛ) = center ℛ := by
  ext a
  simp only [LinearMap.mem_ker, adHom, LinearMap.coe_mk, AddHom.coe_mk, mem_center_iff]
  refine ⟨fun h n b ↦ ?_, fun h ↦ ConformalLinearMap.ext fun n b ↦ h n b⟩
  exact DFunLike.congr_fun (congrArg (fun f : ConformalLinearMap K ℛ ℛ ↦ f.nMap n) h) b

end BracketAndDerivations

end LieConformalSuperalgebra
