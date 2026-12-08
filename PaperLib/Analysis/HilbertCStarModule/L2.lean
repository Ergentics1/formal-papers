/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.KasparovAssembly.Adjointable.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.Module.Constructions

import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Infinite $\ell^2$-Direct Sums of Hilbert `C*`-Modules

This module constructs the $\ell^2$-direct sum `CStarModule.L2 I A E` for an arbitrary index
type `I` and a Hilbert `C*`-module `E` over a (possibly non-unital) complex $C^*$-algebra `A`.

* Elements of `L2 I A E` are functions `x : I → E` such that `fun i ↦ ⟪x i, x i⟫_A` is
  unconditionally summable in `A`.
* Equipping `L2 I A E` with pointwise operations and `⟪x, y⟫_A := ∑' i, ⟪x i, y i⟫_A` makes it a
  `CStarModule A (L2 I A E)` that is complete whenever `E` is complete (`CompleteSpace`).
* Canonical coordinate inclusions (`L2.single`) and evaluations (`L2.evalCLM`), unconditional
  expansion (`L2.hasSum_single`), and the bundled adjointable analysis/synthesis operators
  (`L2.ofBessel`) induced by any $\mathcal{A}$-Bessel family `T : I → AdjointableMap A E F`.

## Main declarations

* `CStarModule.L2`: the $\ell^2$-direct sum of `E` over `I`.
* `CStarModule.L2.instCStarModule`, `CStarModule.L2.instNormedAddCommGroup`,
  `CStarModule.L2.instNormedSpace`, `CStarModule.L2.instCompleteSpace`.
* `CStarModule.L2.single`, `CStarModule.L2.evalCLM`, `CStarModule.L2.hasSum_single`.
* `CStarModule.L2.ofBessel`, `CStarModule.L2.hasSum_ofBessel_adjoint`,
  `CStarModule.L2.hasSum_ofBessel_comp_adjoint`.
-/

@[expose] public section

open scoped ComplexOrder CStarAlgebra InnerProductSpace WithCStarModule
open Filter Topology

namespace CStarModule

/-- The $\ell^2$-direct sum `ℓ²(I, E)` of copies of a Hilbert `C*`-module `E` over `A`:
families `toFun : I → E` whose squared inner-product series `∑' i, ⟪toFun i, toFun i⟫_A`
converges unconditionally in norm in `A`. -/
structure L2 (I A E : Type*) [TopologicalSpace A] [AddCommMonoid A] [Inner A E] where
  /-- Underlying `I`-indexed family of vectors in `E`. -/
  toFun : I → E
  /-- Unconditional norm convergence of `∑' i, ⟪toFun i, toFun i⟫_A` in `A`. -/
  summable_inner : Summable fun i ↦ ⟪toFun i, toFun i⟫_A

namespace L2

section CoreAux

variable {I A E : Type*} [TopologicalSpace A] [AddCommMonoid A] [Inner A E]

instance : CoeFun (L2 I A E) (fun _ ↦ I → E) where coe := toFun

@[ext]
lemma ext {x y : L2 I A E} (h : ∀ i, x i = y i) : x = y := by
  cases x; cases y; congr; exact funext h

end CoreAux

section CauchySchwarzAux

variable {I A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]

/-- Finite-sum Cauchy–Schwarz inequality in `E` via the finite product `CStarModule`. -/
lemma norm_finset_sum_inner_le (s : Finset I) (u v : I → E) :
    ‖∑ i ∈ s, ⟪u i, v i⟫_A‖ ≤
      Real.sqrt ‖∑ i ∈ s, ⟪u i, u i⟫_A‖ * Real.sqrt ‖∑ i ∈ s, ⟪v i, v i⟫_A‖ := by
  let uf : C⋆ᵐᵒᵈ(A, Π _ : s, E) := (WithCStarModule.equiv A _).symm fun j ↦ u j.1
  let vf : C⋆ᵐᵒᵈ(A, Π _ : s, E) := (WithCStarModule.equiv A _).symm fun j ↦ v j.1
  have hcs := CStarModule.norm_inner_le (A := A) C⋆ᵐᵒᵈ(A, Π _ : s, E) (x := uf) (y := vf)
  have hinner : ⟪uf, vf⟫_A = ∑ i ∈ s, ⟪u i, v i⟫_A := by
    rw [WithCStarModule.pi_inner]
    simpa [uf, vf] using Finset.sum_attach s (fun i ↦ ⟪u i, v i⟫_A)
  have hu_norm : ‖uf‖ = Real.sqrt ‖∑ i ∈ s, ⟪u i, u i⟫_A‖ := by
    rw [WithCStarModule.pi_norm]
    congr 2
    simpa [uf] using Finset.sum_attach s (fun i ↦ ⟪u i, u i⟫_A)
  have hv_norm : ‖vf‖ = Real.sqrt ‖∑ i ∈ s, ⟪v i, v i⟫_A‖ := by
    rw [WithCStarModule.pi_norm]
    congr 2
    simpa [vf] using Finset.sum_attach s (fun i ↦ ⟪v i, v i⟫_A)
  rwa [hinner, hu_norm, hv_norm] at hcs

/-- Unconditional summability of `i ↦ ⟪x i, y i⟫_A` for `x, y : L2 I A E`. -/
lemma summable_inner_cross (x y : L2 I A E) : Summable fun i ↦ ⟪x i, y i⟫_A := by
  rw [summable_iff_vanishing_norm]
  intro ε hε
  obtain ⟨s₂, hs₂⟩ := summable_iff_vanishing_norm.mp y.summable_inner 1 one_pos
  let Ky : ℝ := ‖∑ i ∈ s₂, ⟪y i, y i⟫_A‖ + 1
  have hy_all : ∀ t : Finset I, ‖∑ i ∈ t, ⟪y i, y i⟫_A‖ ≤ Ky := by
    intro t
    classical
    have hsplit : ∑ i ∈ t, ⟪y i, y i⟫_A =
        ∑ i ∈ t \ s₂, ⟪y i, y i⟫_A + ∑ i ∈ t ∩ s₂, ⟪y i, y i⟫_A := by
      rw [← Finset.sum_union (Finset.disjoint_of_subset_right Finset.inter_subset_right
        Finset.sdiff_disjoint), Finset.sdiff_union_inter]
    have h1 : ∑ i ∈ t ∩ s₂, ⟪y i, y i⟫_A ≤ ∑ i ∈ s₂, ⟪y i, y i⟫_A :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        fun _ _ _ ↦ inner_self_nonneg
    have h1_nn : 0 ≤ ∑ i ∈ t ∩ s₂, ⟪y i, y i⟫_A := Finset.sum_nonneg fun _ _ ↦ inner_self_nonneg
    have hn1 : ‖∑ i ∈ t ∩ s₂, ⟪y i, y i⟫_A‖ ≤ ‖∑ i ∈ s₂, ⟪y i, y i⟫_A‖ :=
      CStarAlgebra.norm_le_norm_of_le_of_nonneg h1 h1_nn
    have hn2 : ‖∑ i ∈ t \ s₂, ⟪y i, y i⟫_A‖ < 1 := hs₂ (t \ s₂) Finset.sdiff_disjoint
    calc ‖∑ i ∈ t, ⟪y i, y i⟫_A‖
        ≤ ‖∑ i ∈ t \ s₂, ⟪y i, y i⟫_A‖ + ‖∑ i ∈ t ∩ s₂, ⟪y i, y i⟫_A‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ ≤ Ky := by linarith
  let M' : ℝ := Real.sqrt Ky + 1
  have hM' : 0 < M' := by positivity
  obtain ⟨s₁', hs₁'⟩ := summable_iff_vanishing_norm.mp x.summable_inner ((ε / (2 * M')) ^ 2)
    (by positivity)
  refine ⟨s₁', fun t ht ↦ ?_⟩
  have hcs := norm_finset_sum_inner_le (A := A) t x y
  have hx_lt : Real.sqrt ‖∑ i ∈ t, ⟪x i, x i⟫_A‖ < ε / (2 * M') := by
    rw [Real.sqrt_lt' (by positivity)]
    exact hs₁' t ht
  have hy_le : Real.sqrt ‖∑ i ∈ t, ⟪y i, y i⟫_A‖ ≤ M' :=
    (Real.sqrt_le_sqrt (hy_all t)).trans (by linarith)
  calc ‖∑ i ∈ t, ⟪x i, y i⟫_A‖
      ≤ Real.sqrt ‖∑ i ∈ t, ⟪x i, x i⟫_A‖ * Real.sqrt ‖∑ i ∈ t, ⟪y i, y i⟫_A‖ := hcs
    _ ≤ (ε / (2 * M')) * M' := by gcongr
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

end CauchySchwarzAux

section AlgebraicOps

variable {I A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]

instance : Zero (L2 I A E) where
  zero := ⟨0, by simp⟩

instance : Neg (L2 I A E) where
  neg x := ⟨fun i ↦ -x i, by simpa using x.summable_inner⟩

instance : SMul ℕ (L2 I A E) where
  smul n x := ⟨fun i ↦ n • x i, by
    have hfun : (fun i ↦ ⟪n • x i, n • x i⟫_A) = fun i ↦ (n * n) • ⟪x i, x i⟫_A := by
      ext i
      simp only [← Nat.cast_smul_eq_nsmul ℂ, inner_smul_left_complex,
        inner_smul_right_complex, star_natCast, smul_smul, ← Nat.cast_mul]
    rw [hfun]
    exact x.summable_inner.const_smul (n * n)⟩

instance : SMul ℤ (L2 I A E) where
  smul n x := ⟨fun i ↦ n • x i, by
    have hfun : (fun i ↦ ⟪n • x i, n • x i⟫_A) = fun i ↦ (n * n) • ⟪x i, x i⟫_A := by
      ext i
      simp only [← Int.cast_smul_eq_zsmul ℂ, inner_smul_left_complex,
        inner_smul_right_complex, star_intCast, smul_smul, ← Int.cast_mul]
    rw [hfun]
    exact x.summable_inner.const_smul (n * n)⟩

instance : SMul ℂ (L2 I A E) where
  smul c x := ⟨fun i ↦ c • x i, by
    have hfun : (fun i ↦ ⟪c • x i, c • x i⟫_A) =
        fun i ↦ (star c * c) • ⟪x i, x i⟫_A := by
      ext i
      simp only [inner_smul_left_complex, inner_smul_right_complex, smul_smul]
      rw [mul_comm c (star c)]
    rw [hfun]
    exact x.summable_inner.const_smul (star c * c)⟩

instance : SMul A (L2 I A E) where
  smul a x := ⟨fun i ↦ a • x i, by
    let φ : A →L[ℂ] A := (ContinuousLinearMap.mul ℂ A a).comp
      ((ContinuousLinearMap.mul ℂ A).flip (star a))
    have hfun : (fun i ↦ ⟪a • x i, a • x i⟫_A) = fun i ↦ φ ⟪x i, x i⟫_A := by
      ext i
      simp [φ, inner_op_smul_left, inner_op_smul_right]
    rw [hfun]
    exact (φ.hasSum x.summable_inner.hasSum).summable⟩

@[simp, grind =] lemma zero_apply (i : I) : (0 : L2 I A E) i = 0 := rfl

@[simp, grind =] lemma neg_apply (x : L2 I A E) (i : I) : (-x) i = -x i := rfl

@[simp, grind =] lemma smul_complex_apply (c : ℂ) (x : L2 I A E) (i : I) :
    (c • x) i = c • x i := rfl

@[simp, grind =] lemma smul_op_apply (a : A) (x : L2 I A E) (i : I) :
    (a • x) i = a • x i := rfl

noncomputable instance : Inner A (L2 I A E) where
  inner x y := ∑' i, ⟪x i, y i⟫_A

lemma inner_eq_tsum (x y : L2 I A E) : ⟪x, y⟫_A = ∑' i, ⟪x i, y i⟫_A := rfl

noncomputable instance : Norm (L2 I A E) where
  norm x := Real.sqrt ‖⟪x, x⟫_A‖

lemma norm_def (x : L2 I A E) : ‖x‖ = Real.sqrt ‖∑' i, ⟪x i, x i⟫_A‖ := rfl

end AlgebraicOps

section BasicInstances

variable {I A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]

instance : Add (L2 I A E) where
  add x y := ⟨fun i ↦ x i + y i, by
    have hfun : (fun i ↦ ⟪x i + y i, x i + y i⟫_A) =
        fun i ↦ (⟪x i, x i⟫_A + ⟪x i, y i⟫_A) + (⟪y i, x i⟫_A + ⟪y i, y i⟫_A) := by
      ext i
      simp only [inner_add_left, inner_add_right]
      abel
    rw [hfun]
    exact (x.summable_inner.add (summable_inner_cross x y)).add
      ((summable_inner_cross y x).add y.summable_inner)⟩

instance : Sub (L2 I A E) where
  sub x y := ⟨fun i ↦ x i - y i, by
    have hfun : (fun i ↦ ⟪x i - y i, x i - y i⟫_A) =
        fun i ↦ (⟪x i, x i⟫_A - ⟪x i, y i⟫_A) - (⟪y i, x i⟫_A - ⟪y i, y i⟫_A) := by
      ext i
      simp only [inner_sub_left, inner_sub_right]
      abel
    rw [hfun]
    exact (x.summable_inner.sub (summable_inner_cross x y)).sub
      ((summable_inner_cross y x).sub y.summable_inner)⟩

@[simp, grind =] lemma add_apply (x y : L2 I A E) (i : I) : (x + y) i = x i + y i := rfl

@[simp, grind =] lemma sub_apply (x y : L2 I A E) (i : I) : (x - y) i = x i - y i := rfl

instance instAddCommGroup : AddCommGroup (L2 I A E) :=
  Function.Injective.addCommGroup (toFun : L2 I A E → I → E)
    (fun _ _ h ↦ ext fun i ↦ congr_fun h i)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModuleComplex : Module ℂ (L2 I A E) where
  smul := (· • ·)
  one_smul x := ext fun i ↦ one_smul ℂ (x i)
  mul_smul c₁ c₂ x := ext fun i ↦ mul_smul c₁ c₂ (x i)
  smul_zero c := ext fun _ ↦ smul_zero c
  smul_add c x y := ext fun i ↦ smul_add c (x i) (y i)
  add_smul c₁ c₂ x := ext fun i ↦ add_smul c₁ c₂ (x i)
  zero_smul x := ext fun i ↦ zero_smul ℂ (x i)

private lemma inner_coord_le_inner (x : L2 I A E) (i₀ : I) : ⟪x i₀, x i₀⟫_A ≤ ⟪x, x⟫_A := by
  rw [← sub_nonneg, inner_eq_tsum]
  have hlim : Tendsto (fun s : Finset I ↦ (∑ i ∈ s, ⟪x i, x i⟫_A) - ⟪x i₀, x i₀⟫_A)
      atTop (𝓝 ((∑' i, ⟪x i, x i⟫_A) - ⟪x i₀, x i₀⟫_A)) :=
    Filter.Tendsto.sub x.summable_inner.hasSum tendsto_const_nhds
  refine CStarAlgebra.isClosed_nonneg.mem_of_tendsto hlim ?_
  filter_upwards [Filter.eventually_ge_atTop ({i₀} : Finset I)] with s hs
  rw [sub_nonneg]
  exact Finset.single_le_sum (fun _ _ ↦ inner_self_nonneg) (hs (Finset.mem_singleton_self i₀))

noncomputable instance instCStarModule : CStarModule A (L2 I A E) where
  inner_add_right {x y z} := by
    change ∑' i, ⟪x i, y i + z i⟫_A = (∑' i, ⟪x i, y i⟫_A) + ∑' i, ⟪x i, z i⟫_A
    simp_rw [inner_add_right]
    exact (summable_inner_cross x y).tsum_add (summable_inner_cross x z)
  inner_self_nonneg {x} :=
    IsClosed.mem_of_tendsto CStarAlgebra.isClosed_nonneg x.summable_inner.hasSum
      (Eventually.of_forall fun s ↦ Finset.sum_nonneg fun _ _ ↦ inner_self_nonneg)
  inner_self {x} := by
    refine ⟨fun hx ↦ ext fun i ↦ ?_, fun h ↦ ?_⟩
    · have h0 : ⟪x i, x i⟫_A = 0 :=
        le_antisymm ((inner_coord_le_inner x i).trans_eq hx) inner_self_nonneg
      exact inner_self.mp h0
    · subst h
      change ∑' i, ⟪(0 : L2 I A E) i, (0 : L2 I A E) i⟫_A = 0
      simp
  inner_op_smul_right {a x y} := by
    change ∑' i, ⟪x i, a • y i⟫_A = a * ∑' i, ⟪x i, y i⟫_A
    simp_rw [inner_op_smul_right]
    exact ((ContinuousLinearMap.mul ℂ A a).hasSum (summable_inner_cross x y).hasSum).tsum_eq
  inner_smul_right_complex {z x y} := by
    change ∑' i, ⟪x i, (z • y) i⟫_A = z • ∑' i, ⟪x i, y i⟫_A
    simp only [smul_complex_apply, inner_smul_right_complex]
    exact (summable_inner_cross x y).tsum_const_smul z
  star_inner x y := by
    change star (∑' i, ⟪x i, y i⟫_A) = ∑' i, ⟪y i, x i⟫_A
    have hlim : Tendsto (fun s : Finset I ↦ star (∑ i ∈ s, ⟪x i, y i⟫_A))
        atTop (𝓝 (star (∑' i, ⟪x i, y i⟫_A))) :=
      continuous_star.continuousAt.tendsto.comp (summable_inner_cross x y).hasSum
    have hlim2 : HasSum (fun i ↦ ⟪y i, x i⟫_A) (star (∑' i, ⟪x i, y i⟫_A)) := by
      simpa only [HasSum, SummationFilter.unconditional_filter, star_sum, star_inner] using hlim
    exact hlim2.tsum_eq.symm
  norm_eq_sqrt_norm_inner_self _ := rfl

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (L2 I A E) :=
  NormedAddCommGroup.ofCore (CStarModule.normedSpaceCore A)

noncomputable instance instNormedSpace : NormedSpace ℂ (L2 I A E) :=
  NormedSpace.ofCore (CStarModule.normedSpaceCore A)

/-- Coordinate norm bound `‖x i‖ ≤ ‖x‖` in `L2 I A E`. -/
lemma norm_apply_le (x : L2 I A E) (i : I) : ‖x i‖ ≤ ‖x‖ := by
  refine (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2
  rw [CStarModule.norm_sq_eq A (x := x i), CStarModule.norm_sq_eq A (x := x)]
  exact CStarAlgebra.norm_le_norm_of_le_of_nonneg (inner_coord_le_inner x i)
    (inner_self_nonneg (A := A))

end BasicInstances

section SingleAndEval

variable {I A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]

/-- Canonical coordinate inclusion `L2.single i x` placing `x : E` at index `i : I`. -/
noncomputable def single [DecidableEq I] (i : I) (x : E) : L2 I A E :=
  ⟨Pi.single i x, summable_of_ne_finset_zero (s := {i}) fun j hj ↦ by
    have hji : j ≠ i := by simpa using hj
    simp [Pi.single_eq_of_ne hji]⟩

@[simp, grind =]
lemma single_apply_self [DecidableEq I] (i : I) (x : E) : single (A := A) i x i = x := by
  simp [single]

@[simp, grind =]
lemma single_apply_of_ne [DecidableEq I] {i j : I} (h : j ≠ i) (x : E) :
    single (A := A) i x j = 0 := by
  simp [single, Pi.single_eq_of_ne h]

@[simp, grind =]
lemma inner_single_right [DecidableEq I] (x : L2 I A E) (i : I) (y : E) :
    ⟪x, single (A := A) i y⟫_A = ⟪x i, y⟫_A := by
  rw [inner_eq_tsum, tsum_eq_single i]
  · simp
  · intro j hj; simp [single, Pi.single_eq_of_ne hj]

variable [StarOrderedRing A]

@[simp, grind =]
lemma norm_single [DecidableEq I] (i : I) (x : E) : ‖single (A := A) i x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), CStarModule.norm_sq_eq A,
    CStarModule.norm_sq_eq A, inner_eq_tsum]
  have hsum : ∑' j, ⟪single (A := A) i x j, single (A := A) i x j⟫_A = ⟪x, x⟫_A := by
    rw [tsum_eq_single i]
    · simp
    · intro j hj; simp [single, Pi.single_eq_of_ne hj]
  rw [hsum]

@[simp, grind =]
lemma inner_single_left [DecidableEq I] (i : I) (y : E) (x : L2 I A E) :
    ⟪single (A := A) i y, x⟫_A = ⟪y, x i⟫_A := by
  rw [← star_inner (A := A) x (single (A := A) i y), inner_single_right, star_inner]

/-- Canonical coordinate inclusion `L2.singleCLM i : E →L[ℂ] L2 I A E`. -/
noncomputable def singleCLM [DecidableEq I] (i : I) : E →L[ℂ] L2 I A E where
  toFun := single (A := A) i
  map_add' x y := ext fun j ↦ by by_cases h : j = i <;> simp [h]
  map_smul' c x := ext fun j ↦ by
    change (single (A := A) i (c • x)) j = (c • single (A := A) i x) j
    by_cases h : j = i <;> simp [h]
  cont := by
    refine Isometry.continuous (Isometry.of_dist_eq fun x y ↦ ?_)
    simp only [dist_eq_norm, ← norm_single (I := I) (A := A) i (x - y)]
    congr 1; ext j; by_cases h : j = i <;> simp [h]

@[simp, grind =]
lemma singleCLM_apply [DecidableEq I] (i : I) (x : E) :
    singleCLM (I := I) (A := A) i x = single (A := A) i x := rfl

/-- Coordinate evaluation `L2.evalCLM i : L2 I A E →L[ℂ] E`. -/
noncomputable def evalCLM (i : I) : L2 I A E →L[ℂ] E :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x i
      map_add' := fun x y ↦ add_apply x y i
      map_smul' := fun c x ↦ smul_complex_apply c x i }
    1 fun x ↦ by simpa using norm_apply_le x i

@[simp, grind =]
lemma evalCLM_apply (i : I) (x : L2 I A E) : evalCLM (I := I) (A := A) i x = x i := rfl

/-- Unconditional coordinate expansion `HasSum (fun i ↦ single i (x i)) x` in `L2 I A E`. -/
theorem hasSum_single [DecidableEq I] (x : L2 I A E) :
    HasSum (fun i ↦ single (A := A) i (x i)) x := by
  simp only [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨s₀, hs₀⟩ := summable_iff_vanishing_norm.mp x.summable_inner ((ε / 2) ^ 2) (by positivity)
  have hsum_apply : ∀ (t : Finset I) (j : I),
      (∑ i ∈ t, single (A := A) i (x i)) j = ∑ i ∈ t, single (A := A) i (x i) j := by
    intro t j
    induction t using Finset.induction with
    | empty => simp
    | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]
  refine ⟨s₀, fun s hs ↦ ?_⟩
  have hsub_coord : ∀ j : I, (x - ∑ i ∈ s, single (A := A) i (x i)) j =
      if j ∈ s then 0 else x j := by
    intro j
    rw [sub_apply, hsum_apply s j]
    by_cases hj : j ∈ s
    · simp only [hj, ↓reduceIte]
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj; simp [single_apply_of_ne (Ne.symm hbj)]
      · intro hnot; exact absurd hj hnot
    · simp only [hj, ↓reduceIte]
      rw [Finset.sum_eq_zero]
      · simp
      · intro b hb; rw [single_apply_of_ne]; rintro rfl; exact hj hb
  have hnorm_sub : ‖x - ∑ i ∈ s, single (A := A) i (x i)‖ < ε := by
    rw [← Real.sqrt_sq hε.le, CStarModule.norm_eq_sqrt_norm_inner_self (A := A)]
    refine Real.sqrt_lt_sqrt (norm_nonneg _) ?_
    rw [inner_eq_tsum]
    have hvan : ∀ t : Finset I, Disjoint t s → ‖∑ i ∈ t, ⟪x i, x i⟫_A‖ < (ε / 2) ^ 2 :=
      fun t ht ↦ hs₀ t (ht.mono_right hs)
    have hlim : Tendsto (fun t : Finset I ↦
        ‖∑ i ∈ t, ⟪(x - ∑ k ∈ s, single (A := A) k (x k)) i,
          (x - ∑ k ∈ s, single (A := A) k (x k)) i⟫_A‖)
        atTop (𝓝 ‖∑' i, ⟪(x - ∑ k ∈ s, single (A := A) k (x k)) i,
          (x - ∑ k ∈ s, single (A := A) k (x k)) i⟫_A‖) :=
      continuous_norm.continuousAt.tendsto.comp
        (x - ∑ k ∈ s, single (A := A) k (x k)).summable_inner.hasSum
    have hle : ‖∑' i, ⟪(x - ∑ k ∈ s, single (A := A) k (x k)) i,
          (x - ∑ k ∈ s, single (A := A) k (x k)) i⟫_A‖ ≤ (ε / 2) ^ 2 := by
      refine le_of_tendsto hlim ?_
      refine Eventually.of_forall fun t ↦ ?_
      have hrewrite : ∑ i ∈ t, ⟪(x - ∑ k ∈ s, single (A := A) k (x k)) i,
            (x - ∑ k ∈ s, single (A := A) k (x k)) i⟫_A =
          ∑ i ∈ t \ s, ⟪x i, x i⟫_A := by
        classical
        have hsplit : ∑ i ∈ t, ⟪(x - ∑ k ∈ s, single (A := A) k (x k)) i,
              (x - ∑ k ∈ s, single (A := A) k (x k)) i⟫_A =
            ∑ i ∈ t \ s, ⟪(x - ∑ k ∈ s, single (A := A) k (x k)) i,
              (x - ∑ k ∈ s, single (A := A) k (x k)) i⟫_A +
            ∑ i ∈ t ∩ s, ⟪(x - ∑ k ∈ s, single (A := A) k (x k)) i,
              (x - ∑ k ∈ s, single (A := A) k (x k)) i⟫_A := by
          rw [← Finset.sum_union (Finset.disjoint_of_subset_right Finset.inter_subset_right
            Finset.sdiff_disjoint), Finset.sdiff_union_inter]
        have hzero : ∑ i ∈ t ∩ s, ⟪(x - ∑ k ∈ s, single (A := A) k (x k)) i,
              (x - ∑ k ∈ s, single (A := A) k (x k)) i⟫_A = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          rw [hsub_coord i]
          simp [(Finset.mem_inter.mp hi).2]
        rw [hsplit, hzero, add_zero]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [hsub_coord i]
        simp [(Finset.mem_sdiff.mp hi).2]
      rw [hrewrite]
      exact (hvan (t \ s) Finset.sdiff_disjoint).le
    refine hle.trans_lt ?_
    nlinarith
  simpa only [dist_eq_norm, norm_sub_rev] using hnorm_sub

private lemma norm_finset_sum_sub_le (u v : L2 I A E) (t : Finset I) :
    ‖∑ i ∈ t, ⟪u i - v i, u i - v i⟫_A‖ ≤ ‖u - v‖ ^ 2 := by
  have hfin : ∑ i ∈ t, ⟪u i - v i, u i - v i⟫_A ≤ ⟪u - v, u - v⟫_A := by
    rw [inner_eq_tsum, ← sub_nonneg]
    have hlim : Tendsto
        (fun s : Finset I ↦ (∑ i ∈ s, ⟪(u - v) i, (u - v) i⟫_A) -
          ∑ i ∈ t, ⟪u i - v i, u i - v i⟫_A)
        atTop (𝓝 ((∑' i, ⟪(u - v) i, (u - v) i⟫_A) - ∑ i ∈ t, ⟪u i - v i, u i - v i⟫_A)) :=
      Filter.Tendsto.sub (u - v).summable_inner.hasSum tendsto_const_nhds
    refine CStarAlgebra.isClosed_nonneg.mem_of_tendsto hlim ?_
    filter_upwards [Filter.eventually_ge_atTop t] with s hts
    rw [sub_nonneg]
    exact Finset.sum_le_sum_of_subset_of_nonneg hts fun _ _ _ ↦ inner_self_nonneg
  have hnn : 0 ≤ ∑ i ∈ t, ⟪u i - v i, u i - v i⟫_A :=
    Finset.sum_nonneg fun _ _ ↦ inner_self_nonneg
  rw [CStarModule.norm_sq_eq A]
  exact CStarAlgebra.norm_le_norm_of_le_of_nonneg hfin hnn

end SingleAndEval

section CompletenessAndOps

variable {I A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E] [CompleteSpace E]

/-- Completeness of `L2 I A E` whenever `E` is complete. -/
noncomputable instance instCompleteSpace : CompleteSpace (L2 I A E) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcoord : ∀ i : I, CauchySeq (fun n ↦ u n i) := by
    intro i
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    exact ⟨N, fun m hm n hn ↦ by
      have hlt : dist (u m) (u n) < ε := hN m hm n hn
      rw [dist_eq_norm] at hlt ⊢
      exact (norm_apply_le (u m - u n) i).trans_lt hlt⟩
  choose y hy using fun i ↦ cauchySeq_tendsto_of_complete (hcoord i)
  have htail_bd : ∀ (N : ℕ) (δ : ℝ), (∀ m ≥ N, ‖u N - u m‖ < δ) →
      ∀ t : Finset I, Real.sqrt ‖∑ i ∈ t, ⟪u N i - y i, u N i - y i⟫_A‖ ≤ δ := by
    intro N δ hδ t
    have hm_lim : Tendsto (fun m ↦ Real.sqrt ‖∑ i ∈ t, ⟪u N i - u m i, u N i - u m i⟫_A‖)
        atTop (𝓝 (Real.sqrt ‖∑ i ∈ t, ⟪u N i - y i, u N i - y i⟫_A‖)) := by
      refine Real.continuous_sqrt.continuousAt.tendsto.comp
        (continuous_norm.continuousAt.tendsto.comp ?_)
      refine tendsto_finsetSum t fun i _ ↦ ?_
      have hsub : Tendsto (fun m ↦ u N i - u m i) atTop (𝓝 (u N i - y i)) :=
        tendsto_const_nhds.sub (hy i)
      have hin : Continuous (fun z : E ↦ ⟪z, z⟫_A) :=
        CStarModule.continuous_inner.comp (continuous_id.prodMk continuous_id)
      exact (hin.tendsto _).comp hsub
    refine le_of_tendsto hm_lim ?_
    filter_upwards [Filter.eventually_ge_atTop N] with m hm
    have hnorm_le := norm_finset_sum_sub_le (u N) (u m) t
    calc Real.sqrt ‖∑ i ∈ t, ⟪u N i - u m i, u N i - u m i⟫_A‖
        ≤ Real.sqrt (‖u N - u m‖ ^ 2) := Real.sqrt_le_sqrt hnorm_le
      _ = ‖u N - u m‖ := Real.sqrt_sq (norm_nonneg _)
      _ ≤ δ := (hδ m hm).le
  have hy_sum : Summable fun i ↦ ⟪y i, y i⟫_A := by
    rw [summable_iff_vanishing_norm]
    intro ε hε
    let δ : ℝ := Real.sqrt ε / 4
    have hδ_pos : 0 < δ := by positivity
    rw [Metric.cauchySeq_iff] at hu
    obtain ⟨N, hN⟩ := hu δ hδ_pos
    obtain ⟨s₀, hs₀⟩ := summable_iff_vanishing_norm.mp (u N).summable_inner (δ ^ 2)
      (by positivity)
    refine ⟨s₀, fun t ht ↦ ?_⟩
    have hdiff_bd : Real.sqrt ‖∑ i ∈ t, ⟪u N i - y i, u N i - y i⟫_A‖ ≤ δ :=
      htail_bd N δ (fun m hm ↦ by simpa only [dist_eq_norm] using hN N le_rfl m hm) t
    have huN_bd : Real.sqrt ‖∑ i ∈ t, ⟪u N i, u N i⟫_A‖ < δ := by
      rw [Real.sqrt_lt' hδ_pos]
      exact hs₀ t ht
    let uy : C⋆ᵐᵒᵈ(A, Π _ : t, E) := (WithCStarModule.equiv A _).symm fun j ↦ u N j.1 - y j.1
    let u0 : C⋆ᵐᵒᵈ(A, Π _ : t, E) := (WithCStarModule.equiv A _).symm fun j ↦ u N j.1
    let y0 : C⋆ᵐᵒᵈ(A, Π _ : t, E) := (WithCStarModule.equiv A _).symm fun j ↦ y j.1
    have hy0_eq : y0 = u0 - uy :=
      (WithCStarModule.equiv A _).injective (funext fun j ↦ by simp [y0, u0, uy])
    have hy0_norm : ‖y0‖ = Real.sqrt ‖∑ i ∈ t, ⟪y i, y i⟫_A‖ := by
      rw [WithCStarModule.pi_norm]; congr 2
      simpa [y0] using Finset.sum_attach t (fun i ↦ ⟪y i, y i⟫_A)
    have hu0_norm : ‖u0‖ = Real.sqrt ‖∑ i ∈ t, ⟪u N i, u N i⟫_A‖ := by
      rw [WithCStarModule.pi_norm]; congr 2
      simpa [u0] using Finset.sum_attach t (fun i ↦ ⟪u N i, u N i⟫_A)
    have huy_norm : ‖uy‖ = Real.sqrt ‖∑ i ∈ t, ⟪u N i - y i, u N i - y i⟫_A‖ := by
      rw [WithCStarModule.pi_norm]; congr 2
      simpa [uy] using Finset.sum_attach t (fun i ↦ ⟪u N i - y i, u N i - y i⟫_A)
    have htri : Real.sqrt ‖∑ i ∈ t, ⟪y i, y i⟫_A‖ ≤ 2 * δ := by
      calc Real.sqrt ‖∑ i ∈ t, ⟪y i, y i⟫_A‖ = ‖y0‖ := hy0_norm.symm
        _ = ‖u0 - uy‖ := by rw [hy0_eq]
        _ ≤ ‖u0‖ + ‖uy‖ := norm_sub_le u0 uy
        _ = Real.sqrt ‖∑ i ∈ t, ⟪u N i, u N i⟫_A‖ +
            Real.sqrt ‖∑ i ∈ t, ⟪u N i - y i, u N i - y i⟫_A‖ := by rw [hu0_norm, huy_norm]
        _ ≤ δ + δ := add_le_add huN_bd.le hdiff_bd
        _ = 2 * δ := by ring
    calc ‖∑ i ∈ t, ⟪y i, y i⟫_A‖ = (Real.sqrt ‖∑ i ∈ t, ⟪y i, y i⟫_A‖) ^ 2 :=
          (Real.sq_sqrt (norm_nonneg _)).symm
      _ ≤ (2 * δ) ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg ‖∑ i ∈ t, ⟪y i, y i⟫_A‖]) htri
      _ = ε / 4 := by dsimp [δ]; rw [mul_pow, div_pow, Real.sq_sqrt hε.le]; ring
      _ < ε := by linarith
  let ylim : L2 I A E := ⟨y, hy_sum⟩
  refine ⟨ylim, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [Metric.cauchySeq_iff] at hu
  obtain ⟨N, hN⟩ := hu (ε / 2) (by linarith)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  have hfin_bd : ∀ t : Finset I,
      Real.sqrt ‖∑ i ∈ t, ⟪u n i - ylim i, u n i - ylim i⟫_A‖ ≤ ε / 2 :=
    htail_bd n (ε / 2) (fun m hm ↦ by
      simpa only [dist_eq_norm] using hN n hn m (hn.trans hm))
  have hsq_bd : ∀ t : Finset I, ‖∑ i ∈ t, ⟪u n i - ylim i, u n i - ylim i⟫_A‖ ≤ (ε / 2) ^ 2 := by
    intro t
    calc ‖∑ i ∈ t, ⟪u n i - ylim i, u n i - ylim i⟫_A‖
        = (Real.sqrt ‖∑ i ∈ t, ⟪u n i - ylim i, u n i - ylim i⟫_A‖) ^ 2 :=
          (Real.sq_sqrt (norm_nonneg _)).symm
      _ ≤ (ε / 2) ^ 2 := (sq_le_sq₀ (Real.sqrt_nonneg _) (by linarith)).mpr (hfin_bd t)
  have htsum_bd : ‖∑' i, ⟪(u n - ylim) i, (u n - ylim) i⟫_A‖ ≤ (ε / 2) ^ 2 := by
    refine le_of_tendsto (continuous_norm.continuousAt.tendsto.comp
      (u n - ylim).summable_inner.hasSum) ?_
    exact Eventually.of_forall fun t ↦ hsq_bd t
  have hnorm_le : ‖u n - ylim‖ ≤ ε / 2 := by
    rw [norm_def, Real.sqrt_le_iff]
    exact ⟨by positivity, htsum_bd⟩
  exact hnorm_le.trans_lt (half_lt_self hε)

/-- Adjointable analysis operator `E → L2 I A F` induced by an `A`-Bessel operator family
`R : I → AdjointableMap A E F` satisfying `∑' i, ⟪R i x, R i x⟫_A` summable with
`‖∑' i, ⟪R i x, R i x⟫_A‖ ≤ C ^ 2 * ‖x‖ ^ 2`. -/
noncomputable def ofBessel {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F]
    [CStarModule A F] [CompleteSpace F] (R : I → AdjointableMap A E F) (C : ℝ) (hC : 0 ≤ C)
    (hsum : ∀ x : E, Summable fun i ↦ ⟪R i x, R i x⟫_A)
    (hbd : ∀ x : E, ‖∑' i, ⟪R i x, R i x⟫_A‖ ≤ C ^ 2 * ‖x‖ ^ 2) :
    AdjointableMap A E (L2 I A F) :=
  let Tfun : E → L2 I A F := fun x ↦ ⟨fun i ↦ R i x, hsum x⟩
  have hS_sum : ∀ y : L2 I A F, Summable fun i ↦ (R i).adjoint (y i) := by
    intro y
    rw [summable_iff_vanishing_norm]
    intro ε hε
    obtain ⟨s₀, hs₀⟩ := summable_iff_vanishing_norm.mp y.summable_inner
      ((ε / (C + 1)) ^ 2) (by positivity)
    refine ⟨s₀, fun t ht ↦ ?_⟩
    let z : E := ∑ i ∈ t, (R i).adjoint (y i)
    by_cases hz : z = 0
    · simpa [z, hz] using hε
    · have hz_norm : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hinner_eq : ⟪z, z⟫_A = ∑ i ∈ t, ⟪R i z, y i⟫_A := by
        change ⟪z, ∑ i ∈ t, (R i).adjoint (y i)⟫_A = _
        rw [CStarModule.inner_sum_right]
        exact Finset.sum_congr rfl fun i _ ↦ ((R i).inner_map_left z (y i)).symm
      have hcs := norm_finset_sum_inner_le (A := A) t (fun i ↦ R i z) (fun i ↦ y i)
      have hRz_le : ‖∑ i ∈ t, ⟪R i z, R i z⟫_A‖ ≤ C ^ 2 * ‖z‖ ^ 2 := by
        have hfin : ∑ i ∈ t, ⟪R i z, R i z⟫_A ≤ ∑' i, ⟪R i z, R i z⟫_A := by
          have hlim : Tendsto
              (fun s : Finset I ↦ (∑ i ∈ s, ⟪R i z, R i z⟫_A) - ∑ i ∈ t, ⟪R i z, R i z⟫_A)
              atTop (𝓝 ((∑' i, ⟪R i z, R i z⟫_A) - ∑ i ∈ t, ⟪R i z, R i z⟫_A)) :=
            Filter.Tendsto.sub (hsum z).hasSum tendsto_const_nhds
          rw [← sub_nonneg]
          refine CStarAlgebra.isClosed_nonneg.mem_of_tendsto hlim ?_
          filter_upwards [Filter.eventually_ge_atTop t] with s hts
          rw [sub_nonneg]
          exact Finset.sum_le_sum_of_subset_of_nonneg hts fun _ _ _ ↦ inner_self_nonneg
        have hnn : 0 ≤ ∑ i ∈ t, ⟪R i z, R i z⟫_A :=
          Finset.sum_nonneg fun _ _ ↦ inner_self_nonneg
        exact (CStarAlgebra.norm_le_norm_of_le_of_nonneg hfin hnn).trans (hbd z)
      have hRz_sqrt : Real.sqrt ‖∑ i ∈ t, ⟪R i z, R i z⟫_A‖ ≤ C * ‖z‖ := by
        rw [← Real.sqrt_sq (mul_nonneg hC (norm_nonneg z)), mul_pow]
        exact Real.sqrt_le_sqrt hRz_le
      have hy_lt : Real.sqrt ‖∑ i ∈ t, ⟪y i, y i⟫_A‖ < ε / (C + 1) := by
        rw [Real.sqrt_lt' (by positivity)]
        exact hs₀ t ht
      have hz_sq : ‖z‖ ^ 2 ≤ (C * ‖z‖) * (ε / (C + 1)) := by
        rw [CStarModule.norm_sq_eq A, hinner_eq]
        calc ‖∑ i ∈ t, ⟪R i z, y i⟫_A‖
            ≤ Real.sqrt ‖∑ i ∈ t, ⟪R i z, R i z⟫_A‖ * Real.sqrt ‖∑ i ∈ t, ⟪y i, y i⟫_A‖ := hcs
          _ ≤ (C * ‖z‖) * (ε / (C + 1)) := by gcongr
      have hdiv : ‖z‖ ≤ C * (ε / (C + 1)) := by nlinarith
      have hC1 : C / (C + 1) < 1 := by
        rw [div_lt_one (by linarith)]
        linarith
      calc ‖z‖ ≤ (C / (C + 1)) * ε := by
            linarith [show C * (ε / (C + 1)) = (C / (C + 1)) * ε by ring]
        _ < 1 * ε := by gcongr
        _ = ε := one_mul ε
  let Sfun : L2 I A F → E := fun y ↦ ∑' i, (R i).adjoint (y i)
  have hadj_pair : IsAdjointPair A Tfun Sfun := by
    intro x y
    rw [inner_eq_tsum]
    have hlim : Tendsto (fun s : Finset I ↦ ⟪x, ∑ i ∈ s, (R i).adjoint (y i)⟫_A)
        atTop (𝓝 ⟪x, Sfun y⟫_A) :=
      (CStarModule.continuous_inner.comp (continuous_const.prodMk continuous_id)).tendsto _ |>.comp
        (hS_sum y).hasSum
    have hterm : ∀ s : Finset I,
        ⟪x, ∑ i ∈ s, (R i).adjoint (y i)⟫_A = ∑ i ∈ s, ⟪R i x, y i⟫_A := by
      intro s
      rw [CStarModule.inner_sum_right]
      exact Finset.sum_congr rfl fun i _ ↦ ((R i).inner_map_left x (y i)).symm
    have hlim' : Tendsto (fun s : Finset I ↦ ∑ i ∈ s, ⟪R i x, y i⟫_A) atTop (𝓝 ⟪x, Sfun y⟫_A) := by
      simpa only [hterm] using hlim
    exact tendsto_nhds_unique (summable_inner_cross (Tfun x) y).hasSum hlim'
  AdjointableMap.ofIsAdjointPair Tfun Sfun hadj_pair

@[simp, grind =]
lemma ofBessel_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F]
    [CStarModule A F] [CompleteSpace F] (R : I → AdjointableMap A E F) (C : ℝ) (hC : 0 ≤ C)
    (hsum : ∀ x : E, Summable fun i ↦ ⟪R i x, R i x⟫_A)
    (hbd : ∀ x : E, ‖∑' i, ⟪R i x, R i x⟫_A‖ ≤ C ^ 2 * ‖x‖ ^ 2) (x : E) (i : I) :
    ofBessel R C hC hsum hbd x i = R i x := rfl

/-- Unconditional series expansion of the synthesis adjoint `(ofBessel R ...).adjoint y`. -/
theorem hasSum_ofBessel_adjoint {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F]
    [CStarModule A F] [CompleteSpace F] (R : I → AdjointableMap A E F) (C : ℝ) (hC : 0 ≤ C)
    (hsum : ∀ x : E, Summable fun i ↦ ⟪R i x, R i x⟫_A)
    (hbd : ∀ x : E, ‖∑' i, ⟪R i x, R i x⟫_A‖ ≤ C ^ 2 * ‖x‖ ^ 2) (y : L2 I A F) :
    HasSum (fun i ↦ (R i).adjoint (y i)) ((ofBessel R C hC hsum hbd).adjoint y) := by
  classical
  have hys := hasSum_single y
  have hcont : Continuous ((ofBessel R C hC hsum hbd).adjoint) :=
    (ofBessel R C hC hsum hbd).adjoint.continuous
  have hmapped := (hcont.tendsto y).comp hys
  have hterm : ∀ i : I, (ofBessel R C hC hsum hbd).adjoint (single (A := A) i (y i)) =
      (R i).adjoint (y i) := by
    intro i
    refine ext_inner_left (A := A) fun x ↦ ?_
    rw [← (ofBessel R C hC hsum hbd).inner_map_left, ← (R i).inner_map_left]
    have hinner : ⟪ofBessel R C hC hsum hbd x, single (A := A) i (y i)⟫_A = ⟪R i x, y i⟫_A := by
      rw [inner_single_right, ofBessel_apply]
    exact hinner
  change Tendsto (fun s : Finset I ↦ ∑ i ∈ s, (R i).adjoint (y i))
    (SummationFilter.unconditional I).filter (𝓝 ((ofBessel R C hC hsum hbd).adjoint y))
  have hrew : (fun s : Finset I ↦ ∑ i ∈ s, (R i).adjoint (y i)) =
      fun s : Finset I ↦
        (ofBessel R C hC hsum hbd).adjoint (∑ i ∈ s, single (A := A) i (y i)) := by
    ext s
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (hterm i).symm
  rw [hrew]
  exact hmapped

/-- Unconditional series expansion of the frame operator
`(ofBessel R ...).symm.comp (ofBessel R ...) x = ∑' i, (R i).adjoint (R i x)`. -/
theorem hasSum_ofBessel_comp_adjoint {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [SMul A F] [CStarModule A F] [CompleteSpace F] (R : I → AdjointableMap A E F) (C : ℝ)
    (hC : 0 ≤ C) (hsum : ∀ x : E, Summable fun i ↦ ⟪R i x, R i x⟫_A)
    (hbd : ∀ x : E, ‖∑' i, ⟪R i x, R i x⟫_A‖ ≤ C ^ 2 * ‖x‖ ^ 2) (x : E) :
    HasSum (fun i ↦ (R i).adjoint (R i x))
      (((ofBessel R C hC hsum hbd).symm.comp (ofBessel R C hC hsum hbd)) x) := by
  simpa [AdjointableMap.comp_apply, AdjointableMap.symm_apply] using
    hasSum_ofBessel_adjoint R C hC hsum hbd (ofBessel R C hC hsum hbd x)

end CompletenessAndOps

end L2

end CStarModule
