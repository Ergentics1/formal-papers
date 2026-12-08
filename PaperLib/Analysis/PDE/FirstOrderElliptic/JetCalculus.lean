/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import PaperLib.Analysis.PDE.FirstOrderElliptic.SeparatelyConvex

/-!
# Higher-Order Jet Calculus, Cube Geometry, and Rank-One Tensor Spanning

This module develops the finite-dimensional differential-calculus and geometric infrastructure
used in the proof of the Kirchheim--Kristensen $L^1$-estimate factorization theorem:

1. **Sequential partial derivatives and high-frequency wave Leibniz expansion**: realizing iterated
   multi-index partial derivatives $\partial^\alpha \varphi$ via coordinate lists, smooth regularity
   and support preservation, affine rescaling, and the asymptotic Leibniz expansion of
   $\partial^\alpha(\eta(x)\, w(N \langle x, \xi \rangle))$.
2. **Unit-cube geometry and rank-one tensor spanning**: Lebesgue measures of the open unit cube
   $(0, 1)^n$ and closed boxes $[a, b]^n$, hyperplane nullity, uniform $m \times \dots \times m$
   subcube tilings, and the existence of a finite basis of the $k$-th order jet space consisting
   entirely of rank-one symmetric tensors $\xi^{\otimes k} \otimes v$ (via
   `MvPolynomial.funext_set`).

## Main results

* `PaperLib.iterPartial_eq_seqDeriv`
* `PaperLib.exists_wave_leibniz_expansion`
* `PaperLib.volume_unitCube_diff_iUnion_subCube`
* `PaperLib.exists_rankOne_basis`

## References

* B. Kirchheim and J. Kristensen, *On Rank One Convex Functions that are Homogeneous of Degree
  One*, Arch. Ration. Mech. Anal. **221** (2016), no. 1, 527--558, doi:10.1007/s00205-016-0967-1.

## Tags

partial derivative, wave Leibniz expansion, unit cube, rank-one tensor, multi-index
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace NNReal Real Topology

namespace PaperLib

/-! ### Section 1: Sequential Partial Derivatives, Rescaling, and Wave Leibniz Expansion -/

section PartialDerivCalculus

/-- First-order Euclidean coordinate derivative along standard basis vector `eᵢ`. -/
def partialCoord {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (i : Fin n) (φ : EuclideanSpace ℝ (Fin n) → V) (x : EuclideanSpace ℝ (Fin n)) : V :=
  fderiv ℝ φ x (EuclideanSpace.single i 1)

/-- Sequential partial derivative along a list of coordinate indices. -/
def seqDeriv {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (l : List (Fin n)) (φ : EuclideanSpace ℝ (Fin n) → V) : EuclideanSpace ℝ (Fin n) → V :=
  l.foldr partialCoord φ

/-- Coordinate list realizing the multi-index `α : Fin n → ℕ`. -/
def multiIndexList {n : ℕ} (α : Fin n → ℕ) : List (Fin n) :=
  (List.finRange n).flatMap fun i ↦ List.replicate (α i) i

/-- Evaluation formula for `partialCoord`. -/
@[simp]
theorem partialCoord_apply {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (i : Fin n) (φ : EuclideanSpace ℝ (Fin n) → V) (x : EuclideanSpace ℝ (Fin n)) :
    partialCoord i φ x = fderiv ℝ φ x (EuclideanSpace.single i 1) := by
  simp only [partialCoord]

private theorem foldr_flatMap_replicate_eq {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (α : Fin n → ℕ) (L : List (Fin n)) (φ : EuclideanSpace ℝ (Fin n) → V) :
    (L.flatMap fun i ↦ List.replicate (α i) i).foldr partialCoord φ =
      L.foldr (fun i f ↦ (partialCoord i)^[α i] f) φ := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp only [List.flatMap_cons, List.foldr_append, List.foldr_cons, ih]
    generalize t.foldr (fun i f ↦ (partialCoord i)^[α i] f) φ = g
    induction (α a) with
    | zero => rfl
    | succ m hm =>
      rw [List.replicate_succ, List.foldr_cons, hm, Function.iterate_succ_apply']

/-- Iterated multi-index partial derivatives agree with `seqDeriv (multiIndexList α)`. -/
theorem iterPartial_eq_seqDeriv {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (α : Fin n → ℕ) (φ : EuclideanSpace ℝ (Fin n) → V) :
    (List.finRange n).foldr
      (fun i f ↦ (fun g y ↦ fderiv ℝ g y (EuclideanSpace.single i 1))^[α i] f) φ =
      seqDeriv (multiIndexList α) φ :=
  (foldr_flatMap_replicate_eq α (List.finRange n) φ).symm

/-- The length of `multiIndexList α` equals the order `∑ i, α i`. -/
@[simp]
theorem length_multiIndexList {n : ℕ} (α : Fin n → ℕ) :
    (multiIndexList α).length = ∑ i : Fin n, α i := by
  simp only [multiIndexList, List.length_flatMap, List.length_replicate]
  rw [← Fin.sum_univ_def]

/-- Product of `ξ` along `multiIndexList α` equals the monomial `∏ i, (ξ i) ^ (α i)`. -/
theorem prod_map_multiIndexList {n : ℕ} (α : Fin n → ℕ) (ξ : Fin n → ℝ) :
    ((multiIndexList α).map ξ).prod = ∏ i : Fin n, (ξ i) ^ (α i) := by
  have hgen (L : List (Fin n)) :
      ((L.flatMap fun i ↦ List.replicate (α i) i).map ξ).prod =
        (L.map fun i ↦ (ξ i) ^ (α i)).prod := by
    induction L with
    | nil => rfl
    | cons a t ih =>
      simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_cons,
        List.prod_cons, ih, List.map_replicate, List.prod_replicate]
  rw [multiIndexList, hgen]
  have hfin : (List.finRange n).map (fun i ↦ (ξ i) ^ (α i)) =
      List.ofFn (fun i : Fin n ↦ (ξ i) ^ (α i)) := by
    rw [List.ofFn_eq_map]
  rw [hfin, List.prod_ofFn]

/-- `seqDeriv` along the empty list is the identity. -/
@[simp]
theorem seqDeriv_nil {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (φ : EuclideanSpace ℝ (Fin n) → V) : seqDeriv [] φ = φ := by
  simp only [seqDeriv, List.foldr_nil]

/-- `seqDeriv` along `a :: t` differentiates `seqDeriv t φ` along coordinate `a`. -/
theorem seqDeriv_cons {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : Fin n) (t : List (Fin n)) (φ : EuclideanSpace ℝ (Fin n) → V) :
    seqDeriv (a :: t) φ = partialCoord a (seqDeriv t φ) := by
  simp only [seqDeriv, List.foldr_cons]

/-- Iterated one-dimensional derivatives of a smooth scalar function are smooth. -/
theorem contDiff_iteratedDeriv (m : ℕ) {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (iteratedDeriv m w) := by
  induction m with
  | zero => simpa only [iteratedDeriv_zero] using hw
  | succ m ih =>
    rw [iteratedDeriv_succ]
    exact (contDiff_infty_iff_deriv.mp ih).2

private theorem contDiff_partialCoord {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {φ : EuclideanSpace ℝ (Fin n) → V} (hφ : ContDiff ℝ ∞ φ) (i : Fin n) :
    ContDiff ℝ ∞ (partialCoord i φ) :=
  (ContinuousLinearMap.apply ℝ V (EuclideanSpace.single i 1)).contDiff.comp
    (hφ.fderiv_right (by simp))

/-- Sequential partial derivatives preserve `C^∞` smoothness. -/
theorem contDiff_seqDeriv {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (l : List (Fin n)) {φ : EuclideanSpace ℝ (Fin n) → V} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (seqDeriv l φ) := by
  induction l with
  | nil => exact hφ
  | cons a t ih => exact contDiff_partialCoord ih a

private theorem partialCoord_eq_zero_of_notMem_tsupport {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (i : Fin n) {φ : EuclideanSpace ℝ (Fin n) → V} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∉ tsupport φ) : partialCoord i φ x = 0 := by
  have hev : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  have hf : fderiv ℝ φ x = fderiv ℝ (0 : EuclideanSpace ℝ (Fin n) → V) x :=
    hev.fderiv_eq
  simp [partialCoord, hf]

private theorem tsupport_partialCoord_subset {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (i : Fin n) (φ : EuclideanSpace ℝ (Fin n) → V) :
    tsupport (partialCoord i φ) ⊆ tsupport φ := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_closure
  by_contra hnot
  exact hx (partialCoord_eq_zero_of_notMem_tsupport i hnot)

/-- Sequential partial derivatives do not enlarge topological support. -/
theorem tsupport_seqDeriv_subset {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (l : List (Fin n)) (φ : EuclideanSpace ℝ (Fin n) → V) :
    tsupport (seqDeriv l φ) ⊆ tsupport φ := by
  induction l with
  | nil => exact Subset.rfl
  | cons a t ih => exact (tsupport_partialCoord_subset a (seqDeriv t φ)).trans ih

/-- Sequential partial derivatives depend only on the germ at `x`. -/
theorem seqDeriv_congr_nhds {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (l : List (Fin n)) {φ ψ : EuclideanSpace ℝ (Fin n) → V} {x : EuclideanSpace ℝ (Fin n)}
    (h : φ =ᶠ[𝓝 x] ψ) : seqDeriv l φ =ᶠ[𝓝 x] seqDeriv l ψ := by
  induction l with
  | nil => exact h
  | cons a t ih =>
    filter_upwards [ih.eventually_nhds] with y hy
    have hf : fderiv ℝ (seqDeriv t φ) y = fderiv ℝ (seqDeriv t ψ) y :=
      Filter.EventuallyEq.fderiv_eq hy
    simp only [seqDeriv_cons, partialCoord, hf]

/-- Sequential partial derivative of the zero function is zero. -/
theorem seqDeriv_zero {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (l : List (Fin n)) :
    seqDeriv l (0 : EuclideanSpace ℝ (Fin n) → V) = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    ext x
    rw [seqDeriv_cons, ih]
    simp [partialCoord]

/-- Additivity of `seqDeriv` on smooth functions. -/
theorem seqDeriv_add {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (l : List (Fin n))
    {φ ψ : EuclideanSpace ℝ (Fin n) → V}
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) :
    seqDeriv l (fun x ↦ φ x + ψ x) = fun x ↦ seqDeriv l φ x + seqDeriv l ψ x := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    ext x
    rw [seqDeriv_cons, seqDeriv_cons, seqDeriv_cons, ih]
    have h1 := (contDiff_seqDeriv t hφ).differentiable (by simp) x
    have h2 := (contDiff_seqDeriv t hψ).differentiable (by simp) x
    simp only [partialCoord, fderiv_fun_add h1 h2, add_apply]

/-- Homogeneity of `seqDeriv` under constant scalar multiplication. -/
theorem seqDeriv_smul {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (l : List (Fin n))
    (c : ℝ) {φ : EuclideanSpace ℝ (Fin n) → V} (hφ : ContDiff ℝ ∞ φ) :
    seqDeriv l (fun x ↦ c • φ x) = fun x ↦ c • seqDeriv l φ x := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    ext x
    rw [seqDeriv_cons, seqDeriv_cons, ih]
    have h1 := (contDiff_seqDeriv t hφ).differentiable (by simp) x
    have hsm := (h1.hasFDerivAt.const_smul c).fderiv
    have hfun : (fun y ↦ c • seqDeriv t φ y) = c • seqDeriv t φ := rfl
    simp only [partialCoord, hfun, hsm, smul_apply]

/-- Finite-sum linearity of `seqDeriv` on smooth functions. -/
theorem seqDeriv_finset_sum {n : ℕ} {ι : Type*} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (l : List (Fin n))
    (s : Finset ι) {φ : ι → EuclideanSpace ℝ (Fin n) → V}
    (hφ : ∀ j ∈ s, ContDiff ℝ ∞ (φ j)) :
    seqDeriv l (fun x ↦ ∑ j ∈ s, φ j x) = fun x ↦ ∑ j ∈ s, seqDeriv l (φ j) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact seqDeriv_zero (n := n) (V := V) l
  | insert a s ha ih =>
    have hsum_cd : ContDiff ℝ ∞ (fun x ↦ ∑ j ∈ s, φ j x) :=
      ContDiff.sum fun j hj ↦ hφ j (Finset.mem_insert_of_mem hj)
    have ha_cd : ContDiff ℝ ∞ (φ a) := hφ a (Finset.mem_insert_self a s)
    simp_rw [Finset.sum_insert ha]
    rw [seqDeriv_add l ha_cd hsum_cd, ih fun j hj ↦ hφ j (Finset.mem_insert_of_mem hj)]

/-- `seqDeriv` commutes with right multiplication by a constant vector `v`. -/
theorem seqDeriv_smul_const {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (l : List (Fin n))
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ ∞ f) (v : V) :
    seqDeriv l (fun x ↦ f x • v) = fun x ↦ seqDeriv l f x • v := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    ext x
    rw [seqDeriv_cons, seqDeriv_cons, ih]
    have h1 := (contDiff_seqDeriv t hf).differentiable (by simp) x
    simp only [partialCoord, fderiv_smul_const h1 v, ContinuousLinearMap.smulRight_apply]

/-- Chain rule for `seqDeriv` under affine dilation `x ↦ s • x + b`. -/
theorem seqDeriv_comp_smul_add {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (l : List (Fin n))
    {φ : EuclideanSpace ℝ (Fin n) → V} (hφ : ContDiff ℝ ∞ φ)
    (s : ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    seqDeriv l (fun x ↦ φ (s • x + b)) =
      fun x ↦ (s ^ l.length) • seqDeriv l φ (s • x + b) := by
  induction l with
  | nil =>
    ext x; simp [seqDeriv_nil]
  | cons a t ih =>
    ext x
    rw [seqDeriv_cons, seqDeriv_cons, ih, List.length_cons]
    have hgt : ContDiff ℝ ∞ (seqDeriv t φ) := contDiff_seqDeriv t hφ
    have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ s • y + b)
        (s • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x := by
      simpa using ((hasFDerivAt_id x).const_smul s).add_const b
    have hcomp : HasFDerivAt (fun y ↦ seqDeriv t φ (s • y + b))
        ((fderiv ℝ (seqDeriv t φ) (s • x + b)).comp
          (s • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) x :=
      (hgt.differentiable (by simp) (s • x + b)).hasFDerivAt.comp x hlin
    have hsmul : HasFDerivAt (fun y ↦ (s ^ t.length) • seqDeriv t φ (s • y + b))
        ((s ^ t.length) • ((fderiv ℝ (seqDeriv t φ) (s • x + b)).comp
          (s • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))))) x :=
      hcomp.const_smul (s ^ t.length)
    simp only [partialCoord, hsmul.fderiv, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_smul, pow_succ]

private theorem partialCoord_mul_comp_inner {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ ∞ g)
    {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (N : ℝ) (ξ : EuclideanSpace ℝ (Fin n))
    (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    partialCoord i (fun y ↦ g y * w (N * ⟪y, ξ⟫_ℝ)) x =
      partialCoord i g x * w (N * ⟪x, ξ⟫_ℝ) +
        (N * ξ i * g x) * deriv w (N * ⟪x, ξ⟫_ℝ) := by
  have hg' : HasFDerivAt g (fderiv ℝ g x) x := (hg.differentiable (by simp) x).hasFDerivAt
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := N • innerSL ℝ ξ
  have hL_apply (y : EuclideanSpace ℝ (Fin n)) : L y = N * ⟪y, ξ⟫_ℝ := by
    simp [L, real_inner_comm]
  have hlin : HasFDerivAt (fun y ↦ N * ⟪y, ξ⟫_ℝ) L x := by
    have heq : (fun y ↦ N * ⟪y, ξ⟫_ℝ) = fun y ↦ L y := funext fun y ↦ (hL_apply y).symm
    rw [heq]
    exact L.hasFDerivAt
  have hw' : HasDerivAt w (deriv w (N * ⟪x, ξ⟫_ℝ)) (N * ⟪x, ξ⟫_ℝ) :=
    (hw.differentiable (by simp) _).hasDerivAt
  have hcomp : HasFDerivAt (fun y ↦ w (N * ⟪y, ξ⟫_ℝ))
      (deriv w (N * ⟪x, ξ⟫_ℝ) • L) x := hw'.comp_hasFDerivAt x hlin
  have hmul : HasFDerivAt (fun y ↦ g y * w (N * ⟪y, ξ⟫_ℝ))
      (g x • (deriv w (N * ⟪x, ξ⟫_ℝ) • L) + w (N * ⟪x, ξ⟫_ℝ) • fderiv ℝ g x) x :=
    hg'.mul hcomp
  have hLe : L (EuclideanSpace.single i 1) = N * ξ i := by
    rw [hL_apply, EuclideanSpace.inner_single_left]
    simp
  simp only [partialCoord, hmul.fderiv, add_apply, smul_apply, smul_eq_mul, hLe]
  ring

/-- Scalar high-frequency wave Leibniz expansion for `seqDeriv l (fun y ↦ η y * w (N * ⟪y, ξ⟫))`.
The smooth coefficients `coeff j` depend only on `l, η, ξ`, satisfy
`tsupport (coeff j) ⊆ tsupport η`, and have top coefficient
`coeff (Fin.last l.length) x = (l.map ξ).prod * η x`. -/
theorem exists_wave_leibniz_expansion {n : ℕ} (l : List (Fin n))
    {η : EuclideanSpace ℝ (Fin n) → ℝ} (hη : ContDiff ℝ ∞ η)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ∃ coeff : Fin (l.length + 1) → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ j, ContDiff ℝ ∞ (coeff j)) ∧
      (∀ j, tsupport (coeff j) ⊆ tsupport η) ∧
      coeff (Fin.last l.length) = (fun x ↦ ((l.map fun i ↦ ξ i).prod) * η x) ∧
      ∀ (N : ℝ) (w : ℝ → ℝ), ContDiff ℝ ∞ w → ∀ x : EuclideanSpace ℝ (Fin n),
        seqDeriv l (fun y ↦ η y * w (N * ⟪y, ξ⟫_ℝ)) x =
          ∑ j : Fin (l.length + 1),
            N ^ (j : ℕ) * coeff j x * iteratedDeriv (j : ℕ) w (N * ⟪x, ξ⟫_ℝ) := by
  induction l with
  | nil =>
    refine ⟨fun _ ↦ η, fun _ ↦ hη, fun _ ↦ Subset.rfl, ?_, fun N w _ x ↦ ?_⟩
    · ext x; simp
    · simp [seqDeriv]
  | cons a t ih =>
    obtain ⟨g, hg_cd, hg_supp, hg_last, hg_eq⟩ := ih
    let m : ℕ := t.length
    let c : Fin (m + 2) → EuclideanSpace ℝ (Fin n) → ℝ := fun r x ↦
      if h0 : (r : ℕ) = 0 then
        partialCoord a (g 0) x
      else if hlast : (r : ℕ) = m + 1 then
        ξ a * g (Fin.last m) x
      else
        partialCoord a (g ⟨r.1, by omega⟩) x + ξ a * g ⟨r.1 - 1, by omega⟩ x
    have hc_cd (r : Fin (m + 2)) : ContDiff ℝ ∞ (c r) := by
      dsimp only [c]
      split_ifs with h0 hlast
      · exact contDiff_partialCoord (hg_cd 0) a
      · exact contDiff_const.mul (hg_cd (Fin.last m))
      · exact (contDiff_partialCoord (hg_cd ⟨r.1, by omega⟩) a).add
          (contDiff_const.mul (hg_cd ⟨r.1 - 1, by omega⟩))
    have hc_supp (r : Fin (m + 2)) : tsupport (c r) ⊆ tsupport η := by
      dsimp only [c]
      split_ifs with h0 hlast
      · exact (tsupport_partialCoord_subset a (g 0)).trans (hg_supp 0)
      · exact (tsupport_mul_subset_right (f := fun _ ↦ ξ a) (g := g (Fin.last m))).trans
          (hg_supp (Fin.last m))
      · refine (tsupport_add _ _).trans (union_subset ?_ ?_)
        · exact (tsupport_partialCoord_subset a (g ⟨r.1, by omega⟩)).trans
            (hg_supp ⟨r.1, by omega⟩)
        · exact (tsupport_mul_subset_right (f := fun _ ↦ ξ a) (g := g ⟨r.1 - 1, by omega⟩)).trans
            (hg_supp ⟨r.1 - 1, by omega⟩)
    have hc_last : c (Fin.last (m + 1)) =
        fun x ↦ (((a :: t).map fun i ↦ ξ i).prod) * η x := by
      ext x
      have h0 : ¬ ((Fin.last (m + 1) : Fin (m + 2)) : ℕ) = 0 := by simp
      dsimp only [c]
      split_ifs with h0' hlast'
      · exact absurd h0' h0
      · rw [hg_last]; simp only [List.map_cons, List.prod_cons]; ring
      · exact absurd (by simp) hlast'
    refine ⟨c, hc_cd, hc_supp, hc_last, fun N w hw x ↦ ?_⟩
    have hfun : seqDeriv t (fun y ↦ η y * w (N * ⟪y, ξ⟫_ℝ)) =
        fun y ↦ ∑ j : Fin (m + 1),
          N ^ (j : ℕ) * g j y * iteratedDeriv (j : ℕ) w (N * ⟪y, ξ⟫_ℝ) :=
      funext (hg_eq N w hw)
    have hterm_cd (j : Fin (m + 1)) :
        ContDiff ℝ ∞ (fun y ↦ N ^ (j : ℕ) * g j y * iteratedDeriv (j : ℕ) w (N * ⟪y, ξ⟫_ℝ)) := by
      have h1 : ContDiff ℝ ∞ (fun y ↦ N ^ (j : ℕ) * g j y) := contDiff_const.mul (hg_cd j)
      have hlin_cd : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin n) ↦ N * ⟪y, ξ⟫_ℝ) := by
        have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ N * ⟪y, ξ⟫_ℝ) =
            fun y ↦ (N • innerSL ℝ ξ) y := by ext y; simp [real_inner_comm]
        rw [heq]
        exact (N • innerSL ℝ ξ).contDiff
      have h2 : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin n) ↦
          iteratedDeriv (j : ℕ) w (N * ⟪y, ξ⟫_ℝ)) :=
        (contDiff_iteratedDeriv (j : ℕ) hw).comp hlin_cd
      exact h1.mul h2
    have hderiv_sum : partialCoord a (fun y ↦ ∑ j : Fin (m + 1),
        N ^ (j : ℕ) * g j y * iteratedDeriv (j : ℕ) w (N * ⟪y, ξ⟫_ℝ)) x =
        ∑ j : Fin (m + 1), partialCoord a (fun y ↦
          N ^ (j : ℕ) * g j y * iteratedDeriv (j : ℕ) w (N * ⟪y, ξ⟫_ℝ)) x := by
      have h := seqDeriv_finset_sum [a] Finset.univ (fun j _ ↦ hterm_cd j)
      exact congrFun h x
    have hterm_deriv (j : Fin (m + 1)) :
        partialCoord a (fun y ↦
          N ^ (j : ℕ) * g j y * iteratedDeriv (j : ℕ) w (N * ⟪y, ξ⟫_ℝ)) x =
        N ^ (j : ℕ) * partialCoord a (g j) x * iteratedDeriv (j : ℕ) w (N * ⟪x, ξ⟫_ℝ) +
        N ^ ((j : ℕ) + 1) * (ξ a * g j x) * iteratedDeriv ((j : ℕ) + 1) w (N * ⟪x, ξ⟫_ℝ) := by
      have h := partialCoord_mul_comp_inner
        (g := fun y ↦ N ^ (j : ℕ) * g j y) (contDiff_const.mul (hg_cd j))
        (contDiff_iteratedDeriv (j : ℕ) hw) N ξ a x
      have hpc : partialCoord a (fun y ↦ N ^ (j : ℕ) * g j y) x =
          N ^ (j : ℕ) * partialCoord a (g j) x := by
        have hsm := seqDeriv_smul [a] (N ^ (j : ℕ)) (hg_cd j)
        simpa only [seqDeriv_cons, seqDeriv_nil, smul_eq_mul] using congrFun hsm x
      rw [h, hpc, ← iteratedDeriv_succ]
      ring
    rw [seqDeriv_cons, hfun, hderiv_sum]
    simp_rw [hterm_deriv]
    rw [Finset.sum_add_distrib]
    have hA : (∑ j : Fin (m + 1),
        N ^ (j : ℕ) * partialCoord a (g j) x * iteratedDeriv (j : ℕ) w (N * ⟪x, ξ⟫_ℝ)) =
        N ^ 0 * partialCoord a (g 0) x * iteratedDeriv 0 w (N * ⟪x, ξ⟫_ℝ) +
        ∑ j : Fin m, N ^ ((j : ℕ) + 1) * partialCoord a (g j.succ) x *
          iteratedDeriv ((j : ℕ) + 1) w (N * ⟪x, ξ⟫_ℝ) :=
      Fin.sum_univ_succ _
    have hB : (∑ j : Fin (m + 1),
        N ^ ((j : ℕ) + 1) * (ξ a * g j x) * iteratedDeriv ((j : ℕ) + 1) w (N * ⟪x, ξ⟫_ℝ)) =
        (∑ j : Fin m, N ^ ((j : ℕ) + 1) * (ξ a * g j.castSucc x) *
          iteratedDeriv ((j : ℕ) + 1) w (N * ⟪x, ξ⟫_ℝ)) +
        N ^ (m + 1) * (ξ a * g (Fin.last m) x) * iteratedDeriv (m + 1) w (N * ⟪x, ξ⟫_ℝ) :=
      Fin.sum_univ_castSucc _
    have hR : (∑ r : Fin (m + 2),
        N ^ (r : ℕ) * c r x * iteratedDeriv (r : ℕ) w (N * ⟪x, ξ⟫_ℝ)) =
        N ^ 0 * c 0 x * iteratedDeriv 0 w (N * ⟪x, ξ⟫_ℝ) +
        ((∑ j : Fin m, N ^ ((j : ℕ) + 1) * c j.succ.castSucc x *
          iteratedDeriv ((j : ℕ) + 1) w (N * ⟪x, ξ⟫_ℝ)) +
        N ^ (m + 1) * c (Fin.last (m + 1)) x * iteratedDeriv (m + 1) w (N * ⟪x, ξ⟫_ℝ)) := by
      rw [Fin.sum_univ_succ]
      congr 1
      simpa using Fin.sum_univ_castSucc (fun r : Fin (m + 1) ↦
        N ^ ((r : ℕ) + 1) * c r.succ x * iteratedDeriv ((r : ℕ) + 1) w (N * ⟪x, ξ⟫_ℝ))
    rw [hA, hB]
    change _ = ∑ r : Fin (m + 2), N ^ (r : ℕ) * c r x * iteratedDeriv (r : ℕ) w (N * ⟪x, ξ⟫_ℝ)
    rw [hR]
    have hc0 : c 0 x = partialCoord a (g 0) x := by simp [c]
    have hclast : c (Fin.last (m + 1)) x = ξ a * g (Fin.last m) x := by
      dsimp only [c]
      split_ifs with h0' hlast'
      · simp at h0'
      · rfl
      · simp at hlast'
    have hcmid (j : Fin m) :
        c j.succ.castSucc x = partialCoord a (g j.succ) x + ξ a * g j.castSucc x := by
      dsimp only [c]
      split_ifs with h1 h2
      · simp at h1
      · simp at h2; omega
      · have heq1 : (⟨((j.succ.castSucc : Fin (m + 2)) : ℕ), by omega⟩ : Fin (m + 1)) = j.succ :=
          Fin.ext rfl
        have heq2 : (⟨((j.succ.castSucc : Fin (m + 2)) : ℕ) - 1, by omega⟩ : Fin (m + 1)) =
            j.castSucc := Fin.ext (by simp)
        rw [heq1, heq2]
    rw [hc0, hclast]
    simp_rw [hcmid, mul_add, add_mul, Finset.sum_add_distrib]
    ring

end PartialDerivCalculus

/-! ### Section 2: Unit-Cube Geometry, Grid Tiling, and Rank-One Tensor Spanning -/

section CubeAndRankOne

namespace FirstOrderElliptic

/-- The open unit cube `(0, 1)ⁿ` in `ℝⁿ`. -/
def unitCube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, x i ∈ Set.Ioo (0 : ℝ) 1}

end FirstOrderElliptic

open FirstOrderElliptic

/-- The closed box `[a, b]ⁿ` in `ℝⁿ`. -/
def closedBox (n : ℕ) (a b : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, x i ∈ Set.Icc a b}

/-- Open subcube indexed by `p : Fin n → Fin m` in the uniform `m × ⋯ × m` grid of `(0, 1)ⁿ`. -/
def subCube {n : ℕ} (m : ℕ) (p : Fin n → Fin m) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, x i ∈ Set.Ioo ((p i : ℝ) / (m : ℝ)) (((p i : ℝ) + 1) / (m : ℝ))}

/-- Membership characterization for `unitCube n`. -/
theorem FirstOrderElliptic.mem_unitCube {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ unitCube n ↔ ∀ i : Fin n, x i ∈ Set.Ioo (0 : ℝ) 1 := by
  simp only [unitCube, mem_ofPred_eq]

/-- Membership characterization for `closedBox n a b`. -/
theorem mem_closedBox {n : ℕ} {a b : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ closedBox n a b ↔ ∀ i : Fin n, x i ∈ Set.Icc a b := by
  simp only [closedBox, mem_ofPred_eq]

/-- Membership characterization for `subCube m p`. -/
theorem mem_subCube {n m : ℕ} {p : Fin n → Fin m} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ subCube m p ↔
      ∀ i : Fin n, x i ∈ Set.Ioo ((p i : ℝ) / (m : ℝ)) (((p i : ℝ) + 1) / (m : ℝ)) := by
  simp only [subCube, mem_ofPred_eq]

/-- The open unit cube `(0, 1)ⁿ` is open. -/
theorem isOpen_unitCube (n : ℕ) : IsOpen (unitCube n) := by
  have heq : unitCube n = ⋂ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹'
      Set.Ioo (0 : ℝ) 1 := by ext x; simp [unitCube]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous

/-- Each open grid subcube `subCube m p` is open. -/
theorem isOpen_subCube {n : ℕ} (m : ℕ) (p : Fin n → Fin m) : IsOpen (subCube m p) := by
  have heq : subCube m p = ⋂ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹'
      Set.Ioo ((p i : ℝ) / (m : ℝ)) (((p i : ℝ) + 1) / (m : ℝ)) := by ext x; simp [subCube]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous

/-- Every closed box `[a, b]ⁿ` is compact. -/
theorem isCompact_closedBox (n : ℕ) (a b : ℝ) : IsCompact (closedBox n a b) := by
  have heq : closedBox n a b =
      (EuclideanSpace.equiv (Fin n) ℝ).symm '' Set.univ.pi (fun _ : Fin n ↦ Set.Icc a b) := by
    ext x
    constructor
    · intro hx
      refine ⟨x.ofLp, fun i _ ↦ hx i, rfl⟩
    · rintro ⟨y, hy, rfl⟩ i
      exact hy i (mem_univ i)
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous

/-- The open unit cube `(0, 1)ⁿ` has Lebesgue measure `1`. -/
theorem FirstOrderElliptic.volume_unitCube (n : ℕ) : volume (unitCube n) = 1 := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
  have hpre : unitCube n =
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm ⁻¹'
        Set.univ.pi (fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1) := by
    ext x; simp [unitCube]
  rw [hpre,
    hmp.measure_preimage (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet]
  change Measure.pi (fun _ : Fin n ↦ (volume : Measure ℝ)) _ = 1
  rw [Measure.pi_pi]
  simp [Real.volume_Ioo]

/-- The closed box `[a, b]ⁿ` has Lebesgue measure `(b - a)ⁿ` for `a ≤ b`. -/
theorem volume_closedBox {n : ℕ} {a b : ℝ} (hab : a ≤ b) :
    volume (closedBox n a b) = ENNReal.ofReal ((b - a) ^ n) := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
  have hpre : closedBox n a b =
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm ⁻¹'
        Set.univ.pi (fun _ : Fin n ↦ Set.Icc a b) := by
    ext x; simp only [closedBox, mem_ofPred_eq, mem_preimage, mem_univ_pi]; rfl
  rw [hpre,
    hmp.measure_preimage (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet]
  change Measure.pi (fun _ : Fin n ↦ (volume : Measure ℝ)) _ = _
  rw [Measure.pi_pi]
  simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow (sub_nonneg.mpr hab)]

private theorem volume_hyperplane_eq_zero {n : ℕ} (i : Fin n) (c : ℝ) :
    volume {x : EuclideanSpace ℝ (Fin n) | x i = c} = 0 := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
  let S : Set (Fin n → ℝ) := {y | y i = c}
  have hS_meas : MeasurableSet S :=
    (isClosed_eq (continuous_apply i) continuous_const).measurableSet
  have hpre : {x : EuclideanSpace ℝ (Fin n) | x i = c} =
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm ⁻¹' S := by
    ext x; simp [S]
  rw [hpre, hmp.measure_preimage hS_meas.nullMeasurableSet]
  have hS_eq : S = Set.univ.pi (fun j : Fin n ↦ if j = i then ({c} : Set ℝ) else Set.univ) := by
    ext y
    simp only [S, mem_ofPred_eq, mem_univ_pi]
    constructor
    · intro h j; split_ifs with hji
      · subst hji; exact h
      · trivial
    · intro h; simpa using h i
  rw [hS_eq]
  change Measure.pi (fun _ : Fin n ↦ (volume : Measure ℝ)) _ = 0
  rw [Measure.pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp

/-- Each open grid subcube lies inside the open unit cube. -/
theorem subCube_subset_unitCube {n m : ℕ} (hm : 1 ≤ m) (p : Fin n → Fin m) :
    subCube m p ⊆ unitCube n := by
  intro x hx i
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  obtain ⟨hlo, hhi⟩ := hx i
  have hp0 : (0 : ℝ) ≤ (p i : ℝ) := Nat.cast_nonneg _
  have hp1 : ((p i : ℝ) + 1) ≤ (m : ℝ) := by exact_mod_cast (p i).isLt
  refine ⟨lt_of_le_of_lt (div_nonneg hp0 hm_pos.le) hlo,
    lt_of_lt_of_le hhi ((div_le_one hm_pos).mpr hp1)⟩

/-- Distinct grid subcubes are pairwise disjoint. -/
theorem pairwise_disjoint_subCube {n m : ℕ} :
    Pairwise fun p q : Fin n → Fin m ↦ Disjoint (subCube m p) (subCube m q) := by
  intro p q hpq
  rw [Set.disjoint_left]
  intro x hxp hxq
  apply hpq
  ext i
  obtain ⟨hplo, hphi⟩ := hxp i
  obtain ⟨hqlo, hqhi⟩ := hxq i
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : 0 < m := Fin.pos (p i)
    exact_mod_cast this
  have h1 : (p i : ℝ) < (q i : ℝ) + 1 := by
    have := lt_trans hplo hqhi
    exact (div_lt_div_iff_of_pos_right hm_pos).mp this
  have h2 : (q i : ℝ) < (p i : ℝ) + 1 := by
    have := lt_trans hqlo hphi
    exact (div_lt_div_iff_of_pos_right hm_pos).mp this
  have h1' : (p i : ℕ) < (q i : ℕ) + 1 := by exact_mod_cast h1
  have h2' : (q i : ℕ) < (p i : ℕ) + 1 := by exact_mod_cast h2
  omega

/-- The union of the `mⁿ` open grid subcubes exhausts `(0, 1)ⁿ` up to a Lebesgue null set. -/
theorem volume_unitCube_diff_iUnion_subCube {n m : ℕ} (hm : 1 ≤ m) :
    volume (unitCube n \ ⋃ p : Fin n → Fin m, subCube m p) = 0 := by
  have hsub : unitCube n \ ⋃ p : Fin n → Fin m, subCube m p ⊆
      ⋃ (i : Fin n) (r : Fin (m + 1)),
        {x : EuclideanSpace ℝ (Fin n) | x i = (r : ℝ) / (m : ℝ)} := by
    intro x ⟨hxQ, hnotU⟩
    by_contra hnotH
    simp only [mem_iUnion, mem_ofPred_eq, not_exists] at hnotU hnotH
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    let p : Fin n → Fin m := fun i ↦
      ⟨Nat.floor ((m : ℝ) * x i), by
        have hlt : (m : ℝ) * x i < (m : ℝ) := by nlinarith [(hxQ i).2]
        exact (Nat.floor_lt (mul_nonneg hm_pos.le (hxQ i).1.le)).mpr hlt⟩
    apply hnotU p
    intro i
    have hfl_le : ((p i : ℝ)) ≤ (m : ℝ) * x i :=
      Nat.floor_le (mul_nonneg hm_pos.le (hxQ i).1.le)
    have hlt_fl : (m : ℝ) * x i < (p i : ℝ) + 1 := Nat.lt_floor_add_one _
    have hne : x i ≠ (p i : ℝ) / (m : ℝ) := by
      have hp_lt : (p i : ℕ) < m + 1 := Nat.lt_succ_of_lt (p i).isLt
      exact hnotH i ⟨p i, hp_lt⟩
    have hlo_le : (p i : ℝ) / (m : ℝ) ≤ x i := (div_le_iff₀ hm_pos).mpr (by linarith)
    have hlo : (p i : ℝ) / (m : ℝ) < x i := lt_of_le_of_ne hlo_le hne.symm
    have hhi : x i < ((p i : ℝ) + 1) / (m : ℝ) := (lt_div_iff₀ hm_pos).mpr (by linarith)
    exact ⟨hlo, hhi⟩
  refine measure_mono_null hsub ?_
  refine measure_iUnion_null fun i ↦ measure_iUnion_null fun r ↦ ?_
  exact volume_hyperplane_eq_zero i ((r : ℝ) / (m : ℝ))

/-- Rank-one symmetric `k`-tensor `α ↦ (∏ i, ξᵢ^{αᵢ}) • v` on `{α : Fin n → ℕ // ∑ i, α i = k}`. -/
def rankOneTensor {n : ℕ} (k : ℕ) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ξ : EuclideanSpace ℝ (Fin n)) (v : V) :
    {α : Fin n → ℕ // ∑ i, α i = k} → V :=
  fun α ↦ (∏ i : Fin n, (ξ i) ^ (α.val i)) • v

/-- Evaluation formula for `rankOneTensor`. -/
@[simp]
theorem rankOneTensor_apply {n : ℕ} (k : ℕ) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ξ : EuclideanSpace ℝ (Fin n)) (v : V) (α : {α : Fin n → ℕ // ∑ i, α i = k}) :
    rankOneTensor k ξ v α = (∏ i : Fin n, (ξ i) ^ (α.val i)) • v := by
  simp only [rankOneTensor]

/-- The set of `n`-dimensional multi-indices of total order `k` is finite. -/
theorem finite_multiIndex (n k : ℕ) :
    Finite {α : Fin n → ℕ // ∑ i, α i = k} :=
  Finite.of_injective
    (f := fun α : {α : Fin n → ℕ // ∑ i, α i = k} ↦ fun i : Fin n ↦
      (⟨α.1 i, Nat.lt_succ_of_le (by
        have hle := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (α.1 j)) (Finset.mem_univ i)
        omega)⟩ : Fin (k + 1)))
    fun α β h ↦ by ext i; exact congrArg Fin.val (congrFun h i)

/-- In dimension `n ≥ 1`, the scalar monomial evaluations `α ↦ ∏ i, ξᵢ^{αᵢ}` over nonzero vectors
`ξ ≠ 0` span `{α : Fin n → ℕ // ∑ i, α i = k} → ℝ`. -/
private theorem span_scalar_rankOne_eq_top {n k : ℕ} (hn : 1 ≤ n) :
    Submodule.span ℝ (Set.range fun ξ : {ξ : EuclideanSpace ℝ (Fin n) // ξ ≠ 0} ↦
      (fun α : {α : Fin n → ℕ // ∑ i, α i = k} ↦ ∏ i : Fin n, (ξ.1 i) ^ (α.1 i))) = ⊤ := by
  let I := {α : Fin n → ℕ // ∑ i, α i = k}
  have _ : Finite I := finite_multiIndex n k
  let _ : Fintype I := Fintype.ofFinite I
  let S : Submodule ℝ (I → ℝ) :=
    Submodule.span ℝ (Set.range fun ξ : {ξ : EuclideanSpace ℝ (Fin n) // ξ ≠ 0} ↦
      (fun α : I ↦ ∏ i : Fin n, (ξ.1 i) ^ (α.1 i)))
  by_contra hne
  let e := (EuclideanSpace.equiv I ℝ).symm.toLinearEquiv
  let S' : Submodule ℝ (EuclideanSpace ℝ I) := S.map e.toLinearMap
  have hS'_ne : S' ≠ ⊤ := by
    intro htop
    apply hne
    rw [eq_top_iff]
    intro f _
    have hf : e f ∈ S' := by rw [htop]; trivial
    rcases hf with ⟨g, hg, hge⟩
    rwa [← e.injective hge]
  have horth_ne : S'ᗮ ≠ ⊥ := by
    intro hbot
    exact hS'_ne (by simpa [hbot] using S'.orthogonal_orthogonal.symm)
  obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
  let p : MvPolynomial (Fin n) ℝ :=
    ∑ α : I, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α.1) (c α)
  have hp_zero : p = 0 := by
    refine MvPolynomial.funext_set (fun _ : Fin n ↦ Set.Ioi (0 : ℝ))
      (fun _ ↦ Set.Ioi_infinite (0 : ℝ)) ?_
    intro x hx
    let ξ : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm x
    have hξ_ne : ξ ≠ 0 := by
      intro h0
      have hpos : (0 : ℝ) < x ⟨0, hn⟩ := hx ⟨0, hn⟩ (mem_univ _)
      have hval : ξ ⟨0, hn⟩ = 0 := by rw [h0]; rfl
      exact hpos.ne' hval
    have hmem_S : (fun α : I ↦ ∏ i : Fin n, (ξ i) ^ (α.1 i)) ∈ S :=
      Submodule.subset_span ⟨⟨ξ, hξ_ne⟩, rfl⟩
    have hmem_S' : e (fun α : I ↦ ∏ i : Fin n, (ξ i) ^ (α.1 i)) ∈ S' :=
      ⟨_, hmem_S, rfl⟩
    have hip : ⟪e (fun α : I ↦ ∏ i : Fin n, (ξ i) ^ (α.1 i)), c⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal S' c).mp hc_mem _ hmem_S'
    have heval : MvPolynomial.eval x p =
        ∑ α : I, c α * ∏ i : Fin n, (x i) ^ (α.1 i) := by
      simp only [p, map_sum, MvPolynomial.eval_monomial]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      congr 1
      rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      rfl
    rw [heval, map_zero]
    rw [PiLp.inner_apply] at hip
    have hsum_eq : (∑ α : I, c α * ∏ i : Fin n, (x i) ^ (α.1 i)) =
        ∑ α : I, ⟪(e fun β : I ↦ ∏ i : Fin n, (ξ i) ^ (β.1 i)) α, c α⟫_ℝ := by
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      simp [RCLike.inner_apply, e, ξ]
    rw [hsum_eq]
    exact hip
  apply hc_ne
  ext α
  have hcoeff : p.coeff (Finsupp.equivFunOnFinite.symm α.1) = 0 := by
    rw [hp_zero]; simp
  rw [MvPolynomial.coeff_sum] at hcoeff
  simp_rw [MvPolynomial.coeff_monomial] at hcoeff
  rw [Finset.sum_eq_single α] at hcoeff
  · simpa using hcoeff
  · intro β _ hβα
    have hne' : Finsupp.equivFunOnFinite.symm β.1 ≠ Finsupp.equivFunOnFinite.symm α.1 :=
      fun h ↦ hβα (Subtype.ext (Finsupp.equivFunOnFinite.symm.injective h))
    simp [hne']
  · intro h; exact absurd (Finset.mem_univ α) h

/-- In dimension `n ≥ 1`, there exists a finite basis of `{α : Fin n → ℕ // ∑ i, α i = k} → V`
consisting entirely of rank-one tensors `rankOneTensor k (ξ j) (v j)` with `ξ j ≠ 0`. -/
theorem exists_rankOne_basis {n k : ℕ} (hn : 1 ≤ n)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    ∃ (N : ℕ) (b : Module.Basis (Fin N) ℝ ({α : Fin n → ℕ // ∑ i, α i = k} → V))
      (ξ : Fin N → EuclideanSpace ℝ (Fin n)) (v : Fin N → V),
      (∀ j, ξ j ≠ 0) ∧ ∀ j, b j = rankOneTensor k (ξ j) (v j) := by
  let I := {α : Fin n → ℕ // ∑ i, α i = k}
  have _ : Finite I := finite_multiIndex n k
  let _ : Fintype I := Fintype.ofFinite I
  let Rset : Set (I → V) :=
    {T | ∃ (ξ : EuclideanSpace ℝ (Fin n)) (v : V), ξ ≠ 0 ∧ T = rankOneTensor k ξ v}
  have hspan : Submodule.span ℝ Rset = ⊤ := by
    rw [eq_top_iff]
    intro M _
    have hdecomp : M = ∑ α : I, fun β : I ↦ (if β = α then (1 : ℝ) else 0) • M α := by
      ext β
      rw [Finset.sum_apply, Finset.sum_eq_single β]
      · simp
      · intro α _ hαβ; simp [hαβ.symm]
      · intro h; exact absurd (Finset.mem_univ β) h
    rw [hdecomp]
    refine Submodule.sum_mem _ fun α _ ↦ ?_
    let δ : I → ℝ := fun β ↦ if β = α then 1 else 0
    have hδ_mem : δ ∈ Submodule.span ℝ
        (Set.range fun ξ : {ξ : EuclideanSpace ℝ (Fin n) // ξ ≠ 0} ↦
          (fun β : I ↦ ∏ i : Fin n, (ξ.1 i) ^ (β.1 i))) := by
      rw [span_scalar_rankOne_eq_top hn]; trivial
    have hmul_mem (f : I → ℝ) (hf : f ∈ Submodule.span ℝ
        (Set.range fun ξ : {ξ : EuclideanSpace ℝ (Fin n) // ξ ≠ 0} ↦
          (fun β : I ↦ ∏ i : Fin n, (ξ.1 i) ^ (β.1 i)))) :
        (fun β : I ↦ f β • M α) ∈ Submodule.span ℝ Rset := by
      refine Submodule.span_induction
        (p := fun f _ ↦ (fun β : I ↦ f β • M α) ∈ Submodule.span ℝ Rset) ?_ ?_ ?_ ?_ hf
      · rintro _ ⟨⟨ξ, hξ⟩, rfl⟩
        exact Submodule.subset_span ⟨ξ, M α, hξ, rfl⟩
      · have h0 : (fun β : I ↦ (0 : I → ℝ) β • M α) = 0 := by ext β; simp
        rw [h0]
        exact Submodule.zero_mem _
      · intro f g _ _ hf' hg'
        have heq : (fun β : I ↦ (f + g) β • M α) =
            (fun β : I ↦ f β • M α) + (fun β : I ↦ g β • M α) := by
          ext β; simp [add_smul]
        rw [heq]
        exact Submodule.add_mem _ hf' hg'
      · intro r f _ hf'
        have heq : (fun β : I ↦ (r • f) β • M α) = r • (fun β : I ↦ f β • M α) := by
          ext β; simp [smul_smul]
        rw [heq]
        exact Submodule.smul_mem _ r hf'
    exact hmul_mem δ hδ_mem
  obtain ⟨B, hBR, hspanB, hliB⟩ := exists_linearIndependent ℝ Rset
  have hB_span_top : Submodule.span ℝ B = ⊤ := by rw [hspanB, hspan]
  let b₀ : Module.Basis B ℝ (I → V) :=
    Module.Basis.mk hliB (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hB_span_top])
  have hfinB : Finite B := hliB.finite
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin B
  let b : Module.Basis (Fin N) ℝ (I → V) := b₀.reindex e
  have hmem (j : Fin N) :
      ∃ (ξ : EuclideanSpace ℝ (Fin n)) (v : V), ξ ≠ 0 ∧ b j = rankOneTensor k ξ v := by
    have hj : (e.symm j : I → V) ∈ Rset := hBR (e.symm j).property
    rcases hj with ⟨ξ, v, hξ, heq⟩
    refine ⟨ξ, v, hξ, ?_⟩
    simpa [b, b₀, Module.Basis.reindex_apply] using heq
  choose ξ v hξ hbj using hmem
  exact ⟨N, b, ξ, v, hξ, hbj⟩

private theorem contDiff_finset_prod {n : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin n) → ℝ} (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact contDiff_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Smooth cutoff `η` supported inside `unitCube n`, bounded in `[0, 1]`, and equal to `1` on
`closedBox n ε (1 - ε)`. -/
theorem exists_cube_cutoff {n : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    ∃ η : EuclideanSpace ℝ (Fin n) → ℝ,
      (ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ unitCube n) ∧
      (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
      ∀ x ∈ closedBox n ε (1 - ε), η x = 1 := by
  let b : ContDiffBump (1 / 2 : ℝ) :=
    { rIn := 1 / 2 - ε
      rOut := 1 / 2 - ε / 2
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith }
  let η : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ∏ i : Fin n, b (x i)
  have hη_cd : ContDiff ℝ ∞ η :=
    contDiff_finset_prod Finset.univ fun i _ ↦ by
      let pr : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
      exact b.contDiff.comp pr.contDiff
  have hη_bounds (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ η x ∧ η x ≤ 1 := by
    refine ⟨Finset.prod_nonneg fun i _ ↦ b.nonneg, ?_⟩
    have hle1 : ∀ s : Finset (Fin n), ∏ i ∈ s, b (x i) ≤ 1 := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        calc b (x a) * ∏ i ∈ s, b (x i)
            ≤ b (x a) * 1 := mul_le_mul_of_nonneg_left ih b.nonneg
          _ ≤ 1 := by linarith [b.le_one (x := x a)]
    exact hle1 Finset.univ
  have hη_supp_box : tsupport η ⊆ closedBox n (ε / 2) (1 - ε / 2) := by
    refine closure_minimal (fun x hx ↦ mem_closedBox.mpr fun i ↦ ?_)
      (isCompact_closedBox n (ε / 2) (1 - ε / 2)).isClosed
    have hbi : b (x i) ≠ 0 := by
      intro h0
      apply hx
      exact Finset.prod_eq_zero (Finset.mem_univ i) h0
    have hmem : x i ∈ Metric.ball (1 / 2 : ℝ) b.rOut := b.support_eq ▸ hbi
    rw [Metric.mem_ball, Real.dist_eq] at hmem
    have hlt : |x i - 1 / 2| < 1 / 2 - ε / 2 := hmem
    rw [abs_lt] at hlt
    exact ⟨by linarith, by linarith⟩
  have hbox_sub : closedBox n (ε / 2) (1 - ε / 2) ⊆ unitCube n := fun x hx ↦
    mem_unitCube.mpr fun i ↦ ⟨by linarith [(mem_closedBox.mp hx i).1],
      by linarith [(mem_closedBox.mp hx i).2]⟩
  have hη_compact : HasCompactSupport η :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBox n (ε / 2) (1 - ε / 2))
      (subset_closure.trans hη_supp_box)
  have hη_one (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ closedBox n ε (1 - ε)) : η x = 1 := by
    refine Finset.prod_eq_one fun i _ ↦ b.one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, Real.dist_eq]
    change |x i - 1 / 2| ≤ 1 / 2 - ε
    rw [abs_le]
    exact ⟨by linarith [(mem_closedBox.mp hx i).1], by linarith [(mem_closedBox.mp hx i).2]⟩
  exact ⟨η, ⟨hη_cd, hη_compact, hη_supp_box.trans hbox_sub⟩, hη_bounds, hη_one⟩

/-- Affine change of variables on a subcube `subCube m p` to `unitCube n`. -/
theorem setIntegral_subCube_comp_affine {n m : ℕ} (hm : 1 ≤ m) (p : Fin n → Fin m)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    (∫ x in subCube m p,
        g ((m : ℝ) • x - (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ (p i : ℝ)))) =
      ((m : ℝ) ^ n)⁻¹ * ∫ y in unitCube n, g y := by
  let b : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ (p i : ℝ))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hpre : (fun x : EuclideanSpace ℝ (Fin n) ↦ (m : ℝ) • x - b) ⁻¹' unitCube n =
      subCube m p := by
    ext x
    simp only [mem_preimage, mem_unitCube, mem_subCube, mem_Ioo]
    refine forall_congr' fun i ↦ ?_
    have hcoord : ((m : ℝ) • x - b) i = (m : ℝ) * x i - (p i : ℝ) := by simp [b]
    rw [hcoord]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(div_lt_iff₀ hm_pos).mpr (by linarith), (lt_div_iff₀ hm_pos).mpr (by linarith)⟩
    · rintro ⟨h1, h2⟩
      have h1' := (div_lt_iff₀ hm_pos).mp h1
      have h2' := (lt_div_iff₀ hm_pos).mp h2
      exact ⟨by linarith, by linarith⟩
  have hmeas_sub : MeasurableSet (subCube m p) := (isOpen_subCube m p).measurableSet
  have hmeas_unit : MeasurableSet (unitCube n) := (isOpen_unitCube n).measurableSet
  rw [← integral_indicator hmeas_sub, ← integral_indicator hmeas_unit]
  have hind : (subCube m p).indicator (fun x ↦ g ((m : ℝ) • x - b)) =
      fun x ↦ (unitCube n).indicator g ((m : ℝ) • x - b) := by
    ext x
    by_cases hx : x ∈ subCube m p
    · have hx' : (m : ℝ) • x - b ∈ unitCube n := by rwa [← hpre] at hx
      simp [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
    · have hx' : (m : ℝ) • x - b ∉ unitCube n := by rwa [← hpre] at hx
      simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
  rw [hind]
  have h1 := Measure.integral_comp_smul_of_nonneg (μ := volume)
    (fun z : EuclideanSpace ℝ (Fin n) ↦ (unitCube n).indicator g (z - b)) (m : ℝ) (hR := hm_pos.le)
  rw [h1, finrank_euclideanSpace_fin, smul_eq_mul, integral_sub_right_eq_self]

/-- Quantitative high-frequency periodic averaging over the closed box `[ε, 1 - ε]^(n' + 1)`
along a nonzero direction `ξ` with `ξ i₀ ≠ 0`. -/
theorem setIntegral_closedBox_periodic_inner_le {n' : ℕ}
    {F : ℝ → ℝ} (hF_cont : Continuous F) (hF_per : Function.Periodic F 1)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ t, |F t| ≤ B)
    {ξ : EuclideanSpace ℝ (Fin (n' + 1))} {i₀ : Fin (n' + 1)} (hi₀ : ξ i₀ ≠ 0)
    {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε < 1 / 4) {N : ℕ} (hN : 1 ≤ N) :
    (∫ x in closedBox (n' + 1) ε (1 - ε), F ((N : ℝ) * ⟪x, ξ⟫_ℝ)) ≤
      (1 - 2 * ε) ^ (n' + 1) * (∫ u in (0 : ℝ)..1, F u) +
        (1 - 2 * ε) ^ n' * ((2 * B / |ξ i₀|) / (N : ℝ)) := by
  let e1 := (MeasurableEquiv.toLp 2 (Fin (n' + 1) → ℝ)).symm
  let e2 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n' + 1) ↦ ℝ) i₀
  let e := e1.trans e2
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n' + 1) ↦ ℝ) i₀).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n' + 1)))
  have he1 (x : EuclideanSpace ℝ (Fin (n' + 1))) : (e x).1 = x i₀ := rfl
  have he2 (x : EuclideanSpace ℝ (Fin (n' + 1))) (j : Fin n') :
      (e x).2 j = x (i₀.succAbove j) := rfl
  let s : Set ℝ := Set.Icc ε (1 - ε)
  let t : Set (Fin n' → ℝ) := Set.univ.pi fun _ : Fin n' ↦ Set.Icc ε (1 - ε)
  have hpre : closedBox (n' + 1) ε (1 - ε) = e ⁻¹' (s ×ˢ t) := by
    ext x
    simp only [mem_closedBox, mem_preimage, mem_prod, mem_univ_pi, s, t, he1, he2]
    constructor
    · intro hx
      exact ⟨hx i₀, fun j ↦ hx (i₀.succAbove j)⟩
    · rintro ⟨h0, hrest⟩ i
      by_cases hi : i = i₀
      · subst hi; exact h0
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
        exact hrest j
  have hphase (x : EuclideanSpace ℝ (Fin (n' + 1))) :
      (N : ℝ) * ⟪x, ξ⟫_ℝ =
        (N : ℝ) * ξ i₀ * (e x).1 +
          (N : ℝ) * ∑ j : Fin n', ξ (i₀.succAbove j) * (e x).2 j := by
    have hip : ⟪x, ξ⟫_ℝ = ∑ i : Fin (n' + 1), ξ i * x i := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [RCLike.inner_apply]
    rw [hip, Fin.sum_univ_succAbove _ i₀, he1]
    simp_rw [he2]
    ring
  let G : ℝ × (Fin n' → ℝ) → ℝ := fun z ↦
    F ((N : ℝ) * ξ i₀ * z.1 + (N : ℝ) * ∑ j : Fin n', ξ (i₀.succAbove j) * z.2 j)
  have hG_cont : Continuous G := by
    refine hF_cont.comp ((continuous_const.mul continuous_fst).add (continuous_const.mul ?_))
    have hsum : Continuous (fun y : Fin n' → ℝ ↦ ∑ j : Fin n', ξ (i₀.succAbove j) * y j) := by
      fun_prop
    exact hsum.comp continuous_snd
  have hbox_eq : (∫ x in closedBox (n' + 1) ε (1 - ε), F ((N : ℝ) * ⟪x, ξ⟫_ℝ)) =
      ∫ z in s ×ˢ t, G z ∂(volume.prod volume) := by
    have hfun : (fun x : EuclideanSpace ℝ (Fin (n' + 1)) ↦ F ((N : ℝ) * ⟪x, ξ⟫_ℝ)) =
        fun x ↦ G (e x) := funext fun x ↦ by simp only [G, hphase x]
    rw [hpre, hfun, hmp.setIntegral_preimage_emb e.measurableEmbedding]
  have hst_compact : IsCompact (s ×ˢ t) :=
    isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hG_int : IntegrableOn G (s ×ˢ t) (volume.prod volume) :=
    hG_cont.continuousOn.integrableOn_compact hst_compact
  have hfub : (∫ z in s ×ˢ t, G z ∂(volume.prod volume)) =
      ∫ y in t, ∫ u in s, G (u, y) := by
    simp only [← Measure.prod_restrict s t]
    exact integral_prod_symm G (by simpa only [IntegrableOn, ← Measure.prod_restrict] using hG_int)
  rw [hbox_eq, hfub]
  have hinner_le (y : Fin n' → ℝ) :
      (∫ u in s, G (u, y)) ≤
        (1 - 2 * ε) * (∫ u in (0 : ℝ)..1, F u) + (2 * B / |ξ i₀|) / (N : ℝ) := by
    have h1 : (∫ u in s, G (u, y)) = ∫ u in ε..(1 - ε), G (u, y) := by
      rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Icc_eq_integral_Ioc]
    rw [h1]
    have hbd := abs_intervalIntegral_periodic_mul_sub_le hF_cont hF_per hB0 hB
      (a := ε) (b := 1 - ε) (by linarith) hi₀ hN
      ((N : ℝ) * ∑ j : Fin n', ξ (i₀.succAbove j) * y j)
    have hlen : (1 - ε) - ε = 1 - 2 * ε := by ring
    rw [hlen] at hbd
    linarith [(abs_le.mp hbd).2]
  have ht_meas : MeasurableSet t := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have h12e : 0 ≤ 1 - 2 * ε := by linarith
  have ht_vol : volume t = ENNReal.ofReal ((1 - 2 * ε) ^ n') := by
    change Measure.pi (fun _ : Fin n' ↦ (volume : Measure ℝ)) _ = _
    rw [Measure.pi_pi]
    simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hlen : (1 - ε) - ε = 1 - 2 * ε := by ring
    rw [hlen, ENNReal.ofReal_pow h12e]
  have ht_vol_real : volume.real t = (1 - 2 * ε) ^ n' := by
    rw [Measure.real, ht_vol, ENNReal.toReal_ofReal (pow_nonneg h12e n')]
  have hint_y : IntegrableOn (fun y ↦ ∫ u in s, G (u, y)) t volume := by
    have hint' : Integrable G ((volume.restrict s).prod (volume.restrict t)) := by
      simpa only [IntegrableOn, ← Measure.prod_restrict] using hG_int
    exact hint'.integral_prod_right
  have hint_c : IntegrableOn (fun _ : Fin n' → ℝ ↦
      (1 - 2 * ε) * (∫ u in (0 : ℝ)..1, F u) + (2 * B / |ξ i₀|) / (N : ℝ)) t volume :=
    integrableOn_const (by rw [ht_vol]; exact ENNReal.ofReal_ne_top)
  have hmono := setIntegral_mono_on hint_y hint_c ht_meas fun y _ ↦ hinner_le y
  rw [setIntegral_const, smul_eq_mul, ht_vol_real] at hmono
  calc (∫ y in t, ∫ u in s, G (u, y))
      ≤ (1 - 2 * ε) ^ n' * ((1 - 2 * ε) * (∫ u in (0 : ℝ)..1, F u) +
          (2 * B / |ξ i₀|) / (N : ℝ)) := hmono
    _ = (1 - 2 * ε) ^ (n' + 1) * (∫ u in (0 : ℝ)..1, F u) +
          (1 - 2 * ε) ^ n' * ((2 * B / |ξ i₀|) / (N : ℝ)) := by ring

private theorem integrable_finset_sum_aux {n : ℕ} {ι Y : Type*}
    [NormedAddCommGroup Y] (s : Finset ι) {f : ι → EuclideanSpace ℝ (Fin n) → Y}
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) volume := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp_rw [Finset.sum_empty]
    exact integrable_zero (EuclideanSpace ℝ (Fin n)) Y volume
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum_aux {n : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin n) → ℝ} (hf : ∀ i ∈ s, Integrable (f i) volume) :
    (∫ x, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_aux s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Applying a locally integrable operator-valued field to a continuous compactly supported vector
field yields a Bochner integrable function on `ℝⁿ`. -/
theorem integrable_locInt_clm_apply {n : ℕ} {V Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : EuclideanSpace ℝ (Fin n) → (V →L[ℝ] Y)} (hA : LocallyIntegrable A volume)
    {g : EuclideanSpace ℝ (Fin n) → V} (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) :
    Integrable (fun x ↦ A x (g x)) volume := by
  have hK : IsCompact (tsupport g) := hg_supp
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hg_cont.continuousOn
  have hdom_int : Integrable ((tsupport g).indicator (fun x ↦ max M 0 * ‖A x‖)) volume :=
    (integrable_indicator_iff hK.measurableSet).mpr
      ((hA.integrableOn_isCompact hK).norm.const_mul (max M 0))
  have haesm : AEStronglyMeasurable (fun x ↦ A x (g x)) volume :=
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hA.aestronglyMeasurable.prodMk hg_cont.aestronglyMeasurable)
  refine hdom_int.mono' haesm (.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ tsupport g
  · rw [Set.indicator_of_mem hx]
    calc ‖A x (g x)‖ ≤ ‖A x‖ * ‖g x‖ := (A x).le_opNorm (g x)
      _ ≤ ‖A x‖ * max M 0 := mul_le_mul_of_nonneg_left ((hM x hx).trans (le_max_left M 0))
          (norm_nonneg _)
      _ = max M 0 * ‖A x‖ := mul_comm _ _
  · rw [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, map_zero, norm_zero]

/-- Applying a locally integrable homogeneous `k`-th order differential operator to a smooth
compactly supported test field yields a Bochner integrable function on `ℝⁿ`. -/
theorem integrable_locInt_kthOrder {n k : ℕ} {V Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [Fintype {α : Fin n → ℕ // ∑ i, α i = k}]
    {A : {α : Fin n → ℕ // ∑ i, α i = k} → EuclideanSpace ℝ (Fin n) → (V →L[ℝ] Y)}
    (hA : ∀ α, LocallyIntegrable (A α) volume)
    {φ : EuclideanSpace ℝ (Fin n) → V} (hφ_cd : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ) :
    Integrable (fun x ↦ ∑ α : {α : Fin n → ℕ // ∑ i, α i = k},
      A α x (seqDeriv (multiIndexList α.val) φ x)) volume := by
  refine integrable_finset_sum_aux Finset.univ fun α _ ↦ ?_
  have hcd := contDiff_seqDeriv (multiIndexList α.val) hφ_cd
  have hsupp : HasCompactSupport (seqDeriv (multiIndexList α.val) φ) :=
    HasCompactSupport.of_support_subset_isCompact hφ_supp
      ((subset_tsupport _).trans (tsupport_seqDeriv_subset _ _))
  exact integrable_locInt_clm_apply (hA α) hcd.continuous hsupp

/-- Quantitative comparison between the `L¹` norm of a variable-coefficient `k`-th order operator
evaluated on a dilated test field `ψ(x) = r^k φ(r⁻¹ (x - x₀))` and its frozen-coefficient limit at
`x₀`. -/
theorem abs_integral_kthOrder_sub_frozen_le {n k : ℕ} {V Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [Fintype {α : Fin n → ℕ // ∑ i, α i = k}]
    {A : {α : Fin n → ℕ // ∑ i, α i = k} → EuclideanSpace ℝ (Fin n) → (V →L[ℝ] Y)}
    (hA : ∀ α, LocallyIntegrable (A α) volume) (x₀ : EuclideanSpace ℝ (Fin n))
    {φ : EuclideanSpace ℝ (Fin n) → V} (hφ_cd : ContDiff ℝ ∞ φ)
    {r R : ℝ} (hr : 0 < r) (hsuppR : tsupport φ ⊆ closedBall 0 R)
    {Mφ : {α : Fin n → ℕ // ∑ i, α i = k} → ℝ}
    (hMφ : ∀ α y, ‖seqDeriv (multiIndexList α.val) φ y‖ ≤ Mφ α) :
    |(∫ x, ‖∑ α : {α : Fin n → ℕ // ∑ i, α i = k},
        A α x (seqDeriv (multiIndexList α.val) (fun z ↦ (r ^ k) • φ (r⁻¹ • (z - x₀))) x)‖) -
      r ^ n * ∫ y, ‖∑ α : {α : Fin n → ℕ // ∑ i, α i = k},
        A α x₀ (seqDeriv (multiIndexList α.val) φ y)‖| ≤
      ∑ α : {α : Fin n → ℕ // ∑ i, α i = k},
        Mφ α * ∫ x in closedBall x₀ (r * R), ‖A α x - A α x₀‖ := by
  let ψ : EuclideanSpace ℝ (Fin n) → V := fun z ↦ (r ^ k) • φ (r⁻¹ • (z - x₀))
  let I := {α : Fin n → ℕ // ∑ i, α i = k}
  have haff_cd : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦ r⁻¹ • x + (-(r⁻¹ • x₀))) :=
    ((r⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).contDiff).add contDiff_const
  have hcomp_cd : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦ φ (r⁻¹ • x + (-(r⁻¹ • x₀)))) :=
    hφ_cd.comp haff_cd
  have hψ_eq : ψ = fun x ↦ (r ^ k) • φ (r⁻¹ • x + (-(r⁻¹ • x₀))) := by
    ext x; simp only [ψ]; rw [smul_sub, sub_eq_add_neg]
  have hψ_cd : ContDiff ℝ ∞ ψ := by
    rw [hψ_eq]; exact contDiff_const.smul hcomp_cd
  have hψ_supp_ball : tsupport ψ ⊆ closedBall x₀ (r * R) := by
    have hsub1 : tsupport ψ ⊆ tsupport (fun x ↦ φ (r⁻¹ • (x - x₀))) :=
      tsupport_smul_subset_right _ _
    have hsub2 : tsupport (fun x ↦ φ (r⁻¹ • (x - x₀))) ⊆
        (fun x ↦ r⁻¹ • (x - x₀)) ⁻¹' tsupport φ :=
      tsupport_comp_subset_preimage φ (by fun_prop)
    refine (hsub1.trans hsub2).trans fun x hx ↦ ?_
    have hmem : r⁻¹ • (x - x₀) ∈ closedBall 0 R := hsuppR hx
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr)] at hmem
    rw [mem_closedBall, dist_eq_norm]
    calc ‖x - x₀‖ = r * (r⁻¹ * ‖x - x₀‖) := by rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
      _ ≤ r * R := mul_le_mul_of_nonneg_left hmem hr.le
  have hψ_supp : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ (r * R))
      (subset_closure.trans hψ_supp_ball)
  have hderiv_ψ (α : I) (x : EuclideanSpace ℝ (Fin n)) :
      seqDeriv (multiIndexList α.1) ψ x = seqDeriv (multiIndexList α.1) φ (r⁻¹ • (x - x₀)) := by
    have hsm := congrFun (seqDeriv_smul (multiIndexList α.1) (r ^ k) hcomp_cd) x
    have hcomp := congrFun (seqDeriv_comp_smul_add (multiIndexList α.1) hφ_cd r⁻¹ (-(r⁻¹ • x₀))) x
    rw [hψ_eq, hsm, hcomp, length_multiIndexList, α.2, smul_smul, ← mul_pow,
      mul_inv_cancel₀ hr.ne', one_pow, one_smul, ← sub_eq_add_neg, ← smul_sub]
  have hfrozen_int :
      (∫ x, ‖∑ α : I, A α x₀ (seqDeriv (multiIndexList α.1) ψ x)‖) =
        r ^ n * ∫ y, ‖∑ α : I, A α x₀ (seqDeriv (multiIndexList α.1) φ y)‖ := by
    simp_rw [hderiv_ψ]
    rw [integral_sub_right_eq_self
      (fun z : EuclideanSpace ℝ (Fin n) ↦
        ‖∑ α : I, A α x₀ (seqDeriv (multiIndexList α.1) φ (r⁻¹ • z))‖) x₀,
      Measure.integral_comp_inv_smul_of_nonneg volume
        (fun y : EuclideanSpace ℝ (Fin n) ↦
          ‖∑ α : I, A α x₀ (seqDeriv (multiIndexList α.1) φ y)‖) hr.le,
      finrank_euclideanSpace_fin, smul_eq_mul]
  change |(∫ x, ‖∑ α : I, A α x (seqDeriv (multiIndexList α.1) ψ x)‖) -
      r ^ n * ∫ y, ‖∑ α : I, A α x₀ (seqDeriv (multiIndexList α.1) φ y)‖| ≤ _
  rw [← hfrozen_int]
  have hA₀ : ∀ α : I, LocallyIntegrable (fun _ : EuclideanSpace ℝ (Fin n) ↦ A α x₀) volume :=
    fun _ ↦ locallyIntegrable_const _
  have hint1 : Integrable (fun x ↦ ‖∑ α : I, A α x (seqDeriv (multiIndexList α.1) ψ x)‖) volume :=
    (integrable_locInt_kthOrder hA hψ_cd hψ_supp).norm
  have hint2 : Integrable (fun x ↦ ‖∑ α : I, A α x₀ (seqDeriv (multiIndexList α.1) ψ x)‖) volume :=
    (integrable_locInt_kthOrder hA₀ hψ_cd hψ_supp).norm
  have hball_meas : MeasurableSet (closedBall x₀ (r * R)) := isClosed_closedBall.measurableSet
  have hball_comp : IsCompact (closedBall x₀ (r * R)) := isCompact_closedBall x₀ (r * R)
  have hint_err (α : I) :
      Integrable ((closedBall x₀ (r * R)).indicator (fun x ↦ Mφ α * ‖A α x - A α x₀‖)) volume := by
    have hsub_int : IntegrableOn (fun x ↦ A α x - A α x₀) (closedBall x₀ (r * R)) volume :=
      ((hA α).integrableOn_isCompact hball_comp).sub
        ((locallyIntegrable_const (A α x₀)).integrableOn_isCompact hball_comp)
    exact (integrable_indicator_iff hball_meas).mpr (hsub_int.norm.const_mul (Mφ α))
  have hint_sum : Integrable (fun x ↦ ∑ α : I,
      (closedBall x₀ (r * R)).indicator (fun y ↦ Mφ α * ‖A α y - A α x₀‖) x) volume :=
    integrable_finset_sum_aux Finset.univ fun α _ ↦ hint_err α
  have hpt (x : EuclideanSpace ℝ (Fin n)) :
      |‖∑ α : I, A α x (seqDeriv (multiIndexList α.1) ψ x)‖ -
        ‖∑ α : I, A α x₀ (seqDeriv (multiIndexList α.1) ψ x)‖| ≤
        ∑ α : I, (closedBall x₀ (r * R)).indicator (fun y ↦ Mφ α * ‖A α y - A α x₀‖) x := by
    calc |‖∑ α : I, A α x (seqDeriv (multiIndexList α.1) ψ x)‖ -
            ‖∑ α : I, A α x₀ (seqDeriv (multiIndexList α.1) ψ x)‖|
        ≤ ‖(∑ α : I, A α x (seqDeriv (multiIndexList α.1) ψ x)) -
            ∑ α : I, A α x₀ (seqDeriv (multiIndexList α.1) ψ x)‖ :=
          abs_norm_sub_norm_le _ _
      _ = ‖∑ α : I, (A α x - A α x₀) (seqDeriv (multiIndexList α.1) ψ x)‖ := by
          rw [← Finset.sum_sub_distrib]; rfl
      _ ≤ ∑ α : I, ‖(A α x - A α x₀) (seqDeriv (multiIndexList α.1) ψ x)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ α : I, (closedBall x₀ (r * R)).indicator (fun y ↦ Mφ α * ‖A α y - A α x₀‖) x := by
          refine Finset.sum_le_sum fun α _ ↦ ?_
          by_cases hx : x ∈ closedBall x₀ (r * R)
          · rw [Set.indicator_of_mem hx, hderiv_ψ α x]
            calc ‖(A α x - A α x₀) (seqDeriv (multiIndexList α.1) φ (r⁻¹ • (x - x₀)))‖
                ≤ ‖A α x - A α x₀‖ * ‖seqDeriv (multiIndexList α.1) φ (r⁻¹ • (x - x₀))‖ :=
                  (A α x - A α x₀).le_opNorm _
              _ ≤ ‖A α x - A α x₀‖ * Mφ α :=
                  mul_le_mul_of_nonneg_left (hMφ α _) (norm_nonneg _)
              _ = Mφ α * ‖A α x - A α x₀‖ := mul_comm _ _
          · have hnot : x ∉ tsupport (seqDeriv (multiIndexList α.1) ψ) :=
              fun h ↦ hx (hψ_supp_ball (tsupport_seqDeriv_subset _ _ h))
            rw [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hnot,
              map_zero, norm_zero]
  have hsub_int :
      (∫ x, ‖∑ α : I, A α x (seqDeriv (multiIndexList α.1) ψ x)‖) -
        (∫ x, ‖∑ α : I, A α x₀ (seqDeriv (multiIndexList α.1) ψ x)‖) =
        ∫ x, (‖∑ α : I, A α x (seqDeriv (multiIndexList α.1) ψ x)‖ -
          ‖∑ α : I, A α x₀ (seqDeriv (multiIndexList α.1) ψ x)‖) :=
    (integral_sub hint1 hint2).symm
  rw [hsub_int]
  calc |∫ x, (‖∑ α : I, A α x (seqDeriv (multiIndexList α.1) ψ x)‖ -
          ‖∑ α : I, A α x₀ (seqDeriv (multiIndexList α.1) ψ x)‖)|
      ≤ ∫ x, |‖∑ α : I, A α x (seqDeriv (multiIndexList α.1) ψ x)‖ -
          ‖∑ α : I, A α x₀ (seqDeriv (multiIndexList α.1) ψ x)‖| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x, ∑ α : I,
          (closedBall x₀ (r * R)).indicator (fun y ↦ Mφ α * ‖A α y - A α x₀‖) x :=
        integral_mono (hint1.sub hint2).abs hint_sum hpt
    _ = ∑ α : I, ∫ x, (closedBall x₀ (r * R)).indicator (fun y ↦ Mφ α * ‖A α y - A α x₀‖) x :=
        integral_finset_sum_aux Finset.univ fun α _ ↦ hint_err α
    _ = ∑ α : I, Mφ α * ∫ x in closedBall x₀ (r * R), ‖A α x - A α x₀‖ := by
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [integral_indicator hball_meas, integral_const_mul]

end CubeAndRankOne

end PaperLib
