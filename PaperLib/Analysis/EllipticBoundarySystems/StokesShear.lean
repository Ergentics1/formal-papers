/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.StokesBogovskii
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Sobolev.W1p.Symmetry
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Sheared Half-Space Stokes Operators and Difference-Quotient Identities

Defines the extended half-space orthonormal basis `halfSpaceBasis`, the sheared half-space gradient
`shearGrad`, the sheared divergence `shearDiv`, the bounded `C^m` vector-valued coefficient
predicate `IsBoundedContDiffVec`, the unified Dirichlet/Neumann flattened weak Stokes predicate
`IsWeakFlattenedStokes`, and tangential difference quotients `tangDQ` on
`H = normalHalfSpace 0 ⊆ WithLp 2 (ℝ × E)`.

Proves algebraic, `MemLp`, and norm/Lipschitz properties of these operators together with:
1. Exact discrete tangential difference-quotient identities for the sheared viscous bilinear form
   (`setIntegral_shearGrad_diffQuot`) and pressure-divergence pairing
   (`setIntegral_shearDiv_diffQuot`).
2. The almost-everywhere tangential difference-quotient identity for the sheared divergence
   (`shearDiv_tangDQ_ae`).
3. `L²` integral bounds for the sheared gradient pairing and difference-quotient commutator terms
   (`abs_integral_shearGrad_inner_le`, `abs_integral_shearGrad_err_left_le`,
   `abs_integral_mul_sum_inner_fst_le`).
-/

public section

noncomputable section

open scoped ENNReal NNReal InnerProductSpace Real Topology
open MeasureTheory Set Filter TopologicalSpace ContinuousLinearMap

namespace TauCeti.PDE

section FlattenedStokesDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Canonical orthonormal basis of `WithLp 2 (ℝ × E)` extending `b : OrthonormalBasis ι ℝ E`
by the unit normal vector `e₀ = (1, 0)`. -/
def halfSpaceBasis {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    OrthonormalBasis (Option ι) ℝ (WithLp 2 (ℝ × E)) :=
  OrthonormalBasis.mkOfOrthogonalEqBot
    (v := fun o => match o with
      | none => WithLp.toLp 2 (1, (0 : E))
      | some i => WithLp.toLp 2 ((0 : ℝ), b i))
    (by
      classical
      rw [orthonormal_iff_ite]
      intro o₁ o₂
      cases o₁ with
      | none =>
        cases o₂ with
        | none => simp
        | some j => simp
      | some i =>
        cases o₂ with
        | none => simp
        | some j =>
          simpa using orthonormal_iff_ite.1 b.orthonormal i j)
    (by
      rw [Submodule.eq_bot_iff]
      intro x hx
      rw [Submodule.mem_orthogonal] at hx
      have hfst : x.fst = 0 := by
        have h0 := hx (WithLp.toLp 2 (1, (0 : E)))
          (Submodule.subset_span ⟨none, rfl⟩)
        simpa using h0
      have hsnd : x.snd = 0 := by
        apply b.repr.injective
        ext i
        have hi := hx (WithLp.toLp 2 ((0 : ℝ), b i))
          (Submodule.subset_span ⟨some i, rfl⟩)
        simpa [OrthonormalBasis.repr_apply_apply] using hi
      apply WithLp.ofLp_injective 2
      exact Prod.ext hfst hsnd)

@[simp]
theorem halfSpaceBasis_none {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    halfSpaceBasis b none = WithLp.toLp 2 (1, (0 : E)) := by
  simp [halfSpaceBasis]

@[simp]
theorem halfSpaceBasis_some {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (i : ι) :
    halfSpaceBasis b (some i) = WithLp.toLp 2 ((0 : ℝ), b i) := by
  simp [halfSpaceBasis]

/-- Sheared physical gradient `(∂_t u, ∇_{y'} u - (∂_t u) a(y'))` induced by the flattening
diffeomorphism `(t, y') ↦ (t + ψ(y'), y')` with `a = ∇ψ`. -/
def shearGrad (v : E) (g : WithLp 2 (ℝ × E)) : WithLp 2 (ℝ × E) :=
  WithLp.toLp 2 (g.fst, g.snd - g.fst • v)

@[simp]
theorem fst_shearGrad (v : E) (g : WithLp 2 (ℝ × E)) :
    (shearGrad v g).fst = g.fst := by
  simp [shearGrad]

@[simp]
theorem snd_shearGrad (v : E) (g : WithLp 2 (ℝ × E)) :
    (shearGrad v g).snd = g.snd - g.fst • v := by
  simp [shearGrad]

@[simp]
theorem shearGrad_zero_right (v : E) : shearGrad v (0 : WithLp 2 (ℝ × E)) = 0 := by
  apply WithLp.ofLp_injective 2
  ext <;> simp [shearGrad]

@[simp]
theorem shearGrad_add (v : E) (g₁ g₂ : WithLp 2 (ℝ × E)) :
    shearGrad v (g₁ + g₂) = shearGrad v g₁ + shearGrad v g₂ := by
  apply WithLp.ofLp_injective 2
  ext
  · rfl
  · simp [shearGrad, add_smul, sub_add_sub_comm]

@[simp]
theorem shearGrad_sub (v : E) (g₁ g₂ : WithLp 2 (ℝ × E)) :
    shearGrad v (g₁ - g₂) = shearGrad v g₁ - shearGrad v g₂ := by
  apply WithLp.ofLp_injective 2
  ext
  · rfl
  · simp [shearGrad, sub_smul, sub_sub_sub_comm]

@[simp]
theorem shearGrad_neg (v : E) (g : WithLp 2 (ℝ × E)) :
    shearGrad v (-g) = -shearGrad v g := by
  apply WithLp.ofLp_injective 2
  ext
  · rfl
  · simp [shearGrad, neg_smul, sub_eq_add_neg, add_comm]

@[simp]
theorem shearGrad_smul (v : E) (c : ℝ) (g : WithLp 2 (ℝ × E)) :
    shearGrad v (c • g) = c • shearGrad v g := by
  apply WithLp.ofLp_injective 2
  ext
  · rfl
  · simp [shearGrad, smul_sub, mul_smul]

theorem shearGrad_sub_coeff (v₁ v₂ : E) (g : WithLp 2 (ℝ × E)) :
    shearGrad v₁ g - shearGrad v₂ g = WithLp.toLp 2 ((0 : ℝ), g.fst • (v₂ - v₁)) := by
  apply WithLp.ofLp_injective 2
  ext
  · simp [shearGrad]
  · simp only [WithLp.ofLp_sub, Prod.snd_sub, shearGrad, smul_sub]
    abel

theorem norm_shearGrad_le (v : E) (g : WithLp 2 (ℝ × E)) :
    ‖shearGrad v g‖ ≤ (1 + ‖v‖) * ‖g‖ := by
  have heq : shearGrad v g = g - WithLp.toLp 2 ((0 : ℝ), g.fst • v) := by
    apply WithLp.ofLp_injective 2
    ext <;> simp [shearGrad]
  rw [heq]
  have hfst : |g.fst| ≤ ‖g‖ := by
    have hsq : g.fst ^ 2 ≤ ‖g‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp [Real.norm_eq_abs]
    simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq
  have h2 : ‖WithLp.toLp 2 ((0 : ℝ), g.fst • v)‖ = |g.fst| * ‖v‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), WithLp.prod_norm_sq_eq_of_L2]
    simp [norm_smul, Real.norm_eq_abs, mul_pow]
  calc ‖g - WithLp.toLp 2 ((0 : ℝ), g.fst • v)‖
      ≤ ‖g‖ + ‖WithLp.toLp 2 ((0 : ℝ), g.fst • v)‖ := norm_sub_le _ _
    _ = ‖g‖ + |g.fst| * ‖v‖ := by rw [h2]
    _ ≤ ‖g‖ + ‖g‖ * ‖v‖ := by gcongr
    _ = (1 + ‖v‖) * ‖g‖ := by ring

theorem norm_shearGrad_sq_le (v : E) (g : WithLp 2 (ℝ × E)) :
    ‖shearGrad v g‖ ^ 2 ≤ 2 * (1 + ‖v‖ ^ 2) * ‖g‖ ^ 2 := by
  have h1 := norm_shearGrad_le v g
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h2 : (1 + ‖v‖) ^ 2 ≤ 2 * (1 + ‖v‖ ^ 2) := by nlinarith [sq_nonneg (1 - ‖v‖)]
  calc ‖shearGrad v g‖ ^ 2 ≤ ((1 + ‖v‖) * ‖g‖) ^ 2 := hsq
    _ = (1 + ‖v‖) ^ 2 * ‖g‖ ^ 2 := mul_pow _ _ 2
    _ ≤ 2 * (1 + ‖v‖ ^ 2) * ‖g‖ ^ 2 := by gcongr

theorem norm_sq_le_shearGrad (v : E) (g : WithLp 2 (ℝ × E)) :
    ‖g‖ ^ 2 ≤ 2 * (1 + ‖v‖ ^ 2) * ‖shearGrad v g‖ ^ 2 := by
  have hrec : g = shearGrad (-v) (shearGrad v g) := by
    apply WithLp.ofLp_injective 2
    ext <;> simp [shearGrad]
  calc ‖g‖ ^ 2 = ‖shearGrad (-v) (shearGrad v g)‖ ^ 2 := by rw [← hrec]
    _ ≤ 2 * (1 + ‖-v‖ ^ 2) * ‖shearGrad v g‖ ^ 2 := norm_shearGrad_sq_le (-v) (shearGrad v g)
    _ = 2 * (1 + ‖v‖ ^ 2) * ‖shearGrad v g‖ ^ 2 := by rw [norm_neg]

theorem norm_shearGrad_sub_coeff_le (v₁ v₂ : E) (g : WithLp 2 (ℝ × E)) :
    ‖shearGrad v₁ g - shearGrad v₂ g‖ ≤ ‖v₁ - v₂‖ * ‖g‖ := by
  rw [shearGrad_sub_coeff]
  have hfst : |g.fst| ≤ ‖g‖ := by
    have hsq : g.fst ^ 2 ≤ ‖g‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp [Real.norm_eq_abs]
    simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq
  have h2 : ‖WithLp.toLp 2 ((0 : ℝ), g.fst • (v₂ - v₁))‖ = |g.fst| * ‖v₁ - v₂‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), WithLp.prod_norm_sq_eq_of_L2]
    simp [norm_smul, Real.norm_eq_abs, norm_sub_rev, mul_pow]
  rw [h2, mul_comm]
  exact mul_le_mul_of_nonneg_left hfst (norm_nonneg _)

/-- Sheared physical divergence `∂_t u₀ + ∑ i, (∂_{b i} u'_i - ⟪v, b i⟫ ∂_t u'_i)`. -/
def shearDiv {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (v : E) (g₀ : WithLp 2 (ℝ × E)) (g' : ι → WithLp 2 (ℝ × E)) : ℝ :=
  (shearGrad v g₀).fst + ∑ i : ι, ⟪(shearGrad v (g' i)).snd, b i⟫_ℝ

/-- Coordinate expansion of the sheared divergence `shearDiv`. -/
theorem shearDiv_def {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (v : E) (g₀ : WithLp 2 (ℝ × E)) (g' : ι → WithLp 2 (ℝ × E)) :
    shearDiv b v g₀ g' =
      g₀.fst + ∑ i : ι, (⟪(g' i).snd, b i⟫_ℝ - (g' i).fst * ⟪v, b i⟫_ℝ) := by
  simp [shearDiv, inner_sub_left, inner_smul_left]

@[simp]
theorem shearDiv_zero {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (v : E) :
    shearDiv b v (0 : WithLp 2 (ℝ × E)) (fun _ => 0) = 0 := by
  simp [shearDiv_def]

@[simp]
theorem shearDiv_add {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (v : E) (g₀ h₀ : WithLp 2 (ℝ × E)) (g' h' : ι → WithLp 2 (ℝ × E)) :
    shearDiv b v (g₀ + h₀) (fun i => g' i + h' i) =
      shearDiv b v g₀ g' + shearDiv b v h₀ h' := by
  simp only [shearDiv_def]
  change (g₀.fst + h₀.fst) +
      ∑ i : ι, (⟪(g' i).snd + (h' i).snd, b i⟫_ℝ - ((g' i).fst + (h' i).fst) * ⟪v, b i⟫_ℝ) = _
  have hsum : ∑ i : ι, (⟪(g' i).snd + (h' i).snd, b i⟫_ℝ - ((g' i).fst + (h' i).fst) * ⟪v, b i⟫_ℝ) =
      ∑ i : ι, (⟪(g' i).snd, b i⟫_ℝ - (g' i).fst * ⟪v, b i⟫_ℝ) +
      ∑ i : ι, (⟪(h' i).snd, b i⟫_ℝ - (h' i).fst * ⟪v, b i⟫_ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_add_left, add_mul]; ring
  rw [hsum]; ring

@[simp]
theorem shearDiv_sub {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (v : E) (g₀ h₀ : WithLp 2 (ℝ × E)) (g' h' : ι → WithLp 2 (ℝ × E)) :
    shearDiv b v (g₀ - h₀) (fun i => g' i - h' i) =
      shearDiv b v g₀ g' - shearDiv b v h₀ h' := by
  simp only [shearDiv_def]
  change (g₀.fst - h₀.fst) +
      ∑ i : ι, (⟪(g' i).snd - (h' i).snd, b i⟫_ℝ - ((g' i).fst - (h' i).fst) * ⟪v, b i⟫_ℝ) = _
  simp only [inner_sub_left, sub_mul, sub_sub_sub_comm, Finset.sum_sub_distrib]
  ring

@[simp]
theorem shearDiv_neg {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (v : E) (g₀ : WithLp 2 (ℝ × E)) (g' : ι → WithLp 2 (ℝ × E)) :
    shearDiv b v (-g₀) (fun i => -(g' i)) = -shearDiv b v g₀ g' := by
  simp only [shearDiv_def]
  change (-g₀.fst) +
      ∑ i : ι, (⟪-(g' i).snd, b i⟫_ℝ - (-(g' i).fst) * ⟪v, b i⟫_ℝ) = _
  simp only [inner_neg_left, neg_mul, ← neg_sub', Finset.sum_neg_distrib]
  ring

@[simp]
theorem shearDiv_smul {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (v : E) (c : ℝ) (g₀ : WithLp 2 (ℝ × E)) (g' : ι → WithLp 2 (ℝ × E)) :
    shearDiv b v (c • g₀) (fun i => c • g' i) = c * shearDiv b v g₀ g' := by
  simp only [shearDiv_def]
  change (c * g₀.fst) +
      ∑ i : ι, (⟪c • (g' i).snd, b i⟫_ℝ - (c * (g' i).fst) * ⟪v, b i⟫_ℝ) = _
  simp only [inner_smul_left, RCLike.conj_to_real, mul_assoc, ← mul_sub, ← Finset.mul_sum]
  ring

theorem shearDiv_sub_coeff {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (v₁ v₂ : E) (g₀ : WithLp 2 (ℝ × E)) (g' : ι → WithLp 2 (ℝ × E)) :
    shearDiv b v₁ g₀ g' - shearDiv b v₂ g₀ g' =
      ∑ i : ι, ⟪v₂ - v₁, b i⟫_ℝ * (g' i).fst := by
  simp only [shearDiv_def, inner_sub_left]
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Vector-valued globally bounded `C^m` predicate expressed in an orthonormal basis `b`. -/
def IsBoundedContDiffVec {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (m : ℕ) (a : E → E) : Prop :=
  ∀ i : ι, IsBoundedContDiff m (fun y : E => ⟪a y, b i⟫_ℝ)

@[simp]
theorem isBoundedContDiffVec_iff {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (m : ℕ) (a : E → E) :
    IsBoundedContDiffVec b m a ↔ ∀ i : ι, IsBoundedContDiff m (fun y : E => ⟪a y, b i⟫_ℝ) :=
  Iff.rfl

theorem IsBoundedContDiffVec.of_le {ι : Type*} [Fintype ι] {b : OrthonormalBasis ι ℝ E}
    {m n : ℕ} (hmn : m ≤ n) {a : E → E} (h : IsBoundedContDiffVec b n a) :
    IsBoundedContDiffVec b m a :=
  fun i => (h i).of_le hmn

theorem IsBoundedContDiffVec.continuous {ι : Type*} [Fintype ι] {b : OrthonormalBasis ι ℝ E}
    {m : ℕ} {a : E → E} (h : IsBoundedContDiffVec b m a) : Continuous a := by
  have heq : a = fun y => ∑ i : ι, ⟪a y, b i⟫_ℝ • b i := by
    ext y
    simpa [real_inner_comm] using (b.sum_repr' (a y)).symm
  rw [heq]
  have hsum : ∀ s : Finset ι, Continuous (fun y : E => ∑ i ∈ s, ⟪a y, b i⟫_ℝ • b i) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert j s hjs ih =>
      have hfun : (fun y : E => ∑ i ∈ insert j s, ⟪a y, b i⟫_ℝ • b i) =
          fun y => ⟪a y, b j⟫_ℝ • b j + ∑ i ∈ s, ⟪a y, b i⟫_ℝ • b i := by
        ext y; exact Finset.sum_insert hjs
      rw [hfun]
      exact (((h j).continuous).smul continuous_const).add ih
  exact hsum Finset.univ

theorem IsBoundedContDiffVec.bounded {ι : Type*} [Fintype ι] {b : OrthonormalBasis ι ℝ E}
    {m : ℕ} {a : E → E} (h : IsBoundedContDiffVec b m a) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : E, ‖a y‖ ≤ M := by
  choose M hM using fun i => (h i).bounded
  refine ⟨∑ i : ι, max (M i) 0, Finset.sum_nonneg fun i _ => le_max_right _ _, fun y => ?_⟩
  have hrep : a y = ∑ i : ι, ⟪a y, b i⟫_ℝ • b i := by
    simpa [real_inner_comm] using (b.sum_repr' (a y)).symm
  rw [hrep]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, b.orthonormal.1 i, mul_one]
  exact (hM i y).trans (le_max_left _ _)

theorem IsBoundedContDiffVec.lipschitz {ι : Type*} [Fintype ι] {b : OrthonormalBasis ι ℝ E}
    {a : E → E} (h : IsBoundedContDiffVec b 1 a) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ y₁ y₂ : E, ‖a y₁ - a y₂‖ ≤ L * ‖y₁ - y₂‖ := by
  have hcoord : ∀ i : ι, ∃ L : ℝ, 0 ≤ L ∧
      ∀ y₁ y₂ : E, |⟪a y₁, b i⟫_ℝ - ⟪a y₂, b i⟫_ℝ| ≤ L * ‖y₁ - y₂‖ := fun i => by
    have hderiv : ∀ j : ι, ∃ C : ℝ, ∀ y : E, |fderiv ℝ (fun z => ⟪a z, b i⟫_ℝ) y (b j)| ≤ C :=
      fun j => ((h i).deriv (b j)).bounded
    choose C hC using hderiv
    let L : ℝ := ∑ j : ι, max (C j) 0
    have hL : 0 ≤ L := Finset.sum_nonneg fun j _ => le_max_right _ _
    have hfdiff : ∀ y : E, DifferentiableAt ℝ (fun z => ⟪a z, b i⟫_ℝ) y :=
      fun y => ((h i).contDiff.differentiable one_ne_zero) y
    have hfd_bd : ∀ y : E, ‖fderiv ℝ (fun z => ⟪a z, b i⟫_ℝ) y‖ ≤ L := fun y => by
      refine ContinuousLinearMap.opNorm_le_bound _ hL fun v => ?_
      have hv : v = ∑ j : ι, ⟪v, b j⟫_ℝ • b j := by
        simpa [real_inner_comm] using (b.sum_repr' v).symm
      conv_lhs => rw [hv]
      rw [map_sum]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ j : ι, ‖fderiv ℝ (fun z => ⟪a z, b i⟫_ℝ) y (⟪v, b j⟫_ℝ • b j)‖ ≤
          max (C j) 0 * ‖v‖ := fun j => by
        rw [map_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        have hin : |⟪v, b j⟫_ℝ| ≤ ‖v‖ := by
          calc |⟪v, b j⟫_ℝ| ≤ ‖v‖ * ‖b j‖ := abs_real_inner_le_norm v (b j)
            _ = ‖v‖ := by rw [b.orthonormal.1 j, mul_one]
        calc |⟪v, b j⟫_ℝ| * |fderiv ℝ (fun z => ⟪a z, b i⟫_ℝ) y (b j)|
            ≤ ‖v‖ * max (C j) 0 :=
              mul_le_mul hin ((hC j y).trans (le_max_left _ _)) (abs_nonneg _) (norm_nonneg _)
          _ = max (C j) 0 * ‖v‖ := mul_comm _ _
      exact (Finset.sum_le_sum fun j _ => hterm j).trans_eq (by rw [← Finset.sum_mul])
    refine ⟨L, hL, fun y₁ y₂ => ?_⟩
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun y _ => hfdiff y) (fun y _ => hfd_bd y) convex_univ (mem_univ y₂) (mem_univ y₁)
    simpa [Real.norm_eq_abs] using hmvt
  choose L hL0 hL using hcoord
  refine ⟨∑ i : ι, L i, Finset.sum_nonneg fun i _ => hL0 i, fun y₁ y₂ => ?_⟩
  have hrep : a y₁ - a y₂ = ∑ i : ι, (⟪a y₁, b i⟫_ℝ - ⟪a y₂, b i⟫_ℝ) • b i := by
    have h1 : a y₁ = ∑ i : ι, ⟪a y₁, b i⟫_ℝ • b i := by
      simpa [real_inner_comm] using (b.sum_repr' (a y₁)).symm
    have h2 : a y₂ = ∑ i : ι, ⟪a y₂, b i⟫_ℝ • b i := by
      simpa [real_inner_comm] using (b.sum_repr' (a y₂)).symm
    conv_lhs => rw [h1, h2]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => (sub_smul _ _ _).symm
  rw [hrep, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, b.orthonormal.1 i, mul_one]
  exact hL i y₁ y₂

theorem IsBoundedContDiffVec.coord_comp_snd {ι : Type*} [Fintype ι] {b : OrthonormalBasis ι ℝ E}
    {m : ℕ} {a : E → E} (h : IsBoundedContDiffVec b m a) (i : ι) :
    IsBoundedContDiff m (fun x : WithLp 2 (ℝ × E) => ⟪a x.snd, b i⟫_ℝ) :=
  (h i).comp_clm ((ContinuousLinearMap.snd ℝ ℝ E).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).toContinuousLinearMap)

theorem IsBoundedContDiffVec.one_add_norm_sq_comp_snd {ι : Type*} [Fintype ι]
    {b : OrthonormalBasis ι ℝ E} {m : ℕ} {a : E → E} (h : IsBoundedContDiffVec b m a) :
    IsBoundedContDiff m (fun x : WithLp 2 (ℝ × E) => 1 + ‖a x.snd‖ ^ 2) := by
  have heq : (fun x : WithLp 2 (ℝ × E) => 1 + ‖a x.snd‖ ^ 2) =
      fun x => 1 + ∑ i : ι, ⟪a x.snd, b i⟫_ℝ * ⟪a x.snd, b i⟫_ℝ := by
    ext x
    congr 1
    have hsq := b.sum_sq_inner_right (a x.snd)
    rw [← hsq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm, sq]
  rw [heq]
  refine (IsBoundedContDiff.const m 1).add ?_
  have hsum : ∀ s : Finset ι,
      IsBoundedContDiff m (fun x : WithLp 2 (ℝ × E) =>
        ∑ i ∈ s, ⟪a x.snd, b i⟫_ℝ * ⟪a x.snd, b i⟫_ℝ) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp [IsBoundedContDiff.const]
    | insert j s hjs ih =>
      have hfun : (fun x : WithLp 2 (ℝ × E) =>
          ∑ i ∈ insert j s, ⟪a x.snd, b i⟫_ℝ * ⟪a x.snd, b i⟫_ℝ) =
          fun x => ⟪a x.snd, b j⟫_ℝ * ⟪a x.snd, b j⟫_ℝ +
            ∑ i ∈ s, ⟪a x.snd, b i⟫_ℝ * ⟪a x.snd, b i⟫_ℝ := by
        ext x; exact Finset.sum_insert hjs
      rw [hfun]
      exact ((h.coord_comp_snd j).mul (h.coord_comp_snd j)).add ih
  exact hsum Finset.univ

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Unified weak flattened Stokes predicate on `H = normalHalfSpace 0 ⊆ WithLp 2 (ℝ × E)` covering
both homogeneous Dirichlet (`isDirichlet = true`) and Neumann (`isDirichlet = false`) boundary
conditions with variable graph-gradient coefficient `a : E → E`. -/
def IsWeakFlattenedStokes {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (a : E → E) (ν : ℝ) (isDirichlet : Bool)
    (f₀ : Lp ℝ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))))
    (f' : ι → Lp ℝ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))))
    (g : Lp ℝ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))))
    (G₀ : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
    (G' : ι → W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
    (u₀ : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
    (u' : ι → W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
    (p : Lp ℝ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))) :
    Prop :=
  (isDirichlet = true →
    u₀ ∈ w1p0Submodule volume (normalHalfSpace (E := E) 0) 2 ∧
    ∀ i, u' i ∈ w1p0Submodule volume (normalHalfSpace (E := E) 0) 2) ∧
  (∀ (v₀ : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
     (v' : ι → W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2),
    (isDirichlet = true →
      v₀ ∈ w1p0Submodule volume (normalHalfSpace (E := E) 0) 2 ∧
      ∀ i, v' i ∈ w1p0Submodule volume (normalHalfSpace (E := E) 0) 2) →
    ν * ((∫ x in normalHalfSpace (E := E) 0,
          ⟪shearGrad (a x.snd) (W1p.gradient u₀ x),
           shearGrad (a x.snd) (W1p.gradient v₀ x)⟫_ℝ) +
        ∑ i, ∫ x in normalHalfSpace (E := E) 0,
          ⟪shearGrad (a x.snd) (W1p.gradient (u' i) x),
           shearGrad (a x.snd) (W1p.gradient (v' i) x)⟫_ℝ) -
      ∫ x in normalHalfSpace (E := E) 0,
        p x * shearDiv b (a x.snd) (W1p.gradient v₀ x) (fun i => W1p.gradient (v' i) x) =
    (∫ x in normalHalfSpace (E := E) 0, f₀ x * W1p.value v₀ x) +
      (∑ i, ∫ x in normalHalfSpace (E := E) 0, f' i x * W1p.value (v' i) x) +
      ((∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 G₀ y *
          W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 v₀ y) +
       ∑ i, ∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (G' i) y *
          W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (v' i) y)) ∧
  (∀ᵐ x ∂volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))),
    shearDiv b (a x.snd) (W1p.gradient u₀ x) (fun i => W1p.gradient (u' i) x) = g x)

@[simp]
theorem isWeakFlattenedStokes_iff {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (a : E → E) (ν : ℝ) (isDirichlet : Bool)
    (f₀ : Lp ℝ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))))
    (f' : ι → Lp ℝ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))))
    (g : Lp ℝ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))))
    (G₀ : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
    (G' : ι → W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
    (u₀ : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
    (u' : ι → W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
    (p : Lp ℝ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))) :
    IsWeakFlattenedStokes b a ν isDirichlet f₀ f' g G₀ G' u₀ u' p ↔
      (isDirichlet = true →
        u₀ ∈ w1p0Submodule volume (normalHalfSpace (E := E) 0) 2 ∧
        ∀ i, u' i ∈ w1p0Submodule volume (normalHalfSpace (E := E) 0) 2) ∧
      (∀ (v₀ : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
         (v' : ι → W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2),
        (isDirichlet = true →
          v₀ ∈ w1p0Submodule volume (normalHalfSpace (E := E) 0) 2 ∧
          ∀ i, v' i ∈ w1p0Submodule volume (normalHalfSpace (E := E) 0) 2) →
        ν * ((∫ x in normalHalfSpace (E := E) 0,
              ⟪shearGrad (a x.snd) (W1p.gradient u₀ x),
               shearGrad (a x.snd) (W1p.gradient v₀ x)⟫_ℝ) +
            ∑ i, ∫ x in normalHalfSpace (E := E) 0,
              ⟪shearGrad (a x.snd) (W1p.gradient (u' i) x),
               shearGrad (a x.snd) (W1p.gradient (v' i) x)⟫_ℝ) -
          ∫ x in normalHalfSpace (E := E) 0,
            p x * shearDiv b (a x.snd) (W1p.gradient v₀ x) (fun i => W1p.gradient (v' i) x) =
        (∫ x in normalHalfSpace (E := E) 0, f₀ x * W1p.value v₀ x) +
          (∑ i, ∫ x in normalHalfSpace (E := E) 0, f' i x * W1p.value (v' i) x) +
          ((∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 G₀ y *
              W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 v₀ y) +
           ∑ i, ∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (G' i) y *
              W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (v' i) y)) ∧
      (∀ᵐ x ∂volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))),
        shearDiv b (a x.snd) (W1p.gradient u₀ x) (fun i => W1p.gradient (u' i) x) = g x) :=
  Iff.rfl

end FlattenedStokesDefs

section TangentialDifferenceQuotients

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Tangential difference quotient in direction `(0, τ)` with step `h` on the half-space. -/
abbrev tangDQ (τ : E) (h : ℝ)
    (u : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2) :
    W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 :=
  W1p.differenceQuotient le_rfl (WithLp.toLp 2 ((0 : ℝ), τ)) h
    (mapsTo_tangential_normalHalfSpace τ h) u

theorem tangDQ_mem_w1p0 (τ : E) (h : ℝ)
    {u : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2}
    (hu : u ∈ w1p0Submodule volume (normalHalfSpace (E := E) 0) 2) :
    tangDQ τ h u ∈ w1p0Submodule volume (normalHalfSpace (E := E) 0) 2 :=
  W1p.differenceQuotient_mem_w1p0Submodule (mapsTo_tangential_normalHalfSpace τ h)
    (preimage_tangential_normalHalfSpace τ h) hu

theorem neg_tangDQ_mem_w1p0 (τ : E) (h : ℝ)
    {u : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2}
    (hu : u ∈ w1p0Submodule volume (normalHalfSpace (E := E) 0) 2) :
    -tangDQ τ h u ∈ w1p0Submodule volume (normalHalfSpace (E := E) 0) 2 :=
  (w1p0Submodule volume (normalHalfSpace (E := E) 0) 2).toSubmodule.neg_mem
    (tangDQ_mem_w1p0 τ h hu)

theorem memLp_shearGrad_shift {a : E → E} (ha_cont : Continuous a)
    {M : ℝ} (hM : ∀ y, ‖a y‖ ≤ M) (c : E)
    (g : Lp (WithLp 2 (ℝ × E)) 2
      (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))) :
    MemLp (fun x : WithLp 2 (ℝ × E) => shearGrad (a (x.snd + c)) (g x)) 2
      (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))) := by
  have ha_meas : Continuous fun x : WithLp 2 (ℝ × E) => a (x.snd + c) :=
    ha_cont.comp (((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).continuous.snd).add continuous_const)
  have hmeas : AEStronglyMeasurable
      (fun x : WithLp 2 (ℝ × E) => shearGrad (a (x.snd + c)) (g x))
      (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))) := by
    have hcont : Continuous fun p : E × WithLp 2 (ℝ × E) => shearGrad p.1 p.2 := by
      unfold shearGrad
      have h1 : Continuous fun p : E × WithLp 2 (ℝ × E) => p.2.fst :=
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).continuous.fst.comp continuous_snd
      have h2 : Continuous fun p : E × WithLp 2 (ℝ × E) => p.2.snd :=
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).continuous.snd.comp continuous_snd
      exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.comp
        (h1.prodMk (h2.sub (h1.smul continuous_fst)))
    exact hcont.comp_aestronglyMeasurable
      (ha_meas.aestronglyMeasurable.prodMk (Lp.memLp g).aestronglyMeasurable)
  refine ((Lp.memLp g).norm.const_mul (1 + max M 0)).mono' hmeas (.of_forall fun x => ?_)
  calc ‖shearGrad (a (x.snd + c)) (g x)‖
      ≤ (1 + ‖a (x.snd + c)‖) * ‖g x‖ := norm_shearGrad_le _ _
    _ ≤ (1 + max M 0) * ‖g x‖ := by
        gcongr; exact (hM _).trans (le_max_left _ _)

theorem memLp_shearGrad_vec {b_vec : E → E} (hb_cont : Continuous b_vec)
    {M : ℝ} (hM : ∀ y, ‖b_vec y‖ ≤ M)
    (g : Lp (WithLp 2 (ℝ × E)) 2
      (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))) :
    MemLp (fun x : WithLp 2 (ℝ × E) => WithLp.toLp 2 ((0 : ℝ), (g x).fst • b_vec x.snd)) 2
      (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))) := by
  have hb_meas : Continuous fun x : WithLp 2 (ℝ × E) => b_vec x.snd :=
    hb_cont.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).continuous.snd
  have hmeas : AEStronglyMeasurable
      (fun x : WithLp 2 (ℝ × E) => WithLp.toLp 2 ((0 : ℝ), (g x).fst • b_vec x.snd))
      (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))) := by
    have hcont : Continuous fun p : E × WithLp 2 (ℝ × E) =>
        WithLp.toLp 2 ((0 : ℝ), p.2.fst • p.1) := by
      have h1 : Continuous fun p : E × WithLp 2 (ℝ × E) => p.2.fst :=
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).continuous.fst.comp continuous_snd
      exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.comp
        (continuous_const.prodMk (h1.smul continuous_fst))
    exact hcont.comp_aestronglyMeasurable
      (hb_meas.aestronglyMeasurable.prodMk (Lp.memLp g).aestronglyMeasurable)
  refine ((Lp.memLp g).norm.const_mul (max M 0)).mono' hmeas (.of_forall fun x => ?_)
  have hfst : |(g x).fst| ≤ ‖g x‖ := by
    have hsq : (g x).fst ^ 2 ≤ ‖g x‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; simp [Real.norm_eq_abs]
    simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq
  have hnorm : ‖WithLp.toLp 2 ((0 : ℝ), (g x).fst • b_vec x.snd)‖ =
      |(g x).fst| * ‖b_vec x.snd‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), WithLp.prod_norm_sq_eq_of_L2]
    simp [norm_smul, Real.norm_eq_abs, mul_pow]
  rw [hnorm]
  calc |(g x).fst| * ‖b_vec x.snd‖
      ≤ ‖g x‖ * max M 0 := mul_le_mul hfst ((hM _).trans (le_max_left _ _))
        (norm_nonneg _) (norm_nonneg _)
    _ = max M 0 * ‖g x‖ := mul_comm _ _

private lemma memLp_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun x => ∑ i ∈ s, f i x) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hjs ih =>
    have hfun : (fun x => ∑ i ∈ insert j s, f i x) = fun x => f j x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert hjs
    rw [hfun]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hjs ih =>
    have hfun : (fun x => ∑ i ∈ insert j s, f i x) = fun x => f j x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert hjs
    rw [hfun]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hjs ih =>
    have hfun : (fun x => ∑ i ∈ insert j s, f i x) = fun x => f j x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert hjs
    rw [hfun, integral_add (hf j (Finset.mem_insert_self j s))
      (integrable_finset_sum_aux s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert hjs]

theorem integrable_real_inner_of_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f g : α → F} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => ⟪f x, g x⟫_ℝ) μ :=
  (hf.norm.integrable_mul hg.norm).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (.of_forall fun x => by simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (f x) (g x))

theorem memLp_shearDiv_shift {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {a : E → E} (ha_cont : Continuous a) {M : ℝ} (hM : ∀ y, ‖a y‖ ≤ M) (c : E)
    (g₀ : Lp (WithLp 2 (ℝ × E)) 2
      (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))))
    (g' : ι → Lp (WithLp 2 (ℝ × E)) 2
      (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))) :
    MemLp (fun x : WithLp 2 (ℝ × E) =>
        shearDiv b (a (x.snd + c)) (g₀ x) (fun i => g' i x)) 2
      (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))) := by
  have hfst_le : ∀ z : WithLp 2 (ℝ × E), ‖z.fst‖ ≤ ‖z‖ := fun z => by
    have hsq : z.fst ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; simp [Real.norm_eq_abs]
    simpa [Real.norm_eq_abs, Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq
  have hsnd_le : ∀ z : WithLp 2 (ℝ × E), ‖z.snd‖ ≤ ‖z‖ := fun z => by
    have hsq : ‖z.snd‖ ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp only [Real.norm_eq_abs, sq_abs, le_add_iff_nonneg_left]; positivity
    simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq
  have hfst_cont : Continuous fun z : WithLp 2 (ℝ × E) => z.fst :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).continuous.fst
  have hg₀ := memLp_shearGrad_shift ha_cont hM c g₀
  have h0 : MemLp (fun x : WithLp 2 (ℝ × E) => (shearGrad (a (x.snd + c)) (g₀ x)).fst) 2
      (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))) :=
    hg₀.norm.mono' (hfst_cont.comp_aestronglyMeasurable hg₀.aestronglyMeasurable)
      (.of_forall fun x => hfst_le _)
  have hi : ∀ i : ι, MemLp (fun x : WithLp 2 (ℝ × E) =>
      ⟪(shearGrad (a (x.snd + c)) (g' i x)).snd, b i⟫_ℝ) 2
      (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))) := fun i => by
    have hgi := memLp_shearGrad_shift ha_cont hM c (g' i)
    have hci : Continuous fun z : WithLp 2 (ℝ × E) => ⟪z.snd, b i⟫_ℝ :=
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).continuous.snd).inner continuous_const
    refine hgi.norm.mono' (hci.comp_aestronglyMeasurable hgi.aestronglyMeasurable)
      (.of_forall fun x => ?_)
    calc ‖⟪(shearGrad (a (x.snd + c)) (g' i x)).snd, b i⟫_ℝ‖
        = |⟪(shearGrad (a (x.snd + c)) (g' i x)).snd, b i⟫_ℝ| := Real.norm_eq_abs _
      _ ≤ ‖(shearGrad (a (x.snd + c)) (g' i x)).snd‖ * ‖b i‖ := abs_real_inner_le_norm _ _
      _ = ‖(shearGrad (a (x.snd + c)) (g' i x)).snd‖ := by rw [b.orthonormal.1 i, mul_one]
      _ ≤ ‖shearGrad (a (x.snd + c)) (g' i x)‖ := hsnd_le _
  have hsum : MemLp (fun x => ∑ i : ι, ⟪(shearGrad (a (x.snd + c)) (g' i x)).snd, b i⟫_ℝ) 2
      (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))) :=
    memLp_finset_sum_aux Finset.univ fun i _ => hi i
  exact h0.add hsum

theorem memLp_sum_inner_fst {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {δ : E → E} (hδ_cont : Continuous δ) {M : ℝ} (hM : ∀ y, ‖δ y‖ ≤ M)
    (g' : ι → Lp (WithLp 2 (ℝ × E)) 2
      (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))) :
    MemLp (fun x : WithLp 2 (ℝ × E) => ∑ i : ι, ⟪δ x.snd, b i⟫_ℝ * (g' i x).fst) 2
      (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))) := by
  have hfst_le : ∀ z : WithLp 2 (ℝ × E), ‖z.fst‖ ≤ ‖z‖ := fun z => by
    have hsq : z.fst ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; simp [Real.norm_eq_abs]
    simpa [Real.norm_eq_abs, Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq
  have hfst_cont : Continuous fun z : WithLp 2 (ℝ × E) => z.fst :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).continuous.fst
  have hi : ∀ i : ι, MemLp (fun x : WithLp 2 (ℝ × E) => ⟪δ x.snd, b i⟫_ℝ * (g' i x).fst) 2
      (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))) := fun i => by
    have hfst : MemLp (fun x : WithLp 2 (ℝ × E) => (g' i x).fst) 2
        (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))) :=
      (Lp.memLp (g' i)).norm.mono'
        (hfst_cont.comp_aestronglyMeasurable (Lp.memLp (g' i)).aestronglyMeasurable)
        (.of_forall fun x => hfst_le _)
    have hc : Continuous fun x : WithLp 2 (ℝ × E) => ⟪δ x.snd, b i⟫_ℝ :=
      (hδ_cont.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).continuous.snd).inner
        continuous_const
    refine (hfst.norm.const_mul (max M 0)).mono'
      (hc.aestronglyMeasurable.mul hfst.aestronglyMeasurable) (.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs]
    have hin : |⟪δ x.snd, b i⟫_ℝ| ≤ max M 0 := by
      calc |⟪δ x.snd, b i⟫_ℝ| ≤ ‖δ x.snd‖ * ‖b i‖ := abs_real_inner_le_norm _ _
        _ = ‖δ x.snd‖ := by rw [b.orthonormal.1 i, mul_one]
        _ ≤ max M 0 := (hM _).trans (le_max_left _ _)
    exact mul_le_mul_of_nonneg_right hin (norm_nonneg _)
  exact memLp_finset_sum_aux Finset.univ fun i _ => hi i

theorem integral_inner_le_mul_sqrt_integral_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f g : α → F} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, ⟪f x, g x⟫_ℝ ∂μ| ≤
      Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ) := by
  have h1 : |∫ x, ⟪f x, g x⟫_ℝ ∂μ| ≤ ∫ x, ‖f x‖ * ‖g x‖ ∂μ :=
    (abs_integral_le_integral_abs).trans
      (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
        (hf.norm.integrable_mul hg.norm) (.of_forall fun x => abs_real_inner_le_norm _ _))
  have h2 : ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤
      Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ) := by
    have hf2 : Integrable (fun x => ‖f x‖ ^ 2) μ := hf.norm.integrable_sq
    have hg2 : Integrable (fun x => ‖g x‖ ^ 2) μ := hg.norm.integrable_sq
    have hfg : Integrable (fun x => ‖f x‖ * ‖g x‖) μ := hf.norm.integrable_mul hg.norm
    set A := Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ)
    set B := Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ)
    have hA_sq : A ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ :=
      Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
    have hB_sq : B ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂μ :=
      Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
    by_cases hA0 : A = 0
    · have hzero : ∫ x, ‖f x‖ ^ 2 ∂μ = 0 := by rw [← hA_sq, hA0]; ring
      have hae : (fun x => ‖f x‖ ^ 2) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hf2).1 hzero
      have hfg0 : (fun x => ‖f x‖ * ‖g x‖) =ᵐ[μ] fun _ => 0 := hae.mono fun x hx => by
        have hfx : ‖f x‖ = 0 := sq_eq_zero_iff.1 hx
        simp [hfx]
      rw [integral_congr_ae hfg0, integral_zero, hA0, zero_mul]
    · by_cases hB0 : B = 0
      · have hzero : ∫ x, ‖g x‖ ^ 2 ∂μ = 0 := by rw [← hB_sq, hB0]; ring
        have hae : (fun x => ‖g x‖ ^ 2) =ᵐ[μ] 0 :=
          (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hg2).1 hzero
        have hfg0 : (fun x => ‖f x‖ * ‖g x‖) =ᵐ[μ] fun _ => 0 := hae.mono fun x hx => by
          have hgx : ‖g x‖ = 0 := sq_eq_zero_iff.1 hx
          simp [hgx]
        rw [integral_congr_ae hfg0, integral_zero, hB0, mul_zero]
      · have hApos : 0 < A := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hA0)
        have hBpos : 0 < B := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hB0)
        have hpw : ∀ x, ‖f x‖ * ‖g x‖ ≤
            (B / (2 * A)) * ‖f x‖ ^ 2 + (A / (2 * B)) * ‖g x‖ ^ 2 := fun x => by
          have hsq : 0 ≤ (Real.sqrt (B / (2 * A)) * ‖f x‖ -
              Real.sqrt (A / (2 * B)) * ‖g x‖) ^ 2 := sq_nonneg _
          have hAB : Real.sqrt (B / (2 * A)) * Real.sqrt (A / (2 * B)) = 1 / 2 := by
            rw [← Real.sqrt_mul (by positivity)]
            have hsimp : B / (2 * A) * (A / (2 * B)) = (1 / 2) ^ 2 := by field_simp
            rw [hsimp, Real.sqrt_sq (by positivity)]
          have h1s : Real.sqrt (B / (2 * A)) ^ 2 = B / (2 * A) := Real.sq_sqrt (by positivity)
          have h2s : Real.sqrt (A / (2 * B)) ^ 2 = A / (2 * B) := Real.sq_sqrt (by positivity)
          have hexp : (Real.sqrt (B / (2 * A)) * ‖f x‖ -
              Real.sqrt (A / (2 * B)) * ‖g x‖) ^ 2 =
              Real.sqrt (B / (2 * A)) ^ 2 * ‖f x‖ ^ 2 -
              2 * (Real.sqrt (B / (2 * A)) * Real.sqrt (A / (2 * B))) * (‖f x‖ * ‖g x‖) +
              Real.sqrt (A / (2 * B)) ^ 2 * ‖g x‖ ^ 2 := by ring
          rw [h1s, h2s, hAB] at hexp
          linarith
        have hint_rhs : Integrable (fun x =>
            (B / (2 * A)) * ‖f x‖ ^ 2 + (A / (2 * B)) * ‖g x‖ ^ 2) μ :=
          (hf2.const_mul _).add (hg2.const_mul _)
        have hle := integral_mono hfg hint_rhs hpw
        rw [integral_add (hf2.const_mul _) (hg2.const_mul _),
          integral_const_mul, integral_const_mul, ← hA_sq, ← hB_sq] at hle
        have hrhs : B / (2 * A) * A ^ 2 + A / (2 * B) * B ^ 2 = A * B := by field_simp; ring
        linarith
  exact h1.trans h2

private lemma integral_norm_sq_lp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : Type*} [NormedAddCommGroup F] (f : Lp F 2 μ) :
    ∫ x, ‖f x‖ ^ 2 ∂μ = ‖f‖ ^ 2 :=
  Lp.integral_norm_sq_eq_norm_sq f

private lemma sqrt_integral_norm_sq_lp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : Type*} [NormedAddCommGroup F] (f : Lp F 2 μ) :
    Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) = ‖f‖ := by
  rw [integral_norm_sq_lp, Real.sqrt_sq (norm_nonneg f)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem abs_sum_inner_mul_le {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (w : E) (c : ι → ℝ) :
    |∑ i : ι, ⟪w, b i⟫_ℝ * c i| ≤ ‖w‖ * Real.sqrt (∑ i : ι, c i ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun i => ⟪w, b i⟫_ℝ) c
  have hw : ∑ i : ι, ⟪w, b i⟫_ℝ ^ 2 = ‖w‖ ^ 2 := by
    have h := b.sum_sq_inner_right w
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => by rw [real_inner_comm]
  rw [hw] at hcs
  have hsqrt := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsqrt
  exact hsqrt

/-- Exact discrete tangential difference-quotient identity for the sheared viscous bilinear form. -/
theorem setIntegral_shearGrad_diffQuot {a : E → E} (ha_cont : Continuous a)
    {M L : ℝ} (hM : ∀ y, ‖a y‖ ≤ M) (hL : ∀ y₁ y₂, ‖a y₁ - a y₂‖ ≤ L * ‖y₁ - y₂‖)
    (τ : E) {h : ℝ} (hh : h ≠ 0)
    (u w : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2) :
    ∫ x in normalHalfSpace (E := E) 0,
        ⟪shearGrad (a x.snd) (W1p.gradient u x),
         shearGrad (a x.snd) (W1p.gradient (-tangDQ τ (-h) w) x)⟫_ℝ =
      (∫ x in normalHalfSpace (E := E) 0,
        ⟪shearGrad (a (x.snd + h • τ)) (W1p.gradient (tangDQ τ h u) x),
         shearGrad (a (x.snd + h • τ)) (W1p.gradient w x)⟫_ℝ) -
      (∫ x in normalHalfSpace (E := E) 0,
        ⟪WithLp.toLp 2 ((0 : ℝ), (W1p.gradient u x).fst • (h⁻¹ • (a (x.snd + h • τ) - a x.snd))),
         shearGrad (a (x.snd + h • τ)) (W1p.gradient w x)⟫_ℝ) -
      (∫ x in normalHalfSpace (E := E) 0,
        ⟪shearGrad (a x.snd) (W1p.gradient u x),
         WithLp.toLp 2 ((0 : ℝ), (W1p.gradient w x).fst •
           (h⁻¹ • (a (x.snd + h • τ) - a x.snd)))⟫_ℝ) := by
  let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
  let μH : Measure (WithLp 2 (ℝ × E)) := volume.restrict (H : Set (WithLp 2 (ℝ × E)))
  let v := WithLp.toLp 2 ((0 : ℝ), h • τ)
  let δ : E → E := fun y => h⁻¹ • (a (y + h • τ) - a y)
  have hnegv : (-h) • WithLp.toLp 2 ((0 : ℝ), τ) = -v := by
    apply WithLp.ofLp_injective 2; ext <;> simp [v, neg_smul]
  have hposv : h • WithLp.toLp 2 ((0 : ℝ), τ) = v := by
    apply WithLp.ofLp_injective 2; ext <;> simp [v]
  have hδ_cont : Continuous δ :=
    continuous_const.smul ((ha_cont.comp (continuous_id.add continuous_const)).sub ha_cont)
  have hδ_bd : ∀ y, ‖δ y‖ ≤ max L 0 * ‖τ‖ := fun y => by
    dsimp only [δ]
    rw [norm_smul, Real.norm_eq_abs, abs_inv]
    have hsub : ‖a (y + h • τ) - a y‖ ≤ max L 0 * (|h| * ‖τ‖) := by
      calc ‖a (y + h • τ) - a y‖ ≤ L * ‖(y + h • τ) - y‖ := hL _ _
        _ = L * (|h| * ‖τ‖) := by rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        _ ≤ max L 0 * (|h| * ‖τ‖) := by gcongr; exact le_max_left _ _
    calc |h|⁻¹ * ‖a (y + h • τ) - a y‖
        ≤ |h|⁻¹ * (max L 0 * (|h| * ‖τ‖)) := by gcongr
      _ = max L 0 * ‖τ‖ := by
          have habs : |h| ≠ 0 := abs_ne_zero.2 hh
          field_simp
  have hmp := measurePreserving_tangential_normalHalfSpace τ h
  have hmp_neg := measurePreserving_tangential_normalHalfSpace τ (-h)
  have hv_neg : WithLp.toLp 2 ((0 : ℝ), (-h) • τ) = -v := by
    apply WithLp.ofLp_injective 2; ext <;> simp [v, neg_smul]
  have hgrad_neg : (W1p.gradient (-tangDQ τ (-h) w) : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) =ᵐ[μH]
      fun x => h⁻¹ • (W1p.gradient w (x + (-v)) - W1p.gradient w x) := by
    have h1 : W1p.gradient (-tangDQ τ (-h) w) = -W1p.gradient (tangDQ τ (-h) w) := by
      rw [← W1p.gradientL_apply, map_neg, W1p.gradientL_apply]
    rw [h1]
    filter_upwards [Lp.coeFn_neg (W1p.gradient (tangDQ τ (-h) w)),
      W1p.gradient_differenceQuotient_ae le_rfl (WithLp.toLp 2 ((0 : ℝ), τ)) (-h)
        (mapsTo_tangential_normalHalfSpace τ (-h)) w] with x hneg hdq
    rw [hneg, Pi.neg_apply, hdq, hnegv, inv_neg, neg_smul, neg_neg]
  have hgrad_pos : (W1p.gradient (tangDQ τ h u) : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) =ᵐ[μH]
      fun x => h⁻¹ • (W1p.gradient u (x + v) - W1p.gradient u x) := by
    filter_upwards [W1p.gradient_differenceQuotient_ae le_rfl (WithLp.toLp 2 ((0 : ℝ), τ)) h
      (mapsTo_tangential_normalHalfSpace τ h) u] with x hdq
    rw [hdq, hposv]
  have hSu : MemLp (fun x => shearGrad (a x.snd) (W1p.gradient u x)) 2 μH := by
    simpa only [add_zero] using memLp_shearGrad_shift ha_cont hM 0 (W1p.gradient u)
  have hSw : MemLp (fun x => shearGrad (a x.snd) (W1p.gradient w x)) 2 μH := by
    simpa only [add_zero] using memLp_shearGrad_shift ha_cont hM 0 (W1p.gradient w)
  have hSw_h : MemLp (fun x => shearGrad (a (x.snd + h • τ)) (W1p.gradient w x)) 2 μH :=
    memLp_shearGrad_shift ha_cont hM (h • τ) (W1p.gradient w)
  have hSDu : MemLp (fun x =>
      shearGrad (a (x.snd + h • τ)) (W1p.gradient (tangDQ τ h u) x)) 2 μH :=
    memLp_shearGrad_shift ha_cont hM (h • τ) (W1p.gradient (tangDQ τ h u))
  have hSw_neg : MemLp (fun x => shearGrad (a x.snd) (W1p.gradient w (x + (-v)))) 2 μH := by
    have hcomp : MemLp (fun x => W1p.gradient w (x + (-v))) 2 μH := by
      have hm := (Lp.memLp (W1p.gradient w)).comp_measurePreserving hmp_neg
      simpa only [Function.comp_def, MeasurableEquiv.coe_addRight, hv_neg] using hm
    have hcomp_lp : (hcomp.toLp _ : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) =ᵐ[μH]
        fun x => W1p.gradient w (x + (-v)) := hcomp.coeFn_toLp
    have hm := memLp_shearGrad_shift ha_cont hM 0 (hcomp.toLp _)
    exact hm.ae_eq (hcomp_lp.mono fun x hx => by simp only [add_zero, hx])
  have hInt_neg : Integrable (fun x =>
      ⟪shearGrad (a x.snd) (W1p.gradient u x),
       shearGrad (a x.snd) (W1p.gradient w (x + (-v)))⟫_ℝ) μH :=
    integrable_real_inner_of_memLp hSu hSw_neg
  have hInt_0 : Integrable (fun x =>
      ⟪shearGrad (a x.snd) (W1p.gradient u x),
       shearGrad (a x.snd) (W1p.gradient w x)⟫_ℝ) μH :=
    integrable_real_inner_of_memLp hSu hSw
  have hLHS : ∫ x in H, ⟪shearGrad (a x.snd) (W1p.gradient u x),
        shearGrad (a x.snd) (W1p.gradient (-tangDQ τ (-h) w) x)⟫_ℝ =
      h⁻¹ * ((∫ x in H, ⟪shearGrad (a x.snd) (W1p.gradient u x),
          shearGrad (a x.snd) (W1p.gradient w (x + (-v)))⟫_ℝ) -
        (∫ x in H, ⟪shearGrad (a x.snd) (W1p.gradient u x),
          shearGrad (a x.snd) (W1p.gradient w x)⟫_ℝ)) := by
    rw [← integral_sub hInt_neg hInt_0, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hgrad_neg] with x hx
    rw [hx, shearGrad_smul, shearGrad_sub, inner_smul_right, inner_sub_right]
  have hshift : ∫ x in H, ⟪shearGrad (a x.snd) (W1p.gradient u x),
        shearGrad (a x.snd) (W1p.gradient w (x + (-v)))⟫_ℝ =
      ∫ x in H, ⟪shearGrad (a (x.snd + h • τ)) (W1p.gradient u (x + v)),
        shearGrad (a (x.snd + h • τ)) (W1p.gradient w x)⟫_ℝ := by
    have hch := hmp.integral_comp' (g := fun x =>
      ⟪shearGrad (a x.snd) (W1p.gradient u x),
       shearGrad (a x.snd) (W1p.gradient w (x + (-v)))⟫_ℝ)
    have hv_snd : ∀ x : WithLp 2 (ℝ × E), (x + v).snd = x.snd + h • τ := fun _ => rfl
    simpa only [MeasurableEquiv.coe_addRight, v, add_neg_cancel_right, hv_snd] using hch.symm
  have hInt_shift : Integrable (fun x =>
      ⟪shearGrad (a (x.snd + h • τ)) (W1p.gradient u (x + v)),
       shearGrad (a (x.snd + h • τ)) (W1p.gradient w x)⟫_ℝ) μH := by
    have hcomp := (hmp.integrable_comp_emb
      (MeasurableEquiv.addRight (WithLp.toLp 2 ((0 : ℝ), h • τ))).measurableEmbedding (g := fun x =>
      ⟪shearGrad (a x.snd) (W1p.gradient u x),
       shearGrad (a x.snd) (W1p.gradient w (x + (-v)))⟫_ℝ)).2 hInt_neg
    have hv_snd : ∀ x : WithLp 2 (ℝ × E), (x + v).snd = x.snd + h • τ := fun _ => rfl
    simpa only [Function.comp_def, MeasurableEquiv.coe_addRight, v, add_neg_cancel_right,
      hv_snd] using hcomp
  have hInt1 : Integrable (fun x =>
      ⟪shearGrad (a (x.snd + h • τ)) (W1p.gradient (tangDQ τ h u) x),
       shearGrad (a (x.snd + h • τ)) (W1p.gradient w x)⟫_ℝ) μH :=
    integrable_real_inner_of_memLp hSDu hSw_h
  have hInt2 : Integrable (fun x =>
      ⟪WithLp.toLp 2 ((0 : ℝ), (W1p.gradient u x).fst • δ x.snd),
       shearGrad (a (x.snd + h • τ)) (W1p.gradient w x)⟫_ℝ) μH :=
    integrable_real_inner_of_memLp (memLp_shearGrad_vec hδ_cont hδ_bd (W1p.gradient u)) hSw_h
  have hInt3 : Integrable (fun x =>
      ⟪shearGrad (a x.snd) (W1p.gradient u x),
       WithLp.toLp 2 ((0 : ℝ), (W1p.gradient w x).fst • δ x.snd)⟫_ℝ) μH :=
    integrable_real_inner_of_memLp hSu (memLp_shearGrad_vec hδ_cont hδ_bd (W1p.gradient w))
  have hRHS : (∫ x in H, ⟪shearGrad (a (x.snd + h • τ)) (W1p.gradient (tangDQ τ h u) x),
        shearGrad (a (x.snd + h • τ)) (W1p.gradient w x)⟫_ℝ) -
      (∫ x in H, ⟪WithLp.toLp 2 ((0 : ℝ), (W1p.gradient u x).fst • δ x.snd),
        shearGrad (a (x.snd + h • τ)) (W1p.gradient w x)⟫_ℝ) -
      (∫ x in H, ⟪shearGrad (a x.snd) (W1p.gradient u x),
        WithLp.toLp 2 ((0 : ℝ), (W1p.gradient w x).fst • δ x.snd)⟫_ℝ) =
      ∫ x in H, (⟪shearGrad (a (x.snd + h • τ)) (W1p.gradient (tangDQ τ h u) x),
          shearGrad (a (x.snd + h • τ)) (W1p.gradient w x)⟫_ℝ -
        ⟪WithLp.toLp 2 ((0 : ℝ), (W1p.gradient u x).fst • δ x.snd),
          shearGrad (a (x.snd + h • τ)) (W1p.gradient w x)⟫_ℝ -
        ⟪shearGrad (a x.snd) (W1p.gradient u x),
          WithLp.toLp 2 ((0 : ℝ), (W1p.gradient w x).fst • δ x.snd)⟫_ℝ) := by
    have h12 := integral_sub hInt1 hInt2
    have h123 := integral_sub (hInt1.sub hInt2) hInt3
    dsimp only [Pi.sub_apply] at h123
    rw [← h12, ← h123]
  change ∫ x in H, ⟪shearGrad (a x.snd) (W1p.gradient u x),
        shearGrad (a x.snd) (W1p.gradient (-tangDQ τ (-h) w) x)⟫_ℝ =
      (∫ x in H, ⟪shearGrad (a (x.snd + h • τ)) (W1p.gradient (tangDQ τ h u) x),
        shearGrad (a (x.snd + h • τ)) (W1p.gradient w x)⟫_ℝ) -
      (∫ x in H, ⟪WithLp.toLp 2 ((0 : ℝ), (W1p.gradient u x).fst • δ x.snd),
        shearGrad (a (x.snd + h • τ)) (W1p.gradient w x)⟫_ℝ) -
      (∫ x in H, ⟪shearGrad (a x.snd) (W1p.gradient u x),
        WithLp.toLp 2 ((0 : ℝ), (W1p.gradient w x).fst • δ x.snd)⟫_ℝ)
  rw [hLHS, hshift, hRHS, ← integral_sub hInt_shift hInt_0, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hgrad_pos] with x hx
  have hsub1 : h⁻¹ • (shearGrad (a (x.snd + h • τ)) (W1p.gradient u x) -
      shearGrad (a x.snd) (W1p.gradient u x)) =
      -WithLp.toLp 2 ((0 : ℝ), (W1p.gradient u x).fst • δ x.snd) := by
    rw [shearGrad_sub_coeff]
    apply WithLp.ofLp_injective 2
    ext
    · simp
    · simp only [WithLp.ofLp_smul, WithLp.ofLp_neg, Prod.smul_snd, Prod.snd_neg,
        δ, smul_comm h⁻¹, ← smul_neg, neg_sub]
  have hsub2 : h⁻¹ • (shearGrad (a (x.snd + h • τ)) (W1p.gradient w x) -
      shearGrad (a x.snd) (W1p.gradient w x)) =
      -WithLp.toLp 2 ((0 : ℝ), (W1p.gradient w x).fst • δ x.snd) := by
    rw [shearGrad_sub_coeff]
    apply WithLp.ofLp_injective 2
    ext
    · simp
    · simp only [WithLp.ofLp_smul, WithLp.ofLp_neg, Prod.smul_snd, Prod.snd_neg,
        δ, smul_comm h⁻¹, ← smul_neg, neg_sub]
  have hsplit : ⟪shearGrad (a (x.snd + h • τ)) (W1p.gradient u (x + v)),
        shearGrad (a (x.snd + h • τ)) (W1p.gradient w x)⟫_ℝ -
      ⟪shearGrad (a x.snd) (W1p.gradient u x),
        shearGrad (a x.snd) (W1p.gradient w x)⟫_ℝ =
      ⟪shearGrad (a (x.snd + h • τ)) (W1p.gradient u (x + v) - W1p.gradient u x),
        shearGrad (a (x.snd + h • τ)) (W1p.gradient w x)⟫_ℝ +
      ⟪shearGrad (a (x.snd + h • τ)) (W1p.gradient u x) -
          shearGrad (a x.snd) (W1p.gradient u x),
        shearGrad (a (x.snd + h • τ)) (W1p.gradient w x)⟫_ℝ +
      ⟪shearGrad (a x.snd) (W1p.gradient u x),
        shearGrad (a (x.snd + h • τ)) (W1p.gradient w x) -
          shearGrad (a x.snd) (W1p.gradient w x)⟫_ℝ := by
    rw [shearGrad_sub, inner_sub_left, inner_sub_left, inner_sub_right]
    ring
  rw [hsplit, hx, shearGrad_smul, inner_smul_left, RCLike.conj_to_real]
  have h2' : h⁻¹ * ⟪shearGrad (a (x.snd + h • τ)) (W1p.gradient u x) -
      shearGrad (a x.snd) (W1p.gradient u x),
      shearGrad (a (x.snd + h • τ)) (W1p.gradient w x)⟫_ℝ =
      -⟪WithLp.toLp 2 ((0 : ℝ), (W1p.gradient u x).fst • δ x.snd),
        shearGrad (a (x.snd + h • τ)) (W1p.gradient w x)⟫_ℝ := by
    rw [← real_inner_smul_left, hsub1, inner_neg_left]
  have h3' : h⁻¹ * ⟪shearGrad (a x.snd) (W1p.gradient u x),
      shearGrad (a (x.snd + h • τ)) (W1p.gradient w x) -
      shearGrad (a x.snd) (W1p.gradient w x)⟫_ℝ =
      -⟪shearGrad (a x.snd) (W1p.gradient u x),
        WithLp.toLp 2 ((0 : ℝ), (W1p.gradient w x).fst • δ x.snd)⟫_ℝ := by
    rw [← inner_smul_right, hsub2, inner_neg_right]
  rw [mul_add, mul_add, h2', h3']
  ring

/-- Exact discrete tangential difference-quotient identity for the pressure-divergence pairing. -/
theorem setIntegral_shearDiv_diffQuot {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {a : E → E} (ha_cont : Continuous a)
    {M L : ℝ} (hM : ∀ y, ‖a y‖ ≤ M) (hL : ∀ y₁ y₂, ‖a y₁ - a y₂‖ ≤ L * ‖y₁ - y₂‖)
    (τ : E) {h : ℝ} (hh : h ≠ 0)
    (p : Lp ℝ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))))
    (w₀ : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
    (w' : ι → W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2) :
    ∫ x in normalHalfSpace (E := E) 0,
        p x * shearDiv b (a x.snd)
          (W1p.gradient (-tangDQ τ (-h) w₀) x)
          (fun i => W1p.gradient (-tangDQ τ (-h) (w' i)) x) =
      (∫ x in normalHalfSpace (E := E) 0,
        lpTangentialDiffQuot τ h p x *
          shearDiv b (a (x.snd + h • τ)) (W1p.gradient w₀ x) (fun i => W1p.gradient (w' i) x)) -
      (∫ x in normalHalfSpace (E := E) 0,
        p x * ∑ i : ι, ⟪h⁻¹ • (a (x.snd + h • τ) - a x.snd), b i⟫_ℝ *
          (W1p.gradient (w' i) x).fst) := by
  let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
  let μH : Measure (WithLp 2 (ℝ × E)) := volume.restrict (H : Set (WithLp 2 (ℝ × E)))
  let v := WithLp.toLp 2 ((0 : ℝ), h • τ)
  let δ : E → E := fun y => h⁻¹ • (a (y + h • τ) - a y)
  have hnegv : (-h) • WithLp.toLp 2 ((0 : ℝ), τ) = -v := by
    apply WithLp.ofLp_injective 2; ext <;> simp [v, neg_smul]
  have hv_neg : WithLp.toLp 2 ((0 : ℝ), (-h) • τ) = -v := by
    apply WithLp.ofLp_injective 2; ext <;> simp [v, neg_smul]
  have hδ_cont : Continuous δ :=
    continuous_const.smul ((ha_cont.comp (continuous_id.add continuous_const)).sub ha_cont)
  have hδ_bd : ∀ y, ‖δ y‖ ≤ max L 0 * ‖τ‖ := fun y => by
    dsimp only [δ]
    rw [norm_smul, Real.norm_eq_abs, abs_inv]
    have hsub : ‖a (y + h • τ) - a y‖ ≤ max L 0 * (|h| * ‖τ‖) := by
      calc ‖a (y + h • τ) - a y‖ ≤ L * ‖(y + h • τ) - y‖ := hL _ _
        _ = L * (|h| * ‖τ‖) := by rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        _ ≤ max L 0 * (|h| * ‖τ‖) := by gcongr; exact le_max_left _ _
    calc |h|⁻¹ * ‖a (y + h • τ) - a y‖
        ≤ |h|⁻¹ * (max L 0 * (|h| * ‖τ‖)) := by gcongr
      _ = max L 0 * ‖τ‖ := by
          have habs : |h| ≠ 0 := abs_ne_zero.2 hh
          field_simp
  have hmp := measurePreserving_tangential_normalHalfSpace τ h
  have hmp_neg := measurePreserving_tangential_normalHalfSpace τ (-h)
  have hgrad_neg : ∀ z : W1p (volume : Measure (WithLp 2 (ℝ × E))) H 2,
      (W1p.gradient (-tangDQ τ (-h) z) : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) =ᵐ[μH]
        fun x => h⁻¹ • (W1p.gradient z (x + (-v)) - W1p.gradient z x) := fun z => by
    have h1 : W1p.gradient (-tangDQ τ (-h) z) = -W1p.gradient (tangDQ τ (-h) z) := by
      rw [← W1p.gradientL_apply, map_neg, W1p.gradientL_apply]
    rw [h1]
    filter_upwards [Lp.coeFn_neg (W1p.gradient (tangDQ τ (-h) z)),
      W1p.gradient_differenceQuotient_ae le_rfl (WithLp.toLp 2 ((0 : ℝ), τ)) (-h)
        (mapsTo_tangential_normalHalfSpace τ (-h)) z] with x hneg hdq
    rw [hneg, Pi.neg_apply, hdq, hnegv, inv_neg, neg_smul, neg_neg]
  have hgrad_neg_all : ∀ᵐ x ∂μH, ∀ i ∈ (Finset.univ : Finset ι),
      W1p.gradient (-tangDQ τ (-h) (w' i)) x =
        h⁻¹ • (W1p.gradient (w' i) (x + (-v)) - W1p.gradient (w' i) x) :=
    (ae_ball_iff (Finset.countable_toSet _)).2 fun i _ => hgrad_neg (w' i)
  have hDw0 : MemLp (fun x =>
      shearDiv b (a x.snd) (W1p.gradient w₀ x) (fun i => W1p.gradient (w' i) x)) 2 μH := by
    simpa only [add_zero] using
      memLp_shearDiv_shift b ha_cont hM 0 (W1p.gradient w₀) (fun i => W1p.gradient (w' i))
  have hDwh : MemLp (fun x =>
      shearDiv b (a (x.snd + h • τ)) (W1p.gradient w₀ x) (fun i => W1p.gradient (w' i) x)) 2 μH :=
    memLp_shearDiv_shift b ha_cont hM (h • τ) (W1p.gradient w₀) (fun i => W1p.gradient (w' i))
  have hDw_neg : MemLp (fun x =>
      shearDiv b (a x.snd) (W1p.gradient w₀ (x + (-v)))
        (fun i => W1p.gradient (w' i) (x + (-v)))) 2 μH := by
    have hcomp0 : MemLp (fun x => W1p.gradient w₀ (x + (-v))) 2 μH := by
      have hm := (Lp.memLp (W1p.gradient w₀)).comp_measurePreserving hmp_neg
      simpa only [Function.comp_def, MeasurableEquiv.coe_addRight, hv_neg] using hm
    have hcomp' : ∀ i, MemLp (fun x => W1p.gradient (w' i) (x + (-v))) 2 μH := fun i => by
      have hm := (Lp.memLp (W1p.gradient (w' i))).comp_measurePreserving hmp_neg
      simpa only [Function.comp_def, MeasurableEquiv.coe_addRight, hv_neg] using hm
    have hcomp'_all : ∀ᵐ x ∂μH, ∀ i ∈ (Finset.univ : Finset ι),
        (hcomp' i).toLp _ x = W1p.gradient (w' i) (x + (-v)) :=
      (ae_ball_iff (Finset.countable_toSet _)).2 fun i _ => (hcomp' i).coeFn_toLp
    have hm := memLp_shearDiv_shift b ha_cont hM 0 (hcomp0.toLp _) (fun i => (hcomp' i).toLp _)
    refine hm.ae_eq ?_
    filter_upwards [hcomp0.coeFn_toLp, hcomp'_all] with x h0 h'
    simp only [add_zero, h0, shearDiv_def]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [h' i hi]
  have hInt_neg : Integrable (fun x => p x *
      shearDiv b (a x.snd) (W1p.gradient w₀ (x + (-v)))
        (fun i => W1p.gradient (w' i) (x + (-v)))) μH :=
    (Lp.memLp p).integrable_mul hDw_neg
  have hInt_0 : Integrable (fun x => p x *
      shearDiv b (a x.snd) (W1p.gradient w₀ x) (fun i => W1p.gradient (w' i) x)) μH :=
    (Lp.memLp p).integrable_mul hDw0
  have hLHS : ∫ x in H, p x * shearDiv b (a x.snd)
        (W1p.gradient (-tangDQ τ (-h) w₀) x)
        (fun i => W1p.gradient (-tangDQ τ (-h) (w' i)) x) =
      h⁻¹ * ((∫ x in H, p x * shearDiv b (a x.snd) (W1p.gradient w₀ (x + (-v)))
          (fun i => W1p.gradient (w' i) (x + (-v)))) -
        (∫ x in H, p x * shearDiv b (a x.snd) (W1p.gradient w₀ x)
          (fun i => W1p.gradient (w' i) x))) := by
    rw [← integral_sub hInt_neg hInt_0, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hgrad_neg w₀, hgrad_neg_all] with x h0 h'
    have hdiv : shearDiv b (a x.snd) (W1p.gradient (-tangDQ τ (-h) w₀) x)
          (fun i => W1p.gradient (-tangDQ τ (-h) (w' i)) x) =
        h⁻¹ * (shearDiv b (a x.snd) (W1p.gradient w₀ (x + (-v)))
            (fun i => W1p.gradient (w' i) (x + (-v))) -
          shearDiv b (a x.snd) (W1p.gradient w₀ x) (fun i => W1p.gradient (w' i) x)) := by
      have heq : (fun i => W1p.gradient (-tangDQ τ (-h) (w' i)) x) =
          fun i => h⁻¹ • (W1p.gradient (w' i) (x + (-v)) - W1p.gradient (w' i) x) :=
        funext fun i => h' i (Finset.mem_univ i)
      rw [h0, heq, shearDiv_smul, shearDiv_sub]
    rw [hdiv]
    ring
  have hshift : ∫ x in H, p x * shearDiv b (a x.snd) (W1p.gradient w₀ (x + (-v)))
        (fun i => W1p.gradient (w' i) (x + (-v))) =
      ∫ x in H, p (x + v) * shearDiv b (a (x.snd + h • τ))
        (W1p.gradient w₀ x) (fun i => W1p.gradient (w' i) x) := by
    have hch := hmp.integral_comp' (g := fun x => p x * shearDiv b (a x.snd)
      (W1p.gradient w₀ (x + (-v))) (fun i => W1p.gradient (w' i) (x + (-v))))
    have hv_snd : ∀ x : WithLp 2 (ℝ × E), (x + v).snd = x.snd + h • τ := fun _ => rfl
    simpa only [MeasurableEquiv.coe_addRight, v, add_neg_cancel_right, hv_snd] using hch.symm
  have hInt_shift : Integrable (fun x => p (x + v) *
      shearDiv b (a (x.snd + h • τ)) (W1p.gradient w₀ x) (fun i => W1p.gradient (w' i) x)) μH := by
    have hcomp := (hmp.integrable_comp_emb
      (MeasurableEquiv.addRight (WithLp.toLp 2 ((0 : ℝ), h • τ))).measurableEmbedding (g := fun x =>
      p x * shearDiv b (a x.snd) (W1p.gradient w₀ (x + (-v)))
        (fun i => W1p.gradient (w' i) (x + (-v))))).2 hInt_neg
    have hv_snd : ∀ x : WithLp 2 (ℝ × E), (x + v).snd = x.snd + h • τ := fun _ => rfl
    simpa only [Function.comp_def, MeasurableEquiv.coe_addRight, v, add_neg_cancel_right,
      hv_snd] using hcomp
  have hInt1 : Integrable (fun x => lpTangentialDiffQuot τ h p x *
      shearDiv b (a (x.snd + h • τ)) (W1p.gradient w₀ x) (fun i => W1p.gradient (w' i) x)) μH :=
    (Lp.memLp _).integrable_mul hDwh
  have hInt2 : Integrable (fun x => p x *
      ∑ i : ι, ⟪δ x.snd, b i⟫_ℝ * (W1p.gradient (w' i) x).fst) μH :=
    (Lp.memLp p).integrable_mul (memLp_sum_inner_fst b hδ_cont hδ_bd (fun i => W1p.gradient (w' i)))
  change ∫ x in H, p x * shearDiv b (a x.snd)
        (W1p.gradient (-tangDQ τ (-h) w₀) x)
        (fun i => W1p.gradient (-tangDQ τ (-h) (w' i)) x) =
      (∫ x in H, lpTangentialDiffQuot τ h p x *
        shearDiv b (a (x.snd + h • τ)) (W1p.gradient w₀ x) (fun i => W1p.gradient (w' i) x)) -
      (∫ x in H, p x * ∑ i : ι, ⟪δ x.snd, b i⟫_ℝ * (W1p.gradient (w' i) x).fst)
  rw [hLHS, hshift, ← integral_sub hInt_shift hInt_0, ← integral_const_mul,
    ← integral_sub hInt1 hInt2]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_lpTangentialDiffQuot_ae τ h p] with x hp
  have hcoeff : h⁻¹ * (shearDiv b (a (x.snd + h • τ)) (W1p.gradient w₀ x)
        (fun i => W1p.gradient (w' i) x) -
      shearDiv b (a x.snd) (W1p.gradient w₀ x) (fun i => W1p.gradient (w' i) x)) =
      -(∑ i : ι, ⟪δ x.snd, b i⟫_ℝ * (W1p.gradient (w' i) x).fst) := by
    rw [shearDiv_sub_coeff, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hin : ⟪δ x.snd, b i⟫_ℝ = -(h⁻¹ * ⟪a x.snd - a (x.snd + h • τ), b i⟫_ℝ) := by
      simp only [δ, inner_smul_left, RCLike.conj_to_real, inner_sub_left]
      ring
    rw [hin]
    ring
  rw [hp]
  have hsp : h⁻¹ * (p (x + v) *
        shearDiv b (a (x.snd + h • τ)) (W1p.gradient w₀ x) (fun i => W1p.gradient (w' i) x) -
      p x * shearDiv b (a x.snd) (W1p.gradient w₀ x) (fun i => W1p.gradient (w' i) x)) =
      h⁻¹ * (p (x + v) - p x) *
        shearDiv b (a (x.snd + h • τ)) (W1p.gradient w₀ x) (fun i => W1p.gradient (w' i) x) +
      p x * (h⁻¹ * (shearDiv b (a (x.snd + h • τ)) (W1p.gradient w₀ x)
          (fun i => W1p.gradient (w' i) x) -
        shearDiv b (a x.snd) (W1p.gradient w₀ x) (fun i => W1p.gradient (w' i) x))) := by ring
  rw [hsp, hcoeff]
  ring

theorem shearDiv_tangDQ_ae {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {a : E → E} (τ : E) {h : ℝ} (_hh : h ≠ 0)
    (g : Lp ℝ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))))
    (u₀ : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
    (u' : ι → W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
    (hdiv : ∀ᵐ x ∂volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))),
      shearDiv b (a x.snd) (W1p.gradient u₀ x) (fun i => W1p.gradient (u' i) x) = g x) :
    ∀ᵐ x ∂volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))),
      shearDiv b (a (x.snd + h • τ)) (W1p.gradient (tangDQ τ h u₀) x)
        (fun i => W1p.gradient (tangDQ τ h (u' i)) x) =
      lpTangentialDiffQuot τ h g x +
        ∑ i : ι, ⟪h⁻¹ • (a (x.snd + h • τ) - a x.snd), b i⟫_ℝ *
          (W1p.gradient (u' i) x).fst := by
  let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
  let μH : Measure (WithLp 2 (ℝ × E)) := volume.restrict (H : Set (WithLp 2 (ℝ × E)))
  let v := WithLp.toLp 2 ((0 : ℝ), h • τ)
  have hposv : h • WithLp.toLp 2 ((0 : ℝ), τ) = v := by
    apply WithLp.ofLp_injective 2; ext <;> simp [v]
  have hmp := measurePreserving_tangential_normalHalfSpace τ h
  have hdiv_shift : ∀ᵐ x ∂μH,
      shearDiv b (a (x.snd + h • τ)) (W1p.gradient u₀ (x + v))
        (fun i => W1p.gradient (u' i) (x + v)) = g (x + v) := by
    have h1 := hmp.quasiMeasurePreserving.ae_eq_comp hdiv
    exact h1.mono fun x hx => hx
  have hgu' : ∀ᵐ x ∂μH, ∀ i ∈ (Finset.univ : Finset ι),
      W1p.gradient (tangDQ τ h (u' i)) x =
        h⁻¹ • (W1p.gradient (u' i) (x + v) - W1p.gradient (u' i) x) :=
    (ae_ball_iff (Finset.countable_toSet _)).2 fun i _ =>
      (W1p.gradient_differenceQuotient_ae le_rfl (WithLp.toLp 2 ((0 : ℝ), τ)) h
        (mapsTo_tangential_normalHalfSpace τ h) (u' i)).mono fun x hx => by rw [hx, hposv]
  filter_upwards [hdiv, hdiv_shift,
    W1p.gradient_differenceQuotient_ae le_rfl (WithLp.toLp 2 ((0 : ℝ), τ)) h
      (mapsTo_tangential_normalHalfSpace τ h) u₀,
    hgu', coeFn_lpTangentialDiffQuot_ae τ h g] with x hdx hdxv hgu0 hgu'x hgx
  have hfun : (fun i => W1p.gradient (tangDQ τ h (u' i)) x) =
      fun i => h⁻¹ • (W1p.gradient (u' i) (x + v) - W1p.gradient (u' i) x) :=
    funext fun i => hgu'x i (Finset.mem_univ i)
  rw [hgu0, hposv, hfun, shearDiv_smul, shearDiv_sub, hdxv, hgx]
  have hsub : shearDiv b (a x.snd) (W1p.gradient u₀ x) (fun i => W1p.gradient (u' i) x) -
      shearDiv b (a (x.snd + h • τ)) (W1p.gradient u₀ x) (fun i => W1p.gradient (u' i) x) =
      ∑ i : ι, ⟪a (x.snd + h • τ) - a x.snd, b i⟫_ℝ * (W1p.gradient (u' i) x).fst :=
    shearDiv_sub_coeff b (a x.snd) (a (x.snd + h • τ)) _ _
  have hdiff : h⁻¹ * (g (x + v) -
      shearDiv b (a (x.snd + h • τ)) (W1p.gradient u₀ x) (fun i => W1p.gradient (u' i) x)) =
      h⁻¹ * (g (x + v) - g x) + h⁻¹ * (shearDiv b (a x.snd) (W1p.gradient u₀ x)
          (fun i => W1p.gradient (u' i) x) -
        shearDiv b (a (x.snd + h • τ)) (W1p.gradient u₀ x) (fun i => W1p.gradient (u' i) x)) := by
    rw [hdx]; ring
  rw [hdiff, hsub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [inner_smul_left, RCLike.conj_to_real]
  ring

theorem abs_integral_shearGrad_err_left_le {a : E → E} (ha_cont : Continuous a)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ y, ‖a y‖ ≤ M)
    {δ : E → E} (hδ_cont : Continuous δ) {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ y, ‖δ y‖ ≤ K)
    (c : E)
    (u w : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2) :
    |∫ x in normalHalfSpace (E := E) 0,
        ⟪WithLp.toLp 2 ((0 : ℝ), (W1p.gradient u x).fst • δ x.snd),
         shearGrad (a (x.snd + c)) (W1p.gradient w x)⟫_ℝ| ≤
      K * (1 + M) * ‖W1p.gradient u‖ * ‖W1p.gradient w‖ := by
  let μH : Measure (WithLp 2 (ℝ × E)) :=
    volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))
  have h1 := memLp_shearGrad_vec hδ_cont hK (W1p.gradient u)
  have h2 := memLp_shearGrad_shift ha_cont hM c (W1p.gradient w)
  have hcs := integral_inner_le_mul_sqrt_integral_sq h1 h2
  have hb1 : Real.sqrt (∫ x, ‖WithLp.toLp 2 ((0 : ℝ), (W1p.gradient u x).fst • δ x.snd)‖ ^ 2 ∂μH) ≤
      K * ‖W1p.gradient u‖ := by
    have hle : ∫ x, ‖WithLp.toLp 2 ((0 : ℝ), (W1p.gradient u x).fst • δ x.snd)‖ ^ 2 ∂μH ≤
        K ^ 2 * ∫ x, ‖W1p.gradient u x‖ ^ 2 ∂μH := by
      rw [← integral_const_mul]
      refine integral_mono h1.norm.integrable_sq
        ((Lp.memLp (W1p.gradient u)).norm.integrable_sq.const_mul _) fun x => ?_
      rw [WithLp.prod_norm_sq_eq_of_L2]
      have hfst : |(W1p.gradient u x).fst| ^ 2 ≤ ‖W1p.gradient u x‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]; simp [Real.norm_eq_abs]
      have hlhs : ‖(WithLp.toLp 2 ((0 : ℝ), (W1p.gradient u x).fst • δ x.snd)).fst‖ ^ 2 +
          ‖(WithLp.toLp 2 ((0 : ℝ), (W1p.gradient u x).fst • δ x.snd)).snd‖ ^ 2 =
          |(W1p.gradient u x).fst| ^ 2 * ‖δ x.snd‖ ^ 2 := by
        simp [norm_smul, Real.norm_eq_abs, mul_pow]
      rw [hlhs]
      calc |(W1p.gradient u x).fst| ^ 2 * ‖δ x.snd‖ ^ 2
          ≤ ‖W1p.gradient u x‖ ^ 2 * K ^ 2 :=
            mul_le_mul hfst (pow_le_pow_left₀ (norm_nonneg _) (hK _) 2) (sq_nonneg _) (sq_nonneg _)
        _ = K ^ 2 * ‖W1p.gradient u x‖ ^ 2 := mul_comm _ _
    calc Real.sqrt (∫ x, ‖WithLp.toLp 2 ((0 : ℝ), (W1p.gradient u x).fst • δ x.snd)‖ ^ 2 ∂μH)
        ≤ Real.sqrt (K ^ 2 * ∫ x, ‖W1p.gradient u x‖ ^ 2 ∂μH) := Real.sqrt_le_sqrt hle
      _ = K * ‖W1p.gradient u‖ := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hK0, sqrt_integral_norm_sq_lp]
  have hb2 : Real.sqrt (∫ x, ‖shearGrad (a (x.snd + c)) (W1p.gradient w x)‖ ^ 2 ∂μH) ≤
      (1 + M) * ‖W1p.gradient w‖ := by
    have hle : ∫ x, ‖shearGrad (a (x.snd + c)) (W1p.gradient w x)‖ ^ 2 ∂μH ≤
        (1 + M) ^ 2 * ∫ x, ‖W1p.gradient w x‖ ^ 2 ∂μH := by
      rw [← integral_const_mul]
      refine integral_mono h2.norm.integrable_sq
        ((Lp.memLp (W1p.gradient w)).norm.integrable_sq.const_mul _) fun x => ?_
      calc ‖shearGrad (a (x.snd + c)) (W1p.gradient w x)‖ ^ 2
          ≤ ((1 + ‖a (x.snd + c)‖) * ‖W1p.gradient w x‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_shearGrad_le _ _) 2
        _ = (1 + ‖a (x.snd + c)‖) ^ 2 * ‖W1p.gradient w x‖ ^ 2 := mul_pow _ _ 2
        _ ≤ (1 + M) ^ 2 * ‖W1p.gradient w x‖ ^ 2 := by
            gcongr; exact hM _
    calc Real.sqrt (∫ x, ‖shearGrad (a (x.snd + c)) (W1p.gradient w x)‖ ^ 2 ∂μH)
        ≤ Real.sqrt ((1 + M) ^ 2 * ∫ x, ‖W1p.gradient w x‖ ^ 2 ∂μH) := Real.sqrt_le_sqrt hle
      _ = (1 + M) * ‖W1p.gradient w‖ := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith), sqrt_integral_norm_sq_lp]
  calc |∫ x in normalHalfSpace (E := E) 0,
          ⟪WithLp.toLp 2 ((0 : ℝ), (W1p.gradient u x).fst • δ x.snd),
           shearGrad (a (x.snd + c)) (W1p.gradient w x)⟫_ℝ|
      ≤ Real.sqrt (∫ x, ‖WithLp.toLp 2 ((0 : ℝ), (W1p.gradient u x).fst • δ x.snd)‖ ^ 2 ∂μH) *
          Real.sqrt (∫ x, ‖shearGrad (a (x.snd + c)) (W1p.gradient w x)‖ ^ 2 ∂μH) := hcs
    _ ≤ (K * ‖W1p.gradient u‖) * ((1 + M) * ‖W1p.gradient w‖) :=
        mul_le_mul hb1 hb2 (Real.sqrt_nonneg _) (mul_nonneg hK0 (norm_nonneg _))
    _ = K * (1 + M) * ‖W1p.gradient u‖ * ‖W1p.gradient w‖ := by ring

theorem abs_integral_shearGrad_inner_le {a : E → E} (ha_cont : Continuous a)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ y, ‖a y‖ ≤ M) (c : E)
    (u w : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2) :
    |∫ x in normalHalfSpace (E := E) 0,
        ⟪shearGrad (a (x.snd + c)) (W1p.gradient u x),
         shearGrad (a (x.snd + c)) (W1p.gradient w x)⟫_ℝ| ≤
      (1 + M) ^ 2 * ‖W1p.gradient u‖ * ‖W1p.gradient w‖ := by
  let μH : Measure (WithLp 2 (ℝ × E)) :=
    volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))
  have h1 := memLp_shearGrad_shift ha_cont hM c (W1p.gradient u)
  have h2 := memLp_shearGrad_shift ha_cont hM c (W1p.gradient w)
  have hbd : ∀ z : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2,
      Real.sqrt (∫ x, ‖shearGrad (a (x.snd + c)) (W1p.gradient z x)‖ ^ 2 ∂μH) ≤
        (1 + M) * ‖W1p.gradient z‖ := fun z => by
    have hz := memLp_shearGrad_shift ha_cont hM c (W1p.gradient z)
    have hle : ∫ x, ‖shearGrad (a (x.snd + c)) (W1p.gradient z x)‖ ^ 2 ∂μH ≤
        (1 + M) ^ 2 * ∫ x, ‖W1p.gradient z x‖ ^ 2 ∂μH := by
      rw [← integral_const_mul]
      refine integral_mono hz.norm.integrable_sq
        ((Lp.memLp (W1p.gradient z)).norm.integrable_sq.const_mul _) fun x => ?_
      calc ‖shearGrad (a (x.snd + c)) (W1p.gradient z x)‖ ^ 2
          ≤ ((1 + ‖a (x.snd + c)‖) * ‖W1p.gradient z x‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_shearGrad_le _ _) 2
        _ = (1 + ‖a (x.snd + c)‖) ^ 2 * ‖W1p.gradient z x‖ ^ 2 := mul_pow _ _ 2
        _ ≤ (1 + M) ^ 2 * ‖W1p.gradient z x‖ ^ 2 := by gcongr; exact hM _
    calc Real.sqrt (∫ x, ‖shearGrad (a (x.snd + c)) (W1p.gradient z x)‖ ^ 2 ∂μH)
        ≤ Real.sqrt ((1 + M) ^ 2 * ∫ x, ‖W1p.gradient z x‖ ^ 2 ∂μH) := Real.sqrt_le_sqrt hle
      _ = (1 + M) * ‖W1p.gradient z‖ := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith), sqrt_integral_norm_sq_lp]
  calc |∫ x in normalHalfSpace (E := E) 0,
          ⟪shearGrad (a (x.snd + c)) (W1p.gradient u x),
           shearGrad (a (x.snd + c)) (W1p.gradient w x)⟫_ℝ|
      ≤ Real.sqrt (∫ x, ‖shearGrad (a (x.snd + c)) (W1p.gradient u x)‖ ^ 2 ∂μH) *
          Real.sqrt (∫ x, ‖shearGrad (a (x.snd + c)) (W1p.gradient w x)‖ ^ 2 ∂μH) :=
        integral_inner_le_mul_sqrt_integral_sq h1 h2
    _ ≤ ((1 + M) * ‖W1p.gradient u‖) * ((1 + M) * ‖W1p.gradient w‖) :=
        mul_le_mul (hbd u) (hbd w) (Real.sqrt_nonneg _) (mul_nonneg (by linarith) (norm_nonneg _))
    _ = (1 + M) ^ 2 * ‖W1p.gradient u‖ * ‖W1p.gradient w‖ := by ring

theorem abs_integral_mul_sum_inner_fst_le {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E)
    {δ : E → E} (hδ_cont : Continuous δ) {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ y, ‖δ y‖ ≤ K)
    (q : Lp ℝ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))))
    (w' : ι → W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2) :
    |∫ x in normalHalfSpace (E := E) 0,
        q x * ∑ i : ι, ⟪δ x.snd, b i⟫_ℝ * (W1p.gradient (w' i) x).fst| ≤
      K * ‖q‖ * Real.sqrt (∑ i : ι, ‖W1p.gradient (w' i)‖ ^ 2) := by
  let μH : Measure (WithLp 2 (ℝ × E)) :=
    volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))
  have hs := memLp_sum_inner_fst b hδ_cont hK (fun i => W1p.gradient (w' i))
  have hcs := integral_inner_le_mul_sqrt_integral_sq (Lp.memLp q) hs
  have hinner_eq : (fun x => ⟪q x, ∑ i : ι, ⟪δ x.snd, b i⟫_ℝ * (W1p.gradient (w' i) x).fst⟫_ℝ) =
      fun x => q x * ∑ i : ι, ⟪δ x.snd, b i⟫_ℝ * (W1p.gradient (w' i) x).fst := by
    ext x; simp [RCLike.inner_apply, mul_comm]
  rw [hinner_eq, sqrt_integral_norm_sq_lp] at hcs
  have hbd : Real.sqrt (∫ x, ‖∑ i : ι, ⟪δ x.snd, b i⟫_ℝ * (W1p.gradient (w' i) x).fst‖ ^ 2 ∂μH) ≤
      K * Real.sqrt (∑ i : ι, ‖W1p.gradient (w' i)‖ ^ 2) := by
    have hint_sum : Integrable (fun x => ∑ i : ι, ‖W1p.gradient (w' i) x‖ ^ 2) μH :=
      integrable_finset_sum_aux Finset.univ fun i _ =>
        (Lp.memLp (W1p.gradient (w' i))).norm.integrable_sq
    have hle : ∫ x, ‖∑ i : ι, ⟪δ x.snd, b i⟫_ℝ * (W1p.gradient (w' i) x).fst‖ ^ 2 ∂μH ≤
        K ^ 2 * ∑ i : ι, ‖W1p.gradient (w' i)‖ ^ 2 := by
      have hsum_int : ∑ i : ι, ‖W1p.gradient (w' i)‖ ^ 2 =
          ∫ x, ∑ i : ι, ‖W1p.gradient (w' i) x‖ ^ 2 ∂μH := by
        rw [integral_finset_sum_aux Finset.univ fun i _ =>
          (Lp.memLp (W1p.gradient (w' i))).norm.integrable_sq]
        exact Finset.sum_congr rfl fun i _ => (integral_norm_sq_lp _).symm
      rw [hsum_int, ← integral_const_mul]
      refine integral_mono hs.norm.integrable_sq (hint_sum.const_mul _) fun x => ?_
      rw [Real.norm_eq_abs]
      have hpw := abs_sum_inner_mul_le b (δ x.snd) (fun i => (W1p.gradient (w' i) x).fst)
      have hsq1 := pow_le_pow_left₀ (abs_nonneg _) hpw 2
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq1
      have hfst_sum : ∑ i : ι, (W1p.gradient (w' i) x).fst ^ 2 ≤
          ∑ i : ι, ‖W1p.gradient (w' i) x‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => by
          rw [WithLp.prod_norm_sq_eq_of_L2]; simp [Real.norm_eq_abs]
      exact hsq1.trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hK _) 2) hfst_sum
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
    calc Real.sqrt (∫ x, ‖∑ i : ι, ⟪δ x.snd, b i⟫_ℝ * (W1p.gradient (w' i) x).fst‖ ^ 2 ∂μH)
        ≤ Real.sqrt (K ^ 2 * ∑ i : ι, ‖W1p.gradient (w' i)‖ ^ 2) := Real.sqrt_le_sqrt hle
      _ = K * Real.sqrt (∑ i : ι, ‖W1p.gradient (w' i)‖ ^ 2) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hK0]
  calc |∫ x in normalHalfSpace (E := E) 0,
          q x * ∑ i : ι, ⟪δ x.snd, b i⟫_ℝ * (W1p.gradient (w' i) x).fst|
      ≤ ‖q‖ * Real.sqrt (∫ x, ‖∑ i : ι, ⟪δ x.snd, b i⟫_ℝ *
          (W1p.gradient (w' i) x).fst‖ ^ 2 ∂μH) := hcs
    _ ≤ ‖q‖ * (K * Real.sqrt (∑ i : ι, ‖W1p.gradient (w' i)‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hbd (norm_nonneg _)
    _ = K * ‖q‖ * Real.sqrt (∑ i : ι, ‖W1p.gradient (w' i)‖ ^ 2) := by ring

theorem abs_integral_mul_lp_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f g : Lp ℝ 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ ‖f‖ * ‖g‖ := by
  have hcs := integral_inner_le_mul_sqrt_integral_sq (Lp.memLp f) (Lp.memLp g)
  rw [sqrt_integral_norm_sq_lp, sqrt_integral_norm_sq_lp] at hcs
  have heq : (fun x => ⟪f x, g x⟫_ℝ) = fun x => f x * g x := by
    ext x; simp [RCLike.inner_apply, mul_comm]
  rwa [heq] at hcs

theorem sum_mul_le_sqrt_sum_sq {ι : Type*} [Fintype ι] (x y : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    ∑ i : ι, x i * y i ≤ Real.sqrt (∑ i : ι, x i ^ 2) * Real.sqrt (∑ i : ι, y i ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) x y
  have hsqrt := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq (Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (hy i)),
    Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg _)] at hsqrt
  exact hsqrt

theorem sqrt_sum_sq_le_sum {ι : Type*} [Fintype ι] (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) :
    Real.sqrt (∑ i : ι, x i ^ 2) ≤ ∑ i : ι, x i := by
  have hle : ∑ i : ι, x i ^ 2 ≤ (∑ i : ι, x i) ^ 2 := by
    have h1 : ∑ i : ι, x i ^ 2 ≤ ∑ i : ι, x i * (∑ j : ι, x j) :=
      Finset.sum_le_sum fun i _ => by
        rw [sq]
        exact mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun j _ => hx j) (Finset.mem_univ i)) (hx i)
    rw [← Finset.sum_mul, ← sq] at h1
    exact h1
  exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (Finset.sum_nonneg fun i _ => hx i))


end TangentialDifferenceQuotients

end TauCeti.PDE
