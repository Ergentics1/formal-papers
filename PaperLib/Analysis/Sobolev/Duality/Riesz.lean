module

public import PaperLib.Analysis.Sobolev.Duality.Basic
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import TauCeti.Analysis.Sobolev.W1p.Interval.Nonseparable

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# Helmholtz and Dirichlet Laplacian Riesz Equivalences, Kernel Witnesses, and Endpoint `W^{1,∞}`

On the Dirichlet Hilbert Sobolev space `H^1_0(Ω, μ) = W^{1,2}_0(Ω, μ)`, the Fréchet–Riesz map
gives the isometric Helmholtz equivalence `W1p0.helmholtzRieszₗᵢ` representing `-Δ + Id`, while
Poincaré coercivity on slab-bounded domains in `ℝ^{d+1}` combines with Lax–Milgram to construct the
Dirichlet Laplacian continuous linear isomorphism `W1p0.dirichletLaplacianCLE`. This module also
establishes nontriviality and active dual witnesses on nonempty open sets, explicit nonzero kernel
witnesses for `W1p0.divergencePairing` demonstrating non-uniqueness of divergence representations,
and quantitative sawtooth separation in `W^{1,∞}((a, b))` (re-exporting
`TauCeti.W1p.not_separableSpace_Ioo_top` from
`TauCeti.Analysis.Sobolev.W1p.Interval.Nonseparable`).

## Main declarations

- `TauCeti.W1p0.inner_eq_setIntegral`, `TauCeti.W1p0.helmholtzRieszₗᵢ`,
  `TauCeti.W1p0.dirichletForm`: explicit `H^1_0` inner product, Helmholtz isometric Riesz
  isomorphism, and Dirichlet gradient bilinear form.
- `TauCeti.W1p0.mul_norm_sq_le_dirichletForm_self_of_subset_slab`,
  `TauCeti.W1p0.isCoercive_dirichletForm_of_subset_slab`, `TauCeti.W1p0.dirichletLaplacianCLE`:
  Poincaré coercivity and Lax–Milgram Dirichlet Laplacian isomorphism on slab-bounded domains.
- `TauCeti.W1p0.nontrivial_of_nonempty`, `TauCeti.W1p0.exists_strongDual_ne_zero`,
  `TauCeti.smulTestFunctionLp`, `TauCeti.W1p0.divergencePairing_lineDeriv_testFunction_eq_zero`,
  `TauCeti.W1p0.exists_ne_zero_mem_ker_divergencePairing`: active dual witnesses and explicit
  divergence-pairing kernel non-uniqueness witnesses.
- `TauCeti.sawtoothW1pTop`, `TauCeti.value_sawtoothW1pTop_ae`,
  `TauCeti.gradient_sawtoothW1pTop_ae`, `TauCeti.norm_sub_sawtoothW1pTop_ge_one`:
  sawtooth family and quantitative separation in `W^{1,∞}((a, b))`.
-/

public section

noncomputable section

namespace TauCeti

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace NNReal Topology

/-! ### Helmholtz and Dirichlet Laplacian Riesz equivalences and endpoint `W^{1,∞}` -/

section RieszAndEndpoint

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

section Helmholtz

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E}

/-- Explicit integral formula for the Hilbert inner product on `H^1_0(Ω, μ) = W^{1,2}_0(Ω, μ)`. -/
theorem W1p0.inner_eq_setIntegral (u v : W1p0 mu Omega 2) :
    ⟪u, v⟫_ℝ =
      (∫ x in Omega, W1p.value (u : W1p mu Omega 2) x * W1p.value (v : W1p mu Omega 2) x ∂mu) +
        ∫ x in Omega, ⟪W1p.gradient (u : W1p mu Omega 2) x,
          W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu := by
  rw [Submodule.coe_inner, Submodule.coe_inner, L2.inner_def]
  have hint₁ : Integrable
      (fun x ↦ W1p.value (u : W1p mu Omega 2) x * W1p.value (v : W1p mu Omega 2) x)
      (mu.restrict Omega) :=
    (Lp.memLp (W1p.value (u : W1p mu Omega 2))).integrable_mul
      (Lp.memLp (W1p.value (v : W1p mu Omega 2)))
  have hint₂ : Integrable
      (fun x ↦ ⟪W1p.gradient (u : W1p mu Omega 2) x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ)
      (mu.restrict Omega) :=
    L2.integrable_inner (W1p.gradient (u : W1p mu Omega 2)) (W1p.gradient (v : W1p mu Omega 2))
  rw [← integral_add hint₁ hint₂]
  refine integral_congr_ae ?_
  filter_upwards [W1p.coe_ae_eq_toLp_value_gradient (u : W1p mu Omega 2),
    W1p.coe_ae_eq_toLp_value_gradient (v : W1p mu Omega 2)] with x hu hv
  rw [hu, hv, WithLp.prod_inner_apply]
  simp [RCLike.inner_apply, mul_comm]

/-- **Helmholtz Riesz isometric isomorphism** `ℒ_1 : H^1_0(Ω, μ) ≃ₗᵢ[ℝ] H^{-1}(Ω, μ)` representing
`-Δ + Id` via `⟨ℒ_1 u, v⟩ = ∫_Ω u v dμ + ∫_Ω ⟪∇u, ∇v⟫ dμ`. -/
def W1p0.helmholtzRieszₗᵢ :
    W1p0 mu Omega 2 ≃ₗᵢ[ℝ] StrongDual ℝ (W1p0 mu Omega 2) :=
  InnerProductSpace.toDual ℝ (W1p0 mu Omega 2)

/-- Explicit Fréchet–Riesz formula for `W1p0.helmholtzRieszₗᵢ`. -/
theorem W1p0.helmholtzRieszₗᵢ_def :
    W1p0.helmholtzRieszₗᵢ (mu := mu) (Omega := Omega) =
      InnerProductSpace.toDual ℝ (W1p0 mu Omega 2) := by
  rfl

/-- Integral evaluation formula for `W1p0.helmholtzRieszₗᵢ u v`. -/
@[simp, grind =]
theorem W1p0.helmholtzRieszₗᵢ_apply (u v : W1p0 mu Omega 2) :
    W1p0.helmholtzRieszₗᵢ u v =
      (∫ x in Omega, W1p.value (u : W1p mu Omega 2) x * W1p.value (v : W1p mu Omega 2) x ∂mu) +
        ∫ x in Omega, ⟪W1p.gradient (u : W1p mu Omega 2) x,
          W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu := by
  rw [W1p0.helmholtzRieszₗᵢ_def, InnerProductSpace.toDual_apply_apply, W1p0.inner_eq_setIntegral]

/-- Variational characterization of the inverse Helmholtz Riesz map `W1p0.helmholtzRieszₗᵢ.symm`. -/
theorem W1p0.helmholtzRieszₗᵢ_symm_apply (T : StrongDual ℝ (W1p0 mu Omega 2))
    (v : W1p0 mu Omega 2) :
    (∫ x in Omega,
          W1p.value ((W1p0.helmholtzRieszₗᵢ (mu := mu) (Omega := Omega)).symm T :
            W1p mu Omega 2) x * W1p.value (v : W1p mu Omega 2) x ∂mu) +
        ∫ x in Omega,
          ⟪W1p.gradient ((W1p0.helmholtzRieszₗᵢ (mu := mu) (Omega := Omega)).symm T :
            W1p mu Omega 2) x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu = T v := by
  rw [← W1p0.helmholtzRieszₗᵢ_apply]
  exact DFunLike.congr_fun
    ((W1p0.helmholtzRieszₗᵢ (mu := mu) (Omega := Omega)).apply_symm_apply T) v

/-- Continuous symmetric Dirichlet gradient bilinear form
`(u, v) ↦ ∫_Ω ⟪∇u(x), ∇v(x)⟫ dμ(x)` on `H^1_0(Ω, μ)`. -/
def W1p0.dirichletForm (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E) :
    W1p0 mu Omega 2 →L[ℝ] W1p0 mu Omega 2 →L[ℝ] ℝ :=
  (innerSL ℝ (E := Lp E 2 (mu.restrict Omega))).bilinearComp
    (W1p0.gradientL (mu := mu) (Omega := Omega) (p := 2))
    (W1p0.gradientL (mu := mu) (Omega := Omega) (p := 2))

/-- Explicit bilinear-composition formula for `W1p0.dirichletForm`. -/
theorem W1p0.dirichletForm_def (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E) :
    W1p0.dirichletForm mu Omega =
      (innerSL ℝ (E := Lp E 2 (mu.restrict Omega))).bilinearComp
        (W1p0.gradientL (mu := mu) (Omega := Omega) (p := 2))
        (W1p0.gradientL (mu := mu) (Omega := Omega) (p := 2)) := by
  rfl

/-- Integral evaluation formula for `W1p0.dirichletForm mu Omega u v`. -/
@[simp, grind =]
theorem W1p0.dirichletForm_apply (u v : W1p0 mu Omega 2) :
    W1p0.dirichletForm mu Omega u v =
      ∫ x in Omega, ⟪W1p.gradient (u : W1p mu Omega 2) x,
        W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu := by
  rw [W1p0.dirichletForm_def, ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply,
    W1p0.gradientL_apply, W1p0.gradientL_apply, L2.inner_def]

/-- Diagonal evaluation `W1p0.dirichletForm mu Omega u u = ‖∇u‖_{L^2(Ω, μ)}^2`. -/
theorem W1p0.dirichletForm_apply_self (u : W1p0 mu Omega 2) :
    W1p0.dirichletForm mu Omega u u = ‖W1p.gradient (u : W1p mu Omega 2)‖ ^ 2 := by
  rw [W1p0.dirichletForm_def, ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply,
    W1p0.gradientL_apply, real_inner_self_eq_norm_sq]

/-- Diagonal upper bound `W1p0.dirichletForm mu Omega u u ≤ ‖u‖_{H^1(Ω, μ)}^2`. -/
theorem W1p0.dirichletForm_apply_self_le (u : W1p0 mu Omega 2) :
    W1p0.dirichletForm mu Omega u u ≤ ‖u‖ ^ 2 := by
  rw [W1p0.dirichletForm_apply_self, ← Submodule.norm_coe,
    W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
  linarith [sq_nonneg ‖W1p.value (u : W1p mu Omega 2)‖]

end Helmholtz

section DirichletLaplacianSlab

private lemma real_slab_sq_le {x y P : ℝ} (hx : 0 ≤ x) (hP : 0 ≤ P) (h : x ≤ P * y)
    (hy : 0 ≤ y) :
    (1 + P ^ 2)⁻¹ * (x ^ 2 + y ^ 2) ≤ y ^ 2 := by
  have hpos : 0 < 1 + P ^ 2 := by positivity
  rw [inv_mul_le_iff₀ hpos]
  nlinarith [mul_le_mul h h hx (mul_nonneg hP hy)]

private lemma isCoercive_of_norm_sq_le {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {B : V →L[ℝ] V →L[ℝ] ℝ} {C : ℝ} (hC : 0 < C) (h : ∀ u : V, C * ‖u‖ ^ 2 ≤ B u u) :
    IsCoercive B := by
  refine ⟨C, hC, fun u ↦ ?_⟩
  rw [mul_assoc, ← sq]
  exact h u

variable {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}

/-- Coercivity lower bound `(1 + max(b - a, 0)^2)⁻¹ ‖u‖_{H^1(Ω)}^2 ≤ ∫_Ω ‖∇u‖^2 dx` on any
slab-contained open set `Ω ⊆ ℝ^{d+1}` (valid for all `a, b ∈ ℝ`). -/
theorem W1p0.mul_norm_sq_le_dirichletForm_self_of_subset_slab {i : Fin (d + 1)} {a b : ℝ}
    (hOmega : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))), x i ∈ Icc a b)
    (u : W1p0 volume Omega 2) :
    (1 + max (b - a) 0 ^ 2)⁻¹ * ‖u‖ ^ 2 ≤ W1p0.dirichletForm volume Omega u u := by
  have hnorm_sq : ‖u‖ ^ 2 =
      ‖W1p.value (u : W1p volume Omega 2)‖ ^ 2 + ‖W1p.gradient (u : W1p volume Omega 2)‖ ^ 2 := by
    rw [← Submodule.norm_coe]
    exact W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (u : W1p volume Omega 2)
  have hpoinc : ‖W1p.value (u : W1p volume Omega 2)‖ ≤
      max (b - a) 0 * ‖W1p.gradient (u : W1p volume Omega 2)‖ :=
    (W1p.norm_value_le_mul_norm_gradient_of_subset_slab hOmega u.2).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  rw [W1p0.dirichletForm_apply_self, hnorm_sq]
  exact real_slab_sq_le (norm_nonneg _) (le_max_right _ _) hpoinc (norm_nonneg _)

/-- On any slab-contained open set `Ω ⊆ ℝ^{d+1}`, `W1p0.dirichletForm volume Omega` is coercive on
`H^1_0(Ω)`. -/
theorem W1p0.isCoercive_dirichletForm_of_subset_slab {i : Fin (d + 1)} {a b : ℝ}
    (hOmega : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))), x i ∈ Icc a b) :
    IsCoercive (W1p0.dirichletForm volume Omega) :=
  isCoercive_of_norm_sq_le
    (inv_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)))
    (W1p0.mul_norm_sq_le_dirichletForm_self_of_subset_slab hOmega)

/-- **Dirichlet Laplacian continuous linear isomorphism**
`ℒ_0 : H^1_0(Ω) ≃L[ℝ] H^{-1}(Ω)` on a slab-contained open domain `Ω ⊆ ℝ^{d+1}`, constructed via
Lax–Milgram coercivity of the Dirichlet gradient form. -/
def W1p0.dirichletLaplacianCLE {i : Fin (d + 1)} {a b : ℝ}
    (hOmega : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))), x i ∈ Icc a b) :
    W1p0 volume Omega 2 ≃L[ℝ] StrongDual ℝ (W1p0 volume Omega 2) :=
  (W1p0.isCoercive_dirichletForm_of_subset_slab hOmega).continuousLinearEquivOfBilin.trans
    (InnerProductSpace.toDual ℝ (W1p0 volume Omega 2)).toContinuousLinearEquiv

/-- Explicit Lax–Milgram composition formula for `W1p0.dirichletLaplacianCLE`. -/
theorem W1p0.dirichletLaplacianCLE_def {i : Fin (d + 1)} {a b : ℝ}
    (hOmega : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))), x i ∈ Icc a b) :
    W1p0.dirichletLaplacianCLE hOmega =
      (W1p0.isCoercive_dirichletForm_of_subset_slab hOmega).continuousLinearEquivOfBilin.trans
        (InnerProductSpace.toDual ℝ (W1p0 volume Omega 2)).toContinuousLinearEquiv := by
  rfl

/-- Integral evaluation formula for `W1p0.dirichletLaplacianCLE hOmega u v`. -/
@[simp, grind =]
theorem W1p0.dirichletLaplacianCLE_apply {i : Fin (d + 1)} {a b : ℝ}
    (hOmega : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))), x i ∈ Icc a b)
    (u v : W1p0 volume Omega 2) :
    W1p0.dirichletLaplacianCLE hOmega u v =
      ∫ x in Omega, ⟪W1p.gradient (u : W1p volume Omega 2) x,
        W1p.gradient (v : W1p volume Omega 2) x⟫_ℝ ∂volume := by
  let hB := W1p0.isCoercive_dirichletForm_of_subset_slab hOmega
  change InnerProductSpace.toDual ℝ (W1p0 volume Omega 2)
      (hB.continuousLinearEquivOfBilin u) v = _
  rw [InnerProductSpace.toDual_apply_apply, IsCoercive.continuousLinearEquivOfBilin_apply,
    W1p0.dirichletForm_apply]

/-- Variational characterization of the inverse Dirichlet Laplacian
`(W1p0.dirichletLaplacianCLE hOmega).symm`. -/
theorem W1p0.dirichletLaplacianCLE_symm_apply {i : Fin (d + 1)} {a b : ℝ}
    (hOmega : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))), x i ∈ Icc a b)
    (T : StrongDual ℝ (W1p0 volume Omega 2)) (v : W1p0 volume Omega 2) :
    ∫ x in Omega,
        ⟪W1p.gradient ((W1p0.dirichletLaplacianCLE hOmega).symm T : W1p volume Omega 2) x,
          W1p.gradient (v : W1p volume Omega 2) x⟫_ℝ ∂volume = T v := by
  rw [← W1p0.dirichletLaplacianCLE_apply hOmega]
  exact DFunLike.congr_fun ((W1p0.dirichletLaplacianCLE hOmega).apply_symm_apply T) v

/-- Coercivity lower bound `(1 + max(b - a, 0)^2)⁻¹ ‖u‖^2 ≤ ⟨ℒ_0 u, u⟩` for
`W1p0.dirichletLaplacianCLE`. -/
theorem W1p0.mul_norm_sq_le_dirichletLaplacianCLE_self {i : Fin (d + 1)} {a b : ℝ}
    (hOmega : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))), x i ∈ Icc a b)
    (u : W1p0 volume Omega 2) :
    (1 + max (b - a) 0 ^ 2)⁻¹ * ‖u‖ ^ 2 ≤ W1p0.dirichletLaplacianCLE hOmega u u := by
  rw [W1p0.dirichletLaplacianCLE_apply, ← W1p0.dirichletForm_apply]
  exact W1p0.mul_norm_sq_le_dirichletForm_self_of_subset_slab hOmega u

/-- Diagonal upper bound `⟨ℒ_0 u, u⟩ ≤ ‖u‖^2` for `W1p0.dirichletLaplacianCLE`. -/
theorem W1p0.dirichletLaplacianCLE_self_le_norm_sq {i : Fin (d + 1)} {a b : ℝ}
    (hOmega : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))), x i ∈ Icc a b)
    (u : W1p0 volume Omega 2) :
    W1p0.dirichletLaplacianCLE hOmega u u ≤ ‖u‖ ^ 2 := by
  rw [W1p0.dirichletLaplacianCLE_apply, ← W1p0.dirichletForm_apply]
  exact W1p0.dirichletForm_apply_self_le u

end DirichletLaplacianSlab

section WitnessesAndKernel

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E}

/-- On any nonempty open set `Ω ⊆ E`, `W^{1,p}_0(Ω, μ)` is nontrivial (`∃ u ≠ 0`). -/
theorem W1p0.nontrivial_of_nonempty {p : ℝ≥0∞} [Fact (1 ≤ p)] (hOmega : (Omega : Set E).Nonempty) :
    Nontrivial (W1p0 mu Omega p) := by
  obtain ⟨w, hw⟩ := W1p0.exists_value_ne_zero (mu := mu) (Omega := Omega) (p := p) hOmega
  refine ⟨⟨w, 0, fun h ↦ hw ?_⟩⟩
  rw [h, Submodule.coe_zero, ← W1p.valueL_apply, map_zero]

/-- On any nonempty open set `Ω ⊆ E`, the negative-order dual `StrongDual ℝ (W^{1,p}_0(Ω, μ))`
contains a nonzero continuous linear functional `T ≠ 0`. -/
theorem W1p0.exists_strongDual_ne_zero {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hOmega : (Omega : Set E).Nonempty) :
    ∃ T : StrongDual ℝ (W1p0 mu Omega p), T ≠ 0 := by
  have hnt : Nontrivial (W1p0 mu Omega p) := W1p0.nontrivial_of_nonempty hOmega
  obtain ⟨u, hu⟩ := exists_ne (0 : W1p0 mu Omega p)
  obtain ⟨T, _, hTu⟩ := exists_dual_vector ℝ u (norm_ne_zero_iff.mpr hu)
  refine ⟨T, fun h0 ↦ ?_⟩
  have h1 : (0 : ℝ) = ‖u‖ := by
    simpa [h0] using hTu
  exact (norm_pos_iff.mpr hu).ne h1

omit [FiniteDimensional ℝ E] in
/-- Embed a scalar test function `ψ ∈ 𝓓(Ω, ℝ)` tensored with a vector `e ∈ E` (`x ↦ ψ(x) • e`)
into `Lp E q (mu.restrict Omega)`. -/
def smulTestFunctionLp (q : ℝ≥0∞) [Fact (1 ≤ q)] (psi : 𝓓(Omega, ℝ)) (e : E) :
    Lp E q (mu.restrict Omega) :=
  (ContinuousLinearMap.toSpanSingleton ℝ e).compLpL q (mu.restrict Omega)
    (testFunctionLp (mu := mu) q psi)

omit [FiniteDimensional ℝ E] in
/-- Explicit `compLpL` formula for `smulTestFunctionLp`. -/
theorem smulTestFunctionLp_def (q : ℝ≥0∞) [Fact (1 ≤ q)] (psi : 𝓓(Omega, ℝ)) (e : E) :
    smulTestFunctionLp (mu := mu) q psi e =
      (ContinuousLinearMap.toSpanSingleton ℝ e).compLpL q (mu.restrict Omega)
        (testFunctionLp (mu := mu) q psi) := by
  rfl

omit [FiniteDimensional ℝ E] in
/-- Almost everywhere on `(Ω, μ)`, `smulTestFunctionLp q psi e` evaluates to `psi x • e`. -/
@[simp]
theorem smulTestFunctionLp_apply_ae (q : ℝ≥0∞) [Fact (1 ≤ q)] (psi : 𝓓(Omega, ℝ)) (e : E) :
    ∀ᵐ x ∂mu.restrict Omega, smulTestFunctionLp (mu := mu) q psi e x = psi x • e := by
  rw [smulTestFunctionLp_def]
  filter_upwards [(ContinuousLinearMap.toSpanSingleton ℝ e).coeFn_compLpL
      (testFunctionLp (mu := mu) q psi),
    testFunctionLp_apply_ae (mu := mu) q psi] with x hcomp hpsi
  rw [hcomp, hpsi, ContinuousLinearMap.toSpanSingleton_apply]

/-- **Kernel of `𝒫_{p,q}` on smooth compactly supported fields.** For any conjugate pair
`(p, q)`, test function `ψ ∈ C_c^∞(Ω)`, and vector `e ∈ E`, the pair `(∂_e ψ, ψ • e)` lies in the
kernel of `W1p0.divergencePairing p q`. -/
theorem W1p0.divergencePairing_lineDeriv_testFunction_eq_zero (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (psi : 𝓓(Omega, ℝ)) (e : E) :
    W1p0.divergencePairing (mu := mu) (Omega := Omega) p q
      (testFunctionLp q (TestFunction.lineDerivCLM ℝ e psi), smulTestFunctionLp q psi e) = 0 := by
  ext v
  rw [zero_apply, W1p0.divergencePairing_apply]
  have hd_ae : ∀ᵐ x ∂mu.restrict Omega,
      testFunctionLp (mu := mu) q (TestFunction.lineDerivCLM ℝ e psi) x =
        lineDeriv ℝ (psi : E → ℝ) x e := by
    filter_upwards [testFunctionLp_apply_ae (mu := mu) q (TestFunction.lineDerivCLM ℝ e psi)]
      with x hx
    rw [hx, TestFunction.lineDerivCLM_apply_of_le le_top]
  have heq₁ : (∫ x in Omega,
        testFunctionLp (mu := mu) q (TestFunction.lineDerivCLM ℝ e psi) x *
          W1p.value (v : W1p mu Omega p) x ∂mu) =
      ∫ x in Omega, lineDeriv ℝ (psi : E → ℝ) x e *
        Sobolev1JetLp.value ((v : W1p mu Omega p) : Sobolev1JetLp mu Omega p) x ∂mu := by
    refine integral_congr_ae ?_
    filter_upwards [hd_ae] with x hx
    rw [hx, W1p.value_coe]
  have heq₂ : (∫ x in Omega,
        ⟪smulTestFunctionLp (mu := mu) q psi e x,
          W1p.gradient (v : W1p mu Omega p) x⟫_ℝ ∂mu) =
      ∫ x in Omega, psi x *
        Sobolev1JetLp.candidateWeakFDeriv
          ((v : W1p mu Omega p) : Sobolev1JetLp mu Omega p) x e ∂mu := by
    refine integral_congr_ae ?_
    filter_upwards [smulTestFunctionLp_apply_ae (mu := mu) q psi e] with x hx
    rw [hx, real_inner_smul_left, W1p.gradient_coe, Sobolev1JetLp.candidateWeakFDeriv_apply]
  rw [heq₁, heq₂]
  have hqp : q.HolderConjugate p := ENNReal.HolderConjugate.symm
  have hd_mem : MemLp (fun x ↦ lineDeriv ℝ (psi : E → ℝ) x e) q (mu.restrict Omega) := by
    have hmem := memLp_testFunction (mu := mu) q (TestFunction.lineDerivCLM ℝ e psi)
    rwa [show ((TestFunction.lineDerivCLM ℝ e psi : 𝓓(Omega, ℝ)) : E → ℝ) =
      fun x ↦ lineDeriv ℝ (psi : E → ℝ) x e from
        funext fun _ ↦ TestFunction.lineDerivCLM_apply_of_le le_top] at hmem
  have h1 : Integrable
      (fun x ↦ lineDeriv ℝ (psi : E → ℝ) x e *
        Sobolev1JetLp.value ((v : W1p mu Omega p) : Sobolev1JetLp mu Omega p) x)
      (mu.restrict Omega) :=
    hd_mem.integrable_mul (Lp.memLp _)
  have h2 : Integrable
      (fun x ↦ psi x *
        Sobolev1JetLp.candidateWeakFDeriv
          ((v : W1p mu Omega p) : Sobolev1JetLp mu Omega p) x e)
      (mu.restrict Omega) := by
    have hcand : MemLp
        (fun x ↦ Sobolev1JetLp.candidateWeakFDeriv
          ((v : W1p mu Omega p) : Sobolev1JetLp mu Omega p) x e) p (mu.restrict Omega) := by
      simp only [Sobolev1JetLp.candidateWeakFDeriv_apply]
      exact (Lp.memLp _).const_inner e
    exact (memLp_testFunction (mu := mu) q psi).integrable_mul hcand
  rw [← integral_add h1 h2]
  exact (mem_w1pSubmodule_iff ((v : W1p mu Omega p) : Sobolev1JetLp mu Omega p)).mp
    (v : W1p mu Omega p).2 psi e

/-- **Non-uniqueness of divergence representations.** Whenever `Ω ⊆ E` is nonempty and
`dim_ℝ E ≥ 1` (`[Nontrivial E]`), there exists a nonzero pair `(f₀, F)` in the kernel of
`W1p0.divergencePairing p q`, realized by `(∂_e ψ, ψ • e)` for a smooth bump `ψ` and unit vector
`e ∈ E`. -/
theorem W1p0.exists_ne_zero_mem_ker_divergencePairing [Nontrivial E] (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hOmega : (Omega : Set E).Nonempty) :
    ∃ pair : Lp ℝ q (mu.restrict Omega) × Lp E q (mu.restrict Omega),
      pair ≠ 0 ∧
        pair ∈ LinearMap.ker
          (W1p0.divergencePairing (mu := mu) (Omega := Omega) p q).toLinearMap := by
  obtain ⟨x₀, hx₀⟩ := hOmega
  obtain ⟨g, hgs, hgc, hg, _, hgx₀⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (Omega.isOpen.mem_nhds hx₀)
  let psi : 𝓓(Omega, ℝ) := ⟨g, hg, hgc, hgs⟩
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let e : E := ‖v₀‖⁻¹ • v₀
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]
  let f₀ := testFunctionLp (mu := mu) q (TestFunction.lineDerivCLM ℝ e psi)
  let F := smulTestFunctionLp (mu := mu) q psi e
  refine ⟨(f₀, F), ?_, ?_⟩
  · intro hzero
    have hF0 : smulTestFunctionLp (mu := mu) q psi e = 0 := congrArg Prod.snd hzero
    have hpsi0 : testFunctionLp (mu := mu) q psi = 0 := by
      apply Lp.ext
      filter_upwards [testFunctionLp_apply_ae (mu := mu) q psi,
        smulTestFunctionLp_apply_ae (mu := mu) q psi e,
        Lp.coeFn_zero E q (mu.restrict Omega),
        Lp.coeFn_zero ℝ q (mu.restrict Omega)] with x hpsix hFx hE0 hR0
      rw [hF0] at hFx
      have hsmul0 : psi x • e = 0 := hFx.symm.trans (hE0.trans rfl)
      have hval0 : psi x = 0 := by
        have hn := congrArg norm hsmul0
        simpa [norm_smul, he_norm] using hn
      exact hpsix.trans (hval0.trans hR0.symm)
    have hpsi_zero_test : testFunctionLp (mu := mu) (Omega := Omega) q (0 : 𝓓(Omega, ℝ)) = 0 := by
      apply Lp.ext
      exact EventuallyEq.trans (testFunctionLp_apply_ae (mu := mu) q (0 : 𝓓(Omega, ℝ)))
        (Lp.coeFn_zero ℝ q (mu.restrict Omega)).symm
    have hpsi_eq : psi = 0 :=
      testFunctionLp_injective (nu := mu) (U := Omega) q (hpsi0.trans hpsi_zero_test.symm)
    have hgx₀_zero : g x₀ = 0 := congrArg (fun φ : 𝓓(Omega, ℝ) ↦ φ x₀) hpsi_eq
    linarith
  · rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    exact W1p0.divergencePairing_lineDeriv_testFunction_eq_zero p q psi e

end WitnessesAndKernel

section EndpointNonSeparable

private lemma hasWeakFDerivOn_sawtooth (a b t : ℝ) :
    HasWeakFDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun x : ℝ ↦ max (x - t) 0)
      (fun x : ℝ ↦ innerSL ℝ ((Ioi t).indicator (1 : ℝ → ℝ) x)) := by
  have hlip : LipschitzWith (1 + 0) (fun x : ℝ ↦ max (x - t) 0) :=
    (LipschitzWith.id.sub (LipschitzWith.const t)).max_const 0
  have hae_ne : ∀ᵐ x : ℝ ∂volume, x ≠ t := by
    rw [ae_iff]
    simp
  have hfderiv : ∀ᵐ x : ℝ ∂volume, x ∈ Ioo a b →
      HasFDerivAt (fun y : ℝ ↦ max (y - t) 0)
        (innerSL ℝ ((Ioi t).indicator (1 : ℝ → ℝ) x)) x := by
    filter_upwards [hae_ne] with x hxt _
    rcases lt_or_gt_of_ne hxt with hlt | hgt
    · have heq : (fun y : ℝ ↦ max (y - t) 0) =ᶠ[nhds x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [gt_mem_nhds hlt] with y hy
        exact max_eq_right (sub_nonpos.mpr hy.le)
      have h0 : (Ioi t).indicator (1 : ℝ → ℝ) x = 0 :=
        indicator_of_notMem (not_lt.mpr hlt.le) _
      rw [h0, map_zero]
      exact (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq heq
    · have heq : (fun y : ℝ ↦ max (y - t) 0) =ᶠ[nhds x] fun y ↦ y - t := by
        filter_upwards [lt_mem_nhds hgt] with y hy
        exact max_eq_left (sub_nonneg.mpr hy.le)
      have h1 : (Ioi t).indicator (1 : ℝ → ℝ) x = 1 :=
        indicator_of_mem hgt _
      have hid : innerSL ℝ (1 : ℝ) = ContinuousLinearMap.id ℝ ℝ := by
        ext
        simp
      rw [h1, hid]
      exact ((hasFDerivAt_id x).sub_const t).congr_of_eventuallyEq heq
  exact hlip.locallyLipschitz.locallyLipschitzOn.hasWeakFDerivOn hfderiv

private lemma memLp_sawtooth_val (a b t : ℝ) :
    MemLp (fun x : ℝ ↦ max (x - t) 0) ∞ (volume.restrict (Ioo a b)) := by
  refine memLp_top_of_bound
    ((continuous_id.sub continuous_const).max continuous_const).aestronglyMeasurable
    (max (b - t) 0) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  exact max_le_max_right 0 (sub_le_sub_right hx.2.le t)

private lemma memLp_sawtooth_grad (a b t : ℝ) :
    MemLp ((Ioi t).indicator (1 : ℝ → ℝ)) ∞ (volume.restrict (Ioo a b)) := by
  refine memLp_top_of_bound (aestronglyMeasurable_const.indicator measurableSet_Ioi) 1 ?_
  exact Eventually.of_forall fun x ↦ by
    by_cases hx : x ∈ Ioi t <;> simp [hx]

/-- Sawtooth primitive `u_t(x) = max(x - t, 0)` as an element of `W^{1,∞}((a, b))` with weak
derivative `1_{(t, ∞)}`. -/
def sawtoothW1pTop (a b t : ℝ) : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ ∞ :=
  W1p.mk ((memLp_sawtooth_val a b t).toLp _) ((memLp_sawtooth_grad a b t).toLp _) <|
    ((hasWeakFDerivOn_sawtooth a b t).congr_ae
      (memLp_sawtooth_val a b t).coeFn_toLp.symm).congr_ae_deriv
      ((memLp_sawtooth_grad a b t).coeFn_toLp.symm.mono fun _ hx ↦ congrArg (innerSL ℝ) hx)

/-- Almost everywhere on `(a, b)`, `sawtoothW1pTop a b t` has value `max (x - t) 0`. -/
theorem value_sawtoothW1pTop_ae (a b t : ℝ) :
    (W1p.value (sawtoothW1pTop a b t) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ max (x - t) 0 := by
  rw [sawtoothW1pTop, W1p.value_mk]
  exact (memLp_sawtooth_val a b t).coeFn_toLp

/-- Almost everywhere on `(a, b)`, `sawtoothW1pTop a b t` has weak derivative `1_{(t, ∞)}`. -/
theorem gradient_sawtoothW1pTop_ae (a b t : ℝ) :
    (W1p.gradient (sawtoothW1pTop a b t) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      (Ioi t).indicator (1 : ℝ → ℝ) := by
  rw [sawtoothW1pTop, W1p.gradient_mk]
  exact (memLp_sawtooth_grad a b t).coeFn_toLp

/-- Distinct sawtooth primitives `u_s, u_t ∈ W^{1,∞}((a, b))` for `s, t ∈ (a, b)` are uniformly
separated by at least `1` in the `W^{1,∞}` norm. -/
theorem norm_sub_sawtoothW1pTop_ge_one {a b s t : ℝ}
    (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) (hne : s ≠ t) :
    1 ≤ ‖sawtoothW1pTop a b s - sawtoothW1pTop a b t‖ := by
  refine le_trans ?_ (W1p.norm_gradient_le (sawtoothW1pTop a b s - sawtoothW1pTop a b t))
  rw [W1p.gradient_sub, Lp.norm_def]
  have hpos : ∃ U : Set ℝ, MeasurableSet U ∧ U ⊆ Ioo a b ∧ 0 < volume U ∧
      ∀ x ∈ U, 1 ≤ ‖(Ioi s).indicator (1 : ℝ → ℝ) x - (Ioi t).indicator (1 : ℝ → ℝ) x‖ := by
    rcases lt_or_gt_of_ne hne with hst | hts
    · refine ⟨Ioo s t, measurableSet_Ioo, fun x hx ↦ ⟨hs.1.trans hx.1, hx.2.trans ht.2⟩,
        by simp [hst], fun x hx ↦ ?_⟩
      have hxs : x ∈ Ioi s := hx.1
      have hxt : x ∉ Ioi t := not_lt.mpr hx.2.le
      simp [hxs, hxt]
    · refine ⟨Ioo t s, measurableSet_Ioo, fun x hx ↦ ⟨ht.1.trans hx.1, hx.2.trans hs.2⟩,
        by simp [hts], fun x hx ↦ ?_⟩
      have hxt : x ∈ Ioi t := hx.1
      have hxs : x ∉ Ioi s := not_lt.mpr hx.2.le
      simp [hxs, hxt]
  obtain ⟨U, hUm, hUsub, hUvol, hUone⟩ := hpos
  have hle : (1 : ℝ≥0∞) ≤
      eLpNorm (W1p.gradient (sawtoothW1pTop a b s) - W1p.gradient (sawtoothW1pTop a b t)) ∞
        (volume.restrict (Ioo a b)) := by
    by_contra! hlt
    have hae_sub := Lp.coeFn_sub (W1p.gradient (sawtoothW1pTop a b s))
      (W1p.gradient (sawtoothW1pTop a b t))
    have h_ae_lt : ∀ᵐ x ∂volume.restrict (Ioo a b),
        ‖(Ioi s).indicator (1 : ℝ → ℝ) x - (Ioi t).indicator (1 : ℝ → ℝ) x‖ₑ < 1 := by
      have h_ess := eNorm_ae_le_eLpNormEssSup
        (⇑(W1p.gradient (sawtoothW1pTop a b s) - W1p.gradient (sawtoothW1pTop a b t)))
        (volume.restrict (Ioo a b))
      filter_upwards [h_ess, hae_sub, gradient_sawtoothW1pTop_ae a b s,
        gradient_sawtoothW1pTop_ae a b t] with x hx hsub h1 h2
      rw [← h1, ← h2, ← Pi.sub_apply, ← hsub]
      exact (hx.trans eLpNormEssSup_le_eLpNorm_top).trans_lt hlt
    have hU_restrict : 0 < (volume.restrict (Ioo a b)) U := by
      rwa [Measure.restrict_apply hUm, inter_eq_self_of_subset_left hUsub]
    have hU_ae : ∀ᵐ x ∂(volume.restrict (Ioo a b)).restrict U,
        ‖(Ioi s).indicator (1 : ℝ → ℝ) x - (Ioi t).indicator (1 : ℝ → ℝ) x‖ₑ < 1 ∧ x ∈ U :=
      (ae_restrict_of_ae h_ae_lt).and (ae_restrict_mem hUm)
    have hneBot : (ae ((volume.restrict (Ioo a b)).restrict U)).NeBot :=
      ae_restrict_neBot.mpr hU_restrict.ne'
    obtain ⟨x, hxlt, hxU⟩ := hU_ae.exists
    have hxge : (1 : ℝ≥0∞) ≤
        ‖(Ioi s).indicator (1 : ℝ → ℝ) x - (Ioi t).indicator (1 : ℝ → ℝ) x‖ₑ := by
      simpa [← ofReal_norm] using ENNReal.ofReal_le_ofReal (hUone x hxU)
    exact hxlt.not_ge hxge
  simpa using ENNReal.toReal_mono (Lp.eLpNorm_lt_top _).ne hle

end EndpointNonSeparable

end RieszAndEndpoint

end TauCeti
