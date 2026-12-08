/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.RectangleSpectrum
public import PaperLib.Analysis.Spectral.DirichletMaxMin.EllipsoidCounting

import PaperLib.Analysis.OperatorIdeal.HomogeneousFourier.WeylCounting
import PaperLib.Analysis.PDE.CubeNeumannSchrodinger.Compactness
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Courant Dirichlet–Neumann Cube Bracketing and Jordan Grid Volume Convergence

Courant's variational Dirichlet upper bound for pairwise disjoint open coordinate boxes, Courant's
Neumann-cosine variational lower bound for cube coverings of open domains, and Jordan-measurable
inner/outer cube-grid volume convergence on `EuclideanSpace ℝ (Fin d)`.

## Main declarations

* `TauCeti.PDE.scaledUnitOpenCube`, `TauCeti.PDE.pairwise_disjoint_scaledUnitOpenCube`:
  scaled integer-shifted open cubes $\prod_i (r k_i, r (k_i + 1))$ and their pairwise disjointness.
* `TauCeti.PDE.dirichletVariationalEigenvalue_le_of_disjoint_openBox`: Courant's disjoint-box
  Dirichlet variational upper bound.
* `TauCeti.PDE.le_dirichletVariationalEigenvalue_of_scaledUnitOpenCube_cover`: Courant's
  cube-covering Neumann-cosine variational lower bound.
* `TauCeti.PDE.finite_scaledUnitOpenCube_inter_nonempty`,
  `TauCeti.PDE.finite_scaledUnitOpenCube_le`, `TauCeti.PDE.innerCubeGrid`,
  `TauCeti.PDE.outerCubeGrid`, `TauCeti.PDE.volume_diff_biUnion_outerCubeGrid_eq_zero`,
  `TauCeti.PDE.tendsto_card_innerCubeGrid_mul_pow`,
  `TauCeti.PDE.tendsto_card_outerCubeGrid_mul_pow`: inner and outer cube grids for bounded
  Jordan-measurable open sets and convergence of their scaled volumes to $\mathrm{vol}(\Omega)$.
* `TauCeti.PDE.dirichletVariationalEigenvalue_two_scaledUnitOpenCube_bounds`: concrete higher-mode
  ($n = 2$) non-vacuity check combining both halves of Courant's bracketing on $(0, 1)$.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Bornology Filter Function _root_.MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Pointwise Real Topology

/-! ### Scaled Unit Cubes and Courant's Disjoint-Box Upper Bound -/

section DisjointBoxUpperBound

/-- The scaled and integer-shifted open cube $\prod_{i=1}^d (r k_i, r (k_i + 1))$ in
`EuclideanSpace ℝ (Fin d)`. -/
def scaledUnitOpenCube {d : ℕ} (r : ℝ) (k : Fin d → ℤ) : Opens (EuclideanSpace ℝ (Fin d)) :=
  openBox (fun i ↦ r * (k i : ℝ)) (fun i ↦ r * ((k i : ℝ) + 1))

/-- Definitional expansion of `TauCeti.PDE.scaledUnitOpenCube`. -/
theorem scaledUnitOpenCube_def {d : ℕ} (r : ℝ) (k : Fin d → ℤ) :
    scaledUnitOpenCube r k = openBox (fun i ↦ r * (k i : ℝ)) (fun i ↦ r * ((k i : ℝ) + 1)) := by
  rw [scaledUnitOpenCube]

@[simp, grind =]
theorem mem_scaledUnitOpenCube_iff {d : ℕ} {r : ℝ} {k : Fin d → ℤ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ scaledUnitOpenCube r k ↔ ∀ i, r * (k i : ℝ) < x i ∧ x i < r * ((k i : ℝ) + 1) := by
  rw [scaledUnitOpenCube_def, mem_openBox_iff]

/-- Distinct integer-shifted scaled open cubes $\prod_i (r k_i, r (k_i + 1))$ ($r > 0$) are
pairwise disjoint. -/
theorem pairwise_disjoint_scaledUnitOpenCube {d : ℕ} {r : ℝ} (hr : 0 < r) :
    Pairwise (Disjoint on fun k : Fin d → ℤ ↦
      (scaledUnitOpenCube r k : Set (EuclideanSpace ℝ (Fin d)))) := fun k₁ k₂ hne ↦ by
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂; apply hne; ext i
  have h₁ := mem_scaledUnitOpenCube_iff.mp hx₁ i
  have h₂ := mem_scaledUnitOpenCube_iff.mp hx₂ i
  have hi1 : k₁ i < k₂ i + 1 := by exact_mod_cast (mul_lt_mul_iff_right₀ hr).mp (h₁.1.trans h₂.2)
  have hi2 : k₂ i < k₁ i + 1 := by exact_mod_cast (mul_lt_mul_iff_right₀ hr).mp (h₂.1.trans h₁.2)
  omega

private lemma finite_boxEigenFreqSet {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) (lam : ℝ) :
    {m : Fin d → ℕ |
      (∀ i, 0 < m i) ∧ ∑ i : Fin d, ((m i : ℝ) * Real.pi / (b i - a i)) ^ 2 ≤ lam}.Finite := by
  let B : Fin d → ℕ := fun i ↦ ⌊Real.sqrt (max lam 0) * (b i - a i) / Real.pi⌋₊
  refine (Set.Finite.pi fun i ↦ Set.finite_Iic (B i)).subset fun m hm i _ ↦ ?_
  have hterm : ((m i : ℝ) * Real.pi / (b i - a i)) ^ 2 ≤ max lam 0 :=
    (Finset.single_le_sum (f := fun j : Fin d ↦ ((m j : ℝ) * Real.pi / (b j - a j)) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans (hm.2.trans (le_max_left _ _))
  exact Nat.le_floor ((le_div_iff₀ Real.pi_pos).mpr
    ((div_le_iff₀ (sub_pos.mpr (hab i))).mp (Real.le_sqrt_of_sq_le hterm)))

private lemma exists_orthonormal_boxSine_w1p0 {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    (m : Fin d → ℕ) :
    ∃ u : W1p0 volume (openBox a b) 2,
      (W1p.value (u : W1p volume (openBox a b) 2)
        =ᵐ[volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin d)))]
          normalizedBoxSineMode a b m) ∧
      ∀ v : W1p0 volume (openBox a b) 2,
        dirichletBilin u v =
          (∑ i : Fin d, ((m i : ℝ) * Real.pi / (b i - a i)) ^ 2) * dirichletL2Inner u v := by
  have hmode :
      ∃ u : W1p0 volume (openBox a b) 2,
        W1p.value (u : W1p volume (openBox a b) 2)
          =ᵐ[volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin d)))]
            boxSineMode a b m ∧
        ∀ v : W1p0 volume (openBox a b) 2,
          energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p volume (openBox a b) 2)
              (v : W1p volume (openBox a b) 2) =
            (∑ i : Fin d, ((m i : ℝ) * Real.pi / (b i - a i)) ^ 2) *
              ⟪W1p.value (u : W1p volume (openBox a b) 2),
                W1p.value (v : W1p volume (openBox a b) 2)⟫_ℝ :=
    exists_value_ae_eq_boxSineMode_and_energyFormH1_eq (mu := volume) hab m
  obtain ⟨u₀, hu₀_ae, hu₀_eq⟩ := hmode
  let c : ℝ := ∏ i : Fin d, Real.sqrt (2 / (b i - a i))
  refine ⟨c • u₀, ?_, fun v ↦ ?_⟩
  · filter_upwards [W1p.value_smul_ae c (u₀ : W1p volume (openBox a b) 2), hu₀_ae] with x hx1 hx2
    rw [SetLike.val_smul, hx1, Pi.smul_apply, smul_eq_mul, hx2, normalizedBoxSineMode_apply]
  · rw [dirichletBilin_smul_left, dirichletBilin_eq_energyFormH1, hu₀_eq v,
      dirichletL2Inner_smul_left, dirichletL2Inner_def]; ring

private lemma dirichletL2NormSq_add_eq {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (u v : W1p0 volume Omega 2) :
    dirichletL2NormSq (u + v) =
      dirichletL2NormSq u + 2 * dirichletL2Inner u v + dirichletL2NormSq v := by
  rw [← dirichletL2Inner_self, dirichletL2Inner_add_left, dirichletL2Inner_add_right,
    dirichletL2Inner_add_right, dirichletL2Inner_self, dirichletL2Inner_self,
    dirichletL2Inner_comm v u]
  ring

private lemma dirichletEnergy_add_eq {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (u v : W1p0 volume Omega 2) :
    dirichletEnergy (u + v) =
      dirichletEnergy u + 2 * dirichletBilin u v + dirichletEnergy v := by
  rw [← dirichletBilin_self, dirichletBilin_add_left, dirichletBilin_add_right,
    dirichletBilin_add_right, dirichletBilin_self, dirichletBilin_self,
    dirichletBilin_comm v u]
  ring

private lemma dirichletL2NormSq_extendByZeroL_eq {d : ℕ}
    {Omega U : Opens (EuclideanSpace ℝ (Fin d))} (hsub : U ≤ Omega) (u : W1p0 volume U 2) :
    dirichletL2NormSq (W1p0.extendByZeroL hsub u) = dirichletL2NormSq u := by
  rw [dirichletL2NormSq_def, dirichletL2NormSq_def,
    W1p0.norm_value_extendByZeroL (mu := volume) (p := 2) hsub u]

private lemma dirichletL2Inner_extendByZeroL {d : ℕ}
    {Omega U : Opens (EuclideanSpace ℝ (Fin d))} (hsub : U ≤ Omega)
    (u v : W1p0 volume U 2) :
    dirichletL2Inner (W1p0.extendByZeroL hsub u) (W1p0.extendByZeroL hsub v) =
      dirichletL2Inner u v := by
  let eu : W1p0 volume Omega 2 := W1p0.extendByZeroL hsub u
  let ev : W1p0 volume Omega 2 := W1p0.extendByZeroL hsub v
  have h1 : dirichletL2NormSq (eu + ev) = dirichletL2NormSq (u + v) := by
    have hmap : eu + ev = W1p0.extendByZeroL hsub (u + v) := (map_add _ u v).symm
    rw [hmap, dirichletL2NormSq_extendByZeroL_eq]
  have h2 : dirichletL2NormSq eu = dirichletL2NormSq u := dirichletL2NormSq_extendByZeroL_eq hsub u
  have h3 : dirichletL2NormSq ev = dirichletL2NormSq v := dirichletL2NormSq_extendByZeroL_eq hsub v
  linarith [dirichletL2NormSq_add_eq u v, dirichletL2NormSq_add_eq eu ev]

private lemma dirichletBilin_extendByZeroL {d : ℕ}
    {Omega U : Opens (EuclideanSpace ℝ (Fin d))} (hsub : U ≤ Omega)
    (u v : W1p0 volume U 2) :
    dirichletBilin (W1p0.extendByZeroL hsub u) (W1p0.extendByZeroL hsub v) =
      dirichletBilin u v := by
  rw [dirichletBilin_eq_energyFormH1, energyFormH1_extendByZeroL, ← dirichletBilin_eq_energyFormH1]

private lemma dirichletL2Inner_extendByZeroL_disjoint {d : ℕ}
    {Omega U₁ U₂ : Opens (EuclideanSpace ℝ (Fin d))}
    (hsub₁ : U₁ ≤ Omega) (hsub₂ : U₂ ≤ Omega)
    (hdisj : Disjoint (U₁ : Set (EuclideanSpace ℝ (Fin d))) (U₂ : Set (EuclideanSpace ℝ (Fin d))))
    (u₁ : W1p0 volume U₁ 2) (u₂ : W1p0 volume U₂ 2) :
    dirichletL2Inner (W1p0.extendByZeroL hsub₁ u₁) (W1p0.extendByZeroL hsub₂ u₂) = 0 := by
  rw [dirichletL2Inner_eq_setIntegral, W1p0.value_extendByZeroL, W1p0.value_extendByZeroL]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [coeFn_extendByZeroLpₗᵢ ℝ U₁.isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr hsub₁) (W1p.value (u₁ : W1p volume U₁ 2)),
    coeFn_extendByZeroLpₗᵢ ℝ U₂.isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr hsub₂) (W1p.value (u₂ : W1p volume U₂ 2))] with x hx1 hx2
  rw [hx1, hx2, Pi.zero_apply]
  by_cases hxU₁ : x ∈ (U₁ : Set (EuclideanSpace ℝ (Fin d)))
  · rw [Set.indicator_of_notMem (Set.disjoint_left.mp hdisj hxU₁), mul_zero]
  · rw [Set.indicator_of_notMem hxU₁, zero_mul]

private lemma dirichletBilin_extendByZeroL_disjoint {d : ℕ}
    {Omega U₁ U₂ : Opens (EuclideanSpace ℝ (Fin d))}
    (hsub₁ : U₁ ≤ Omega) (hsub₂ : U₂ ≤ Omega)
    (hdisj : Disjoint (U₁ : Set (EuclideanSpace ℝ (Fin d))) (U₂ : Set (EuclideanSpace ℝ (Fin d))))
    (u₁ : W1p0 volume U₁ 2) (u₂ : W1p0 volume U₂ 2) :
    dirichletBilin (W1p0.extendByZeroL hsub₁ u₁) (W1p0.extendByZeroL hsub₂ u₂) = 0 := by
  rw [dirichletBilin_eq_setIntegral, W1p0.gradient_extendByZeroL, W1p0.gradient_extendByZeroL]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [coeFn_extendByZeroLpₗᵢ ℝ U₁.isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr hsub₁) (W1p.gradient (u₁ : W1p volume U₁ 2)),
    coeFn_extendByZeroLpₗᵢ ℝ U₂.isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr hsub₂) (W1p.gradient (u₂ : W1p volume U₂ 2))] with x hx1 hx2
  rw [hx1, hx2, Pi.zero_apply]
  by_cases hxU₁ : x ∈ (U₁ : Set (EuclideanSpace ℝ (Fin d)))
  · rw [Set.indicator_of_notMem (Set.disjoint_left.mp hdisj hxU₁), inner_zero_right]
  · rw [Set.indicator_of_notMem hxU₁, inner_zero_left]

private lemma dirichletL2Inner_boxMode_eq_ite {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    {m₁ m₂ : Fin d → ℕ} (hm₁ : ∀ i, 0 < m₁ i) (hm₂ : ∀ i, 0 < m₂ i)
    {u₁ u₂ : W1p0 volume (openBox a b) 2}
    (h₁ : W1p.value (u₁ : W1p volume (openBox a b) 2)
      =ᵐ[volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin d)))]
        normalizedBoxSineMode a b m₁)
    (h₂ : W1p.value (u₂ : W1p volume (openBox a b) 2)
      =ᵐ[volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin d)))]
        normalizedBoxSineMode a b m₂) :
    dirichletL2Inner u₁ u₂ = if m₁ = m₂ then 1 else 0 := by
  rw [dirichletL2Inner_eq_setIntegral]
  have hcongr : ∫ x in (openBox a b : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value (u₁ : W1p volume (openBox a b) 2) x *
        W1p.value (u₂ : W1p volume (openBox a b) 2) x =
      ∫ x in (openBox a b : Set (EuclideanSpace ℝ (Fin d))),
        normalizedBoxSineMode a b m₁ x * normalizedBoxSineMode a b m₂ x :=
    integral_congr_ae (by filter_upwards [h₁, h₂] with x hx1 hx2; rw [hx1, hx2])
  rw [hcongr]
  by_cases hm : m₁ = m₂
  · subst hm; rw [ite_eq_left rfl]; simp_rw [← sq]
    exact setIntegral_sq_normalizedBoxSineMode hab hm₁
  · rw [ite_eq_right hm]
    exact setIntegral_normalizedBoxSineMode_mul_eq_zero hab hm₁ hm₂ hm

private lemma quadratic_sum_smul_eq {V : Type*} [AddCommGroup V] [Module ℝ V] {N : ℕ}
    {Φ : Fin N → V} {Q : V → ℝ} {B : V → V → ℝ} {d : Fin N → ℝ}
    (hQ0 : Q 0 = 0)
    (hQadd : ∀ u v, Q (u + v) = Q u + 2 * B u v + Q v)
    (hQsmul : ∀ (a : ℝ) u, Q (a • u) = a ^ 2 * B u u)
    (hB0 : ∀ u, B u 0 = 0)
    (hBadd : ∀ u v w, B u (v + w) = B u v + B u w)
    (hBsmul_l : ∀ (a : ℝ) u v, B (a • u) v = a * B u v)
    (hBsmul_r : ∀ (a : ℝ) u v, B u (a • v) = a * B u v)
    (hBdiag : ∀ r s, B (Φ r) (Φ s) = if r = s then d r else 0)
    (c : Fin N → ℝ) (s : Finset (Fin N)) :
    Q (∑ r ∈ s, c r • Φ r) = ∑ r ∈ s, c r ^ 2 * d r := by
  induction s using Finset.induction_on with
  | empty => simp [hQ0]
  | @insert a s ha ih =>
    have hrec : ∀ t : Finset (Fin N), a ∉ t → B (Φ a) (∑ r ∈ t, c r • Φ r) = 0 := fun t hat ↦ by
      induction t using Finset.induction_on with
      | empty => simp [hB0]
      | @insert b t hb iht =>
        have hab_ne : a ≠ b := fun h ↦ hat (h ▸ Finset.mem_insert_self b t)
        rw [Finset.sum_insert hb, hBadd, hBsmul_r, hBdiag a b, ite_eq_right hab_ne, mul_zero,
          zero_add, iht (fun h ↦ hat (Finset.mem_insert_of_mem h))]
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hQadd, ih, hQsmul, hBdiag a a, ite_eq_left rfl,
      hBsmul_l, hrec s ha, mul_zero]; ring

private lemma rayleigh_le_of_orthonormal_eigenmode {d N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))} {Φ : Fin N → W1p0 volume Omega 2}
    {μ : Fin N → ℝ} {M : ℝ}
    (hL2 : ∀ r s, dirichletL2Inner (Φ r) (Φ s) = if r = s then 1 else 0)
    (hBilin : ∀ r s, dirichletBilin (Φ r) (Φ s) = if r = s then μ r else 0)
    (hμ : ∀ r, μ r ≤ M)
    {u : W1p0 volume Omega 2} (huL : u ∈ Submodule.span ℝ (Set.range Φ)) (hu0 : u ≠ 0) :
    dirichletRayleighQuotient u ≤ M := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 huL
  have hL2_0 : dirichletL2NormSq (0 : W1p0 volume Omega 2) = 0 := by
    rw [dirichletL2NormSq_def, Submodule.coe_zero, ← W1p.valueL_apply, map_zero, norm_zero,
      zero_pow two_ne_zero]
  have hEn_0 : dirichletEnergy (0 : W1p0 volume Omega 2) = 0 := by
    rw [dirichletEnergy_def, Submodule.coe_zero, ← W1p.gradientL_apply, map_zero, norm_zero,
      zero_pow two_ne_zero]
  have hBiL2_0 : ∀ v : W1p0 volume Omega 2, dirichletL2Inner v 0 = 0 := fun v ↦ by
    have := dirichletL2Inner_smul_right (0 : ℝ) v 0; simpa using this
  have hBiEn_0 : ∀ v : W1p0 volume Omega 2, dirichletBilin v 0 = 0 := fun v ↦ by
    have := dirichletBilin_smul_right (0 : ℝ) v 0; simpa using this
  have hsum_L2 := quadratic_sum_smul_eq (Φ := Φ) (d := fun _ ↦ (1 : ℝ)) hL2_0
    dirichletL2NormSq_add_eq (fun a v ↦ by rw [dirichletL2NormSq_smul, dirichletL2Inner_self])
    hBiL2_0 dirichletL2Inner_add_right dirichletL2Inner_smul_left dirichletL2Inner_smul_right
    hL2 c Finset.univ
  have hsum_En := quadratic_sum_smul_eq (Φ := Φ) (d := μ) hEn_0
    dirichletEnergy_add_eq (fun a v ↦ by rw [dirichletEnergy_smul, dirichletBilin_self])
    hBiEn_0 dirichletBilin_add_right dirichletBilin_smul_left dirichletBilin_smul_right
    hBilin c Finset.univ
  rw [dirichletRayleighQuotient_def, div_le_iff₀ (dirichletL2NormSq_pos_iff.2 hu0),
    hsum_En, hsum_L2, Finset.mul_sum]
  exact Finset.sum_le_sum fun r _ ↦ by nlinarith [sq_nonneg (c r), hμ r]

private lemma boxPair_orthonormal_and_bilin {d : ℕ} {ι : Type*} [DecidableEq ι]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))} {a b : ι → Fin d → ℝ}
    {j₁ j₂ : ι} (hab₁ : ∀ i, a j₁ i < b j₁ i) (hab₂ : ∀ i, a j₂ i < b j₂ i)
    (hsub₁ : openBox (a j₁) (b j₁) ≤ Omega) (hsub₂ : openBox (a j₂) (b j₂) ≤ Omega)
    (hdisj : j₁ ≠ j₂ →
      Disjoint (openBox (a j₁) (b j₁) : Set (EuclideanSpace ℝ (Fin d)))
        (openBox (a j₂) (b j₂) : Set (EuclideanSpace ℝ (Fin d))))
    {m₁ m₂ : Fin d → ℕ} (hm₁ : ∀ i, 0 < m₁ i) (hm₂ : ∀ i, 0 < m₂ i)
    {u₁ : W1p0 volume (openBox (a j₁) (b j₁)) 2}
    {u₂ : W1p0 volume (openBox (a j₂) (b j₂)) 2}
    (hu₁_val : W1p.value (u₁ : W1p volume (openBox (a j₁) (b j₁)) 2)
      =ᵐ[volume.restrict (openBox (a j₁) (b j₁) : Set (EuclideanSpace ℝ (Fin d)))]
        normalizedBoxSineMode (a j₁) (b j₁) m₁)
    (hu₁_eq : ∀ v, dirichletBilin u₁ v =
      (∑ i : Fin d, ((m₁ i : ℝ) * Real.pi / (b j₁ i - a j₁ i)) ^ 2) * dirichletL2Inner u₁ v)
    (hu₂_val : W1p.value (u₂ : W1p volume (openBox (a j₂) (b j₂)) 2)
      =ᵐ[volume.restrict (openBox (a j₂) (b j₂) : Set (EuclideanSpace ℝ (Fin d)))]
        normalizedBoxSineMode (a j₂) (b j₂) m₂) :
    dirichletL2Inner (W1p0.extendByZeroL hsub₁ u₁) (W1p0.extendByZeroL hsub₂ u₂) =
        (if j₁ = j₂ ∧ m₁ = m₂ then 1 else 0) ∧
      dirichletBilin (W1p0.extendByZeroL hsub₁ u₁) (W1p0.extendByZeroL hsub₂ u₂) =
        if j₁ = j₂ ∧ m₁ = m₂ then
          ∑ i : Fin d, ((m₁ i : ℝ) * Real.pi / (b j₁ i - a j₁ i)) ^ 2
        else 0 := by
  by_cases hj : j₁ = j₂
  · subst hj
    have hL2 := (dirichletL2Inner_extendByZeroL hsub₁ u₁ u₂).trans
      (dirichletL2Inner_boxMode_eq_ite hab₁ hm₁ hm₂ hu₁_val hu₂_val)
    have hBi : dirichletBilin (W1p0.extendByZeroL hsub₁ u₁) (W1p0.extendByZeroL hsub₂ u₂) =
        if m₁ = m₂ then ∑ i : Fin d, ((m₁ i : ℝ) * Real.pi / (b j₁ i - a j₁ i)) ^ 2 else 0 := by
      rw [dirichletBilin_extendByZeroL hsub₁ u₁ u₂, hu₁_eq u₂,
        dirichletL2Inner_boxMode_eq_ite hab₁ hm₁ hm₂ hu₁_val hu₂_val]
      by_cases hm : m₁ = m₂ <;> simp [hm]
    refine ⟨hL2.trans (if_congr (by simp) rfl rfl), hBi.trans (if_congr (by simp) rfl rfl)⟩
  · have hfalse : ¬(j₁ = j₂ ∧ m₁ = m₂) := fun h ↦ hj h.1
    refine ⟨?_, ?_⟩
    · rw [ite_eq_right hfalse]
      exact dirichletL2Inner_extendByZeroL_disjoint hsub₁ hsub₂ (hdisj hj) u₁ u₂
    · rw [ite_eq_right hfalse]
      exact dirichletBilin_extendByZeroL_disjoint hsub₁ hsub₂ (hdisj hj) u₁ u₂

/-- **Courant's disjoint-box Dirichlet variational upper bound**: if $\{Q_j\}_{j \in J}$ is a
pairwise disjoint finite family of nonempty open coordinate boxes $Q_j = \prod_i (a_{j,i}, b_{j,i})$
contained in $\Omega$, and $N_j(\lambda)$ counts the box sine modes on $Q_j$ with eigenvalue at most
$\lambda$, then $\lambda_{\sum_{j \in J} N_j(\lambda)}(\Omega) \le \lambda$ whenever
$\sum_{j \in J} N_j(\lambda) \ge 1$. -/
theorem dirichletVariationalEigenvalue_le_of_disjoint_openBox {d : ℕ} {ι : Type*}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))} {J : Finset ι} {a b : ι → Fin d → ℝ}
    (hab : ∀ j ∈ J, ∀ i, a j i < b j i)
    (hsub : ∀ j ∈ J, openBox (a j) (b j) ≤ Omega)
    (hdisj : (J : Set ι).PairwiseDisjoint
      (fun j ↦ (openBox (a j) (b j) : Set (EuclideanSpace ℝ (Fin d)))))
    {lam : ℝ}
    (hpos : 1 ≤ ∑ j ∈ J,
      {m : Fin d → ℕ |
        (∀ i, 0 < m i) ∧ ∑ i : Fin d, ((m i : ℝ) * Real.pi / (b j i - a j i)) ^ 2 ≤ lam}.ncard) :
    dirichletVariationalEigenvalue Omega
      (∑ j ∈ J,
        {m : Fin d → ℕ |
          (∀ i, 0 < m i) ∧
            ∑ i : Fin d, ((m i : ℝ) * Real.pi / (b j i - a j i)) ^ 2 ≤ lam}.ncard) ≤ lam := by
  classical
  let S : ι → Set (Fin d → ℕ) := fun j ↦
    {m | (∀ i, 0 < m i) ∧ ∑ i : Fin d, ((m i : ℝ) * Real.pi / (b j i - a j i)) ^ 2 ≤ lam}
  have hfin : ∀ j : J, (S j.1).Finite := fun j ↦ finite_boxEigenFreqSet (hab j.1 j.2) lam
  let Idx := Σ j : J, (hfin j).toFinset
  set Ntot := ∑ j ∈ J, (S j).ncard
  have hcard : Fintype.card Idx = Ntot := by
    rw [Fintype.card_sigma]; simp only [Fintype.card_coe, ← Set.ncard_eq_toFinset_card]
    exact Finset.sum_coe_sort J (fun j ↦ (S j).ncard)
  let eIdx : Fin Ntot ≃ Idx := (Fintype.equivFinOfCardEq hcard).symm
  let mode (p : Idx) : W1p0 volume (openBox (a p.1.1) (b p.1.1)) 2 :=
    (exists_orthonormal_boxSine_w1p0 (hab p.1.1 p.1.2) p.2.1).choose
  have hspec (p : Idx) := (exists_orthonormal_boxSine_w1p0 (hab p.1.1 p.1.2) p.2.1).choose_spec
  let Φ : Fin Ntot → W1p0 volume Omega 2 := fun r ↦
    W1p0.extendByZeroL (hsub (eIdx r).1.1 (eIdx r).1.2) (mode (eIdx r))
  let μ : Fin Ntot → ℝ := fun r ↦
    ∑ i : Fin d, (((eIdx r).2.1 i : ℝ) * Real.pi / (b (eIdx r).1.1 i - a (eIdx r).1.1 i)) ^ 2
  have heq_iff (r s : Fin Ntot) :
      ((eIdx r).1.1 = (eIdx s).1.1 ∧ (eIdx r).2.1 = (eIdx s).2.1) ↔ r = s := by
    refine ⟨fun h ↦ eIdx.injective ?_, fun h ↦ by subst h; exact ⟨rfl, rfl⟩⟩
    have : ∀ (p q : Idx), p.1.1 = q.1.1 → p.2.1 = q.2.1 → p = q := by
      rintro ⟨j₁, m₁⟩ ⟨j₂, m₂⟩ hj hm
      have hj' : j₁ = j₂ := Subtype.ext hj
      subst hj'
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext hm))
    exact this (eIdx r) (eIdx s) h.1 h.2
  have hpair (r s : Fin Ntot) :=
    boxPair_orthonormal_and_bilin
      (hab (eIdx r).1.1 (eIdx r).1.2) (hab (eIdx s).1.1 (eIdx s).1.2)
      (hsub (eIdx r).1.1 (eIdx r).1.2) (hsub (eIdx s).1.1 (eIdx s).1.2)
      (hdisj (eIdx r).1.2 (eIdx s).1.2)
      (((Set.Finite.mem_toFinset (hfin (eIdx r).1)).mp (eIdx r).2.2).1)
      (((Set.Finite.mem_toFinset (hfin (eIdx s).1)).mp (eIdx s).2.2).1)
      (hspec (eIdx r)).1 (hspec (eIdx r)).2 (hspec (eIdx s)).1
  have hL2 (r s : Fin Ntot) : dirichletL2Inner (Φ r) (Φ s) = if r = s then 1 else 0 :=
    (hpair r s).1.trans (if_congr (heq_iff r s) rfl rfl)
  have hBilin (r s : Fin Ntot) : dirichletBilin (Φ r) (Φ s) = if r = s then μ r else 0 :=
    (hpair r s).2.trans (if_congr (heq_iff r s) rfl rfl)
  have hli : LinearIndependent ℝ Φ :=
    linearIndependent_of_almostOrthonormalL2 le_rfl (by simp) fun r s ↦ by simp [hL2]
  let Lsub : Submodule ℝ (W1p0 volume Omega 2) := Submodule.span ℝ (Set.range Φ)
  have : FiniteDimensional ℝ Lsub := FiniteDimensional.span_of_finite ℝ (Set.finite_range Φ)
  exact dirichletVariationalEigenvalue_le_of_finrank hpos
    (by rw [finrank_span_eq_card hli, Fintype.card_fin]) fun _ huL hu0 ↦
      rayleigh_le_of_orthonormal_eigenmode hL2 hBilin
        (fun r ↦ ((Set.Finite.mem_toFinset (hfin (eIdx r).1)).mp (eIdx r).2.2).2) huL hu0

end DisjointBoxUpperBound

/-! ### Courant's Cube-Covering Neumann-Cosine Variational Lower Bound -/

section CubeCoveringLowerBound

private lemma finite_nonnegCubeFreqSet {d : ℕ} {r : ℝ} (lam : ℝ) :
    {m : Fin d → ℕ | Real.pi ^ 2 * ∑ i : Fin d, (m i : ℝ) ^ 2 < lam * r ^ 2}.Finite := by
  let B : ℕ := ⌊Real.sqrt (max (lam * r ^ 2) 0) / Real.pi⌋₊
  refine (Set.Finite.pi fun _ : Fin d ↦ Set.finite_Iic B).subset fun m hm i _ ↦ ?_
  have h1 : (m i : ℝ) ^ 2 ≤ ∑ j : Fin d, (m j : ℝ) ^ 2 :=
    Finset.single_le_sum (f := fun j : Fin d ↦ (m j : ℝ) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hsq : (Real.pi * (m i : ℝ)) ^ 2 ≤ max (lam * r ^ 2) 0 := by
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left h1 (sq_nonneg Real.pi)).trans
      ((mem_ofPred_eq.mp hm).le.trans (le_max_left _ _))
  have hle : Real.pi * (m i : ℝ) ≤ Real.sqrt (max (lam * r ^ 2) 0) := Real.le_sqrt_of_sq_le hsq
  exact Nat.le_floor ((le_div_iff₀ Real.pi_pos).mpr (by linarith))

private lemma h1Cube_poincare_remainder {d : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (Fset : Finset (Fin d → ℕ))
    (hF : ∀ m : Fin d → ℕ, m ∉ Fset → c ≤ Real.pi ^ 2 * ∑ i : Fin d, (m i : ℝ) ^ 2)
    (v : H1Cube d) :
    c * ‖(W1p.value v : L2Cube d)‖ ^ 2 ≤
      ‖W1p.gradient v‖ ^ 2 +
        c * ∑ m ∈ Fset,
          ⟪(W1p.value v : L2Cube d), SpectralBarron.cosineHilbertBasis d m⟫_ℝ ^ 2 := by
  classical
  let e := SpectralBarron.cosineHilbertBasis d
  let vVal : L2Cube d := W1p.value v
  have hparseval : HasSum (fun m : Fin d → ℕ ↦ ⟪vVal, e m⟫_ℝ ^ 2) (‖vVal‖ ^ 2) := by
    have h := e.hasSum_inner_mul_inner vVal vVal
    rw [real_inner_self_eq_norm_sq] at h
    exact h.congr_fun fun m ↦ by rw [real_inner_comm (e m) vVal, sq]
  have hscaled : HasSum (fun m : Fin d → ℕ ↦ c * ⟪vVal, e m⟫_ℝ ^ 2) (c * ‖vVal‖ ^ 2) :=
    hparseval.mul_left c
  change c * ‖vVal‖ ^ 2 ≤ ‖W1p.gradient v‖ ^ 2 + c * ∑ m ∈ Fset, ⟪vVal, e m⟫_ℝ ^ 2
  rw [← hscaled.tsum_eq]
  refine hscaled.summable.tsum_le_of_sum_le fun F ↦ ?_
  rw [← Finset.sum_inter_add_sum_sdiff F Fset]
  have h1 : ∑ m ∈ F ∩ Fset, c * ⟪vVal, e m⟫_ℝ ^ 2 ≤ c * ∑ m ∈ Fset, ⟪vVal, e m⟫_ℝ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      fun _ _ _ ↦ mul_nonneg hc (sq_nonneg _)
  have h2 : ∑ m ∈ F \ Fset, c * ⟪vVal, e m⟫_ℝ ^ 2 ≤ ‖W1p.gradient v‖ ^ 2 :=
    (Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_right
      (hF m (Finset.mem_sdiff.mp hm).2) (sq_nonneg _)).trans
      (sum_freq_sq_mul_inner_cosineHilbertBasis_sq_le v (F \ Fset))
  linarith

private lemma setIntegral_scaledUnitOpenCube_eq {d : ℕ} {r : ℝ} (hr : 0 < r)
    (k : Fin d → ℤ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ x in (scaledUnitOpenCube r k : Set (EuclideanSpace ℝ (Fin d))), f x =
      r ^ d * ∫ y in SpectralBarron.unitOpenCube d, f (r • y + r • intLatticePoint k) := by
  let a : EuclideanSpace ℝ (Fin d) := r • intLatticePoint k
  have hpre : (· + a) ⁻¹' (scaledUnitOpenCube r k : Set (EuclideanSpace ℝ (Fin d))) =
      r • SpectralBarron.unitOpenCube d := by
    ext z
    simp only [mem_preimage, SetLike.mem_coe, mem_scaledUnitOpenCube_iff,
      mem_smul_set_iff_inv_smul_mem₀ hr.ne', SpectralBarron.mem_unitOpenCube_iff,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, intLatticePoint_apply, a, mem_Ioo]
    refine forall_congr' fun i ↦ ⟨fun ⟨h1, h2⟩ ↦
      ⟨mul_pos (inv_pos.mpr hr) (by linarith), (inv_mul_lt_iff₀ hr).mpr (by linarith)⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith [(mul_pos_iff_of_pos_left (inv_pos.mpr hr)).mp h1],
        by linarith [(inv_mul_lt_iff₀ hr).mp h2]⟩⟩
  have h1 : ∫ x in (scaledUnitOpenCube r k : Set (EuclideanSpace ℝ (Fin d))), f x =
      ∫ z in r • SpectralBarron.unitOpenCube d, f (z + a) := by
    rw [← hpre]
    exact ((measurePreserving_add_right volume a).setIntegral_preimage_emb
      (Homeomorph.addRight a).measurableEmbedding f _).symm
  have h2 := Measure.setIntegral_comp_smul_of_pos (μ := volume) (fun z ↦ f (z + a))
    (SpectralBarron.unitOpenCube d) hr
  rw [finrank_euclideanSpace_fin, smul_eq_mul] at h2
  rw [h1, h2, ← mul_assoc, mul_inv_cancel₀ (pow_pos hr d).ne', one_mul]

private lemma testFunction_cube_poincare_remainder {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))} {r lam : ℝ} (hr : 0 < r) (hlam : 0 < lam)
    (Fset : Finset (Fin d → ℕ))
    (hF : ∀ m : Fin d → ℕ, m ∉ Fset → lam * r ^ 2 ≤ Real.pi ^ 2 * ∑ i : Fin d, (m i : ℝ) ^ 2)
    (k : Fin d → ℤ) (φ : 𝓓(Omega, ℝ)) :
    lam * ∫ x in (scaledUnitOpenCube r k : Set (EuclideanSpace ℝ (Fin d))), (φ x) ^ 2 ≤
      (∫ x in (scaledUnitOpenCube r k : Set (EuclideanSpace ℝ (Fin d))),
          ‖∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2) +
        lam * (r ^ d)⁻¹ *
          ∑ m ∈ Fset,
            (∫ x in (scaledUnitOpenCube r k : Set (EuclideanSpace ℝ (Fin d))),
              φ x * SpectralBarron.normCosineMode m (r⁻¹ • x - intLatticePoint k)) ^ 2 := by
  let a : EuclideanSpace ℝ (Fin d) := r • intLatticePoint k
  let Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ r • y + a
  let g : EuclideanSpace ℝ (Fin d) → ℝ := (φ : EuclideanSpace ℝ (Fin d) → ℝ) ∘ Φ
  have hΦ_smooth : ContDiff ℝ (⊤ : ℕ∞) Φ := (contDiff_id.const_smul r).add contDiff_const
  have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g := φ.contDiff.comp hΦ_smooth
  have hgrad_g : ∀ y : EuclideanSpace ℝ (Fin d),
      ∇ g y = r • ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (Φ y) := fun y ↦ by
    have hfdΦ : HasFDerivAt Φ (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) y :=
      HasFDerivAt.add_const a ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul r)
    have hfdg : HasFDerivAt g
        ((fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (Φ y)).comp
          (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) y :=
      (φ.contDiff.differentiable (by simp) (Φ y)).hasFDerivAt.comp y hfdΦ
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [inner_gradient_left, hfdg.fderiv, ContinuousLinearMap.comp_apply,
      smul_apply, ContinuousLinearMap.id_apply, map_smul, smul_eq_mul,
      real_inner_smul_left, inner_gradient_left]
  obtain ⟨v, hv_val, hv_grad⟩ :=
    W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
      (Omega := SpectralBarron.unitOpenCubeOpens d) (p := 2) isOpen_univ
      (hg_smooth.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffOn
      (SpectralBarron.isCompact_unitClosedCube d)
      (by rw [SpectralBarron.coe_unitOpenCubeOpens]
          exact SpectralBarron.unitOpenCube_subset_unitClosedCube d) (Set.subset_univ _)
  let vCube : H1Cube d := v
  let vVal : L2Cube d := W1p.value vCube
  have hineq := h1Cube_poincare_remainder (mul_nonneg hlam.le (sq_nonneg r)) Fset hF vCube
  have hval_sq : ‖vVal‖ ^ 2 = ∫ y in SpectralBarron.unitOpenCube d, (g y) ^ 2 := by
    have h1 := W1p.integral_value_sq_eq_norm_value_sq v
    have h2 : ∫ y in (SpectralBarron.unitOpenCubeOpens d : Set _), (W1p.value v y) ^ 2 =
        ∫ y in SpectralBarron.unitOpenCube d, (g y) ^ 2 :=
      integral_congr_ae (hv_val.mono fun _ hy ↦ congrArg (· ^ 2) hy)
    exact h1.symm.trans h2
  have hgrad_sq : ‖W1p.gradient vCube‖ ^ 2 =
      r ^ 2 * ∫ y in SpectralBarron.unitOpenCube d,
        ‖∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (Φ y)‖ ^ 2 := by
    have h1 := W1p.integral_norm_gradient_sq_eq_norm_gradient_sq v
    have h2 : ∫ y in (SpectralBarron.unitOpenCubeOpens d : Set _), ‖W1p.gradient v y‖ ^ 2 =
        r ^ 2 * ∫ y in SpectralBarron.unitOpenCube d,
          ‖∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (Φ y)‖ ^ 2 := by
      rw [← integral_const_mul]
      exact integral_congr_ae (hv_grad.mono fun y hy ↦ by
        dsimp only; rw [hy, hgrad_g y, norm_smul, Real.norm_of_nonneg hr.le, mul_pow])
    exact h1.symm.trans h2
  have hinner_m : ∀ m : Fin d → ℕ,
      ⟪vVal, SpectralBarron.cosineHilbertBasis d m⟫_ℝ =
        (r ^ d)⁻¹ * ∫ x in (scaledUnitOpenCube r k : Set (EuclideanSpace ℝ (Fin d))),
          φ x * SpectralBarron.normCosineMode m (r⁻¹ • x - intLatticePoint k) := fun m ↦ by
    rw [L2.inner_def]
    have hv_val' : ⇑vVal =ᵐ[volume.restrict (SpectralBarron.unitOpenCube d)] g := by
      simpa only [vVal, vCube, SpectralBarron.coe_unitOpenCubeOpens] using hv_val
    have hcongr : ∫ y in SpectralBarron.unitOpenCube d,
        ⟪vVal y, SpectralBarron.cosineHilbertBasis d m y⟫_ℝ =
        ∫ y in SpectralBarron.unitOpenCube d, g y * SpectralBarron.normCosineMode m y := by
      refine integral_congr_ae ?_
      filter_upwards [hv_val', SpectralBarron.coeFn_cosineHilbertBasis m] with y hy1 hy2
      rw [RCLike.inner_apply, conj_trivial, hy1, hy2, mul_comm]
    rw [hcongr, setIntegral_scaledUnitOpenCube_eq hr k
      (fun x ↦ φ x * SpectralBarron.normCosineMode m (r⁻¹ • x - intLatticePoint k))]
    have hcomp : ∀ y : EuclideanSpace ℝ (Fin d),
        r⁻¹ • ((r • y + a) : EuclideanSpace ℝ (Fin d)) - intLatticePoint k = y := fun y ↦ by
      dsimp only [a]
      rw [smul_add, inv_smul_smul₀ hr.ne', inv_smul_smul₀ hr.ne', add_sub_cancel_right]
    have hint_eq : ∫ y in SpectralBarron.unitOpenCube d,
        φ (r • y + r • intLatticePoint k) *
          SpectralBarron.normCosineMode m
            (r⁻¹ • (r • y + r • intLatticePoint k) - intLatticePoint k) =
        ∫ y in SpectralBarron.unitOpenCube d, g y * SpectralBarron.normCosineMode m y :=
      setIntegral_congr_fun (SpectralBarron.isOpen_unitOpenCube d).measurableSet fun y _ ↦ by
        dsimp only [g, Function.comp_apply, Φ, a]; rw [hcomp y]
    rw [hint_eq, ← mul_assoc, inv_mul_cancel₀ (pow_pos hr d).ne', one_mul]
  change (lam * r ^ 2) * ‖vVal‖ ^ 2 ≤
    ‖W1p.gradient vCube‖ ^ 2 +
      (lam * r ^ 2) * ∑ m ∈ Fset, ⟪vVal, SpectralBarron.cosineHilbertBasis d m⟫_ℝ ^ 2 at hineq
  rw [hval_sq, hgrad_sq] at hineq; simp_rw [hinner_m] at hineq
  have hmul := mul_le_mul_of_nonneg_left hineq (div_nonneg (pow_pos hr d).le (sq_pos_of_pos hr).le)
  have hr2 : r ^ 2 ≠ 0 := (sq_pos_of_pos hr).ne'
  have hrd : r ^ d ≠ 0 := (pow_pos hr d).ne'
  have hlhs : (r ^ d / r ^ 2) * (lam * r ^ 2 * ∫ y in SpectralBarron.unitOpenCube d, (g y) ^ 2) =
      lam * ∫ x in (scaledUnitOpenCube r k : Set (EuclideanSpace ℝ (Fin d))), (φ x) ^ 2 := by
    rw [setIntegral_scaledUnitOpenCube_eq hr k (fun x ↦ (φ x) ^ 2)]
    dsimp only [g, Function.comp_apply, Φ, a]; field_simp [hr2]
  have hrhs1 : (r ^ d / r ^ 2) *
      (r ^ 2 * ∫ y in SpectralBarron.unitOpenCube d,
        ‖∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (Φ y)‖ ^ 2) =
      ∫ x in (scaledUnitOpenCube r k : Set (EuclideanSpace ℝ (Fin d))),
        ‖∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2 := by
    rw [setIntegral_scaledUnitOpenCube_eq hr k
      (fun x ↦ ‖∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2)]
    dsimp only [Φ, a]; field_simp [hr2]
  have hrhs2 : (r ^ d / r ^ 2) *
      (lam * r ^ 2 * ∑ m ∈ Fset,
        ((r ^ d)⁻¹ * ∫ x in (scaledUnitOpenCube r k : Set (EuclideanSpace ℝ (Fin d))),
          φ x * SpectralBarron.normCosineMode m (r⁻¹ • x - intLatticePoint k)) ^ 2) =
      lam * (r ^ d)⁻¹ * ∑ m ∈ Fset,
        (∫ x in (scaledUnitOpenCube r k : Set (EuclideanSpace ℝ (Fin d))),
          φ x * SpectralBarron.normCosineMode m (r⁻¹ • x - intLatticePoint k)) ^ 2 := by
    simp_rw [mul_pow, ← Finset.mul_sum]; field_simp [hr2, hrd]
  rw [hlhs, mul_add, hrhs1, hrhs2] at hmul; exact hmul

private lemma gradient_testFunction_eq_zero_of_notMem_tsupport {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))} (φ : 𝓓(Omega, ℝ))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ)) :
    ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by
  exact (notMem_tsupport_iff_eventuallyEq.mp hx).gradient_eq.trans (gradient_fun_const x 0)

private lemma bddAbove_maxMinSet_of_nonempty {d : ℕ} [NeZero d]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty) (n : ℕ) :
    BddAbove {m : ℝ | ∃ (F : W1p0 volume Omega 2 →ₗ[ℝ] (Fin (n - 1) → ℝ)),
      (LinearMap.ker F : Set (W1p0 volume Omega 2)).Nontrivial ∧
      subspaceRayleighInf (LinearMap.ker F) = m} := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp Omega.isOpen x₀ hx₀
  let δ : ℝ := ε / (2 * (d : ℝ) + 2)
  have hδ : 0 < δ := by positivity
  let a : Fin d → ℝ := fun i ↦ x₀ i - δ
  let b : Fin d → ℝ := fun i ↦ x₀ i + δ
  have hab : ∀ i, a i < b i := fun i ↦ by dsimp only [a, b]; linarith
  have hQsub : openBox a b ≤ Omega := fun x hx ↦ by
    apply hball; rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq]
    have hcoord : ∀ i : Fin d, ‖(x - x₀) i‖ ≤ δ := fun i ↦ by
      have hi := (mem_openBox_iff a b x).mp hx i
      rw [PiLp.sub_apply, Real.norm_eq_abs]
      exact abs_le.mpr ⟨by dsimp only [a] at hi; linarith [hi.1],
        by dsimp only [b] at hi; linarith [hi.2]⟩
    have hsum : ∑ i : Fin d, ‖(x - x₀) i‖ ^ 2 ≤ ((d : ℝ) + 1) ^ 2 * δ ^ 2 := by
      calc ∑ i : Fin d, ‖(x - x₀) i‖ ^ 2
          ≤ ∑ _i : Fin d, δ ^ 2 := Finset.sum_le_sum fun i _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2
        _ = (d : ℝ) * δ ^ 2 := by simp
        _ ≤ ((d : ℝ) + 1) ^ 2 * δ ^ 2 := by gcongr; nlinarith [Nat.cast_nonneg (α := ℝ) d]
    have hsqrt : Real.sqrt (∑ i : Fin d, ‖(x - x₀) i‖ ^ 2) ≤ ((d : ℝ) + 1) * δ :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by simpa [mul_pow] using hsum⟩
    have hhalf : ((d : ℝ) + 1) * δ = ε / 2 := by dsimp only [δ]; field_simp
    linarith
  let N : ℕ := max n 1
  let freq : Fin N → Fin d → ℕ := fun r i ↦ if i = (0 : Fin d) then r.1 + 1 else 1
  have hfreq_pos : ∀ r i, 0 < freq r i := fun r i ↦ by dsimp only [freq]; split_ifs <;> omega
  have hfreq_inj : Function.Injective freq := fun r₁ r₂ h ↦ by
    have h0 := congrFun h (0 : Fin d); simp only [freq, ↓reduceIte] at h0; exact Fin.ext (by omega)
  let mode (r : Fin N) : W1p0 volume (openBox a b) 2 :=
    (exists_orthonormal_boxSine_w1p0 hab (freq r)).choose
  have hspec (r : Fin N) := (exists_orthonormal_boxSine_w1p0 hab (freq r)).choose_spec
  let Φ : Fin N → W1p0 volume Omega 2 := fun r ↦ W1p0.extendByZeroL hQsub (mode r)
  let μ : Fin N → ℝ := fun r ↦ ∑ i : Fin d, ((freq r i : ℝ) * Real.pi / (b i - a i)) ^ 2
  have hpair (r s : Fin N) :=
    boxPair_orthonormal_and_bilin (a := fun _ : Unit ↦ a) (b := fun _ : Unit ↦ b)
      (j₁ := ()) (j₂ := ()) hab hab hQsub hQsub (fun h ↦ (h rfl).elim)
      (hfreq_pos r) (hfreq_pos s) (hspec r).1 (hspec r).2 (hspec s).1
  have hL2 (r s : Fin N) : dirichletL2Inner (Φ r) (Φ s) = if r = s then 1 else 0 := by
    dsimp only [Φ, mode]
    exact (hpair r s).1.trans (if_congr (by simp [hfreq_inj.eq_iff]) rfl rfl)
  have hBilin (r s : Fin N) : dirichletBilin (Φ r) (Φ s) = if r = s then μ r else 0 := by
    dsimp only [Φ, mode, μ]
    exact (hpair r s).2.trans (if_congr (by simp [hfreq_inj.eq_iff]) rfl rfl)
  let M : ℝ := ∑ r : Fin N, μ r
  have hμ_le (r : Fin N) : μ r ≤ M :=
    Finset.single_le_sum (f := μ) (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ r)
  have hli : LinearIndependent ℝ Φ :=
    linearIndependent_of_almostOrthonormalL2 le_rfl (by simp) fun r s ↦ by simp [hL2]
  let Lsub : Submodule ℝ (W1p0 volume Omega 2) := Submodule.span ℝ (Set.range Φ)
  have : FiniteDimensional ℝ Lsub := FiniteDimensional.span_of_finite ℝ (Set.finite_range Φ)
  have hrank : n - 1 < Module.finrank ℝ Lsub := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]; omega
  refine ⟨M, ?_⟩
  rintro _ ⟨F, _, rfl⟩
  let G : Lsub →ₗ[ℝ] (Fin (n - 1) → ℝ) := F.comp Lsub.subtype
  have hrk := LinearMap.finrank_range_add_finrank_ker G
  have hrg : Module.finrank ℝ (LinearMap.range G) ≤ n - 1 :=
    (Submodule.finrank_le _).trans_eq (by simp)
  have : Nontrivial (LinearMap.ker G) := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨⟨⟨u, huL⟩, huG⟩, hune⟩ := exists_ne (0 : LinearMap.ker G)
  have hu0 : u ≠ 0 := fun h ↦ hune (Subtype.ext (Subtype.ext h))
  exact (subspaceRayleighInf_le (by simpa [G, LinearMap.mem_ker] using huG) hu0).trans
    (rayleigh_le_of_orthonormal_eigenmode hL2 hBilin hμ_le huL hu0)

/-- **Courant's cube-covering Neumann-cosine variational lower bound**: if a finite family $K$ of
scaled open cubes $Q_k = \prod_i (r k_i, r (k_i + 1))$ ($r > 0$) covers a nonempty open set
$\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$) up to Lebesgue measure zero, and
$M(\lambda) = \#\{m \in \mathbb{N}^d : \pi^2 \sum_i m_i^2 < \lambda r^2\}$, then
$\lambda \le \lambda_{|K| \cdot M(\lambda) + 1}(\Omega)$. -/
theorem le_dirichletVariationalEigenvalue_of_scaledUnitOpenCube_cover {d : ℕ} [NeZero d]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    {r : ℝ} (hr : 0 < r) (K : Finset (Fin d → ℤ))
    (hcov : volume ((Omega : Set (EuclideanSpace ℝ (Fin d))) \
      ⋃ k ∈ K, (scaledUnitOpenCube r k : Set (EuclideanSpace ℝ (Fin d)))) = 0)
    (lam : ℝ) :
    lam ≤ dirichletVariationalEigenvalue Omega
      (K.card *
        {m : Fin d → ℕ | Real.pi ^ 2 * ∑ i : Fin d, (m i : ℝ) ^ 2 < lam * r ^ 2}.ncard + 1) := by
  classical
  by_cases hlam : lam ≤ 0
  · exact hlam.trans (dirichletVariationalEigenvalue_nonneg Omega _)
  push Not at hlam
  let Sfreq : Set (Fin d → ℕ) :=
    {m | Real.pi ^ 2 * ∑ i : Fin d, (m i : ℝ) ^ 2 < lam * r ^ 2}
  have hfin : Sfreq.Finite := finite_nonnegCubeFreqSet (r := r) lam
  let Fset : Finset (Fin d → ℕ) := hfin.toFinset
  have hF_not : ∀ m : Fin d → ℕ, m ∉ Fset →
      lam * r ^ 2 ≤ Real.pi ^ 2 * ∑ i : Fin d, (m i : ℝ) ^ 2 :=
    fun m hm ↦ not_lt.mp fun hlt ↦ hm ((Set.Finite.mem_toFinset hfin).mpr hlt)
  let ψ (k : Fin d → ℤ) (m : Fin d → ℕ) : EuclideanSpace ℝ (Fin d) → ℝ :=
    Set.indicator (scaledUnitOpenCube r k : Set (EuclideanSpace ℝ (Fin d)))
      (fun x ↦ SpectralBarron.normCosineMode m (r⁻¹ • x - intLatticePoint k))
  have hψ_memLp (k : Fin d → ℤ) (m : Fin d → ℕ) :
      MemLp (ψ k m) 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))) := by
    let Qset : Set (EuclideanSpace ℝ (Fin d)) := scaledUnitOpenCube r k
    let Oset : Set (EuclideanSpace ℝ (Fin d)) := Omega
    have hQk_meas : MeasurableSet Qset := (scaledUnitOpenCube r k).isOpen.measurableSet
    rw [memLp_indicator_iff_restrict hQk_meas.nullMeasurableSet, Measure.restrict_restrict hQk_meas]
    have hQk_bdd : IsBounded Qset := by
      dsimp only [Qset]; rw [scaledUnitOpenCube_def]; exact isBounded_openBox _ _
    have hvol_lt : volume (Qset ∩ Oset) < ⊤ :=
      (measure_mono Set.inter_subset_left).trans_lt hQk_bdd.measure_lt_top
    have : IsFiniteMeasure (volume.restrict (Qset ∩ Oset)) :=
      isFiniteMeasure_restrict.mpr hvol_lt.ne
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
        SpectralBarron.normCosineMode m (r⁻¹ • x - intLatticePoint k) := by
      rw [show (fun x : EuclideanSpace ℝ (Fin d) ↦
          SpectralBarron.normCosineMode m (r⁻¹ • x - intLatticePoint k)) =
          fun x ↦ SpectralBarron.cosineModeNormFactor m *
            SpectralBarron.cosineMode m (r⁻¹ • x - intLatticePoint k) from
        funext fun x ↦ SpectralBarron.normCosineMode_apply m _]
      exact continuous_const.mul ((SpectralBarron.continuous_cosineMode m).comp
        ((continuous_const_smul r⁻¹).sub continuous_const))
    refine MemLp.of_bound hcont.aestronglyMeasurable
      (SpectralBarron.cosineModeNormFactor m) (Eventually.of_forall fun x ↦ ?_)
    rw [SpectralBarron.normCosineMode_apply, Real.norm_eq_abs, abs_mul,
      abs_of_pos (SpectralBarron.cosineModeNormFactor_pos m)]
    exact mul_le_of_le_one_right (SpectralBarron.cosineModeNormFactor_pos m).le
      (SpectralBarron.abs_cosineMode_le_one m _)
  let ψLp (k : Fin d → ℤ) (m : Fin d → ℕ) :
      Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))) :=
    (hψ_memLp k m).toLp (ψ k m)
  let ℓ (k : Fin d → ℤ) (m : Fin d → ℕ) : W1p volume Omega 2 →L[ℝ] ℝ :=
    (innerSL ℝ (ψLp k m)).comp (W1p.valueL (mu := volume) (Omega := Omega) (p := 2))
  have hℓ_test (k : Fin d → ℤ) (m : Fin d → ℕ) (φ : 𝓓(Omega, ℝ)) :
      ℓ k m (W1p.ofTestFunctionₗ volume Omega 2 φ) =
        ∫ x in (scaledUnitOpenCube r k : Set (EuclideanSpace ℝ (Fin d))),
          φ x * SpectralBarron.normCosineMode m (r⁻¹ • x - intLatticePoint k) := by
    dsimp only [ℓ]
    rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, W1p.valueL_apply, L2.inner_def]
    have h1 : ∫ x in (Omega : Set _),
        ⟪ψLp k m x, W1p.value (W1p.ofTestFunctionₗ volume Omega 2 φ) x⟫_ℝ =
        ∫ x in (Omega : Set _), ψ k m x * φ x := by
      refine integral_congr_ae ?_
      filter_upwards [(hψ_memLp k m).coeFn_toLp,
        W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ] with x hx1 hx2
      rw [RCLike.inner_apply, conj_trivial, hx1, hx2, mul_comm]
    have h2 : ∫ x in (Omega : Set _), ψ k m x * φ x = ∫ x, ψ k m x * φ x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (φ.tsupport_subset h)), mul_zero]
    have h3 : (fun x ↦ ψ k m x * φ x) =
        Set.indicator (scaledUnitOpenCube r k : Set (EuclideanSpace ℝ (Fin d)))
          (fun x ↦ φ x * SpectralBarron.normCosineMode m (r⁻¹ • x - intLatticePoint k)) := by
      ext x; dsimp only [ψ]
      by_cases hx : x ∈ (scaledUnitOpenCube r k : Set (EuclideanSpace ℝ (Fin d)))
      · simp [Set.indicator_of_mem hx, mul_comm]
      · simp [Set.indicator_of_notMem hx]
    rw [h1, h2, h3, integral_indicator (scaledUnitOpenCube r k).isOpen.measurableSet]
  have hpoinc_w1p0 (u : W1p0 volume Omega 2) :
      lam * dirichletL2NormSq u ≤
        dirichletEnergy u +
          lam * (r ^ d)⁻¹ * ∑ k ∈ K, ∑ m ∈ Fset, (ℓ k m (u : W1p volume Omega 2)) ^ 2 := by
    let Pset : Set (W1p volume Omega 2) :=
      {v | lam * ‖W1p.valueL v‖ ^ 2 ≤
        ‖W1p.gradientL v‖ ^ 2 + lam * (r ^ d)⁻¹ * ∑ k ∈ K, ∑ m ∈ Fset, (ℓ k m v) ^ 2}
    have hclosed : IsClosed Pset := by
      have hsum_cont : Continuous fun v : W1p volume Omega 2 ↦
          ∑ k ∈ K, ∑ m ∈ Fset, (ℓ k m v) ^ 2 := by fun_prop
      exact isClosed_le (continuous_const.mul (W1p.valueL.continuous.norm.pow 2))
        ((W1p.gradientL.continuous.norm.pow 2).add (continuous_const.mul hsum_cont))
    have hmem := w1p0Submodule_subset_of_isClosed hclosed (fun φ ↦ ?_) u.2
    · simpa only [Pset, mem_ofPred_eq, W1p.valueL_apply, W1p.gradientL_apply,
        ← dirichletL2NormSq_def, ← dirichletEnergy_def] using hmem
    rw [mem_ofPred_eq, W1p.valueL_apply, W1p.gradientL_apply,
      ← W1p.integral_value_sq_eq_norm_value_sq,
      ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    have hval_tot : ∫ x in (Omega : Set _),
        (W1p.value (W1p.ofTestFunctionₗ volume Omega 2 φ) x) ^ 2 = ∫ x, (φ x) ^ 2 :=
      (integral_congr_ae <| (W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ).mono
        fun _ hx ↦ by rw [hx]).trans
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (φ.tsupport_subset h)),
            zero_pow two_ne_zero])
    have hgrad_tot : ∫ x in (Omega : Set _),
        ‖W1p.gradient (W1p.ofTestFunctionₗ volume Omega 2 φ) x‖ ^ 2 =
        ∫ x, ‖∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2 :=
      (integral_congr_ae <| (gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Omega) 2
        φ).mono fun _ hx ↦ by rw [W1p.gradient_ofTestFunctionₗ, hx]).trans
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          rw [gradient_testFunction_eq_zero_of_notMem_tsupport φ (fun h ↦ hx (φ.tsupport_subset h)),
            norm_zero, zero_pow two_ne_zero])
    rw [hval_tot, hgrad_tot]
    have hphi_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (φ x) ^ 2) volume :=
      (φ.contDiff.continuous.pow 2).integrable_of_hasCompactSupport
        (φ.hasCompactSupport.comp_left (zero_pow two_ne_zero))
    have hgrad_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        ‖∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2) volume :=
      ((φ.contDiff.continuous_gradient (by simp)).norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.intro φ.hasCompactSupport.isCompact fun x hx ↦ by
          simp [gradient_testFunction_eq_zero_of_notMem_tsupport φ hx])
    let Ucov : Set (EuclideanSpace ℝ (Fin d)) :=
      ⋃ k ∈ K, (scaledUnitOpenCube r k : Set (EuclideanSpace ℝ (Fin d)))
    have hdisjK : (K : Set (Fin d → ℤ)).PairwiseDisjoint
        (fun k ↦ (scaledUnitOpenCube r k : Set (EuclideanSpace ℝ (Fin d)))) :=
      fun _ _ _ _ hne ↦ pairwise_disjoint_scaledUnitOpenCube hr hne
    have hval_eq_sum : ∫ x, (φ x) ^ 2 =
        ∑ k ∈ K, ∫ x in (scaledUnitOpenCube r k : Set (EuclideanSpace ℝ (Fin d))), (φ x) ^ 2 := by
      have h1 : ∫ x, (φ x) ^ 2 = ∫ x in Ucov, (φ x) ^ 2 := by
        let Oset : Set (EuclideanSpace ℝ (Fin d)) := Omega
        have hphi_compl : ∀ x ∉ Oset, (φ x) ^ 2 = 0 := fun x hx ↦ by
          rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (φ.tsupport_subset h)),
            zero_pow two_ne_zero]
        have hae : (fun x ↦ (φ x) ^ 2) =ᵐ[volume] Ucov.indicator (fun x ↦ (φ x) ^ 2) := by
          filter_upwards [measure_eq_zero_iff_ae_notMem.mp hcov] with x hxnot
          by_cases hxU : x ∈ Ucov
          · rw [Set.indicator_of_mem hxU]
          · rw [Set.indicator_of_notMem hxU]
            exact hphi_compl x fun hxO ↦ hxnot ⟨hxO, hxU⟩
        rw [integral_congr_ae hae, integral_indicator
          (Finset.measurableSet_biUnion K fun k _ ↦ (scaledUnitOpenCube r k).isOpen.measurableSet)]
      rw [h1, integral_biUnion_finset K (fun k _ ↦ (scaledUnitOpenCube r k).isOpen.measurableSet)
        hdisjK (fun k _ ↦ hphi_int.integrableOn)]
    have hgrad_sum_le : ∑ k ∈ K,
        ∫ x in (scaledUnitOpenCube r k : Set (EuclideanSpace ℝ (Fin d))),
          ‖∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2 ≤
        ∫ x, ‖∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2 := by
      rw [← integral_biUnion_finset K (fun k _ ↦ (scaledUnitOpenCube r k).isOpen.measurableSet)
        hdisjK (fun k _ ↦ hgrad_int.integrableOn)]
      exact setIntegral_le_integral hgrad_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
    simp_rw [hℓ_test]
    rw [hval_eq_sum, Finset.mul_sum, Finset.mul_sum]
    have hsum_ineq := Finset.sum_le_sum fun k (_ : k ∈ K) ↦
      testFunction_cube_poincare_remainder hr hlam Fset hF_not k φ
    rw [Finset.sum_add_distrib] at hsum_ineq
    linarith
  let Idx := {k // k ∈ K} × {m // m ∈ Fset}
  have hcard : Fintype.card Idx = K.card * Sfreq.ncard := by
    simp only [Idx, Fintype.card_prod, Fintype.card_coe, Fset,
      ← Set.ncard_eq_toFinset_card Sfreq hfin]
  let eIdx : Fin (K.card * Sfreq.ncard) ≃ Idx := (Fintype.equivFinOfCardEq hcard).symm
  let F : W1p0 volume Omega 2 →ₗ[ℝ] (Fin (K.card * Sfreq.ncard) → ℝ) :=
    { toFun := fun u j ↦ ℓ (eIdx j).1.1 (eIdx j).2.1 (u : W1p volume Omega 2)
      map_add' := fun u v ↦ funext fun j ↦ by simp
      map_smul' := fun c u ↦ funext fun j ↦ by simp }
  have hker_nt : (LinearMap.ker F : Set (W1p0 volume Omega 2)).Nontrivial := by
    by_contra htriv; rw [Set.not_nontrivial_iff] at htriv
    have hinj : Function.Injective F := LinearMap.ker_eq_bot.mp <|
      (Submodule.eq_bot_iff _).mpr fun u hu ↦ htriv hu (LinearMap.ker F).zero_mem
    exact not_finiteDimensional_w1p0 hne (Module.Finite.of_injective F hinj)
  have hinf_ge : lam ≤ subspaceRayleighInf (LinearMap.ker F) := by
    refine le_subspaceRayleighInf hker_nt fun u huF hu0 ↦ ?_
    have hzero : ∀ k ∈ K, ∀ m ∈ Fset, ℓ k m (u : W1p volume Omega 2) = 0 := fun k hk m hm ↦ by
      have hj := congrFun (LinearMap.mem_ker.mp huF) (eIdx.symm (⟨k, hk⟩, ⟨m, hm⟩))
      simpa [F] using hj
    have hsum0 : ∑ k ∈ K, ∑ m ∈ Fset, (ℓ k m (u : W1p volume Omega 2)) ^ 2 = 0 :=
      Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun m hm ↦ by rw [hzero k hk m hm]; simp
    have hpo := hpoinc_w1p0 u
    rw [hsum0, mul_zero, add_zero] at hpo
    rw [dirichletRayleighQuotient_def, le_div_iff₀ (dirichletL2NormSq_pos_iff.mpr hu0)]
    exact hpo
  rw [dirichletVariationalEigenvalue_def]
  exact hinf_ge.trans (le_csSup (bddAbove_maxMinSet_of_nonempty hne _) ⟨F, hker_nt, rfl⟩)

end CubeCoveringLowerBound

/-! ### Jordan-Measurable Grid Packing and Covering Volume Convergence -/

section GridVolumeConvergence

private lemma measure_le_of_sdiff_null_grid {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A B : Set α} (h : μ (A \ B) = 0) : μ A ≤ μ B := by
  classical
  exact (measure_mono fun x hx ↦ if hB : x ∈ B then Or.inl hB else Or.inr ⟨hx, hB⟩).trans
    ((measure_union_le B (A \ B)).trans_eq (by rw [h, add_zero]))

/-- Only finitely many integer-shifted scaled open cubes ($r > 0$) meet a bounded set $S$. -/
theorem finite_scaledUnitOpenCube_inter_nonempty {d : ℕ} {r : ℝ} (hr : 0 < r)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsBounded S) :
    {k : Fin d → ℤ |
      ((scaledUnitOpenCube r k : Set (EuclideanSpace ℝ (Fin d))) ∩ S).Nonempty}.Finite := by
  obtain ⟨R, hR⟩ := hS.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let N : ℤ := ⌈max R 0 / r⌉ + 1
  refine (Set.Finite.pi fun _ : Fin d ↦ Set.finite_Icc (-N) N).subset fun k hk i _ ↦ ?_
  obtain ⟨x, hxk, hxS⟩ := hk
  have hxnorm : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hxS
  have hxi : |x i| ≤ max R 0 :=
    ((by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i : |x i| ≤ ‖x‖).trans hxnorm).trans
      (le_max_left R 0)
  have hbounds := mem_scaledUnitOpenCube_iff.mp hxk i
  have hle_right : (k i : ℝ) < max R 0 / r := by
    rw [lt_div_iff₀ hr]; linarith [hbounds.1, (abs_le.mp hxi).2]
  have hle_left : -(max R 0 / r) - 1 < (k i : ℝ) := by
    have h1 : -(max R 0) < r * ((k i : ℝ) + 1) := by linarith [hbounds.2, (abs_le.mp hxi).1]
    have h2 : -(max R 0) / r < (k i : ℝ) + 1 := (div_lt_iff₀ hr).mpr (by linarith)
    linarith [neg_div r (max R 0)]
  have hceil : max R 0 / r ≤ (⌈max R 0 / r⌉ : ℝ) := Int.le_ceil _
  exact ⟨by exact_mod_cast (by push_cast [N]; linarith : (-N : ℝ) ≤ (k i : ℝ)),
    by exact_mod_cast (by push_cast [N]; linarith : (k i : ℝ) ≤ (N : ℝ))⟩

/-- Only finitely many integer-shifted scaled open cubes ($r > 0$) lie inside a bounded open set. -/
theorem finite_scaledUnitOpenCube_le {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d)))) {r : ℝ} (hr : 0 < r) :
    {k : Fin d → ℤ | scaledUnitOpenCube r k ≤ Omega}.Finite :=
  (finite_scaledUnitOpenCube_inter_nonempty hr hOmega).subset
    fun k (hk : scaledUnitOpenCube r k ≤ Omega) ↦ by
      have hne : (scaledUnitOpenCube r k : Set (EuclideanSpace ℝ (Fin d))).Nonempty := by
        rw [scaledUnitOpenCube_def]
        exact (nonempty_openBox_iff _ _).mpr fun i ↦ by linarith
      obtain ⟨x, hx⟩ := hne
      exact ⟨x, hx, hk hx⟩

/-- The finite set of integer lattice indices $k \in \mathbb{Z}^d$ whose scaled open cube
$\prod_i (r k_i, r (k_i + 1))$ is contained in $\Omega$ (empty when $r \le 0$). -/
def innerCubeGrid {d : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin d)))
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d)))) (r : ℝ) :
    Finset (Fin d → ℤ) := by
  classical
  exact if hr : 0 < r then (finite_scaledUnitOpenCube_le hOmega hr).toFinset else ∅

/-- The finite set of integer lattice indices $k \in \mathbb{Z}^d$ whose scaled open cube
$\prod_i (r k_i, r (k_i + 1))$ meets $\Omega$ (empty when $r \le 0$). -/
def outerCubeGrid {d : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin d)))
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d)))) (r : ℝ) :
    Finset (Fin d → ℤ) := by
  classical
  exact if hr : 0 < r then (finite_scaledUnitOpenCube_inter_nonempty hr hOmega).toFinset else ∅

/-- Definitional expansion of `TauCeti.PDE.innerCubeGrid` for $r > 0$. -/
theorem innerCubeGrid_def {d : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin d)))
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d)))) {r : ℝ} (hr : 0 < r) :
    innerCubeGrid Omega hOmega r = (finite_scaledUnitOpenCube_le hOmega hr).toFinset := by
  rw [innerCubeGrid, dite_eq_left hr]

/-- Definitional expansion of `TauCeti.PDE.outerCubeGrid` for $r > 0$. -/
theorem outerCubeGrid_def {d : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin d)))
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d)))) {r : ℝ} (hr : 0 < r) :
    outerCubeGrid Omega hOmega r =
      (finite_scaledUnitOpenCube_inter_nonempty hr hOmega).toFinset := by
  rw [outerCubeGrid, dite_eq_left hr]

@[simp, grind =]
theorem mem_innerCubeGrid_iff {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d)))} {r : ℝ} (hr : 0 < r)
    {k : Fin d → ℤ} :
    k ∈ innerCubeGrid Omega hOmega r ↔ scaledUnitOpenCube r k ≤ Omega := by
  rw [innerCubeGrid_def Omega hOmega hr, Set.Finite.mem_toFinset]; rfl

@[simp, grind =]
theorem mem_outerCubeGrid_iff {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d)))} {r : ℝ} (hr : 0 < r)
    {k : Fin d → ℤ} :
    k ∈ outerCubeGrid Omega hOmega r ↔
      ((scaledUnitOpenCube r k : Set (EuclideanSpace ℝ (Fin d))) ∩ (Omega : Set _)).Nonempty := by
  rw [outerCubeGrid_def Omega hOmega hr, Set.Finite.mem_toFinset]; rfl

private lemma volume_gridHyperplanes_eq_zero {d : ℕ} (r : ℝ) :
    volume (⋃ i : Fin d, ⋃ m : ℤ,
      {x : EuclideanSpace ℝ (Fin d) | x i = r * (m : ℝ)}) = 0 :=
  measure_iUnion_null fun i ↦ measure_iUnion_null fun m ↦ by
    rw [show {x : EuclideanSpace ℝ (Fin d) | x i = r * (m : ℝ)} =
        {x | ⟪x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = r * (m : ℝ)} by
      ext x; simp [EuclideanSpace.inner_single_right]]
    exact Measure.addHaar_setOf_inner_eq volume (by simp : EuclideanSpace.single i (1 : ℝ) ≠ 0) _

private lemma exists_mem_scaledUnitOpenCube_of_notMem_grid {d : ℕ} {r : ℝ} (hr : 0 < r)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∉ ⋃ i : Fin d, ⋃ m : ℤ, {z : EuclideanSpace ℝ (Fin d) | z i = r * (m : ℝ)}) :
    ∃ k : Fin d → ℤ, x ∈ scaledUnitOpenCube r k := by
  simp only [mem_iUnion, mem_ofPred_eq, not_exists] at hx
  refine ⟨fun i ↦ ⌊x i / r⌋, mem_scaledUnitOpenCube_iff.mpr fun i ↦ ?_⟩
  have hle : r * (⌊x i / r⌋ : ℝ) ≤ x i := (le_div_iff₀' hr).mp (Int.floor_le (x i / r))
  have hlt : x i < r * ((⌊x i / r⌋ : ℝ) + 1) :=
    (div_lt_iff₀' hr).mp (Int.lt_floor_add_one (x i / r))
  exact ⟨lt_of_le_of_ne hle (Ne.symm (hx i ⌊x i / r⌋)), hlt⟩

/-- The outer cube grid `outerCubeGrid Omega hOmega r` ($r > 0$) covers $\Omega$ up to Lebesgue
measure zero (only grid hyperplanes $x_i = r m$ are omitted). -/
theorem volume_diff_biUnion_outerCubeGrid_eq_zero {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d)))) {r : ℝ} (hr : 0 < r) :
    volume ((Omega : Set (EuclideanSpace ℝ (Fin d))) \
      ⋃ k ∈ outerCubeGrid Omega hOmega r,
        (scaledUnitOpenCube r k : Set (EuclideanSpace ℝ (Fin d)))) = 0 := by
  refine measure_mono_null (fun x ⟨hxO, hxnot⟩ ↦ ?_) (volume_gridHyperplanes_eq_zero (d := d) r)
  by_contra hnotgrid
  obtain ⟨k, hxk⟩ := exists_mem_scaledUnitOpenCube_of_notMem_grid hr hnotgrid
  exact hxnot (mem_biUnion ((mem_outerCubeGrid_iff hr).mpr ⟨x, hxk, hxO⟩) hxk)

private lemma volume_biUnion_scaledUnitOpenCube {d : ℕ} {r : ℝ} (hr : 0 < r)
    (G : Finset (Fin d → ℤ)) :
    volume (⋃ k ∈ G, (scaledUnitOpenCube r k : Set (EuclideanSpace ℝ (Fin d)))) =
      ENNReal.ofReal ((G.card : ℝ) * r ^ d) := by
  have hvol (k : Fin d → ℤ) :
      volume (scaledUnitOpenCube r k : Set (EuclideanSpace ℝ (Fin d))) =
        ENNReal.ofReal (r ^ d) := by
    have hpre : (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹'
        (scaledUnitOpenCube r k : Set (EuclideanSpace ℝ (Fin d))) =
        Set.univ.pi (fun i : Fin d ↦ Set.Ioo (r * (k i : ℝ)) (r * ((k i : ℝ) + 1))) := by
      ext y; simp [mem_scaledUnitOpenCube_iff]
    rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
        (scaledUnitOpenCube r k).isOpen.measurableSet.nullMeasurableSet, hpre, volume_pi_pi]
    simp_rw [Real.volume_Ioo,
      show ∀ i : Fin d, r * ((k i : ℝ) + 1) - r * (k i : ℝ) = r from fun _ ↦ by ring,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow hr.le]
  rw [measure_biUnion_finset (fun _ _ _ _ hne ↦ pairwise_disjoint_scaledUnitOpenCube hr hne)
    (fun k _ ↦ (scaledUnitOpenCube r k).isOpen.measurableSet)]
  simp_rw [hvol, Finset.sum_const, nsmul_eq_mul,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

private lemma dist_le_sqrt_mul_of_mem_scaledUnitOpenCube {d : ℕ} {r : ℝ} (hr : 0 < r)
    {k : Fin d → ℤ} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ scaledUnitOpenCube r k) (hy : y ∈ scaledUnitOpenCube r k) :
    dist x y ≤ Real.sqrt (d : ℝ) * r := by
  rw [EuclideanSpace.dist_eq,
    show Real.sqrt (d : ℝ) * r = Real.sqrt ((d : ℝ) * r ^ 2) by
      rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hr.le]]
  refine Real.sqrt_le_sqrt
    ((Finset.sum_le_sum (g := fun _ : Fin d ↦ r ^ 2) fun i _ ↦ ?_).trans_eq
      (by simp [Finset.sum_const, nsmul_eq_mul]))
  have hxi := mem_scaledUnitOpenCube_iff.mp hx i
  have hyi := mem_scaledUnitOpenCube_iff.mp hy i
  rw [Real.dist_eq]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩) 2

/-- **Inner cube-grid volume convergence**: for any bounded open set
$\Omega \subseteq \mathbb{R}^d$, along $r_n = 1/(n + 1)$, the inner grid volume
$|\mathrm{innerCubeGrid}(\Omega, r_n)| \cdot r_n^d$ converges to $\mathrm{vol}(\Omega)$ as
$n \to \infty$. -/
theorem tendsto_card_innerCubeGrid_mul_pow {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d)))) :
    Tendsto
      (fun n : ℕ ↦
        ((innerCubeGrid Omega hOmega (1 / ((n : ℝ) + 1))).card : ℝ) * (1 / ((n : ℝ) + 1)) ^ d)
      atTop (𝓝 (volume (Omega : Set (EuclideanSpace ℝ (Fin d)))).toReal) := by
  let Oset : Set (EuclideanSpace ℝ (Fin d)) := Omega
  have hfinO : volume Oset ≠ ⊤ := hOmega.measure_lt_top.ne
  let I : ℕ → Set (EuclideanSpace ℝ (Fin d)) :=
    fun m ↦ {x | Metric.closedBall x (1 / ((m : ℝ) + 1)) ⊆ Oset}
  have hI_lim : Tendsto (fun m ↦ (volume (I m)).toReal) atTop (𝓝 (volume Oset).toReal) := by
    have h := MeasureTheory.tendsto_measure_iUnion_atTop (μ := volume)
      (fun m n hmn x hx ↦ (Metric.closedBall_subset_closedBall
        (one_div_le_one_div_of_le (by positivity) (by gcongr))).trans hx : Monotone I)
    rw [show (⋃ m : ℕ, I m) = Oset by
      ext x; simp only [mem_iUnion, I, mem_ofPred_eq]
      refine ⟨fun ⟨m, hm⟩ ↦ hm (Metric.mem_closedBall_self (by positivity)), fun hx ↦ ?_⟩
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp Omega.isOpen x hx
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
      exact ⟨m, (Metric.closedBall_subset_ball (by linarith)).trans hball⟩] at h
    exact (ENNReal.continuousAt_toReal hfinO).tendsto.comp h
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hI_lim) ε hε
  have hIM : (volume Oset).toReal - ε < (volume (I M)).toReal := by
    have := hM M le_rfl; rw [Real.dist_eq, abs_lt] at this; linarith
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((Real.sqrt (d : ℝ) + 1) * ((M : ℝ) + 1))
  refine ⟨N₀, fun n hn ↦ ?_⟩
  set r : ℝ := 1 / ((n : ℝ) + 1)
  have hr : 0 < r := by positivity
  have hdiag : Real.sqrt (d : ℝ) * r < 1 / ((M : ℝ) + 1) := by
    dsimp only [r]
    rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
    have hn' : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    nlinarith [Real.sqrt_nonneg (d : ℝ)]
  let G := innerCubeGrid Omega hOmega r
  let Uin : Set (EuclideanSpace ℝ (Fin d)) :=
    ⋃ k ∈ G, (scaledUnitOpenCube r k : Set (EuclideanSpace ℝ (Fin d)))
  have hvol_Uin : volume Uin = ENNReal.ofReal ((G.card : ℝ) * r ^ d) :=
    volume_biUnion_scaledUnitOpenCube hr G
  have hUin_sub : Uin ⊆ Oset := by
    rintro x ⟨_, ⟨k, rfl⟩, ⟨_, ⟨hk, rfl⟩, hxk⟩⟩
    exact ((mem_innerCubeGrid_iff hr).mp hk) hxk
  have hI_sub : I M \ Uin ⊆
      ⋃ i : Fin d, ⋃ m : ℤ, {x : EuclideanSpace ℝ (Fin d) | x i = r * (m : ℝ)} :=
    fun x ⟨hxIM, hxnot⟩ ↦ by
      by_contra hnotgrid
      obtain ⟨k, hxk⟩ := exists_mem_scaledUnitOpenCube_of_notMem_grid hr hnotgrid
      have hk_in : k ∈ G := (mem_innerCubeGrid_iff hr).mpr fun y hy ↦ by
        refine hxIM (Metric.mem_closedBall.mpr ?_)
        rw [dist_comm]
        exact (dist_le_sqrt_mul_of_mem_scaledUnitOpenCube hr hxk hy).trans hdiag.le
      exact hxnot (mem_biUnion hk_in hxk)
  have hnn : 0 ≤ (G.card : ℝ) * r ^ d := by positivity
  have hupper : (G.card : ℝ) * r ^ d ≤ (volume Oset).toReal := by
    rw [← ENNReal.toReal_ofReal hnn, ← hvol_Uin]
    exact ENNReal.toReal_mono hfinO (measure_mono hUin_sub)
  have hlower : (volume (I M)).toReal ≤ (G.card : ℝ) * r ^ d := by
    rw [← ENNReal.toReal_ofReal hnn, ← hvol_Uin]
    exact ENNReal.toReal_mono (by rw [hvol_Uin]; exact ENNReal.ofReal_ne_top)
      (measure_le_of_sdiff_null_grid (measure_mono_null hI_sub (volume_gridHyperplanes_eq_zero r)))
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- **Outer cube-grid volume convergence**: for any bounded open Jordan-measurable set
$\Omega \subseteq \mathbb{R}^d$ ($\mathrm{vol}(\partial \Omega) = 0$), along $r_n = 1/(n + 1)$,
$|\mathrm{outerCubeGrid}(\Omega, r_n)| \cdot r_n^d \to \mathrm{vol}(\Omega)$ as $n \to \infty$. -/
theorem tendsto_card_outerCubeGrid_mul_pow {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hfr : volume (frontier (Omega : Set (EuclideanSpace ℝ (Fin d)))) = 0) :
    Tendsto
      (fun n : ℕ ↦
        ((outerCubeGrid Omega hOmega (1 / ((n : ℝ) + 1))).card : ℝ) * (1 / ((n : ℝ) + 1)) ^ d)
      atTop (𝓝 (volume (Omega : Set (EuclideanSpace ℝ (Fin d)))).toReal) := by
  let Oset : Set (EuclideanSpace ℝ (Fin d)) := Omega
  have hcl_sub : closure Oset \ Oset ⊆ frontier Oset := fun x hx ↦
    ⟨hx.1, fun h ↦ hx.2 (interior_subset h)⟩
  have hvol_cl : volume Oset = volume (closure Oset) :=
    le_antisymm (measure_mono subset_closure)
      (measure_le_of_sdiff_null_grid (measure_mono_null hcl_sub hfr))
  have hfinO : volume Oset ≠ ⊤ := hOmega.measure_lt_top.ne
  obtain ⟨r₀, hr₀⟩ := hOmega.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let O : ℕ → Set (EuclideanSpace ℝ (Fin d)) :=
    fun m ↦ Metric.thickening (1 / ((m : ℝ) + 1)) Oset
  have hO_fin : ∀ m, volume (O m) ≠ ⊤ := fun m ↦ ((measure_mono
    (t := Metric.closedBall 0 (r₀ + 1)) fun x hx ↦ by
      obtain ⟨y, hyO, hxy⟩ := Metric.mem_thickening_iff.mp hx
      have h1 : 1 / ((m : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      exact Metric.mem_closedBall.mpr ((dist_triangle x y 0).trans
        (by linarith [Metric.mem_closedBall.mp (hr₀ hyO)]))).trans_lt measure_closedBall_lt_top).ne
  have hO_lim : Tendsto (fun m ↦ (volume (O m)).toReal) atTop (𝓝 (volume Oset).toReal) := by
    have hO_anti : Antitone O := fun m n hmn ↦
      Metric.thickening_mono (one_div_le_one_div_of_le (by positivity) (by gcongr)) _
    have h := MeasureTheory.tendsto_measure_iInter_atTop
      (fun m ↦ Metric.isOpen_thickening.nullMeasurableSet) hO_anti ⟨0, hO_fin 0⟩
    rw [show (⋂ m : ℕ, O m) = closure Oset by
      ext x; simp only [mem_iInter, O, Metric.mem_thickening_iff, Metric.mem_closure_iff]
      refine ⟨fun h ε hε ↦ ?_, fun h m ↦ h _ (by positivity)⟩
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε; obtain ⟨y, hyO, hxy⟩ := h m
      exact ⟨y, hyO, hxy.trans hm⟩, ← hvol_cl] at h
    exact (ENNReal.continuousAt_toReal hfinO).tendsto.comp h
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hO_lim) ε hε
  have hOM : (volume (O M)).toReal < (volume Oset).toReal + ε := by
    have := hM M le_rfl; rw [Real.dist_eq, abs_lt] at this; linarith
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((Real.sqrt (d : ℝ) + 1) * ((M : ℝ) + 1))
  refine ⟨N₀, fun n hn ↦ ?_⟩
  set r : ℝ := 1 / ((n : ℝ) + 1)
  have hr : 0 < r := by positivity
  have hdiag : Real.sqrt (d : ℝ) * r < 1 / ((M : ℝ) + 1) := by
    dsimp only [r]
    rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
    have hn' : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    nlinarith [Real.sqrt_nonneg (d : ℝ)]
  let G := outerCubeGrid Omega hOmega r
  let Uout : Set (EuclideanSpace ℝ (Fin d)) :=
    ⋃ k ∈ G, (scaledUnitOpenCube r k : Set (EuclideanSpace ℝ (Fin d)))
  have hvol_Uout : volume Uout = ENNReal.ofReal ((G.card : ℝ) * r ^ d) :=
    volume_biUnion_scaledUnitOpenCube hr G
  have hUout_sub : Uout ⊆ O M := by
    rintro x ⟨_, ⟨k, rfl⟩, ⟨_, ⟨hk, rfl⟩, hxk⟩⟩
    obtain ⟨y, hyk, hyO⟩ := (mem_outerCubeGrid_iff hr).mp hk
    exact Metric.mem_thickening_iff.mpr
      ⟨y, hyO, (dist_le_sqrt_mul_of_mem_scaledUnitOpenCube hr hxk hyk).trans_lt hdiag⟩
  have hnn : 0 ≤ (G.card : ℝ) * r ^ d := by positivity
  have hupper : (G.card : ℝ) * r ^ d ≤ (volume (O M)).toReal := by
    rw [← ENNReal.toReal_ofReal hnn, ← hvol_Uout]
    exact ENNReal.toReal_mono (hO_fin M) (measure_mono hUout_sub)
  have hlower : (volume Oset).toReal ≤ (G.card : ℝ) * r ^ d := by
    rw [← ENNReal.toReal_ofReal hnn, ← hvol_Uout]
    exact ENNReal.toReal_mono (by rw [hvol_Uout]; exact ENNReal.ofReal_ne_top)
      (measure_le_of_sdiff_null_grid (volume_diff_biUnion_outerCubeGrid_eq_zero hOmega hr))
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

end GridVolumeConvergence

/-! ### Concrete Non-Vacuity Witness -/

section NonVacuityWitness

/-- Concrete non-vacuity check on the $1$-dimensional unit cube $(0, 1) \subset \mathbb{R}^1$:
both halves of Courant's bracketing apply cleanly, yielding the nontrivial two-sided enclosure
$\pi^2 \le \lambda_2((0, 1)) \le 4\pi^2$ (the exact second Dirichlet eigenvalue is $4\pi^2$). -/
theorem dirichletVariationalEigenvalue_two_scaledUnitOpenCube_bounds :
    Real.pi ^ 2 ≤ dirichletVariationalEigenvalue (scaledUnitOpenCube (d := 1) 1 0) 2 ∧
      dirichletVariationalEigenvalue (scaledUnitOpenCube (d := 1) 1 0) 2 ≤ 4 * Real.pi ^ 2 := by
  let Q := scaledUnitOpenCube (d := 1) 1 0
  have hne : (Q : Set (EuclideanSpace ℝ (Fin 1))).Nonempty := by
    dsimp only [Q]; rw [scaledUnitOpenCube_def]
    exact (nonempty_openBox_iff _ _).mpr fun _ ↦ by norm_num
  constructor
  · have hcov : volume ((Q : Set (EuclideanSpace ℝ (Fin 1))) \
        ⋃ k ∈ ({(0 : Fin 1 → ℤ)} : Finset (Fin 1 → ℤ)),
          (scaledUnitOpenCube 1 k : Set (EuclideanSpace ℝ (Fin 1)))) = 0 := by
      simp [Q]
    have hlow := le_dirichletVariationalEigenvalue_of_scaledUnitOpenCube_cover hne zero_lt_one
      ({(0 : Fin 1 → ℤ)} : Finset (Fin 1 → ℤ)) hcov (Real.pi ^ 2)
    have hset : {m : Fin 1 → ℕ |
        Real.pi ^ 2 * ∑ i : Fin 1, (m i : ℝ) ^ 2 < Real.pi ^ 2 * 1 ^ 2} = {0} := by
      ext m; simp only [mem_ofPred_eq, Fin.sum_univ_one, one_pow, mul_one, mem_singleton_iff]
      constructor
      · intro hm
        have hlt : (m 0 : ℝ) ^ 2 < 1 := by nlinarith [sq_pos_of_pos Real.pi_pos]
        have hm0 : m 0 = 0 := by
          by_contra hne0
          have h1 : (1 : ℝ) ≤ (m 0 : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hne0)
          nlinarith
        ext i; fin_cases i; exact hm0
      · rintro rfl; simp [sq_pos_of_pos Real.pi_pos]
    rw [hset, Set.ncard_singleton, Finset.card_singleton, mul_one] at hlow
    exact hlow
  · let a₀ : Unit → Fin 1 → ℝ := fun _ i ↦ (1 : ℝ) * ((0 : Fin 1 → ℤ) i : ℝ)
    let b₀ : Unit → Fin 1 → ℝ := fun _ i ↦ (1 : ℝ) * (((0 : Fin 1 → ℤ) i : ℝ) + 1)
    have hab : ∀ j ∈ ({()} : Finset Unit), ∀ i : Fin 1, a₀ j i < b₀ j i :=
      fun _ _ _ ↦ by dsimp only [a₀, b₀]; norm_num
    have hsub : ∀ j ∈ ({()} : Finset Unit), openBox (a₀ j) (b₀ j) ≤ Q := fun _ _ ↦ by
      dsimp only [Q, a₀, b₀]; rw [scaledUnitOpenCube_def]
    have hdisj : (({()} : Finset Unit) : Set Unit).PairwiseDisjoint
        (fun j ↦ (openBox (a₀ j) (b₀ j) : Set (EuclideanSpace ℝ (Fin 1)))) := by
      rw [Finset.coe_singleton]; exact Set.pairwiseDisjoint_singleton () _
    have hset : {m : Fin 1 → ℕ | (∀ i, 0 < m i) ∧
        ∑ i : Fin 1, ((m i : ℝ) * Real.pi / (b₀ () i - a₀ () i)) ^ 2 ≤ 4 * Real.pi ^ 2} =
        {fun _ ↦ 1, fun _ ↦ 2} := by
      ext m
      simp only [mem_ofPred_eq, Fin.sum_univ_one, a₀, b₀, Pi.zero_apply, Int.cast_zero, zero_add,
        mul_one, mul_zero, sub_zero, div_one, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨hpos, hle⟩
        have hsq : (m 0 : ℝ) ^ 2 ≤ 4 := by
          rw [mul_pow] at hle; nlinarith [sq_pos_of_pos Real.pi_pos]
        have hpos0 : 0 < m 0 := hpos 0
        have hle2 : m 0 ≤ 2 := by
          by_contra hgt; push Not at hgt
          have h3 : (3 : ℝ) ≤ (m 0 : ℝ) := by exact_mod_cast hgt
          nlinarith
        rcases (by omega : m 0 = 1 ∨ m 0 = 2) with h1 | h2
        · left; ext i; fin_cases i; exact h1
        · right; ext i; fin_cases i; exact h2
      · rintro (rfl | rfl)
        · exact ⟨fun _ ↦ one_pos, by simp; nlinarith [sq_pos_of_pos Real.pi_pos]⟩
        · exact ⟨fun _ ↦ by norm_num, by simp; ring_nf; rfl⟩
    have hcard : ({fun _ : Fin 1 ↦ (1 : ℕ), fun _ ↦ 2} : Set (Fin 1 → ℕ)).ncard = 2 := by
      rw [Set.ncard_pair]; intro h; have := congrFun h 0; omega
    have hsum : ∑ j ∈ ({()} : Finset Unit),
        {m : Fin 1 → ℕ | (∀ i, 0 < m i) ∧
          ∑ i : Fin 1, ((m i : ℝ) * Real.pi / (b₀ j i - a₀ j i)) ^ 2 ≤
            4 * Real.pi ^ 2}.ncard = 2 := by
      rw [Finset.sum_singleton, hset, hcard]
    have hup := dirichletVariationalEigenvalue_le_of_disjoint_openBox (Omega := Q)
      hab hsub hdisj (lam := 4 * Real.pi ^ 2) (by rw [hsum]; norm_num)
    rwa [hsum] at hup

end NonVacuityWitness

end TauCeti.PDE
