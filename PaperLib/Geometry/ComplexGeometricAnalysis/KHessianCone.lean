/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.HessianConeDuality
public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.TopFormRatio
public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerDDbar
public import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejMeasure

import PaperLib.Analysis.ComplexHessian.GardingCone
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Assoc

/-!
# Gårding Cone, Wedge-Power Ratios, Linearization, and $k$-Positivity

Foundational algebraic and pointwise geometric theory of the complex $k$-Hessian cone on a
Kähler manifold $(M, \sigma)$ of complex dimension $n$:

1. **Gårding cone $\Gamma_k$**: `TauCeti.esymm`, `TauCeti.esymmDel`,
   `TauCeti.GardingCone`, convexity, monotonicity, positive-orthant characterization at
   $k = n$, strict positivity of deleted Newton coefficients `esymmDel (k - 1) lam i > 0`, and
   explicit non-vacuity / negative witnesses.
2. **Top-form and wedge-power ratios**: `TauCeti.kahlerFormRatio`,
   `TauCeti.kahlerFormRatioSmooth`, `TauCeti.wedgePowerTopForm`,
   `TauCeti.wedgePowerRatio`, `TauCeti.mixedWedgeTopForm`,
   `TauCeti.mixedWedgeRatio`, `TauCeti.mixedBinomTopForm`, smoothness (`ContMDiff`),
   diagonalized spectral formulas (`wedgePowerRatio_eq_esymm_div_choose`,
   `mixedWedgeRatio_eq_sum_esymmDel`), polynomial expansion (`wedgePowerRatio_add_smul_eq_sum`),
   and first variation `hasDerivAt_wedgePowerRatio_add_smul`.
3. **$k$-positivity**: `TauCeti.IsKPositive`, pointwise eigenvalue equivalence, Kähler
   equivalence at $k = n$, monotonicity in $k$, positivity of Newton coefficients, and openness
   along lines (`isKPositive_add_smul_eventually`).

## Main declarations

* `TauCeti.esymm`, `TauCeti.esymmDel`, `TauCeti.GardingCone`, `TauCeti.convex_gardingCone`,
  `TauCeti.esymmDel_pos_of_mem_gardingCone`.
* `TauCeti.kahlerFormRatio`, `TauCeti.wedgePowerTopForm`, `TauCeti.wedgePowerRatio`,
  `TauCeti.mixedWedgeTopForm`, `TauCeti.mixedWedgeRatio`,
  `TauCeti.wedgePowerRatio_eq_esymm_div_choose`, `TauCeti.mixedWedgeRatio_eq_sum_esymmDel`,
  `TauCeti.wedgePowerRatio_add_smul_eq_sum`, `TauCeti.hasDerivAt_wedgePowerRatio_add_smul`.
* `TauCeti.IsKPositive`, `TauCeti.isKPositive_iff_eigenvalues_mem_gardingCone`,
  `TauCeti.isKPositive_n_iff_isKahler`, `TauCeti.esymmDel_pos_of_isKPositive`,
  `TauCeti.isKPositive_add_smul_eventually`.
-/

@[expose] public section
noncomputable section

open Bundle FiberBundle Filter Finset MeasureTheory Module Set TauCeti
open scoped ContDiff ENNReal Manifold Topology TauCeti.ComplexManifold

namespace TauCeti

/-! ### Part 1: Elementary Symmetric Polynomials and the Gårding Cone $\Gamma_k$ -/

section GardingCone

/-- The $j$-th elementary symmetric polynomial
$\sigma_j(\lambda) = \sum_{|s|=j} \prod_{i \in s} \lambda_i$ for
$\lambda : \mathrm{Fin}\ n \to \mathbb{R}$. -/
def esymm {n : ℕ} (j : ℕ) (lam : Fin n → ℝ) : ℝ :=
  ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard j, ∏ i ∈ s, lam i

/-- Definitional unfolding of `esymm`. -/
theorem esymm_def {n : ℕ} (j : ℕ) (lam : Fin n → ℝ) :
    esymm j lam = ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard j, ∏ i ∈ s, lam i := rfl

@[simp] theorem esymm_zero {n : ℕ} (lam : Fin n → ℝ) : esymm 0 lam = 1 := by simp [esymm_def]

@[simp] theorem esymm_one {n : ℕ} (lam : Fin n → ℝ) : esymm 1 lam = ∑ i : Fin n, lam i := by
  rw [esymm_def, Finset.powersetCard_one, Finset.sum_map]; simp

@[simp] theorem esymm_self {n : ℕ} (lam : Fin n → ℝ) : esymm n lam = ∏ i : Fin n, lam i := by
  have hpc : (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} := by
    simpa [Finset.card_fin] using Finset.powersetCard_self (Finset.univ : Finset (Fin n))
  rw [esymm_def, hpc, Finset.sum_singleton]

@[simp] theorem esymm_const_one {n : ℕ} (j : ℕ) :
    esymm j (fun _ : Fin n ↦ (1 : ℝ)) = (Nat.choose n j : ℝ) := by
  simp [esymm_def, Finset.card_powersetCard]

/-- Vanishing of `esymm j` when `j > n`. -/
theorem esymm_of_gt {n j : ℕ} (hj : n < j) (lam : Fin n → ℝ) : esymm j lam = 0 := by
  rw [esymm_def, Finset.powersetCard_eq_empty.mpr (by simpa using hj), Finset.sum_empty]

/-- Degree-`j` homogeneity of `esymm j` under uniform scalar multiplication. -/
theorem esymm_smul {n : ℕ} (j : ℕ) (c : ℝ) (lam : Fin n → ℝ) :
    esymm j (fun i ↦ c * lam i) = c ^ j * esymm j lam := by
  rw [esymm_def, esymm_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s hs ↦ by
    rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp hs).2]

/-- The $m$-th elementary symmetric polynomial with the $i$-th coordinate deleted:
$\sigma_m(\lambda \mid i) = \sum_{|t|=m,\, i \notin t} \prod_{r \in t} \lambda_r$. -/
def esymmDel {n : ℕ} (m : ℕ) (lam : Fin n → ℝ) (i : Fin n) : ℝ :=
  ((Finset.univ.erase i).powersetCard m).sum fun t ↦ t.prod lam

/-- Definitional unfolding of `esymmDel`. -/
theorem esymmDel_def {n : ℕ} (m : ℕ) (lam : Fin n → ℝ) (i : Fin n) :
    esymmDel m lam i = ((Finset.univ.erase i).powersetCard m).sum fun t ↦ t.prod lam := rfl

@[simp] theorem esymmDel_zero {n : ℕ} (lam : Fin n → ℝ) (i : Fin n) :
    esymmDel 0 lam i = 1 := by simp [esymmDel_def]

/-- Definitional equality between `esymmDel` and `TauCeti.PDE.esymmErase`. -/
theorem esymmDel_eq_esymmErase {n : ℕ} (m : ℕ) (lam : Fin n → ℝ) (i : Fin n) :
    esymmDel m lam i = TauCeti.PDE.esymmErase m lam i := rfl

/-- Agreement between `esymm j lam` and `TauCeti.PDE.elemSymmMatrix j (Matrix.diagonal lam)`. -/
theorem esymm_eq_elemSymmMatrix_diagonal {n : ℕ} (j : ℕ) (lam : Fin n → ℝ) :
    esymm j lam = TauCeti.PDE.elemSymmMatrix j (Matrix.diagonal lam) := by
  rw [← Complex.hermitianElemSymm_map_ofReal,
    show (Matrix.diagonal lam).map Complex.ofReal = Matrix.diagonal (fun i ↦ (lam i : ℂ)) from by
      ext i j; by_cases h : i = j <;> simp [h],
    Complex.hermitianElemSymm_diagonal, esymm_def]

/-- The open Gårding cone $\Gamma_k = \{\lambda \in \mathbb{R}^n : \sigma_j(\lambda) > 0\
\forall\, 1 \le j \le k\}$. -/
def GardingCone (n k : ℕ) : Set (Fin n → ℝ) := {lam | ∀ j ∈ Finset.Icc 1 k, 0 < esymm j lam}

/-- Definitional unfolding of `GardingCone`. -/
theorem gardingCone_def (n k : ℕ) :
    GardingCone n k = {lam | ∀ j ∈ Finset.Icc 1 k, 0 < esymm j lam} := rfl

@[simp, grind =] theorem mem_gardingCone_iff {n k : ℕ} {lam : Fin n → ℝ} :
    lam ∈ GardingCone n k ↔ ∀ j ∈ Finset.Icc 1 k, 0 < esymm j lam := Iff.rfl

/-- Bridge between `GardingCone n k` and `TauCeti.PDE.IsStrictKAdmPV k (Matrix.diagonal lam)`. -/
theorem mem_gardingCone_iff_isStrictKAdmPV {n k : ℕ} {lam : Fin n → ℝ} :
    lam ∈ GardingCone n k ↔ TauCeti.PDE.IsStrictKAdmPV k (Matrix.diagonal lam) := by
  rw [mem_gardingCone_iff, TauCeti.PDE.pv_isStrictKAdm_iff]
  refine ⟨fun h ↦ ⟨Matrix.isHermitian_diagonal_of_self_adjoint _ rfl, fun j hj1 hjk ↦ ?_⟩,
    fun h j hj ↦ ?_⟩
  · rw [← esymm_eq_elemSymmMatrix_diagonal]; exact h j (Finset.mem_Icc.mpr ⟨hj1, hjk⟩)
  · rw [esymm_eq_elemSymmMatrix_diagonal]
    exact h.2 j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2

/-- The all-ones vector lies in `GardingCone n k` whenever `k ≤ n`. -/
theorem const_one_mem_gardingCone {n k : ℕ} (hk : k ≤ n) :
    (fun _ : Fin n ↦ (1 : ℝ)) ∈ GardingCone n k := fun j hj ↦ by
  rw [esymm_const_one]; exact Nat.cast_pos.mpr (Nat.choose_pos ((Finset.mem_Icc.mp hj).2.trans hk))

/-- Monotonicity of Gårding cones: `k₁ ≤ k₂ → Γ_{k₂} ⊆ Γ_{k₁}`. -/
theorem gardingCone_mono {n k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    GardingCone n k₂ ⊆ GardingCone n k₁ := fun _ hlam j hj ↦
  hlam j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans h⟩)

/-- Strict positivity of the deleted Newton coefficients `esymmDel (k - 1) lam i > 0` for
`lam ∈ GardingCone n k` and `1 ≤ k ≤ n`. -/
theorem esymmDel_pos_of_mem_gardingCone {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {lam : Fin n → ℝ} (hlam : lam ∈ GardingCone n k) (i : Fin n) :
    0 < esymmDel (k - 1) lam i := by
  rw [esymmDel_eq_esymmErase]
  exact TauCeti.PDE.esymmErase_pos_of_strict hk1 hkn
    (mem_gardingCone_iff_isStrictKAdmPV.mp hlam) i k hk1 le_rfl

/-- Alias of `esymmDel_pos_of_mem_gardingCone` stated in terms of `TauCeti.PDE.esymmErase`. -/
theorem esymmErase_pos_of_mem_gardingCone {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {lam : Fin n → ℝ} (hlam : lam ∈ GardingCone n k) (i : Fin n) :
    0 < TauCeti.PDE.esymmErase (k - 1) lam i := esymmDel_pos_of_mem_gardingCone hk1 hkn hlam i

/-- At `k = n`, `GardingCone n n` equals the positive orthant `{λ | ∀ i, 0 < λ i}`. -/
theorem mem_gardingCone_self_iff {n : ℕ} {lam : Fin n → ℝ} :
    lam ∈ GardingCone n n ↔ ∀ i : Fin n, 0 < lam i := by
  refine ⟨fun hlam i ↦ ?_, fun hpos j hj ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Fin.elim0 i
    · have hpos_det : 0 < ∏ j : Fin n, lam j := by
        simpa only [esymm_self] using hlam n (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)
      have hcard : (Finset.univ.erase i).card = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      have her : esymmDel (n - 1) lam i = ∏ j ∈ Finset.univ.erase i, lam j := by
        rw [esymmDel_def, ← hcard, Finset.powersetCard_self, Finset.sum_singleton]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← her] at hpos_det
      exact pos_of_mul_pos_left hpos_det (esymmDel_pos_of_mem_gardingCone hn le_rfl hlam i).le
  · rw [esymm_def]
    exact Finset.sum_pos (fun s _ ↦ Finset.prod_pos fun i _ ↦ hpos i) <| by
      rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.powersetCard_eq_empty]
      simpa using Nat.not_lt_of_ge (Finset.mem_Icc.mp hj).2

/-- Addition preserves `GardingCone n k` (`k ≤ n`). -/
theorem add_mem_gardingCone {n k : ℕ} (hkn : k ≤ n) {lam μ : Fin n → ℝ}
    (hlam : lam ∈ GardingCone n k) (hμ : μ ∈ GardingCone n k) :
    (fun i ↦ lam i + μ i) ∈ GardingCone n k := by
  rw [mem_gardingCone_iff_isStrictKAdmPV,
    show Matrix.diagonal (fun i ↦ lam i + μ i) = Matrix.diagonal lam + Matrix.diagonal μ from by
      ext i j; by_cases h : i = j <;> simp [h]]
  exact (mem_gardingCone_iff_isStrictKAdmPV.mp hlam).add hkn
    (mem_gardingCone_iff_isStrictKAdmPV.mp hμ)

/-- Positive scalar multiplication preserves `GardingCone n k`. -/
theorem smul_mem_gardingCone {n k : ℕ} {c : ℝ} (hc : 0 < c) {lam : Fin n → ℝ}
    (hlam : lam ∈ GardingCone n k) : (fun i ↦ c * lam i) ∈ GardingCone n k := fun j hj ↦ by
  rw [esymm_smul]; exact mul_pos (pow_pos hc j) (hlam j hj)

/-- Convexity of the open Gårding cone `GardingCone n k` (`k ≤ n`). -/
theorem convex_gardingCone {n k : ℕ} (hkn : k ≤ n) : Convex ℝ (GardingCone n k) := by
  intro lam hlam μ hμ a b ha hb hab
  rcases ha.eq_or_lt with rfl | ha_pos
  · rw [zero_add] at hab; subst hab; simpa using hμ
  · rcases hb.eq_or_lt with rfl | hb_pos
    · rw [add_zero] at hab; subst hab; simpa using hlam
    · exact add_mem_gardingCone hkn (smul_mem_gardingCone ha_pos hlam)
        (smul_mem_gardingCone hb_pos hμ)

/-- Non-vacuity witness: `(2, -1) ∈ Γ₁(ℝ²)` separates `GardingCone 2 1` from `GardingCone 2 2`. -/
theorem witness_mem_gardingCone_two_one : ![(2 : ℝ), -1] ∈ GardingCone 2 1 := fun j hj ↦ by
  have hj1 : j = 1 := by rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩; omega
  subst hj1; rw [esymm_one, Fin.sum_univ_two]; norm_num

/-- Negative witness: `(2, -1) ∉ Γ₂(ℝ²)` because `σ₂(2, -1) = -2 ≤ 0`. -/
theorem witness_notMem_gardingCone_two_two : ![(2 : ℝ), -1] ∉ GardingCone 2 2 := fun h ↦ by
  have h2 := h 2 (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  rw [esymm_self, Fin.prod_univ_two] at h2; norm_num at h2

/-- Positive witness: `(2, 3) ∈ Γ₂(ℝ²)`. -/
theorem witness_mem_gardingCone_two_two : ![(2 : ℝ), 3] ∈ GardingCone 2 2 :=
  mem_gardingCone_self_iff.mpr fun i ↦ by fin_cases i <;> norm_num

/-- Negative witness: `(-1, -1) ∉ Γ₁(ℝ²)`. -/
theorem witness_notMem_gardingCone_two_one : ![(-1 : ℝ), -1] ∉ GardingCone 2 1 := fun h ↦ by
  have h1 := h 1 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
  rw [esymm_one, Fin.sum_univ_two] at h1; norm_num at h1

end GardingCone

/-! ### Part 2: Diagonal Multilinear Wedge Algebra -/

section DiagonalAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

private abbrev mulWedge {a b : ℕ} (α : V [⋀^Fin a]→L[ℝ] ℝ) (β : V [⋀^Fin b]→L[ℝ] ℝ) :
    V [⋀^Fin (a + b)]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousLinearMap.mul ℝ ℝ).continuous₂ α β

private lemma pairedWedge_castAlt_right_apply {a b b' : ℕ} (h : b = b')
    (α : V [⋀^Fin a]→L[ℝ] ℝ) (β : V [⋀^Fin b]→L[ℝ] ℝ) (v : Fin (a + b') → V) :
    mulWedge α (castAlt h β) v = mulWedge α β (v ∘ Fin.cast (congrArg (a + ·) h)) := by
  subst h; rfl

private lemma pairedWedge_castAlt_left_apply {a a' b : ℕ} (h : a = a')
    (α : V [⋀^Fin a]→L[ℝ] ℝ) (β : V [⋀^Fin b]→L[ℝ] ℝ) (v : Fin (a' + b) → V) :
    mulWedge (castAlt h α) β v = mulWedge α β (v ∘ Fin.cast (congrArg (· + b) h)) := by
  subst h; rfl

private lemma pairedWedge_assoc_mul {a b c d : ℕ} (h1 : a + (b + c) = d) (h2 : a + b + c = d)
    (A : V [⋀^Fin a]→L[ℝ] ℝ) (B : V [⋀^Fin b]→L[ℝ] ℝ) (C : V [⋀^Fin c]→L[ℝ] ℝ)
    (u : Fin d → V) :
    mulWedge (mulWedge A B) C (u ∘ Fin.cast h2) = mulWedge A (mulWedge B C) (u ∘ Fin.cast h1) := by
  rw [ContinuousAlternatingMap.pairedWedge_assoc (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (ContinuousLinearMap.mul ℝ ℝ).continuous₂
    (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (ContinuousLinearMap.mul ℝ ℝ).continuous₂
    (fun x y z ↦ by simp [mul_assoc])]
  congr 1

private lemma pairedWedge_assoc_wedgePow {a b c c' d : ℕ} (hc : c = c')
    (h1 : a + (b + 2 * c) = d) (h2 : a + b + 2 * c' = d)
    (A : V [⋀^Fin a]→L[ℝ] ℝ) (B : V [⋀^Fin b]→L[ℝ] ℝ) (σ : V [⋀^Fin 2]→L[ℝ] ℝ)
    (u : Fin d → V) :
    mulWedge (mulWedge A B) (σ.wedgePow c') (u ∘ Fin.cast h2) =
      mulWedge A (mulWedge B (σ.wedgePow c)) (u ∘ Fin.cast h1) := by
  subst hc; exact pairedWedge_assoc_mul h1 h2 A B (σ.wedgePow c) u

private lemma sum_mul_powersetCard_erase {α : Type*} [DecidableEq α] (s : Finset α)
    (lam : α → ℝ) (j : ℕ) :
    ∑ i ∈ s, lam i * ∑ t ∈ (s.erase i).powersetCard j, ∏ r ∈ t, lam r =
      ((j + 1 : ℕ) : ℝ) * ∑ u ∈ s.powersetCard (j + 1), ∏ r ∈ u, lam r := by
  have h1 : ∀ i ∈ s, lam i * ∑ t ∈ (s.erase i).powersetCard j, ∏ r ∈ t, lam r =
      ∑ u ∈ (s.powersetCard (j + 1)).filter (i ∈ ·), ∏ r ∈ u, lam r := fun i hi ↦ by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun t _ ↦ insert i t) ?_ ?_ ?_ ?_
    · intro t ht; rcases Finset.mem_powersetCard.mp ht with ⟨hs, hc⟩
      have hnt : i ∉ t := fun h ↦ (Finset.notMem_erase i s) (hs h)
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.insert_subset hi (hs.trans (Finset.erase_subset i s)),
          by rw [Finset.card_insert_of_notMem hnt, hc]⟩, Finset.mem_insert_self i t⟩
    · intro t₁ h₁ t₂ h₂ heq
      have hn₁ : i ∉ t₁ := fun h ↦ (Finset.notMem_erase i s) ((Finset.mem_powersetCard.mp h₁).1 h)
      have hn₂ : i ∉ t₂ := fun h ↦ (Finset.notMem_erase i s) ((Finset.mem_powersetCard.mp h₂).1 h)
      simpa [Finset.erase_insert hn₁, Finset.erase_insert hn₂] using
        congrArg (fun u : Finset α ↦ u.erase i) heq
    · intro u hu; rcases Finset.mem_filter.mp hu with ⟨hup, hiu⟩
      rcases Finset.mem_powersetCard.mp hup with ⟨hs, hc⟩
      exact ⟨u.erase i, Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase i hs,
        by rw [Finset.card_erase_of_mem hiu, hc]; simp⟩, Finset.insert_erase hiu⟩
    · intro t ht
      have hnt : i ∉ t := fun h ↦ (Finset.notMem_erase i s) ((Finset.mem_powersetCard.mp ht).1 h)
      rw [Finset.prod_insert hnt]
  rw [Finset.sum_congr rfl h1]; simp_rw [Finset.sum_filter]; rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    show s.filter (fun i ↦ i ∈ u) = u from by
      ext i; simp only [Finset.mem_filter]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨(Finset.mem_powersetCard.mp hu).1 h, h⟩⟩,
    (Finset.mem_powersetCard.mp hu).2]

private lemma wedgePow_succ_left (α : V [⋀^Fin 2]→L[ℝ] ℝ) (j : ℕ) :
    α.wedgePow (j + 1) =
      castAlt (by omega : 2 + 2 * j = 2 * (j + 1)) (mulWedge α (α.wedgePow j)) := by
  ext v
  rw [ContinuousAlternatingMap.wedgePow_succ,
    ContinuousAlternatingMap.pairedWedge_comm (ContinuousLinearMap.mul ℝ ℝ).continuous₂
      (fun x y ↦ mul_comm x y), castAlt_apply,
    show (-1 : ℝ) ^ (2 * j * 2) = 1 from Even.neg_one_pow ⟨2 * j, by ring⟩, one_smul]

/-- Master diagonal mixed wedge formula: evaluating `β ∧ α^j ∧ σ^{m - j}` on `interleave b` when
`α` has diagonal entries `lam` and `σ` has diagonal entries `1` equals
`j! * (m - j)! * ∑ i, esymmDel j lam i * β(e_i, J e_i)`. -/
private theorem pairedWedge_mixed_interleave [FiniteDimensional ℝ V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] :
    ∀ (j m : ℕ) (hjm : j ≤ m) (b : Module.Basis (Fin (m + 1) × Fin 2) ℝ V)
      (β : V [⋀^Fin 2]→L[ℝ] ℝ) {α σ : V [⋀^Fin 2]→L[ℝ] ℝ} {lam : Fin (m + 1) → ℝ},
      IsDiagTwoForm b α lam → IsDiagTwoForm b σ (fun _ ↦ 1) →
      mulWedge β (mulWedge (α.wedgePow j) (σ.wedgePow (m - j)))
          (interleave b ∘ Fin.cast (by omega : 2 + (2 * j + 2 * (m - j)) = 2 * (m + 1))) =
        (j.factorial : ℝ) * ((m - j).factorial : ℝ) *
          ∑ i : Fin (m + 1), esymmDel j lam i * β ![b (i, 0), b (i, 1)] := by
  intro j; induction j generalizing V with
  | zero =>
    intro m _ b β α σ lam _ hσ
    have h0 : mulWedge (α.wedgePow 0) (σ.wedgePow (m - 0)) =
        castAlt (by omega : 2 * m = 2 * 0 + 2 * (m - 0)) (σ.wedgePow m) := by
      ext w; rw [ContinuousAlternatingMap.pairedWedge_apply_zero_left]
      simp only [ContinuousLinearMap.mul_apply', ContinuousAlternatingMap.wedgePow_zero_apply,
        one_mul, castAlt_apply]; rfl
    rw [h0, pairedWedge_castAlt_right_apply]
    have hc : (interleave b ∘ Fin.cast (by omega : 2 + (2 * 0 + 2 * (m - 0)) = 2 * (m + 1))) ∘
        Fin.cast (congrArg (2 + ·) (by omega : 2 * m = 2 * 0 + 2 * (m - 0))) =
        interleave b ∘ Fin.cast (by omega : 2 + 2 * m = 2 * (m + 1)) := funext fun _ ↦ by simp
    rw [hc, pairedWedge_wedgePow_apply_interleave_of_isDiag b β hσ]; simp
  | succ j ih =>
    intro m hjm b β α σ lam hα hσ
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    let C := mulWedge (α.wedgePow j) (σ.wedgePow (m' - j))
    let Ω : V [⋀^Fin (2 * (m' + 1))]→L[ℝ] ℝ :=
      castAlt (by omega : 2 + (2 * j + 2 * (m' - j)) = 2 * (m' + 1)) (mulWedge β C)
    have hreassoc :
        mulWedge β (mulWedge (α.wedgePow (j + 1)) (σ.wedgePow (m' + 1 - (j + 1))))
            (interleave b ∘ Fin.cast (by omega :
              2 + (2 * (j + 1) + 2 * (m' + 1 - (j + 1))) = 2 * (m' + 1 + 1))) =
          mulWedge α Ω
            (interleave b ∘ Fin.cast (by omega : 2 + 2 * (m' + 1) = 2 * (m' + 1 + 1))) := by
      have hB : mulWedge (α.wedgePow (j + 1)) (σ.wedgePow (m' + 1 - (j + 1))) =
          castAlt (by omega : 2 + (2 * j + 2 * (m' - j)) =
            2 * (j + 1) + 2 * (m' + 1 - (j + 1))) (mulWedge α C) := by
        ext v; rw [wedgePow_succ_left, pairedWedge_castAlt_left_apply, castAlt_apply]
        exact pairedWedge_assoc_wedgePow (Nat.succ_sub_succ m' j).symm
          (by omega) (by omega) α (α.wedgePow j) σ v
      have hcomm : mulWedge β α = mulWedge α β := by
        ext v
        rw [ContinuousAlternatingMap.pairedWedge_comm (ContinuousLinearMap.mul ℝ ℝ).continuous₂
          (fun x y ↦ mul_comm x y), show (-1 : ℝ) ^ (2 * 2) = 1 by norm_num, one_smul]; congr 1
      rw [hB, pairedWedge_castAlt_right_apply]
      have hc1 : (interleave b ∘ Fin.cast (by omega :
          2 + (2 * (j + 1) + 2 * (m' + 1 - (j + 1))) = 2 * (m' + 1 + 1))) ∘
          Fin.cast (congrArg (2 + ·) (by omega :
            2 + (2 * j + 2 * (m' - j)) = 2 * (j + 1) + 2 * (m' + 1 - (j + 1)))) =
          interleave b ∘ Fin.cast (by omega : 2 + (2 + (2 * j + 2 * (m' - j))) = 2 * (m' + 1 + 1))
          := funext fun _ ↦ by simp
      rw [hc1, ← pairedWedge_assoc_mul (by omega) (by omega) β α C (interleave b), hcomm,
        pairedWedge_assoc_mul (by omega) (by omega) α β C (interleave b)]
      dsimp only [Ω]; rw [pairedWedge_castAlt_right_apply]; congr 1
    rw [hreassoc, pairedWedge_isDiag_apply_interleave b hα Ω]
    have hterm (i : Fin (m' + 1 + 1)) :
        Ω (interleave fun p : Fin (m' + 1) × Fin 2 ↦ b (i.succAbove p.1, p.2)) =
          (j.factorial : ℝ) * ((m' - j).factorial : ℝ) *
            ∑ q ∈ Finset.univ.erase i,
              (((Finset.univ.erase i).erase q).powersetCard j).sum (fun t ↦ t.prod lam) *
                β ![b (q, 0), b (q, 1)] := by
      let f : Fin (m' + 1) × Fin 2 → Fin (m' + 1 + 1) × Fin 2 := fun p ↦ (i.succAbove p.1, p.2)
      let W := Submodule.span ℝ (Set.range (b ∘ f))
      have hli : LinearIndependent ℝ (b ∘ f) :=
        b.linearIndependent.comp f fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by
          simp only [f, Prod.mk.injEq] at h; exact Prod.ext (i.succAbove_right_injective h.1) h.2
      let bW : Module.Basis (Fin (m' + 1) × Fin 2) ℝ W := Module.Basis.span hli
      let inc : W →L[ℝ] V := W.subtype.toContinuousLinearMap
      have hinc (p : Fin (m' + 1) × Fin 2) : inc (bW p) = b (i.succAbove p.1, p.2) :=
        congrArg Subtype.val (Module.Basis.span_apply hli p)
      have hpair (η : V [⋀^Fin 2]→L[ℝ] ℝ) (u v : W) :
          η.compContinuousLinearMap inc ![u, v] = η ![inc u, inc v] := by
        rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
        congr 1; funext a; fin_cases a <;> rfl
      have hdiag (η : V [⋀^Fin 2]→L[ℝ] ℝ) (ν : Fin (m' + 1 + 1) → ℝ) (hη : IsDiagTwoForm b η ν) :
          IsDiagTwoForm bW (η.compContinuousLinearMap inc) (ν ∘ i.succAbove) :=
        ⟨fun _ _ ↦ by rw [hpair, hinc, hinc]; exact hη.1 _ _,
          fun _ _ ↦ by rw [hpair, hinc, hinc]; exact hη.2.1 _ _,
          fun r₁ r₂ ↦ by
            rw [hpair, hinc, hinc, hη.2.2]
            simp only [show i.succAbove r₁ = i.succAbove r₂ ↔ r₁ = r₂ from
              ⟨fun h ↦ i.succAbove_right_injective h, congrArg _⟩, Function.comp_apply]⟩
      have hlhs : Ω (interleave fun p : Fin (m' + 1) × Fin 2 ↦ b (i.succAbove p.1, p.2)) =
          mulWedge (β.compContinuousLinearMap inc)
            (mulWedge ((α.compContinuousLinearMap inc).wedgePow j)
              ((σ.compContinuousLinearMap inc).wedgePow (m' - j)))
            (interleave bW ∘ Fin.cast (by omega : 2 + (2 * j + 2 * (m' - j)) = 2 * (m' + 1))) := by
        dsimp only [mulWedge]
        rw [← ContinuousAlternatingMap.wedgePow_compContinuousLinearMap,
          ← ContinuousAlternatingMap.wedgePow_compContinuousLinearMap,
          ← ContinuousAlternatingMap.pairedWedge_compContinuousLinearMap,
          ← ContinuousAlternatingMap.pairedWedge_compContinuousLinearMap,
          ContinuousAlternatingMap.compContinuousLinearMap_apply]
        simp only [Ω, C, castAlt_apply]; congr 1; funext r
        simp only [Function.comp_apply, interleave_apply, hinc]
      rw [hlhs, ih m' (by omega) bW (β.compContinuousLinearMap inc) (hdiag α lam hα)
        (hdiag σ (fun _ ↦ 1) hσ)]
      congr 1
      let emb : Fin (m' + 1) ↪ Fin (m' + 1 + 1) := ⟨i.succAbove, i.succAbove_right_injective⟩
      refine Finset.sum_bij (fun r _ ↦ i.succAbove r)
        (fun r _ ↦ Finset.mem_erase.mpr ⟨i.succAbove_ne r, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ i.succAbove_right_injective h)
        (fun q hq ↦ by
          obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hq).1
          exact ⟨r, Finset.mem_univ r, rfl⟩) (fun r _ ↦ ?_)
      congr 1
      · rw [esymmDel_def]
        have hmap : ((Finset.univ.erase r).map emb) =
            (Finset.univ.erase i).erase (i.succAbove r) := by
          ext x; simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true, emb,
            Function.Embedding.coeFn_mk]
          exact ⟨fun ⟨a, har, hax⟩ ↦ ⟨hax ▸ fun h ↦ har (i.succAbove_right_injective h),
            hax ▸ i.succAbove_ne a⟩, fun ⟨hxr, hxi⟩ ↦ by
              obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hxi
              exact ⟨a, fun h ↦ hxr (congrArg i.succAbove h), rfl⟩⟩
        rw [← hmap]
        refine Finset.sum_bij (fun t _ ↦ t.map emb) ?_ (fun _ _ _ _ h ↦ Finset.map_injective emb h)
          ?_ (fun t _ ↦ by rw [Finset.prod_map]; rfl)
        · intro t ht; rcases Finset.mem_powersetCard.mp ht with ⟨hs, hc⟩
          exact Finset.mem_powersetCard.mpr ⟨Finset.map_subset_map.mpr hs,
            by rw [Finset.card_map, hc]⟩
        · intro u hu; rcases Finset.mem_powersetCard.mp hu with ⟨hs, hc⟩
          let t := (Finset.univ.erase r).filter fun a ↦ emb a ∈ u
          have hm : t.map emb = u := by
            ext x; simp only [Finset.mem_map, Finset.mem_filter, t]
            exact ⟨fun ⟨a, ⟨_, hau⟩, hax⟩ ↦ hax ▸ hau, fun hxu ↦ by
              rcases Finset.mem_map.mp (hs hxu) with ⟨a, has, rfl⟩; exact ⟨a, ⟨has, hxu⟩, rfl⟩⟩
          exact ⟨t, Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _,
            by have := congrArg Finset.card hm; rw [Finset.card_map] at this; exact this.trans hc⟩,
            hm⟩
      · rw [hpair, hinc, hinc]
    simp_rw [hterm]
    let g (i q : Fin (m' + 1 + 1)) : ℝ :=
      (((Finset.univ.erase i).erase q).powersetCard j).sum (fun t ↦ t.prod lam)
    let βd (q : Fin (m' + 1 + 1)) : ℝ := β ![b (q, 0), b (q, 1)]
    have hswap : ∑ i, lam i * ∑ q ∈ Finset.univ.erase i, g i q * βd q =
        ((j + 1 : ℕ) : ℝ) * ∑ q, esymmDel (j + 1) lam q * βd q := by
      have hcomm_sum : ∑ i, lam i * ∑ q ∈ Finset.univ.erase i, g i q * βd q =
          ∑ q, (∑ i ∈ Finset.univ.erase q, lam i * g q i) * βd q := by
        have hfl (i) : lam i * ∑ q ∈ Finset.univ.erase i, g i q * βd q =
            ∑ q, if q ≠ i then lam i * (g i q * βd q) else 0 := by
          rw [Finset.mul_sum, ← Finset.sum_filter]; congr 1; ext q; simp [Finset.mem_erase]
        have hfr (q) : (∑ i ∈ Finset.univ.erase q, lam i * g q i) * βd q =
            ∑ i, if i ≠ q then lam i * g q i * βd q else 0 := by
          rw [Finset.sum_mul, ← Finset.sum_filter]; congr 1; ext i; simp [Finset.mem_erase]
        rw [Finset.sum_congr rfl fun i _ ↦ hfl i, Finset.sum_congr rfl fun q _ ↦ hfr q,
          Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases h : q = i
        · subst h; simp
        · simp only [h, ne_comm.mp h, ne_eq, not_false_eq_true, ↓reduceIte, g,
            Finset.erase_right_comm, mul_assoc]
      rw [hcomm_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [← mul_assoc]; congr 1; rw [esymmDel_def]
      exact sum_mul_powersetCard_erase (Finset.univ.erase q) lam j
    have hfactor : ∑ i, lam i * ((j.factorial : ℝ) * ((m' - j).factorial : ℝ) *
          ∑ q ∈ Finset.univ.erase i, g i q * βd q) =
        (j.factorial : ℝ) * ((m' - j).factorial : ℝ) *
          ∑ i, lam i * ∑ q ∈ Finset.univ.erase i, g i q * βd q := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfactor, hswap, Nat.succ_sub_succ, Nat.factorial_succ]; push_cast; ring

/-- Evaluating `(α^j ∧ σ^{n - j})` on `interleave b` gives `j! * (n - j)! * esymm j lam`. -/
private theorem pairedWedge_wedgePow_wedgePow_interleave [FiniteDimensional ℝ V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
    {n j : ℕ} (hjn : j ≤ n) (b : Module.Basis (Fin n × Fin 2) ℝ V)
    {α σ : V [⋀^Fin 2]→L[ℝ] ℝ} {lam : Fin n → ℝ}
    (hα : IsDiagTwoForm b α lam) (hσ : IsDiagTwoForm b σ (fun _ ↦ 1)) :
    mulWedge (α.wedgePow j) (σ.wedgePow (n - j))
        (interleave b ∘ Fin.cast (by omega : 2 * j + 2 * (n - j) = 2 * n)) =
      (j.factorial : ℝ) * ((n - j).factorial : ℝ) * esymm j lam := by
  rcases j with _ | j
  · rw [ContinuousAlternatingMap.pairedWedge_apply_zero_left]
    simp only [ContinuousLinearMap.mul_apply', ContinuousAlternatingMap.wedgePow_zero_apply,
      one_mul, Nat.factorial_zero, Nat.cast_one, esymm_zero, mul_one, Nat.sub_zero]
    have hdiag := wedgePow_apply_interleave_of_isDiag b hσ
    simp only [Finset.prod_const_one, mul_one] at hdiag
    rw [← hdiag]; congr 1
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hre : mulWedge (α.wedgePow (j + 1)) (σ.wedgePow (m + 1 - (j + 1)))
        (interleave b ∘ Fin.cast (by omega : 2 * (j + 1) + 2 * (m + 1 - (j + 1)) = 2 * (m + 1))) =
        mulWedge α (mulWedge (α.wedgePow j) (σ.wedgePow (m - j)))
          (interleave b ∘ Fin.cast (by omega : 2 + (2 * j + 2 * (m - j)) = 2 * (m + 1))) := by
      rw [wedgePow_succ_left, pairedWedge_castAlt_left_apply]
      have hcomp :
          (interleave b ∘ Fin.cast (by omega :
            2 * (j + 1) + 2 * (m + 1 - (j + 1)) = 2 * (m + 1))) ∘
            Fin.cast (congrArg (· + 2 * (m + 1 - (j + 1))) (by omega : 2 + 2 * j = 2 * (j + 1))) =
          interleave b ∘ Fin.cast (by omega :
            2 + 2 * j + 2 * (m + 1 - (j + 1)) = 2 * (m + 1)) := funext fun _ ↦ by simp
      rw [hcomp]
      exact pairedWedge_assoc_wedgePow (Nat.succ_sub_succ m j).symm
        (by omega) (by omega) α (α.wedgePow j) σ (interleave b)
    rw [hre, pairedWedge_mixed_interleave j m (by omega) b α hα hσ]
    have hsum : ∑ i : Fin (m + 1), esymmDel j lam i * α ![b (i, 0), b (i, 1)] =
        ((j + 1 : ℕ) : ℝ) * esymm (j + 1) lam := by
      have heq : ∀ i : Fin (m + 1), esymmDel j lam i * α ![b (i, 0), b (i, 1)] =
          lam i * esymmDel j lam i := fun i ↦ by
        rw [show α ![b (i, 0), b (i, 1)] = lam i by simpa using hα.2.2 i i, mul_comm]
      simp_rw [heq, esymmDel_def]; exact sum_mul_powersetCard_erase Finset.univ lam j
    rw [hsum, Nat.succ_sub_succ, Nat.factorial_succ]; push_cast; ring

end DiagonalAlgebra

/-! ### Part 3: Pointwise Top-Form Ratios, Wedge-Power Ratios, and Linearization -/

section WedgePowerRatios

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

private lemma wedgePow_apply_basis_ne_zero (hσ : σ.IsKahlerForm E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (x : M)
    (b : Module.Basis (Fin (2 * n)) ℝ (TangentSpace 𝓘(ℝ, E) x)) :
    (σ.wedgePow n).1 x b ≠ 0 := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have hnR : Module.finrank ℝ E = 2 * n :=
    (_root_.finrank_real_of_complex E).trans (congrArg (2 * ·) hn)
  intro hz; apply hσ.isNondegenerate.volumeForm_apply_ne_zero hnR x; ext v
  rw [ContinuousAlternatingMap.apply_eq_det_mul _ b v, SmoothTwoForm.volumeForm_apply,
    ← SmoothForm.wedgePow_apply, ContinuousAlternatingMap.smul_apply, hz, smul_zero, mul_zero]; rfl

/-- Pointwise ratio `η / σ^n` of any smooth top-degree form `η` on a Kähler manifold `(M, σ)`
(normalized as `(n!)⁻¹ * BandoMabuchi.topFormRatio hσ hn η`). -/
def kahlerFormRatio (hσ : σ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (η : SmoothForm 𝓘(ℝ, E) M ℝ (2 * n)) (x : M) : ℝ :=
  (n.factorial : ℝ)⁻¹ * TauCeti.BandoMabuchi.topFormRatio hσ hn η x

/-- Definitional unfolding of `kahlerFormRatio`. -/
theorem kahlerFormRatio_def (hσ : σ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (η : SmoothForm 𝓘(ℝ, E) M ℝ (2 * n)) (x : M) :
    kahlerFormRatio hσ hn η x =
      (n.factorial : ℝ)⁻¹ * TauCeti.BandoMabuchi.topFormRatio hσ hn η x := rfl

/-- Pointwise identity `η_x = kahlerFormRatio hσ hn η x • (σ^n)_x`. -/
theorem apply_eq_kahlerFormRatio_smul (hσ : σ.IsKahlerForm E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (η : SmoothForm 𝓘(ℝ, E) M ℝ (2 * n)) (x : M) :
    η.1 x = kahlerFormRatio hσ hn η x • (σ.wedgePow n).1 x := by
  have h1 := TauCeti.BandoMabuchi.topFormRatio_smul_volumeForm hσ hn η x
  have h2 : (σ.volumeForm n).1 x = ((n.factorial : ℝ)⁻¹) • (σ.wedgePow n).1 x := by
    rw [SmoothTwoForm.volumeForm_apply, SmoothForm.wedgePow_apply]
  rw [h1, h2, smul_smul, kahlerFormRatio_def]; congr 1; exact mul_comm _ _

/-- `kahlerFormRatio` is independent of the choice of real tangent basis at `x`. -/
theorem kahlerFormRatio_eq_div_of_basis (hσ : σ.IsKahlerForm E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (η : SmoothForm 𝓘(ℝ, E) M ℝ (2 * n)) (x : M)
    (c : Module.Basis (Fin (2 * n)) ℝ (TangentSpace 𝓘(ℝ, E) x)) :
    kahlerFormRatio hσ hn η x = η.1 x c / (σ.wedgePow n).1 x c := by
  have h := congrArg (fun A : TangentSpace 𝓘(ℝ, E) x [⋀^Fin (2 * n)]→L[ℝ] ℝ ↦ A c)
    (apply_eq_kahlerFormRatio_smul hσ hn η x)
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul] at h
  rw [h, mul_div_cancel_right₀ _ (wedgePow_apply_basis_ne_zero hσ hn x c)]

@[simp] theorem kahlerFormRatio_zero (hσ : σ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (x : M) : kahlerFormRatio hσ hn 0 x = 0 := by
  rw [kahlerFormRatio_eq_div_of_basis hσ hn _ x (SmoothTwoForm.IsKahler.stdTangentBasisAt hn x)]
  simp

@[simp] theorem kahlerFormRatio_self (hσ : σ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (x : M) : kahlerFormRatio hσ hn (σ.wedgePow n) x = 1 := by
  rw [kahlerFormRatio_eq_div_of_basis hσ hn _ x (SmoothTwoForm.IsKahler.stdTangentBasisAt hn x),
    div_self (wedgePow_apply_basis_ne_zero hσ hn x _)]

@[simp] theorem kahlerFormRatio_add (hσ : σ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (η₁ η₂ : SmoothForm 𝓘(ℝ, E) M ℝ (2 * n)) (x : M) :
    kahlerFormRatio hσ hn (η₁ + η₂) x =
      kahlerFormRatio hσ hn η₁ x + kahlerFormRatio hσ hn η₂ x := by
  simp only [kahlerFormRatio_eq_div_of_basis hσ hn _ x
    (SmoothTwoForm.IsKahler.stdTangentBasisAt hn x), Submodule.coe_add, Pi.add_apply,
    ContinuousAlternatingMap.add_apply, add_div]

@[simp] theorem kahlerFormRatio_smul (hσ : σ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (c : ℝ) (η : SmoothForm 𝓘(ℝ, E) M ℝ (2 * n)) (x : M) :
    kahlerFormRatio hσ hn (c • η) x = c * kahlerFormRatio hσ hn η x := by
  simp only [kahlerFormRatio_eq_div_of_basis hσ hn _ x
    (SmoothTwoForm.IsKahler.stdTangentBasisAt hn x), SmoothForm.smul_toRoughForm, Pi.smul_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, mul_div_assoc]

/-- The ratio `kahlerFormRatio hσ hn η` of any smooth `2n`-form `η` is smooth (`C^∞`). -/
theorem contMDiff_kahlerFormRatio (hσ : σ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (η : SmoothForm 𝓘(ℝ, E) M ℝ (2 * n)) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (kahlerFormRatio hσ hn η) :=
  contMDiff_const.mul (TauCeti.BandoMabuchi.contMDiff_topFormRatio hσ hn η)

/-- Smooth bundled function `C^∞(M, ℝ)` for `kahlerFormRatio`. -/
def kahlerFormRatioSmooth (hσ : σ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (η : SmoothForm 𝓘(ℝ, E) M ℝ (2 * n)) : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨kahlerFormRatio hσ hn η, contMDiff_kahlerFormRatio hσ hn η⟩

/-- Definitional unfolding of `kahlerFormRatioSmooth`. -/
theorem kahlerFormRatioSmooth_def (hσ : σ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (η : SmoothForm 𝓘(ℝ, E) M ℝ (2 * n)) :
    (kahlerFormRatioSmooth hσ hn η : M → ℝ) = kahlerFormRatio hσ hn η := rfl

@[simp, grind =] theorem kahlerFormRatioSmooth_apply (hσ : σ.IsKahlerForm E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (η : SmoothForm 𝓘(ℝ, E) M ℝ (2 * n)) (x : M) :
    kahlerFormRatioSmooth hσ hn η x = kahlerFormRatio hσ hn η x := rfl

/-- The top-degree form `α^j ∧ σ^{n - j}` cast to degree `2 * n` (for `j ≤ n`). -/
def wedgePowerTopForm (σ α : SmoothTwoForm 𝓘(ℝ, E) M) {n j : ℕ} (hjn : j ≤ n) :
    SmoothForm 𝓘(ℝ, E) M ℝ (2 * n) :=
  LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
    (by omega : 2 * j + 2 * (n - j) = 2 * n)
    (SmoothForm.wedge (α.wedgePow j) (σ.wedgePow (n - j)))

omit [FiniteDimensional ℂ E] in
/-- Definitional unfolding of `wedgePowerTopForm`. -/
theorem wedgePowerTopForm_def (σ α : SmoothTwoForm 𝓘(ℝ, E) M) {n j : ℕ} (hjn : j ≤ n) :
    wedgePowerTopForm σ α hjn =
      LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
        (by omega : 2 * j + 2 * (n - j) = 2 * n)
        (SmoothForm.wedge (α.wedgePow j) (σ.wedgePow (n - j))) := rfl

/-- Pointwise wedge-power ratio $F_j(\alpha) = (\alpha^j \wedge \sigma^{n - j}) / \sigma^n$
(returning `0` when `j > n`). -/
def wedgePowerRatio (hσ : σ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (α : SmoothTwoForm 𝓘(ℝ, E) M) (j : ℕ) (x : M) : ℝ :=
  if hjn : j ≤ n then kahlerFormRatio hσ hn (wedgePowerTopForm σ α hjn) x else 0

/-- Definitional unfolding of `wedgePowerRatio`. -/
theorem wedgePowerRatio_def (hσ : σ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (α : SmoothTwoForm 𝓘(ℝ, E) M) (j : ℕ) (x : M) :
    wedgePowerRatio hσ hn α j x =
      if hjn : j ≤ n then kahlerFormRatio hσ hn (wedgePowerTopForm σ α hjn) x else 0 := rfl

/-- Evaluation of `wedgePowerRatio` when `j ≤ n`. -/
theorem wedgePowerRatio_of_le (hσ : σ.IsKahlerForm E) {n j : ℕ} (hn : Module.finrank ℂ E = n)
    (hjn : j ≤ n) (α : SmoothTwoForm 𝓘(ℝ, E) M) (x : M) :
    wedgePowerRatio hσ hn α j x = kahlerFormRatio hσ hn (wedgePowerTopForm σ α hjn) x := by
  simp [wedgePowerRatio_def, hjn]

/-- `wedgePowerRatio hσ hn α j` is smooth (`C^∞`) on `M`. -/
theorem contMDiff_wedgePowerRatio (hσ : σ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (α : SmoothTwoForm 𝓘(ℝ, E) M) (j : ℕ) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (wedgePowerRatio hσ hn α j) := by
  by_cases hjn : j ≤ n
  · rw [show wedgePowerRatio hσ hn α j = kahlerFormRatio hσ hn (wedgePowerTopForm σ α hjn) from
      funext fun x ↦ wedgePowerRatio_of_le hσ hn hjn α x]; exact contMDiff_kahlerFormRatio hσ hn _
  · rw [show wedgePowerRatio hσ hn α j = fun _ ↦ 0 from
      funext fun x ↦ by simp [wedgePowerRatio_def, hjn]]; exact contMDiff_const

/-- Diagonalized algebraic formula: in a simultaneous `σ`-unitary basis diagonalizing `α` with
eigenvalues `lam`, `wedgePowerRatio hσ hn α j x = esymm j lam / (Nat.choose n j : ℝ)`. -/
theorem wedgePowerRatio_eq_esymm_div_choose (hσ : σ.IsKahlerForm E) {n j : ℕ}
    (hn : Module.finrank ℂ E = n) (hjn : j ≤ n) (α : SmoothTwoForm 𝓘(ℝ, E) M) (x : M)
    (b : Module.Basis (Fin n × Fin 2) ℝ (TangentSpace 𝓘(ℝ, E) x)) {lam : Fin n → ℝ}
    (hσdiag : IsDiagTwoForm b (σ.1 x) (fun _ ↦ 1)) (hαdiag : IsDiagTwoForm b (α.1 x) lam) :
    wedgePowerRatio hσ hn α j x = esymm j lam / (Nat.choose n j : ℝ) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace 𝓘(ℝ, E)) x
  let bInt : Module.Basis (Fin (2 * n)) ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    b.reindex (finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2)))
  have hbInt : (bInt : Fin (2 * n) → TangentSpace 𝓘(ℝ, E) x) = interleave b :=
    funext fun r ↦ by simp [bInt, interleave_apply]
  rw [wedgePowerRatio_of_le hσ hn hjn, kahlerFormRatio_eq_div_of_basis hσ hn _ x bInt,
    wedgePowerTopForm_def, SmoothForm.cast_apply, SmoothForm.coe_wedge, RoughForm.wedge_def,
    RoughForm.wedgeWith_apply', SmoothForm.wedgePow_apply, SmoothForm.wedgePow_apply,
    SmoothForm.wedgePow_apply, hbInt, pairedWedge_wedgePow_wedgePow_interleave hjn b hαdiag hσdiag,
    wedgePow_apply_interleave_of_isDiag b hσdiag]
  simp only [Finset.prod_const_one, mul_one]
  have hchR : (Nat.choose n j : ℝ) * (j.factorial : ℝ) * ((n - j).factorial : ℝ) =
      (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
  rw [← hchR]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j)),
    Nat.cast_ne_zero.mpr (Nat.choose_pos hjn).ne']

/-- For `j = 0`, `wedgePowerRatio hσ hn α 0 = fun _ ↦ 1`. -/
@[simp] theorem wedgePowerRatio_zero (hσ : σ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (α : SmoothTwoForm 𝓘(ℝ, E) M) : wedgePowerRatio hσ hn α 0 = fun _ ↦ 1 := by
  funext x; rw [wedgePowerRatio_of_le hσ hn (Nat.zero_le n)]
  have htop : wedgePowerTopForm σ α (Nat.zero_le n) = σ.wedgePow n := by
    ext y v
    rw [wedgePowerTopForm_def, SmoothForm.cast_apply, SmoothForm.coe_wedge, RoughForm.wedge_def,
      RoughForm.wedgeWith_apply', SmoothForm.wedgePow_apply, SmoothForm.wedgePow_apply,
      ContinuousAlternatingMap.pairedWedge_apply_zero_left]
    simp only [ContinuousLinearMap.mul_apply', ContinuousAlternatingMap.wedgePow_zero_apply,
      one_mul, SmoothForm.wedgePow_apply]; rfl
  rw [htop, kahlerFormRatio_self]

/-- For `α = σ` and `j ≤ n`, `wedgePowerRatio hσ hn σ j = fun _ ↦ 1` (`F_j(ω) = 1`). -/
@[simp] theorem wedgePowerRatio_self (hσ : σ.IsKahlerForm E) {n j : ℕ} (hn : Module.finrank ℂ E = n)
    (hjn : j ≤ n) : wedgePowerRatio hσ hn σ j = fun _ ↦ 1 := by
  funext x; let _ := kahlerRiemannianBundle hσ
  obtain ⟨b, _, _, hσdiag, _, _⟩ := exists_unitaryBasis_isDiag hσ hn hσ.invariant x
  rw [wedgePowerRatio_eq_esymm_div_choose hσ hn hjn σ x b.toBasis hσdiag hσdiag, esymm_const_one,
    div_self (Nat.cast_ne_zero.mpr (Nat.choose_pos hjn).ne')]

/-- For `j = 1` and a `J_M`-invariant `α` with `0 < n`,
`wedgePowerRatio hσ hn α 1 x = (n : ℝ)⁻¹ * kahlerTrace hσ α x`. -/
theorem wedgePowerRatio_one (hσ : σ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (hn0 : 0 < n) {α : SmoothTwoForm 𝓘(ℝ, E) M}
    (hα : α.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M)) (x : M) :
    wedgePowerRatio hσ hn α 1 x = (n : ℝ)⁻¹ * kahlerTrace hσ α x := by
  let _ := kahlerRiemannianBundle hσ
  obtain ⟨b, lam, hbJ, hσdiag, hαdiag, _⟩ := exists_unitaryBasis_isDiag hσ hn hα x
  rw [wedgePowerRatio_eq_esymm_div_choose hσ hn hn0 α x b.toBasis hσdiag hαdiag, esymm_one,
    Nat.choose_one_right, kahlerTrace_eq_sum_unitary hσ hα x b hbJ]
  have hsum : ∑ i : Fin n, α.eval₂ x (b (i, 0)) (b (i, 1)) = ∑ i : Fin n, lam i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [SmoothBundleForm.eval₂_apply]; simpa using hαdiag.2.2 i i
  rw [hsum, div_eq_inv_mul]

/-- For `j = n`, `wedgePowerRatio hσ hn α n x = hσ.maRatio α hn x`. -/
theorem wedgePowerRatio_n_eq_maRatio (hσ : σ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (α : SmoothTwoForm 𝓘(ℝ, E) M) (x : M) :
    wedgePowerRatio hσ hn α n x = hσ.maRatio α hn x := by
  rw [wedgePowerRatio_of_le hσ hn le_rfl]
  have htop : wedgePowerTopForm σ α (le_refl n) = α.wedgePow n := by
    ext y v
    rw [wedgePowerTopForm_def, SmoothForm.cast_apply, SmoothForm.coe_wedge, RoughForm.wedge_def,
      RoughForm.wedgeWith_apply', SmoothForm.wedgePow_apply, SmoothForm.wedgePow_apply]
    have haux : ∀ (d : ℕ) (hd : 2 * n + 2 * d = 2 * n), d = 0 →
        mulWedge ((α.1 y).wedgePow n) ((σ.1 y).wedgePow d) (v ∘ Fin.cast hd) =
          (α.1 y).wedgePow n v := by
      rintro d hd rfl
      rw [ContinuousAlternatingMap.pairedWedge_apply_zero_right]
      simp only [ContinuousLinearMap.mul_apply', ContinuousAlternatingMap.wedgePow_zero_apply,
        mul_one]; congr 1
    exact haux (n - n) _ (Nat.sub_self n)
  let c := SmoothTwoForm.IsKahler.stdTangentBasisAt hn x
  rw [htop, kahlerFormRatio_eq_div_of_basis hσ hn _ x c, hσ.maRatio_eq_div_of_basis α hn x c]
  simp only [SmoothTwoForm.volumeForm_apply, ← SmoothForm.wedgePow_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  exact (mul_div_mul_left _ _ (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)))).symm

/-- The mixed top-degree form `β ∧ α^{k - 1} ∧ σ^{n - k}` cast to degree `2 * n`. -/
def mixedWedgeTopForm (σ β α : SmoothTwoForm 𝓘(ℝ, E) M) {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) : SmoothForm 𝓘(ℝ, E) M ℝ (2 * n) :=
  LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
    (by omega : 2 + (2 * (k - 1) + 2 * (n - k)) = 2 * n)
    (SmoothForm.wedge β (SmoothForm.wedge (α.wedgePow (k - 1)) (σ.wedgePow (n - k))))

omit [FiniteDimensional ℂ E] in
/-- Definitional unfolding of `mixedWedgeTopForm`. -/
theorem mixedWedgeTopForm_def (σ β α : SmoothTwoForm 𝓘(ℝ, E) M) {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    mixedWedgeTopForm σ β α hk1 hkn =
      LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
        (by omega : 2 + (2 * (k - 1) + 2 * (n - k)) = 2 * n)
        (SmoothForm.wedge β (SmoothForm.wedge (α.wedgePow (k - 1)) (σ.wedgePow (n - k)))) := rfl

/-- Pointwise mixed wedge ratio `(β ∧ α^{k - 1} ∧ σ^{n - k}) / σ^n` (returning `0` outside
`1 ≤ k ≤ n`). -/
def mixedWedgeRatio (hσ : σ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (β α : SmoothTwoForm 𝓘(ℝ, E) M) (k : ℕ) (x : M) : ℝ :=
  if hk : 1 ≤ k ∧ k ≤ n then kahlerFormRatio hσ hn (mixedWedgeTopForm σ β α hk.1 hk.2) x else 0

/-- Definitional unfolding of `mixedWedgeRatio`. -/
theorem mixedWedgeRatio_def (hσ : σ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (β α : SmoothTwoForm 𝓘(ℝ, E) M) (k : ℕ) (x : M) :
    mixedWedgeRatio hσ hn β α k x =
      if hk : 1 ≤ k ∧ k ≤ n then
        kahlerFormRatio hσ hn (mixedWedgeTopForm σ β α hk.1 hk.2) x
      else 0 := rfl

/-- Evaluation of `mixedWedgeRatio` when `1 ≤ k` and `k ≤ n`. -/
theorem mixedWedgeRatio_of_mem (hσ : σ.IsKahlerForm E) {n k : ℕ} (hn : Module.finrank ℂ E = n)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (β α : SmoothTwoForm 𝓘(ℝ, E) M) (x : M) :
    mixedWedgeRatio hσ hn β α k x =
      kahlerFormRatio hσ hn (mixedWedgeTopForm σ β α hk1 hkn) x := by
  simp [mixedWedgeRatio_def, hk1, hkn]

/-- `mixedWedgeRatio hσ hn β α k` is smooth (`C^∞`) on `M`. -/
theorem contMDiff_mixedWedgeRatio (hσ : σ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (β α : SmoothTwoForm 𝓘(ℝ, E) M) (k : ℕ) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (mixedWedgeRatio hσ hn β α k) := by
  by_cases hk : 1 ≤ k ∧ k ≤ n
  · rw [show mixedWedgeRatio hσ hn β α k =
        kahlerFormRatio hσ hn (mixedWedgeTopForm σ β α hk.1 hk.2) from
      funext fun x ↦ mixedWedgeRatio_of_mem hσ hn hk.1 hk.2 β α x]
    exact contMDiff_kahlerFormRatio hσ hn _
  · rw [show mixedWedgeRatio hσ hn β α k = fun _ ↦ 0 from
      funext fun x ↦ by simp [mixedWedgeRatio_def, hk]]; exact contMDiff_const

/-- Diagonalized formula for `mixedWedgeRatio`: in a `σ`-unitary basis diagonalizing `α` with
eigenvalues `lam`, `mixedWedgeRatio hσ hn β α k x =
(1 / (k * Nat.choose n k)) * ∑ i, esymmDel (k - 1) lam i * β(e_i, J e_i)`. -/
theorem mixedWedgeRatio_eq_sum_esymmDel (hσ : σ.IsKahlerForm E) {n k : ℕ}
    (hn : Module.finrank ℂ E = n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (β α : SmoothTwoForm 𝓘(ℝ, E) M) (x : M)
    (b : Module.Basis (Fin n × Fin 2) ℝ (TangentSpace 𝓘(ℝ, E) x)) {lam : Fin n → ℝ}
    (hσdiag : IsDiagTwoForm b (σ.1 x) (fun _ ↦ 1)) (hαdiag : IsDiagTwoForm b (α.1 x) lam) :
    mixedWedgeRatio hσ hn β α k x =
      (1 / ((k : ℝ) * (Nat.choose n k : ℝ))) *
        ∑ i : Fin n, esymmDel (k - 1) lam i * β.eval₂ x (b (i, 0)) (b (i, 1)) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace 𝓘(ℝ, E)) x
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let bInt : Module.Basis (Fin (2 * (m + 1))) ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    b.reindex (finProdFinEquiv.trans (finCongr (Nat.mul_comm (m + 1) 2)))
  have hbInt : (bInt : Fin (2 * (m + 1)) → TangentSpace 𝓘(ℝ, E) x) = interleave b :=
    funext fun r ↦ by simp [bInt, interleave_apply]
  rw [mixedWedgeRatio_of_mem hσ hn hk1 hkn, kahlerFormRatio_eq_div_of_basis hσ hn _ x bInt,
    mixedWedgeTopForm_def, SmoothForm.cast_apply, SmoothForm.coe_wedge, SmoothForm.coe_wedge,
    RoughForm.wedge_def, RoughForm.wedge_def, RoughForm.wedgeWith_apply',
    RoughForm.wedgeWith_apply', SmoothForm.wedgePow_apply, SmoothForm.wedgePow_apply,
    SmoothForm.wedgePow_apply, hbInt]
  have hmix := pairedWedge_mixed_interleave (k - 1) m (by omega) b (β.1 x) hαdiag hσdiag
  have hnum : mulWedge (β.1 x) (mulWedge ((α.1 x).wedgePow (k - 1)) ((σ.1 x).wedgePow (m + 1 - k)))
      (interleave b ∘ Fin.cast (by omega : 2 + (2 * (k - 1) + 2 * (m + 1 - k)) = 2 * (m + 1))) =
      ((k - 1).factorial : ℝ) * ((m + 1 - k).factorial : ℝ) *
        ∑ i : Fin (m + 1), esymmDel (k - 1) lam i * (β.1 x) ![b (i, 0), b (i, 1)] := by
    have haux : ∀ (d : ℕ) (hd : 2 + (2 * (k - 1) + 2 * d) = 2 * (m + 1)), d = m - (k - 1) →
        mulWedge (β.1 x) (mulWedge ((α.1 x).wedgePow (k - 1)) ((σ.1 x).wedgePow d))
          (interleave b ∘ Fin.cast hd) = ((k - 1).factorial : ℝ) * (d.factorial : ℝ) *
            ∑ i : Fin (m + 1), esymmDel (k - 1) lam i * (β.1 x) ![b (i, 0), b (i, 1)] := by
      rintro d hd rfl; exact hmix
    exact haux (m + 1 - k) _ (by omega)
  rw [hnum, wedgePow_apply_interleave_of_isDiag b hσdiag]
  simp only [Finset.prod_const_one, mul_one, SmoothBundleForm.eval₂_apply]
  have hk_fac : (k : ℝ) * ((k - 1).factorial : ℝ) = (k.factorial : ℝ) := by
    exact_mod_cast Nat.mul_factorial_pred (by omega : k ≠ 0)
  have hchR : (Nat.choose (m + 1) k : ℝ) * (k.factorial : ℝ) * ((m + 1 - k).factorial : ℝ) =
      ((m + 1).factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  rw [← hchR, ← hk_fac]
  field_simp [Nat.cast_ne_zero.mpr (by omega : k ≠ 0),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 1)),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1 - k)),
    Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne']

/-- Helper top-form `β^r ∧ α^{k - r} ∧ σ^{n - k}` (returning `0` when `r > k`). -/
def mixedBinomTopForm (σ α β : SmoothTwoForm 𝓘(ℝ, E) M) {n k : ℕ} (hkn : k ≤ n) (r : ℕ) :
    SmoothForm 𝓘(ℝ, E) M ℝ (2 * n) :=
  if hrk : r ≤ k then
    LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
      (by omega : (2 * r + 2 * (k - r)) + 2 * (n - k) = 2 * n)
      (SmoothForm.wedge (SmoothForm.wedge (β.wedgePow r) (α.wedgePow (k - r))) (σ.wedgePow (n - k)))
  else 0

omit [FiniteDimensional ℂ E] in
/-- Definitional unfolding of `mixedBinomTopForm`. -/
theorem mixedBinomTopForm_def (σ α β : SmoothTwoForm 𝓘(ℝ, E) M) {n k : ℕ} (hkn : k ≤ n) (r : ℕ) :
    mixedBinomTopForm σ α β hkn r =
      if hrk : r ≤ k then
        LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
          (by omega : (2 * r + 2 * (k - r)) + 2 * (n - k) = 2 * n)
          (SmoothForm.wedge (SmoothForm.wedge (β.wedgePow r) (α.wedgePow (k - r)))
            (σ.wedgePow (n - k)))
      else 0 := rfl

omit [FiniteDimensional ℂ E] in
private lemma wedge_cast_left_apply {a a' b : ℕ} (h : a = a')
    (η₁ : SmoothForm 𝓘(ℝ, E) M ℝ a) (η₂ : SmoothForm 𝓘(ℝ, E) M ℝ b) (x : M)
    (v : Fin (a' + b) → TangentSpace 𝓘(ℝ, E) x) :
    (SmoothForm.wedge (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ) h η₁) η₂).1 x v =
      (SmoothForm.wedge η₁ η₂).1 x (v ∘ Fin.cast (congrArg (· + b) h)) := by subst h; rfl

omit [FiniteDimensional ℂ E] in
private lemma wedge_cast_right_apply {a b b' : ℕ} (h : b = b')
    (η₁ : SmoothForm 𝓘(ℝ, E) M ℝ a) (η₂ : SmoothForm 𝓘(ℝ, E) M ℝ b) (x : M)
    (v : Fin (a + b') → TangentSpace 𝓘(ℝ, E) x) :
    (SmoothForm.wedge η₁ (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ) h η₂)).1 x v =
      (SmoothForm.wedge η₁ η₂).1 x (v ∘ Fin.cast (congrArg (a + ·) h)) := by subst h; rfl

omit [FiniteDimensional ℂ E] in
private theorem wedgePow_add_smul_eq_sum {k : ℕ} (α β : SmoothTwoForm 𝓘(ℝ, E) M) (t : ℝ) :
    (α + t • β).wedgePow k =
      ∑ r ∈ Finset.range (k + 1), ((Nat.choose k r : ℝ) * t ^ r) •
        if hrk : r ≤ k then
          LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
            (by omega : 2 * r + 2 * (k - r) = 2 * k)
            (SmoothForm.wedge (β.wedgePow r) (α.wedgePow (k - r)))
        else 0 := by
  let T (m r : ℕ) : SmoothForm 𝓘(ℝ, E) M ℝ (2 * m) :=
    if hrm : r ≤ m then
      LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
        (by omega : 2 * r + 2 * (m - r) = 2 * m)
        (SmoothForm.wedge (β.wedgePow r) (α.wedgePow (m - r)))
    else 0
  change (α + t • β).wedgePow k =
    ∑ r ∈ Finset.range (k + 1), ((Nat.choose k r : ℝ) * t ^ r) • T k r
  induction k with
  | zero => ext x v; simp [T]
  | succ k ih =>
    rw [(α + t • β).wedgePow_succ, ih, map_add, map_sum, LinearMap.sum_apply, LinearMap.sum_apply]
    have hstep (r : ℕ) (hr : r ≤ k) :
        SmoothForm.wedge (T k r) α = T (k + 1) r ∧
          SmoothForm.wedge (T k r) β = T (k + 1) (r + 1) := by
      simp only [T, hr, show r ≤ k + 1 by omega, show r + 1 ≤ k + 1 by omega, ↓reduceDIte]
      refine ⟨?_, ?_⟩
      · have haux : ∀ (d : ℕ) (hd : 2 * r + 2 * d = 2 * (k + 1)), d = (k - r) + 1 →
            SmoothForm.wedge (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
              (by omega : 2 * r + 2 * (k - r) = 2 * k)
              (SmoothForm.wedge (β.wedgePow r) (α.wedgePow (k - r)))) α =
            LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ) hd
              (SmoothForm.wedge (β.wedgePow r) (α.wedgePow d)) := by
          rintro d hd rfl; ext x v
          rw [α.wedgePow_succ, SmoothForm.cast_apply, wedge_cast_left_apply,
            SmoothForm.wedge_assoc_apply]; congr 1
        exact haux (k + 1 - r) _ (by omega)
      · have hcomm : SmoothForm.wedge (α.wedgePow (k - r)) β =
            LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
              (by omega : 2 + 2 * (k - r) = 2 * (k - r) + 2)
              (SmoothForm.wedge β (α.wedgePow (k - r))) := by
          ext y w; have hc := SmoothForm.wedge_comm (α.wedgePow (k - r)) β y w
          rw [show (-1 : ℝ) ^ (2 * (k - r) * 2) = 1 from Even.neg_one_pow ⟨2 * (k - r), by ring⟩,
            one_smul] at hc; rw [hc, SmoothForm.cast_apply]
        have haux : ∀ (d : ℕ) (hd : 2 * (r + 1) + 2 * d = 2 * (k + 1)), d = k - r →
            SmoothForm.wedge (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
              (by omega : 2 * r + 2 * (k - r) = 2 * k)
              (SmoothForm.wedge (β.wedgePow r) (α.wedgePow (k - r)))) β =
            LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ) hd
              (SmoothForm.wedge (β.wedgePow (r + 1)) (α.wedgePow d)) := by
          rintro d hd rfl; ext x v
          rw [β.wedgePow_succ, SmoothForm.cast_apply, wedge_cast_left_apply,
            SmoothForm.wedge_assoc_apply, hcomm, wedge_cast_right_apply]
          exact (SmoothForm.wedge_assoc_apply (β.wedgePow r) β (α.wedgePow (k - r)) x
            (v ∘ Fin.cast hd)).symm
        exact haux (k + 1 - (r + 1)) _ (Nat.succ_sub_succ k r)
    have hA : ∑ r ∈ Finset.range (k + 1),
        (SmoothForm.wedge (((Nat.choose k r : ℝ) * t ^ r) • T k r)) α =
        ∑ r ∈ Finset.range (k + 1), ((Nat.choose k r : ℝ) * t ^ r) • T (k + 1) r :=
      Finset.sum_congr rfl fun r hr ↦ by
        rw [map_smul, LinearMap.smul_apply,
          (hstep r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))).1]
    have hB : ∑ r ∈ Finset.range (k + 1),
        (SmoothForm.wedge (((Nat.choose k r : ℝ) * t ^ r) • T k r)) (t • β) =
        ∑ r ∈ Finset.range (k + 1), ((Nat.choose k r : ℝ) * t ^ (r + 1)) • T (k + 1) (r + 1) :=
      Finset.sum_congr rfl fun r hr ↦ by
        rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul,
          (hstep r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))).2]; congr 1; rw [pow_succ]; ring
    rw [hA, hB, Finset.sum_range_succ' _ k, Finset.sum_range_succ _ k,
      Finset.sum_range_succ' _ (k + 1), Finset.sum_range_succ _ k]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.choose_succ_succ, Nat.cast_add,
      add_mul, add_smul, Finset.sum_add_distrib]; abel

/-- Polynomial expansion of `t ↦ wedgePowerRatio hσ hn (α + t • β) k x` in powers of `t`. -/
theorem wedgePowerRatio_add_smul_eq_sum (hσ : σ.IsKahlerForm E) {n k : ℕ}
    (hn : Module.finrank ℂ E = n) (hkn : k ≤ n)
    (α β : SmoothTwoForm 𝓘(ℝ, E) M) (t : ℝ) (x : M) :
    wedgePowerRatio hσ hn (α + t • β) k x =
      ∑ r ∈ Finset.range (k + 1), (Nat.choose k r : ℝ) * t ^ r *
        kahlerFormRatio hσ hn (mixedBinomTopForm σ α β hkn r) x := by
  have hform : wedgePowerTopForm σ (α + t • β) hkn =
      ∑ r ∈ Finset.range (k + 1), ((Nat.choose k r : ℝ) * t ^ r) •
        mixedBinomTopForm σ α β hkn r := by
    rw [wedgePowerTopForm_def, wedgePow_add_smul_eq_sum, map_sum, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [map_smul, LinearMap.smul_apply, map_smul]; congr 1
    simp only [hrk, ↓reduceDIte, mixedBinomTopForm_def]
    ext y v; rw [SmoothForm.cast_apply, SmoothForm.cast_apply, wedge_cast_left_apply]; congr 1
  rw [wedgePowerRatio_of_le hσ hn hkn, hform]
  have hsum : ∀ (s : Finset ℕ) (f : ℕ → SmoothForm 𝓘(ℝ, E) M ℝ (2 * n)),
      kahlerFormRatio hσ hn (∑ r ∈ s, f r) x =
        ∑ r ∈ s, kahlerFormRatio hσ hn (f r) x := fun s f ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, kahlerFormRatio_add, ih]
  rw [hsum]; exact Finset.sum_congr rfl fun r _ ↦ kahlerFormRatio_smul hσ hn _ _ x

/-- **First variation of the wedge-power ratio** (`eq:dTk-explicit`):
`HasDerivAt (fun t ↦ wedgePowerRatio hσ hn (α + t • β) k x) (k * mixedWedgeRatio hσ hn β α k x) 0`
for all `1 ≤ k ≤ n`. -/
theorem hasDerivAt_wedgePowerRatio_add_smul (hσ : σ.IsKahlerForm E) {n k : ℕ}
    (hn : Module.finrank ℂ E = n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (α β : SmoothTwoForm 𝓘(ℝ, E) M) (x : M) :
    HasDerivAt (fun t : ℝ ↦ wedgePowerRatio hσ hn (α + t • β) k x)
      ((k : ℝ) * mixedWedgeRatio hσ hn β α k x) 0 := by
  let c (r : ℕ) : ℝ :=
    (Nat.choose k r : ℝ) * kahlerFormRatio hσ hn (mixedBinomTopForm σ α β hkn r) x
  have hfun : (fun t : ℝ ↦ wedgePowerRatio hσ hn (α + t • β) k x) =
      fun t : ℝ ↦ ∑ r ∈ Finset.range (k + 1), c r * t ^ r := funext fun t ↦ by
    rw [wedgePowerRatio_add_smul_eq_sum hσ hn hkn α β t x]
    exact Finset.sum_congr rfl fun r _ ↦ by dsimp only [c]; ring
  rw [hfun]
  have hderiv : HasDerivAt (fun t : ℝ ↦ ∑ r ∈ Finset.range (k + 1), c r * t ^ r)
      (∑ r ∈ Finset.range (k + 1), c r * ((r : ℝ) * (0 : ℝ) ^ (r - 1))) 0 :=
    HasDerivAt.fun_sum fun r _ ↦ (hasDerivAt_pow r (0 : ℝ)).const_mul (c r)
  have hval : ∑ r ∈ Finset.range (k + 1), c r * ((r : ℝ) * (0 : ℝ) ^ (r - 1)) = c 1 := by
    rw [Finset.sum_eq_single 1]
    · simp
    · intro r _ hr1; rcases r with _ | _ | r
      · simp
      · exact absurd rfl hr1
      · simp [zero_pow (Nat.succ_ne_zero r)]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  rw [hval] at hderiv
  have hc1 : c 1 = (k : ℝ) * mixedWedgeRatio hσ hn β α k x := by
    dsimp only [c]; rw [Nat.choose_one_right, mixedWedgeRatio_of_mem hσ hn hk1 hkn]
    congr 2; ext y v
    simp only [mixedBinomTopForm_def, hk1, ↓reduceDIte, mixedWedgeTopForm_def]
    rw [SmoothForm.cast_apply, SmoothForm.cast_apply, SmoothForm.wedgePow_one_twoForm,
      SmoothForm.wedge_assoc_apply]; congr 1
  rwa [hc1] at hderiv

end WedgePowerRatios

/-! ### Part 4: $k$-Positivity, Kähler Equivalence, and Openness along Lines -/

section KPositivity

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

/-- A smooth real `2`-form `α` is **$k$-positive with respect to `σ`** (`eq:k-positive`) when
`α` is `J_M`-invariant and `wedgePowerRatio hσ hn α j x > 0` for all `x : M` and `1 ≤ j ≤ k`. -/
def IsKPositive (hσ : σ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n) (k : ℕ)
    (α : SmoothTwoForm 𝓘(ℝ, E) M) : Prop :=
  α.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M) ∧
    ∀ x : M, ∀ j ∈ Finset.Icc 1 k, 0 < wedgePowerRatio hσ hn α j x

/-- Definitional unfolding of `IsKPositive`. -/
theorem isKPositive_def (hσ : σ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n) (k : ℕ)
    (α : SmoothTwoForm 𝓘(ℝ, E) M) :
    IsKPositive hσ hn k α =
      (α.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M) ∧
        ∀ x : M, ∀ j ∈ Finset.Icc 1 k, 0 < wedgePowerRatio hσ hn α j x) := rfl

@[simp, grind =] theorem isKPositive_iff (hσ : σ.IsKahlerForm E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (k : ℕ) (α : SmoothTwoForm 𝓘(ℝ, E) M) :
    IsKPositive hσ hn k α ↔
      α.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M) ∧
        ∀ x : M, ∀ j ∈ Finset.Icc 1 k, 0 < wedgePowerRatio hσ hn α j x := Iff.rfl

/-- **Pointwise eigenvalue equivalence** (`eq:k-positive`): for `k ≤ n`, `α` is `k`-positive
with respect to `σ` iff `α` is `J_M`-invariant and at every `x : M`, in any simultaneous
diagonalizing basis, the eigenvalues `lam` lie in `GardingCone n k`. -/
theorem isKPositive_iff_eigenvalues_mem_gardingCone (hσ : σ.IsKahlerForm E) {n k : ℕ}
    (hn : Module.finrank ℂ E = n) (hkn : k ≤ n) (α : SmoothTwoForm 𝓘(ℝ, E) M) :
    IsKPositive hσ hn k α ↔
      α.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M) ∧
        ∀ (x : M) (b : Module.Basis (Fin n × Fin 2) ℝ (TangentSpace 𝓘(ℝ, E) x))
          (lam : Fin n → ℝ),
          IsDiagTwoForm b (σ.1 x) (fun _ ↦ 1) → IsDiagTwoForm b (α.1 x) lam →
            lam ∈ GardingCone n k := by
  let _ := kahlerRiemannianBundle hσ
  refine ⟨fun ⟨hinv, hpos⟩ ↦ ⟨hinv, fun x b lam hσd hαd j hj ↦ ?_⟩,
    fun ⟨hinv, heig⟩ ↦ ⟨hinv, fun x j hj ↦ ?_⟩⟩
  · have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2.trans hkn
    have hratio := hpos x j hj
    rwa [wedgePowerRatio_eq_esymm_div_choose hσ hn hjn α x b hσd hαd,
      div_pos_iff_of_pos_right (Nat.cast_pos.mpr (Nat.choose_pos hjn))] at hratio
  · obtain ⟨b, lam, _, hσd, hαd, _⟩ := exists_unitaryBasis_isDiag hσ hn hinv x
    have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2.trans hkn
    rw [wedgePowerRatio_eq_esymm_div_choose hσ hn hjn α x b.toBasis hσd hαd]
    exact div_pos (heig x b.toBasis lam hσd hαd j hj) (Nat.cast_pos.mpr (Nat.choose_pos hjn))

/-- The background Kähler form `σ` is `k`-positive for every `k ≤ n`. -/
theorem isKPositive_kahler (hσ : σ.IsKahlerForm E) {n k : ℕ} (hn : Module.finrank ℂ E = n)
    (hkn : k ≤ n) : IsKPositive hσ hn k σ :=
  ⟨hσ.invariant, fun x j hj ↦ by
    rw [wedgePowerRatio_self hσ hn ((Finset.mem_Icc.mp hj).2.trans hkn)]; exact zero_lt_one⟩

/-- Monotonicity of `IsKPositive` in `k`: `k₁ ≤ k₂ → IsKPositive k₂ α → IsKPositive k₁ α`. -/
theorem isKPositive_mono (hσ : σ.IsKahlerForm E) {n k₁ k₂ : ℕ} (hn : Module.finrank ℂ E = n)
    (hk : k₁ ≤ k₂) {α : SmoothTwoForm 𝓘(ℝ, E) M} (hα : IsKPositive hσ hn k₂ α) :
    IsKPositive hσ hn k₁ α :=
  ⟨hα.1, fun x j hj ↦ hα.2 x j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
    (Finset.mem_Icc.mp hj).2.trans hk⟩)⟩

/-- For `k = n`, `IsKPositive hσ hn n α` is equivalent to `α.Compatible J_M`. -/
theorem isKPositive_n_iff_compatible (hσ : σ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (α : SmoothTwoForm 𝓘(ℝ, E) M) :
    IsKPositive hσ hn n α ↔ α.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E M) := by
  let _ := kahlerRiemannianBundle hσ
  rw [isKPositive_iff_eigenvalues_mem_gardingCone hσ hn le_rfl]
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  refine ⟨fun ⟨hinv, heig⟩ ↦ ⟨hinv, SmoothTwoForm.tames_iff.mpr fun x v hv ↦ ?_⟩, fun hcomp ↦ ?_⟩
  · obtain ⟨b, lam, hbJ, hσd, hαd, _⟩ := exists_unitaryBasis_isDiag hσ hn hinv x
    have hpos : ∀ i : Fin n, 0 < lam i :=
      mem_gardingCone_self_iff.mp (heig x b.toBasis lam hσd hαd)
    let c := b.toBasis.repr v
    have hv_eq : v = ∑ p : Fin n × Fin 2, c p • b p := by
      simpa [c] using (b.toBasis.sum_repr v).symm
    have hJv_eq : J.toEndomorphism x v = ∑ p : Fin n × Fin 2, c p • J.toEndomorphism x (b p) := by
      conv_lhs => rw [hv_eq]
      rw [map_sum]; exact Finset.sum_congr rfl fun p _ ↦ map_smul _ _ _
    have hpair (p q : Fin n × Fin 2) :
        α.eval₂ x (b p) (J.toEndomorphism x (b q)) = if p = q then lam p.1 else 0 := by
      rcases p with ⟨i, a⟩; rcases q with ⟨j, d⟩
      have hJ0 : J.toEndomorphism x (b (j, 0)) = b (j, 1) := (hbJ j).symm
      have hJ1 : J.toEndomorphism x (b (j, 1)) = -b (j, 0) := by
        rw [hbJ j]; exact J.apply_apply x (b (j, 0))
      fin_cases a <;> fin_cases d <;> simp only [Fin.zero_eta, Fin.mk_one, Prod.mk.injEq,
        zero_ne_one, one_ne_zero, and_false, and_true, ↓reduceIte]
      · rw [hJ0, SmoothBundleForm.eval₂_apply]; simpa using hαd.2.2 i j
      · rw [hJ1, SmoothBundleForm.eval₂_neg_right, SmoothBundleForm.eval₂_apply]
        simpa using congrArg Neg.neg (hαd.1 i j)
      · rw [hJ0, SmoothBundleForm.eval₂_apply]; simpa using hαd.2.1 i j
      · rw [hJ1, SmoothBundleForm.eval₂_neg_right, SmoothBundleForm.eval₂_swap,
          SmoothBundleForm.eval₂_apply, neg_neg]
        by_cases hij : i = j
        · subst hij; simpa using hαd.2.2 i i
        · simpa [hij, Ne.symm hij] using hαd.2.2 j i
    have hquad : α.eval₂ x v (J.toEndomorphism x v) =
        ∑ i : Fin n, lam i * (c (i, 0) ^ 2 + c (i, 1) ^ 2) := by
      let B : TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] ℝ :=
        { toFun := fun u ↦
            { toFun := fun w ↦ α.eval₂ x u w
              map_add' := fun _ _ ↦ SmoothBundleForm.eval₂_add_right _ _ _ _ _
              map_smul' := fun _ _ ↦ SmoothBundleForm.eval₂_smul_right _ _ _ _ _ }
          map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ SmoothBundleForm.eval₂_add_left _ _ _ _ _
          map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ SmoothBundleForm.eval₂_smul_left _ _ _ _ _ }
      change B v (J.toEndomorphism x v) = _; conv_lhs => rw [hJv_eq, hv_eq]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      change ∑ q, c q * ∑ p, c p * α.eval₂ x (b p) (J.toEndomorphism x (b q)) = _
      simp_rw [hpair, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        Fintype.sum_prod_type, Fin.sum_univ_two]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    change 0 < α.eval₂ x v (J.toEndomorphism x v); rw [hquad]
    have ⟨⟨i₀, a₀⟩, hne0⟩ : ∃ p : Fin n × Fin 2, c p ≠ 0 := by
      by_contra h; push Not at h
      exact hv (hv_eq.trans (Finset.sum_eq_zero fun p _ ↦ by rw [h p, zero_smul]))
    refine Finset.sum_pos' (fun i _ ↦ mul_nonneg (hpos i).le (by positivity))
      ⟨i₀, Finset.mem_univ _, mul_pos (hpos i₀) ?_⟩
    fin_cases a₀
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hne0) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hne0)
  · refine ⟨hcomp.invariant, fun x b lam hσd hαd j hj ↦ ?_⟩
    obtain ⟨b', lam', hb'J, hσd', hαd', _⟩ := exists_unitaryBasis_isDiag hσ hn hcomp.invariant x
    have hlam'_pos (r : Fin n) : 0 < lam' r := by
      have hp := SmoothTwoForm.tames_iff.mp hcomp.tames x (b' (r, 0)) (b'.orthonormal.ne_zero _)
      rw [← hb'J r, SmoothBundleForm.eval₂_apply] at hp
      simpa using (hαd'.2.2 r r).symm.trans_gt hp
    have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
    have heq : esymm j lam = esymm j lam' :=
      (div_left_inj₀ (Nat.cast_ne_zero.mpr (Nat.choose_pos hjn).ne')).mp
        ((wedgePowerRatio_eq_esymm_div_choose hσ hn hjn α x b hσd hαd).symm.trans
          (wedgePowerRatio_eq_esymm_div_choose hσ hn hjn α x b'.toBasis hσd' hαd'))
    rw [heq]; exact mem_gardingCone_self_iff.mpr hlam'_pos j hj

/-- For a `d`-closed `2`-form `α`, `IsKPositive hσ hn n α` is equivalent to `α.IsKahlerForm E`. -/
theorem isKPositive_n_iff_isKahler (hσ : σ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    {α : SmoothTwoForm 𝓘(ℝ, E) M} (hclosed : α.IsClosed) :
    IsKPositive hσ hn n α ↔ α.IsKahlerForm E := by
  rw [isKPositive_n_iff_compatible hσ hn, SmoothTwoForm.isKahlerForm_iff]
  exact ⟨fun h ↦ ⟨hclosed, h⟩, fun h ↦ h.2⟩

/-- **Positivity of Newton coefficients**: if `IsKPositive hσ hn k α` and `1 ≤ k ≤ n`, then in any
simultaneous diagonalizing basis, `esymmDel (k - 1) lam i > 0` for every `i : Fin n`. -/
theorem esymmDel_pos_of_isKPositive (hσ : σ.IsKahlerForm E) {n k : ℕ}
    (hn : Module.finrank ℂ E = n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {α : SmoothTwoForm 𝓘(ℝ, E) M} (hα : IsKPositive hσ hn k α) (x : M)
    (b : Module.Basis (Fin n × Fin 2) ℝ (TangentSpace 𝓘(ℝ, E) x)) {lam : Fin n → ℝ}
    (hσd : IsDiagTwoForm b (σ.1 x) (fun _ ↦ 1)) (hαd : IsDiagTwoForm b (α.1 x) lam) (i : Fin n) :
    0 < esymmDel (k - 1) lam i :=
  esymmDel_pos_of_mem_gardingCone hk1 hkn
    (((isKPositive_iff_eigenvalues_mem_gardingCone hσ hn hkn α).mp hα).2 x b lam hσd hαd) i

/-- **Openness of $k$-positivity along lines**: on a compact Kähler manifold `(M, σ)`, if `α` is
$k$-positive (`k ≤ n`) and `β` is `J_M`-invariant, then `α + t • β` remains $k$-positive for all
sufficiently small `|t| < δ`. -/
theorem isKPositive_add_smul_eventually [CompactSpace M] (hσ : σ.IsKahlerForm E) {n k : ℕ}
    (hn : Module.finrank ℂ E = n) (hkn : k ≤ n)
    {α β : SmoothTwoForm 𝓘(ℝ, E) M} (hα : IsKPositive hσ hn k α)
    (hβ : β.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → IsKPositive hσ hn k (α + t • β) := by
  rcases isEmpty_or_nonempty M with hE | hNE
  · exact ⟨1, zero_lt_one, fun t _ ↦ ⟨hα.1.add (hβ.smul t), fun x ↦ IsEmpty.elim hE x⟩⟩
  have hsingle (j : ℕ) (hj : j ∈ Finset.Icc 1 k) :
      ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → ∀ x : M, 0 < wedgePowerRatio hσ hn (α + t • β) j x := by
    have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2.trans hkn
    obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
      (contMDiff_wedgePowerRatio hσ hn α j).continuous.continuousOn
    set m : ℝ := wedgePowerRatio hσ hn α j x₀
    have hm_pos : 0 < m := hα.2 x₀ j hj
    let f (r : ℕ) : M → ℝ := kahlerFormRatio hσ hn (mixedBinomTopForm σ α β hjn r)
    have hbd (r : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : M, |f r x| ≤ C := by
      have hfcont : Continuous (fun x ↦ |f r x|) :=
        (contMDiff_kahlerFormRatio hσ hn _).continuous.abs
      obtain ⟨y, _, hy⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hfcont.continuousOn
      exact ⟨|f r y|, abs_nonneg _, fun x ↦ hy (Set.mem_univ x)⟩
    choose C hC_nn hC_le using hbd
    set M_bd : ℝ := ∑ r ∈ (Finset.range (j + 1)).erase 0, (Nat.choose j r : ℝ) * C r
    have hM_nn : 0 ≤ M_bd :=
      Finset.sum_nonneg fun r _ ↦ mul_nonneg (Nat.cast_nonneg _) (hC_nn r)
    refine ⟨min 1 (m / (2 * (M_bd + 1))), lt_min zero_lt_one (by positivity), fun t ht x ↦ ?_⟩
    have ht1 : |t| ≤ 1 := (lt_min_iff.mp ht).1.le
    have ht2 : |t| < m / (2 * (M_bd + 1)) := (lt_min_iff.mp ht).2
    have h0term : f 0 x = wedgePowerRatio hσ hn α j x := by
      have h0 := wedgePowerRatio_add_smul_eq_sum hσ hn hjn α β 0 x
      rw [zero_smul, add_zero] at h0
      rw [h0, Finset.sum_eq_single 0 (fun r _ hr0 ↦ by simp [zero_pow hr0])
        (fun h0' ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos j)) h0')]; simp [f]
    have hsplit : wedgePowerRatio hσ hn (α + t • β) j x = wedgePowerRatio hσ hn α j x +
        ∑ r ∈ (Finset.range (j + 1)).erase 0, (Nat.choose j r : ℝ) * t ^ r * f r x := by
      rw [wedgePowerRatio_add_smul_eq_sum hσ hn hjn α β t x,
        ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.succ_pos j)),
        Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul]
      exact congrArg (· + _) h0term
    have hrest_le :
        |∑ r ∈ (Finset.range (j + 1)).erase 0, (Nat.choose j r : ℝ) * t ^ r * f r x| ≤
          |t| * M_bd := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r hr ↦ ?_
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by have := (Finset.mem_erase.mp hr).1; omega⟩
      have htpow : |t| ^ (r' + 1) ≤ |t| := by
        rw [pow_succ']
        simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg t) ht1) (abs_nonneg t)
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
      calc (Nat.choose j (r' + 1) : ℝ) * |t| ^ (r' + 1) * |f (r' + 1) x|
          ≤ (Nat.choose j (r' + 1) : ℝ) * |t| * C (r' + 1) := by gcongr; exact hC_le _ x
        _ = |t| * ((Nat.choose j (r' + 1) : ℝ) * C (r' + 1)) := by ring
    have hm_le : m ≤ wedgePowerRatio hσ hn α j x := hx₀ (Set.mem_univ x)
    have hpos : (0 : ℝ) < M_bd + 1 := by linarith
    have hlt : |t| * M_bd < m / 2 := by
      have h2 : |t| * (M_bd + 1) < m / 2 := by
        calc |t| * (M_bd + 1) < (m / (2 * (M_bd + 1))) * (M_bd + 1) :=
              mul_lt_mul_of_pos_right ht2 hpos
          _ = m / 2 := by field_simp [hpos.ne']
      nlinarith [abs_nonneg t]
    linarith [neg_abs_le (∑ r ∈ (Finset.range (j + 1)).erase 0,
      (Nat.choose j r : ℝ) * t ^ r * f r x)]
  choose δ hδ_pos hδ_ok using hsingle
  let S : Finset ℝ := (Finset.Icc 1 k).attach.image fun p ↦ δ p.1 p.2
  by_cases hS : S.Nonempty
  · refine ⟨S.min' hS, (Finset.lt_min'_iff S hS).mpr fun d hd ↦ ?_, fun t ht ↦ ?_⟩
    · rcases Finset.mem_image.mp hd with ⟨⟨j, hj⟩, _, rfl⟩; exact hδ_pos j hj
    · exact ⟨hα.1.add (hβ.smul t), fun x j hj ↦ hδ_ok j hj t (lt_of_lt_of_le ht
        (Finset.min'_le S _ (Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_attach _ _, rfl⟩))) x⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    refine ⟨1, zero_lt_one, fun t _ ↦ ⟨hα.1.add (hβ.smul t), fun x j hj ↦ ?_⟩⟩
    have hmem : δ j hj ∈ S := Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_attach _ _, rfl⟩
    rw [hS] at hmem; exact (Finset.notMem_empty _ hmem).elim

end KPositivity

end TauCeti
