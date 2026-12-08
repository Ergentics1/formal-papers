module

public import PaperLib.Statistics.HighDimensional.MEstimator.GaussianStein
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.MeasureTheory.Measure.Lebesgue.Matrix

import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gaussian.L2
import TauCeti.Probability.Distributions.Gaussian.Poincare

/-!
# Smooth Gaussian Chi-Square Moment Inequality (`L²`-gradient form)

Proves `ProbabilityTheory.chiSquare_moment_bound_l2_smooth`: the smooth `L²`-gradient version of
the Gaussian chi-square moment inequality (Bellec 2023, Theorem 7.2) for `C²` bounded matrix
vector fields `f : Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin n)` with `‖f‖ ≤ 1` and
uniformly bounded first and second partial derivatives.

## Main declarations

* `ProbabilityTheory.chiSquare_moment_bound_l2_smooth`
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped BigOperators ContDiff ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal
  Topology

namespace ProbabilityTheory

private abbrev γ : Measure ℝ := gaussianReal 0 1

private abbrev γn (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ γ

private abbrev μG (n p : ℕ) : Measure (Matrix (Fin n) (Fin p) ℝ) :=
  TauCeti.Probability.stdGaussianMatrix n p

/-! ### 1. Smooth Gaussian chi-square moment inequality (`L²`-gradient form) -/

section ChiSquareSmooth

private instance instSecondCountableMatrixFrob (n p : ℕ) :
    SecondCountableTopology (Matrix (Fin n) (Fin p) ℝ) :=
  inferInstanceAs (SecondCountableTopology (Fin n → Fin p → ℝ))

private instance instOpensMeasurableSpaceMatrixFrob (n p : ℕ) :
    let : TopologicalSpace (Matrix (Fin n) (Fin p) ℝ) :=
      Matrix.frobeniusSeminormedAddCommGroup.toUniformSpace.toTopologicalSpace
    OpensMeasurableSpace (Matrix (Fin n) (Fin p) ℝ) :=
  let hB : @BorelSpace (Matrix (Fin n) (Fin p) ℝ) Pi.topologicalSpace inferInstance :=
    inferInstanceAs (BorelSpace (Fin n → Fin p → ℝ))
  ⟨hB.measurable_eq.symm.le⟩

private def colVec {n p : ℕ} (G : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ G i j

private def steinCol {n p : ℕ} (f : Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin n))
    (j : Fin p) (G : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  ⟪f G, colVec G j⟫_ℝ - ∑ i : Fin n, (fderiv ℝ f G (Matrix.single i j (1 : ℝ))).ofLp i

private def fBar {n p : ℕ} (f : Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin n))
    (j : Fin p) (G : Matrix (Fin n) (Fin p) ℝ) : EuclideanSpace ℝ (Fin n) :=
  ∫ col, f (G.updateCol j col) ∂γn n

private def fBar2 {n p : ℕ} (f : Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin n))
    (j k : Fin p) (G : Matrix (Fin n) (Fin p) ℝ) : EuclideanSpace ℝ (Fin n) :=
  ∫ uv : (Fin n → ℝ) × (Fin n → ℝ), f ((G.updateCol j uv.1).updateCol k uv.2) ∂(γn n).prod (γn n)

private def wTilde {n p : ℕ} (f : Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin n))
    (j : Fin p) (G : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  ⟪fBar f j G, colVec G j⟫_ℝ

private lemma continuous_updateCol_left {n p : ℕ} (j : Fin p) (col : Fin n → ℝ) :
    Continuous (fun G : Matrix (Fin n) (Fin p) ℝ ↦ G.updateCol j col) := by
  refine continuous_matrix fun r s ↦ ?_
  by_cases hsj : s = j
  · subst hsj; simpa using continuous_const
  · have heq : (fun G : Matrix (Fin n) (Fin p) ℝ ↦ G.updateCol j col r s) = fun G ↦ G r s := by
      funext G; simp [hsj]
    rw [heq]; exact continuous_apply_apply r s

private lemma continuous_updateCol_right {n p : ℕ} (G : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) :
    Continuous (fun col : Fin n → ℝ ↦ G.updateCol j col) := by
  refine continuous_matrix fun r s ↦ ?_
  by_cases hsj : s = j
  · subst hsj; simpa using continuous_apply r
  · simpa [hsj] using continuous_const

private lemma contDiff_updateCol_right {n p : ℕ} {m : WithTop ℕ∞} (G : Matrix (Fin n) (Fin p) ℝ)
    (j : Fin p) : ContDiff ℝ m (fun col : Fin n → ℝ ↦ G.updateCol j col) := by
  let L : (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin p) ℝ :=
    { toFun := fun col ↦ Matrix.of fun i r ↦ if r = j then col i else 0
      map_add' := fun x y ↦ by ext i r; by_cases h : r = j <;> simp [h]
      map_smul' := fun c x ↦ by ext i r; by_cases h : r = j <;> simp [h] }
  let Lc : (Fin n → ℝ) →L[ℝ] Matrix (Fin n) (Fin p) ℝ := LinearMap.toContinuousLinearMap L
  have heq : (fun col : Fin n → ℝ ↦ G.updateCol j col) =
      fun col ↦ G.updateCol j 0 + Lc col := by
    funext col; ext i r
    by_cases hrj : r = j
    · subst hrj; simp [Lc, L]
    · simp [Lc, L, hrj]
  rw [heq]; exact contDiff_const.add Lc.contDiff

private lemma hasFDerivAt_updateCol_single {n p : ℕ} (G : Matrix (Fin n) (Fin p) ℝ) (j : Fin p)
    (col : Fin n → ℝ) :
    let L : (Fin n → ℝ) →L[ℝ] Matrix (Fin n) (Fin p) ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ Matrix.of fun i r ↦ if r = j then v i else 0
          map_add' := fun x y ↦ by ext i r; by_cases h : r = j <;> simp [h]
          map_smul' := fun c x ↦ by ext i r; by_cases h : r = j <;> simp [h] }
    HasFDerivAt (fun c : Fin n → ℝ ↦ G.updateCol j c) L col ∧
      ∀ k : Fin n, L (Pi.single k 1) = Matrix.single k j 1 := by
  intro L
  have heq : (fun c : Fin n → ℝ ↦ G.updateCol j c) = fun c ↦ G.updateCol j 0 + L c := by
    funext c; ext i r
    by_cases hrj : r = j
    · subst hrj; simp [L]
    · simp [L, hrj]
  refine ⟨?_, fun k ↦ ?_⟩
  · rw [heq]; exact (L.hasFDerivAt (x := col)).const_add (G.updateCol j 0)
  · ext i r
    change (if r = j then (Pi.single k (1 : ℝ) : Fin n → ℝ) i else 0) =
      Matrix.single k j (1 : ℝ) i r
    by_cases hrj : r = j
    · subst hrj
      by_cases hik : i = k
      · subst hik; simp [Matrix.single]
      · simp [hik, Ne.symm hik, Matrix.single]
    · simp [hrj, Ne.symm hrj, Matrix.single]

private lemma continuous_updateCol2_right {n p : ℕ} (G : Matrix (Fin n) (Fin p) ℝ) (j k : Fin p) :
    Continuous (fun uv : (Fin n → ℝ) × (Fin n → ℝ) ↦ (G.updateCol j uv.1).updateCol k uv.2) := by
  refine continuous_matrix fun r s ↦ ?_
  by_cases hsk : s = k
  · subst hsk
    have h1 : (fun uv : (Fin n → ℝ) × (Fin n → ℝ) ↦
        (G.updateCol j uv.1).updateCol s uv.2 r s) = fun uv ↦ uv.2 r := by funext uv; simp
    rw [h1]; fun_prop
  · by_cases hsj : s = j
    · subst hsj
      have h1 : (fun uv : (Fin n → ℝ) × (Fin n → ℝ) ↦
          (G.updateCol s uv.1).updateCol k uv.2 r s) = fun uv ↦ uv.1 r := by funext uv; simp [hsk]
      rw [h1]; fun_prop
    · have h1 : (fun uv : (Fin n → ℝ) × (Fin n → ℝ) ↦
          (G.updateCol j uv.1).updateCol k uv.2 r s) = fun _ ↦ G r s := by
        funext uv; simp [hsk, hsj]
      rw [h1]; exact continuous_const

private lemma continuous_fBar {n p : ℕ} {f : Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin n)}
    (hf : Continuous f) (hf1 : ∀ G, ‖f G‖ ≤ 1) (j : Fin p) : Continuous (fBar f j) := by
  refine continuous_iff_continuousAt.mpr fun G₀ ↦ ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (Eventually.of_forall fun G ↦
      (hf.comp (continuous_updateCol_right G j)).aestronglyMeasurable)
    (Eventually.of_forall fun G ↦ ae_of_all _ fun col ↦ hf1 _)
    (integrable_const 1)
    (ae_of_all _ fun col ↦ (hf.comp (continuous_updateCol_left j col)).continuousAt)

private lemma continuous_fBar2 {n p : ℕ} {f : Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin n)}
    (hf : Continuous f) (hf1 : ∀ G, ‖f G‖ ≤ 1) (j k : Fin p) : Continuous (fBar2 f j k) := by
  refine continuous_iff_continuousAt.mpr fun G₀ ↦ ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (Eventually.of_forall fun G ↦
      (hf.comp (continuous_updateCol2_right G j k)).aestronglyMeasurable)
    (Eventually.of_forall fun G ↦ ae_of_all _ fun uv ↦ hf1 _)
    (integrable_const 1)
    (ae_of_all _ fun uv ↦
      (hf.comp ((continuous_updateCol_left k uv.2).comp
        (continuous_updateCol_left j uv.1))).continuousAt)

private lemma norm_fBar_le {n p : ℕ} {f : Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin n)}
    (hf1 : ∀ G, ‖f G‖ ≤ 1) (j : Fin p) (G : Matrix (Fin n) (Fin p) ℝ) : ‖fBar f j G‖ ≤ 1 := by
  have h := norm_integral_le_of_norm_le_const (μ := γn n)
    (f := fun col ↦ f (G.updateCol j col)) (C := 1) (ae_of_all _ fun col ↦ hf1 _)
  simpa [fBar] using h

private lemma norm_fBar2_le {n p : ℕ} {f : Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin n)}
    (hf1 : ∀ G, ‖f G‖ ≤ 1) (j k : Fin p) (G : Matrix (Fin n) (Fin p) ℝ) :
    ‖fBar2 f j k G‖ ≤ 1 := by
  have h := norm_integral_le_of_norm_le_const (μ := (γn n).prod (γn n))
    (f := fun uv ↦ f ((G.updateCol j uv.1).updateCol k uv.2)) (C := 1)
    (ae_of_all _ fun uv ↦ hf1 _)
  simpa [fBar2] using h

private lemma fBar_updateCol {n p : ℕ} (f : Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin n))
    (j : Fin p) (G : Matrix (Fin n) (Fin p) ℝ) (col : Fin n → ℝ) :
    fBar f j (G.updateCol j col) = fBar f j G := by
  have hupd : ∀ c : Fin n → ℝ, (G.updateCol j col).updateCol j c = G.updateCol j c := fun c ↦ by
    ext r s; by_cases hsj : s = j <;> simp [hsj]
  simp only [fBar, hupd]

private lemma fBar2_updateCol_left {n p : ℕ}
    (f : Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin n)) (j k : Fin p)
    (G : Matrix (Fin n) (Fin p) ℝ) (col : Fin n → ℝ) :
    fBar2 f j k (G.updateCol j col) = fBar2 f j k G := by
  have hupd : ∀ uv : (Fin n → ℝ) × (Fin n → ℝ),
      ((G.updateCol j col).updateCol j uv.1).updateCol k uv.2 =
        (G.updateCol j uv.1).updateCol k uv.2 := fun uv ↦ by
    ext r s
    by_cases hsk : s = k
    · subst hsk; simp
    · by_cases hsj : s = j
      · subst hsj; simp [hsk]
      · simp [hsk, hsj]
  simp only [fBar2, hupd]

private lemma fBar2_updateCol_right {n p : ℕ}
    (f : Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin n)) (j k : Fin p)
    (G : Matrix (Fin n) (Fin p) ℝ) (col : Fin n → ℝ) :
    fBar2 f j k (G.updateCol k col) = fBar2 f j k G := by
  have hupd : ∀ uv : (Fin n → ℝ) × (Fin n → ℝ),
      ((G.updateCol k col).updateCol j uv.1).updateCol k uv.2 =
        (G.updateCol j uv.1).updateCol k uv.2 := fun uv ↦ by
    ext r s
    by_cases hsk : s = k
    · subst hsk; simp
    · by_cases hsj : s = j
      · subst hsj; simp [hsk]
      · simp [hsk, hsj]
  simp only [fBar2, hupd]

private lemma updateCol_comm {n p : ℕ} {j k : Fin p} (hjk : j ≠ k) (G : Matrix (Fin n) (Fin p) ℝ)
    (u v : Fin n → ℝ) :
    (G.updateCol j u).updateCol k v = (G.updateCol k v).updateCol j u := by
  ext r s
  by_cases hsk : s = k
  · subst hsk; simp [hjk.symm]
  · by_cases hsj : s = j
    · subst hsj; simp [hsk]
    · simp [hsk, hsj]

private lemma fBar2_eq_integral_fBar {n p : ℕ}
    {f : Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin n)}
    (hf : Continuous f) (hf1 : ∀ G, ‖f G‖ ≤ 1) {j k : Fin p} (hjk : j ≠ k)
    (G : Matrix (Fin n) (Fin p) ℝ) :
    fBar2 f j k G = ∫ v, fBar f j (G.updateCol k v) ∂γn n := by
  have hint : Integrable (fun uv : (Fin n → ℝ) × (Fin n → ℝ) ↦
      f ((G.updateCol j uv.1).updateCol k uv.2)) ((γn n).prod (γn n)) :=
    Integrable.of_bound (hf.comp (continuous_updateCol2_right G j k)).aestronglyMeasurable 1
      (ae_of_all _ fun uv ↦ hf1 _)
  rw [fBar2, integral_prod_symm _ hint]
  refine integral_congr_ae (ae_of_all _ fun v ↦ integral_congr_ae (ae_of_all _ fun u ↦ ?_))
  dsimp only
  rw [updateCol_comm hjk G u v]

private lemma fBar2_symm {n p : ℕ} {f : Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin n)}
    {j k : Fin p} (hjk : j ≠ k) (G : Matrix (Fin n) (Fin p) ℝ) :
    fBar2 f j k G = fBar2 f k j G := by
  rw [fBar2, fBar2, ← integral_prod_swap]
  refine integral_congr_ae (ae_of_all _ fun uv ↦ ?_)
  dsimp only [Prod.swap]
  rw [updateCol_comm hjk G uv.2 uv.1]

private lemma memLp_col_inner_eval {n p : ℕ}
    {g : Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin n)} (hg : Continuous g)
    (hg1 : ∀ G, ‖g G‖ ≤ 1) (j : Fin p) (q : ℝ≥0) :
    MemLp (fun G : Matrix (Fin n) (Fin p) ℝ ↦ ⟪g G, colVec G j⟫_ℝ) q (μG n p) := by
  have hsum : MemLp (fun G : Matrix (Fin n) (Fin p) ℝ ↦ ∑ i : Fin n, (g G).ofLp i * G i j) q
      (μG n p) :=
    memLp_finsetSum Finset.univ fun i _ ↦ by
      refine (memLp_apply_stdGaussianMatrix i j q).mono
        (((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).continuous.comp
          (PiLp.continuous_ofLp _ _)).comp hg).mul
          (continuous_apply_apply i j)).aestronglyMeasurable)
        (ae_of_all _ fun G ↦ ?_)
      have h1 : ‖(g G).ofLp i‖ ≤ ‖g G‖ := PiLp.norm_apply_le _ i
      have h2 : |(g G).ofLp i| ≤ 1 := by simpa [Real.norm_eq_abs] using h1.trans (hg1 G)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h2 (abs_nonneg (G i j))
  refine hsum.ae_eq (ae_of_all _ fun G ↦ ?_)
  simp only [colVec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Quadratic centered observable `⟪g G, colVec G r⟫² - ‖g G‖²` belongs to `L²`. -/
private lemma memLp_centered_col_quad {n p : ℕ}
    {g : Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin n)} (hg : Continuous g)
    (hg1 : ∀ G, ‖g G‖ ≤ 1) (r : Fin p) :
    MemLp (fun G : Matrix (Fin n) (Fin p) ℝ ↦ ⟪g G, colVec G r⟫_ℝ ^ 2 - ‖g G‖ ^ 2) 2 (μG n p) := by
  have hm4 : MemLp (fun G : Matrix (Fin n) (Fin p) ℝ ↦ ⟪g G, colVec G r⟫_ℝ) 4 (μG n p) := by
    simpa using memLp_col_inner_eval hg hg1 r 4
  let : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
  have hsq : MemLp (fun G ↦ ⟪g G, colVec G r⟫_ℝ ^ 2) 2 (μG n p) := by
    simpa [sq] using hm4.fun_mul hm4
  have hb : MemLp (fun G ↦ ‖g G‖ ^ 2) 2 (μG n p) :=
    MemLp.of_bound (hg.norm.pow 2).aestronglyMeasurable 1 (ae_of_all _ fun G ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [hg1 G, norm_nonneg (g G)])
  exact hsq.sub hb

/-- If `g` does not depend on column `r` (`g(G.updateCol r u) = g G`), then
`∫ u, (⟪g, colVec (G.updateCol r u) r⟫² - ‖g‖²) ∂γ^n = 0`. -/
private lemma integral_centered_col_quad_update_eq_zero {n p : ℕ}
    {g : Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin n)} (r : Fin p)
    (hg_upd : ∀ G u, g (G.updateCol r u) = g G) (G : Matrix (Fin n) (Fin p) ℝ) :
    ∫ u, (⟪g (G.updateCol r u), colVec (G.updateCol r u) r⟫_ℝ ^ 2 -
      ‖g (G.updateCol r u)‖ ^ 2) ∂γn n = 0 := by
  have hrew (u : Fin n → ℝ) :
      ⟪g (G.updateCol r u), colVec (G.updateCol r u) r⟫_ℝ ^ 2 - ‖g (G.updateCol r u)‖ ^ 2 =
        (∑ i : Fin n, u i * (g G).ofLp i) ^ 2 - ‖g G‖ ^ 2 := by
    simp only [hg_upd, colVec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    congr 1; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by simp
  have hint_sq : Integrable (fun u : Fin n → ℝ ↦ (∑ i : Fin n, u i * (g G).ofLp i) ^ 2) (γn n) :=
    (memLp_finsetSum Finset.univ fun i _ ↦
      (PaperLib.Statistics.HighDimensional.MEstimator.memLp_eval_pi_gaussianReal i 2
        ENNReal.ofNat_ne_top).mul_const _).integrable_sq
  simp_rw [hrew]
  rw [integral_sub hint_sq (integrable_const _), integral_sq_centered_col (g G), integral_const,
    probReal_univ, smul_eq_mul, one_mul, sub_self]

/-- Difference variance bound for two column-invariant vector fields `g₁, g₂` with `‖gᵢ‖ ≤ 1`:
`∫ G, ((⟪g₁, col_r⟫² - ‖g₁‖²) - (⟪g₂, col_r⟫² - ‖g₂‖²))² ∂μG ≤ 16 ∫ G, ‖g₁ - g₂‖² ∂μG`. -/
private lemma integral_centered_col_quad_sub_sq_le {n p : ℕ}
    {g₁ g₂ : Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin n)}
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) (hb₁ : ∀ G, ‖g₁ G‖ ≤ 1) (hb₂ : ∀ G, ‖g₂ G‖ ≤ 1)
    (r : Fin p) (hu₁ : ∀ G u, g₁ (G.updateCol r u) = g₁ G)
    (hu₂ : ∀ G u, g₂ (G.updateCol r u) = g₂ G) :
    ∫ G, ((⟪g₁ G, colVec G r⟫_ℝ ^ 2 - ‖g₁ G‖ ^ 2) -
        (⟪g₂ G, colVec G r⟫_ℝ ^ 2 - ‖g₂ G‖ ^ 2)) ^ 2 ∂μG n p ≤
      16 * ∫ G, ‖g₁ G - g₂ G‖ ^ 2 ∂μG n p := by
  have hmem := (memLp_centered_col_quad hg₁ hb₁ r).sub (memLp_centered_col_quad hg₂ hb₂ r)
  have hmem_sq : Integrable (fun G ↦
      ((⟪g₁ G, colVec G r⟫_ℝ ^ 2 - ‖g₁ G‖ ^ 2) - (⟪g₂ G, colVec G r⟫_ℝ ^ 2 - ‖g₂ G‖ ^ 2)) ^ 2)
      (μG n p) := hmem.integrable_sq
  rw [← integral_updateCol_stdGaussianMatrix r hmem_sq]
  have hint_L : Integrable (fun G ↦ ∫ u,
      (((⟪g₁ (G.updateCol r u), colVec (G.updateCol r u) r⟫_ℝ ^ 2 - ‖g₁ (G.updateCol r u)‖ ^ 2) -
        (⟪g₂ (G.updateCol r u), colVec (G.updateCol r u) r⟫_ℝ ^ 2 -
          ‖g₂ (G.updateCol r u)‖ ^ 2)) ^ 2) ∂γn n) (μG n p) :=
    ((measurePreserving_updateCol_stdGaussianMatrix (n := n) r).integrable_comp_of_integrable
      hmem_sq).integral_prod_left
  have hnorm_int : Integrable (fun G ↦ ‖g₁ G - g₂ G‖ ^ 2) (μG n p) :=
    Integrable.of_bound (((hg₁.sub hg₂).norm.pow 2).aestronglyMeasurable) 4
      (ae_of_all _ fun G ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hb : ‖g₁ G - g₂ G‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hb₁ G, hb₂ G])
        nlinarith [norm_nonneg (g₁ G - g₂ G)])
  rw [← integral_const_mul]
  refine integral_mono hint_L (hnorm_int.const_mul 16) fun G ↦ ?_
  let a := g₁ G; let b := g₂ G
  have hxy (u : Fin n → ℝ) :
      (⟪g₁ (G.updateCol r u), colVec (G.updateCol r u) r⟫_ℝ ^ 2 - ‖g₁ (G.updateCol r u)‖ ^ 2) -
        (⟪g₂ (G.updateCol r u), colVec (G.updateCol r u) r⟫_ℝ ^ 2 - ‖g₂ (G.updateCol r u)‖ ^ 2) =
        (∑ i : Fin n, u i * (a - b).ofLp i) * (∑ i : Fin n, u i * (a + b).ofLp i) -
          ∑ i : Fin n, (a - b).ofLp i * (a + b).ofLp i := by
    simp only [hu₁, hu₂, colVec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Matrix.updateCol_self, a, b]
    have h1 : ‖a‖ ^ 2 - ‖b‖ ^ 2 = ∑ i : Fin n, (a - b).ofLp i * (a + b).ofLp i := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [PiLp.sub_apply, PiLp.add_apply]; ring
    have h2 : (∑ i : Fin n, u i * a.ofLp i) ^ 2 - (∑ i : Fin n, u i * b.ofLp i) ^ 2 =
        (∑ i : Fin n, u i * (a - b).ofLp i) * (∑ i : Fin n, u i * (a + b).ofLp i) := by
      have hadd : ∑ i : Fin n, u i * a.ofLp i + ∑ i : Fin n, u i * b.ofLp i =
          ∑ i : Fin n, u i * (a + b).ofLp i := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_add]
      have hsub : ∑ i : Fin n, u i * a.ofLp i - ∑ i : Fin n, u i * b.ofLp i =
          ∑ i : Fin n, u i * (a - b).ofLp i := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_sub]
      rw [sq_sub_sq, hadd, hsub, mul_comm]
    linarith
  simp_rw [hxy]
  have hgauss := integral_centered_inner_mul_sq_le
    (fun i ↦ (a - b).ofLp i) (fun i ↦ (a + b).ofLp i)
  rw [← EuclideanSpace.real_norm_sq_eq (a - b), ← EuclideanSpace.real_norm_sq_eq (a + b)] at hgauss
  have hnb4 : ‖a + b‖ ^ 2 ≤ 4 := by
    have hb2 : ‖a + b‖ ≤ 2 := (norm_add_le _ _).trans (by linarith [hb₁ G, hb₂ G])
    nlinarith [norm_nonneg (a + b)]
  refine hgauss.trans ?_
  have hmul : 4 * ‖a - b‖ ^ 2 * ‖a + b‖ ^ 2 ≤ 4 * ‖a - b‖ ^ 2 * 4 :=
    mul_le_mul_of_nonneg_left hnb4 (by positivity)
  dsimp only [a, b] at hmul ⊢
  linarith

/-- One-column Stein + Poincaré inequality: for `C²` bounded `f` with `‖f‖ ≤ 1`,
`𝔼[‖f G - fBar f j G‖²] ≤ 𝔼[∑ k, ‖∂_{kj} f(G)‖²]` and
`𝔼[(steinCol f j G - wTilde f j G)²] ≤ 2 * 𝔼[∑ k, ‖∂_{kj} f(G)‖²]`. -/
private lemma integral_steinCol_sub_wTilde_sq_le {n p : ℕ}
    {f : Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 2 f) (hf1 : ∀ G, ‖f G‖ ≤ 1)
    (hB : ∃ B, ∀ G i k j, |(fderiv ℝ f G (Matrix.single k j 1)).ofLp i| ≤ B)
    (hC : ∃ C, ∀ G i k₁ j₁ k₂ j₂,
      |fderiv ℝ (fun M ↦ (fderiv ℝ f M (Matrix.single k₁ j₁ 1)).ofLp i) G
        (Matrix.single k₂ j₂ 1)| ≤ C)
    (j : Fin p) :
    ∫ G, ‖f G - fBar f j G‖ ^ 2 ∂μG n p ≤
        ∫ G, (∑ k : Fin n, ‖fderiv ℝ f G (Matrix.single k j 1)‖ ^ 2) ∂μG n p ∧
      ∫ G, (steinCol f j G - wTilde f j G) ^ 2 ∂μG n p ≤
        2 * ∫ G, (∑ k : Fin n, ‖fderiv ℝ f G (Matrix.single k j 1)‖ ^ 2) ∂μG n p := by
  obtain ⟨B, hB⟩ := hB; obtain ⟨C, hC⟩ := hC
  set B' := max B 0; set C' := max C 0
  have hslice (G : Matrix (Fin n) (Fin p) ℝ) :
      let m : Fin n → ℝ := fun i ↦ ∫ col, (f (G.updateCol j col)).ofLp i ∂γn n
      (∫ col, (∑ i : Fin n, ((f (G.updateCol j col)).ofLp i - m i) ^ 2) ∂γn n ≤
          ∫ col, (∑ i : Fin n, ∑ k : Fin n,
            ((fderiv ℝ f (G.updateCol j col) (Matrix.single k j 1)).ofLp i) ^ 2) ∂γn n) ∧
        (∫ col, (∑ i : Fin n, col i * ((f (G.updateCol j col)).ofLp i - m i) -
            ∑ i : Fin n, (fderiv ℝ f (G.updateCol j col) (Matrix.single i j 1)).ofLp i) ^ 2 ∂γn n ≤
          ∫ col, (∑ i : Fin n, ((f (G.updateCol j col)).ofLp i - m i) ^ 2 +
            ∑ i : Fin n, ∑ k : Fin n,
              ((fderiv ℝ f (G.updateCol j col) (Matrix.single k j 1)).ofLp i) ^ 2) ∂γn n) := by
    intro m
    let h : (Fin n → ℝ) → (Fin n → ℝ) := fun col i ↦ (f (G.updateCol j col)).ofLp i - m i
    have hofLp_cd : ContDiff ℝ 2 (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → (Fin n → ℝ)) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).toContinuousLinearMap.contDiff
    have hh_cd : ContDiff ℝ 2 h :=
      (hofLp_cd.comp (hf.comp (contDiff_updateCol_right G j))).sub contDiff_const
    have h_fderiv (col : Fin n → ℝ) (k i : Fin n) :
        fderiv ℝ h col (Pi.single k 1) i =
          (fderiv ℝ f (G.updateCol j col) (Matrix.single k j 1)).ofLp i := by
      obtain ⟨hL, hLsing⟩ := hasFDerivAt_updateCol_single G j col
      have hf_at := (hf.differentiable (by norm_num) (G.updateCol j col)).hasFDerivAt
      have hofLp_at :=
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).toContinuousLinearMap.hasFDerivAt
          (x := f (G.updateCol j col))
      have hcomp : HasFDerivAt h _ col := (hofLp_at.comp col (hf_at.comp col hL)).sub_const m
      have hv := congrArg (fun T ↦ T (Pi.single k 1) i) hcomp.fderiv
      rw [hv]
      exact congrArg (fun M : Matrix (Fin n) (Fin p) ℝ ↦ (fderiv ℝ f (G.updateCol j col) M).ofLp i)
        (hLsing k)
    have h_fderiv2 (col : Fin n → ℝ) (i k₁ k₂ : Fin n) :
        fderiv ℝ (fun c ↦ fderiv ℝ h c (Pi.single k₁ 1) i) col (Pi.single k₂ 1) =
          fderiv ℝ (fun M ↦ (fderiv ℝ f M (Matrix.single k₁ j 1)).ofLp i)
            (G.updateCol j col) (Matrix.single k₂ j 1) := by
      have heq1 : (fun c ↦ fderiv ℝ h c (Pi.single k₁ 1) i) =
          (fun M ↦ (fderiv ℝ f M (Matrix.single k₁ j 1)).ofLp i) ∘ (fun c ↦ G.updateCol j c) :=
        funext fun c ↦ h_fderiv c k₁ i
      obtain ⟨hL, hLsing⟩ := hasFDerivAt_updateCol_single G j col
      have hM_cd : ContDiff ℝ 1 (fun M ↦ (fderiv ℝ f M (Matrix.single k₁ j 1)).ofLp i) := by
        have h1 : ContDiff ℝ 1 (fun p : Matrix (Fin n) (Fin p) ℝ × Matrix (Fin n) (Fin p) ℝ ↦
            fderiv ℝ f p.1 p.2) := hf.contDiff_fderiv_apply (m := 1) (by norm_num)
        have h2 : ContDiff ℝ 1 (fun M ↦ fderiv ℝ f M (Matrix.single k₁ j 1)) :=
          h1.comp (contDiff_id.prodMk contDiff_const)
        have h3 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp i) :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff.comp
            (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).toContinuousLinearMap.contDiff
        exact h3.comp h2
      have hcomp := (hM_cd.differentiable one_ne_zero (G.updateCol j col)).hasFDerivAt.comp col hL
      have hv := congrArg (fun T ↦ T (Pi.single k₂ 1)) hcomp.fderiv
      rw [heq1, hv]
      exact congrArg (fderiv ℝ (fun M ↦ (fderiv ℝ f M (Matrix.single k₁ j 1)).ofLp i)
        (G.updateCol j col)) (hLsing k₂)
    have hcoord_le (M : Matrix (Fin n) (Fin p) ℝ) (i : Fin n) : |(f M).ofLp i| ≤ 1 := by
      have h1 : ‖(f M).ofLp i‖ ≤ ‖f M‖ := PiLp.norm_apply_le (f M) i
      simpa [Real.norm_eq_abs] using h1.trans (hf1 M)
    have hm_le (i : Fin n) : |m i| ≤ 1 := by
      have h1 := norm_integral_le_of_norm_le_const (μ := γn n)
        (f := fun col ↦ (f (G.updateCol j col)).ofLp i) (C := 1)
        (ae_of_all _ fun col ↦ by simpa [Real.norm_eq_abs] using hcoord_le _ i)
      simpa [m, Real.norm_eq_abs] using h1
    have hh_bdd (col : Fin n → ℝ) (i : Fin n) : |h col i| ≤ 2 :=
      (abs_sub _ _).trans (by linarith [hcoord_le (G.updateCol j col) i, hm_le i])
    have hpoinc_coord (i : Fin n) :
        ∫ col, ((f (G.updateCol j col)).ofLp i - m i) ^ 2 ∂γn n ≤
          ∑ k : Fin n, ∫ col,
            ((fderiv ℝ f (G.updateCol j col) (Matrix.single k j 1)).ofLp i) ^ 2 ∂γn n := by
      let gi : (Fin n → ℝ) → ℝ := fun col ↦ (f (G.updateCol j col)).ofLp i
      have hgi_eq : gi = fun col ↦ h col i + m i := funext fun col ↦ by simp [gi, h]
      have hgi_cd : ContDiff ℝ 1 gi := by
        rw [hgi_eq]
        exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff.comp
          (hh_cd.of_le (by norm_num))).add contDiff_const)
      have hgi_fderiv (col : Fin n → ℝ) (k : Fin n) :
          fderiv ℝ gi col (Pi.single k 1) =
            (fderiv ℝ f (G.updateCol j col) (Matrix.single k j 1)).ofLp i := by
        have hf_proj : HasFDerivAt (fun c ↦ h c i)
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
              (fderiv ℝ h col)) col :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt.comp col
            (hh_cd.differentiable (by norm_num) col).hasFDerivAt
        rw [hgi_eq, fderiv_add_const, hf_proj.fderiv, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.proj_apply, h_fderiv col k i]
      have hvar_le := TauCeti.Probability.variance_le_sum_integral_fderiv_sq_pi hgi_cd
        ⟨1, fun col ↦ hcoord_le (G.updateCol j col) i⟩
        ⟨B', fun col k ↦ by rw [hgi_fderiv]; exact (hB _ _ _ _).trans (le_max_left _ _)⟩
      have hgi_mem : MemLp gi 2 (γn n) :=
        MemLp.of_bound hgi_cd.continuous.aestronglyMeasurable 1
          (ae_of_all _ fun col ↦ by simpa [Real.norm_eq_abs] using hcoord_le _ i)
      have hvar_eq : variance gi (γn n) = ∫ col, (gi col - m i) ^ 2 ∂γn n :=
        variance_eq_integral hgi_mem.aemeasurable
      rw [hvar_eq] at hvar_le
      simpa only [gi, hgi_fderiv] using hvar_le
    have hint_diff_sq (i : Fin n) :
        Integrable (fun col ↦ ((f (G.updateCol j col)).ofLp i - m i) ^ 2) (γn n) :=
      Integrable.of_bound
        ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).continuous.comp
          hh_cd.continuous).pow 2).aestronglyMeasurable) 4
        (ae_of_all _ fun col ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          nlinarith [hh_bdd col i, abs_nonneg (h col i)])
    have hint_df_sq (i k : Fin n) :
        Integrable (fun col ↦
          ((fderiv ℝ f (G.updateCol j col) (Matrix.single k j 1)).ofLp i) ^ 2) (γn n) := by
      have hcont : Continuous (fun col ↦ (fderiv ℝ h col (Pi.single k 1) i) ^ 2) :=
        ((continuous_apply i).comp
          ((hh_cd.continuous_fderiv (by norm_num)).clm_apply continuous_const)).pow 2
      have hcont' : Continuous (fun col ↦
          ((fderiv ℝ f (G.updateCol j col) (Matrix.single k j 1)).ofLp i) ^ 2) := by
        simpa only [h_fderiv] using hcont
      refine Integrable.of_bound hcont'.aestronglyMeasurable (B' ^ 2) (ae_of_all _ fun col ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((hB _ _ _ _).trans (le_max_left _ _)) 2
    have hpart1 : ∫ col, (∑ i : Fin n, ((f (G.updateCol j col)).ofLp i - m i) ^ 2) ∂γn n ≤
        ∫ col, (∑ i : Fin n, ∑ k : Fin n,
          ((fderiv ℝ f (G.updateCol j col) (Matrix.single k j 1)).ofLp i) ^ 2) ∂γn n := by
      rw [integral_finsetSum Finset.univ fun i _ ↦ hint_diff_sq i,
        integral_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun k _ ↦ hint_df_sq i k]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun k _ ↦ hint_df_sq i k]
      exact hpoinc_coord i
    have hstein := secondOrderStein_pi_gaussianReal_le hh_cd ⟨2, hh_bdd⟩
      ⟨B', fun col i k ↦ by rw [h_fderiv]; exact (hB _ _ _ _).trans (le_max_left _ _)⟩
      ⟨C', fun col i k₁ k₂ ↦ by rw [h_fderiv2]; exact (hC _ _ _ _ _ _).trans (le_max_left _ _)⟩
    exact ⟨hpart1, by simpa only [h, h_fderiv] using hstein⟩
  have hfBar_ofLp (G : Matrix (Fin n) (Fin p) ℝ) (i : Fin n) :
      (fBar f j G).ofLp i = ∫ col, (f (G.updateCol j col)).ofLp i ∂γn n := by
    let proj_i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).toContinuousLinearMap
    have hint : Integrable (fun col ↦ f (G.updateCol j col)) (γn n) :=
      Integrable.of_bound
        (hf.continuous.comp (continuous_updateCol_right G j)).aestronglyMeasurable
        1 (ae_of_all _ fun col ↦ hf1 _)
    simpa [fBar, proj_i] using (proj_i.integral_comp_comm hint).symm
  have hfBar_cont : Continuous (fBar f j) := continuous_fBar hf.continuous hf1 j
  have hdiff_int : Integrable (fun G ↦ ‖f G - fBar f j G‖ ^ 2) (μG n p) :=
    Integrable.of_bound (((hf.continuous.sub hfBar_cont).norm.pow 2).aestronglyMeasurable) 4
      (ae_of_all _ fun G ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h1 : ‖f G - fBar f j G‖ ≤ 2 :=
          (norm_sub_le _ _).trans (by linarith [hf1 G, norm_fBar_le hf1 j G])
        nlinarith [norm_nonneg (f G - fBar f j G)])
  have hdf_single_cont (k : Fin n) :
      Continuous (fun G : Matrix (Fin n) (Fin p) ℝ ↦ fderiv ℝ f G (Matrix.single k j 1)) := by
    have h1 : ContDiff ℝ 1 (fun q : Matrix (Fin n) (Fin p) ℝ × Matrix (Fin n) (Fin p) ℝ ↦
        fderiv ℝ f q.1 q.2) := hf.contDiff_fderiv_apply (m := 1) (by norm_num)
    exact h1.continuous.comp (continuous_id.prodMk continuous_const)
  have hdf_cont (k : Fin n) :
      Continuous (fun G : Matrix (Fin n) (Fin p) ℝ ↦ ‖fderiv ℝ f G (Matrix.single k j 1)‖ ^ 2) :=
    (hdf_single_cont k).norm.pow 2
  have hdf_int : Integrable
      (fun G ↦ ∑ k : Fin n, ‖fderiv ℝ f G (Matrix.single k j 1)‖ ^ 2) (μG n p) :=
    integrable_finsetSum Finset.univ fun k _ ↦
      Integrable.of_bound (hdf_cont k).aestronglyMeasurable (n * B' ^ 2)
        (ae_of_all _ fun G ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), EuclideanSpace.real_norm_sq_eq]
          calc ∑ i : Fin n, ((fderiv ℝ f G (Matrix.single k j 1)).ofLp i) ^ 2
              ≤ ∑ _ : Fin n, B' ^ 2 := Finset.sum_le_sum fun i _ ↦ by
                rw [← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) ((hB _ _ _ _).trans (le_max_left _ _)) 2
            _ = n * B' ^ 2 := by simp)
  have hstein_diff_mem : MemLp (fun G ↦ steinCol f j G - wTilde f j G) 2 (μG n p) := by
    have hm1 := memLp_col_inner_eval hf.continuous hf1 j 2
    have hm2 := memLp_col_inner_eval hfBar_cont (norm_fBar_le hf1 j) j 2
    have hm3 : MemLp (fun G : Matrix (Fin n) (Fin p) ℝ ↦
        ∑ i : Fin n, (fderiv ℝ f G (Matrix.single i j 1)).ofLp i) 2 (μG n p) :=
      memLp_finsetSum Finset.univ fun i _ ↦
        MemLp.of_bound
          ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).continuous.comp
            (PiLp.continuous_ofLp _ _)).comp (hdf_single_cont i)).aestronglyMeasurable)
          B' (ae_of_all _ fun G ↦ by
            rw [Real.norm_eq_abs]; exact (hB _ _ _ _).trans (le_max_left _ _))
    exact ((hm1.sub hm3).sub hm2).ae_eq (ae_of_all _ fun G ↦ rfl)
  have hstein_diff_int : Integrable (fun G ↦ (steinCol f j G - wTilde f j G) ^ 2) (μG n p) :=
    hstein_diff_mem.integrable_sq
  have hdiff_upd (G : Matrix (Fin n) (Fin p) ℝ) (col : Fin n → ℝ) :
      ‖f (G.updateCol j col) - fBar f j (G.updateCol j col)‖ ^ 2 =
        ∑ i : Fin n,
          ((f (G.updateCol j col)).ofLp i - ∫ c, (f (G.updateCol j c)).ofLp i ∂γn n) ^ 2 := by
    rw [fBar_updateCol, EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← hfBar_ofLp G i]; rfl
  have hdf_upd (G : Matrix (Fin n) (Fin p) ℝ) (col : Fin n → ℝ) :
      (∑ k : Fin n, ‖fderiv ℝ f (G.updateCol j col) (Matrix.single k j 1)‖ ^ 2) =
        ∑ i : Fin n, ∑ k : Fin n,
          ((fderiv ℝ f (G.updateCol j col) (Matrix.single k j 1)).ofLp i) ^ 2 := by
    simp_rw [EuclideanSpace.real_norm_sq_eq]; exact Finset.sum_comm
  have hstein_upd (G : Matrix (Fin n) (Fin p) ℝ) (col : Fin n → ℝ) :
      (steinCol f j (G.updateCol j col) - wTilde f j (G.updateCol j col)) ^ 2 =
        (∑ i : Fin n, col i * ((f (G.updateCol j col)).ofLp i -
            ∫ c, (f (G.updateCol j c)).ofLp i ∂γn n) -
          ∑ i : Fin n, (fderiv ℝ f (G.updateCol j col) (Matrix.single i j 1)).ofLp i) ^ 2 := by
    dsimp only [steinCol, wTilde]
    rw [fBar_updateCol]
    have hsub_in : ⟪f (G.updateCol j col), colVec (G.updateCol j col) j⟫_ℝ -
          ∑ i : Fin n, (fderiv ℝ f (G.updateCol j col) (Matrix.single i j 1)).ofLp i -
          ⟪fBar f j G, colVec (G.updateCol j col) j⟫_ℝ =
        ⟪f (G.updateCol j col) - fBar f j G, colVec (G.updateCol j col) j⟫_ℝ -
          ∑ i : Fin n, (fderiv ℝ f (G.updateCol j col) (Matrix.single i j 1)).ofLp i := by
      rw [inner_sub_left]; ring
    rw [hsub_in]
    congr 2
    simp only [PiLp.inner_apply, PiLp.sub_apply, colVec, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hfBar_ofLp G i, Matrix.updateCol_self, mul_comm]
  have hpart1_int :=
    ((measurePreserving_updateCol_stdGaussianMatrix (n := n) j).integrable_comp_of_integrable
      hdiff_int).integral_prod_left
  have hrhs1_int :=
    ((measurePreserving_updateCol_stdGaussianMatrix (n := n) j).integrable_comp_of_integrable
      hdf_int).integral_prod_left
  have hpart2_int :=
    ((measurePreserving_updateCol_stdGaussianMatrix (n := n) j).integrable_comp_of_integrable
      hstein_diff_int).integral_prod_left
  have hle1 : ∫ G, ‖f G - fBar f j G‖ ^ 2 ∂μG n p ≤
      ∫ G, (∑ k : Fin n, ‖fderiv ℝ f G (Matrix.single k j 1)‖ ^ 2) ∂μG n p := by
    rw [← integral_updateCol_stdGaussianMatrix j hdiff_int,
      ← integral_updateCol_stdGaussianMatrix j hdf_int]
    exact integral_mono hpart1_int hrhs1_int fun G ↦ by
      simpa only [hdiff_upd, hdf_upd] using (hslice G).1
  have hle2 : ∫ G, (steinCol f j G - wTilde f j G) ^ 2 ∂μG n p ≤
      2 * ∫ G, (∑ k : Fin n, ‖fderiv ℝ f G (Matrix.single k j 1)‖ ^ 2) ∂μG n p := by
    rw [← integral_updateCol_stdGaussianMatrix j hstein_diff_int,
      ← integral_updateCol_stdGaussianMatrix j hdf_int, ← integral_const_mul]
    refine integral_mono hpart2_int (hrhs1_int.const_mul 2) fun G ↦ ?_
    have hi_a : Integrable (fun col ↦ ∑ i : Fin n, ((f (G.updateCol j col)).ofLp i -
        ∫ c, (f (G.updateCol j c)).ofLp i ∂γn n) ^ 2) (γn n) := by
      simp_rw [← hdiff_upd G]
      exact Integrable.of_bound
        ((((hf.continuous.comp (continuous_updateCol_right G j)).sub
          (hfBar_cont.comp (continuous_updateCol_right G j))).norm.pow 2).aestronglyMeasurable) 4
        (ae_of_all _ fun col ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have hb : ‖f (G.updateCol j col) - fBar f j (G.updateCol j col)‖ ≤ 2 :=
            (norm_sub_le _ _).trans (by
              linarith [hf1 (G.updateCol j col), norm_fBar_le hf1 j (G.updateCol j col)])
          nlinarith [norm_nonneg (f (G.updateCol j col) - fBar f j (G.updateCol j col))])
    have hi_b : Integrable (fun col ↦ ∑ i : Fin n, ∑ k : Fin n,
        ((fderiv ℝ f (G.updateCol j col) (Matrix.single k j 1)).ofLp i) ^ 2) (γn n) := by
      simp_rw [← hdf_upd G]
      have hcont_sum : Continuous (fun col ↦
          ∑ k : Fin n, ‖fderiv ℝ f (G.updateCol j col) (Matrix.single k j 1)‖ ^ 2) :=
        continuous_finsetSum Finset.univ fun k _ ↦
          (hdf_cont k).comp (continuous_updateCol_right G j)
      exact Integrable.of_bound hcont_sum.aestronglyMeasurable
        (n * n * B' ^ 2) (ae_of_all _ fun col ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), hdf_upd]
          calc ∑ i : Fin n, ∑ k : Fin n,
                ((fderiv ℝ f (G.updateCol j col) (Matrix.single k j 1)).ofLp i) ^ 2
              ≤ ∑ _ : Fin n, ∑ _ : Fin n, B' ^ 2 :=
                Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ by
                  rw [← sq_abs]
                  exact pow_le_pow_left₀ (abs_nonneg _) ((hB _ _ _ _).trans (le_max_left _ _)) 2
            _ = n * n * B' ^ 2 := by simp; ring)
    have hadd := integral_add hi_a hi_b
    have h1 := (hslice G).1
    have h2 := (hslice G).2
    have hconst2 : ∫ col, 2 * ∑ k : Fin n,
          ‖fderiv ℝ f (G.updateCol j col) (Matrix.single k j 1)‖ ^ 2 ∂γn n =
        2 * ∫ col, ∑ k : Fin n,
          ‖fderiv ℝ f (G.updateCol j col) (Matrix.single k j 1)‖ ^ 2 ∂γn n :=
      integral_const_mul _ _
    simp_rw [hstein_upd]
    have hlhs_le : ∫ col, (∑ i : Fin n, col i * ((f (G.updateCol j col)).ofLp i -
            ∫ c, (f (G.updateCol j c)).ofLp i ∂γn n) -
          ∑ i : Fin n, (fderiv ℝ f (G.updateCol j col) (Matrix.single i j 1)).ofLp i) ^ 2 ∂γn n ≤
        2 * ∫ col, ∑ i : Fin n, ∑ k : Fin n,
          ((fderiv ℝ f (G.updateCol j col) (Matrix.single k j 1)).ofLp i) ^ 2 ∂γn n := by
      linarith
    simpa only [← hdf_upd] using hlhs_le
  exact ⟨hle1, hle2⟩

/-- **Smooth Gaussian chi-square moment inequality (`L²`-gradient form).** For `C²` bounded
`f : Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin n)` with `‖f‖ ≤ 1` and bounded first/second
derivatives,
`𝔼[|p ‖f(G)‖² - ∑_j (⟨f(G), G_{·,j}⟩ - ∑_i ∂_{ij} f_i(G))²|] ≤
  9 * (√p * √(1 + 𝔼[∑_{i,j} ‖∂_{ij} f(G)‖²]) + 𝔼[∑_{i,j} ‖∂_{ij} f(G)‖²])`. -/
theorem chiSquare_moment_bound_l2_smooth {n p : ℕ}
    {f : Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 2 f) (hf1 : ∀ G, ‖f G‖ ≤ 1)
    (hB : ∃ B, ∀ G i k j, |(fderiv ℝ f G (Matrix.single k j 1)).ofLp i| ≤ B)
    (hC : ∃ C, ∀ G i k₁ j₁ k₂ j₂,
      |fderiv ℝ (fun M ↦ (fderiv ℝ f M (Matrix.single k₁ j₁ 1)).ofLp i) G
        (Matrix.single k₂ j₂ 1)| ≤ C) :
    ∫ G, |(p : ℝ) * ‖f G‖ ^ 2 - ∑ j : Fin p,
        (⟪f G, WithLp.toLp 2 (fun i : Fin n ↦ G i j)⟫_ℝ -
          ∑ i : Fin n, (fderiv ℝ f G (Matrix.single i j 1)).ofLp i) ^ 2|
        ∂(TauCeti.Probability.stdGaussianMatrix n p) ≤
      9 * (Real.sqrt p * Real.sqrt (1 + ∫ G, ∑ k : Fin n, ∑ j : Fin p,
          ‖fderiv ℝ f G (Matrix.single k j 1)‖ ^ 2 ∂(TauCeti.Probability.stdGaussianMatrix n p)) +
        ∫ G, ∑ k : Fin n, ∑ j : Fin p, ‖fderiv ℝ f G (Matrix.single k j 1)‖ ^ 2
          ∂(TauCeti.Probability.stdGaussianMatrix n p)) := by
  obtain ⟨B, hB⟩ := hB
  set B' := max B 0
  set Dcol : Fin p → ℝ := fun j ↦
    ∫ G, (∑ k : Fin n, ‖fderiv ℝ f G (Matrix.single k j 1)‖ ^ 2) ∂μG n p
  set D : ℝ := ∫ G, ∑ k : Fin n, ∑ j : Fin p, ‖fderiv ℝ f G (Matrix.single k j 1)‖ ^ 2 ∂μG n p
  have hdf_single_cont (k : Fin n) (j : Fin p) :
      Continuous (fun G : Matrix (Fin n) (Fin p) ℝ ↦ fderiv ℝ f G (Matrix.single k j 1)) := by
    have h1 : ContDiff ℝ 1 (fun q : Matrix (Fin n) (Fin p) ℝ × Matrix (Fin n) (Fin p) ℝ ↦
        fderiv ℝ f q.1 q.2) := hf.contDiff_fderiv_apply (m := 1) (by norm_num)
    exact h1.continuous.comp (continuous_id.prodMk continuous_const)
  have hdf_cont (k : Fin n) (j : Fin p) :
      Continuous (fun G : Matrix (Fin n) (Fin p) ℝ ↦ ‖fderiv ℝ f G (Matrix.single k j 1)‖ ^ 2) :=
    (hdf_single_cont k j).norm.pow 2
  have hdf_col_int (j : Fin p) :
      Integrable (fun G ↦ ∑ k : Fin n, ‖fderiv ℝ f G (Matrix.single k j 1)‖ ^ 2) (μG n p) :=
    integrable_finsetSum Finset.univ fun k _ ↦
      Integrable.of_bound (hdf_cont k j).aestronglyMeasurable (n * B' ^ 2)
        (ae_of_all _ fun G ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), EuclideanSpace.real_norm_sq_eq]
          calc ∑ i : Fin n, ((fderiv ℝ f G (Matrix.single k j 1)).ofLp i) ^ 2
              ≤ ∑ _ : Fin n, B' ^ 2 := Finset.sum_le_sum fun i _ ↦ by
                rw [← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) ((hB _ _ _ _).trans (le_max_left _ _)) 2
            _ = n * B' ^ 2 := by simp)
  have hD_eq : D = ∑ j : Fin p, Dcol j := by
    have hswap : (fun G ↦ ∑ k : Fin n, ∑ j : Fin p, ‖fderiv ℝ f G (Matrix.single k j 1)‖ ^ 2) =
        fun G ↦ ∑ j : Fin p, ∑ k : Fin n, ‖fderiv ℝ f G (Matrix.single k j 1)‖ ^ 2 :=
      funext fun _ ↦ Finset.sum_comm
    change ∫ G, ∑ k : Fin n, ∑ j : Fin p, ‖fderiv ℝ f G (Matrix.single k j 1)‖ ^ 2 ∂μG n p = _
    rw [hswap, integral_finsetSum Finset.univ fun j _ ↦ hdf_col_int j]
  have hDcol_nn (j : Fin p) : 0 ≤ Dcol j :=
    integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hD_nn : 0 ≤ D := by rw [hD_eq]; exact Finset.sum_nonneg fun j _ ↦ hDcol_nn j
  have hcol_est (j : Fin p) := integral_steinCol_sub_wTilde_sq_le hf hf1 ⟨B, hB⟩ hC j
  have hfBar_cont (j : Fin p) : Continuous (fBar f j) := continuous_fBar hf.continuous hf1 j
  have hwTilde_mem2 (j : Fin p) : MemLp (wTilde f j) 2 (μG n p) :=
    memLp_col_inner_eval (hfBar_cont j) (norm_fBar_le hf1 j) j 2
  have hsteinCol_mem2 (j : Fin p) : MemLp (steinCol f j) 2 (μG n p) := by
    have hm1 := memLp_col_inner_eval hf.continuous hf1 j 2
    have hm2 : MemLp (fun G : Matrix (Fin n) (Fin p) ℝ ↦
        ∑ i : Fin n, (fderiv ℝ f G (Matrix.single i j 1)).ofLp i) 2 (μG n p) :=
      memLp_finsetSum Finset.univ fun i _ ↦
        MemLp.of_bound
          ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).continuous.comp
            (PiLp.continuous_ofLp _ _)).comp (hdf_single_cont i j)).aestronglyMeasurable)
          B' (ae_of_all _ fun G ↦ by
            rw [Real.norm_eq_abs]; exact (hB _ _ _ _).trans (le_max_left _ _))
    exact hm1.sub hm2
  have hwTilde_sq_int (j : Fin p) : Integrable (fun G ↦ (wTilde f j G) ^ 2) (μG n p) :=
    (hwTilde_mem2 j).integrable_sq
  have hsteinCol_sq_int (j : Fin p) : Integrable (fun G ↦ (steinCol f j G) ^ 2) (μG n p) :=
    (hsteinCol_mem2 j).integrable_sq
  have hwTilde_sq_le (j : Fin p) : ∫ G, (wTilde f j G) ^ 2 ∂μG n p ≤ 1 := by
    have hzero : ∫ G, ((wTilde f j G) ^ 2 - ‖fBar f j G‖ ^ 2) ∂μG n p = 0 := by
      have hmem := memLp_centered_col_quad (hfBar_cont j) (norm_fBar_le hf1 j) j
      have hmem1 : Integrable (fun G ↦ (wTilde f j G) ^ 2 - ‖fBar f j G‖ ^ 2) (μG n p) :=
        hmem.integrable one_le_two
      rw [← integral_updateCol_stdGaussianMatrix j hmem1]
      exact integral_eq_zero_of_ae (ae_of_all _ fun G ↦
        integral_centered_col_quad_update_eq_zero j (fBar_updateCol f j) G)
    have hfBar_sq_int : Integrable (fun G ↦ ‖fBar f j G‖ ^ 2) (μG n p) :=
      Integrable.of_bound (((hfBar_cont j).norm.pow 2).aestronglyMeasurable) 1
        (ae_of_all _ fun G ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          nlinarith [norm_fBar_le hf1 j G, norm_nonneg (fBar f j G)])
    rw [integral_sub (hwTilde_sq_int j) hfBar_sq_int] at hzero
    have hle1 : ∫ G, ‖fBar f j G‖ ^ 2 ∂μG n p ≤ 1 := by
      calc ∫ G, ‖fBar f j G‖ ^ 2 ∂μG n p
          ≤ ∫ _ : Matrix (Fin n) (Fin p) ℝ, (1 : ℝ) ∂μG n p :=
            integral_mono hfBar_sq_int (integrable_const 1) fun G ↦ by
              nlinarith [norm_fBar_le hf1 j G, norm_nonneg (fBar f j G)]
        _ = 1 := by simp
    linarith
  -- Step A: `E[|∑_j (steinCol_j^2 - wTilde_j^2)|] ≤ 2 D + 2 √(2 p D)`.
  have hStepA :
      ∫ G, |∑ j : Fin p, (steinCol f j G) ^ 2 - ∑ j : Fin p, (wTilde f j G) ^ 2| ∂μG n p ≤
        2 * D + 2 * Real.sqrt (2 * p * D) := by
    have hpt (G : Matrix (Fin n) (Fin p) ℝ) :
        |∑ j : Fin p, (steinCol f j G) ^ 2 - ∑ j : Fin p, (wTilde f j G) ^ 2| ≤
          ∑ j : Fin p, (steinCol f j G - wTilde f j G) ^ 2 +
            2 * ∑ j : Fin p, |steinCol f j G - wTilde f j G| * |wTilde f j G| := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hsq : (steinCol f j G) ^ 2 - (wTilde f j G) ^ 2 =
          (steinCol f j G - wTilde f j G) ^ 2 +
            2 * (steinCol f j G - wTilde f j G) * wTilde f j G := by ring
      rw [hsq]
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_mul, abs_of_nonneg zero_le_two, mul_assoc]
    have hL_int : Integrable
        (fun G ↦ |∑ j : Fin p, (steinCol f j G) ^ 2 - ∑ j : Fin p, (wTilde f j G) ^ 2|) (μG n p) :=
      ((integrable_finsetSum Finset.univ fun j _ ↦ hsteinCol_sq_int j).sub
        (integrable_finsetSum Finset.univ fun j _ ↦ hwTilde_sq_int j)).abs
    have hR1_int : Integrable
        (fun G ↦ ∑ j : Fin p, (steinCol f j G - wTilde f j G) ^ 2) (μG n p) :=
      integrable_finsetSum Finset.univ fun j _ ↦
        ((hsteinCol_mem2 j).sub (hwTilde_mem2 j)).integrable_sq
    have hR2_int : Integrable
        (fun G ↦ 2 * ∑ j : Fin p, |steinCol f j G - wTilde f j G| * |wTilde f j G|) (μG n p) :=
      (integrable_finsetSum Finset.univ fun j _ ↦
        (((hsteinCol_mem2 j).sub (hwTilde_mem2 j)).abs.integrable_mul
          (hwTilde_mem2 j).abs)).const_mul 2
    have hm : ∫ G, |∑ j : Fin p, (steinCol f j G) ^ 2 - ∑ j : Fin p, (wTilde f j G) ^ 2| ∂μG n p ≤
        ∫ G, (∑ j : Fin p, (steinCol f j G - wTilde f j G) ^ 2 +
          2 * ∑ j : Fin p, |steinCol f j G - wTilde f j G| * |wTilde f j G|) ∂μG n p :=
      integral_mono hL_int (hR1_int.add hR2_int) hpt
    have hi_s1 (j : Fin p) : Integrable (fun G ↦ (steinCol f j G - wTilde f j G) ^ 2) (μG n p) :=
      ((hsteinCol_mem2 j).sub (hwTilde_mem2 j)).integrable_sq
    have hi_s2 (j : Fin p) : Integrable
        (fun G ↦ |steinCol f j G - wTilde f j G| * |wTilde f j G|) (μG n p) :=
      ((hsteinCol_mem2 j).sub (hwTilde_mem2 j)).abs.integrable_mul (hwTilde_mem2 j).abs
    rw [integral_add hR1_int hR2_int, integral_finsetSum Finset.univ fun j _ ↦ hi_s1 j,
      integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hi_s2 j] at hm
    have hsum1 : ∑ j : Fin p, ∫ G, (steinCol f j G - wTilde f j G) ^ 2 ∂μG n p ≤ 2 * D := by
      calc ∑ j : Fin p, ∫ G, (steinCol f j G - wTilde f j G) ^ 2 ∂μG n p
          ≤ ∑ j : Fin p, 2 * Dcol j := Finset.sum_le_sum fun j _ ↦ (hcol_est j).2
        _ = 2 * D := by rw [← Finset.mul_sum, hD_eq]
    have hsum2 : ∑ j : Fin p, ∫ G, |steinCol f j G - wTilde f j G| * |wTilde f j G| ∂μG n p ≤
        Real.sqrt (2 * p * D) := by
      have hj (j : Fin p) :
          ∫ G, |steinCol f j G - wTilde f j G| * |wTilde f j G| ∂μG n p ≤
            Real.sqrt (2 * Dcol j) := by
        have hcs := integral_mul_le_sqrt_sq_mul_sq
          ((hsteinCol_mem2 j).sub (hwTilde_mem2 j)).abs (hwTilde_mem2 j).abs
        have hsq1 : ∫ G, |steinCol f j G - wTilde f j G| ^ 2 ∂μG n p ≤ 2 * Dcol j := by
          simp_rw [sq_abs]; exact (hcol_est j).2
        have hsq2 : ∫ G, |wTilde f j G| ^ 2 ∂μG n p ≤ 1 := by
          simp_rw [sq_abs]; exact hwTilde_sq_le j
        have hmul := mul_le_mul (Real.sqrt_le_sqrt hsq1) (Real.sqrt_le_sqrt hsq2)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        rw [Real.sqrt_one, mul_one] at hmul
        exact hcs.trans hmul
      calc ∑ j : Fin p, ∫ G, |steinCol f j G - wTilde f j G| * |wTilde f j G| ∂μG n p
          ≤ ∑ j : Fin p, Real.sqrt (2 * Dcol j) := Finset.sum_le_sum fun j _ ↦ hj j
        _ ≤ Real.sqrt (Finset.univ.card : ℝ) * Real.sqrt (∑ j : Fin p, 2 * Dcol j) :=
            sum_sqrt_le_sqrt_card_mul_sum Finset.univ fun j _ ↦ by linarith [hDcol_nn j]
        _ = Real.sqrt (2 * p * D) := by
            rw [Finset.card_fin, ← Finset.mul_sum, ← hD_eq, ← Real.sqrt_mul (Nat.cast_nonneg p)]
            congr 1; ring
    linarith
  -- Step B: `E[|∑_j (‖fBar j‖^2 - ‖f‖^2)|] ≤ 2 √(p D)`.
  have hStepB :
      ∫ G, |∑ j : Fin p, ‖fBar f j G‖ ^ 2 - (p : ℝ) * ‖f G‖ ^ 2| ∂μG n p ≤
        2 * Real.sqrt (p * D) := by
    have hpt (G : Matrix (Fin n) (Fin p) ℝ) :
        |∑ j : Fin p, ‖fBar f j G‖ ^ 2 - (p : ℝ) * ‖f G‖ ^ 2| ≤
          2 * ∑ j : Fin p, ‖f G - fBar f j G‖ := by
      have hp_eq : ∑ j : Fin p, ‖fBar f j G‖ ^ 2 - (p : ℝ) * ‖f G‖ ^ 2 =
          ∑ j : Fin p, (‖fBar f j G‖ ^ 2 - ‖f G‖ ^ 2) := by simp [Finset.sum_sub_distrib]
      rw [hp_eq]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hsq : |‖fBar f j G‖ ^ 2 - ‖f G‖ ^ 2| =
          |‖fBar f j G‖ - ‖f G‖| * (‖fBar f j G‖ + ‖f G‖) := by
        rw [sq_sub_sq, mul_comm, abs_mul,
          abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      rw [hsq, norm_sub_rev]
      have h1 : |‖fBar f j G‖ - ‖f G‖| ≤ ‖fBar f j G - f G‖ := abs_norm_sub_norm_le _ _
      have h2 : ‖fBar f j G‖ + ‖f G‖ ≤ 2 := by linarith [norm_fBar_le hf1 j G, hf1 G]
      calc |‖fBar f j G‖ - ‖f G‖| * (‖fBar f j G‖ + ‖f G‖)
          ≤ ‖fBar f j G - f G‖ * 2 := mul_le_mul h1 h2 (by positivity) (norm_nonneg _)
        _ = 2 * ‖fBar f j G - f G‖ := mul_comm _ _
    have hnorm_mem (j : Fin p) : MemLp (fun G ↦ ‖f G - fBar f j G‖) 2 (μG n p) :=
      MemLp.of_bound (hf.continuous.sub (hfBar_cont j)).norm.aestronglyMeasurable 2
        (ae_of_all _ fun G ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact (norm_sub_le _ _).trans (by linarith [hf1 G, norm_fBar_le hf1 j G]))
    have hR_int : Integrable (fun G ↦ 2 * ∑ j : Fin p, ‖f G - fBar f j G‖) (μG n p) :=
      (integrable_finsetSum Finset.univ fun j _ ↦ (hnorm_mem j).integrable one_le_two).const_mul 2
    have hL_int : Integrable
        (fun G ↦ |∑ j : Fin p, ‖fBar f j G‖ ^ 2 - (p : ℝ) * ‖f G‖ ^ 2|) (μG n p) := by
      have hi_fbar : Integrable (fun G ↦ ∑ j : Fin p, ‖fBar f j G‖ ^ 2) (μG n p) :=
        integrable_finsetSum Finset.univ fun j _ ↦
          Integrable.of_bound (((hfBar_cont j).norm.pow 2).aestronglyMeasurable) 1
            (ae_of_all _ fun G ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
              nlinarith [norm_fBar_le hf1 j G, norm_nonneg (fBar f j G)])
      have hi_pf : Integrable (fun G ↦ (p : ℝ) * ‖f G‖ ^ 2) (μG n p) :=
        Integrable.of_bound
          (continuous_const.mul (hf.continuous.norm.pow 2)).aestronglyMeasurable p
          (ae_of_all _ fun G ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg p) (sq_nonneg _))]
            have h1 : ‖f G‖ ^ 2 ≤ 1 := by nlinarith [hf1 G, norm_nonneg (f G)]
            nlinarith [Nat.cast_nonneg (α := ℝ) p])
      exact (hi_fbar.sub hi_pf).abs
    have hm := integral_mono hL_int hR_int hpt
    rw [integral_const_mul,
      integral_finsetSum Finset.univ fun j _ ↦ (hnorm_mem j).integrable one_le_two] at hm
    have hsum_j : ∑ j : Fin p, ∫ G, ‖f G - fBar f j G‖ ∂μG n p ≤ Real.sqrt (p * D) := by
      have hj (j : Fin p) : ∫ G, ‖f G - fBar f j G‖ ∂μG n p ≤ Real.sqrt (Dcol j) := by
        have h1 := integral_abs_le_sqrt_sq_of_memLp (hnorm_mem j)
        have h1' : ∫ G, |‖f G - fBar f j G‖| ∂μG n p = ∫ G, ‖f G - fBar f j G‖ ∂μG n p :=
          integral_congr_ae (ae_of_all _ fun G ↦ abs_of_nonneg (norm_nonneg _))
        rw [h1'] at h1
        exact h1.trans (Real.sqrt_le_sqrt (hcol_est j).1)
      calc ∑ j : Fin p, ∫ G, ‖f G - fBar f j G‖ ∂μG n p
          ≤ ∑ j : Fin p, Real.sqrt (Dcol j) := Finset.sum_le_sum fun j _ ↦ hj j
        _ ≤ Real.sqrt (Finset.univ.card : ℝ) * Real.sqrt (∑ j : Fin p, Dcol j) :=
            sum_sqrt_le_sqrt_card_mul_sum Finset.univ fun j _ ↦ hDcol_nn j
        _ = Real.sqrt (p * D) := by
            rw [Finset.card_fin, ← hD_eq, ← Real.sqrt_mul (Nat.cast_nonneg p)]
    linarith
  let X : Fin p → Matrix (Fin n) (Fin p) ℝ → ℝ := fun j G ↦ (wTilde f j G) ^ 2 - ‖fBar f j G‖ ^ 2
  have hX_mem2 (j : Fin p) : MemLp (X j) 2 (μG n p) :=
    memLp_centered_col_quad (hfBar_cont j) (norm_fBar_le hf1 j) j
  have hX_diag (j : Fin p) : ∫ G, (X j G) ^ 2 ∂μG n p ≤ 2 := by
    rw [← integral_updateCol_stdGaussianMatrix j (hX_mem2 j).integrable_sq]
    have hle : ∫ G, (∫ col, (X j (G.updateCol j col)) ^ 2 ∂γn n) ∂μG n p ≤
        ∫ _ : Matrix (Fin n) (Fin p) ℝ, (2 : ℝ) ∂μG n p := by
      refine integral_mono
        (((measurePreserving_updateCol_stdGaussianMatrix (n := n) j).integrable_comp_of_integrable
          (hX_mem2 j).integrable_sq).integral_prod_left)
        (integrable_const 2) fun G ↦ ?_
      let aE : EuclideanSpace ℝ (Fin n) := fBar f j G
      have hmp : MeasurePreserving (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n))
          (γn n) (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
        ⟨WithLp.measurable_toLp 2 _, map_pi_eq_stdGaussian⟩
      have hcont : Continuous
          (fun y : EuclideanSpace ℝ (Fin n) ↦ (⟪aE, y⟫_ℝ ^ 2 - ‖aE‖ ^ 2) ^ 2) := by
        fun_prop
      have hquad : ∫ col, (X j (G.updateCol j col)) ^ 2 ∂γn n = 2 * ‖aE‖ ^ 4 := by
        have h1 : ∫ y, (⟪aE, y⟫_ℝ ^ 2 - ‖aE‖ ^ 2) ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
            2 * ‖aE‖ ^ 4 := by
          have hm4 := TauCeti.Probability.integral_pow_four_inner_stdGaussian aE
          have hm2 := TauCeti.Probability.integral_sq_inner_stdGaussian aE
          have hi4 : Integrable (fun y ↦ ⟪aE, y⟫_ℝ ^ 4)
              (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
            simpa only [Real.norm_eq_abs, (by decide : Even 4).pow_abs] using
              (TauCeti.Probability.memLp_inner_stdGaussian aE 4
                ENNReal.ofNat_ne_top).integrable_norm_pow (by norm_num)
          have hi2c : Integrable (fun y ↦ 2 * ‖aE‖ ^ 2 * ⟪aE, y⟫_ℝ ^ 2)
              (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
            (TauCeti.Probability.memLp_inner_stdGaussian aE 2
              ENNReal.ofNat_ne_top).integrable_sq.const_mul _
          have hi_diff : Integrable (fun y ↦ ⟪aE, y⟫_ℝ ^ 4 - 2 * ‖aE‖ ^ 2 * ⟪aE, y⟫_ℝ ^ 2)
              (stdGaussian (EuclideanSpace ℝ (Fin n))) := hi4.sub hi2c
          have hexp : ∫ y, (⟪aE, y⟫_ℝ ^ 2 - ‖aE‖ ^ 2) ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
              ∫ y, ((⟪aE, y⟫_ℝ ^ 4 - 2 * ‖aE‖ ^ 2 * ⟪aE, y⟫_ℝ ^ 2) + ‖aE‖ ^ 4)
                ∂stdGaussian (EuclideanSpace ℝ (Fin n)) :=
            integral_congr_ae (ae_of_all _ fun y ↦ by ring)
          rw [hexp, integral_add hi_diff (integrable_const _), integral_sub hi4 hi2c,
            integral_const_mul, integral_const, hm4, hm2]
          simp only [probReal_univ, smul_eq_mul, one_mul]; ring
        rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hcont.aestronglyMeasurable] at h1
        refine (integral_congr_ae (ae_of_all _ fun col ↦ ?_)).trans h1
        dsimp only [X, wTilde, aE]
        rw [fBar_updateCol]
        congr 2
        simp only [colVec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
          Matrix.updateCol_self]
      rw [hquad]
      have ha2 : ‖aE‖ ^ 2 ≤ 1 := by nlinarith [norm_fBar_le hf1 j G, norm_nonneg aE]
      nlinarith [sq_nonneg ‖aE‖]
    simpa using hle
  have hfBar_sub_fBar2_le {r s : Fin p} (hrs : r ≠ s) :
      ∫ G, ‖fBar f r G - fBar2 f r s G‖ ^ 2 ∂μG n p ≤ Dcol s := by
    have hfBar2_cont := continuous_fBar2 hf.continuous hf1 r s
    have hfb_int : Integrable (fun G ↦ ‖fBar f r G - fBar2 f r s G‖ ^ 2) (μG n p) :=
      Integrable.of_bound (((hfBar_cont r).sub hfBar2_cont).norm.pow 2).aestronglyMeasurable 4
        (ae_of_all _ fun G ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have hb : ‖fBar f r G - fBar2 f r s G‖ ≤ 2 :=
            (norm_sub_le _ _).trans (by linarith [norm_fBar_le hf1 r G, norm_fBar2_le hf1 r s G])
          nlinarith [norm_nonneg (fBar f r G - fBar2 f r s G)])
    have hf_sub_int : Integrable (fun G ↦ ‖f G - fBar f s G‖ ^ 2) (μG n p) :=
      Integrable.of_bound (((hf.continuous.sub (hfBar_cont s)).norm.pow 2).aestronglyMeasurable) 4
        (ae_of_all _ fun G ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have hb : ‖f G - fBar f s G‖ ≤ 2 :=
            (norm_sub_le _ _).trans (by linarith [hf1 G, norm_fBar_le hf1 s G])
          nlinarith [norm_nonneg (f G - fBar f s G)])
    have hRHS_int :=
      ((measurePreserving_updateCol_stdGaussianMatrix (n := n) r).integrable_comp_of_integrable
        hf_sub_int).integral_prod_left
    calc ∫ G, ‖fBar f r G - fBar2 f r s G‖ ^ 2 ∂μG n p
        ≤ ∫ G, (∫ u, ‖f (G.updateCol r u) - fBar f s (G.updateCol r u)‖ ^ 2 ∂γn n) ∂μG n p := by
          refine integral_mono hfb_int hRHS_int fun G ↦ ?_
          have hsub_int : fBar f r G - fBar2 f r s G =
              ∫ u, (f (G.updateCol r u) - fBar f s (G.updateCol r u)) ∂γn n := by
            have h1 : fBar2 f r s G = ∫ u, fBar f s (G.updateCol r u) ∂γn n := by
              rw [fBar2_symm hrs G]
              exact fBar2_eq_integral_fBar hf.continuous hf1 hrs.symm G
            have hi1 : Integrable (fun u ↦ f (G.updateCol r u)) (γn n) :=
              Integrable.of_bound
                (hf.continuous.comp (continuous_updateCol_right G r)).aestronglyMeasurable 1
                (ae_of_all _ fun _ ↦ hf1 _)
            have hi2 : Integrable (fun u ↦ fBar f s (G.updateCol r u)) (γn n) :=
              Integrable.of_bound
                ((hfBar_cont s).comp (continuous_updateCol_right G r)).aestronglyMeasurable 1
                (ae_of_all _ fun _ ↦ norm_fBar_le hf1 s _)
            rw [fBar, h1, integral_sub hi1 hi2]
          rw [hsub_int]
          have hmem : MemLp (fun u ↦ ‖f (G.updateCol r u) - fBar f s (G.updateCol r u)‖) 2 (γn n) :=
            MemLp.of_bound
              (((hf.continuous.comp (continuous_updateCol_right G r)).sub
                ((hfBar_cont s).comp (continuous_updateCol_right G r))).norm.aestronglyMeasurable)
              2 (ae_of_all _ fun u ↦ by
                rw [Real.norm_of_nonneg (norm_nonneg _)]
                exact (norm_sub_le _ _).trans (by
                  linarith [hf1 (G.updateCol r u), norm_fBar_le hf1 s (G.updateCol r u)]))
          have hcs := integral_abs_le_sqrt_sq_of_memLp hmem
          have hcs' : ∫ u, ‖f (G.updateCol r u) - fBar f s (G.updateCol r u)‖ ∂γn n ≤
              Real.sqrt (∫ u, ‖f (G.updateCol r u) - fBar f s (G.updateCol r u)‖ ^ 2 ∂γn n) := by
            simpa only [abs_of_nonneg (norm_nonneg _)] using hcs
          calc ‖∫ u, (f (G.updateCol r u) - fBar f s (G.updateCol r u)) ∂γn n‖ ^ 2
              ≤ (∫ u, ‖f (G.updateCol r u) - fBar f s (G.updateCol r u)‖ ∂γn n) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2
            _ ≤ (Real.sqrt
                  (∫ u, ‖f (G.updateCol r u) - fBar f s (G.updateCol r u)‖ ^ 2 ∂γn n)) ^ 2 :=
                pow_le_pow_left₀ (integral_nonneg fun _ ↦ norm_nonneg _) hcs' 2
            _ = ∫ u, ‖f (G.updateCol r u) - fBar f s (G.updateCol r u)‖ ^ 2 ∂γn n :=
                Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
      _ = ∫ G, ‖f G - fBar f s G‖ ^ 2 ∂μG n p :=
          integral_updateCol_stdGaussianMatrix r hf_sub_int
      _ ≤ Dcol s := (hcol_est s).1
  have hX_off {j k : Fin p} (hjk : j ≠ k) :
      ∫ G, X j G * X k G ∂μG n p ≤ 16 * Real.sqrt (Dcol k) * Real.sqrt (Dcol j) := by
    let Yjk : Matrix (Fin n) (Fin p) ℝ → ℝ := fun G ↦
      ⟪fBar2 f j k G, colVec G j⟫_ℝ ^ 2 - ‖fBar2 f j k G‖ ^ 2
    let Ykj : Matrix (Fin n) (Fin p) ℝ → ℝ := fun G ↦
      ⟪fBar2 f j k G, colVec G k⟫_ℝ ^ 2 - ‖fBar2 f j k G‖ ^ 2
    have hfBar2_cont := continuous_fBar2 hf.continuous hf1 j k
    have hYjk_mem2 : MemLp Yjk 2 (μG n p) :=
      memLp_centered_col_quad hfBar2_cont (norm_fBar2_le hf1 j k) j
    have hYkj_mem2 : MemLp Ykj 2 (μG n p) :=
      memLp_centered_col_quad hfBar2_cont (norm_fBar2_le hf1 j k) k
    have h_orth1 : ∫ G, Yjk G * X k G ∂μG n p = 0 := by
      have hint : Integrable (fun G ↦ Yjk G * X k G) (μG n p) :=
        hYjk_mem2.integrable_mul (hX_mem2 k)
      rw [← integral_updateCol_stdGaussianMatrix k hint]
      refine integral_eq_zero_of_ae (ae_of_all _ fun G ↦ ?_)
      have hY_c (v : Fin n → ℝ) : Yjk (G.updateCol k v) = Yjk G := by
        have hc : colVec (G.updateCol k v) j = colVec G j := by ext i; simp [colVec, hjk]
        simp only [Yjk, fBar2_updateCol_right, hc]
      simp_rw [hY_c, integral_const_mul]
      have hz := integral_centered_col_quad_update_eq_zero k (fBar_updateCol f k) G
      change ∫ v, X k (G.updateCol k v) ∂γn n = 0 at hz
      simpa using mul_eq_zero_of_right (Yjk G) hz
    have h_orth2 : ∫ G, X j G * Ykj G ∂μG n p = 0 := by
      have hint : Integrable (fun G ↦ X j G * Ykj G) (μG n p) :=
        (hX_mem2 j).integrable_mul hYkj_mem2
      rw [← integral_updateCol_stdGaussianMatrix j hint]
      refine integral_eq_zero_of_ae (ae_of_all _ fun G ↦ ?_)
      have hY_c (u : Fin n → ℝ) : Ykj (G.updateCol j u) = Ykj G := by
        have hc : colVec (G.updateCol j u) k = colVec G k := by ext i; simp [colVec, hjk.symm]
        simp only [Ykj, fBar2_updateCol_left, hc]
      simp_rw [hY_c, integral_mul_const]
      have hz := integral_centered_col_quad_update_eq_zero j (fBar_updateCol f j) G
      change ∫ u, X j (G.updateCol j u) ∂γn n = 0 at hz
      simpa using mul_eq_zero_of_left hz (Ykj G)
    have h_orth3 : ∫ G, Yjk G * Ykj G ∂μG n p = 0 := by
      have hint : Integrable (fun G ↦ Yjk G * Ykj G) (μG n p) := hYjk_mem2.integrable_mul hYkj_mem2
      rw [← integral_updateCol_stdGaussianMatrix j hint]
      refine integral_eq_zero_of_ae (ae_of_all _ fun G ↦ ?_)
      have hY_c (u : Fin n → ℝ) : Ykj (G.updateCol j u) = Ykj G := by
        have hc : colVec (G.updateCol j u) k = colVec G k := by ext i; simp [colVec, hjk.symm]
        simp only [Ykj, fBar2_updateCol_left, hc]
      simp_rw [hY_c, integral_mul_const]
      have hz := integral_centered_col_quad_update_eq_zero j (fBar2_updateCol_left f j k) G
      change ∫ u, Yjk (G.updateCol j u) ∂γn n = 0 at hz
      simpa using mul_eq_zero_of_left hz (Ykj G)
    have heq_cov : ∫ G, X j G * X k G ∂μG n p =
        ∫ G, (X j G - Yjk G) * (X k G - Ykj G) ∂μG n p := by
      have i1 : Integrable (fun G ↦ (X j G - Yjk G) * (X k G - Ykj G)) (μG n p) :=
        ((hX_mem2 j).sub hYjk_mem2).integrable_mul ((hX_mem2 k).sub hYkj_mem2)
      have i2 : Integrable (fun G ↦ Yjk G * X k G) (μG n p) := hYjk_mem2.integrable_mul (hX_mem2 k)
      have i3 : Integrable (fun G ↦ X j G * Ykj G) (μG n p) := (hX_mem2 j).integrable_mul hYkj_mem2
      have i4 : Integrable (fun G ↦ Yjk G * Ykj G) (μG n p) := hYjk_mem2.integrable_mul hYkj_mem2
      have hcongr : ∫ G, X j G * X k G ∂μG n p =
          ∫ G, (((X j G - Yjk G) * (X k G - Ykj G) + Yjk G * X k G + X j G * Ykj G) -
            Yjk G * Ykj G) ∂μG n p := integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
      have hsplit1 : ∫ G, (((X j G - Yjk G) * (X k G - Ykj G) + Yjk G * X k G + X j G * Ykj G) -
            Yjk G * Ykj G) ∂μG n p =
          ∫ G, ((X j G - Yjk G) * (X k G - Ykj G) + Yjk G * X k G + X j G * Ykj G) ∂μG n p -
            ∫ G, Yjk G * Ykj G ∂μG n p :=
        integral_sub ((i1.add i2).add i3) i4
      have hsplit2 : ∫ G, ((X j G - Yjk G) * (X k G - Ykj G) + Yjk G * X k G + X j G * Ykj G)
            ∂μG n p =
          ∫ G, ((X j G - Yjk G) * (X k G - Ykj G) + Yjk G * X k G) ∂μG n p +
            ∫ G, X j G * Ykj G ∂μG n p :=
        integral_add (i1.add i2) i3
      have hsplit3 : ∫ G, ((X j G - Yjk G) * (X k G - Ykj G) + Yjk G * X k G) ∂μG n p =
          ∫ G, (X j G - Yjk G) * (X k G - Ykj G) ∂μG n p + ∫ G, Yjk G * X k G ∂μG n p :=
        integral_add i1 i2
      rw [hcongr, hsplit1, hsplit2, hsplit3, h_orth1, h_orth2, h_orth3]; ring
    have hdiff_j : ∫ G, (X j G - Yjk G) ^ 2 ∂μG n p ≤ 16 * Dcol k :=
      (integral_centered_col_quad_sub_sq_le (hfBar_cont j) hfBar2_cont
        (norm_fBar_le hf1 j) (norm_fBar2_le hf1 j k) j
        (fBar_updateCol f j) (fBar2_updateCol_left f j k)).trans
        (mul_le_mul_of_nonneg_left (hfBar_sub_fBar2_le hjk) (by norm_num))
    have hdiff_k : ∫ G, (X k G - Ykj G) ^ 2 ∂μG n p ≤ 16 * Dcol j := by
      have hsym_eq : ∫ G, ‖fBar f k G - fBar2 f j k G‖ ^ 2 ∂μG n p =
          ∫ G, ‖fBar f k G - fBar2 f k j G‖ ^ 2 ∂μG n p := by
        refine integral_congr_ae (ae_of_all _ fun G ↦ ?_)
        dsimp only; rw [fBar2_symm hjk G]
      exact (integral_centered_col_quad_sub_sq_le (hfBar_cont k) hfBar2_cont
        (norm_fBar_le hf1 k) (norm_fBar2_le hf1 j k) k
        (fBar_updateCol f k) (fBar2_updateCol_right f j k)).trans
        (mul_le_mul_of_nonneg_left (hsym_eq.trans_le (hfBar_sub_fBar2_le hjk.symm)) (by norm_num))
    rw [heq_cov]
    have hcs : ∫ G, (X j G - Yjk G) * (X k G - Ykj G) ∂μG n p ≤
        Real.sqrt (∫ G, (X j G - Yjk G) ^ 2 ∂μG n p) *
          Real.sqrt (∫ G, (X k G - Ykj G) ^ 2 ∂μG n p) :=
      integral_mul_le_sqrt_sq_mul_sq ((hX_mem2 j).sub hYjk_mem2) ((hX_mem2 k).sub hYkj_mem2)
    have hmul := mul_le_mul (Real.sqrt_le_sqrt hdiff_j) (Real.sqrt_le_sqrt hdiff_k)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have h16 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num), h16] at hmul
    exact (hcs.trans hmul).trans_eq (by ring)
  have hStepC :
      ∫ G, |∑ j : Fin p, (wTilde f j G) ^ 2 - ∑ j : Fin p, ‖fBar f j G‖ ^ 2| ∂μG n p ≤
        Real.sqrt (2 * p + 16 * p * D) := by
    have hsum_mem : MemLp (fun G ↦ ∑ j : Fin p, X j G) 2 (μG n p) :=
      memLp_finsetSum Finset.univ fun j _ ↦ hX_mem2 j
    have habs_eq : ∫ G, |∑ j : Fin p, X j G| ∂μG n p =
        ∫ G, |∑ j : Fin p, (wTilde f j G) ^ 2 - ∑ j : Fin p, ‖fBar f j G‖ ^ 2| ∂μG n p :=
      integral_congr_ae (ae_of_all _ fun _ ↦ by simp [X, Finset.sum_sub_distrib])
    have hsq_le : ∫ G, (∑ j : Fin p, X j G) ^ 2 ∂μG n p ≤ 2 * p + 16 * p * D := by
      have hexp : (fun G ↦ (∑ j : Fin p, X j G) ^ 2) =
          fun G ↦ ∑ j : Fin p, ∑ k : Fin p, X j G * X k G := by
        funext G; rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
      have hi_jk (j k : Fin p) : Integrable (fun G ↦ X j G * X k G) (μG n p) :=
        (hX_mem2 j).integrable_mul (hX_mem2 k)
      rw [hexp, integral_finsetSum Finset.univ fun j _ ↦
          integrable_finsetSum Finset.univ fun k _ ↦ hi_jk j k]
      have hsplit (j : Fin p) :
          ∫ G, (∑ k : Fin p, X j G * X k G) ∂μG n p =
            ∫ G, (X j G) ^ 2 ∂μG n p +
              ∑ k ∈ Finset.univ.erase j, ∫ G, X j G * X k G ∂μG n p := by
        rw [integral_finsetSum Finset.univ fun k _ ↦ hi_jk j k,
          ← Finset.add_sum_erase Finset.univ (fun k ↦ ∫ G, X j G * X k G ∂μG n p)
            (Finset.mem_univ j)]
        congr 1; exact integral_congr_ae (ae_of_all _ fun G ↦ (sq (X j G)).symm)
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hdiag_sum : ∑ j : Fin p, ∫ G, (X j G) ^ 2 ∂μG n p ≤ 2 * p :=
        (Finset.sum_le_sum fun j _ ↦ hX_diag j).trans_eq (by simp; ring)
      have hoff_sum : ∑ j : Fin p, ∑ k ∈ Finset.univ.erase j, ∫ G, X j G * X k G ∂μG n p ≤
          16 * p * D := by
        have h1 : ∑ j : Fin p, ∑ k ∈ Finset.univ.erase j, ∫ G, X j G * X k G ∂μG n p ≤
            ∑ j : Fin p, ∑ k : Fin p, 16 * Real.sqrt (Dcol k) * Real.sqrt (Dcol j) :=
          Finset.sum_le_sum fun j _ ↦
            (Finset.sum_le_sum fun k hk ↦ hX_off (Finset.ne_of_mem_erase hk).symm).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j _)
                fun _ _ _ ↦ by positivity)
        have h2 : ∑ j : Fin p, ∑ k : Fin p, 16 * Real.sqrt (Dcol k) * Real.sqrt (Dcol j) =
            16 * (∑ j : Fin p, Real.sqrt (Dcol j)) ^ 2 := by
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        have h3 : (∑ j : Fin p, Real.sqrt (Dcol j)) ^ 2 ≤ p * D := by
          have hcs := sum_sqrt_le_sqrt_card_mul_sum Finset.univ fun j _ ↦ hDcol_nn j
          rw [Finset.card_fin, ← hD_eq] at hcs
          have hsq := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _) hcs 2
          rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg p), Real.sq_sqrt hD_nn] at hsq
        calc ∑ j : Fin p, ∑ k ∈ Finset.univ.erase j, ∫ G, X j G * X k G ∂μG n p
            ≤ 16 * (∑ j : Fin p, Real.sqrt (Dcol j)) ^ 2 := h1.trans_eq h2
          _ ≤ 16 * (p * D) := by gcongr
          _ = 16 * p * D := by ring
      linarith
    rw [← habs_eq]
    exact (integral_abs_le_sqrt_sq_of_memLp hsum_mem).trans (Real.sqrt_le_sqrt hsq_le)
  -- Combine Steps A, B, C via triangle inequality.
  have htri (G : Matrix (Fin n) (Fin p) ℝ) :
      |(p : ℝ) * ‖f G‖ ^ 2 - ∑ j : Fin p, (steinCol f j G) ^ 2| ≤
        |∑ j : Fin p, (steinCol f j G) ^ 2 - ∑ j : Fin p, (wTilde f j G) ^ 2| +
          |∑ j : Fin p, (wTilde f j G) ^ 2 - ∑ j : Fin p, ‖fBar f j G‖ ^ 2| +
          |∑ j : Fin p, ‖fBar f j G‖ ^ 2 - (p : ℝ) * ‖f G‖ ^ 2| := by
    rw [abs_sub_comm ((p : ℝ) * ‖f G‖ ^ 2)]
    have h1 := abs_add_le
      (∑ j : Fin p, (steinCol f j G) ^ 2 - ∑ j : Fin p, (wTilde f j G) ^ 2)
      (∑ j : Fin p, (wTilde f j G) ^ 2 - (p : ℝ) * ‖f G‖ ^ 2)
    have h2 := abs_add_le
      (∑ j : Fin p, (wTilde f j G) ^ 2 - ∑ j : Fin p, ‖fBar f j G‖ ^ 2)
      (∑ j : Fin p, ‖fBar f j G‖ ^ 2 - (p : ℝ) * ‖f G‖ ^ 2)
    have hid1 : (∑ j : Fin p, (steinCol f j G) ^ 2 - ∑ j : Fin p, (wTilde f j G) ^ 2) +
        (∑ j : Fin p, (wTilde f j G) ^ 2 - (p : ℝ) * ‖f G‖ ^ 2) =
        ∑ j : Fin p, (steinCol f j G) ^ 2 - (p : ℝ) * ‖f G‖ ^ 2 := by ring
    have hid2 : (∑ j : Fin p, (wTilde f j G) ^ 2 - ∑ j : Fin p, ‖fBar f j G‖ ^ 2) +
        (∑ j : Fin p, ‖fBar f j G‖ ^ 2 - (p : ℝ) * ‖f G‖ ^ 2) =
        ∑ j : Fin p, (wTilde f j G) ^ 2 - (p : ℝ) * ‖f G‖ ^ 2 := by ring
    rw [hid1] at h1; rw [hid2] at h2; linarith
  have hi_pf2 : Integrable (fun G ↦ (p : ℝ) * ‖f G‖ ^ 2) (μG n p) := by
    have hcont : Continuous (fun G ↦ (p : ℝ) * ‖f G‖ ^ 2) :=
      continuous_const.mul (hf.continuous.norm.pow 2)
    refine Integrable.of_bound hcont.aestronglyMeasurable p (ae_of_all _ fun G ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg p) (sq_nonneg _))]
    have h1 : ‖f G‖ ^ 2 ≤ 1 := by nlinarith [hf1 G, norm_nonneg (f G)]
    nlinarith [Nat.cast_nonneg (α := ℝ) p]
  have hi_LHS : Integrable
      (fun G ↦ |(p : ℝ) * ‖f G‖ ^ 2 - ∑ j : Fin p, (steinCol f j G) ^ 2|) (μG n p) :=
    (hi_pf2.sub (integrable_finsetSum Finset.univ fun j _ ↦ hsteinCol_sq_int j)).abs
  have hi_A : Integrable
      (fun G ↦ |∑ j : Fin p, (steinCol f j G) ^ 2 - ∑ j : Fin p, (wTilde f j G) ^ 2|) (μG n p) :=
    ((integrable_finsetSum Finset.univ fun j _ ↦ hsteinCol_sq_int j).sub
      (integrable_finsetSum Finset.univ fun j _ ↦ hwTilde_sq_int j)).abs
  have hi_C : Integrable
      (fun G ↦ |∑ j : Fin p, (wTilde f j G) ^ 2 - ∑ j : Fin p, ‖fBar f j G‖ ^ 2|) (μG n p) :=
    (integrable_finsetSum Finset.univ fun j _ ↦ (hX_mem2 j).integrable one_le_two).abs.congr
      (ae_of_all _ fun _ ↦ by simp [X, Finset.sum_sub_distrib])
  have hi_B : Integrable
      (fun G ↦ |∑ j : Fin p, ‖fBar f j G‖ ^ 2 - (p : ℝ) * ‖f G‖ ^ 2|) (μG n p) := by
    have hi_fbar : Integrable (fun G ↦ ∑ j : Fin p, ‖fBar f j G‖ ^ 2) (μG n p) :=
      integrable_finsetSum Finset.univ fun j _ ↦
        Integrable.of_bound (((hfBar_cont j).norm.pow 2).aestronglyMeasurable) 1
          (ae_of_all _ fun G ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            nlinarith [norm_fBar_le hf1 j G, norm_nonneg (fBar f j G)])
    exact (hi_fbar.sub hi_pf2).abs
  have hi_AC := hi_A.add hi_C
  have hmono := integral_mono hi_LHS (hi_AC.add hi_B) htri
  have hsplit_int :
      ∫ G, ((|∑ j : Fin p, (steinCol f j G) ^ 2 - ∑ j : Fin p, (wTilde f j G) ^ 2| +
          |∑ j : Fin p, (wTilde f j G) ^ 2 - ∑ j : Fin p, ‖fBar f j G‖ ^ 2|) +
        |∑ j : Fin p, ‖fBar f j G‖ ^ 2 - (p : ℝ) * ‖f G‖ ^ 2|) ∂μG n p =
        ∫ G, |∑ j : Fin p, (steinCol f j G) ^ 2 - ∑ j : Fin p, (wTilde f j G) ^ 2| ∂μG n p +
          ∫ G, |∑ j : Fin p, (wTilde f j G) ^ 2 - ∑ j : Fin p, ‖fBar f j G‖ ^ 2| ∂μG n p +
          ∫ G, |∑ j : Fin p, ‖fBar f j G‖ ^ 2 - (p : ℝ) * ‖f G‖ ^ 2| ∂μG n p := by
    have ha1 := integral_add hi_AC hi_B
    have ha2 := integral_add hi_A hi_C
    dsimp only [Pi.add_apply] at ha1 ha2
    rw [ha1, ha2]
  have hmono' : ∫ G, |(p : ℝ) * ‖f G‖ ^ 2 - ∑ j : Fin p, (steinCol f j G) ^ 2| ∂μG n p ≤
      ∫ G, |∑ j : Fin p, (steinCol f j G) ^ 2 - ∑ j : Fin p, (wTilde f j G) ^ 2| ∂μG n p +
        ∫ G, |∑ j : Fin p, (wTilde f j G) ^ 2 - ∑ j : Fin p, ‖fBar f j G‖ ^ 2| ∂μG n p +
        ∫ G, |∑ j : Fin p, ‖fBar f j G‖ ^ 2 - (p : ℝ) * ‖f G‖ ^ 2| ∂μG n p :=
    hmono.trans_eq hsplit_int
  have h1_alg : Real.sqrt (2 * p * D) ≤ Real.sqrt 2 * (Real.sqrt p * Real.sqrt (1 + D)) := by
    calc Real.sqrt (2 * p * D)
        ≤ Real.sqrt (2 * (p * (1 + D))) :=
          Real.sqrt_le_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) p])
      _ = Real.sqrt 2 * (Real.sqrt p * Real.sqrt (1 + D)) := by
          rw [Real.sqrt_mul zero_le_two, Real.sqrt_mul (Nat.cast_nonneg p)]
  have h2_alg : Real.sqrt (p * D) ≤ Real.sqrt p * Real.sqrt (1 + D) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg p)]
    exact Real.sqrt_le_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) p])
  have h3_alg : Real.sqrt (2 * p + 16 * p * D) ≤ 4 * (Real.sqrt p * Real.sqrt (1 + D)) := by
    have h16 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    calc Real.sqrt (2 * p + 16 * p * D)
        ≤ Real.sqrt (16 * (p * (1 + D))) :=
          Real.sqrt_le_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) p])
      _ = 4 * (Real.sqrt p * Real.sqrt (1 + D)) := by
          rw [Real.sqrt_mul (by norm_num), h16, Real.sqrt_mul (Nat.cast_nonneg p)]
  have hsq2 : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hprod_nn : 0 ≤ Real.sqrt p * Real.sqrt (1 + D) := by positivity
  have hcoeff :
      2 * Real.sqrt (2 * p * D) + Real.sqrt (2 * p + 16 * p * D) + 2 * Real.sqrt (p * D) ≤
        9 * (Real.sqrt p * Real.sqrt (1 + D)) := by
    calc 2 * Real.sqrt (2 * p * D) + Real.sqrt (2 * p + 16 * p * D) + 2 * Real.sqrt (p * D)
        ≤ 2 * (Real.sqrt 2 * (Real.sqrt p * Real.sqrt (1 + D))) +
            4 * (Real.sqrt p * Real.sqrt (1 + D)) + 2 * (Real.sqrt p * Real.sqrt (1 + D)) := by
          gcongr
      _ = (2 * Real.sqrt 2 + 6) * (Real.sqrt p * Real.sqrt (1 + D)) := by ring
      _ ≤ 9 * (Real.sqrt p * Real.sqrt (1 + D)) := by nlinarith [hsq2, hprod_nn]
  have hfin : ∫ G, |(p : ℝ) * ‖f G‖ ^ 2 - ∑ j : Fin p, (steinCol f j G) ^ 2| ∂μG n p ≤
      9 * (Real.sqrt p * Real.sqrt (1 + D) + D) := by linarith
  simpa only [steinCol, colVec] using hfin

end ChiSquareSmooth

end ProbabilityTheory
