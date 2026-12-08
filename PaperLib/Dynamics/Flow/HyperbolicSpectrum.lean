module

public import PaperLib.Dynamics.Flow.InvariantSubmanifold
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.ODE.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import TauCeti.Analysis.Polynomial.ContinuityOfRoots.Basic
import TauCeti.Topology.MetricSpace.SeparatedBalls

/-!
# Complexified Characteristic Polynomials, Spectral Counts, and Hyperbolic Persistence

This module develops complexified characteristic polynomials of real linear operators, algebraic
multiplicity counts of eigenvalues in the open right and left half-planes, coefficient-wise
continuity of characteristic polynomials, multiset root-ball matching and local persistence of
hyperbolicity near hyperbolic singularities, and concrete two-dimensional witnesses on
`EuclideanSpace ℝ (Fin 2)`:

1. **Complexified characteristic polynomial and real-part counts (`Dynamics.complexCharpoly`,
   `Dynamics.posRealPartEigenCount`, `Dynamics.negRealPartEigenCount`)**: base change
   $\chi_L^{\mathbb{C}} = \chi_L \otimes_{\mathbb{R}} \mathbb{C}$ of degree $\dim_{\mathbb{R}} V$,
   root characterization $z \in \mathrm{roots}(\chi_L^{\mathbb{C}}) \iff z \in
   \sigma_{\mathbb{C}}(L_{\mathbb{C}})$, and multiplicity counts for $\mathrm{Re}(z) > 0$ and
   $\mathrm{Re}(z) < 0$.
2. **Coefficient continuity and local hyperbolicity (`Dynamics.continuousAt_complexCharpoly_coeff`,
   `Dynamics.exists_pos_ball_roots_rel_of_isHyperbolicSingularity`,
   `Dynamics.exists_pos_ball_hyperbolic_of_isHyperbolicSingularity`)**: coefficient-wise continuity
   of $x \mapsto \chi_{A(x)}^{\mathbb{C}}$, multiset root-ball matching around the eigenvalues of
   $\mathrm{d}f_{x_0}$, and persistence of $\mathrm{Re}(w) \neq 0$ and half-plane eigenvalue counts
   on an open ball $B(x_0, \delta)$ around any hyperbolic singularity $x_0$ with $\mathrm{d}f$
   continuous at $x_0$.
3. **Separating spectral balls (`Dynamics.hyperbolic_trajectory_eigenvalues_separated_sign`)**:
   pairwise disjoint $\varepsilon$-balls around $\sigma_{\mathbb{C}}(\mathrm{d}f_{x_0})$
   preserving strict real-part signs and localizing every perturbed eigenvalue on $B(x_0, \delta)$.
4. **Planar saddle and quadratic fold witnesses (`Dynamics.saddleField`, `Dynamics.foldField`)**:
   `[Nontrivial]` witnesses on `EuclideanSpace ℝ (Fin 2)` contrasting the hyperbolic saddle
   $(-x_1, x_2)$ with the quadratic fold $(x_1^2, -x_2)$ across $x_1 = 0$, with integral curves via
   `IsIntegralCurveOn`.

## Main declarations

* `Dynamics.complexCharpoly`, `Dynamics.complexCharpoly_def`, `Dynamics.complexCharpoly_coeff`,
  `Dynamics.monic_complexCharpoly`, `Dynamics.natDegree_complexCharpoly`,
  `Dynamics.mem_roots_complexCharpoly_iff`.
* `Dynamics.posRealPartEigenCount`, `Dynamics.posRealPartEigenCount_def`,
  `Dynamics.negRealPartEigenCount`, `Dynamics.negRealPartEigenCount_def`,
  `Dynamics.posRealPartEigenCount_add_negRealPartEigenCount_of_re_ne_zero`.
* `Dynamics.continuousAt_complexCharpoly_coeff`,
  `Dynamics.exists_pos_ball_roots_rel_of_isHyperbolicSingularity`,
  `Dynamics.exists_pos_ball_hyperbolic_of_isHyperbolicSingularity`,
  `Dynamics.hyperbolic_trajectory_eigenvalues_separated_sign`.
* `Dynamics.saddleField`, `Dynamics.saddleField_apply`,
  `Dynamics.isHyperbolicSingularity_saddleField`, `Dynamics.complexifiedSpectrum_saddleField`,
  `Dynamics.eigenCount_saddleField`, `Dynamics.saddleTrajectory`,
  `Dynamics.isIntegralCurveOn_saddleTrajectory`, `Dynamics.foldField`, `Dynamics.foldField_apply`,
  `Dynamics.complexifiedSpectrum_foldField`, `Dynamics.not_isHyperbolicSingularity_foldField_zero`,
  `Dynamics.eigenCount_foldField_neg`, `Dynamics.eigenCount_foldField_pos`,
  `Dynamics.foldTrajectory`, `Dynamics.isIntegralCurveOn_foldTrajectory`,
  `Dynamics.foldAxisBranch_sign_change`.

## Source correspondence

* Literature references: R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge
  University Press, 2013, Theorem 2.4.9.2; M. W. Hirsch, S. Smale, and R. L. Devaney,
  *Differential Equations, Dynamical Systems, and an Introduction to Chaos*, 3rd ed., Academic
  Press, 2013.
-/

public section

namespace Dynamics

open Filter Metric Set Topology

/-! ### Complexified characteristic polynomials and eigenvalue real-part counts -/

section ComplexCharpoly

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- The complexified characteristic polynomial $\chi_L^{\mathbb{C}} \in \mathbb{C}[X]$ obtained by
mapping the real characteristic polynomial of $L \colon V \to V$ along
$\mathbb{R} \hookrightarrow \mathbb{C}$. -/
noncomputable def complexCharpoly (L : V →ₗ[ℝ] V) : Polynomial ℂ :=
  L.charpoly.map (algebraMap ℝ ℂ)

/-- Definitional equality for `Dynamics.complexCharpoly`. -/
lemma complexCharpoly_def (L : V →ₗ[ℝ] V) :
    complexCharpoly L = L.charpoly.map (algebraMap ℝ ℂ) := by rfl

/-- Coefficient evaluation for `Dynamics.complexCharpoly`. -/
@[simp, grind =]
lemma complexCharpoly_coeff (L : V →ₗ[ℝ] V) (j : ℕ) :
    (complexCharpoly L).coeff j = algebraMap ℝ ℂ (L.charpoly.coeff j) := by
  exact Polynomial.coeff_map (algebraMap ℝ ℂ) j

/-- The complexified characteristic polynomial $\chi_L^{\mathbb{C}}$ is monic. -/
theorem monic_complexCharpoly (L : V →ₗ[ℝ] V) : (complexCharpoly L).Monic := by
  exact L.charpoly_monic.map (algebraMap ℝ ℂ)

/-- The complexified characteristic polynomial $\chi_L^{\mathbb{C}}$ has degree
$\dim_{\mathbb{R}} V$. -/
theorem natDegree_complexCharpoly (L : V →ₗ[ℝ] V) :
    (complexCharpoly L).natDegree = Module.finrank ℝ V := by
  rw [complexCharpoly_def, Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
    L.charpoly_natDegree]

/-- The roots of $\chi_L^{\mathbb{C}}$ in $\mathbb{C}$ are precisely the elements of the
complexified spectrum $\sigma_{\mathbb{C}}(L_{\mathbb{C}})$. -/
theorem mem_roots_complexCharpoly_iff (L : V →ₗ[ℝ] V) (z : ℂ) :
    z ∈ (complexCharpoly L).roots ↔ z ∈ complexifiedSpectrum L := by
  rw [Polynomial.mem_roots (monic_complexCharpoly L).ne_zero, Polynomial.IsRoot.def,
    complexCharpoly_def, Polynomial.eval_map, ← Polynomial.aeval_def,
    mem_complexifiedSpectrum_iff_aeval_charpoly]

/-- Algebraic multiplicity count of complexified eigenvalues of $L$ with strictly positive real
part $\mathrm{Re}(z) > 0$. -/
noncomputable def posRealPartEigenCount (L : V →ₗ[ℝ] V) : ℕ :=
  by classical exact (complexCharpoly L).roots.countP (fun z : ℂ ↦ 0 < z.re)

/-- Definitional equality for `Dynamics.posRealPartEigenCount`. -/
lemma posRealPartEigenCount_def (L : V →ₗ[ℝ] V) :
    posRealPartEigenCount L =
      @Multiset.countP ℂ (fun z : ℂ ↦ 0 < z.re) (Classical.decPred _)
        (complexCharpoly L).roots := by rfl

/-- Algebraic multiplicity count of complexified eigenvalues of $L$ with strictly negative real
part $\mathrm{Re}(z) < 0$. -/
noncomputable def negRealPartEigenCount (L : V →ₗ[ℝ] V) : ℕ :=
  by classical exact (complexCharpoly L).roots.countP (fun z : ℂ ↦ z.re < 0)

/-- Definitional equality for `Dynamics.negRealPartEigenCount`. -/
lemma negRealPartEigenCount_def (L : V →ₗ[ℝ] V) :
    negRealPartEigenCount L =
      @Multiset.countP ℂ (fun z : ℂ ↦ z.re < 0) (Classical.decPred _)
        (complexCharpoly L).roots := by rfl

private lemma multiset_countP_pos_add_neg (s : Multiset ℂ) (hs : ∀ z ∈ s, z.re ≠ 0) :
    @Multiset.countP ℂ (fun z : ℂ ↦ 0 < z.re) (Classical.decPred _) s +
      @Multiset.countP ℂ (fun z : ℂ ↦ z.re < 0) (Classical.decPred _) s = s.card := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self a s)
    have ih' := ih fun z hz ↦ hs z (Multiset.mem_cons_of_mem hz)
    simp only [Multiset.countP_cons, Multiset.card_cons]
    rcases lt_or_gt_of_ne ha with hneg | hpos
    · simp [hneg, not_lt_of_gt hneg]; omega
    · simp [hpos, not_lt_of_gt hpos]; omega

/-- Whenever no complexified eigenvalue of $L \colon V \to V$ lies on the imaginary axis, the
positive and negative real-part eigenvalue counts sum to $\dim_{\mathbb{R}} V$. -/
theorem posRealPartEigenCount_add_negRealPartEigenCount_of_re_ne_zero (L : V →ₗ[ℝ] V)
    (hspec : ∀ z ∈ complexifiedSpectrum L, z.re ≠ 0) :
    posRealPartEigenCount L + negRealPartEigenCount L = Module.finrank ℝ V := by
  rw [posRealPartEigenCount_def, negRealPartEigenCount_def,
    multiset_countP_pos_add_neg (complexCharpoly L).roots fun z hz ↦
      hspec z ((mem_roots_complexCharpoly_iff L z).mp hz),
    Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits (complexCharpoly L)),
    natDegree_complexCharpoly L]

end ComplexCharpoly

/-! ### Coefficient continuity and local persistence of hyperbolicity -/

section HyperbolicPersistence

private lemma continuousAt_finset_sum' {X ι : Type*} [TopologicalSpace X]
    {x₀ : X} (s : Finset ι) (f : ι → X → ℝ)
    (hf : ∀ i ∈ s, ContinuousAt (f i) x₀) :
    ContinuousAt (fun x ↦ ∑ i ∈ s, f i x) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousAt_coeff_finset_prod {X ι : Type*} [TopologicalSpace X]
    {x₀ : X} (s : Finset ι) (P : ι → X → Polynomial ℝ)
    (hP : ∀ i ∈ s, ∀ m : ℕ, ContinuousAt (fun x ↦ (P i x).coeff m) x₀) :
    ∀ m : ℕ, ContinuousAt (fun x ↦ (∏ i ∈ s, P i x).coeff m) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro m; simp only [Finset.prod_empty, Polynomial.coeff_one]; exact continuousAt_const
  | insert a s ha ih =>
    intro m
    have hmul : (fun x ↦ (∏ i ∈ insert a s, P i x).coeff m) =
        fun x ↦ ∑ p ∈ Finset.antidiagonal m,
          (P a x).coeff p.1 * (∏ i ∈ s, P i x).coeff p.2 := by
      ext x; rw [Finset.prod_insert ha, Polynomial.coeff_mul]
    rw [hmul]
    exact continuousAt_finset_sum' _ _ fun p _ ↦
      (hP a (Finset.mem_insert_self a s) p.1).mul
        (ih (fun i hi ↦ hP i (Finset.mem_insert_of_mem hi)) p.2)

/-- For any continuous family of continuous linear endomorphisms $A \colon X \to \mathcal{L}(E, E)$
on a finite-dimensional real normed space $E$, each coefficient $x \mapsto
\mathrm{coeff}_j(\chi_{A(x)}^{\mathbb{C}})$ is continuous at $x_0$. -/
theorem continuousAt_complexCharpoly_coeff
    {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {A : X → E →L[ℝ] E} {x₀ : X}
    (hA : ContinuousAt A x₀) (j : ℕ) :
    ContinuousAt (fun x ↦ (complexCharpoly (A x).toLinearMap).coeff j) x₀ := by
  classical
  let b := Module.finBasis ℝ E
  let M : X → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    fun x ↦ LinearMap.toMatrix b b (A x).toLinearMap
  have hM : ∀ r c, ContinuousAt (fun x ↦ M x r c) x₀ := by
    intro r c
    have heq : (fun x ↦ M x r c) = fun x ↦ b.coord r ((A x) (b c)) := by
      ext x
      simp [M, LinearMap.toMatrix_apply]
    rw [heq]
    exact (b.coord r).continuous_of_finiteDimensional.continuousAt.comp
      (hA.clm_apply continuousAt_const)
  have hcm : ∀ r c m,
      ContinuousAt (fun x ↦ (Matrix.charmatrix (M x) r c).coeff m) x₀ := by
    intro r c m
    have heq : (fun x ↦ (Matrix.charmatrix (M x) r c).coeff m) =
        fun x ↦ ((Matrix.diagonal fun _ : Fin (Module.finrank ℝ E) ↦
          (Polynomial.X : Polynomial ℝ)) r c).coeff m - (Polynomial.C (M x r c)).coeff m := by
      ext x
      rw [Matrix.charmatrix_apply, Polynomial.coeff_sub]
    rw [heq]
    refine continuousAt_const.sub ?_
    rcases eq_or_ne m 0 with rfl | hm
    · simpa using hM r c
    · simp [Polynomial.coeff_C, hm, continuousAt_const]
  have hdet : ContinuousAt (fun x ↦ (A x).toLinearMap.charpoly.coeff j) x₀ := by
    have hpoly : ∀ x, (A x).toLinearMap.charpoly = (Matrix.charmatrix (M x)).det :=
      fun x ↦ (LinearMap.charpoly_toMatrix (A x).toLinearMap b).symm
    have heq : (fun x ↦ (A x).toLinearMap.charpoly.coeff j) =
        fun x ↦ ∑ σ : Equiv.Perm (Fin (Module.finrank ℝ E)),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            (∏ i : Fin (Module.finrank ℝ E), Matrix.charmatrix (M x) (σ i) i).coeff j := by
      ext x
      rw [hpoly x, Matrix.det_apply']
      simp
    rw [heq]
    exact continuousAt_finset_sum' _ _ fun σ _ ↦ continuousAt_const.mul
      (continuousAt_coeff_finset_prod Finset.univ
        (fun i x ↦ Matrix.charmatrix (M x) (σ i) i) (fun i _ m ↦ hcm (σ i) i m) j)
  simp_rw [complexCharpoly_coeff]
  exact Complex.continuous_ofReal.continuousAt.comp hdet

private lemma mem_nhds_sign_region_of_re_ne_zero {z₀ : ℂ} (hz₀ : z₀.re ≠ 0) :
    {w : ℂ | w.re ≠ 0 ∧ (0 < w.re ↔ 0 < z₀.re) ∧ (w.re < 0 ↔ z₀.re < 0)} ∈ 𝓝 z₀ := by
  rcases lt_or_gt_of_ne hz₀ with hneg | hpos
  · have hopen : IsOpen {w : ℂ | w.re < 0} := isOpen_lt Complex.continuous_re continuous_const
    refine Filter.mem_of_superset (hopen.mem_nhds hneg) fun w (hw : w.re < 0) ↦ ?_
    exact ⟨hw.ne, ⟨fun hw0 ↦ absurd hw0 (not_lt_of_gt hw),
      fun hz0 ↦ absurd hz0 (not_lt_of_gt hneg)⟩, ⟨fun _ ↦ hneg, fun _ ↦ hw⟩⟩
  · have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    refine Filter.mem_of_superset (hopen.mem_nhds hpos) fun w (hw : 0 < w.re) ↦ ?_
    exact ⟨hw.ne', ⟨fun _ ↦ hpos, fun _ ↦ hw⟩,
      ⟨fun hw0 ↦ absurd hw0 (not_lt_of_gt hw), fun hz0 ↦ absurd hz0 (not_lt_of_gt hpos)⟩⟩

private lemma exists_pos_ball_separated_roots_of_isHyperbolicSingularity
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} {x₀ : E} (hf : ContinuousAt (fderiv ℝ f) x₀)
    (h0 : IsHyperbolicSingularity f x₀) :
    ∃ δ > 0, ∃ ε > 0,
      (∀ z₁ ∈ (complexCharpoly (fderiv ℝ f x₀).toLinearMap).roots,
        ∀ z₂ ∈ (complexCharpoly (fderiv ℝ f x₀).toLinearMap).roots,
          z₁ ≠ z₂ → 2 * ε < dist z₁ z₂) ∧
      (∀ z₀ ∈ (complexCharpoly (fderiv ℝ f x₀).toLinearMap).roots,
        ∀ w ∈ Metric.ball z₀ ε,
          w.re ≠ 0 ∧ (0 < w.re ↔ 0 < z₀.re) ∧ (w.re < 0 ↔ z₀.re < 0)) ∧
      (∀ x ∈ Metric.ball x₀ δ,
        (complexCharpoly (fderiv ℝ f x₀).toLinearMap).roots.Rel
          (fun z w ↦ ‖z - w‖ < ε)
          (complexCharpoly (fderiv ℝ f x).toLinearMap).roots) := by
  classical
  let p₀ : Polynomial ℂ := complexCharpoly (fderiv ℝ f x₀).toLinearMap
  let U : ℂ → Set ℂ := fun z₀ ↦
    {w : ℂ | w.re ≠ 0 ∧ (0 < w.re ↔ 0 < z₀.re) ∧ (w.re < 0 ↔ z₀.re < 0)}
  have hU : ∀ z₀ ∈ p₀.roots.toFinset, U z₀ ∈ 𝓝 z₀ := by
    intro z₀ hz₀
    rw [Multiset.mem_toFinset, mem_roots_complexCharpoly_iff] at hz₀
    exact mem_nhds_sign_region_of_re_ne_zero (h0.2.2 z₀ hz₀)
  obtain ⟨ε, hε, hsub, hsep⟩ := TauCeti.exists_pos_closedBall_subset_and_lt_dist hU
  have hsep' : ∀ z ∈ p₀.roots, ∀ w ∈ p₀.roots, z ≠ w → 2 * ε ≤ ‖z - w‖ := by
    intro z hz w hw hzw
    rw [← Complex.dist_eq]
    exact (hsep z (Multiset.mem_toFinset.2 hz) w (Multiset.mem_toFinset.2 hw) hzw).le
  have hp₀_monic := monic_complexCharpoly (fderiv ℝ f x₀).toLinearMap
  obtain ⟨η, hη, hroots⟩ :=
    hp₀_monic.exists_countP_roots_mem_ball_eq_rootMultiplicity hε hsep'
  have hev : ∀ᶠ x in 𝓝 x₀, ∀ i ∈ Finset.range p₀.natDegree,
      ‖(complexCharpoly (fderiv ℝ f x).toLinearMap).coeff i - p₀.coeff i‖ < η := by
    rw [Finset.eventually_all]
    intro i _
    simpa only [Complex.dist_eq] using
      Metric.tendsto_nhds.mp (continuousAt_complexCharpoly_coeff hf i) η hη
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ, hδ, ε, hε, ?_, ?_, ?_⟩
  · intro z₁ hz₁ z₂ hz₂ hne
    exact hsep z₁ (Multiset.mem_toFinset.2 hz₁) z₂ (Multiset.mem_toFinset.2 hz₂) hne
  · intro z₀ hz₀ w hw
    exact hsub z₀ (Multiset.mem_toFinset.2 hz₀) (Metric.ball_subset_closedBall hw)
  · intro x hx
    let g : Polynomial ℂ := complexCharpoly (fderiv ℝ f x).toLinearMap
    have hg_monic : g.Monic := monic_complexCharpoly (fderiv ℝ f x).toLinearMap
    have hg_deg : g.natDegree = p₀.natDegree := by
      rw [natDegree_complexCharpoly, natDegree_complexCharpoly]
    have hg_coeff : ∀ i < p₀.natDegree, ‖g.coeff i - p₀.coeff i‖ < η :=
      fun i hi ↦ hball hx i (Finset.mem_range.2 hi)
    exact (Polynomial.rel_roots_iff_countP_roots_mem_ball hsep').2
      (hroots g hg_monic hg_deg hg_coeff)

/-- **Multiset Root-Ball Perturbation Near a Hyperbolic Singularity.** If $x_0$ is a hyperbolic
singularity of $f \colon E \to E$ and $\mathrm{d}f$ is continuous at $x_0$, then there exist
$\delta > 0$ and $\varepsilon > 0$ such that every ball $B(z_0, \varepsilon)$ around a root $z_0$
of $\chi_{\mathrm{d}f_{x_0}}^{\mathbb{C}}$ stays strictly inside the same open half-plane as $z_0$,
and for all $x \in B(x_0, \delta)$, the root multiset of $\chi_{\mathrm{d}f_x}^{\mathbb{C}}$ is
matched bijectively (via `Multiset.Rel`) within distance $\varepsilon$ to that of
$\chi_{\mathrm{d}f_{x_0}}^{\mathbb{C}}$. -/
theorem exists_pos_ball_roots_rel_of_isHyperbolicSingularity
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} {x₀ : E} (hf : ContinuousAt (fderiv ℝ f) x₀)
    (h0 : IsHyperbolicSingularity f x₀) :
    ∃ δ > 0, ∃ ε > 0,
      (∀ z₀ ∈ (complexCharpoly (fderiv ℝ f x₀).toLinearMap).roots,
        ∀ w ∈ Metric.ball z₀ ε,
          w.re ≠ 0 ∧ (0 < w.re ↔ 0 < z₀.re) ∧ (w.re < 0 ↔ z₀.re < 0)) ∧
      (∀ x ∈ Metric.ball x₀ δ,
        (complexCharpoly (fderiv ℝ f x₀).toLinearMap).roots.Rel
          (fun z w ↦ ‖z - w‖ < ε)
          (complexCharpoly (fderiv ℝ f x).toLinearMap).roots) := by
  obtain ⟨δ, hδ, ε, hε, -, hsign, hrel⟩ :=
    exists_pos_ball_separated_roots_of_isHyperbolicSingularity hf h0
  exact ⟨δ, hδ, ε, hε, hsign, hrel⟩

/-- **Local Persistence of Hyperbolicity and Spectral Counts.** If $x_0$ is a hyperbolic
singularity of $f \colon E \to E$ and $\mathrm{d}f$ is continuous at $x_0$, then there exists
$\delta > 0$ such that for all $x \in B(x_0, \delta)$, every
$w \in \sigma_{\mathbb{C}}(\mathrm{d}f_x)$ has $\mathrm{Re}(w) \neq 0$,
`posRealPartEigenCount (fderiv ℝ f x) = posRealPartEigenCount (fderiv ℝ f x₀)`, and
`negRealPartEigenCount (fderiv ℝ f x) = negRealPartEigenCount (fderiv ℝ f x₀)`. -/
theorem exists_pos_ball_hyperbolic_of_isHyperbolicSingularity
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} {x₀ : E} (hf : ContinuousAt (fderiv ℝ f) x₀)
    (h0 : IsHyperbolicSingularity f x₀) :
    ∃ δ > 0, ∀ x ∈ Metric.ball x₀ δ,
      (∀ w ∈ complexifiedSpectrum (fderiv ℝ f x).toLinearMap, w.re ≠ 0) ∧
      posRealPartEigenCount (fderiv ℝ f x).toLinearMap =
        posRealPartEigenCount (fderiv ℝ f x₀).toLinearMap ∧
      negRealPartEigenCount (fderiv ℝ f x).toLinearMap =
        negRealPartEigenCount (fderiv ℝ f x₀).toLinearMap := by
  classical
  obtain ⟨δ, hδ, ε, -, hsign, hrel⟩ :=
    exists_pos_ball_roots_rel_of_isHyperbolicSingularity hf h0
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  obtain ⟨n, a, b, ha, hb, hab⟩ := Multiset.rel_iff_exists_fin.mp (hrel x hx)
  have ha_mem : ∀ i : Fin n, a i ∈ (complexCharpoly (fderiv ℝ f x₀).toLinearMap).roots :=
    fun i ↦ ha ▸ Multiset.mem_map.2 ⟨i, Finset.mem_univ i, rfl⟩
  have hb_ball : ∀ i : Fin n, b i ∈ Metric.ball (a i) ε := fun i ↦ by
    rw [Metric.mem_ball, Complex.dist_eq, norm_sub_rev]
    exact hab i
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    rw [← mem_roots_complexCharpoly_iff, hb, Multiset.mem_map] at hw
    obtain ⟨i, _, rfl⟩ := hw
    exact (hsign (a i) (ha_mem i) (b i) (hb_ball i)).1
  · rw [posRealPartEigenCount_def, posRealPartEigenCount_def, ha, hb,
      Multiset.countP_map, Multiset.countP_map]
    exact congrArg Multiset.card
      (Multiset.filter_congr fun i _ ↦ (hsign (a i) (ha_mem i) (b i) (hb_ball i)).2.1)
  · rw [negRealPartEigenCount_def, negRealPartEigenCount_def, ha, hb,
      Multiset.countP_map, Multiset.countP_map]
    exact congrArg Multiset.card
      (Multiset.filter_congr fun i _ ↦ (hsign (a i) (ha_mem i) (b i) (hb_ball i)).2.2)

end HyperbolicPersistence

/-! ### Separating spectral balls near hyperbolic singularities -/

section SeparatingSpectralBalls

/-- **Separating Spectral Balls Near a Hyperbolic Singularity.** If $x_0$ is a hyperbolic
singularity of $f \colon E \to E$ with $\mathrm{d}f$ continuous at $x_0$, then there exist
$\delta > 0$ and $\varepsilon > 0$ such that:
1. the open balls $B(z_1, \varepsilon)$ and $B(z_2, \varepsilon)$ around distinct unperturbed
   eigenvalues $z_1, z_2 \in \sigma_{\mathbb{C}}(\mathrm{d}f_{x_0})$ are pairwise disjoint;
2. every $w \in B(z_0, \varepsilon)$ around $z_0 \in \sigma_{\mathbb{C}}(\mathrm{d}f_{x_0})$
   satisfies $\mathrm{Re}(w) \neq 0$, $(0 < \mathrm{Re}(w) \leftrightarrow 0 < \mathrm{Re}(z_0))$,
   and $(\mathrm{Re}(w) < 0 \leftrightarrow \mathrm{Re}(z_0) < 0)$;
3. for every $x \in B(x_0, \delta)$, every perturbed eigenvalue
   $w \in \sigma_{\mathbb{C}}(\mathrm{d}f_x)$ lies in $B(z_0, \varepsilon)$ for a unique
   $z_0 \in \sigma_{\mathbb{C}}(\mathrm{d}f_{x_0})$, and conversely every ball $B(z_0, \varepsilon)$
   around $z_0 \in \sigma_{\mathbb{C}}(\mathrm{d}f_{x_0})$ contains at least one perturbed
   eigenvalue $w \in \sigma_{\mathbb{C}}(\mathrm{d}f_x)$. -/
theorem hyperbolic_trajectory_eigenvalues_separated_sign
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} {x₀ : E} (hf : ContinuousAt (fderiv ℝ f) x₀)
    (h0 : IsHyperbolicSingularity f x₀) :
    ∃ δ > 0, ∃ ε > 0,
      (∀ z₁ ∈ complexifiedSpectrum (fderiv ℝ f x₀).toLinearMap,
        ∀ z₂ ∈ complexifiedSpectrum (fderiv ℝ f x₀).toLinearMap,
          z₁ ≠ z₂ → Disjoint (Metric.ball z₁ ε) (Metric.ball z₂ ε)) ∧
      (∀ z₀ ∈ complexifiedSpectrum (fderiv ℝ f x₀).toLinearMap,
        ∀ w ∈ Metric.ball z₀ ε,
          w.re ≠ 0 ∧ (0 < w.re ↔ 0 < z₀.re) ∧ (w.re < 0 ↔ z₀.re < 0)) ∧
      (∀ x ∈ Metric.ball x₀ δ,
        (∀ w ∈ complexifiedSpectrum (fderiv ℝ f x).toLinearMap,
          ∃! z₀, z₀ ∈ complexifiedSpectrum (fderiv ℝ f x₀).toLinearMap ∧
            w ∈ Metric.ball z₀ ε) ∧
        (∀ z₀ ∈ complexifiedSpectrum (fderiv ℝ f x₀).toLinearMap,
          ∃ w ∈ complexifiedSpectrum (fderiv ℝ f x).toLinearMap,
            w ∈ Metric.ball z₀ ε)) := by
  obtain ⟨δ, hδ, ε, hε, hsep, hsign, hrel⟩ :=
    exists_pos_ball_separated_roots_of_isHyperbolicSingularity hf h0
  have hdisj : ∀ z₁ ∈ complexifiedSpectrum (fderiv ℝ f x₀).toLinearMap,
      ∀ z₂ ∈ complexifiedSpectrum (fderiv ℝ f x₀).toLinearMap,
        z₁ ≠ z₂ → Disjoint (Metric.ball z₁ ε) (Metric.ball z₂ ε) := by
    intro z₁ hz₁ z₂ hz₂ hne
    rw [Set.disjoint_left]
    intro w hw₁ hw₂
    rw [← mem_roots_complexCharpoly_iff] at hz₁ hz₂
    have hlt := hsep z₁ hz₁ z₂ hz₂ hne
    rw [Metric.mem_ball] at hw₁ hw₂
    linarith [dist_triangle_left z₁ z₂ w]
  refine ⟨δ, hδ, ε, hε, hdisj, ?_, ?_⟩
  · intro z₀ hz₀ w hw
    rw [← mem_roots_complexCharpoly_iff] at hz₀
    exact hsign z₀ hz₀ w hw
  · intro x hx
    obtain ⟨n, a, b, ha, hb, hab⟩ := Multiset.rel_iff_exists_fin.mp (hrel x hx)
    have ha_mem : ∀ i : Fin n, a i ∈ complexifiedSpectrum (fderiv ℝ f x₀).toLinearMap :=
      fun i ↦ (mem_roots_complexCharpoly_iff _ _).1
        (ha ▸ Multiset.mem_map.2 ⟨i, Finset.mem_univ i, rfl⟩)
    have hb_mem : ∀ i : Fin n, b i ∈ complexifiedSpectrum (fderiv ℝ f x).toLinearMap :=
      fun i ↦ (mem_roots_complexCharpoly_iff _ _).1
        (hb ▸ Multiset.mem_map.2 ⟨i, Finset.mem_univ i, rfl⟩)
    have hb_ball : ∀ i : Fin n, b i ∈ Metric.ball (a i) ε := fun i ↦ by
      rw [Metric.mem_ball, Complex.dist_eq, norm_sub_rev]
      exact hab i
    refine ⟨?_, ?_⟩
    · intro w hw
      rw [← mem_roots_complexCharpoly_iff, hb, Multiset.mem_map] at hw
      obtain ⟨i, _, rfl⟩ := hw
      refine ⟨a i, ⟨ha_mem i, hb_ball i⟩, ?_⟩
      rintro z' ⟨hz', hwb⟩
      by_contra hne
      exact Set.disjoint_left.1 (hdisj z' hz' (a i) (ha_mem i) hne) hwb (hb_ball i)
    · intro z₀ hz₀
      rw [← mem_roots_complexCharpoly_iff, ha, Multiset.mem_map] at hz₀
      obtain ⟨i, _, rfl⟩ := hz₀
      exact ⟨b i, hb_mem i, hb_ball i⟩

end SeparatingSpectralBalls

/-! ### Concrete `[Nontrivial]` witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private noncomputable def e2Coord (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap

private noncomputable def diagEuclideanTwoCLM (a b : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (a • e2Coord 0).smulRight (WithLp.toLp 2 ![1, 0]) +
    (b • e2Coord 1).smulRight (WithLp.toLp 2 ![0, 1])

private lemma diagEuclideanTwoCLM_apply (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    diagEuclideanTwoCLM a b x i = (if i = 0 then a else b) * x i := by
  fin_cases i <;> simp [diagEuclideanTwoCLM, e2Coord]

private lemma complexCharpoly_diagEuclideanTwoCLM (a b : ℝ) :
    complexCharpoly (diagEuclideanTwoCLM a b).toLinearMap =
      (Polynomial.X - Polynomial.C (a : ℂ)) * (Polynomial.X - Polynomial.C (b : ℂ)) := by
  let e := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hmat : LinearMap.toMatrix e e (diagEuclideanTwoCLM a b).toLinearMap =
      Matrix.diagonal ![a, b] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [e, LinearMap.toMatrix_apply, diagEuclideanTwoCLM_apply]
  have hcp : (diagEuclideanTwoCLM a b).toLinearMap.charpoly =
      (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) := by
    rw [← LinearMap.charpoly_toMatrix (diagEuclideanTwoCLM a b).toLinearMap e, hmat,
      Matrix.charpoly, Matrix.charmatrix_diagonal, Matrix.det_diagonal, Fin.prod_univ_two]; simp
  rw [complexCharpoly_def, hcp, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]; rfl

private lemma roots_complexCharpoly_diagEuclideanTwoCLM (a b : ℝ) :
    (complexCharpoly (diagEuclideanTwoCLM a b).toLinearMap).roots = {(a : ℂ), (b : ℂ)} := by
  rw [complexCharpoly_diagEuclideanTwoCLM, Polynomial.roots_mul
    (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]; rfl

private lemma complexifiedSpectrum_diagEuclideanTwoCLM (a b : ℝ) :
    complexifiedSpectrum (diagEuclideanTwoCLM a b).toLinearMap = {(a : ℂ), (b : ℂ)} := by
  ext z; rw [← mem_roots_complexCharpoly_iff, roots_complexCharpoly_diagEuclideanTwoCLM]; simp

private lemma posRealPartEigenCount_diagEuclideanTwoCLM (a b : ℝ) :
    posRealPartEigenCount (diagEuclideanTwoCLM a b).toLinearMap =
      (if 0 < a then 1 else 0) + (if 0 < b then 1 else 0) := by
  classical
  have hsing : ({(b : ℂ)} : Multiset ℂ) = (b : ℂ) ::ₘ 0 := rfl
  rw [posRealPartEigenCount_def, roots_complexCharpoly_diagEuclideanTwoCLM,
    Multiset.insert_eq_cons, Multiset.countP_cons, hsing, Multiset.countP_cons,
    Multiset.countP_zero]; simp [add_comm]

private lemma negRealPartEigenCount_diagEuclideanTwoCLM (a b : ℝ) :
    negRealPartEigenCount (diagEuclideanTwoCLM a b).toLinearMap =
      (if a < 0 then 1 else 0) + (if b < 0 then 1 else 0) := by
  classical
  have hsing : ({(b : ℂ)} : Multiset ℂ) = (b : ℂ) ::ₘ 0 := rfl
  rw [negRealPartEigenCount_def, roots_complexCharpoly_diagEuclideanTwoCLM,
    Multiset.insert_eq_cons, Multiset.countP_cons, hsing, Multiset.countP_cons,
    Multiset.countP_zero]; simp [add_comm]

/-- The planar linear saddle vector field $v(x_1, x_2) = (-x_1, x_2)$ on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def saddleField (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-(x 0), x 1]

/-- Coordinate evaluation of `Dynamics.saddleField`. -/
@[simp, grind =]
lemma saddleField_apply (x : EuclideanSpace ℝ (Fin 2)) :
    saddleField x = WithLp.toLp 2 ![-(x 0), x 1] := by rfl

private lemma saddleField_eq_diag : saddleField = diagEuclideanTwoCLM (-1) 1 := by
  ext x i; fin_cases i <;> simp [saddleField_apply, diagEuclideanTwoCLM_apply]

/-- On the `[Nontrivial]` space `EuclideanSpace ℝ (Fin 2)`, the linear saddle $v(x_1, x_2) =
(-x_1, x_2)$ has a hyperbolic singularity at $(0, 0)$. -/
theorem isHyperbolicSingularity_saddleField :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧ IsHyperbolicSingularity saddleField 0 := by
  refine ⟨inferInstance, ?_⟩
  rw [saddleField_eq_diag]
  refine ⟨(diagEuclideanTwoCLM (-1) 1).differentiableAt, map_zero _, fun z hz ↦ ?_⟩
  rw [(diagEuclideanTwoCLM (-1) 1).fderiv, complexifiedSpectrum_diagEuclideanTwoCLM] at hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl <;> norm_num

/-- At every point $x \in \mathbb{R}^2$, the linear saddle $v(x_1, x_2) = (-x_1, x_2)$ has
complexified spectrum $\{-1, 1\}$. -/
theorem complexifiedSpectrum_saddleField (x : EuclideanSpace ℝ (Fin 2)) :
    complexifiedSpectrum (fderiv ℝ saddleField x).toLinearMap = {(-1 : ℂ), (1 : ℂ)} := by
  rw [saddleField_eq_diag, (diagEuclideanTwoCLM (-1) 1).fderiv,
    complexifiedSpectrum_diagEuclideanTwoCLM]; norm_num

/-- At every point $x \in \mathbb{R}^2$, the linear saddle $v(x_1, x_2) = (-x_1, x_2)$ has
`posRealPartEigenCount = 1` and `negRealPartEigenCount = 1`. -/
theorem eigenCount_saddleField (x : EuclideanSpace ℝ (Fin 2)) :
    posRealPartEigenCount (fderiv ℝ saddleField x).toLinearMap = 1 ∧
      negRealPartEigenCount (fderiv ℝ saddleField x).toLinearMap = 1 := by
  rw [saddleField_eq_diag, (diagEuclideanTwoCLM (-1) 1).fderiv,
    posRealPartEigenCount_diagEuclideanTwoCLM, negRealPartEigenCount_diagEuclideanTwoCLM]; norm_num

/-- Explicit hyperbolic saddle trajectory $\gamma(t) = (e^{-t}, e^t)$ in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def saddleTrajectory (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.exp (-t), Real.exp t]

/-- Coordinate evaluation of `Dynamics.saddleTrajectory`. -/
@[simp, grind =]
lemma saddleTrajectory_apply (t : ℝ) :
    saddleTrajectory t = WithLp.toLp 2 ![Real.exp (-t), Real.exp t] := by rfl

/-- The curve $\gamma(t) = (e^{-t}, e^t)$ is a global integral curve of `Dynamics.saddleField` on
$\mathbb{R}$. -/
theorem isIntegralCurveOn_saddleTrajectory :
    IsIntegralCurveOn saddleTrajectory (fun _ ↦ saddleField) Set.univ := by
  intro t _
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have h0 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_id t).neg.exp
  have hsum := (h0.smul_const e₀).add ((Real.hasDerivAt_exp t).smul_const e₁)
  have hfn : ((fun s : ℝ ↦ Real.exp (-s) • e₀) + fun s : ℝ ↦ Real.exp s • e₁) =
      saddleTrajectory := by
    ext s i; fin_cases i <;> simp [e₀, e₁]
  have hval : -Real.exp (-t) • e₀ + Real.exp t • e₁ = saddleField (saddleTrajectory t) := by
    ext i; fin_cases i <;> simp [e₀, e₁]
  rw [hfn, hval] at hsum; exact hsum.hasDerivWithinAt

/-- The planar quadratic fold vector field $v(x_1, x_2) = (x_1^2, -x_2)$ on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def foldField (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0 ^ 2, -(x 1)]

/-- Coordinate evaluation of `Dynamics.foldField`. -/
@[simp, grind =]
lemma foldField_apply (x : EuclideanSpace ℝ (Fin 2)) :
    foldField x = WithLp.toLp 2 ![x 0 ^ 2, -(x 1)] := by rfl

private lemma hasFDerivAt_foldField (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt foldField (diagEuclideanTwoCLM (2 * x 0) (-1)) x := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hsum := (((e2Coord 0).hasFDerivAt (x := x)).pow 2).smul_const e₀ |>.add
    (((e2Coord 1).hasFDerivAt (x := x)).neg.smul_const e₁)
  have hfn : ((fun y : EuclideanSpace ℝ (Fin 2) ↦ (e2Coord 0) y ^ 2 • e₀) +
      fun y : EuclideanSpace ℝ (Fin 2) ↦ (-⇑(e2Coord 1)) y • e₁) = foldField := by
    ext y i; fin_cases i <;> simp [e₀, e₁, foldField_apply, e2Coord]
  have hlin : ((2 • (e2Coord 0) x ^ (2 - 1)) • e2Coord 0).smulRight e₀ +
      (-e2Coord 1).smulRight e₁ = diagEuclideanTwoCLM (2 * x 0) (-1) := by
    ext y i; fin_cases i <;> simp [e₀, e₁, diagEuclideanTwoCLM_apply, e2Coord]
  rw [hfn, hlin] at hsum; exact hsum

/-- At any $x = (x_1, x_2) \in \mathbb{R}^2$, the complexified spectrum of
$\mathrm{d}(\mathrm{foldField})_x$ is $\{2x_1, -1\}$. -/
theorem complexifiedSpectrum_foldField (x : EuclideanSpace ℝ (Fin 2)) :
    complexifiedSpectrum (fderiv ℝ foldField x).toLinearMap =
      {((2 * x 0 : ℝ) : ℂ), (-1 : ℂ)} := by
  rw [(hasFDerivAt_foldField x).fderiv, complexifiedSpectrum_diagEuclideanTwoCLM]; norm_num

/-- The origin $(0, 0) \in \mathbb{R}^2$ is a non-hyperbolic equilibrium of `Dynamics.foldField`,
because $0 \in \sigma_{\mathbb{C}}(\mathrm{d}(\mathrm{foldField})_{(0, 0)})$. -/
theorem not_isHyperbolicSingularity_foldField_zero :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧ ¬ IsHyperbolicSingularity foldField 0 := by
  refine ⟨inferInstance, fun h ↦ ?_⟩
  have hmem : (0 : ℂ) ∈ complexifiedSpectrum (fderiv ℝ foldField 0).toLinearMap := by
    rw [complexifiedSpectrum_foldField]; simp
  exact h.2.2 0 hmem Complex.zero_re

/-- On the half-plane $\{x \in \mathbb{R}^2 \mid x_1 < 0\}$, `Dynamics.foldField` has
`posRealPartEigenCount = 0` and `negRealPartEigenCount = 2`. -/
theorem eigenCount_foldField_neg {x : EuclideanSpace ℝ (Fin 2)} (hx : x 0 < 0) :
    posRealPartEigenCount (fderiv ℝ foldField x).toLinearMap = 0 ∧
      negRealPartEigenCount (fderiv ℝ foldField x).toLinearMap = 2 := by
  rw [(hasFDerivAt_foldField x).fderiv, posRealPartEigenCount_diagEuclideanTwoCLM,
    negRealPartEigenCount_diagEuclideanTwoCLM]
  simp [not_lt_of_gt (by linarith : 2 * x 0 < 0), (by linarith : 2 * x 0 < 0)]

/-- On the half-plane $\{x \in \mathbb{R}^2 \mid x_1 > 0\}$, `Dynamics.foldField` has
`posRealPartEigenCount = 1` and `negRealPartEigenCount = 1`. -/
theorem eigenCount_foldField_pos {x : EuclideanSpace ℝ (Fin 2)} (hx : 0 < x 0) :
    posRealPartEigenCount (fderiv ℝ foldField x).toLinearMap = 1 ∧
      negRealPartEigenCount (fderiv ℝ foldField x).toLinearMap = 1 := by
  rw [(hasFDerivAt_foldField x).fderiv, posRealPartEigenCount_diagEuclideanTwoCLM,
    negRealPartEigenCount_diagEuclideanTwoCLM]
  simp [(by linarith : (0 : ℝ) < 2 * x 0), not_lt_of_gt (by linarith : (0 : ℝ) < 2 * x 0)]

/-- Solution trajectory $\gamma(t) = (-t^{-1}, 0)$ of `Dynamics.foldField` on $(0, \infty)$
approaching the non-hyperbolic fold equilibrium $(0, 0)$ as $t \to +\infty$. -/
noncomputable def foldTrajectory (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-t⁻¹, 0]

/-- Coordinate evaluation of `Dynamics.foldTrajectory`. -/
@[simp, grind =]
lemma foldTrajectory_apply (t : ℝ) :
    foldTrajectory t = WithLp.toLp 2 ![-t⁻¹, 0] := by rfl

/-- On $I = (0, \infty)$, $\gamma(t) = (-t^{-1}, 0)$ is an integral curve of `Dynamics.foldField`
along which the continuous eigenvalue branch $\lambda(t) = -2t^{-1}$ remains strictly negative. -/
theorem isIntegralCurveOn_foldTrajectory :
    IsIntegralCurveOn foldTrajectory (fun _ ↦ foldField) (Set.Ioi (0 : ℝ)) ∧
      ContinuousOn (fun t : ℝ ↦ ((-2 * t⁻¹ : ℝ) : ℂ)) (Set.Ioi (0 : ℝ)) ∧
      ∀ t ∈ Set.Ioi (0 : ℝ),
        ((-2 * t⁻¹ : ℝ) : ℂ) ∈
          complexifiedSpectrum (fderiv ℝ foldField (foldTrajectory t)).toLinearMap ∧
        (((-2 * t⁻¹ : ℝ) : ℂ)).re < 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro t (ht : 0 < t)
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have hsum := ((hasDerivAt_id t).inv ht.ne').neg.smul_const e₀
    have hfn : (fun y : ℝ ↦ (-id⁻¹) y • e₀) = foldTrajectory := by
      ext s i; fin_cases i <;> simp [e₀]
    have hval : (-(-1 / id t ^ 2) • e₀) = foldField (foldTrajectory t) := by
      ext i; fin_cases i <;> simp [e₀]; ring
    rw [hfn, hval] at hsum; exact hsum.hasDerivWithinAt
  · exact Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_const.mul (continuousOn_inv₀.mono fun t (ht : 0 < t) ↦ ht.ne'))
  · intro t (ht : 0 < t)
    rw [complexifiedSpectrum_foldField]
    refine ⟨by simp [mul_comm], ?_⟩
    simp only [Complex.ofReal_re]
    exact mul_neg_of_neg_of_pos (by norm_num) (inv_pos.mpr ht)

/-- Across the non-hyperbolic fold point $(0, 0)$, the continuous eigenvalue branch
$\lambda(t) = 2t$ along $\gamma(t) = (t, 0)$ changes real-part sign from negative ($t = -1$)
through zero ($t = 0$) to positive ($t = 1$). -/
theorem foldAxisBranch_sign_change :
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![t, 0]
    let lam : ℝ → ℂ := fun t ↦ ((2 * t : ℝ) : ℂ)
    ContinuousOn lam Set.univ ∧
      (∀ t ∈ Set.univ, lam t ∈ complexifiedSpectrum (fderiv ℝ foldField (γ t)).toLinearMap) ∧
      (lam (-1)).re < 0 ∧ (lam 0).re = 0 ∧ 0 < (lam 1).re := by
  refine ⟨(Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).continuousOn,
    fun t _ ↦ ?_, by norm_num, by norm_num, by norm_num⟩
  rw [complexifiedSpectrum_foldField]; simp

end Witnesses

end Dynamics
