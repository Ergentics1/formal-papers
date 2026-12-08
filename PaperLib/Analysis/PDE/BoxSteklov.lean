module

public import PaperLib.Analysis.NonlinearParabolicRegularity.DomainRegularity
public import PaperLib.Analysis.PDE.RectangleSpectrum
public import PaperLib.Analysis.Wave.CubicForwardMap

import PaperLib.Analysis.NonlinearParabolicRegularity.SeeleyExtension
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# Box Steklov Inequalities, Higher-Order Weak Laplacians, and Navier Elliptic Estimates

This module develops coordinate-box Steklov/Poincaré inequalities for $H^1_0(\Omega)$, the
all-order weak Laplacian $\Delta_w : W^{k+2,p}(\Omega) \to W^{k,p}(\Omega)$, second- and
fourth-order Navier–Laplacian Steklov inequality chains, higher-order Dirichlet Poisson lifts and
elliptic $H^2$/$H^4$ coercivity bounds on smooth bounded domains, and quantitative
$H^4 \hookrightarrow C_0$ pointwise supremum estimates:

1. **All-order weak Laplacian (`PDE.laplacianSymbolCLM`, `PDE.weakLaplacianWkpL`)**:
   packages $\Delta_w u$ as a bounded linear operator
   `TauCeti.Wkp mu Omega p (k + 2) →L[ℝ] TauCeti.Wkp mu Omega p k` for every `k : ℕ`, extending
   `TauCeti.Wkp.weakLaplacianL` (`k = 0`) and commuting with `lowerOrder`, `firstOrder`,
   `value`, and `iteratedGradient`.
2. **Box Steklov constant and subdomain $H^1_0$ inequality (`PDE.boxSteklovConst`,
   `PDE.boxSteklovConst_mul_norm_value_sq_le`)**: defines the exact Dirichlet principal
   eigenvalue $\sum_i (\pi / (b_i - a_i))^2$ of an open box $\prod_i (a_i, b_i)$, proves its
   domain monotonicity, and establishes $\Lambda(l_0, l_1) \|u\|_{L^2(\Omega)}^2 \le
   \|\nabla u\|_{L^2(\Omega)}^2$ for every $u \in H^1_0(\Omega)$ whenever $\Omega \subseteq
   \prod_i (l_{0,i}, l_{1,i})$.
3. **Symmetric integration by parts and 2nd/4th-order Steklov chains**: proves
   $\langle \Delta_w u, v \rangle_{L^2(\Omega)} = -\langle \nabla u, \nabla v \rangle_{L^2(\Omega)}$
   for $u \in W^{2,2}(\Omega)$ and $v \in H^1_0(\Omega)$, and derives the second- and
   fourth-order Navier–Laplacian ($\Delta f \in H^1_0$, $f \in H^1_0$) Steklov inequalities.
4. **Dirichlet Poisson $W^{k,2}$ lifts, $H^2$/$H^4$ elliptic bounds, and $H^4 \hookrightarrow C_0$
   embedding**: constructs continuous solution operators
   `TauCeti.Wkp volume Ω 2 k →L[ℝ] TauCeti.Wkp volume Ω 2 (k + 2)` for $-\Delta_w u = f$ with
   $u \in H^1_0(\Omega)$ on smooth bounded domains ($n \ge 2$), proves
   `‖f‖_{W^{2,2}} ≤ C ‖Δ_w f‖_{L^2}` and `‖f‖_{W^{4,2}} ≤ C ‖Δ_w² f‖_{L^2}`, and combines the
   Seeley extension with the Bessel-potential Sobolev embedding `Wkp.toZeroAtInfty` to obtain
   supremum bounds $|u(x)| \le C_s \|\Delta_w^2 u\|_{L^2(\Omega)}$ for $2 \le n \le 7$.
5. **Active positive and negative witnesses on $(0, 1)^2$**: constructs a nonzero $H^1_0((0, 1)^2)$
   mode saturating the box Steklov constant $2\pi^2$, and shows the constant function $1$ violates
   the Steklov inequality and hence lies outside $H^1_0((0, 1)^2)$.

## Main declarations

* `PDE.laplacianSymbolCLM`, `PDE.weakLaplacianWkpL`,
  `PDE.weakLaplacianWkpL_zero`, `PDE.lowerOrder_weakLaplacianWkpL`,
  `PDE.value_weakLaplacianWkpL`, `PDE.firstOrder_weakLaplacianWkpL`.
* `PDE.boxSteklovConst`, `PDE.boxSteklovConst_mul_norm_value_sq_le`,
  `PDE.sqrt_boxSteklovConst_mul_norm_value_le`.
* `PDE.inner_weakLaplacianL_value_eq_neg_inner_gradient`,
  `PDE.boxSteklovConst_mul_norm_value_le_norm_weakLaplacianL`,
  `PDE.boxSteklovConst_mul_norm_gradient_sq_le_norm_weakLaplacianL_sq`,
  `PDE.boxSteklovConst_pow_four_mul_norm_value_four_sq_le_norm_bilaplacian_sq`,
  `PDE.boxSteklovConst_pow_three_mul_norm_gradient_firstOrder_sq_le_norm_bilaplacian_sq`.
* `PDE.exists_dirichletPoissonWkpLift`,
  `PDE.exists_norm_wkp_two_le_norm_weakLaplacian`,
  `PDE.exists_norm_wkp_four_le_norm_bilaplacian`,
  `PDE.exists_zeroAtInfty_sup_bound_wkp`,
  `PDE.exists_zeroAtInfty_sup_bound_bilaplacian`.
* `PDE.exists_unitSquare_boxSteklov_witness`,
  `PDE.exists_unitSquare_const_not_mem_w1p0`.
-/

public section

noncomputable section

open InnerProductSpace MeasureTheory TopologicalSpace
open scoped ENNReal InnerProductSpace ZeroAtInfty

/-! ### 1. All-order weak Laplacian on `Wkp` -/

namespace PDE

section AllOrderWeakLaplacian

open TauCeti TauCeti.Wkp

section LaplacianSymbol

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Linear algebraic symbol mapping an order-`(m + 2)` iterated gradient to an order-`m`
iterated gradient by taking the trace in the innermost two slots: at `m = 0` it maps
`M : E →L[ℝ] (E →L[ℝ] E)` to the Riesz representative of `v ↦ tr(M v)`. -/
def laplacianSymbolCLM : (m : ℕ) → IteratedGradient E (m + 2) →L[ℝ] IteratedGradient E m
  | 0 =>
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.compL ℝ E (E →L[ℝ] E) ℝ (traceCLM ℝ E))
  | m + 1 =>
    ContinuousLinearMap.compL ℝ E (IteratedGradient E (m + 2)) (IteratedGradient E m)
      (laplacianSymbolCLM m)

/-- Evaluation of `laplacianSymbolCLM 0` as the Riesz dual of `v ↦ tr(M v)`. -/
theorem laplacianSymbolCLM_zero_apply (M : IteratedGradient E 2) :
    laplacianSymbolCLM 0 M = (InnerProductSpace.toDual ℝ E).symm ((traceCLM ℝ E).comp M) := by
  rw [laplacianSymbolCLM]
  rfl

/-- Evaluation of `laplacianSymbolCLM (m + 1)` by left-composition with `laplacianSymbolCLM m`. -/
theorem laplacianSymbolCLM_succ_apply (m : ℕ) (M : IteratedGradient E (m + 3)) :
    laplacianSymbolCLM (m + 1) M = (laplacianSymbolCLM m).comp M := by
  rw [laplacianSymbolCLM]
  rfl

private lemma innerSL_toDual_symm (L : E →L[ℝ] ℝ) :
    innerSL ℝ ((InnerProductSpace.toDual ℝ E).symm L) = L := by
  ext w
  rw [innerSL_apply_apply, InnerProductSpace.toDual_symm_apply]

end LaplacianSymbol

section HigherWeakLaplacian

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma hasWeakFDerivOn_weakLaplacian_one (u : Wkp mu Omega p 3) :
    HasWeakFDerivOn mu Omega (weakLaplacianL (lowerOrder 2 u))
      (fun x ↦ innerSL ℝ
        ((laplacianSymbolCLM (E := E) 0).compLpL p (mu.restrict Omega)
          (iteratedGradient 2 u) x)) := by
  have h1 := (hasWeakFDerivOn_iteratedGradient 1 u).clm_comp (traceCLM ℝ E)
  refine (h1.congr_ae ?_).congr_ae_deriv ?_
  · filter_upwards [coeFn_weakLaplacianL (lowerOrder 2 u)] with x hx
    exact (traceCLM_apply _).trans hx.symm
  · filter_upwards [(laplacianSymbolCLM (E := E) 0).coeFn_compLpL (μ := mu.restrict Omega) (p := p)
      (iteratedGradient 2 u)] with x hx
    rw [hx, laplacianSymbolCLM_zero_apply, innerSL_toDual_symm]

private def weakLaplacianWkpOne :
    Wkp mu Omega p 3 →L[ℝ] Wkp mu Omega p 1 :=
  let toFun : Wkp mu Omega p 3 → W1p mu Omega p := fun u ↦
    W1p.mk (weakLaplacianL (lowerOrder 2 u))
      ((laplacianSymbolCLM (E := E) 0).compLpL p (mu.restrict Omega) (iteratedGradient 2 u))
      (hasWeakFDerivOn_weakLaplacian_one u)
  LinearMap.mkContinuous
    { toFun := toFun
      map_add' := fun u v ↦ by
        apply W1p.ext_value
        change W1p.value (toFun (u + v)) = W1p.value (toFun u + toFun v)
        rw [← W1p.valueL_apply (toFun u + toFun v), map_add, W1p.valueL_apply, W1p.valueL_apply]
        dsimp only [toFun]
        rw [W1p.value_mk, W1p.value_mk, W1p.value_mk, ← lowerOrderL_apply, map_add,
          (weakLaplacianL (mu := mu) (Omega := Omega) (p := p)).map_add,
          lowerOrderL_apply, lowerOrderL_apply]
      map_smul' := fun c u ↦ by
        apply W1p.ext_value
        change W1p.value (toFun (c • u)) = W1p.value (c • toFun u)
        rw [← W1p.valueL_apply (c • toFun u), map_smul, W1p.valueL_apply]
        dsimp only [toFun]
        rw [W1p.value_mk, W1p.value_mk, ← lowerOrderL_apply, map_smul,
          (weakLaplacianL (mu := mu) (Omega := Omega) (p := p)).map_smul, lowerOrderL_apply] }
    (‖traceCLM ℝ E‖ + ‖laplacianSymbolCLM (E := E) 0‖)
    fun u ↦ by
      change ‖toFun u‖ ≤ (‖traceCLM ℝ E‖ + ‖laplacianSymbolCLM (E := E) 0‖) * ‖u‖
      have h1 : ‖weakLaplacianL (lowerOrder 2 u)‖ ≤ ‖traceCLM ℝ E‖ * ‖u‖ :=
        (norm_weakLaplacianL_le _).trans
          (mul_le_mul_of_nonneg_left (norm_lowerOrder_le 2 u) (norm_nonneg _))
      have h2 : ‖(laplacianSymbolCLM (E := E) 0).compLpL p (mu.restrict Omega)
            (iteratedGradient 2 u)‖ ≤
          ‖laplacianSymbolCLM (E := E) 0‖ * ‖u‖ :=
        (((laplacianSymbolCLM (E := E) 0).compLpL p (mu.restrict Omega)).le_opNorm _).trans
          (mul_le_mul ((laplacianSymbolCLM (E := E) 0).norm_compLpL_le)
            (norm_iteratedGradient_le 2 u) (norm_nonneg _) (norm_nonneg _))
      calc ‖toFun u‖
          ≤ ‖W1p.value (toFun u)‖ + ‖W1p.gradient (toFun u)‖ :=
            W1p.norm_le_norm_value_add_norm_gradient (toFun u)
        _ = ‖weakLaplacianL (lowerOrder 2 u)‖ +
              ‖(laplacianSymbolCLM (E := E) 0).compLpL p (mu.restrict Omega)
                (iteratedGradient 2 u)‖ := by
            simp only [toFun, W1p.value_mk, W1p.gradient_mk]
        _ ≤ ‖traceCLM ℝ E‖ * ‖u‖ + ‖laplacianSymbolCLM (E := E) 0‖ * ‖u‖ := add_le_add h1 h2
        _ = (‖traceCLM ℝ E‖ + ‖laplacianSymbolCLM (E := E) 0‖) * ‖u‖ := by ring

private lemma lowerOrder_weakLaplacianWkpOne (u : Wkp mu Omega p 3) :
    lowerOrder 0 (weakLaplacianWkpOne u) = weakLaplacianL (lowerOrder 2 u) := by
  rw [lowerOrder_zero]
  exact W1p.value_mk _ _ _

private lemma iteratedGradient_weakLaplacianWkpOne (u : Wkp mu Omega p 3) :
    iteratedGradient 0 (weakLaplacianWkpOne u) =
      (laplacianSymbolCLM (E := E) 0).compLpL p (mu.restrict Omega) (iteratedGradient 2 u) := by
  rw [iteratedGradient_zero]
  exact W1p.gradient_mk _ _ _

private lemma hasWeakFDerivOn_weakLaplacian_succ {m : ℕ}
    (prev : Wkp mu Omega p (m + 3) →L[ℝ] Wkp mu Omega p (m + 1))
    (hprev : ∀ w : Wkp mu Omega p (m + 3),
      iteratedGradient m (prev w) =
        (laplacianSymbolCLM (E := E) m).compLpL p (mu.restrict Omega)
          (iteratedGradient (m + 2) w))
    (u : Wkp mu Omega p (m + 4)) :
    HasWeakFDerivOn mu Omega (iteratedGradient m (prev (lowerOrder (m + 3) u)))
      ((laplacianSymbolCLM (E := E) (m + 1)).compLpL p (mu.restrict Omega)
        (iteratedGradient (m + 3) u)) := by
  rw [hprev (lowerOrder (m + 3) u)]
  have h1 := (hasWeakFDerivOn_iteratedGradient (m + 2) u).clm_comp (laplacianSymbolCLM (E := E) m)
  refine (h1.congr_ae ?_).congr_ae_deriv ?_
  · exact ((laplacianSymbolCLM (E := E) m).coeFn_compLpL _).symm
  · filter_upwards [(laplacianSymbolCLM (E := E) (m + 1)).coeFn_compLpL
      (μ := mu.restrict Omega) (p := p) (iteratedGradient (m + 3) u)] with x hx
    rw [hx, laplacianSymbolCLM_succ_apply]

private def weakLaplacianWkpSucc {m : ℕ}
    (prev : Wkp mu Omega p (m + 3) →L[ℝ] Wkp mu Omega p (m + 1))
    (hprev : ∀ w : Wkp mu Omega p (m + 3),
      iteratedGradient m (prev w) =
        (laplacianSymbolCLM (E := E) m).compLpL p (mu.restrict Omega)
          (iteratedGradient (m + 2) w)) :
    Wkp mu Omega p (m + 4) →L[ℝ] Wkp mu Omega p (m + 2) :=
  let toFun : Wkp mu Omega p (m + 4) → Wkp mu Omega p (m + 2) := fun u ↦
    Wkp.mk m (prev (lowerOrder (m + 3) u))
      ((laplacianSymbolCLM (E := E) (m + 1)).compLpL p (mu.restrict Omega)
        (iteratedGradient (m + 3) u))
      (hasWeakFDerivOn_weakLaplacian_succ prev hprev u)
  LinearMap.mkContinuous
    { toFun := toFun
      map_add' := fun u v ↦ by
        apply ext_lowerOrder (m + 1)
        change lowerOrder (m + 1) (toFun (u + v)) = lowerOrder (m + 1) (toFun u + toFun v)
        rw [← lowerOrderL_apply (m + 1) (toFun u + toFun v), map_add,
          lowerOrderL_apply, lowerOrderL_apply]
        dsimp only [toFun]
        rw [lowerOrder_mk, lowerOrder_mk, lowerOrder_mk, ← lowerOrderL_apply, map_add,
          prev.map_add, lowerOrderL_apply, lowerOrderL_apply]
      map_smul' := fun c u ↦ by
        apply ext_lowerOrder (m + 1)
        change lowerOrder (m + 1) (toFun (c • u)) = lowerOrder (m + 1) (c • toFun u)
        rw [← lowerOrderL_apply (m + 1) (c • toFun u), map_smul, lowerOrderL_apply]
        dsimp only [toFun]
        rw [lowerOrder_mk, lowerOrder_mk, ← lowerOrderL_apply,
          (lowerOrderL (mu := mu) (Omega := Omega) (p := p) (m + 3)).map_smul,
          prev.map_smul, lowerOrderL_apply] }
    (‖prev‖ + ‖laplacianSymbolCLM (E := E) (m + 1)‖)
    fun u ↦ by
      change ‖toFun u‖ ≤ (‖prev‖ + ‖laplacianSymbolCLM (E := E) (m + 1)‖) * ‖u‖
      have h1 : ‖prev (lowerOrder (m + 3) u)‖ ≤ ‖prev‖ * ‖u‖ :=
        (prev.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (norm_lowerOrder_le _ u) (norm_nonneg _))
      have h2 : ‖(laplacianSymbolCLM (E := E) (m + 1)).compLpL p (mu.restrict Omega)
            (iteratedGradient (m + 3) u)‖ ≤
          ‖laplacianSymbolCLM (E := E) (m + 1)‖ * ‖u‖ :=
        (((laplacianSymbolCLM (E := E) (m + 1)).compLpL p (mu.restrict Omega)).le_opNorm _).trans
          (mul_le_mul ((laplacianSymbolCLM (E := E) (m + 1)).norm_compLpL_le)
            (norm_iteratedGradient_le (m + 3) u) (norm_nonneg _) (norm_nonneg _))
      calc ‖toFun u‖
          ≤ ‖lowerOrder (m + 1) (toFun u)‖ + ‖iteratedGradient (m + 1) (toFun u)‖ :=
            norm_le_norm_lowerOrder_add_norm_iteratedGradient (m + 1) (toFun u)
        _ = ‖prev (lowerOrder (m + 3) u)‖ +
              ‖(laplacianSymbolCLM (E := E) (m + 1)).compLpL p (mu.restrict Omega)
                (iteratedGradient (m + 3) u)‖ := by
            simp only [toFun, lowerOrder_mk, iteratedGradient_mk]
        _ ≤ ‖prev‖ * ‖u‖ + ‖laplacianSymbolCLM (E := E) (m + 1)‖ * ‖u‖ := add_le_add h1 h2
        _ = (‖prev‖ + ‖laplacianSymbolCLM (E := E) (m + 1)‖) * ‖u‖ := by ring

private lemma lowerOrder_weakLaplacianWkpSucc {m : ℕ}
    (prev : Wkp mu Omega p (m + 3) →L[ℝ] Wkp mu Omega p (m + 1))
    (hprev : ∀ w : Wkp mu Omega p (m + 3),
      iteratedGradient m (prev w) =
        (laplacianSymbolCLM m).compLpL p (mu.restrict Omega) (iteratedGradient (m + 2) w))
    (u : Wkp mu Omega p (m + 4)) :
    lowerOrder (m + 1) (weakLaplacianWkpSucc prev hprev u) = prev (lowerOrder (m + 3) u) :=
  lowerOrder_mk m _ _ _

private lemma iteratedGradient_weakLaplacianWkpSucc {m : ℕ}
    (prev : Wkp mu Omega p (m + 3) →L[ℝ] Wkp mu Omega p (m + 1))
    (hprev : ∀ w : Wkp mu Omega p (m + 3),
      iteratedGradient m (prev w) =
        (laplacianSymbolCLM m).compLpL p (mu.restrict Omega) (iteratedGradient (m + 2) w))
    (u : Wkp mu Omega p (m + 4)) :
    iteratedGradient (m + 1) (weakLaplacianWkpSucc prev hprev u) =
      (laplacianSymbolCLM (E := E) (m + 1)).compLpL p (mu.restrict Omega)
        (iteratedGradient (m + 3) u) :=
  iteratedGradient_mk m _ _ _

private def weakLaplacianWkpRec :
    (m : ℕ) → {op : Wkp mu Omega p (m + 3) →L[ℝ] Wkp mu Omega p (m + 1) //
      ∀ u : Wkp mu Omega p (m + 3),
        iteratedGradient m (op u) =
          (laplacianSymbolCLM m).compLpL p (mu.restrict Omega) (iteratedGradient (m + 2) u)}
  | 0 => ⟨weakLaplacianWkpOne, iteratedGradient_weakLaplacianWkpOne⟩
  | m + 1 =>
    let prev := weakLaplacianWkpRec m
    ⟨weakLaplacianWkpSucc prev.1 prev.2, iteratedGradient_weakLaplacianWkpSucc prev.1 prev.2⟩

/-- **All-order continuous linear weak Laplacian** $\Delta_w : W^{k+2,p}(\Omega) \to_L
W^{k,p}(\Omega)$. At $k = 0$ it is `TauCeti.Wkp.weakLaplacianL`; at order $k + 1$ it lifts
`weakLaplacianL` together with all higher weak derivatives via `laplacianSymbolCLM`. -/
def weakLaplacianWkpL : (k : ℕ) → Wkp mu Omega p (k + 2) →L[ℝ] Wkp mu Omega p k
  | 0 => weakLaplacianL
  | m + 1 => (weakLaplacianWkpRec m).1

/-- At order zero, `PDE.weakLaplacianWkpL 0` is `TauCeti.Wkp.weakLaplacianL`. -/
@[simp]
theorem weakLaplacianWkpL_zero :
    weakLaplacianWkpL (mu := mu) (Omega := Omega) (p := p) 0 = weakLaplacianL := by
  rw [weakLaplacianWkpL]

/-- Applying `PDE.weakLaplacianWkpL 0` evaluates to `TauCeti.Wkp.weakLaplacianL`. -/
theorem weakLaplacianWkpL_zero_apply (u : Wkp mu Omega p 2) :
    weakLaplacianWkpL 0 u = weakLaplacianL u := by
  rw [weakLaplacianWkpL_zero]

/-- Taking the highest weak derivative commutes with `PDE.weakLaplacianWkpL`. -/
theorem iteratedGradient_weakLaplacianWkpL (m : ℕ) (u : Wkp mu Omega p (m + 3)) :
    iteratedGradient m (weakLaplacianWkpL (m + 1) u) =
      (laplacianSymbolCLM m).compLpL p (mu.restrict Omega) (iteratedGradient (m + 2) u) := by
  rw [weakLaplacianWkpL]
  exact (weakLaplacianWkpRec m).2 u

/-- Lower-order projection commutes with `PDE.weakLaplacianWkpL`. -/
theorem lowerOrder_weakLaplacianWkpL :
    ∀ (k : ℕ) (u : Wkp mu Omega p (k + 3)),
      lowerOrder k (weakLaplacianWkpL (k + 1) u) = weakLaplacianWkpL k (lowerOrder (k + 2) u)
  | 0, u => by
    change lowerOrder 0 ((weakLaplacianWkpRec 0).1 u) = weakLaplacianL (lowerOrder 2 u)
    rw [weakLaplacianWkpRec]
    exact lowerOrder_weakLaplacianWkpOne u
  | m + 1, u => by
    change lowerOrder (m + 1) ((weakLaplacianWkpRec (m + 1)).1 u) =
      (weakLaplacianWkpRec m).1 (lowerOrder (m + 3) u)
    rw [weakLaplacianWkpRec]
    exact lowerOrder_weakLaplacianWkpSucc (weakLaplacianWkpRec m).1 (weakLaplacianWkpRec m).2 u

/-- The `Lᵖ` value of `PDE.weakLaplacianWkpL k u` equals `TauCeti.Wkp.weakLaplacianL` of the
order-two projection of `u`. -/
theorem value_weakLaplacianWkpL :
    ∀ (k : ℕ) (u : Wkp mu Omega p (k + 2)),
      value k (weakLaplacianWkpL k u) = weakLaplacianL (lowerOrderIter (by omega : 2 ≤ k + 2) u)
  | 0, u => by simp
  | k + 1, u => by
    rw [value_succ, lowerOrder_weakLaplacianWkpL, value_weakLaplacianWkpL k (lowerOrder (k + 2) u),
      ← lowerOrderIter_succ (by omega : 2 ≤ k + 2) (by omega : 2 ≤ k + 3) u]

/-- Taking the first-order part commutes with `PDE.weakLaplacianWkpL`. -/
theorem firstOrder_weakLaplacianWkpL :
    ∀ (k : ℕ) (u : Wkp mu Omega p (k + 3)),
      firstOrder k (weakLaplacianWkpL (k + 1) u) =
        weakLaplacianWkpL 1 (lowerOrderIter (by omega : 3 ≤ k + 3) u)
  | 0, u => by simp; rfl
  | k + 1, u => by
    rw [firstOrder_succ, lowerOrder_weakLaplacianWkpL,
      firstOrder_weakLaplacianWkpL k (lowerOrder (k + 3) u),
      ← lowerOrderIter_succ (by omega : 3 ≤ k + 3) (by omega : 3 ≤ k + 4) u]

/-- Weak gradient of `weakLaplacianWkpL 1 u` for `u ∈ W^{3,p}(Ω)`. -/
theorem gradient_weakLaplacianWkpL_one (u : Wkp mu Omega p 3) :
    W1p.gradient (weakLaplacianWkpL 1 u) =
      (laplacianSymbolCLM 0).compLpL p (mu.restrict Omega) (iteratedGradient 2 u) := by
  rw [← iteratedGradient_zero, iteratedGradient_weakLaplacianWkpL 0 u]

/-- Weak gradient of `lowerOrder 1 (weakLaplacianWkpL 2 u)` for `u ∈ W^{4,p}(Ω)`. -/
theorem gradient_lowerOrder_weakLaplacianWkpL (u : Wkp mu Omega p 4) :
    W1p.gradient (lowerOrder 1 (weakLaplacianWkpL 2 u)) =
      (laplacianSymbolCLM 0).compLpL p (mu.restrict Omega)
        (iteratedGradient 2 (lowerOrder 3 u)) := by
  rw [lowerOrder_weakLaplacianWkpL 1 u, gradient_weakLaplacianWkpL_one]

end HigherWeakLaplacian

end AllOrderWeakLaplacian

/-! ### 2. Box Steklov constant and subdomain `H¹₀` inequality -/

open Bornology Metric Set TauCeti TauCeti.PDE
open scoped Real

section BoxSteklovConst

/-- The **box Steklov constant** (principal Dirichlet Laplacian eigenvalue)
$\Lambda(l_0, l_1) = \sum_{i \in \iota} (\pi / (l_{1,i} - l_{0,i}))^2$ of an open coordinate box
$\prod_{i \in \iota} (l_{0,i}, l_{1,i})$. -/
def boxSteklovConst {ι : Type*} [Fintype ι] (l₀ l₁ : ι → ℝ) : ℝ :=
  ∑ i : ι, (π / (l₁ i - l₀ i)) ^ 2

/-- Definitional expansion of `PDE.boxSteklovConst`. -/
theorem boxSteklovConst_def {ι : Type*} [Fintype ι] (l₀ l₁ : ι → ℝ) :
    boxSteklovConst l₀ l₁ = ∑ i : ι, (π / (l₁ i - l₀ i)) ^ 2 := by
  rw [boxSteklovConst]

/-- `PDE.boxSteklovConst` is always nonnegative. -/
theorem boxSteklovConst_nonneg {ι : Type*} [Fintype ι] (l₀ l₁ : ι → ℝ) :
    0 ≤ boxSteklovConst l₀ l₁ := by
  rw [boxSteklovConst_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `PDE.boxSteklovConst` is strictly positive whenever the index type is nonempty and
`l₀ i < l₁ i` for all `i`. -/
theorem boxSteklovConst_pos {ι : Type*} [Fintype ι] [Nonempty ι] {l₀ l₁ : ι → ℝ}
    (hl : ∀ i, l₀ i < l₁ i) : 0 < boxSteklovConst l₀ l₁ := by
  rw [boxSteklovConst_def]
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  exact sq_pos_of_pos (div_pos Real.pi_pos (sub_pos.mpr (hl i₀)))

/-- On the planar unit square $(0, 1)^2$, `PDE.boxSteklovConst` equals $2\pi^2$. -/
theorem boxSteklovConst_unitSquare :
    boxSteklovConst (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1) = 2 * π ^ 2 := by
  rw [boxSteklovConst_def, Fin.sum_univ_two]
  norm_num
  ring

/-- `PDE.boxSteklovConst` coincides with the first Dirichlet eigenvalue of $-\Delta$ on
`TauCeti.PDE.openBox l₀ l₁`. -/
theorem boxSteklovConst_eq_firstDirichletEigenvalue_openBox
    {ι : Type*} [Fintype ι] [DecidableEq ι] (l₀ l₁ : ι → ℝ) (hl : ∀ i, l₀ i < l₁ i)
    (hcoeff : MemLp (fun x ↦ energyIntegrand ((fun _ ↦ (1 : Matrix ι ι ℝ)) x)
        ((0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x)
        ((0 : EuclideanSpace ℝ ι → ℝ) x)) ⊤
        (volume.restrict (openBox l₀ l₁ : Set (EuclideanSpace ℝ ι))))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff)) :
    boxSteklovConst l₀ l₁ = firstDirichletEigenvalue hcoeff hcoercive := by
  rw [boxSteklovConst_def]
  exact (firstDirichletEigenvalue_laplacian_openBox hl hcoeff hcoercive).symm

/-- Monotonicity of `PDE.boxSteklovConst`: enlarging the box lowers the Steklov constant. -/
theorem boxSteklovConst_le_of_le {ι : Type*} [Fintype ι] {l₀ l₁ l₀' l₁' : ι → ℝ}
    (hl : ∀ i, l₀ i < l₁ i) (h0 : ∀ i, l₀' i ≤ l₀ i) (h1 : ∀ i, l₁ i ≤ l₁' i) :
    boxSteklovConst l₀' l₁' ≤ boxSteklovConst l₀ l₁ := by
  rw [boxSteklovConst_def, boxSteklovConst_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hba : 0 < l₁ i - l₀ i := sub_pos.mpr (hl i)
  have hle : l₁ i - l₀ i ≤ l₁' i - l₀' i := sub_le_sub (h1 i) (h0 i)
  have hdiv : π / (l₁' i - l₀' i) ≤ π / (l₁ i - l₀ i) :=
    div_le_div_of_nonneg_left Real.pi_pos.le hba hle
  exact pow_le_pow_left₀ (div_nonneg Real.pi_pos.le (hba.trans_le hle).le) hdiv 2

/-- Monotonicity of `PDE.boxSteklovConst` from coordinatewise interval inclusion
`[l₀ i, l₁ i] ⊆ [l₀' i, l₁' i]`. -/
theorem boxSteklovConst_le_of_Icc_subset {ι : Type*} [Fintype ι] {l₀ l₁ l₀' l₁' : ι → ℝ}
    (hl : ∀ i, l₀ i < l₁ i) (hsub : ∀ i, Icc (l₀ i) (l₁ i) ⊆ Icc (l₀' i) (l₁' i)) :
    boxSteklovConst l₀' l₁' ≤ boxSteklovConst l₀ l₁ :=
  boxSteklovConst_le_of_le hl
    (fun i ↦ (hsub i (left_mem_Icc.mpr (hl i).le)).1)
    (fun i ↦ (hsub i (right_mem_Icc.mpr (hl i).le)).2)

end BoxSteklovConst

section SubdomainSteklov

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-- **Subdomain box Steklov inequality** (general index type with a coercivity witness on the
ambient box). -/
theorem boxSteklovConst_mul_norm_value_sq_le_of_isCoercive
    {ι : Type*} [Fintype ι] [DecidableEq ι] {l₀ l₁ : ι → ℝ} (hl : ∀ i, l₀ i < l₁ i)
    {Ω : Opens (EuclideanSpace ℝ ι)} (hsub : Ω ≤ openBox l₀ l₁)
    (hcoeff : MemLp (fun x ↦ energyIntegrand ((fun _ ↦ (1 : Matrix ι ι ℝ)) x)
        ((0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x)
        ((0 : EuclideanSpace ℝ ι → ℝ) x)) ⊤
        (volume.restrict (openBox l₀ l₁ : Set (EuclideanSpace ℝ ι))))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff))
    (u : W1p0 volume Ω 2) :
    boxSteklovConst l₀ l₁ * ‖W1p.value (u : W1p volume Ω 2)‖ ^ 2 ≤
      ‖W1p.gradient (u : W1p volume Ω 2)‖ ^ 2 := by
  have hsymm : ∀ v w : W1p0 volume (openBox l₀ l₁) 2,
      energyFormH1 (fun _ ↦ 1) 0 0 (v : W1p volume (openBox l₀ l₁) 2)
        (w : W1p volume (openBox l₀ l₁) 2) =
      energyFormH1 (fun _ ↦ 1) 0 0 (w : W1p volume (openBox l₀ l₁) 2)
        (v : W1p volume (openBox l₀ l₁) 2) :=
    fun _ _ ↦ energyFormH1_comm_of_isSymm_ae (ae_of_all _ fun _ ↦ Matrix.isSymm_one) _ _
  have heig := firstDirichletEigenvalue_laplacian_openBox hl hcoeff hcoercive
  have hray := firstDirichletEigenvalue_mul_norm_value_sq_le (a := fun _ ↦ 1) (b := 0) (c := 0)
    hcoeff hcoercive hsymm (W1p0.extendByZeroL hsub u)
  have hval := W1p0.norm_value_extendByZeroL hsub u
  have hen := energyFormH1_extendByZeroL (fun _ ↦ 1) 0 0 hsub u u
  have hgrad := energyFormH1_one_zero_zero_eq_inner (u : W1p volume Ω 2) (u : W1p volume Ω 2)
  calc boxSteklovConst l₀ l₁ * ‖W1p.value (u : W1p volume Ω 2)‖ ^ 2
      = firstDirichletEigenvalue hcoeff hcoercive *
          ‖W1p.value ((W1p0.extendByZeroL hsub u : W1p0 volume (openBox l₀ l₁) 2) :
            W1p volume (openBox l₀ l₁) 2)‖ ^ 2 := by
        rw [boxSteklovConst_def, ← heig, hval]
    _ ≤ energyFormH1 (fun _ ↦ 1) 0 0
          ((W1p0.extendByZeroL hsub u : W1p0 volume (openBox l₀ l₁) 2) :
            W1p volume (openBox l₀ l₁) 2)
          ((W1p0.extendByZeroL hsub u : W1p0 volume (openBox l₀ l₁) 2) :
            W1p volume (openBox l₀ l₁) 2) := hray
    _ = ‖W1p.gradient (u : W1p volume Ω 2)‖ ^ 2 := by
        rw [hen, hgrad, real_inner_self_eq_norm_sq]

/-- **Box Steklov inequality on subdomains of `openBox l₀ l₁`.** For `n > 0`, `l₀ i < l₁ i`,
`Ω ≤ openBox l₀ l₁`, and every `u ∈ H¹₀(Ω)`,
`boxSteklovConst l₀ l₁ * ‖u‖²_{L²(Ω)} ≤ ‖∇u‖²_{L²(Ω)}`. -/
theorem boxSteklovConst_mul_norm_value_sq_le {n : ℕ} (hn : 0 < n) {l₀ l₁ : Fin n → ℝ}
    (hl : ∀ i, l₀ i < l₁ i) {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hsub : Ω ≤ openBox l₀ l₁)
    (u : W1p0 volume Ω 2) :
    boxSteklovConst l₀ l₁ * ‖W1p.value (u : W1p volume Ω 2)‖ ^ 2 ≤
      ‖W1p.gradient (u : W1p volume Ω 2)‖ ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  refine (exists_isCoercive_laplacian_of_isBounded (isBounded_openBox l₀ l₁)).elim
    fun hcoeff hcoercive ↦ ?_
  exact boxSteklovConst_mul_norm_value_sq_le_of_isCoercive hl hsub hcoeff hcoercive u

/-- Norm form of the subdomain box Steklov inequality:
`√(boxSteklovConst l₀ l₁) * ‖u‖_{L²(Ω)} ≤ ‖∇u‖_{L²(Ω)}`. -/
theorem sqrt_boxSteklovConst_mul_norm_value_le {n : ℕ} (hn : 0 < n) {l₀ l₁ : Fin n → ℝ}
    (hl : ∀ i, l₀ i < l₁ i) {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hsub : Ω ≤ openBox l₀ l₁)
    (u : W1p0 volume Ω 2) :
    Real.sqrt (boxSteklovConst l₀ l₁) * ‖W1p.value (u : W1p volume Ω 2)‖ ≤
      ‖W1p.gradient (u : W1p volume Ω 2)‖ := by
  have hsq := boxSteklovConst_mul_norm_value_sq_le hn hl hsub u
  have hs : (Real.sqrt (boxSteklovConst l₀ l₁) * ‖W1p.value (u : W1p volume Ω 2)‖) ^ 2 ≤
      ‖W1p.gradient (u : W1p volume Ω 2)‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (boxSteklovConst_nonneg l₀ l₁)]
    exact hsq
  nlinarith [norm_nonneg (W1p.value (u : W1p volume Ω 2)),
    norm_nonneg (W1p.gradient (u : W1p volume Ω 2)), Real.sqrt_nonneg (boxSteklovConst l₀ l₁)]

/-- Inverse-constant squared norm form of the subdomain box Steklov inequality:
`‖u‖²_{L²(Ω)} ≤ (1 / boxSteklovConst l₀ l₁) * ‖∇u‖²_{L²(Ω)}`. -/
theorem norm_value_sq_le_inv_boxSteklovConst_mul_norm_gradient_sq {n : ℕ} (hn : 0 < n)
    {l₀ l₁ : Fin n → ℝ} (hl : ∀ i, l₀ i < l₁ i) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hsub : Ω ≤ openBox l₀ l₁) (u : W1p0 volume Ω 2) :
    ‖W1p.value (u : W1p volume Ω 2)‖ ^ 2 ≤
      (1 / boxSteklovConst l₀ l₁) * ‖W1p.gradient (u : W1p volume Ω 2)‖ ^ 2 := by
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have ha : 0 < boxSteklovConst l₀ l₁ := boxSteklovConst_pos hl
  rw [one_div, inv_mul_eq_div, le_div_iff₀ ha, mul_comm]
  exact boxSteklovConst_mul_norm_value_sq_le hn hl hsub u

end SubdomainSteklov

/-! ### 3. Symmetric IBP and 2nd/4th-order Navier–Laplacian Steklov chain -/

section NavierSteklovChain

open scoped Gradient Distributions

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-- **Symmetric integration by parts for `Wkp.weakLaplacianL`.** For every $u \in W^{2,2}(\Omega)$
and $v \in H^1_0(\Omega)$,
$\langle \Delta_w u, v \rangle_{L^2(\Omega)} =
-\langle \nabla u, \nabla v \rangle_{L^2(\Omega)}$. -/
theorem inner_weakLaplacianL_value_eq_neg_inner_gradient
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} (u : Wkp mu Omega 2 2) (v : W1p0 mu Omega 2) :
    ⟪Wkp.weakLaplacianL u, W1p.value (v : W1p mu Omega 2)⟫_ℝ =
      -⟪W1p.gradient (Wkp.lowerOrder 1 u), W1p.gradient (v : W1p mu Omega 2)⟫_ℝ := by
  have hcontL : Continuous fun w : W1p mu Omega 2 ↦ ⟪Wkp.weakLaplacianL u, W1p.value w⟫_ℝ :=
    ((innerSL ℝ (Wkp.weakLaplacianL u)).comp W1p.valueL).continuous.congr fun w ↦ by
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, W1p.valueL_apply]
  have hcontR : Continuous fun w : W1p mu Omega 2 ↦
      -⟪W1p.gradient (Wkp.lowerOrder 1 u), W1p.gradient w⟫_ℝ :=
    (-((innerSL ℝ (W1p.gradient (Wkp.lowerOrder 1 u))).comp W1p.gradientL)).continuous.congr
      fun w ↦ by
        simp only [neg_apply, ContinuousLinearMap.comp_apply,
          innerSL_apply_apply, W1p.gradientL_apply]
  have hclosed : IsClosed {w : W1p mu Omega 2 |
      ⟪Wkp.weakLaplacianL u, W1p.value w⟫_ℝ =
        -⟪W1p.gradient (Wkp.lowerOrder 1 u), W1p.gradient w⟫_ℝ} :=
    isClosed_eq hcontL hcontR
  refine w1p0Submodule_subset_of_isClosed hclosed (fun φ ↦ ?_) v.2
  rw [Set.mem_ofPred_eq]
  have hL : ⟪Wkp.weakLaplacianL u, W1p.value (W1p.ofTestFunctionₗ mu Omega 2 φ)⟫_ℝ =
      ∫ x, (φ : E → ℝ) x • (Wkp.weakLaplacianL u : E → ℝ) x ∂mu := by
    rw [L2.inner_def, ← setIntegral_smul_eq_integral_smul (Ω := Omega)
      (w := (Wkp.weakLaplacianL u : E → ℝ)) (φ := φ)]
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := mu) (Omega := Omega) (p := 2) φ] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, smul_eq_mul, mul_comm]
  have hR : ⟪W1p.gradient (Wkp.lowerOrder 1 u),
        W1p.gradient (W1p.ofTestFunctionₗ mu Omega 2 φ)⟫_ℝ =
      ∫ x, ⟪∇ (φ : E → ℝ) x, W1p.gradient (Wkp.lowerOrder 1 u) x⟫_ℝ ∂mu := by
    rw [L2.inner_def, W1p.gradient_ofTestFunctionₗ]
    have hset : ∫ x in (Omega : Set E),
          ⟪W1p.gradient (Wkp.lowerOrder 1 u) x,
            gradientTestFunctionLp (mu := mu) 2 φ x⟫_ℝ ∂mu =
        ∫ x in (Omega : Set E),
          ⟪∇ (φ : E → ℝ) x, W1p.gradient (Wkp.lowerOrder 1 u) x⟫_ℝ ∂mu := by
      refine integral_congr_ae ?_
      filter_upwards [gradientTestFunctionLp_apply_ae (mu := mu) (Omega := Omega) 2 φ] with x hx
      rw [hx, real_inner_comm]
    rw [hset]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    have hnot : x ∉ tsupport (φ : E → ℝ) := fun ht ↦ hx (φ.tsupport_subset ht)
    have hfd : fderiv ℝ (φ : E → ℝ) x = 0 := by
      rw [(notMem_tsupport_iff_eventuallyEq.1 hnot).fderiv_eq]; exact fderiv_const_apply 0
    simp [gradient, hfd]
  rw [hL, ← Wkp.integral_laplacian_smul_eq_weakLaplacianL u φ,
    ← Wkp.value_lowerOrder_one u,
    (W1p.hasWeakFDerivOn (Wkp.lowerOrder 1 u)).integral_laplacian_smul_eq_neg_integral_inner φ, hR]

/-- **Dirichlet energy identity for $H^2 \cap H^1_0$**:
$\|\nabla f\|_{L^2(\Omega)}^2 = -\langle \Delta_w f, f \rangle_{L^2(\Omega)}$. -/
theorem norm_gradient_lowerOrder_sq_eq_neg_inner_weakLaplacianL
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} (f : Wkp mu Omega 2 2) (hf : Wkp.lowerOrder 1 f ∈ w1p0Submodule mu Omega 2) :
    ‖W1p.gradient (Wkp.lowerOrder 1 f)‖ ^ 2 = -⟪Wkp.weakLaplacianL f, Wkp.value 2 f⟫_ℝ := by
  have hibp := inner_weakLaplacianL_value_eq_neg_inner_gradient f ⟨Wkp.lowerOrder 1 f, hf⟩
  change ⟪Wkp.weakLaplacianL f, W1p.value (Wkp.lowerOrder 1 f)⟫_ℝ =
    -⟪W1p.gradient (Wkp.lowerOrder 1 f), W1p.gradient (Wkp.lowerOrder 1 f)⟫_ℝ at hibp
  rw [Wkp.value_lowerOrder_one, real_inner_self_eq_norm_sq] at hibp
  linarith

/-- **Interpolated gradient–Laplacian Cauchy–Schwarz bound**:
$\|\nabla f\|_{L^2(\Omega)}^2 \le \|\Delta_w f\|_{L^2(\Omega)} \|f\|_{L^2(\Omega)}$ for
$f \in W^{2,2}(\Omega)$ with $f \in H^1_0(\Omega)$. -/
theorem norm_gradient_lowerOrder_sq_le_norm_weakLaplacianL_mul_norm_value
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} (f : Wkp mu Omega 2 2) (hf : Wkp.lowerOrder 1 f ∈ w1p0Submodule mu Omega 2) :
    ‖W1p.gradient (Wkp.lowerOrder 1 f)‖ ^ 2 ≤ ‖Wkp.weakLaplacianL f‖ * ‖Wkp.value 2 f‖ := by
  rw [norm_gradient_lowerOrder_sq_eq_neg_inner_weakLaplacianL f hf]
  exact (neg_le_abs _).trans (abs_real_inner_le_norm _ _)

/-- **Fourth-order Navier–Laplacian gradient–bilaplacian interpolation bound**:
$\|\nabla(\Delta_w f)\|_{L^2(\Omega)}^2 \le \|\Delta_w^2 f\|_{L^2(\Omega)}
\|\Delta_w f\|_{L^2(\Omega)}$ on any open set $\Omega$. -/
theorem norm_gradient_lowerOrder_weakLaplacianWkpL_sq_le
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} (f : Wkp mu Omega 2 4)
    (hf2 : Wkp.lowerOrder 1 (weakLaplacianWkpL 2 f) ∈ w1p0Submodule mu Omega 2) :
    ‖W1p.gradient (Wkp.lowerOrder 1 (weakLaplacianWkpL 2 f))‖ ^ 2 ≤
      ‖Wkp.weakLaplacianL (weakLaplacianWkpL 2 f)‖ *
        ‖Wkp.value 2 (weakLaplacianWkpL 2 f)‖ :=
  norm_gradient_lowerOrder_sq_le_norm_weakLaplacianL_mul_norm_value _ hf2

private lemma lowerOrder_one_lowerOrderIter_two_four {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Wkp mu Omega p 4) :
    Wkp.lowerOrder 1 (Wkp.lowerOrderIter (by omega : 2 ≤ 4) f) = Wkp.firstOrder 3 f := by
  apply W1p.ext_value
  rw [Wkp.value_lowerOrder_one, Wkp.value_lowerOrderIter, Wkp.value_firstOrder]

section SecondAndFourthOrderBox

variable {n : ℕ} (hn : 0 < n) {l₀ l₁ : Fin n → ℝ} (hl : ∀ i, l₀ i < l₁ i)
  {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hsub : Ω ≤ openBox l₀ l₁)

include hn hl hsub

/-- **Second-order box Steklov $L^2$ inequality**:
$\Lambda(l_0, l_1) \|f\|_{L^2(\Omega)} \le \|\Delta_w f\|_{L^2(\Omega)}$ for $f \in W^{2,2}(\Omega)$
with $f \in H^1_0(\Omega)$. -/
theorem boxSteklovConst_mul_norm_value_le_norm_weakLaplacianL
    (f : Wkp volume Ω 2 2) (hf : Wkp.lowerOrder 1 f ∈ w1p0Submodule volume Ω 2) :
    boxSteklovConst l₀ l₁ * ‖Wkp.value 2 f‖ ≤ ‖Wkp.weakLaplacianL f‖ := by
  have h1 := boxSteklovConst_mul_norm_value_sq_le hn hl hsub ⟨Wkp.lowerOrder 1 f, hf⟩
  have h2 := norm_gradient_lowerOrder_sq_le_norm_weakLaplacianL_mul_norm_value f hf
  change boxSteklovConst l₀ l₁ * ‖W1p.value (Wkp.lowerOrder 1 f)‖ ^ 2 ≤
    ‖W1p.gradient (Wkp.lowerOrder 1 f)‖ ^ 2 at h1
  rw [Wkp.value_lowerOrder_one] at h1
  have hchain : boxSteklovConst l₀ l₁ * ‖Wkp.value 2 f‖ ^ 2 ≤
      ‖Wkp.weakLaplacianL f‖ * ‖Wkp.value 2 f‖ := h1.trans h2
  rcases eq_or_lt_of_le (norm_nonneg (Wkp.value 2 f)) with hz | hpos
  · rw [← hz, mul_zero]; exact norm_nonneg _
  · nlinarith

/-- **Second-order squared box Steklov $L^2$ inequality**:
$\Lambda(l_0, l_1)^2 \|f\|_{L^2(\Omega)}^2 \le \|\Delta_w f\|_{L^2(\Omega)}^2$. -/
theorem boxSteklovConst_sq_mul_norm_value_sq_le_norm_weakLaplacianL_sq
    (f : Wkp volume Ω 2 2) (hf : Wkp.lowerOrder 1 f ∈ w1p0Submodule volume Ω 2) :
    boxSteklovConst l₀ l₁ ^ 2 * ‖Wkp.value 2 f‖ ^ 2 ≤ ‖Wkp.weakLaplacianL f‖ ^ 2 := by
  have h := boxSteklovConst_mul_norm_value_le_norm_weakLaplacianL hn hl hsub f hf
  have hsq : (boxSteklovConst l₀ l₁ * ‖Wkp.value 2 f‖) ^ 2 ≤ ‖Wkp.weakLaplacianL f‖ ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (boxSteklovConst_nonneg l₀ l₁) (norm_nonneg _)) h 2
  simpa only [mul_pow] using hsq

/-- **Second-order box Steklov gradient inequality**:
$\Lambda(l_0, l_1) \|\nabla f\|_{L^2(\Omega)}^2 \le \|\Delta_w f\|_{L^2(\Omega)}^2$. -/
theorem boxSteklovConst_mul_norm_gradient_sq_le_norm_weakLaplacianL_sq
    (f : Wkp volume Ω 2 2) (hf : Wkp.lowerOrder 1 f ∈ w1p0Submodule volume Ω 2) :
    boxSteklovConst l₀ l₁ * ‖W1p.gradient (Wkp.lowerOrder 1 f)‖ ^ 2 ≤
      ‖Wkp.weakLaplacianL f‖ ^ 2 := by
  have h1 := norm_gradient_lowerOrder_sq_le_norm_weakLaplacianL_mul_norm_value f hf
  have h2 := boxSteklovConst_mul_norm_value_le_norm_weakLaplacianL hn hl hsub f hf
  calc boxSteklovConst l₀ l₁ * ‖W1p.gradient (Wkp.lowerOrder 1 f)‖ ^ 2
      ≤ boxSteklovConst l₀ l₁ * (‖Wkp.weakLaplacianL f‖ * ‖Wkp.value 2 f‖) :=
        mul_le_mul_of_nonneg_left h1 (boxSteklovConst_nonneg l₀ l₁)
    _ = ‖Wkp.weakLaplacianL f‖ * (boxSteklovConst l₀ l₁ * ‖Wkp.value 2 f‖) := by ring
    _ ≤ ‖Wkp.weakLaplacianL f‖ * ‖Wkp.weakLaplacianL f‖ :=
        mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = ‖Wkp.weakLaplacianL f‖ ^ 2 := (sq _).symm

/-- Inverse-constant form of the second-order box Steklov gradient inequality:
$\|\nabla f\|_{L^2(\Omega)}^2 \le \frac{1}{\Lambda(l_0, l_1)} \|\Delta_w f\|_{L^2(\Omega)}^2$. -/
theorem norm_gradient_sq_le_inv_boxSteklovConst_mul_norm_weakLaplacianL_sq
    (f : Wkp volume Ω 2 2) (hf : Wkp.lowerOrder 1 f ∈ w1p0Submodule volume Ω 2) :
    ‖W1p.gradient (Wkp.lowerOrder 1 f)‖ ^ 2 ≤
      (1 / boxSteklovConst l₀ l₁) * ‖Wkp.weakLaplacianL f‖ ^ 2 := by
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have ha : 0 < boxSteklovConst l₀ l₁ := boxSteklovConst_pos hl
  rw [one_div, inv_mul_eq_div, le_div_iff₀ ha, mul_comm]
  exact boxSteklovConst_mul_norm_gradient_sq_le_norm_weakLaplacianL_sq hn hl hsub f hf

/-- **Fourth-order Navier–Laplacian $L^2$ Steklov bound on $\Delta_w f$**:
$\Lambda(l_0, l_1) \|\Delta_w f\|_{L^2(\Omega)} \le \|\Delta_w^2 f\|_{L^2(\Omega)}$ when
$\Delta_w f \in H^1_0(\Omega)$. -/
theorem boxSteklovConst_mul_norm_value_weakLaplacianWkpL_le (f : Wkp volume Ω 2 4)
    (hf2 : Wkp.lowerOrder 1 (weakLaplacianWkpL 2 f) ∈ w1p0Submodule volume Ω 2) :
    boxSteklovConst l₀ l₁ * ‖Wkp.value 2 (weakLaplacianWkpL 2 f)‖ ≤
      ‖Wkp.weakLaplacianL (weakLaplacianWkpL 2 f)‖ :=
  boxSteklovConst_mul_norm_value_le_norm_weakLaplacianL hn hl hsub _ hf2

/-- **Fourth-order squared Navier–Laplacian $L^2$ Steklov bound on $\Delta_w f$**:
$\Lambda(l_0, l_1)^2 \|\Delta_w f\|_{L^2(\Omega)}^2 \le \|\Delta_w^2 f\|_{L^2(\Omega)}^2$. -/
theorem boxSteklovConst_sq_mul_norm_value_weakLaplacianWkpL_sq_le (f : Wkp volume Ω 2 4)
    (hf2 : Wkp.lowerOrder 1 (weakLaplacianWkpL 2 f) ∈ w1p0Submodule volume Ω 2) :
    boxSteklovConst l₀ l₁ ^ 2 * ‖Wkp.value 2 (weakLaplacianWkpL 2 f)‖ ^ 2 ≤
      ‖Wkp.weakLaplacianL (weakLaplacianWkpL 2 f)‖ ^ 2 :=
  boxSteklovConst_sq_mul_norm_value_sq_le_norm_weakLaplacianL_sq hn hl hsub _ hf2

/-- **Fourth-order Navier–Laplacian Steklov bound on $\nabla(\Delta_w f)$**:
$\Lambda(l_0, l_1) \|\nabla(\Delta_w f)\|_{L^2(\Omega)}^2 \le \|\Delta_w^2 f\|_{L^2(\Omega)}^2$. -/
theorem boxSteklovConst_mul_norm_gradient_weakLaplacianWkpL_sq_le (f : Wkp volume Ω 2 4)
    (hf2 : Wkp.lowerOrder 1 (weakLaplacianWkpL 2 f) ∈ w1p0Submodule volume Ω 2) :
    boxSteklovConst l₀ l₁ *
        ‖W1p.gradient (Wkp.lowerOrder 1 (weakLaplacianWkpL 2 f))‖ ^ 2 ≤
      ‖Wkp.weakLaplacianL (weakLaplacianWkpL 2 f)‖ ^ 2 :=
  boxSteklovConst_mul_norm_gradient_sq_le_norm_weakLaplacianL_sq hn hl hsub _ hf2

/-- Inverse-constant Navier–Laplacian Steklov bound on $\nabla(\Delta_w f)$:
$\|\nabla(\Delta_w f)\|_{L^2(\Omega)}^2 \le
\Lambda(l_0, l_1)^{-1} \|\Delta_w^2 f\|_{L^2(\Omega)}^2$. -/
theorem norm_gradient_weakLaplacianWkpL_sq_le_inv_boxSteklovConst (f : Wkp volume Ω 2 4)
    (hf2 : Wkp.lowerOrder 1 (weakLaplacianWkpL 2 f) ∈ w1p0Submodule volume Ω 2) :
    ‖W1p.gradient (Wkp.lowerOrder 1 (weakLaplacianWkpL 2 f))‖ ^ 2 ≤
      (1 / boxSteklovConst l₀ l₁) * ‖Wkp.weakLaplacianL (weakLaplacianWkpL 2 f)‖ ^ 2 :=
  norm_gradient_sq_le_inv_boxSteklovConst_mul_norm_weakLaplacianL_sq hn hl hsub _ hf2

/-- **Fourth-order Navier Steklov $L^2$ step from $f$ to $\Delta_w f$**:
$\Lambda(l_0, l_1) \|f\|_{L^2(\Omega)} \le \|\Delta_w f\|_{L^2(\Omega)}$ when
$f \in H^1_0(\Omega)$. -/
theorem boxSteklovConst_mul_norm_value_four_le_norm_value_weakLaplacianWkpL
    (f : Wkp volume Ω 2 4) (hf1 : Wkp.firstOrder 3 f ∈ w1p0Submodule volume Ω 2) :
    boxSteklovConst l₀ l₁ * ‖Wkp.value 4 f‖ ≤ ‖Wkp.value 2 (weakLaplacianWkpL 2 f)‖ := by
  let f₂ := Wkp.lowerOrderIter (by omega : 2 ≤ 4) f
  have hf₂ : Wkp.lowerOrder 1 f₂ ∈ w1p0Submodule volume Ω 2 := by
    rwa [lowerOrder_one_lowerOrderIter_two_four f]
  have h := boxSteklovConst_mul_norm_value_le_norm_weakLaplacianL hn hl hsub f₂ hf₂
  rwa [Wkp.value_lowerOrderIter, ← value_weakLaplacianWkpL 2 f] at h

/-- **Fourth-order Navier Steklov $L^2$ bound from $f$ to $\Delta_w^2 f$**:
$\Lambda(l_0, l_1)^2 \|f\|_{L^2(\Omega)} \le \|\Delta_w^2 f\|_{L^2(\Omega)}$ when
$f, \Delta_w f \in H^1_0(\Omega)$. -/
theorem boxSteklovConst_sq_mul_norm_value_four_le_norm_bilaplacian (f : Wkp volume Ω 2 4)
    (hf1 : Wkp.firstOrder 3 f ∈ w1p0Submodule volume Ω 2)
    (hf2 : Wkp.lowerOrder 1 (weakLaplacianWkpL 2 f) ∈ w1p0Submodule volume Ω 2) :
    boxSteklovConst l₀ l₁ ^ 2 * ‖Wkp.value 4 f‖ ≤
      ‖Wkp.weakLaplacianL (weakLaplacianWkpL 2 f)‖ := by
  have h1 := boxSteklovConst_mul_norm_value_four_le_norm_value_weakLaplacianWkpL hn hl hsub f hf1
  have h2 := boxSteklovConst_mul_norm_value_weakLaplacianWkpL_le hn hl hsub f hf2
  calc boxSteklovConst l₀ l₁ ^ 2 * ‖Wkp.value 4 f‖
      = boxSteklovConst l₀ l₁ * (boxSteklovConst l₀ l₁ * ‖Wkp.value 4 f‖) := by ring
    _ ≤ boxSteklovConst l₀ l₁ * ‖Wkp.value 2 (weakLaplacianWkpL 2 f)‖ :=
        mul_le_mul_of_nonneg_left h1 (boxSteklovConst_nonneg l₀ l₁)
    _ ≤ ‖Wkp.weakLaplacianL (weakLaplacianWkpL 2 f)‖ := h2

/-- **Fourth-order Navier Steklov squared $L^2$ bound**:
$\Lambda(l_0, l_1)^4 \|f\|_{L^2(\Omega)}^2 \le \|\Delta_w^2 f\|_{L^2(\Omega)}^2$. -/
theorem boxSteklovConst_pow_four_mul_norm_value_four_sq_le_norm_bilaplacian_sq
    (f : Wkp volume Ω 2 4) (hf1 : Wkp.firstOrder 3 f ∈ w1p0Submodule volume Ω 2)
    (hf2 : Wkp.lowerOrder 1 (weakLaplacianWkpL 2 f) ∈ w1p0Submodule volume Ω 2) :
    boxSteklovConst l₀ l₁ ^ 4 * ‖Wkp.value 4 f‖ ^ 2 ≤
      ‖Wkp.weakLaplacianL (weakLaplacianWkpL 2 f)‖ ^ 2 := by
  have h := boxSteklovConst_sq_mul_norm_value_four_le_norm_bilaplacian hn hl hsub f hf1 hf2
  have hsq : (boxSteklovConst l₀ l₁ ^ 2 * ‖Wkp.value 4 f‖) ^ 2 ≤
      ‖Wkp.weakLaplacianL (weakLaplacianWkpL 2 f)‖ ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) (norm_nonneg _)) h 2
  calc boxSteklovConst l₀ l₁ ^ 4 * ‖Wkp.value 4 f‖ ^ 2
      = (boxSteklovConst l₀ l₁ ^ 2 * ‖Wkp.value 4 f‖) ^ 2 := by ring
    _ ≤ ‖Wkp.weakLaplacianL (weakLaplacianWkpL 2 f)‖ ^ 2 := hsq

/-- **Fourth-order Navier Steklov bound on $\nabla f$**:
$\Lambda(l_0, l_1)^3 \|\nabla f\|_{L^2(\Omega)}^2 \le \|\Delta_w^2 f\|_{L^2(\Omega)}^2$. -/
theorem boxSteklovConst_pow_three_mul_norm_gradient_firstOrder_sq_le_norm_bilaplacian_sq
    (f : Wkp volume Ω 2 4) (hf1 : Wkp.firstOrder 3 f ∈ w1p0Submodule volume Ω 2)
    (hf2 : Wkp.lowerOrder 1 (weakLaplacianWkpL 2 f) ∈ w1p0Submodule volume Ω 2) :
    boxSteklovConst l₀ l₁ ^ 3 * ‖W1p.gradient (Wkp.firstOrder 3 f)‖ ^ 2 ≤
      ‖Wkp.weakLaplacianL (weakLaplacianWkpL 2 f)‖ ^ 2 := by
  let f₂ := Wkp.lowerOrderIter (by omega : 2 ≤ 4) f
  have hf₂ : Wkp.lowerOrder 1 f₂ ∈ w1p0Submodule volume Ω 2 := by
    rwa [lowerOrder_one_lowerOrderIter_two_four f]
  have h1 := boxSteklovConst_mul_norm_gradient_sq_le_norm_weakLaplacianL_sq hn hl hsub f₂ hf₂
  rw [lowerOrder_one_lowerOrderIter_two_four f, ← value_weakLaplacianWkpL 2 f] at h1
  have h2 := boxSteklovConst_sq_mul_norm_value_weakLaplacianWkpL_sq_le hn hl hsub f hf2
  calc boxSteklovConst l₀ l₁ ^ 3 * ‖W1p.gradient (Wkp.firstOrder 3 f)‖ ^ 2
      = boxSteklovConst l₀ l₁ ^ 2 *
          (boxSteklovConst l₀ l₁ * ‖W1p.gradient (Wkp.firstOrder 3 f)‖ ^ 2) := by ring
    _ ≤ boxSteklovConst l₀ l₁ ^ 2 * ‖Wkp.value 2 (weakLaplacianWkpL 2 f)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    _ ≤ ‖Wkp.weakLaplacianL (weakLaplacianWkpL 2 f)‖ ^ 2 := h2

end SecondAndFourthOrderBox

end NavierSteklovChain

/-! ### 4. Dirichlet Poisson `Wkp` lift, `H²`/`H⁴` elliptic bounds, and `H⁴ → C₀` embedding -/

section DirichletPoissonLiftAndBounds

open Filter Topology

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

private lemma eq_zero_lp_of_forall_inner_value_eq_zero
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} {g : Lp ℝ 2 (mu.restrict Omega)}
    (hg : ∀ v : W1p0 mu Omega 2, ⟪g, W1p.value (v : W1p mu Omega 2)⟫_ℝ = 0) :
    g = 0 := by
  have hker : ∀ y : Lp ℝ 2 (mu.restrict Omega), ⟪g, y⟫_ℝ = 0 := by
    have hclosed : IsClosed {y : Lp ℝ 2 (mu.restrict Omega) | ⟪g, y⟫_ℝ = 0} :=
      isClosed_eq (innerSL ℝ g).continuous continuous_const
    intro y
    have hmem : y ∈ closure (Set.range (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2))) := by
      rw [(W1p0.denseRange_valueL_two (mu := mu) (Omega := Omega)).closure_eq]
      exact Set.mem_univ y
    refine (closure_minimal ?_ hclosed) hmem
    rintro _ ⟨v, rfl⟩
    rw [Set.mem_ofPred_eq, W1p0.valueL_apply]
    exact hg v
  exact inner_self_eq_zero.mp (hker g)

private lemma eq_zero_w1p0_of_energyFormH1_zero {m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    {w : W1p0 volume Ω 2}
    (hw : energyFormH1 (fun _ ↦ 1) 0 0 (w : W1p volume Ω 2) (w : W1p volume Ω 2) = 0) :
    w = 0 := by
  refine (exists_isCoercive_laplacian_of_isBounded hΩ).elim fun hcoeff hcoercive ↦ ?_
  obtain ⟨γ, hγ, hlow⟩ := hcoercive
  have hle : γ * ‖w‖ * ‖w‖ ≤ 0 := by
    have h1 := hlow w
    rw [energyFormH1L0_apply, hw] at h1
    exact h1
  have hnorm0 : ‖w‖ = 0 := by
    by_contra hne
    have hp : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hne)
    exact (mul_pos (mul_pos hγ hp) hp).not_ge hle
  exact norm_eq_zero.mp hnorm0

private def dirichletPoissonH1 {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (m + 1))))) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (m + 1))))) →L[ℝ]
      W1p0 volume Ω 2 :=
  (exists_isCoercive_laplacian_of_isBounded hΩ).choose_spec.formSolutionMap W1p0.valueL

private lemma dirichletPoissonH1_weak {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    (g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (m + 1))))))
    (v : W1p0 volume Ω 2) :
    energyFormH1 (fun _ ↦ 1) 0 0
      (dirichletPoissonH1 hΩ g : W1p volume Ω 2) (v : W1p volume Ω 2) =
    ∫ x in (Ω : Set _), g x * W1p.value (v : W1p volume Ω 2) x := by
  let hcoeff := (exists_isCoercive_laplacian_of_isBounded hΩ).choose
  let hcoercive := (exists_isCoercive_laplacian_of_isBounded hΩ).choose_spec
  have heq : dirichletPoissonH1 hΩ g = weakSolutionDirichlet hcoeff hcoercive g :=
    formSolutionMap_valueL_eq_weakSolutionDirichlet hcoeff hcoercive g
  rw [heq]
  exact (isWeakSolutionDirichlet_iff g _).mp
    (isWeakSolutionDirichlet_weakSolutionDirichlet hcoeff hcoercive g) v

private lemma exists_dirichletPoisson_wkp {m : ℕ} (hm : 2 ≤ m + 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    (k : ℕ) (f : Wkp volume Ω 2 k) :
    ∃ U : Wkp volume Ω 2 (k + 2),
      Wkp.firstOrder (k + 1) U = (dirichletPoissonH1 hΩ.isBounded (Wkp.value k f) :
        W1p volume Ω 2) := by
  let u := dirichletPoissonH1 hΩ.isBounded (Wkp.value k f)
  have hsol : IsDomainDivSol Ω true (Wkp.value k f)
      (fun _ ↦ Wkp.firstOrder k (0 : Wkp volume Ω 2 (k + 1))) (u : W1p volume Ω 2) := by
    rw [isDomainDivSol_iff]
    refine ⟨fun _ ↦ u.2, fun v hv ↦ ?_⟩
    have hweak := dirichletPoissonH1_weak hΩ.isBounded (Wkp.value k f) ⟨v, hv rfl⟩
    have hG0 : ∀ j : Fin (m + 1), ∫ x in (Ω : Set _),
        W1p.value (Wkp.firstOrder k (0 : Wkp volume Ω 2 (k + 1))) x *
          ⟪W1p.gradient v x, EuclideanSpace.basisFun (Fin (m + 1)) ℝ j⟫_ℝ = 0 := fun j ↦ by
      have h0 : W1p.value (Wkp.firstOrder k (0 : Wkp volume Ω 2 (k + 1))) = 0 := by
        rw [Wkp.value_firstOrder, ← Wkp.valueL_apply, map_zero]
      rw [h0]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero ℝ 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))))] with x hx
      change (0 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))))) x * _ = 0
      rw [hx, Pi.zero_apply, zero_mul]
    simp_rw [hG0, Finset.sum_const_zero, add_zero]
    rw [energyFormH1_one_zero_zero_eq_inner] at hweak
    have hint : energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p volume Ω 2) v =
        ∫ x in (Ω : Set _), ⟪W1p.gradient (u : W1p volume Ω 2) x, W1p.gradient v x⟫_ℝ :=
      energyFormH1_one_eq_integral_inner_gradient (u : W1p volume Ω 2) v
    rw [energyFormH1_one_zero_zero_eq_inner] at hint
    exact hint.symm.trans hweak
  exact exists_wkp_of_isDomainDivSol hm hΩ true k f 0 _ hsol

private def dirichletPoissonWkpLiftAux {m : ℕ} (hm : 2 ≤ m + 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin (m + 1))))) (k : ℕ)
    (f : Wkp volume Ω 2 k) : Wkp volume Ω 2 (k + 2) :=
  Classical.choose (exists_dirichletPoisson_wkp hm hΩ k f)

private lemma firstOrder_dirichletPoissonWkpLiftAux {m : ℕ} (hm : 2 ≤ m + 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin (m + 1))))) (k : ℕ)
    (f : Wkp volume Ω 2 k) :
    Wkp.firstOrder (k + 1) (dirichletPoissonWkpLiftAux hm hΩ k f) =
      (dirichletPoissonH1 hΩ.isBounded (Wkp.value k f) : W1p volume Ω 2) :=
  Classical.choose_spec (exists_dirichletPoisson_wkp hm hΩ k f)

private def dirichletPoissonWkpLiftLinear {m : ℕ} (hm : 2 ≤ m + 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin (m + 1))))) (k : ℕ) :
    Wkp volume Ω 2 k →ₗ[ℝ] Wkp volume Ω 2 (k + 2) :=
  let solL : Wkp volume Ω 2 k →L[ℝ] W1p0 volume Ω 2 :=
    (dirichletPoissonH1 hΩ.isBounded).comp (Wkp.valueL k)
  let hlift : ∀ f, Wkp.firstOrder (k + 1) (dirichletPoissonWkpLiftAux hm hΩ k f) =
      (solL f : W1p volume Ω 2) := fun f ↦ by
    simpa only [solL, ContinuousLinearMap.comp_apply, Wkp.valueL_apply] using
      firstOrder_dirichletPoissonWkpLiftAux hm hΩ k f
  have hinj : Function.Injective (Wkp.firstOrder (mu := volume) (Omega := Ω) (p := 2) (k + 1)) :=
    fun u v huv ↦ Wkp.ext (k + 2) (by
      rw [← Wkp.value_firstOrder (k + 1) u, ← Wkp.value_firstOrder (k + 1) v, huv])
  { toFun := dirichletPoissonWkpLiftAux hm hΩ k
    map_add' := fun f₁ f₂ ↦ hinj <| by
      have hL : Wkp.firstOrder (k + 1) (dirichletPoissonWkpLiftAux hm hΩ k (f₁ + f₂)) =
          (solL f₁ : W1p volume Ω 2) + (solL f₂ : W1p volume Ω 2) := by
        calc Wkp.firstOrder (k + 1) (dirichletPoissonWkpLiftAux hm hΩ k (f₁ + f₂))
            = (solL (f₁ + f₂) : W1p volume Ω 2) := hlift (f₁ + f₂)
          _ = ((solL f₁ + solL f₂ : W1p0 volume Ω 2) : W1p volume Ω 2) :=
              congrArg Subtype.val (ContinuousLinearMap.map_add solL f₁ f₂)
          _ = (solL f₁ : W1p volume Ω 2) + (solL f₂ : W1p volume Ω 2) :=
              Submodule.coe_add _ _
      have hR : Wkp.firstOrder (k + 1) (dirichletPoissonWkpLiftAux hm hΩ k f₁ +
            dirichletPoissonWkpLiftAux hm hΩ k f₂) =
          (solL f₁ : W1p volume Ω 2) + (solL f₂ : W1p volume Ω 2) := by
        have hadd := ContinuousLinearMap.map_add
          (Wkp.firstOrderL (mu := volume) (Omega := Ω) (p := 2) (k + 1))
          (dirichletPoissonWkpLiftAux hm hΩ k f₁)
          (dirichletPoissonWkpLiftAux hm hΩ k f₂)
        rw [Wkp.firstOrderL_apply, Wkp.firstOrderL_apply, Wkp.firstOrderL_apply] at hadd
        exact hadd.trans (congrArg₂ (· + ·) (hlift f₁) (hlift f₂))
      exact hL.trans hR.symm
    map_smul' := fun c f ↦ hinj <| by
      have hL : Wkp.firstOrder (k + 1) (dirichletPoissonWkpLiftAux hm hΩ k
            ((RingHom.id ℝ) c • f)) =
          c • (solL f : W1p volume Ω 2) := by
        calc Wkp.firstOrder (k + 1) (dirichletPoissonWkpLiftAux hm hΩ k ((RingHom.id ℝ) c • f))
            = (solL (c • f) : W1p volume Ω 2) := hlift (c • f)
          _ = ((c • solL f : W1p0 volume Ω 2) : W1p volume Ω 2) :=
              congrArg Subtype.val (ContinuousLinearMap.map_smul solL c f)
          _ = c • (solL f : W1p volume Ω 2) := Submodule.coe_smul _ _
      have hR : Wkp.firstOrder (k + 1) (c • dirichletPoissonWkpLiftAux hm hΩ k f) =
          c • (solL f : W1p volume Ω 2) := by
        have hsmul := ContinuousLinearMap.map_smul
          (Wkp.firstOrderL (mu := volume) (Omega := Ω) (p := 2) (k + 1)) c
          (dirichletPoissonWkpLiftAux hm hΩ k f)
        have h1 : Wkp.firstOrder (k + 1) (c • dirichletPoissonWkpLiftAux hm hΩ k f) =
            Wkp.firstOrderL (mu := volume) (Omega := Ω) (p := 2) (k + 1)
              (c • dirichletPoissonWkpLiftAux hm hΩ k f) :=
          (Wkp.firstOrderL_apply (k + 1) _).symm
        have h2 : c • Wkp.firstOrderL (mu := volume) (Omega := Ω) (p := 2) (k + 1)
              (dirichletPoissonWkpLiftAux hm hΩ k f) =
            c • Wkp.firstOrder (k + 1) (dirichletPoissonWkpLiftAux hm hΩ k f) :=
          congrArg (c • ·) (Wkp.firstOrderL_apply (k + 1) _)
        exact (h1.trans (hsmul.trans h2)).trans (congrArg (c • ·) (hlift f))
      exact hL.trans hR.symm }

private lemma dirichletPoissonWkpLiftLinear_apply {m : ℕ} (hm : 2 ≤ m + 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin (m + 1))))) (k : ℕ)
    (f : Wkp volume Ω 2 k) :
    dirichletPoissonWkpLiftLinear hm hΩ k f = dirichletPoissonWkpLiftAux hm hΩ k f :=
  rfl

private lemma dirichletPoissonWkpLift_closedGraph {m : ℕ} (hm : 2 ≤ m + 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin (m + 1))))) (k : ℕ) :
    ∀ (seq : ℕ → Wkp volume Ω 2 k) (x : Wkp volume Ω 2 k) (y : Wkp volume Ω 2 (k + 2)),
      Tendsto seq atTop (𝓝 x) →
      Tendsto (⇑(dirichletPoissonWkpLiftLinear hm hΩ k) ∘ seq) atTop (𝓝 y) →
      y = dirichletPoissonWkpLiftLinear hm hΩ k x := by
  let valSolL : Wkp volume Ω 2 k →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (m + 1))))) :=
    W1p0.valueL.comp ((dirichletPoissonH1 hΩ.isBounded).comp (Wkp.valueL k))
  have hval : ∀ f, Wkp.value (k + 2) (dirichletPoissonWkpLiftLinear hm hΩ k f) =
      valSolL f := fun f ↦ by
    rw [← Wkp.value_firstOrder (k + 1), dirichletPoissonWkpLiftLinear_apply,
      firstOrder_dirichletPoissonWkpLiftAux hm hΩ k f]
    simp only [valSolL, ContinuousLinearMap.comp_apply, W1p0.valueL_apply, Wkp.valueL_apply]
  intro seq x y hx hy
  apply Wkp.ext (k + 2)
  have h1 : Tendsto (fun i ↦ Wkp.value (k + 2)
        (dirichletPoissonWkpLiftLinear hm hΩ k (seq i))) atTop
      (𝓝 (Wkp.value (k + 2) y)) := by
    have ht :=
      ((Wkp.valueL (mu := volume) (Omega := Ω) (p := 2) (k + 2)).continuous.tendsto y).comp hy
    rw [Wkp.valueL_apply] at ht
    exact ht.congr fun i ↦ Wkp.valueL_apply (k + 2) (dirichletPoissonWkpLiftLinear hm hΩ k (seq i))
  have h2 : Tendsto (fun i ↦ valSolL (seq i)) atTop (𝓝 (valSolL x)) :=
    (valSolL.continuous.tendsto x).comp hx
  have h1' : (fun i ↦ Wkp.value (k + 2) (dirichletPoissonWkpLiftLinear hm hΩ k (seq i))) =
      fun i ↦ valSolL (seq i) := funext fun i ↦ hval (seq i)
  rw [h1'] at h1
  exact (tendsto_nhds_unique h1 h2).trans (hval x).symm

private def dirichletPoissonWkpLift {m : ℕ} (hm : 2 ≤ m + 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin (m + 1))))) (k : ℕ) :
    Wkp volume Ω 2 k →L[ℝ] Wkp volume Ω 2 (k + 2) :=
  ContinuousLinearMap.ofSeqClosedGraph (dirichletPoissonWkpLift_closedGraph hm hΩ k)

private lemma dirichletPoissonWkpLift_apply {m : ℕ} (hm : 2 ≤ m + 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    (k : ℕ) (f : Wkp volume Ω 2 k) :
    dirichletPoissonWkpLift hm hΩ k f = dirichletPoissonWkpLiftAux hm hΩ k f := by
  rw [dirichletPoissonWkpLift]
  exact (congrFun (ContinuousLinearMap.coeFn_ofSeqClosedGraph
    (dirichletPoissonWkpLift_closedGraph hm hΩ k)) f).trans
    (dirichletPoissonWkpLiftLinear_apply hm hΩ k f)

private lemma firstOrder_dirichletPoissonWkpLift {m : ℕ} (hm : 2 ≤ m + 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    (k : ℕ) (f : Wkp volume Ω 2 k) :
    Wkp.firstOrder (k + 1) (dirichletPoissonWkpLift hm hΩ k f) =
      (dirichletPoissonH1 hΩ.isBounded (Wkp.value k f) : W1p volume Ω 2) :=
  (congrArg (Wkp.firstOrder (k + 1)) (dirichletPoissonWkpLift_apply hm hΩ k f)).trans
    (firstOrder_dirichletPoissonWkpLiftAux hm hΩ k f)

/-- **Higher-order Dirichlet Poisson $W^{k,2} \to W^{k+2,2}$ solution operator** on any smooth
bounded domain $\Omega \subset \mathbb{R}^n$ ($n \ge 2$): there exists a continuous linear lift
$R : W^{k,2}(\Omega) \to_L W^{k+2,2}(\Omega)$ solving $-\Delta_w (R f) = f$ with $R f \in
H^1_0(\Omega)$ and satisfying the weak Dirichlet energy identity. -/
theorem exists_dirichletPoissonWkpLift {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))) (k : ℕ) :
    ∃ R : Wkp volume Ω 2 k →L[ℝ] Wkp volume Ω 2 (k + 2),
      ∀ f : Wkp volume Ω 2 k,
        Wkp.firstOrder (k + 1) (R f) ∈ w1p0Submodule volume Ω 2 ∧
        -weakLaplacianWkpL k (R f) = f ∧
        ∀ v : W1p0 volume Ω 2,
          energyFormH1 (fun _ ↦ 1) 0 0
            (Wkp.firstOrder (k + 1) (R f) : W1p volume Ω 2) (v : W1p volume Ω 2) =
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            Wkp.value k f x * W1p.value (v : W1p volume Ω 2) x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let R := dirichletPoissonWkpLift hn hΩ k
  refine ⟨R, fun f ↦ ?_⟩
  have hRf_fo : Wkp.firstOrder (k + 1) (R f) =
      (dirichletPoissonH1 hΩ.isBounded (Wkp.value k f) : W1p volume Ω 2) :=
    firstOrder_dirichletPoissonWkpLift hn hΩ k f
  have hRf_weak : ∀ v : W1p0 volume Ω 2,
      energyFormH1 (fun _ ↦ 1) 0 0
        (Wkp.firstOrder (k + 1) (R f) : W1p volume Ω 2) (v : W1p volume Ω 2) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))),
        Wkp.value k f x * W1p.value (v : W1p volume Ω 2) x := fun v ↦ by
    rw [hRf_fo]
    exact dirichletPoissonH1_weak hΩ.isBounded (Wkp.value k f) v
  refine ⟨hRf_fo ▸ (dirichletPoissonH1 hΩ.isBounded (Wkp.value k f)).2, ?_, hRf_weak⟩
  apply Wkp.ext k
  rw [← Wkp.valueL_apply, map_neg, Wkp.valueL_apply, value_weakLaplacianWkpL k (R f),
    neg_eq_iff_add_eq_zero]
  let u₂ := Wkp.lowerOrderIter (by omega : 2 ≤ k + 2) (R f)
  have hu₂_fo : Wkp.lowerOrder 1 u₂ = Wkp.firstOrder (k + 1) (R f) := by
    apply W1p.ext_value
    rw [Wkp.value_lowerOrder_one, Wkp.value_lowerOrderIter, Wkp.value_firstOrder]
  refine eq_zero_lp_of_forall_inner_value_eq_zero fun v ↦ ?_
  have hint : ⟪Wkp.value k f, W1p.value (v : W1p volume Ω 2)⟫_ℝ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))),
        Wkp.value k f x * W1p.value (v : W1p volume Ω 2) x := by
    rw [L2.inner_def]
    exact integral_congr_ae (.of_forall fun _ ↦ by
      dsimp only
      rw [RCLike.inner_apply, conj_trivial, mul_comm])
  rw [inner_add_left, inner_weakLaplacianL_value_eq_neg_inner_gradient u₂ v, hu₂_fo,
    ← energyFormH1_one_zero_zero_eq_inner, hRf_weak v, hint, neg_add_cancel]

/-- **Quantitative $H^2$ elliptic coercivity bound** on any smooth bounded domain
$\Omega \subset \mathbb{R}^n$ ($n \ge 2$): there exists $C \ge 0$ such that every
$f \in W^{2,2}(\Omega)$ with $f \in H^1_0(\Omega)$ satisfies
$\|f\|_{W^{2,2}(\Omega)} \le C \|\Delta_w f\|_{L^2(\Omega)}$. -/
theorem exists_norm_wkp_two_le_norm_weakLaplacian {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ f : Wkp volume Ω 2 2,
        Wkp.lowerOrder 1 f ∈ w1p0Submodule volume Ω 2 →
        ‖f‖ ≤ C * ‖Wkp.weakLaplacianL f‖ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨R, hR⟩ := exists_dirichletPoissonWkpLift hn hΩ 0
  refine (exists_isCoercive_laplacian_of_isBounded hΩ.isBounded).elim fun hcoeff_one _ ↦ ?_
  refine ⟨‖R‖, norm_nonneg R, fun f hf ↦ ?_⟩
  let u : Wkp volume Ω 2 2 := R (-Wkp.weakLaplacianL f)
  obtain ⟨hu_dir, -, hu_weak⟩ := hR (-Wkp.weakLaplacianL f)
  let u₁ : W1p0 volume Ω 2 := ⟨Wkp.firstOrder 1 u, hu_dir⟩
  let f₁ : W1p0 volume Ω 2 := ⟨Wkp.lowerOrder 1 f, hf⟩
  have hdiff_en : energyFormH1 (fun _ ↦ 1) 0 0
      ((u₁ - f₁ : W1p0 volume Ω 2) : W1p volume Ω 2)
      ((u₁ - f₁ : W1p0 volume Ω 2) : W1p volume Ω 2) = 0 := by
    let w : W1p0 volume Ω 2 := u₁ - f₁
    have hw_val : (w : W1p volume Ω 2) = (u₁ : W1p volume Ω 2) - (f₁ : W1p volume Ω 2) := rfl
    have h1 := hu_weak w
    have h2 : ⟪Wkp.weakLaplacianL f, W1p.value (w : W1p volume Ω 2)⟫_ℝ =
        -energyFormH1 (fun _ ↦ 1) 0 0 (f₁ : W1p volume Ω 2) (w : W1p volume Ω 2) := by
      have h := inner_weakLaplacianL_value_eq_neg_inner_gradient f w
      have hgr : W1p.gradient (f₁ : W1p volume Ω 2) = W1p.gradient (Wkp.lowerOrder 1 f) := rfl
      rw [energyFormH1_one_zero_zero_eq_inner, hgr]
      exact h
    have h1' : energyFormH1 (fun _ ↦ 1) 0 0 (u₁ : W1p volume Ω 2) (w : W1p volume Ω 2) =
        -⟪Wkp.weakLaplacianL f, W1p.value (w : W1p volume Ω 2)⟫_ℝ := by
      refine h1.trans ?_
      rw [Wkp.value_zero, ← inner_neg_left, L2.inner_def]
      exact integral_congr_ae (.of_forall fun _ ↦ by
        dsimp only
        rw [RCLike.inner_apply, conj_trivial, mul_comm])
    rw [hw_val, energyFormH1_sub_left hcoeff_one]
    change energyFormH1 (fun _ ↦ 1) 0 0 (u₁ : W1p volume Ω 2) (w : W1p volume Ω 2) -
      energyFormH1 (fun _ ↦ 1) 0 0 (f₁ : W1p volume Ω 2) (w : W1p volume Ω 2) = 0
    linarith
  have hw0 : u₁ - f₁ = 0 := eq_zero_w1p0_of_energyFormH1_zero hΩ.isBounded hdiff_en
  have huf : u = f := by
    apply Wkp.ext 2
    rw [← Wkp.value_firstOrder 1 u, ← Wkp.value_lowerOrder_one f]
    exact congrArg (fun z : W1p0 volume Ω 2 ↦ W1p.value (z : W1p volume Ω 2)) (sub_eq_zero.mp hw0)
  calc ‖f‖ = ‖u‖ := by rw [huf]
    _ = ‖R (-Wkp.weakLaplacianL f)‖ := rfl
    _ ≤ ‖R‖ * ‖-Wkp.weakLaplacianL f‖ := R.le_opNorm _
    _ = ‖R‖ * ‖Wkp.weakLaplacianL f‖ := by rw [norm_neg]

/-- **Quantitative $H^4$ Navier elliptic coercivity bound** on any smooth bounded domain
$\Omega \subset \mathbb{R}^n$ ($n \ge 2$): there exists $C \ge 0$ such that every
$f \in W^{4,2}(\Omega)$ satisfying Navier boundary conditions $f, \Delta_w f \in H^1_0(\Omega)$
obeys $\|f\|_{W^{4,2}(\Omega)} \le C \|\Delta_w^2 f\|_{L^2(\Omega)}$. -/
theorem exists_norm_wkp_four_le_norm_bilaplacian {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ f : Wkp volume Ω 2 4,
        Wkp.firstOrder 3 f ∈ w1p0Submodule volume Ω 2 →
        Wkp.lowerOrder 1 (weakLaplacianWkpL 2 f) ∈ w1p0Submodule volume Ω 2 →
        ‖f‖ ≤ C * ‖Wkp.weakLaplacianL (weakLaplacianWkpL 2 f)‖ := by
  obtain ⟨C₂, hC₂, hH2⟩ := exists_norm_wkp_two_le_norm_weakLaplacian hn hΩ
  obtain ⟨R₂, hR₂⟩ := exists_dirichletPoissonWkpLift hn hΩ 2
  refine ⟨‖R₂‖ * C₂, mul_nonneg (norm_nonneg R₂) hC₂, fun f hf1 hf2 ↦ ?_⟩
  let g : Wkp volume Ω 2 2 := weakLaplacianWkpL 2 f
  let u : Wkp volume Ω 2 4 := R₂ (-g)
  obtain ⟨hu_dir, hu_lap, -⟩ := hR₂ (-g)
  have hu_lap' : weakLaplacianWkpL 2 u = g := by
    simpa only [u, neg_neg] using congrArg Neg.neg hu_lap
  let u₂ : Wkp volume Ω 2 2 := Wkp.lowerOrderIter (by omega : 2 ≤ 4) u
  let f₂ : Wkp volume Ω 2 2 := Wkp.lowerOrderIter (by omega : 2 ≤ 4) f
  have huf2_dir : Wkp.lowerOrder 1 (u₂ - f₂) ∈ w1p0Submodule volume Ω 2 := by
    rw [← Wkp.lowerOrderL_apply, map_sub, Wkp.lowerOrderL_apply, Wkp.lowerOrderL_apply,
      lowerOrder_one_lowerOrderIter_two_four u, lowerOrder_one_lowerOrderIter_two_four f]
    exact (w1p0Submodule volume Ω 2).sub_mem hu_dir hf1
  have huf2_lap : Wkp.weakLaplacianL (u₂ - f₂) = 0 := by
    rw [map_sub, ← value_weakLaplacianWkpL 2 u, ← value_weakLaplacianWkpL 2 f,
      hu_lap', sub_self]
  have huf2_zero : u₂ - f₂ = 0 := by
    have hle := hH2 (u₂ - f₂) huf2_dir
    rw [huf2_lap, norm_zero, mul_zero] at hle
    exact norm_le_zero_iff.mp hle
  have huf : u = f := by
    apply Wkp.ext 4
    rw [← Wkp.value_lowerOrderIter (by omega : 2 ≤ 4) u,
      ← Wkp.value_lowerOrderIter (by omega : 2 ≤ 4) f]
    exact congrArg (Wkp.value 2) (sub_eq_zero.mp huf2_zero)
  have hg_bound : ‖g‖ ≤ C₂ * ‖Wkp.weakLaplacianL g‖ := hH2 g hf2
  calc ‖f‖ = ‖u‖ := by rw [huf]
    _ = ‖R₂ (-g)‖ := rfl
    _ ≤ ‖R₂‖ * ‖-g‖ := R₂.le_opNorm _
    _ = ‖R₂‖ * ‖g‖ := by rw [norm_neg]
    _ ≤ ‖R₂‖ * (C₂ * ‖Wkp.weakLaplacianL g‖) :=
        mul_le_mul_of_nonneg_left hg_bound (norm_nonneg R₂)
    _ = (‖R₂‖ * C₂) * ‖Wkp.weakLaplacianL (weakLaplacianWkpL 2 f)‖ := by ring

/-- **Sobolev embedding into $C_0(\mathbb{R}^n)$ with supremum bound on smooth bounded domains**
for $n < 2m$: combining the global Seeley extension with `Wkp.toZeroAtInfty` produces a continuous
linear operator $T : W^{m,2}(\Omega) \to_L C_0(\mathbb{R}^n)$ extending every $u \in
W^{m,2}(\Omega)$ almost everywhere on $\Omega$ with $|(T u)(x)| \le C \|u\|_{W^{m,2}(\Omega)}$
for all $x \in \mathbb{R}^n$. -/
theorem exists_zeroAtInfty_sup_bound_wkp {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {m : ℕ} (hm : n < 2 * m) :
    ∃ (T : Wkp volume Ω 2 m →L[ℝ] C₀(EuclideanSpace ℝ (Fin n), ℝ)) (C : ℝ),
      0 ≤ C ∧
      ∀ u : Wkp volume Ω 2 m,
        (Wkp.value m u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] T u ∧
        ∀ x : EuclideanSpace ℝ (Fin n), |T u x| ≤ C * ‖u‖ := by
  obtain ⟨E, hres, _⟩ := exists_smoothDomainSeeleyExtension hn hΩ
  have hm' : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) < 2 * m := by
    simpa [finrank_euclideanSpace_fin] using hm
  let T : Wkp volume Ω 2 m →L[ℝ] C₀(EuclideanSpace ℝ (Fin n), ℝ) :=
    (Wkp.toZeroAtInfty hm').comp (E m)
  refine ⟨T, ‖T‖, norm_nonneg T, fun u ↦ ⟨?_, fun x ↦ ?_⟩⟩
  · have h1 := Wkp.value_restrictL_ae (le_top : Ω ≤ ⊤) m (E m u)
    rw [hres m u] at h1
    have h2 : (Wkp.value m (E m u) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
        T u :=
      ae_restrict_of_ae (Wkp.value_ae_eq_toZeroAtInfty hm' (E m u))
    exact h1.trans h2
  · calc |T u x| = ‖(T u).toBCF x‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖(T u).toBCF‖ := BoundedContinuousFunction.norm_coe_le_norm (T u).toBCF x
      _ = ‖T u‖ := ZeroAtInftyContinuousMap.norm_toBCF_eq_norm
      _ ≤ ‖T‖ * ‖u‖ := T.le_opNorm u

/-- **Navier–biharmonic $H^4 \hookrightarrow C_0$ supremum estimate** on any smooth bounded domain
$\Omega \subset \mathbb{R}^n$ with $2 \le n \le 7$: there exist a continuous linear representative
map $T : W^{4,2}(\Omega) \to_L C_0(\mathbb{R}^n)$ and a constant $C_s \ge 0$ such that every
$u \in W^{4,2}(\Omega)$ with Navier boundary conditions $u, \Delta_w u \in H^1_0(\Omega)$
satisfies $|(T u)(x)| \le C_s \|\Delta_w^2 u\|_{L^2(\Omega)}$ for all $x \in \mathbb{R}^n$. -/
theorem exists_zeroAtInfty_sup_bound_bilaplacian {n : ℕ} (hn : 2 ≤ n) (hn7 : n ≤ 7)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ (T : Wkp volume Ω 2 4 →L[ℝ] C₀(EuclideanSpace ℝ (Fin n), ℝ)) (C : ℝ),
      0 ≤ C ∧
      ∀ u : Wkp volume Ω 2 4,
        (Wkp.value 4 u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] T u ∧
        (Wkp.firstOrder 3 u ∈ w1p0Submodule volume Ω 2 →
         Wkp.lowerOrder 1 (weakLaplacianWkpL 2 u) ∈ w1p0Submodule volume Ω 2 →
         ∀ x : EuclideanSpace ℝ (Fin n),
           |T u x| ≤ C * ‖Wkp.weakLaplacianL (weakLaplacianWkpL 2 u)‖) := by
  obtain ⟨T, C₁, hC₁, hT⟩ := exists_zeroAtInfty_sup_bound_wkp hn hΩ (m := 4) (by omega)
  obtain ⟨C₂, hC₂, hH4⟩ := exists_norm_wkp_four_le_norm_bilaplacian hn hΩ
  refine ⟨T, C₁ * C₂, mul_nonneg hC₁ hC₂, fun u ↦ ⟨(hT u).1, fun hu1 hu2 x ↦ ?_⟩⟩
  calc |T u x| ≤ C₁ * ‖u‖ := (hT u).2 x
    _ ≤ C₁ * (C₂ * ‖Wkp.weakLaplacianL (weakLaplacianWkpL 2 u)‖) :=
        mul_le_mul_of_nonneg_left (hH4 u hu1 hu2) hC₁
    _ = (C₁ * C₂) * ‖Wkp.weakLaplacianL (weakLaplacianWkpL 2 u)‖ := by ring

end DirichletPoissonLiftAndBounds

/-! ### 5. Positive and negative witnesses on the unit square `(0, 1)²` -/

section UnitSquareWitnesses

private lemma w1p0_ne_zero_of_value_norm_pos {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {w : W1p0 mu Omega p} (hw : 0 < ‖W1p.value (w : W1p mu Omega p)‖) : w ≠ 0 := by
  intro h0
  have hv : W1p.value (w : W1p mu Omega p) = 0 := by
    rw [← W1p0.valueL_apply, h0, map_zero]
  rw [hv, norm_zero] at hw
  exact lt_irrefl 0 hw

private lemma boxSineMode_one_val_pos {ι : Type*} [Fintype ι]
    {a b : ι → ℝ} (hab : ∀ i, a i < b i)
    {w : W1p0 volume (openBox a b) 2}
    (hw_ae : (W1p.value (w : W1p volume (openBox a b) 2) : EuclideanSpace ℝ ι → ℝ)
        =ᵐ[volume.restrict (openBox a b : Set (EuclideanSpace ℝ ι))]
      boxSineMode a b (fun _ ↦ 1)) :
    0 < ‖W1p.value (w : W1p volume (openBox a b) 2)‖ := by
  classical
  have hval_sq : ‖W1p.value (w : W1p volume (openBox a b) 2)‖ ^ 2 =
      ∏ i : ι, (b i - a i) / 2 := by
    rw [← W1p.integral_value_sq_eq_norm_value_sq,
      integral_congr_ae (hw_ae.mono fun x hx ↦ by rw [hx]),
      setIntegral_sq_boxSineMode hab (fun _ ↦ one_pos)]
  have hprod : 0 < ∏ i : ι, (b i - a i) / 2 :=
    Finset.prod_pos fun i _ ↦ half_pos (sub_pos.mpr (hab i))
  nlinarith [norm_nonneg (W1p.value (w : W1p volume (openBox a b) 2))]

private lemma boxSineMode_one_grad_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b : ι → ℝ}
    {w : W1p0 volume (openBox a b) 2}
    (hw_en : ∀ v : W1p0 volume (openBox a b) 2,
      energyFormH1 (fun _ ↦ 1) 0 0 (w : W1p volume (openBox a b) 2)
        (v : W1p volume (openBox a b) 2) =
      (∑ i : ι, (((1 : ℕ) : ℝ) * π / (b i - a i)) ^ 2) *
        ⟪W1p.value (w : W1p volume (openBox a b) 2),
          W1p.value (v : W1p volume (openBox a b) 2)⟫_ℝ) :
    boxSteklovConst a b * ‖W1p.value (w : W1p volume (openBox a b) 2)‖ ^ 2 =
      ‖W1p.gradient (w : W1p volume (openBox a b) 2)‖ ^ 2 := by
  have hen := hw_en w
  rw [energyFormH1_one_zero_zero_eq_inner, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq] at hen
  have hsum : (∑ i : ι, (((1 : ℕ) : ℝ) * π / (b i - a i)) ^ 2) = boxSteklovConst a b := by
    simp only [Nat.cast_one, one_mul, boxSteklovConst_def]
  rw [hsum] at hen
  exact hen.symm

private lemma exists_openBox_zero_one_boxSteklov_witness :
    ∃ w : W1p0 volume (openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1)) 2,
      boxSteklovConst (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1) = 2 * π ^ 2 ∧
      0 < boxSteklovConst (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1) ∧
      w ≠ 0 ∧
      0 < ‖W1p.value (w : W1p volume (openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1)) 2)‖ ∧
      0 < ‖W1p.gradient (w : W1p volume (openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1)) 2)‖ ∧
      boxSteklovConst (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1) *
        ‖W1p.value (w : W1p volume (openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1)) 2)‖ ^ 2 =
        ‖W1p.gradient (w : W1p volume (openBox (fun _ : Fin 2 ↦ (0 : ℝ))
          (fun _ ↦ 1)) 2)‖ ^ 2 := by
  let a : Fin 2 → ℝ := fun _ ↦ 0
  let b : Fin 2 → ℝ := fun _ ↦ 1
  have hmode :
      ∃ w : W1p0 volume (openBox a b) 2,
        W1p.value (w : W1p volume (openBox a b) 2)
          =ᵐ[volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin 2)))]
            boxSineMode a b (fun _ ↦ 1) ∧
        ∀ v : W1p0 volume (openBox a b) 2,
          energyFormH1 (fun _ ↦ 1) 0 0 (w : W1p volume (openBox a b) 2)
              (v : W1p volume (openBox a b) 2) =
            (∑ i : Fin 2, (((1 : ℕ) : ℝ) * π / (b i - a i)) ^ 2) *
              ⟪W1p.value (w : W1p volume (openBox a b) 2),
                W1p.value (v : W1p volume (openBox a b) 2)⟫_ℝ :=
    exists_value_ae_eq_boxSineMode_and_energyFormH1_eq (mu := volume)
      (a := a) (b := b) (fun _ ↦ zero_lt_one) (fun _ ↦ 1)
  obtain ⟨w, hw_ae, hw_en⟩ := hmode
  have hval_pos : 0 < ‖W1p.value (w : W1p volume
      (openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1)) 2)‖ :=
    boxSineMode_one_val_pos (fun _ ↦ zero_lt_one) hw_ae
  have hgrad_sq := boxSineMode_one_grad_sq hw_en
  have hc_pos : 0 < boxSteklovConst (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1) :=
    boxSteklovConst_unitSquare ▸ by positivity
  have hgrad_pos : 0 < ‖W1p.gradient (w : W1p volume
      (openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1)) 2)‖ := by
    have hmul : 0 < ‖W1p.gradient (w : W1p volume
        (openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1)) 2)‖ ^ 2 := by
      rw [← hgrad_sq]
      exact mul_pos hc_pos (sq_pos_of_pos hval_pos)
    nlinarith [norm_nonneg (W1p.gradient (w : W1p volume
      (openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1)) 2))]
  exact ⟨w, boxSteklovConst_unitSquare, hc_pos, w1p0_ne_zero_of_value_norm_pos hval_pos,
    hval_pos, hgrad_pos, hgrad_sq⟩

/-- **Positive Steklov witness on `(0, 1)²`**: the fundamental product sine mode yields a nonzero
element $w \in H^1_0((0, 1)^2)$ with positive value and gradient norms and
`boxSteklovConst 0 1 = 2 * π² > 0` attaining exact equality in the box Steklov inequality. -/
theorem exists_unitSquare_boxSteklov_witness :
    ∃ w : W1p0 volume unitSquareDomain 2,
      boxSteklovConst (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1) = 2 * π ^ 2 ∧
      0 < boxSteklovConst (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1) ∧
      w ≠ 0 ∧
      0 < ‖W1p.value (w : W1p volume unitSquareDomain 2)‖ ∧
      0 < ‖W1p.gradient (w : W1p volume unitSquareDomain 2)‖ ∧
      boxSteklovConst (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1) *
        ‖W1p.value (w : W1p volume unitSquareDomain 2)‖ ^ 2 =
        ‖W1p.gradient (w : W1p volume unitSquareDomain 2)‖ ^ 2 := by
  rw [unitSquareDomain_def]
  exact exists_openBox_zero_one_boxSteklov_witness

private lemma exists_openBox_zero_one_const_not_mem_w1p0 :
    ∃ u : W1p volume (openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1)) 2,
      ‖W1p.gradient u‖ = 0 ∧
      0 < ‖W1p.value u‖ ∧
      ‖W1p.gradient u‖ ^ 2 <
        boxSteklovConst (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1) * ‖W1p.value u‖ ^ 2 ∧
      u ∉ w1p0Submodule volume (openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1)) 2 := by
  let B := openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1)
  have hlt : volume (B : Set (EuclideanSpace ℝ (Fin 2))) < ⊤ :=
    (isBounded_openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1)).measure_lt_top
  have : IsFiniteMeasure (volume.restrict (B : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict.mpr hlt.ne
  let u : W1p volume B 2 := W1p.const 1
  have hgrad : ‖W1p.gradient u‖ = 0 := by simp [u]
  have hne : (B : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
    (nonempty_openBox_iff (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1)).2 fun _ ↦ zero_lt_one
  have hmeas_pos : 0 < (volume.restrict (B : Set (EuclideanSpace ℝ (Fin 2)))).real Set.univ :=
    ENNReal.toReal_pos
      (by simpa using (B.isOpen.measure_pos volume hne).ne')
      (by simpa using hlt.ne)
  have hval_sq : ‖W1p.value u‖ ^ 2 =
      (volume.restrict (B : Set (EuclideanSpace ℝ (Fin 2)))).real Set.univ := by
    rw [← W1p.integral_value_sq_eq_norm_value_sq]
    have hc : ∫ x in (B : Set (EuclideanSpace ℝ (Fin 2))), W1p.value u x ^ 2 =
        ∫ _ in (B : Set (EuclideanSpace ℝ (Fin 2))), (1 : ℝ) := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_const 2 (volume.restrict
        (B : Set (EuclideanSpace ℝ (Fin 2)))) (1 : ℝ)] with x hx
      rw [W1p.value_const]
      rw [hx, Function.const_apply, one_pow]
    rw [hc, setIntegral_const, smul_eq_mul, mul_one]
    simp [Measure.real]
  have hval_pos : 0 < ‖W1p.value u‖ := by
    nlinarith [norm_nonneg (W1p.value u)]
  have hstrict : ‖W1p.gradient u‖ ^ 2 <
      boxSteklovConst (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1) * ‖W1p.value u‖ ^ 2 := by
    rw [hgrad, zero_pow two_ne_zero, boxSteklovConst_unitSquare]
    exact mul_pos (by positivity) (sq_pos_of_pos hval_pos)
  refine ⟨u, hgrad, hval_pos, hstrict, fun hu ↦ ?_⟩
  have hle := boxSteklovConst_mul_norm_value_sq_le (n := 2) zero_lt_two
    (l₀ := fun _ ↦ 0) (l₁ := fun _ ↦ 1) (fun _ ↦ zero_lt_one) (le_refl B) ⟨u, hu⟩
  exact hstrict.not_ge hle

/-- **Negative witness on `(0, 1)²`**: the constant Sobolev function $1 \in W^{1,2}((0, 1)^2)$ has
zero gradient and strictly positive $L^2$ norm, violates the box Steklov inequality, and therefore
does not lie in $H^1_0((0, 1)^2)$ (demonstrating sharpness of the zero-Dirichlet hypothesis). -/
theorem exists_unitSquare_const_not_mem_w1p0 :
    ∃ u : W1p volume unitSquareDomain 2,
      ‖W1p.gradient u‖ = 0 ∧
      0 < ‖W1p.value u‖ ∧
      ‖W1p.gradient u‖ ^ 2 <
        boxSteklovConst (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1) * ‖W1p.value u‖ ^ 2 ∧
      u ∉ w1p0Submodule volume unitSquareDomain 2 := by
  rw [unitSquareDomain_def]
  exact exists_openBox_zero_one_const_not_mem_w1p0

end UnitSquareWitnesses

end PDE

end
