module

public import PaperLib.Analysis.FractionalCalculus.DirichletLyapunov

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Regularized Diethelm–Caputo Derivatives and Volterra Equivalence

Develops the regularized Diethelm–Caputo fractional derivative of order $m \in (0, 1]$ on Banach
spaces over $\mathbb{R}$ (`MeasureTheory.caputoRegularizedDeriv` and
`MeasureTheory.HasCaputoDerivAt`), its coincidence with the classical Caputo derivative on $C^1$
functions and fractional power rules, the Volterra inversion helper on $[a, b]$, and the Caputo
initial value problem solution predicates (`ODE.IsCaputoIVPSolOn`, `ODE.IsCaputoIVPSolIci`)
together with Diethelm's bidirectional Volterra integral equivalence.

## Main declarations

- `PaperLib.MeasureTheory.caputoRegularizedDeriv`, `PaperLib.MeasureTheory.HasCaputoDerivAt`,
  `PaperLib.ContinuousLinearMap.comp_hasCaputoDerivAt`: regularized Diethelm–Caputo derivative,
  pointwise differentiability predicate, linearity, locality, and continuous-linear-map commutation.
- `PaperLib.MeasureTheory.hasCaputoDerivAt_of_continuousOn_integrableOn_deriv`,
  `PaperLib.MeasureTheory.hasCaputoDerivAt_caputoDerivExact_of_contDiffOn`,
  `PaperLib.MeasureTheory.caputoRegularizedDeriv_eq_caputoDeriv`,
  `PaperLib.MeasureTheory.caputoRegularizedDeriv_eq_caputoDerivExact`,
  `PaperLib.MeasureTheory.hasCaputoDerivAt_sub_rpow`,
  `PaperLib.MeasureTheory.caputoRegularizedDeriv_sub_rpow`:
  Fubini characterization for $L^1$-derivative trajectories, coincidence on $C^1([a, b])$, and
  fractional power rules.
- `PaperLib.MeasureTheory.eq_add_riemannLiouvilleIntegral_of_hasCaputoDerivAt`: Volterra inversion
  helper for regularized Caputo derivatives on $[a, b]$.
- `PaperLib.ODE.IsCaputoIVPSolOn`, `PaperLib.ODE.IsCaputoIVPSolIci`,
  `PaperLib.ODE.isCaputoIVPSolIci_iff_forall_isCaputoIVPSolOn`,
  `PaperLib.ODE.isCaputoIVPSolOn_iff_volterra`, `PaperLib.ODE.isCaputoIVPSolIci_iff_volterra`:
  Caputo IVP solution predicates on $[t_0, T]$ and $[t_0, \infty)$ and Diethelm's bidirectional
  Volterra equivalence.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Real Topology

namespace PaperLib.MeasureTheory

/-! ### Regularized Diethelm–Caputo Derivative and Pointwise Differentiability Predicate -/

section RegularizedDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Regularized Diethelm–Caputo fractional derivative of order $m \in \mathbb{R}$ anchored at
$a \in \mathbb{R}$: equal to $f'(t)$ at $m = 1$ and to $(D_{a^+}^m (f - f(a)))(t)$ for $m \neq 1$,
so that it requires no differentiability of $f$ at the anchor $a$. -/
@[expose] noncomputable def caputoRegularizedDeriv (m a : ℝ) (f : ℝ → E) (t : ℝ) : E :=
  if m = 1 then deriv f t else riemannLiouvilleDeriv m a (fun s ↦ f s - f a) t

/-- Definitional unfolding of `PaperLib.MeasureTheory.caputoRegularizedDeriv`. -/
lemma caputoRegularizedDeriv_def (m a : ℝ) (f : ℝ → E) (t : ℝ) :
    caputoRegularizedDeriv m a f t =
      if m = 1 then deriv f t else riemannLiouvilleDeriv m a (fun s ↦ f s - f a) t := rfl

@[simp, grind =] theorem caputoRegularizedDeriv_one (a : ℝ) (f : ℝ → E) (t : ℝ) :
    caputoRegularizedDeriv 1 a f t = deriv f t := by simp [caputoRegularizedDeriv_def]

/-- For $m \neq 1$, `caputoRegularizedDeriv m a f t` unfolds to
`riemannLiouvilleDeriv m a (fun s ↦ f s - f a) t`. -/
theorem caputoRegularizedDeriv_of_ne_one {m : ℝ} (hm : m ≠ 1) (a : ℝ) (f : ℝ → E) (t : ℝ) :
    caputoRegularizedDeriv m a f t = riemannLiouvilleDeriv m a (fun s ↦ f s - f a) t := by
  simp [caputoRegularizedDeriv_def, hm]

@[simp] theorem caputoRegularizedDeriv_const (m a : ℝ) (c : E) (t : ℝ) :
    caputoRegularizedDeriv m a (fun _ ↦ c) t = 0 := by
  rw [caputoRegularizedDeriv_def]; split_ifs
  · exact deriv_const t c
  · rw [riemannLiouvilleDeriv_def, show (fun _ : ℝ ↦ c - c) = (0 : ℝ → E) by ext; exact sub_self c,
      show riemannLiouvilleIntegral (1 - m) a (0 : ℝ → E) = fun _ ↦ 0 from
        funext (riemannLiouvilleIntegral_zero (1 - m) a), deriv_const]

@[simp, grind =] theorem caputoRegularizedDeriv_zero (m a t : ℝ) :
    caputoRegularizedDeriv m a (0 : ℝ → E) t = 0 := caputoRegularizedDeriv_const m a 0 t

@[simp, grind =] theorem caputoRegularizedDeriv_neg (m a : ℝ) (f : ℝ → E) (t : ℝ) :
    caputoRegularizedDeriv m a (-f) t = -caputoRegularizedDeriv m a f t := by
  rw [caputoRegularizedDeriv_def, caputoRegularizedDeriv_def]; split_ifs
  · exact deriv.neg
  · have hneg : (fun s : ℝ ↦ (-f) s - (-f) a) = -(fun s ↦ f s - f a) := by
      ext; simp only [Pi.neg_apply]; abel
    rw [riemannLiouvilleDeriv_def, riemannLiouvilleDeriv_def, hneg,
      show riemannLiouvilleIntegral (1 - m) a (-(fun s ↦ f s - f a)) =
        -riemannLiouvilleIntegral (1 - m) a (fun s ↦ f s - f a) from
        funext (riemannLiouvilleIntegral_neg (1 - m) a _), deriv.neg]

private lemma deriv_const_smul_all (c : ℝ) (g : ℝ → E) (t : ℝ) :
    deriv (c • g) t = c • deriv g t := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [zero_smul]
  · by_cases hd : DifferentiableAt ℝ g t
    · exact deriv_const_smul c hd
    · have hnd : ¬ DifferentiableAt ℝ (c • g) t := fun h ↦
        hd (by simpa [inv_smul_smul₀ hc] using h.const_smul (c⁻¹ : ℝ))
      rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnd, smul_zero]

@[simp, grind =] theorem caputoRegularizedDeriv_const_smul
    (m a : ℝ) (c : ℝ) (f : ℝ → E) (t : ℝ) :
    caputoRegularizedDeriv m a (c • f) t = c • caputoRegularizedDeriv m a f t := by
  rw [caputoRegularizedDeriv_def, caputoRegularizedDeriv_def]; split_ifs
  · exact deriv_const_smul_all c f t
  · rw [riemannLiouvilleDeriv_def, riemannLiouvilleDeriv_def,
      show (fun s : ℝ ↦ (c • f) s - (c • f) a) = c • fun s ↦ f s - f a by ext; simp [smul_sub],
      show riemannLiouvilleIntegral (1 - m) a (c • fun s ↦ f s - f a) =
        c • riemannLiouvilleIntegral (1 - m) a (fun s ↦ f s - f a) from
        funext (riemannLiouvilleIntegral_const_smul (1 - m) a c _), deriv_const_smul_all]

/-- Pointwise regularized Diethelm–Caputo differentiability predicate at $t \in \mathbb{R}$:
`HasDerivAt f f' t` when $m = 1$, and
`HasDerivAt (riemannLiouvilleIntegral (1 - m) a (fun s ↦ f s - f a)) f' t` when $m \neq 1$. -/
@[expose] def HasCaputoDerivAt (m a : ℝ) (f : ℝ → E) (f' : E) (t : ℝ) : Prop :=
  if m = 1 then HasDerivAt f f' t
  else HasDerivAt (riemannLiouvilleIntegral (1 - m) a (fun s ↦ f s - f a)) f' t

/-- Definitional unfolding of `PaperLib.MeasureTheory.HasCaputoDerivAt`. -/
lemma hasCaputoDerivAt_def (m a : ℝ) (f : ℝ → E) (f' : E) (t : ℝ) :
    HasCaputoDerivAt m a f f' t =
      if m = 1 then HasDerivAt f f' t
      else HasDerivAt (riemannLiouvilleIntegral (1 - m) a (fun s ↦ f s - f a)) f' t := rfl

@[simp, grind =] theorem hasCaputoDerivAt_one_iff {a : ℝ} {f : ℝ → E} {f' : E} {t : ℝ} :
    HasCaputoDerivAt 1 a f f' t ↔ HasDerivAt f f' t := by simp [hasCaputoDerivAt_def]

/-- For $m \neq 1$, `HasCaputoDerivAt m a f f' t` is equivalent to
`HasDerivAt (riemannLiouvilleIntegral (1 - m) a (fun s ↦ f s - f a)) f' t`. -/
theorem hasCaputoDerivAt_of_ne_one_iff {m a : ℝ} (hm : m ≠ 1) {f : ℝ → E} {f' : E} {t : ℝ} :
    HasCaputoDerivAt m a f f' t ↔
      HasDerivAt (riemannLiouvilleIntegral (1 - m) a (fun s ↦ f s - f a)) f' t := by
  simp [hasCaputoDerivAt_def, hm]

/-- `HasCaputoDerivAt m a f f' t` determines `caputoRegularizedDeriv m a f t = f'`. -/
theorem HasCaputoDerivAt.caputoRegularizedDeriv {m a : ℝ} {f : ℝ → E} {f' : E} {t : ℝ}
    (h : HasCaputoDerivAt m a f f' t) : caputoRegularizedDeriv m a f t = f' := by
  by_cases hm : m = 1
  · subst hm; rw [caputoRegularizedDeriv_one]; exact (hasCaputoDerivAt_one_iff.mp h).deriv
  · rw [caputoRegularizedDeriv_of_ne_one hm, riemannLiouvilleDeriv_def]
    exact ((hasCaputoDerivAt_of_ne_one_iff hm).mp h).deriv

/-- Pointwise uniqueness of the regularized Caputo derivative. -/
theorem HasCaputoDerivAt.unique {m a : ℝ} {f : ℝ → E} {f₁' f₂' : E} {t : ℝ}
    (h₁ : HasCaputoDerivAt m a f f₁' t) (h₂ : HasCaputoDerivAt m a f f₂' t) : f₁' = f₂' :=
  h₁.caputoRegularizedDeriv.symm.trans h₂.caputoRegularizedDeriv

/-- Every constant function has regularized Caputo derivative `0` everywhere. -/
theorem hasCaputoDerivAt_const (m a : ℝ) (c : E) (t : ℝ) :
    HasCaputoDerivAt m a (fun _ ↦ c) 0 t := by
  by_cases hm : m = 1
  · subst hm; exact hasCaputoDerivAt_one_iff.mpr (hasDerivAt_const t c)
  · rw [hasCaputoDerivAt_of_ne_one_iff hm,
      show (fun _ : ℝ ↦ c - c) = (0 : ℝ → E) by ext; exact sub_self c,
      show riemannLiouvilleIntegral (1 - m) a (0 : ℝ → E) = fun _ ↦ 0 from
        funext (riemannLiouvilleIntegral_zero (1 - m) a)]
    exact hasDerivAt_const t 0

/-- Negation rule for `HasCaputoDerivAt`. -/
theorem HasCaputoDerivAt.neg {m a : ℝ} {f : ℝ → E} {f' : E} {t : ℝ}
    (h : HasCaputoDerivAt m a f f' t) : HasCaputoDerivAt m a (-f) (-f') t := by
  by_cases hm : m = 1
  · subst hm; exact hasCaputoDerivAt_one_iff.mpr (hasCaputoDerivAt_one_iff.mp h).neg
  · have hneg : (fun s : ℝ ↦ (-f) s - (-f) a) = -(fun s ↦ f s - f a) := by
      ext; simp only [Pi.neg_apply]; abel
    rw [hasCaputoDerivAt_of_ne_one_iff hm, hneg,
      show riemannLiouvilleIntegral (1 - m) a (-(fun s ↦ f s - f a)) =
        -riemannLiouvilleIntegral (1 - m) a (fun s ↦ f s - f a) from
        funext (riemannLiouvilleIntegral_neg (1 - m) a _)]
    exact ((hasCaputoDerivAt_of_ne_one_iff hm).mp h).neg

/-- Real scalar multiplication rule for `HasCaputoDerivAt`. -/
theorem HasCaputoDerivAt.const_smul {m a : ℝ} (c : ℝ) {f : ℝ → E} {f' : E} {t : ℝ}
    (h : HasCaputoDerivAt m a f f' t) : HasCaputoDerivAt m a (c • f) (c • f') t := by
  by_cases hm : m = 1
  · subst hm; exact hasCaputoDerivAt_one_iff.mpr ((hasCaputoDerivAt_one_iff.mp h).const_smul c)
  · rw [hasCaputoDerivAt_of_ne_one_iff hm,
      show (fun s : ℝ ↦ (c • f) s - (c • f) a) = c • fun s ↦ f s - f a by ext; simp [smul_sub],
      show riemannLiouvilleIntegral (1 - m) a (c • fun s ↦ f s - f a) =
        c • riemannLiouvilleIntegral (1 - m) a (fun s ↦ f s - f a) from
        funext (riemannLiouvilleIntegral_const_smul (1 - m) a c _)]
    exact ((hasCaputoDerivAt_of_ne_one_iff hm).mp h).const_smul c

/-- Addition rule for `HasCaputoDerivAt` at $t \in (a, b)$ when $m \le 1$ and $f, g$ are continuous
on $[a, b]$. -/
theorem HasCaputoDerivAt.add {m a b : ℝ} {f g : ℝ → E} {f' g' : E} {t : ℝ}
    (hm : m ≤ 1) (hf_cont : ContinuousOn f (Icc a b)) (hg_cont : ContinuousOn g (Icc a b))
    (ht : t ∈ Ioo a b) (hf : HasCaputoDerivAt m a f f' t) (hg : HasCaputoDerivAt m a g g' t) :
    HasCaputoDerivAt m a (f + g) (f' + g') t := by
  rcases hm.eq_or_lt with rfl | hlt
  · exact hasCaputoDerivAt_one_iff.mpr
      ((hasCaputoDerivAt_one_iff.mp hf).add (hasCaputoDerivAt_one_iff.mp hg))
  · rw [hasCaputoDerivAt_of_ne_one_iff hlt.ne]
    refine (((hasCaputoDerivAt_of_ne_one_iff hlt.ne).mp hf).add
      ((hasCaputoDerivAt_of_ne_one_iff hlt.ne).mp hg)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
    let f₀ : ℝ → E := fun s ↦ f s - f a; let g₀ : ℝ → E := fun s ↦ g s - g a
    have hsum : (fun s ↦ (f + g) s - (f + g) a) = f₀ + g₀ := by
      ext s; dsimp only [f₀, g₀, Pi.add_apply]; abel
    have hf₀ : RiemannLiouvilleIntegrable (1 - m) a f₀ y :=
      ContinuousOn.riemannLiouvilleIntegrable (sub_pos.mpr hlt)
        ((hf_cont.sub continuousOn_const).mono (Icc_subset_Icc_right hy.2.le))
    have hg₀ : RiemannLiouvilleIntegrable (1 - m) a g₀ y :=
      ContinuousOn.riemannLiouvilleIntegrable (sub_pos.mpr hlt)
        ((hg_cont.sub continuousOn_const).mono (Icc_subset_Icc_right hy.2.le))
    change riemannLiouvilleIntegral (1 - m) a (fun s ↦ (f + g) s - (f + g) a) y =
      riemannLiouvilleIntegral (1 - m) a f₀ y + riemannLiouvilleIntegral (1 - m) a g₀ y
    rw [hsum, riemannLiouvilleIntegral_add hf₀ hg₀]

/-- Subtraction rule for `HasCaputoDerivAt` at $t \in (a, b)$ when $m \le 1$ and $f, g$ are
continuous on $[a, b]$. -/
theorem HasCaputoDerivAt.sub {m a b : ℝ} {f g : ℝ → E} {f' g' : E} {t : ℝ}
    (hm : m ≤ 1) (hf_cont : ContinuousOn f (Icc a b)) (hg_cont : ContinuousOn g (Icc a b))
    (ht : t ∈ Ioo a b) (hf : HasCaputoDerivAt m a f f' t) (hg : HasCaputoDerivAt m a g g' t) :
    HasCaputoDerivAt m a (f - g) (f' - g') t := by
  simpa [sub_eq_add_neg] using hf.add hm hf_cont hg_cont.neg ht hg.neg

/-- Locality of `HasCaputoDerivAt`: agreement on $[a, b]$ preserves `HasCaputoDerivAt` at every
interior point $t \in (a, b)$. -/
theorem HasCaputoDerivAt.congr_of_eqOn_Icc {m a b : ℝ} {f g : ℝ → E} {f' : E} {t : ℝ}
    (h : HasCaputoDerivAt m a f f' t) (ht : t ∈ Ioo a b) (hfg : EqOn f g (Icc a b)) :
    HasCaputoDerivAt m a g f' t := by
  have ha : f a = g a := hfg ⟨le_rfl, (ht.1.trans ht.2).le⟩
  by_cases hm : m = 1
  · subst hm
    refine hasCaputoDerivAt_one_iff.mpr ((hasCaputoDerivAt_one_iff.mp h).congr_of_eventuallyEq ?_)
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy using (hfg (Ioo_subset_Icc_self hy)).symm
  · rw [hasCaputoDerivAt_of_ne_one_iff hm]
    refine ((hasCaputoDerivAt_of_ne_one_iff hm).mp h).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
    exact riemannLiouvilleIntegral_congr fun s hs ↦ by
      rw [hfg ⟨hs.1.le, hs.2.le.trans hy.2.le⟩, ha]

/-- Equivalence form of `HasCaputoDerivAt.congr_of_eqOn_Icc` for $t \in (a, b)$. -/
theorem hasCaputoDerivAt_congr_of_eqOn_Icc {m a b : ℝ} {f g : ℝ → E} {f' : E} {t : ℝ}
    (ht : t ∈ Ioo a b) (hfg : EqOn f g (Icc a b)) :
    HasCaputoDerivAt m a f f' t ↔ HasCaputoDerivAt m a g f' t :=
  ⟨fun h ↦ h.congr_of_eqOn_Icc ht hfg, fun h ↦ h.congr_of_eqOn_Icc ht hfg.symm⟩

/-- Locality of `caputoRegularizedDeriv` at $t \in (a, b)$ under agreement on $[a, b]$. -/
theorem caputoRegularizedDeriv_congr_of_eqOn_Icc {m a b : ℝ} {f g : ℝ → E} {t : ℝ}
    (ht : t ∈ Ioo a b) (hfg : EqOn f g (Icc a b)) :
    caputoRegularizedDeriv m a f t = caputoRegularizedDeriv m a g t := by
  have ha : f a = g a := hfg ⟨le_rfl, (ht.1.trans ht.2).le⟩
  by_cases hm : m = 1
  · subst hm; rw [caputoRegularizedDeriv_one, caputoRegularizedDeriv_one]
    exact Filter.EventuallyEq.deriv_eq (by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy using hfg (Ioo_subset_Icc_self hy))
  · rw [caputoRegularizedDeriv_of_ne_one hm, caputoRegularizedDeriv_of_ne_one hm,
      riemannLiouvilleDeriv_def, riemannLiouvilleDeriv_def]
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
    exact riemannLiouvilleIntegral_congr fun s hs ↦ by
      rw [hfg ⟨hs.1.le, hs.2.le.trans hy.2.le⟩, ha]

end RegularizedDefs

end PaperLib.MeasureTheory

namespace PaperLib

section ContinuousLinearMapComp

open PaperLib.MeasureTheory

/-- Continuous linear maps on Banach spaces commute with `PaperLib.MeasureTheory.HasCaputoDerivAt`
at $t \in (a, b)$ for $m \le 1$ and $f$ continuous on $[a, b]$. -/
theorem ContinuousLinearMap.comp_hasCaputoDerivAt
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) {m a b : ℝ} {f : ℝ → E} {f' : E} {t : ℝ}
    (hm : m ≤ 1) (hf_cont : ContinuousOn f (Icc a b)) (ht : t ∈ Ioo a b)
    (hf : HasCaputoDerivAt m a f f' t) :
    HasCaputoDerivAt m a (L ∘ f) (L f') t := by
  rcases hm.eq_or_lt with rfl | hlt
  · exact hasCaputoDerivAt_one_iff.mpr
      (L.hasFDerivAt.comp_hasDerivAt t (hasCaputoDerivAt_one_iff.mp hf))
  · rw [hasCaputoDerivAt_of_ne_one_iff hlt.ne]
    refine (L.hasFDerivAt.comp_hasDerivAt t
      ((hasCaputoDerivAt_of_ne_one_iff hlt.ne).mp hf)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
    dsimp only [Function.comp_def]
    have hint : RiemannLiouvilleIntegrable (1 - m) a (fun s ↦ f s - f a) y :=
      ContinuousOn.riemannLiouvilleIntegrable (sub_pos.mpr hlt)
        ((hf_cont.sub continuousOn_const).mono (Icc_subset_Icc_right hy.2.le))
    rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def,
      ← L.integral_comp_comm (riemannLiouvilleIntegrable_iff.mp hint)]
    exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by rw [map_smul, map_sub]

end ContinuousLinearMapComp

end PaperLib

namespace PaperLib.MeasureTheory

/-! ### Fubini Derivative Criterion, $C^1$ Coincidence, and Power Rules -/

section FubiniHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma integrableOn_sub_rpow_Ioo' {α a x : ℝ} (hα : 0 < α) (hax : a ≤ x) :
    IntegrableOn (fun t : ℝ ↦ (x - t) ^ (α - 1)) (Ioo a x) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hax).mp (by
    simpa [sub_self] using (intervalIntegral.intervalIntegrable_rpow' (by linarith) :
      IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1)) volume 0 (x - a)).comp_sub_left x |>.symm)

private lemma integral_sub_rpow_Ioo' {α a x : ℝ} (hα : 0 < α) (hax : a ≤ x) :
    (∫ t in Ioo a x, (x - t) ^ (α - 1)) = (x - a) ^ α / α := by
  rcases hax.eq_or_lt with rfl | _
  · simp [Real.zero_rpow hα.ne']
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hax,
      intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (α - 1)) x, sub_self,
      integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hα.ne', sub_zero]

private lemma integral_rpow_sub_Ioo' {α u y : ℝ} (hα : 0 < α) (huy : u ≤ y) :
    (∫ s in Ioo u y, (s - u) ^ (α - 1)) = (y - u) ^ α / α := by
  rcases huy.eq_or_lt with rfl | _
  · simp [Real.zero_rpow hα.ne']
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le huy,
      intervalIntegral.integral_comp_sub_right (fun s ↦ s ^ (α - 1)) u, sub_self,
      integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hα.ne', sub_zero]

private lemma rlIntegrable_and_split_of_bdd {α a c y M : ℝ} {g : ℝ → E}
    (hα : 0 < α) (hac : a < c) (hcy : c < y) (hg_int : IntegrableOn g (Ioo a y))
    (hM : ∀ s ∈ Ioo c y, ‖g s‖ ≤ M) :
    RiemannLiouvilleIntegrable α a g y ∧
      riemannLiouvilleIntegral α a g y =
        (∫ s in Ioo a c, ((y - s) ^ (α - 1) / Real.Gamma α) • g s) +
          riemannLiouvilleIntegral α c g y := by
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hint_left : IntegrableOn
      (fun s ↦ ((y - s) ^ (α - 1) / Real.Gamma α) • g s) (Ioo a c) := by
    have hne_c : ∀ s ∈ Icc a c, y - s ≠ 0 := fun s hs ↦
      sub_ne_zero.mpr (by have : s ≤ c := hs.2; linarith)
    have hker_cont : ContinuousOn (fun s : ℝ ↦ (y - s) ^ (α - 1) / Real.Gamma α) (Icc a c) :=
      ((continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦
        Or.inl (hne_c s hs)).div_const _
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hker_cont
    have hg_ac : IntegrableOn g (Ioo a c) := hg_int.mono_set (Ioo_subset_Ioo_right hcy.le)
    refine (hg_ac.norm.const_mul K).mono'
      (((hker_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).smul
        hg_ac.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hK s (Ioo_subset_Icc_self hs)) (norm_nonneg _)
  have hint_right : IntegrableOn
      (fun s ↦ ((y - s) ^ (α - 1) / Real.Gamma α) • g s) (Ioo c y) := by
    have hg_cy : IntegrableOn g (Ioo c y) := hg_int.mono_set (Ioo_subset_Ioo_left hac.le)
    have hker : ContinuousOn (fun s : ℝ ↦ (y - s) ^ (α - 1) / Real.Gamma α) (Ioo c y) :=
      ((continuousOn_const.sub continuousOn_id).rpow_const fun s (hs : s ∈ Ioo c y) ↦
        Or.inl (sub_ne_zero.mpr hs.2.ne')).div_const _
    refine ((integrableOn_sub_rpow_Ioo' hα hcy.le).const_mul (M / Real.Gamma α)).mono'
      ((hker.aestronglyMeasurable measurableSet_Ioo).smul hg_cy.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hys : 0 < y - s := sub_pos.mpr hs.2
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hys _),
      abs_of_pos hG]
    calc (y - s) ^ (α - 1) / Real.Gamma α * ‖g s‖ ≤ (y - s) ^ (α - 1) / Real.Gamma α * M :=
          mul_le_mul_of_nonneg_left (hM s hs) (by positivity)
      _ = M / Real.Gamma α * (y - s) ^ (α - 1) := by ring
  have hint_Ico : IntegrableOn
      (fun s ↦ ((y - s) ^ (α - 1) / Real.Gamma α) • g s) (Ico c y) :=
    (integrableOn_Ico_iff_integrableOn_Ioo eNorm_ne_top).mpr hint_right
  have hunion : Ioo a y = Ioo a c ∪ Ico c y := (Ioo_union_Ico_eq_Ioo hac hcy.le).symm
  have hdisj : Disjoint (Ioo a c) (Ico c y) :=
    disjoint_left.mpr fun _ hs1 hs2 ↦ not_lt_of_ge hs2.1 hs1.2
  refine ⟨riemannLiouvilleIntegrable_iff.mpr (hunion ▸ hint_left.union hint_Ico), ?_⟩
  rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def, hunion,
    setIntegral_union hdisj measurableSet_Ico hint_left hint_Ico, integral_Ico_eq_integral_Ioo]

/-- If $\alpha > 0$, $t \in (a, b)$, $g \in L^1((a, b); E)$, and $g$ is continuous at $t$, then
$g$ is Riemann–Liouville integrable of order $\alpha$ at $(a, t)$. -/
theorem riemannLiouvilleIntegrable_of_integrableOn_continuousAt {α a b t : ℝ} {g : ℝ → E}
    (hα : 0 < α) (ht : t ∈ Ioo a b) (hg_int : IntegrableOn g (Ioo a b))
    (hg_cont : ContinuousAt g t) :
    RiemannLiouvilleIntegrable α a g t := by
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.continuousAt_iff.mp hg_cont 1 zero_lt_one
  let δ : ℝ := min (δ₁ / 2) ((t - a) / 2)
  have hδ : 0 < δ := lt_min (half_pos hδ₁) (half_pos (sub_pos.mpr ht.1))
  have hδ_ta : δ < t - a := (min_le_right _ _).trans_lt (half_lt_self (sub_pos.mpr ht.1))
  have hδ_δ₁ : δ < δ₁ := (min_le_left _ _).trans_lt (half_lt_self hδ₁)
  exact (rlIntegrable_and_split_of_bdd (M := ‖g t‖ + 1) hα (c := t - δ) (by linarith) (by linarith)
    (hg_int.mono_set (Ioo_subset_Ioo_right ht.2.le)) fun s hs ↦ by
      have h1 := hδ₁_spec (show dist s t < δ₁ by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs.2)]; linarith [hs.1])
      rw [dist_eq_norm] at h1; linarith [norm_sub_norm_le (g s) (g t)]).1

private lemma continuousAt_rlIntegral_of_integrableOn {α a b t : ℝ} {g : ℝ → E}
    (hα : 0 < α) (ht : t ∈ Ioo a b) (hg_int : IntegrableOn g (Ioo a b))
    (hg_cont : ContinuousAt g t) :
    ContinuousAt (riemannLiouvilleIntegral α a g) t := by
  rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.continuousAt_iff.mp hg_cont 1 zero_lt_one
  let M : ℝ := ‖g t‖ + 1
  have hsmall_lim : Tendsto (fun d : ℝ ↦ M * (2 * d) ^ α / Real.Gamma (α + 1)) (𝓝[>] 0) (𝓝 0) :=
    by simpa only [mul_zero, zero_div] using ((by
      simpa only [Real.zero_rpow hα.ne', Function.comp_def] using
        (((Real.continuous_rpow_const hα.le).tendsto 0).comp (by
          simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul (2 : ℝ))).mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))) :
        Tendsto (fun d : ℝ ↦ (2 * d) ^ α) (𝓝[>] 0) (𝓝 0)).const_mul M).div_const _
  obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := Metric.tendsto_nhdsWithin_nhds.mp hsmall_lim (ε / 3) (by positivity)
  let δ : ℝ := min (min (δ₁ / 2) (δ₂ / 2)) (min ((t - a) / 2) ((b - t) / 2))
  have hδ : 0 < δ := lt_min (lt_min (half_pos hδ₁) (half_pos hδ₂))
    (lt_min (half_pos (sub_pos.mpr ht.1)) (half_pos (sub_pos.mpr ht.2)))
  have hδ_δ₁ : δ ≤ δ₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_δ₂ : δ ≤ δ₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_ta : δ ≤ (t - a) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_bt : δ ≤ (b - t) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  let c : ℝ := t - δ
  have hac : a < c := by dsimp only [c]; linarith
  have hfar_cont : ContinuousAt
      (fun y ↦ ∫ s in Ioo a c, ((y - s) ^ (α - 1) / Real.Gamma α) • g s) t := by
    have hp_cont : ContinuousOn (fun q : ℝ × ℝ ↦ (q.1 - q.2) ^ (α - 1) / Real.Gamma α)
        (Icc (t - δ / 2) (t + δ / 2) ×ˢ Icc a c) :=
      ((continuousOn_fst.sub continuousOn_snd).rpow_const fun q hq ↦
        Or.inl (sub_ne_zero.mpr (by dsimp only [c] at hq; linarith [hq.1.1, hq.2.2]))).div_const _
    obtain ⟨K, hK⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hp_cont
    have hg_ac : IntegrableOn g (Ioo a c) :=
      hg_int.mono_set (Ioo_subset_Ioo_right (by dsimp only [c]; linarith))
    refine continuousAt_of_dominated ?_ ?_ (hg_ac.norm.const_mul K) ?_
    · filter_upwards [Ioo_mem_nhds (by linarith : t - δ / 2 < t)
        (by linarith : t < t + δ / 2)] with y hy
      have hne_y : ∀ s ∈ Icc a c, y - s ≠ 0 := fun s hs ↦
        sub_ne_zero.mpr (by have : s ≤ t - δ := hs.2; have : t - δ / 2 < y := hy.1; linarith)
      have hky : ContinuousOn (fun s : ℝ ↦ (y - s) ^ (α - 1) / Real.Gamma α) (Icc a c) :=
        ((continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦
          Or.inl (hne_y s hs)).div_const _
      exact ((hky.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).smul
        hg_ac.aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhds (by linarith : t - δ / 2 < t)
        (by linarith : t < t + δ / 2)] with y hy
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right
        (hK (y, s) ⟨Ioo_subset_Icc_self hy, Ioo_subset_Icc_self hs⟩) (norm_nonneg _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hst : s < t := by have : s < t - δ := hs.2; linarith
      exact (((continuousAt_id.sub continuousAt_const).rpow_const
        (Or.inl (sub_ne_zero.mpr hst.ne'))).div_const _).smul continuousAt_const
  obtain ⟨η₁, hη₁, hη₁_spec⟩ := Metric.continuousAt_iff.mp hfar_cont (ε / 3) (by positivity)
  refine ⟨min η₁ (δ / 2), lt_min hη₁ (half_pos hδ), fun y hy ↦ ?_⟩
  have hy_η₁ : dist y t < η₁ := hy.trans_le (min_le_left _ _)
  have hy_δ : |y - t| < δ / 2 := by simpa [Real.dist_eq] using hy.trans_le (min_le_right _ _)
  have hsmall_bound : M * (2 * δ) ^ α / Real.Gamma (α + 1) < ε / 3 := by
    have h1 := hδ₂_spec hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ]; linarith)
    have hnn : 0 ≤ M * (2 * δ) ^ α / Real.Gamma (α + 1) := by
      have := Real.Gamma_pos_of_pos (by linarith : 0 < α + 1); dsimp only [M]; positivity
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h1
  have hnear : ∀ z : ℝ, |z - t| < δ / 2 →
      riemannLiouvilleIntegral α a g z =
        (∫ s in Ioo a c, ((z - s) ^ (α - 1) / Real.Gamma α) • g s) +
          riemannLiouvilleIntegral α c g z ∧
      ‖riemannLiouvilleIntegral α c g z‖ < ε / 3 := fun z hz ↦ by
    have hcz : c < z := by dsimp only [c]; linarith [(abs_lt.mp hz).1]
    have hzb : z < b := by linarith [(abs_lt.mp hz).2]
    have hM_z : ∀ s ∈ Ioo c z, ‖g s‖ ≤ M := fun s hs ↦ by
      have h1 := hδ₁_spec (show dist s t < δ₁ by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by dsimp only [c] at hs; linarith [hs.1], by linarith [hs.2, (abs_lt.mp hz).2]⟩)
      rw [dist_eq_norm] at h1; dsimp only [M]; linarith [norm_sub_norm_le (g s) (g t)]
    have hsp := rlIntegrable_and_split_of_bdd hα hac hcz
      (hg_int.mono_set (Ioo_subset_Ioo_right hzb.le)) hM_z
    refine ⟨hsp.2, (norm_riemannLiouvilleIntegral_le hα hcz.le hM_z).trans_lt ?_⟩
    have hG1 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
    have hzc0 : 0 ≤ z - c := sub_nonneg.mpr hcz.le
    have hM0 : 0 ≤ M := by dsimp only [M]; positivity
    have hzc_le : z - c ≤ 2 * δ := by dsimp only [c]; linarith [(abs_lt.mp hz).2]
    exact (by gcongr : M * (z - c) ^ α / Real.Gamma (α + 1) ≤ _).trans_lt hsmall_bound
  obtain ⟨hsp_y, hn_y⟩ := hnear y hy_δ; obtain ⟨hsp_t, hn_t⟩ := hnear t (by simp [half_pos hδ])
  have hfar_d : ‖(∫ s in Ioo a c, ((y - s) ^ (α - 1) / Real.Gamma α) • g s) -
      ∫ s in Ioo a c, ((t - s) ^ (α - 1) / Real.Gamma α) • g s‖ < ε / 3 := by
    simpa [dist_eq_norm] using hη₁_spec hy_η₁
  rw [dist_eq_norm, hsp_y, hsp_t]
  let Iy := ∫ s in Ioo a c, ((y - s) ^ (α - 1) / Real.Gamma α) • g s
  let It := ∫ s in Ioo a c, ((t - s) ^ (α - 1) / Real.Gamma α) • g s
  calc ‖(Iy + riemannLiouvilleIntegral α c g y) - (It + riemannLiouvilleIntegral α c g t)‖
      = ‖(Iy - It) + (riemannLiouvilleIntegral α c g y - riemannLiouvilleIntegral α c g t)‖ := by
        congr 1; abel
    _ ≤ ‖Iy - It‖ + ‖riemannLiouvilleIntegral α c g y‖ + ‖riemannLiouvilleIntegral α c g t‖ := by
        linarith [norm_add_le (Iy - It)
          (riemannLiouvilleIntegral α c g y - riemannLiouvilleIntegral α c g t),
          norm_sub_le (riemannLiouvilleIntegral α c g y) (riemannLiouvilleIntegral α c g t)]
    _ < ε := by linarith

private lemma integrable_swap_triangular_smul {α a y : ℝ} {g : ℝ → E} {k : ℝ × ℝ → ℝ}
    (hα : 0 < α) (hg : IntegrableOn g (Ioo a y))
    (hk_meas : Measurable k) (hk_pos : ∀ u ∈ Ioo a y, ∀ s ∈ Ioo u y, 0 < k (s, u))
    (hk_int : ∀ u ∈ Ioo a y, IntegrableOn (fun s ↦ k (s, u)) (Ioo u y))
    (hk_val : ∀ u ∈ Ioo a y, (∫ s in Ioo u y, k (s, u)) = (y - u) ^ α / Real.Gamma (α + 1)) :
    let K : ℝ × ℝ → E := {p : ℝ × ℝ | p.2 < p.1}.indicator fun p ↦ k p • g p.2
    IntegrableOn K (Ioo a y ×ˢ Ioo a y) (volume.prod volume) := by
  intro K
  let μ : Measure ℝ := volume.restrict (Ioo a y)
  have hS : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
    (isOpen_lt continuous_snd continuous_fst).measurableSet
  have hres {u : ℝ} (hu : u ∈ Ioo a y) : μ.restrict (Ioo u y) = volume.restrict (Ioo u y) :=
    Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hu.1.le)
  have hK_meas : AEStronglyMeasurable K (μ.prod μ) := AEStronglyMeasurable.indicator
    (hk_meas.aestronglyMeasurable.smul hg.aestronglyMeasurable.comp_snd) hS
  have hK_u : ∀ u ∈ Ioo a y, ∀ s ∈ Ioo a y,
      K (s, u) = (Ioo u y).indicator (fun s ↦ k (s, u) • g u) s :=
    fun u _ s hs ↦ by by_cases hus : u < s <;> simp [K, hus, hs.2]
  have hswap : Integrable (fun p : ℝ × ℝ ↦ K p.swap) (μ.prod μ) := by
    rw [integrable_prod_iff hK_meas.prod_swap]
    refine ⟨?_, (hg.norm.const_mul ((y - a) ^ α / Real.Gamma (α + 1))).mono'
      hK_meas.prod_swap.norm.integral_prod_right' ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hi : Integrable ((Ioo u y).indicator fun s ↦ k (s, u) • g u) μ := by
        rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn, hres hu]
        exact (hk_int u hu).smul_const (g u)
      exact hi.congr (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs using (hK_u u hu s hs).symm)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hae : ∫ s, ‖K (s, u)‖ ∂μ =
          ∫ s, (Ioo u y).indicator (fun s ↦ k (s, u) * ‖g u‖) s ∂μ :=
        integral_congr_ae <| by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          rw [hK_u u hu s hs]
          by_cases hmem : s ∈ Ioo u y
          · simp [indicator_of_mem hmem, norm_smul, abs_of_pos (hk_pos u hu s hmem)]
          · simp [indicator_of_notMem hmem]
      dsimp only [Prod.swap]
      have hG1 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
      have hyu : 0 ≤ y - u := sub_nonneg.mpr hu.2.le
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hae,
        integral_indicator measurableSet_Ioo, hres hu, integral_mul_const, hk_val u hu]
      gcongr; linarith [hu.1]
  rw [IntegrableOn, ← Measure.prod_restrict]; exact hswap.swap

end FubiniHelpers

section CoincidenceAndPower

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma hasDerivAt_rlIntegral_one' {a b x : ℝ} {f : ℝ → E}
    (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Ioo a b) :
    HasDerivAt (riemannLiouvilleIntegral 1 a f) (f x) x := by
  refine (intervalIntegral.integral_hasDerivAt_right
    ((hf.mono (Icc_subset_Icc_right hx.2.le)).intervalIntegrable_of_Icc hx.1.le)
    ((hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
    (hf.continuousAt (Icc_mem_nhds hx.1 hx.2))).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  rw [riemannLiouvilleIntegral_one, intervalIntegral.integral_of_le hy.1.le,
    integral_Ioc_eq_integral_Ioo]

private lemma setIntegral_Ioo_deriv_eq_sub {a b s : ℝ} {f f' : ℝ → E}
    (hf_cont : ContinuousOn f (Icc a b)) (hf_deriv : ∀ u ∈ Ioo a b, HasDerivAt f (f' u) u)
    (hf'_int : IntegrableOn f' (Ioo a b)) (hs : s ∈ Icc a b) :
    (∫ u in Ioo a s, f' u) = f s - f a := by
  rcases hs.1.eq_or_lt with rfl | has
  · simp
  · have ha : Tendsto f (𝓝[>] a) (𝓝 (f a)) := (hf_cont a ⟨le_rfl, (has.trans_le hs.2).le⟩).tendsto
      |>.mono_left (by rw [← nhdsWithin_Ioo_eq_nhdsGT (has.trans_le hs.2)]
                       exact nhdsWithin_mono a Ioo_subset_Icc_self)
    have hs_lim : Tendsto f (𝓝[<] s) (𝓝 (f s)) := (hf_cont s hs).tendsto.mono_left (by
      rw [← nhdsWithin_Ioo_eq_nhdsLT has]
      exact nhdsWithin_mono s (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto has
      (fun u hu ↦ hf_deriv u ⟨hu.1, hu.2.trans_le hs.2⟩)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le has.le).mpr
        (hf'_int.mono_set (Ioo_subset_Ioo_right hs.2))) ha hs_lim
    rwa [intervalIntegral.integral_of_le has.le, integral_Ioc_eq_integral_Ioo] at hftc

private lemma rlIntegral_sub_eq_setIntegral_rlIntegral {α a b y : ℝ} {f f' : ℝ → E}
    (hα : 0 < α) (hf_cont : ContinuousOn f (Icc a b))
    (hf_deriv : ∀ u ∈ Ioo a b, HasDerivAt f (f' u) u) (hf'_int : IntegrableOn f' (Ioo a b))
    (hy : y ∈ Ioo a b) :
    IntegrableOn (riemannLiouvilleIntegral α a f') (Ioo a y) ∧
      riemannLiouvilleIntegral α a (fun s ↦ f s - f a) y =
        ∫ s in Ioo a y, riemannLiouvilleIntegral α a f' s := by
  have hf'_y : IntegrableOn f' (Ioo a y) := hf'_int.mono_set (Ioo_subset_Ioo_right hy.2.le)
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  let K₁ : ℝ × ℝ → E := S.indicator fun p ↦ ((y - p.1) ^ (α - 1) / Real.Gamma α) • f' p.2
  let K₂ : ℝ × ℝ → E := S.indicator fun p ↦ ((p.1 - p.2) ^ (α - 1) / Real.Gamma α) • f' p.2
  have hK₁_int : IntegrableOn K₁ (Ioo a y ×ˢ Ioo a y) (volume.prod volume) :=
    integrable_swap_triangular_smul hα hf'_y
      (((measurable_const.sub measurable_fst).pow_const _).div_const _)
      (fun _ _ _ hs ↦ div_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _) hG)
      (fun _ hu ↦ (integrableOn_sub_rpow_Ioo' hα hu.2.le).div_const _)
      (fun _ hu ↦ by
        rw [integral_div, integral_sub_rpow_Ioo' hα hu.2.le, Real.Gamma_add_one hα.ne', div_div])
  have hK₂_int : IntegrableOn K₂ (Ioo a y ×ˢ Ioo a y) (volume.prod volume) :=
    integrable_swap_triangular_smul hα hf'_y
      (((measurable_fst.sub measurable_snd).pow_const _).div_const _)
      (fun _ _ _ hs ↦ div_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.1) _) hG)
      (fun u hu ↦ by
        have hrp : IntegrableOn (fun s : ℝ ↦ (s - u) ^ (α - 1)) (Ioo u y) :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le hu.2.le).mp (by
            simpa [sub_self] using (intervalIntegral.intervalIntegrable_rpow' (by linarith) :
              IntervalIntegrable (fun v : ℝ ↦ v ^ (α - 1)) volume 0 (y - u)).comp_sub_right u)
        exact hrp.div_const _)
      (fun _ hu ↦ by
        rw [integral_div, integral_rpow_sub_Ioo' hα hu.2.le, Real.Gamma_add_one hα.ne', div_div])
  have hslice_K₂ : ∀ s ∈ Ioo a y,
      ∫ u in Ioo a y, K₂ (s, u) = riemannLiouvilleIntegral α a f' s := fun s hs ↦ by
    have heq : ∫ u in Ioo a y, K₂ (s, u) = ∫ u in Ioo a y, (Ioo a s).indicator
        (fun u ↦ ((s - u) ^ (α - 1) / Real.Gamma α) • f' u) u :=
      setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
        by_cases hus : u < s <;> simp [K₂, S, hus, hu.1]
    rw [heq, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hs.2.le),
      riemannLiouvilleIntegral_def]
  have hint_rl : IntegrableOn (riemannLiouvilleIntegral α a f') (Ioo a y) := by
    have hK₂_μ : Integrable K₂ ((volume.restrict (Ioo a y)).prod (volume.restrict (Ioo a y))) := by
      rwa [Measure.prod_restrict]
    exact hK₂_μ.integral_prod_left.congr (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs using hslice_K₂ s hs)
  refine ⟨hint_rl, ?_⟩
  have hlhs : riemannLiouvilleIntegral α a (fun s ↦ f s - f a) y =
      ∫ s in Ioo a y, ∫ u in Ioo a y, K₁ (s, u) := by
    rw [riemannLiouvilleIntegral_def]; refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have heq : ∫ u in Ioo a y, K₁ (s, u) = ∫ u in Ioo a y, (Ioo a s).indicator
        (fun u ↦ ((y - s) ^ (α - 1) / Real.Gamma α) • f' u) u :=
      setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
        by_cases hus : u < s <;> simp [K₁, S, hus, hu.1]
    rw [heq, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hs.2.le), integral_smul,
      setIntegral_Ioo_deriv_eq_sub hf_cont hf_deriv hf'_int ⟨hs.1.le, hs.2.le.trans hy.2.le⟩]
  have hrhs : (∫ s in Ioo a y, riemannLiouvilleIntegral α a f' s) =
      ∫ s in Ioo a y, ∫ u in Ioo a y, K₂ (s, u) :=
    setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ (hslice_K₂ s hs).symm
  rw [hlhs, hrhs, ← setIntegral_prod K₁ hK₁_int, ← setIntegral_prod_swap,
    setIntegral_prod (fun p : ℝ × ℝ ↦ K₁ p.swap) hK₁_int.swap,
    ← setIntegral_prod K₂ hK₂_int, ← setIntegral_prod_swap,
    setIntegral_prod (fun p : ℝ × ℝ ↦ K₂ p.swap) hK₂_int.swap]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  dsimp only [Prod.swap]
  have h1 : ∀ s ∈ Ioo a y,
      K₁ (s, u) = (Ioo u y).indicator (fun s ↦ ((y - s) ^ (α - 1) / Real.Gamma α) • f' u) s :=
    fun s hs ↦ by by_cases hus : u < s <;> simp [K₁, S, hus, hs.2]
  have h2 : ∀ s ∈ Ioo a y,
      K₂ (s, u) = (Ioo u y).indicator (fun s ↦ ((s - u) ^ (α - 1) / Real.Gamma α) • f' u) s :=
    fun s hs ↦ by by_cases hus : u < s <;> simp [K₂, S, hus, hs.2]
  rw [setIntegral_congr_fun measurableSet_Ioo h1, setIntegral_congr_fun measurableSet_Ioo h2,
    integral_indicator measurableSet_Ioo, integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hu.1.le),
    integral_smul_const, integral_smul_const, integral_div, integral_div,
    integral_sub_rpow_Ioo' hα hu.2.le, integral_rpow_sub_Ioo' hα hu.2.le]

/-- **Fubini regularized-Caputo derivative criterion**: on a real Banach space $E$, if $m \le 1$,
$t \in (a, b)$, $f$ is continuous on $[a, b]$ with classical derivative $f'$ on $(a, b)$,
$f'$ is Bochner integrable on $(a, b)$, and $f'$ is continuous at $t$, then $f$ has regularized
Caputo derivative equal to $f'(t)$ (when $m = 1$) or $(I_{a^+}^{1 - m} f')(t)$ (when $m < 1$). -/
theorem hasCaputoDerivAt_of_continuousOn_integrableOn_deriv {m a b t : ℝ} {f f' : ℝ → E}
    (hm : m ≤ 1) (ht : t ∈ Ioo a b) (hf_cont : ContinuousOn f (Icc a b))
    (hf_deriv : ∀ s ∈ Ioo a b, HasDerivAt f (f' s) s) (hf'_int : IntegrableOn f' (Ioo a b))
    (hf'_contAt : ContinuousAt f' t) :
    HasCaputoDerivAt m a f
      (if m = 1 then f' t else riemannLiouvilleIntegral (1 - m) a f' t) t := by
  rcases hm.eq_or_lt with rfl | hlt
  · simp only [↓reduceIte, hasCaputoDerivAt_one_iff]; exact hf_deriv t ht
  · simp only [hlt.ne, ↓reduceIte]; rw [hasCaputoDerivAt_of_ne_one_iff hlt.ne]
    let y₀ : ℝ := (t + b) / 2
    have hy₀ : y₀ ∈ Ioo a b := ⟨by dsimp only [y₀]; linarith [ht.1, ht.2],
      by dsimp only [y₀]; linarith [ht.2]⟩
    have hty₀ : t < y₀ := by dsimp only [y₀]; linarith [ht.2]
    obtain ⟨hint_y₀, -⟩ := rlIntegral_sub_eq_setIntegral_rlIntegral (sub_pos.mpr hlt)
      hf_cont hf_deriv hf'_int hy₀
    have hderiv : HasDerivAt (fun y ↦ ∫ s in a..y, riemannLiouvilleIntegral (1 - m) a f' s)
        (riemannLiouvilleIntegral (1 - m) a f' t) t :=
      intervalIntegral.integral_hasDerivAt_right
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).mpr
          (hint_y₀.mono_set (Ioo_subset_Ioo_right hty₀.le)))
        ⟨Ioo a y₀, Ioo_mem_nhds ht.1 hty₀, hint_y₀.aestronglyMeasurable⟩
        (continuousAt_rlIntegral_of_integrableOn (sub_pos.mpr hlt) ht hf'_int hf'_contAt)
    refine hderiv.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 hty₀] with y hy
    rw [intervalIntegral.integral_of_le hy.1.le, integral_Ioc_eq_integral_Ioo]
    exact (rlIntegral_sub_eq_setIntegral_rlIntegral (sub_pos.mpr hlt) hf_cont hf_deriv hf'_int
      ⟨hy.1, hy.2.trans hy₀.2⟩).2

/-- On a real Banach space $E$, for $0 < m \le 1$, $f \in C^1([a, b])$, and $t \in (a, b)$,
`HasCaputoDerivAt m a f (caputoDerivExact m a f t) t` holds. -/
theorem hasCaputoDerivAt_caputoDerivExact_of_contDiffOn {m a b t : ℝ} {f : ℝ → E}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (hf : ContDiffOn ℝ 1 f (Icc a b)) (ht : t ∈ Ioo a b) :
    HasCaputoDerivAt m a f (caputoDerivExact m a f t) t := by
  have hab : a < b := ht.1.trans ht.2
  have hdf_cont : ContinuousOn (derivWithin f (Icc a b)) (Icc a b) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hdf_eq : ∀ s ∈ Ioo a b, derivWithin f (Icc a b) s = deriv f s := fun s hs ↦
    derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)
  have hdf_int : IntegrableOn (deriv f) (Ioo a b) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp
      (hdf_cont.intervalIntegrable_of_Icc hab.le)).congr_fun hdf_eq measurableSet_Ioo
  have hdf_contAt : ContinuousAt (deriv f) t :=
    (hdf_cont.continuousAt (Icc_mem_nhds ht.1 ht.2)).congr
      (Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) hdf_eq)
  have hcap := hasCaputoDerivAt_of_continuousOn_integrableOn_deriv hm1 ht hf.continuousOn
    (fun s hs ↦ ((hf.contDiffAt (Icc_mem_nhds hs.1 hs.2)).differentiableAt one_ne_zero).hasDerivAt)
    hdf_int hdf_contAt
  rcases hm1.eq_or_lt with rfl | hlt
  · simp only [↓reduceIte] at hcap
    rwa [show caputoDerivExact 1 a f t = deriv f t by
      rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num, caputoDerivExact_natCast 1, iteratedDeriv_one]]
  · have hexact : caputoDerivExact m a f t = riemannLiouvilleIntegral (1 - m) a (deriv f) t := by
      rw [caputoDerivExact_eq_caputoDerivOrder_of_mem_Ioo (m := 1) (by simpa using hm0)
        (by simpa using hlt), caputoDerivOrder_one, caputoDeriv_def]
    simpa [hlt.ne, hexact] using hcap

/-- For $0 < m < 1$, $f \in C^1([a, b])$, and $t \in (a, b)$, the regularized Diethelm–Caputo
derivative coincides with `MeasureTheory.caputoDeriv`. -/
theorem caputoRegularizedDeriv_eq_caputoDeriv {m a b t : ℝ} {f : ℝ → E}
    (hm0 : 0 < m) (hm1 : m < 1) (hf : ContDiffOn ℝ 1 f (Icc a b)) (ht : t ∈ Ioo a b) :
    caputoRegularizedDeriv m a f t = caputoDeriv m a f t := by
  rw [(hasCaputoDerivAt_caputoDerivExact_of_contDiffOn hm0 hm1.le hf ht).caputoRegularizedDeriv,
    caputoDerivExact_eq_caputoDerivOrder_of_mem_Ioo (m := 1) (by simpa using hm0)
      (by simpa using hm1), caputoDerivOrder_one]

/-- For $0 < m \le 1$, $f \in C^1([a, b])$, and $t \in (a, b)$, the regularized Diethelm–Caputo
derivative coincides with `MeasureTheory.caputoDerivExact`. -/
theorem caputoRegularizedDeriv_eq_caputoDerivExact {m a b t : ℝ} {f : ℝ → E}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (hf : ContDiffOn ℝ 1 f (Icc a b)) (ht : t ∈ Ioo a b) :
    caputoRegularizedDeriv m a f t = caputoDerivExact m a f t :=
  (hasCaputoDerivAt_caputoDerivExact_of_contDiffOn hm0 hm1 hf ht).caputoRegularizedDeriv

end CoincidenceAndPower

section PowerRules

/-- Power rule for `MeasureTheory.HasCaputoDerivAt`: for $m \le 1$, $\beta > 0$, and $a < t$,
$s \mapsto (s - a)^\beta$ has regularized Caputo derivative
$\frac{\Gamma(\beta + 1)}{\Gamma(\beta - m + 1)} (t - a)^{\beta - m}$ at $t$. -/
theorem hasCaputoDerivAt_sub_rpow {m β a t : ℝ} (hm1 : m ≤ 1) (hβ : 0 < β) (hat : a < t) :
    HasCaputoDerivAt m a (fun s ↦ (s - a) ^ β)
      (Real.Gamma (β + 1) / Real.Gamma (β - m + 1) * (t - a) ^ (β - m)) t := by
  have hta : 0 < t - a := sub_pos.mpr hat
  have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
  rcases hm1.eq_or_lt with rfl | hlt
  · rw [hasCaputoDerivAt_one_iff]
    refine (((hasDerivAt_id' t).sub_const a).rpow_const (p := β) (Or.inl hta.ne')).congr_deriv ?_
    rw [show β - 1 + 1 = β by ring, Real.Gamma_add_one hβ.ne']; field_simp [hGβ.ne']
  · rw [hasCaputoDerivAt_of_ne_one_iff hlt.ne]
    have h1mβ : 0 < 1 - m + β := by linarith
    have hG3 : 0 < Real.Gamma (β - m + 1) := Real.Gamma_pos_of_pos (by linarith)
    have hbm1 : β - m + 1 ≠ 0 := by linarith
    have hd : HasDerivAt
        (fun y : ℝ ↦ Real.Gamma (β + 1) / Real.Gamma (1 - m + β + 1) * (y - a) ^ (1 - m + β))
        (Real.Gamma (β + 1) / Real.Gamma (β - m + 1) * (t - a) ^ (β - m)) t := by
      refine ((((hasDerivAt_id' t).sub_const a).rpow_const (p := 1 - m + β)
        (Or.inl hta.ne')).const_mul _).congr_deriv ?_
      rw [show 1 - m + β - 1 = β - m by ring,
        Real.Gamma_add_one h1mβ.ne', show 1 - m + β = β - m + 1 by ring]
      field_simp [hbm1, hG3.ne']
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hat] with y (hy : a < y)
    simp only [sub_self, Real.zero_rpow hβ.ne', sub_zero]
    exact riemannLiouvilleIntegral_sub_rpow (sub_pos.mpr hlt) (by linarith : -1 < β) hy

/-- Power rule for `MeasureTheory.caputoRegularizedDeriv`: for $m \le 1$, $\beta > 0$, and $a < t$,
$({}^C D_{a^+}^m (s \mapsto (s - a)^\beta))(t) =
\frac{\Gamma(\beta + 1)}{\Gamma(\beta - m + 1)} (t - a)^{\beta - m}$. -/
theorem caputoRegularizedDeriv_sub_rpow {m β a t : ℝ} (hm1 : m ≤ 1) (hβ : 0 < β) (hat : a < t) :
    caputoRegularizedDeriv m a (fun s ↦ (s - a) ^ β) t =
      Real.Gamma (β + 1) / Real.Gamma (β - m + 1) * (t - a) ^ (β - m) :=
  (hasCaputoDerivAt_sub_rpow hm1 hβ hat).caputoRegularizedDeriv

/-- Self-order power evaluation: for $0 < m \le 1$ and $a < t$,
`HasCaputoDerivAt m a (fun s ↦ (s - a) ^ m) (Real.Gamma (m + 1)) t`. -/
theorem hasCaputoDerivAt_sub_rpow_self {m a t : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (hat : a < t) :
    HasCaputoDerivAt m a (fun s ↦ (s - a) ^ m) (Real.Gamma (m + 1)) t := by
  simpa [sub_self, Real.Gamma_one] using hasCaputoDerivAt_sub_rpow hm1 hm0 hat

/-- Self-order power evaluation: for $0 < m \le 1$ and $a < t$,
`caputoRegularizedDeriv m a (fun s ↦ (s - a) ^ m) t = Real.Gamma (m + 1)`. -/
theorem caputoRegularizedDeriv_sub_rpow_self {m a t : ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (hat : a < t) :
    caputoRegularizedDeriv m a (fun s ↦ (s - a) ^ m) t = Real.Gamma (m + 1) :=
  (hasCaputoDerivAt_sub_rpow_self hm0 hm1 hat).caputoRegularizedDeriv

end PowerRules

/-! ### Volterra Inversion Helper -/

section VolterraInversionHelper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Regularized Caputo–Volterra inversion on $[a, b]$**: on a real Banach space $E$, if
$0 < m \le 1$, $f$ and $g$ are continuous on $[a, b]$, and `HasCaputoDerivAt m a f (g s) s` holds
for all $s \in (a, b)$, then $f(t) = f(a) + (I_{a^+}^m g)(t)$ for all $t \in [a, b]$. -/
theorem eq_add_riemannLiouvilleIntegral_of_hasCaputoDerivAt {m a b : ℝ} {f g : ℝ → E}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (hf_cont : ContinuousOn f (Icc a b))
    (hg_cont : ContinuousOn g (Icc a b)) (hcap : ∀ s ∈ Ioo a b, HasCaputoDerivAt m a f (g s) s) :
    ∀ t ∈ Icc a b, f t = f a + riemannLiouvilleIntegral m a g t := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl | hat
  · simp
  · have hab : a < b := hat.trans_le ht.2
    have hg_int : IntegrableOn g (Ioo a b) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp
        (hg_cont.intervalIntegrable_of_Icc hab.le)
    rcases hm1.eq_or_lt with rfl | hlt
    · rw [riemannLiouvilleIntegral_one, setIntegral_Ioo_deriv_eq_sub hf_cont
        (fun s hs ↦ hasCaputoDerivAt_one_iff.mp (hcap s hs)) hg_int ht, add_sub_cancel]
    · let F : ℝ → E := riemannLiouvilleIntegral (1 - m) a (fun s ↦ f s - f a)
      have hF_cont : ContinuousOn F (Icc a b) :=
        continuousOn_riemannLiouvilleIntegral (sub_pos.mpr hlt) hab.le
          (hf_cont.sub continuousOn_const)
      have hF_eq : ∀ y ∈ Icc a b, F y = riemannLiouvilleIntegral 1 a g y := fun y hy ↦ by
        rw [riemannLiouvilleIntegral_one, setIntegral_Ioo_deriv_eq_sub hF_cont
          (fun s hs ↦ (hasCaputoDerivAt_of_ne_one_iff hlt.ne).mp (hcap s hs)) hg_int hy,
          show F a = 0 from riemannLiouvilleIntegral_same _ _ _, sub_zero]
      let h : ℝ → E := fun s ↦ (f s - f a) - riemannLiouvilleIntegral m a g s
      have hh_cont : ContinuousOn h (Icc a b) :=
        (hf_cont.sub continuousOn_const).sub
          (continuousOn_riemannLiouvilleIntegral hm0 hab.le hg_cont)
      have hh_int1 : ∀ y ∈ Icc a b, riemannLiouvilleIntegral 1 a h y = 0 := fun y hy ↦ by
        have hsemi := riemannLiouvilleIntegral_riemannLiouvilleIntegral hm0 (sub_pos.mpr hlt)
          hh_cont hy
        rw [add_sub_cancel] at hsemi; rw [← hsemi]
        have hzero_on : ∀ u ∈ Ioo a y, riemannLiouvilleIntegral (1 - m) a h u = 0 := fun u hu ↦ by
          have hu_ab : u ∈ Icc a b := ⟨hu.1.le, hu.2.le.trans hy.2⟩
          let f₀ : ℝ → E := fun s ↦ f s - f a
          have hf0_i : RiemannLiouvilleIntegrable (1 - m) a f₀ u :=
            ContinuousOn.riemannLiouvilleIntegrable (sub_pos.mpr hlt)
              ((hf_cont.sub continuousOn_const).mono (Icc_subset_Icc_right hu_ab.2))
          have hIg_i : RiemannLiouvilleIntegrable (1 - m) a (riemannLiouvilleIntegral m a g) u :=
            ContinuousOn.riemannLiouvilleIntegrable (sub_pos.mpr hlt)
              ((continuousOn_riemannLiouvilleIntegral hm0 hab.le hg_cont).mono
                (Icc_subset_Icc_right hu_ab.2))
          change riemannLiouvilleIntegral (1 - m) a (f₀ - riemannLiouvilleIntegral m a g) u = 0
          rw [riemannLiouvilleIntegral_sub hf0_i hIg_i,
            riemannLiouvilleIntegral_riemannLiouvilleIntegral (sub_pos.mpr hlt) hm0 hg_cont hu_ab,
            sub_add_cancel]
          exact sub_eq_zero.mpr (hF_eq u hu_ab)
        rw [riemannLiouvilleIntegral_congr (g := (0 : ℝ → E)) hzero_on,
          riemannLiouvilleIntegral_zero]
      have hsub : Icc a b ⊆ {s ∈ Icc a b | h s = 0} := by
        conv_lhs => rw [← closure_Ioo hab.ne]
        refine closure_minimal (fun s hs ↦ ⟨Ioo_subset_Icc_self hs, ?_⟩)
          (hh_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
        exact (hasDerivAt_rlIntegral_one' hh_cont hs).unique <|
          (hasDerivAt_const s (0 : E)).congr_of_eventuallyEq (by
            filter_upwards [Ioo_mem_nhds hs.1 hs.2] with y hy
            exact hh_int1 y (Ioo_subset_Icc_self hy))
      have hht : h t = 0 := (hsub ht).2; dsimp only [h] at hht
      rwa [sub_eq_zero, sub_eq_iff_eq_add'] at hht

end VolterraInversionHelper

end PaperLib.MeasureTheory

namespace PaperLib.ODE

open PaperLib.MeasureTheory

/-! ### Caputo IVP Solution Predicates and Diethelm Volterra Equivalence -/

section IVPDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Solution predicate on a compact horizon $[t_0, T]$ for the Caputo initial value problem
$({}^C D_{t_0^+}^m x)(t) = F(t, x(t))$ with $x(t_0) = x_0$. -/
@[expose] def IsCaputoIVPSolOn (m : ℝ) (F : ℝ → E → E) (t₀ T : ℝ) (x₀ : E) (x : ℝ → E) : Prop :=
  ContinuousOn x (Icc t₀ T) ∧ x t₀ = x₀ ∧
    ∀ t ∈ Ioo t₀ T, HasCaputoDerivAt m t₀ x (F t (x t)) t

/-- Definitional unfolding of `PaperLib.ODE.IsCaputoIVPSolOn`. -/
lemma isCaputoIVPSolOn_def (m : ℝ) (F : ℝ → E → E) (t₀ T : ℝ) (x₀ : E) (x : ℝ → E) :
    IsCaputoIVPSolOn m F t₀ T x₀ x =
      (ContinuousOn x (Icc t₀ T) ∧ x t₀ = x₀ ∧
        ∀ t ∈ Ioo t₀ T, HasCaputoDerivAt m t₀ x (F t (x t)) t) := rfl

@[grind =] theorem isCaputoIVPSolOn_iff {m : ℝ} {F : ℝ → E → E} {t₀ T : ℝ} {x₀ : E}
    {x : ℝ → E} :
    IsCaputoIVPSolOn m F t₀ T x₀ x ↔
      ContinuousOn x (Icc t₀ T) ∧ x t₀ = x₀ ∧
        ∀ t ∈ Ioo t₀ T, HasCaputoDerivAt m t₀ x (F t (x t)) t := Iff.rfl

/-- Compact-interval continuity projection of `PaperLib.ODE.IsCaputoIVPSolOn`. -/
theorem IsCaputoIVPSolOn.continuousOn {m : ℝ} {F : ℝ → E → E} {t₀ T : ℝ} {x₀ : E} {x : ℝ → E}
    (h : IsCaputoIVPSolOn m F t₀ T x₀ x) : ContinuousOn x (Icc t₀ T) := h.1

/-- Initial-condition projection of `PaperLib.ODE.IsCaputoIVPSolOn`. -/
theorem IsCaputoIVPSolOn.init {m : ℝ} {F : ℝ → E → E} {t₀ T : ℝ} {x₀ : E} {x : ℝ → E}
    (h : IsCaputoIVPSolOn m F t₀ T x₀ x) : x t₀ = x₀ := h.2.1

/-- Interior pointwise `HasCaputoDerivAt` projection of `PaperLib.ODE.IsCaputoIVPSolOn`. -/
theorem IsCaputoIVPSolOn.hasCaputoDerivAt {m : ℝ} {F : ℝ → E → E} {t₀ T : ℝ} {x₀ : E} {x : ℝ → E}
    (h : IsCaputoIVPSolOn m F t₀ T x₀ x) {t : ℝ} (ht : t ∈ Ioo t₀ T) :
    HasCaputoDerivAt m t₀ x (F t (x t)) t := h.2.2 t ht

/-- Pointwise differential equation evaluation `caputoRegularizedDeriv m t₀ x t = F t (x t)` on
`(t₀, T)` from `PaperLib.ODE.IsCaputoIVPSolOn`. -/
theorem IsCaputoIVPSolOn.caputoRegularizedDeriv {m : ℝ} {F : ℝ → E → E} {t₀ T : ℝ} {x₀ : E}
    {x : ℝ → E} (h : IsCaputoIVPSolOn m F t₀ T x₀ x) {t : ℝ} (ht : t ∈ Ioo t₀ T) :
    caputoRegularizedDeriv m t₀ x t = F t (x t) :=
  (h.hasCaputoDerivAt ht).caputoRegularizedDeriv

/-- Horizon restriction for `PaperLib.ODE.IsCaputoIVPSolOn` whenever $T_1 \le T$. -/
theorem IsCaputoIVPSolOn.mono {m : ℝ} {F : ℝ → E → E} {t₀ T₁ T : ℝ} {x₀ : E} {x : ℝ → E}
    (h : IsCaputoIVPSolOn m F t₀ T x₀ x) (hT : T₁ ≤ T) :
    IsCaputoIVPSolOn m F t₀ T₁ x₀ x :=
  ⟨h.continuousOn.mono (Icc_subset_Icc_right hT), h.init,
    fun _ ht ↦ h.hasCaputoDerivAt ⟨ht.1, ht.2.trans_le hT⟩⟩

/-- Global forward-ray solution predicate on $[t_0, \infty)$ for the Caputo initial value problem
$({}^C D_{t_0^+}^m x)(t) = F(t, x(t))$ with $x(t_0) = x_0$. -/
@[expose] def IsCaputoIVPSolIci (m : ℝ) (F : ℝ → E → E) (t₀ : ℝ) (x₀ : E) (x : ℝ → E) : Prop :=
  ContinuousOn x (Ici t₀) ∧ x t₀ = x₀ ∧
    ∀ t ∈ Ioi t₀, HasCaputoDerivAt m t₀ x (F t (x t)) t

/-- Definitional unfolding of `PaperLib.ODE.IsCaputoIVPSolIci`. -/
lemma isCaputoIVPSolIci_def (m : ℝ) (F : ℝ → E → E) (t₀ : ℝ) (x₀ : E) (x : ℝ → E) :
    IsCaputoIVPSolIci m F t₀ x₀ x =
      (ContinuousOn x (Ici t₀) ∧ x t₀ = x₀ ∧
        ∀ t ∈ Ioi t₀, HasCaputoDerivAt m t₀ x (F t (x t)) t) := rfl

@[grind =] theorem isCaputoIVPSolIci_iff {m : ℝ} {F : ℝ → E → E} {t₀ : ℝ} {x₀ : E}
    {x : ℝ → E} :
    IsCaputoIVPSolIci m F t₀ x₀ x ↔
      ContinuousOn x (Ici t₀) ∧ x t₀ = x₀ ∧
        ∀ t ∈ Ioi t₀, HasCaputoDerivAt m t₀ x (F t (x t)) t := Iff.rfl

/-- Ray continuity projection of `ODE.IsCaputoIVPSolIci`. -/
theorem IsCaputoIVPSolIci.continuousOn {m : ℝ} {F : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {x : ℝ → E}
    (h : IsCaputoIVPSolIci m F t₀ x₀ x) : ContinuousOn x (Ici t₀) := h.1

/-- Initial-condition projection of `ODE.IsCaputoIVPSolIci`. -/
theorem IsCaputoIVPSolIci.init {m : ℝ} {F : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {x : ℝ → E}
    (h : IsCaputoIVPSolIci m F t₀ x₀ x) : x t₀ = x₀ := h.2.1

/-- Interior pointwise `HasCaputoDerivAt` projection of `ODE.IsCaputoIVPSolIci`. -/
theorem IsCaputoIVPSolIci.hasCaputoDerivAt {m : ℝ} {F : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {x : ℝ → E}
    (h : IsCaputoIVPSolIci m F t₀ x₀ x) {t : ℝ} (ht : t ∈ Ioi t₀) :
    HasCaputoDerivAt m t₀ x (F t (x t)) t := h.2.2 t ht

/-- Pointwise differential equation evaluation `caputoRegularizedDeriv m t₀ x t = F t (x t)` on
`(t₀, ∞)` from `ODE.IsCaputoIVPSolIci`. -/
theorem IsCaputoIVPSolIci.caputoRegularizedDeriv {m : ℝ} {F : ℝ → E → E} {t₀ : ℝ} {x₀ : E}
    {x : ℝ → E} (h : IsCaputoIVPSolIci m F t₀ x₀ x) {t : ℝ} (ht : t ∈ Ioi t₀) :
    caputoRegularizedDeriv m t₀ x t = F t (x t) :=
  (h.hasCaputoDerivAt ht).caputoRegularizedDeriv

/-- Restriction of a forward-ray Caputo IVP solution to any compact horizon $[t_0, T]$. -/
theorem IsCaputoIVPSolIci.isCaputoIVPSolOn {m : ℝ} {F : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {x : ℝ → E}
    (h : IsCaputoIVPSolIci m F t₀ x₀ x) (T : ℝ) :
    IsCaputoIVPSolOn m F t₀ T x₀ x :=
  ⟨h.continuousOn.mono Icc_subset_Ici_self, h.init, fun _ ht ↦ h.hasCaputoDerivAt ht.1⟩

/-- Equivalence between `ODE.IsCaputoIVPSolIci` on $[t_0, \infty)$ and `ODE.IsCaputoIVPSolOn` on
every finite horizon $T > t_0$. -/
theorem isCaputoIVPSolIci_iff_forall_isCaputoIVPSolOn {m : ℝ} {F : ℝ → E → E} {t₀ : ℝ} {x₀ : E}
    {x : ℝ → E} :
    IsCaputoIVPSolIci m F t₀ x₀ x ↔ ∀ T > t₀, IsCaputoIVPSolOn m F t₀ T x₀ x := by
  refine ⟨fun h T _ ↦ h.isCaputoIVPSolOn T, fun hall ↦ ?_⟩
  have h1 := hall (t₀ + 1) (by linarith)
  refine ⟨?_, h1.init, fun t (ht : t₀ < t) ↦ (hall (t + 1) (by linarith)).hasCaputoDerivAt
    ⟨ht, by linarith⟩⟩
  intro t (ht : t₀ ≤ t)
  refine ((hall (t + 1) (by linarith)).continuousOn t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin ?_
  exact Filter.mem_inf_iff_superset.mpr ⟨Iio (t + 1), Iio_mem_nhds (by linarith), Ici t₀,
    Filter.mem_principal_self _, fun _ hs ↦ ⟨hs.2, hs.1.le⟩⟩

end IVPDefs

section VolterraEquivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Forward Diethelm–Volterra representation on $[t_0, T]$**: on a real Banach space $E$, for
$0 < m \le 1$, any solution of `ODE.IsCaputoIVPSolOn m F t₀ T x₀ x` with continuous composite
vector field $s \mapsto F(s, x(s))$ on $[t_0, T]$ satisfies the fractional Volterra integral
equation $x(t) = x_0 + (I_{t_0^+}^m (s \mapsto F(s, x(s))))(t)$ for all $t \in [t_0, T]$. -/
theorem IsCaputoIVPSolOn.eq_add_riemannLiouvilleIntegral {m t₀ T : ℝ} {F : ℝ → E → E} {x₀ : E}
    {x : ℝ → E} (hm0 : 0 < m) (hm1 : m ≤ 1)
    (hF_cont : ContinuousOn (fun s ↦ F s (x s)) (Icc t₀ T))
    (hsol : IsCaputoIVPSolOn m F t₀ T x₀ x) :
    ∀ t ∈ Icc t₀ T, x t = x₀ + riemannLiouvilleIntegral m t₀ (fun s ↦ F s (x s)) t := by
  intro t ht; rw [← hsol.init]
  exact eq_add_riemannLiouvilleIntegral_of_hasCaputoDerivAt hm0 hm1 hsol.continuousOn hF_cont
    (fun _ hs ↦ hsol.hasCaputoDerivAt hs) t ht

/-- **Reverse Diethelm–Volterra theorem on $[t_0, T]$**: on a real Banach space $E$, for
$0 < m \le 1$ and $t_0 \le T$, if $s \mapsto F(s, x(s))$ is continuous on $[t_0, T]$ and
$x(t) = x_0 + (I_{t_0^+}^m (s \mapsto F(s, x(s))))(t)$ holds for all $t \in [t_0, T]$, then
`ODE.IsCaputoIVPSolOn m F t₀ T x₀ x` holds. -/
theorem isCaputoIVPSolOn_of_volterra {m t₀ T : ℝ} {F : ℝ → E → E} {x₀ : E} {x : ℝ → E}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (ht₀T : t₀ ≤ T)
    (hF_cont : ContinuousOn (fun s ↦ F s (x s)) (Icc t₀ T))
    (hvolt : ∀ t ∈ Icc t₀ T, x t = x₀ + riemannLiouvilleIntegral m t₀ (fun s ↦ F s (x s)) t) :
    IsCaputoIVPSolOn m F t₀ T x₀ x := by
  let g : ℝ → E := fun s ↦ F s (x s)
  have hx_cont : ContinuousOn x (Icc t₀ T) :=
    (continuousOn_const.add (continuousOn_riemannLiouvilleIntegral hm0 ht₀T hF_cont)).congr hvolt
  have hx_init : x t₀ = x₀ := by simp [hvolt t₀ ⟨le_rfl, ht₀T⟩]
  refine ⟨hx_cont, hx_init, fun t ht ↦ ?_⟩
  have hg_deriv : HasDerivAt (riemannLiouvilleIntegral 1 t₀ g) (g t) t := by
    refine (intervalIntegral.integral_hasDerivAt_right
      ((hF_cont.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
      ((hF_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hF_cont.continuousAt (Icc_mem_nhds ht.1 ht.2))).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
    rw [riemannLiouvilleIntegral_one, intervalIntegral.integral_of_le hy.1.le,
      integral_Ioc_eq_integral_Ioo]
  rcases hm1.eq_or_lt with rfl | hlt
  · rw [hasCaputoDerivAt_one_iff]
    refine ((hasDerivAt_const t x₀).add hg_deriv).congr_deriv (zero_add _) |>.congr_of_eventuallyEq
      (by filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy using hvolt y (Ioo_subset_Icc_self hy))
  · rw [hasCaputoDerivAt_of_ne_one_iff hlt.ne]
    refine hg_deriv.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
    have hcongr : riemannLiouvilleIntegral (1 - m) t₀ (fun s ↦ x s - x t₀) y =
        riemannLiouvilleIntegral (1 - m) t₀ (riemannLiouvilleIntegral m t₀ g) y :=
      riemannLiouvilleIntegral_congr fun s hs ↦ by
        rw [hvolt s ⟨hs.1.le, hs.2.le.trans hy.2.le⟩, hx_init, add_sub_cancel_left]
    rw [hcongr, riemannLiouvilleIntegral_riemannLiouvilleIntegral (sub_pos.mpr hlt) hm0 hF_cont
      (Ioo_subset_Icc_self hy), sub_add_cancel]

/-- **Diethelm's bidirectional Volterra equivalence on $[t_0, T]$**: on a real Banach space $E$,
for $0 < m \le 1$, $t_0 \le T$, and $s \mapsto F(s, x(s))$ continuous on $[t_0, T]$,
`ODE.IsCaputoIVPSolOn m F t₀ T x₀ x` is equivalent to continuity of $x$ on $[t_0, T]$ together with
the Volterra integral equation $x(t) = x_0 + (I_{t_0^+}^m (s \mapsto F(s, x(s))))(t)$ on
$[t_0, T]$. -/
theorem isCaputoIVPSolOn_iff_volterra {m t₀ T : ℝ} {F : ℝ → E → E} {x₀ : E} {x : ℝ → E}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (ht₀T : t₀ ≤ T)
    (hF_cont : ContinuousOn (fun s ↦ F s (x s)) (Icc t₀ T)) :
    IsCaputoIVPSolOn m F t₀ T x₀ x ↔
      ContinuousOn x (Icc t₀ T) ∧
        ∀ t ∈ Icc t₀ T, x t = x₀ + riemannLiouvilleIntegral m t₀ (fun s ↦ F s (x s)) t :=
  ⟨fun h ↦ ⟨h.continuousOn, h.eq_add_riemannLiouvilleIntegral hm0 hm1 hF_cont⟩,
    fun h ↦ isCaputoIVPSolOn_of_volterra hm0 hm1 ht₀T hF_cont h.2⟩

/-- **Forward Diethelm–Volterra representation on $[t_0, \infty)$**: on a real Banach space $E$,
for $0 < m \le 1$, any solution of `ODE.IsCaputoIVPSolIci m F t₀ x₀ x` with continuous composite
vector field $s \mapsto F(s, x(s))$ on $[t_0, \infty)$ satisfies
$x(t) = x_0 + (I_{t_0^+}^m (s \mapsto F(s, x(s))))(t)$ for all $t \ge t_0$. -/
theorem IsCaputoIVPSolIci.eq_add_riemannLiouvilleIntegral {m t₀ : ℝ} {F : ℝ → E → E} {x₀ : E}
    {x : ℝ → E} (hm0 : 0 < m) (hm1 : m ≤ 1)
    (hF_cont : ContinuousOn (fun s ↦ F s (x s)) (Ici t₀))
    (hsol : IsCaputoIVPSolIci m F t₀ x₀ x) :
    ∀ t ∈ Ici t₀, x t = x₀ + riemannLiouvilleIntegral m t₀ (fun s ↦ F s (x s)) t := fun t ht ↦
  (hsol.isCaputoIVPSolOn (t + 1)).eq_add_riemannLiouvilleIntegral hm0 hm1
    (hF_cont.mono Icc_subset_Ici_self) t ⟨ht, by linarith⟩

/-- **Reverse Diethelm–Volterra theorem on $[t_0, \infty)$**: on a real Banach space $E$, for
$0 < m \le 1$, if $s \mapsto F(s, x(s))$ is continuous on $[t_0, \infty)$ and
$x(t) = x_0 + (I_{t_0^+}^m (s \mapsto F(s, x(s))))(t)$ holds for all $t \ge t_0$, then
`ODE.IsCaputoIVPSolIci m F t₀ x₀ x` holds. -/
theorem isCaputoIVPSolIci_of_volterra {m t₀ : ℝ} {F : ℝ → E → E} {x₀ : E} {x : ℝ → E}
    (hm0 : 0 < m) (hm1 : m ≤ 1)
    (hF_cont : ContinuousOn (fun s ↦ F s (x s)) (Ici t₀))
    (hvolt : ∀ t ∈ Ici t₀, x t = x₀ + riemannLiouvilleIntegral m t₀ (fun s ↦ F s (x s)) t) :
    IsCaputoIVPSolIci m F t₀ x₀ x :=
  isCaputoIVPSolIci_iff_forall_isCaputoIVPSolOn.mpr fun _ hT ↦
    isCaputoIVPSolOn_of_volterra hm0 hm1 hT.le (hF_cont.mono Icc_subset_Ici_self)
      fun t ht ↦ hvolt t ht.1

/-- **Diethelm's bidirectional Volterra equivalence on $[t_0, \infty)$**: on a real Banach space
$E$, for $0 < m \le 1$ and $s \mapsto F(s, x(s))$ continuous on $[t_0, \infty)$,
`ODE.IsCaputoIVPSolIci m F t₀ x₀ x` is equivalent to continuity of $x$ on $[t_0, \infty)$ together
with $x(t) = x_0 + (I_{t_0^+}^m (s \mapsto F(s, x(s))))(t)$ for all $t \ge t_0$. -/
theorem isCaputoIVPSolIci_iff_volterra {m t₀ : ℝ} {F : ℝ → E → E} {x₀ : E} {x : ℝ → E}
    (hm0 : 0 < m) (hm1 : m ≤ 1)
    (hF_cont : ContinuousOn (fun s ↦ F s (x s)) (Ici t₀)) :
    IsCaputoIVPSolIci m F t₀ x₀ x ↔
      ContinuousOn x (Ici t₀) ∧
        ∀ t ∈ Ici t₀, x t = x₀ + riemannLiouvilleIntegral m t₀ (fun s ↦ F s (x s)) t :=
  ⟨fun h ↦ ⟨h.continuousOn, h.eq_add_riemannLiouvilleIntegral hm0 hm1 hF_cont⟩,
    fun h ↦ isCaputoIVPSolIci_of_volterra hm0 hm1 hF_cont h.2⟩

end VolterraEquivalence

end PaperLib.ODE
