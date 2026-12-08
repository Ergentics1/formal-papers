module

public import PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov.HolderOscillation
public import PaperLib.Geometry.CurvatureFlow.LagrangianConcavity

import PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov.InitialGluing
import PaperLib.Geometry.CurvatureFlow.LagrangianQuadraticPotential
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Scale-Invariant Evans–Krylov Oscillation Contraction for Potential Lagrangian Flow

This module establishes homogeneous linearized parabolic supersolution inequalities and the
scale-invariant Evans–Krylov oscillation contraction estimate under standard Lean axioms for smooth
convex solutions of $\partial_t w(x, t) = \Theta(D^2_x w(x, t)) - \Theta_0$:
1. **Homogeneous linearized supersolutions**: negated second spatial finite differences and shifted
   time derivatives solve homogeneous linearized parabolic inequalities with zero drift and error.
2. **Scale-invariant oscillation contraction**: positive rank-one cone decomposition, parabolic
   weak Harnack, and sending $h \to 0^+$ give $\eta \in (0, 1)$ contracting oscillation at every
   radius $r > 0$.
3. **Planar witness on `Fin 2`**: verification on the anisotropic potential with Hessian
   $\mathrm{diag}(1, 2)$.

## Main declarations

- `CurvatureFlow.second_diff_supersol_lagrangian`, `CurvatureFlow.time_deriv_supersol_lagrangian`,
  `CurvatureFlow.exists_homogeneous_lagrangian_osc_contraction`,
  `CurvatureFlow.second_diff_supersol_lagrangian_fin2_witness`.
-/

public section

noncomputable section

namespace CurvatureFlow

open Filter Function Matrix MeasureTheory Metric Set Topology TauCeti
open PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov
open scoped ContDiff Matrix.Norms.Elementwise RealInnerProductSpace

section OscillationContraction

variable {n : ℕ}

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

private lemma natCast_le_infty_osc (k : ℕ) : (k : WithTop ℕ∞) ≤ ∞ := by simp

private lemma continuous_finset_sum_osc {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact continuous_const
  | insert a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x from
      funext fun _ ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma rpow_add_le_of_le_one {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp0 : 0 < p) (hp1 : p ≤ 1) : (a + b) ^ p ≤ a ^ p + b ^ p := by
  rcases ha.eq_or_lt with rfl | ha'; · simp [Real.zero_rpow hp0.ne']
  rcases hb.eq_or_lt with rfl | hb'; · simp [Real.zero_rpow hp0.ne']
  have hab : 0 < a + b := add_pos ha' hb'
  have h1 : a / (a + b) ≤ (a / (a + b)) ^ p := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
      (div_pos ha' hab) ((div_le_one hab).mpr (by linarith)) hp1
  have h2 : b / (a + b) ≤ (b / (a + b)) ^ p := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
      (div_pos hb' hab) ((div_le_one hab).mpr (by linarith)) hp1
  have hsum : 1 ≤ (a / (a + b)) ^ p + (b / (a + b)) ^ p := by
    linarith [show a / (a + b) + b / (a + b) = 1 by rw [← add_div, div_self hab.ne']]
  rwa [Real.div_rpow ha hab.le, Real.div_rpow hb hab.le, ← add_div,
    one_le_div (Real.rpow_pos_of_pos hab p)] at hsum

private lemma rpow_finset_sum_le_of_le_one {ι : Type*} (s : Finset ι) {f : ι → ℝ} {p : ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (∑ i ∈ s, f i) ^ p ≤ ∑ i ∈ s, (f i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hp0.ne']
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (rpow_add_le_of_le_one (hf a (Finset.mem_insert_self a s))
      (Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) hp0 hp1).trans
      (add_le_add le_rfl (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma sum_rpow_le_card_rpow {K : ℕ} (hK : 0 < K) {f : Fin K → ℝ} {q : ℝ}
    (hf : ∀ i, 0 ≤ f i) (hq : 0 < q) :
    (∑ i : Fin K, f i) ^ q ≤ (K : ℝ) ^ q * ∑ i : Fin K, (f i) ^ q := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ f ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  have hle : ∑ i : Fin K, f i ≤ (K : ℝ) * f i₀ :=
    (Finset.sum_le_sum fun i hi ↦ hi₀ i hi).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
  calc (∑ i : Fin K, f i) ^ q
      ≤ ((K : ℝ) * f i₀) ^ q := Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ hf i) hle hq.le
    _ = (K : ℝ) ^ q * (f i₀) ^ q := Real.mul_rpow (Nat.cast_nonneg K) (hf i₀)
    _ ≤ (K : ℝ) ^ q * ∑ i : Fin K, (f i) ^ q := mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun i _ ↦ Real.rpow_nonneg (hf i) q) (Finset.mem_univ i₀))
        (Real.rpow_nonneg (Nat.cast_nonneg K) q)

private lemma add_rpow_le_two_rpow_mul {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 < q) :
    (a + b) ^ q ≤ (2 : ℝ) ^ q * (a ^ q + b ^ q) := by
  have hmax : (max a b) ^ q ≤ a ^ q + b ^ q := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith [Real.rpow_nonneg ha q]
    · rw [max_eq_left h]; linarith [Real.rpow_nonneg hb q]
  calc (a + b) ^ q ≤ (2 * max a b) ^ q :=
        Real.rpow_le_rpow (add_nonneg ha hb) (by linarith [le_max_left a b, le_max_right a b]) hq.le
    _ = (2 : ℝ) ^ q * (max a b) ^ q := Real.mul_rpow (by norm_num) (le_max_of_le_left ha)
    _ ≤ (2 : ℝ) ^ q * (a ^ q + b ^ q) := mul_le_mul_of_nonneg_left hmax (by positivity)

private lemma hessianMatrix_comp_shift {f : Euc n → ℝ} {x a : Euc n} :
    TauCeti.PDE.hessianMatrix (fun y ↦ f (y + a)) x = TauCeti.PDE.hessianMatrix f (x + a) := by
  ext i j; simp only [TauCeti.PDE.hessianMatrix_apply]
  rw [show fderiv ℝ (fun y ↦ f (y + a)) = fun y ↦ fderiv ℝ f (y + a) from
    funext fun _ ↦ fderiv_comp_add_right a, fderiv_comp_add_right a]

/-- Homogeneous linearized parabolic supersolution inequality for the negated second spatial finite
difference $v(y, s) = M_k - h^{-2}(w(y + h e, s) + w(y - h e, s) - 2 w(y, s))$ when $w$ solves
$\partial_t w = \Theta(D^2 w) - \Theta_0$ with positive-semidefinite spatial Hessians. -/
theorem second_diff_supersol_lagrangian {w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x e : EuclideanSpace ℝ (Fin n)} {t h M_k Θ₀ : ℝ} (hh : 0 < h)
    (hw0 : ContDiffAt ℝ ∞ (Function.uncurry w) (x, t))
    (hwp : ContDiffAt ℝ ∞ (Function.uncurry w) (x + h • e, t))
    (hwm : ContDiffAt ℝ ∞ (Function.uncurry w) (x - h • e, t))
    (hpsd0 : (TauCeti.PDE.hessianMatrix (fun y ↦ w y t) x).PosSemidef)
    (hpsdp : (TauCeti.PDE.hessianMatrix (fun y ↦ w y t) (x + h • e)).PosSemidef)
    (hpsdm : (TauCeti.PDE.hessianMatrix (fun y ↦ w y t) (x - h • e)).PosSemidef)
    (hpde0 : deriv (w x) t =
      lagrangianHessianAngle (TauCeti.PDE.hessianMatrix (fun y ↦ w y t) x) - Θ₀)
    (hpdep : deriv (w (x + h • e)) t =
      lagrangianHessianAngle (TauCeti.PDE.hessianMatrix (fun y ↦ w y t) (x + h • e)) - Θ₀)
    (hpdem : deriv (w (x - h • e)) t =
      lagrangianHessianAngle (TauCeti.PDE.hessianMatrix (fun y ↦ w y t) (x - h • e)) - Θ₀) :
    let R₀ := TauCeti.PDE.hessianMatrix (fun y ↦ w y t) x
    let A₀ : Matrix (Fin n) (Fin n) ℝ := (1 + R₀ ^ 2)⁻¹
    let v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y s ↦
      M_k - (w (y + h • e) s + w (y - h • e) s - 2 * w y s) / h ^ 2
    0 ≤ deriv (v x) t -
      (∑ i : Fin n, ∑ j : Fin n, A₀ i j * TauCeti.PDE.hessianMatrix (fun y ↦ v y t) x i j) -
      ⟪(0 : EuclideanSpace ℝ (Fin n)), gradient (fun y ↦ v y t) x⟫ := by
  intro R₀ A₀ v
  let R_p := TauCeti.PDE.hessianMatrix (fun y ↦ w y t) (x + h • e)
  let R_m := TauCeti.PDE.hessianMatrix (fun y ↦ w y t) (x - h • e)
  have hHs : (R_p + R_m - (2 : ℝ) • R₀).IsSymm :=
    ((isHermitian_iff_isSymm.mp hpsdp.isHermitian).add
      (isHermitian_iff_isSymm.mp hpsdm.isHermitian)).sub
      ((isHermitian_iff_isSymm.mp hpsd0.isHermitian).smul 2)
  have hconc_p := lagrangianHessianAngle_sub_le_trace_of_posSemidef hpsd0 hpsdp
  have hconc_m := lagrangianHessianAngle_sub_le_trace_of_posSemidef hpsd0 hpsdm
  have hdt_ineq : deriv (w (x + h • e)) t + deriv (w (x - h • e)) t - 2 * deriv (w x) t ≤
      ∑ i : Fin n, ∑ j : Fin n, A₀ i j * (R_p + R_m - (2 : ℝ) • R₀) i j := by
    have htr : (A₀ * (R_p - R₀)).trace + (A₀ * (R_m - R₀)).trace =
        ∑ i : Fin n, ∑ j : Fin n, A₀ i j * (R_p + R_m - (2 : ℝ) • R₀) i j := by
      rw [← Matrix.trace_add, ← Matrix.mul_add, show R_p - R₀ + (R_m - R₀) =
        R_p + R_m - (2 : ℝ) • R₀ by ext; simp [smul_eq_mul]; ring, Matrix.trace]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Matrix.diag_apply, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [show (R_p + R_m - (2 : ℝ) • R₀) j i = (R_p + R_m - (2 : ℝ) • R₀) i j from
            congrFun (congrFun hHs.eq i) j]
    rw [hpdep, hpdem, hpde0]; linarith
  have hd0 : DifferentiableAt ℝ (w x) t :=
    (hw0.comp t (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have hdp : DifferentiableAt ℝ (w (x + h • e)) t :=
    (hwp.comp t (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have hdm : DifferentiableAt ℝ (w (x - h • e)) t :=
    (hwm.comp t (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have hv_dt : deriv (v x) t =
      -(deriv (w (x + h • e)) t + deriv (w (x - h • e)) t - 2 * deriv (w x) t) / h ^ 2 := by
    have h1 : HasDerivAt (v x) (0 - (deriv (w (x + h • e)) t +
        deriv (w (x - h • e)) t - 2 * deriv (w x) t) / h ^ 2) t := by
      convert (hasDerivAt_const t M_k).sub (((hdp.hasDerivAt.add hdm.hasDerivAt).sub
        (hd0.hasDerivAt.const_mul 2)).div_const (h ^ 2)) using 1
    rw [h1.deriv]; ring
  have hcd0 : ContDiffAt ℝ 2 (fun y ↦ w y t) x :=
    (hw0.comp x (contDiffAt_id.prodMk contDiffAt_const)).of_le (natCast_le_infty_osc 2)
  have hcdp : ContDiffAt ℝ 2 (fun y ↦ w (y + h • e) t) x :=
    ((hwp.comp (x + h • e) (contDiffAt_id.prodMk contDiffAt_const)).of_le
      (natCast_le_infty_osc 2)).comp x (contDiffAt_id.add contDiffAt_const)
  have hcdm : ContDiffAt ℝ 2 (fun y ↦ w (y - h • e) t) x :=
    ((hwm.comp (x - h • e) (contDiffAt_id.prodMk contDiffAt_const)).of_le
      (natCast_le_infty_osc 2)).comp x (contDiffAt_id.sub contDiffAt_const)
  have hv_hess : TauCeti.PDE.hessianMatrix (fun y ↦ v y t) x =
      (-(h ^ 2)⁻¹) • (R_p + R_m - (2 : ℝ) • R₀) := by
    have hcd_sum : ContDiffAt ℝ 2 ((fun y ↦ w (y + h • e) t) + (fun y ↦ w (y - h • e) t)) x :=
      hcdp.add hcdm
    have hcd_m2 : ContDiffAt ℝ 2 ((-2 : ℝ) • (fun y ↦ w y t)) x := hcd0.const_smul (-2 : ℝ)
    have hcd_comb : ContDiffAt ℝ 2
        ((-(h ^ 2)⁻¹) • (((fun y ↦ w (y + h • e) t) + (fun y ↦ w (y - h • e) t)) +
          (-2 : ℝ) • (fun y ↦ w y t))) x := (hcd_sum.add hcd_m2).const_smul (-(h ^ 2)⁻¹)
    have hminus : TauCeti.PDE.hessianMatrix (fun y ↦ w (y - h • e) t) x = R_m := by
      rw [show (fun y ↦ w (y - h • e) t) = fun y ↦ w (y + -(h • e)) t by
        funext y; simp [sub_eq_add_neg],
        hessianMatrix_comp_shift (f := fun y ↦ w y t), ← sub_eq_add_neg]
    rw [show (fun y ↦ v y t) = (fun _ ↦ M_k) + (-(h ^ 2)⁻¹) •
        (((fun y ↦ w (y + h • e) t) + (fun y ↦ w (y - h • e) t)) + (-2 : ℝ) • (fun y ↦ w y t)) by
        funext y; simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring,
      TauCeti.PDE.hessianMatrix_add contDiffAt_const hcd_comb,
      TauCeti.PDE.hessianMatrix_const, zero_add, TauCeti.PDE.hessianMatrix_smul,
      TauCeti.PDE.hessianMatrix_add hcd_sum hcd_m2,
      TauCeti.PDE.hessianMatrix_add hcdp hcdm, TauCeti.PDE.hessianMatrix_smul,
      hessianMatrix_comp_shift (f := fun y ↦ w y t), hminus]
    ext i j
    simp only [R₀, R_p, R_m, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  rw [inner_zero_left, sub_zero, hv_dt, hv_hess]
  have htr_smul : ∑ i : Fin n, ∑ j : Fin n,
      A₀ i j * ((-(h ^ 2)⁻¹) • (R_p + R_m - (2 : ℝ) • R₀)) i j =
      -(∑ i : Fin n, ∑ j : Fin n, A₀ i j * (R_p + R_m - (2 : ℝ) • R₀) i j) / h ^ 2 := by
    rw [div_eq_mul_inv, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [Matrix.smul_apply, smul_eq_mul]; ring
  rw [htr_smul, show -(deriv (w (x + h • e)) t + deriv (w (x - h • e)) t - 2 * deriv (w x) t) /
      h ^ 2 - -(∑ i, ∑ j, A₀ i j * (R_p + R_m - (2 : ℝ) • R₀) i j) / h ^ 2 =
      ((∑ i, ∑ j, A₀ i j * (R_p + R_m - (2 : ℝ) • R₀) i j) -
        (deriv (w (x + h • e)) t + deriv (w (x - h • e)) t - 2 * deriv (w x) t)) / h ^ 2 by ring]
  exact div_nonneg (by linarith) (sq_pos_of_pos hh).le

/-- Homogeneous linearized parabolic supersolution inequality for the shifted time derivative
$v_0(y, s) = M_0 + \partial_s w(y, s)$ when $w$ solves $\partial_t w = \Theta(D^2 w) - \Theta_0$. -/
theorem time_deriv_supersol_lagrangian {w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {t a b M₀ Θ₀ : ℝ} (hab : a < b) (ht : t ∈ Icc a b)
    (hw : ContDiffAt ℝ ∞ (Function.uncurry w) (x, t))
    (hpde : ∀ s ∈ Icc a b, deriv (w x) s =
      lagrangianHessianAngle (TauCeti.PDE.hessianMatrix (fun y ↦ w y s) x) - Θ₀) :
    let R₀ := TauCeti.PDE.hessianMatrix (fun y ↦ w y t) x
    let A₀ : Matrix (Fin n) (Fin n) ℝ := (1 + R₀ ^ 2)⁻¹
    let v₀ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y s ↦ M₀ + deriv (w y) s
    0 ≤ deriv (v₀ x) t -
      (∑ i : Fin n, ∑ j : Fin n, A₀ i j * TauCeti.PDE.hessianMatrix (fun y ↦ v₀ y t) x i j) -
      ⟪(0 : EuclideanSpace ℝ (Fin n)), gradient (fun y ↦ v₀ y t) x⟫ := by
  intro R₀ A₀ v₀
  let F : Euc n → ℝ → ℝ → Euc n → Mat n → ℝ := fun _ _ _ _ M ↦ lagrangianHessianAngle M - Θ₀
  let Jet5 := Euc n × ℝ × ℝ × Euc n × Mat n
  let F_flat : Jet5 → ℝ := fun q ↦ lagrangianHessianAngle q.2.2.2.2 - Θ₀
  have hF_cd : ContDiff ℝ ∞ F_flat := (contDiff_lagrangianHessianAngle.comp
    (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))).sub contDiff_const
  have hfderiv_zero : ∀ (q : Jet5) (dq : Jet5), dq.2.2.2.2 = 0 → fderiv ℝ F_flat q dq = 0 := by
    intro q dq hdq
    let Lproj : Jet5 →L[ℝ] Mat n :=
      (ContinuousLinearMap.snd ℝ (Euc n) (Mat n)).comp
        ((ContinuousLinearMap.snd ℝ ℝ (Euc n × Mat n)).comp
          ((ContinuousLinearMap.snd ℝ ℝ (ℝ × Euc n × Mat n)).comp
            (ContinuousLinearMap.snd ℝ (Euc n) (ℝ × ℝ × Euc n × Mat n))))
    have h1 : HasFDerivAt (fun M : Mat n ↦ lagrangianHessianAngle M - Θ₀)
        (fderiv ℝ (fun M : Mat n ↦ lagrangianHessianAngle M - Θ₀) (Lproj q)) (Lproj q) :=
      ((differentiable_lagrangianHessianAngle (Lproj q)).sub
        (differentiableAt_const Θ₀)).hasFDerivAt
    have hcomp : HasFDerivAt F_flat
        ((fderiv ℝ (fun M : Mat n ↦ lagrangianHessianAngle M - Θ₀) (Lproj q)).comp Lproj) q :=
      h1.comp q Lproj.hasFDerivAt
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, show Lproj dq = 0 from hdq, map_zero]
  have hR0_symm : R₀.IsSymm := TauCeti.PDE.hessianMatrix_isSymm
    ((hw.comp x (contDiffAt_id.prodMk contDiffAt_const)).of_le (natCast_le_infty_osc 2))
  have hmpd : TauCeti.PDE.matrixPartialDeriv (F x t (w x t) (gradient (fun y ↦ w y t) x)) R₀ =
      A₀ := by
    dsimp only [F, A₀]
    rw [show (fun M : Mat n ↦ lagrangianHessianAngle M - Θ₀) =
      fun M ↦ lagrangianHessianAngle M + (-Θ₀) from funext fun _ ↦ sub_eq_add_neg _ _,
      TauCeti.PDE.matrixPartialDeriv_add_const,
      matrixPartialDeriv_lagrangianHessianAngle_of_isSymm hR0_symm]
  let q₀ : Jet5 := (x, t, w x t, gradient (fun y ↦ w y t) x, R₀)
  have htd := TauCeti.PDE.time_deriv_supersol_pde (Ω_jet := Set.univ) (F := F)
    (M₀ := M₀) (L_F := 0) (M₂ := |deriv (w x) t|) hab ht isOpen_univ hF_cd.contDiffOn hw
    (Set.mem_univ q₀) hpde (by rw [hfderiv_zero q₀ _ rfl, abs_zero])
    (by rw [hfderiv_zero q₀ _ rfl, abs_zero]) le_rfl
  have hb0 : (∑ i : Fin n,
      (fderiv ℝ F_flat q₀ (0, 0, 0, EuclideanSpace.single i (1 : ℝ), 0)) •
        EuclideanSpace.single i (1 : ℝ)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hfderiv_zero q₀ _ rfl, zero_smul]
  dsimp only at htd; rw [zero_mul, neg_zero, hmpd, hb0] at htd; exact htd

/-- Scale-invariant homogeneous Evans–Krylov oscillation contraction at **arbitrary** radius
$r > 0$ for smooth convex solutions of $\partial_t w = \Theta(D^2 w) - \Theta_0$ whose spatial
Hessians are entrywise bounded by $\Lambda$. -/
theorem exists_homogeneous_lagrangian_osc_contraction (hn : 0 < n) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (Θ₀ : ℝ) :
    let lam₀ : ℝ := (1 + (n : ℝ) ^ 2 * Λ ^ 2)⁻¹
    let Lam₁ : ℝ := 1 + lam₀ / 2
    ∃ (N : ℕ) (γ : Fin N → EuclideanSpace ℝ (Fin n))
      (α : Fin n → Fin n → Fin N → ℝ) (η : ℝ),
      0 < N ∧ (∀ k, ‖γ k‖ = 1) ∧
      (∀ i j (H : Matrix (Fin n) (Fin n) ℝ),
        H.IsSymm → H i j = ∑ k, α i j k * TauCeti.PDE.quadForm H (γ k)) ∧
      0 < η ∧ η < 1 ∧
      ∀ {w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {x_c : EuclideanSpace ℝ (Fin n)} {t_c r : ℝ},
        0 < r →
        (∀ z ∈ parabolicCylinder n Lam₁ x_c t_c (2 * r),
          ContDiffAt ℝ ∞ (Function.uncurry w) z) →
        (∀ z ∈ parabolicCylinder n Lam₁ x_c t_c (2 * r),
          (TauCeti.PDE.hessianMatrix (fun y ↦ w y z.2) z.1).PosSemidef) →
        (∀ z ∈ parabolicCylinder n Lam₁ x_c t_c (2 * r),
          ∀ i j : Fin n, |TauCeti.PDE.hessianMatrix (fun y ↦ w y z.2) z.1 i j| ≤ Λ) →
        (∀ z ∈ parabolicCylinder n Lam₁ x_c t_c (2 * r),
          deriv (w z.1) z.2 =
            lagrangianHessianAngle (TauCeti.PDE.hessianMatrix (fun y ↦ w y z.2) z.1) - Θ₀) →
        (∑ j : Fin (N + 1),
          TauCeti.PDE.parabolicOscillation (TauCeti.PDE.evansKrylovFuncs γ w j)
            (parabolicCylinder n Lam₁ x_c t_c
              (TauCeti.PDE.parabolicShrinkFactor n * r))) ≤
          η * (∑ j : Fin (N + 1),
            TauCeti.PDE.parabolicOscillation (TauCeti.PDE.evansKrylovFuncs γ w j)
              (parabolicCylinder n Lam₁ x_c t_c (2 * r))) := by
  intro lam₀ Lam₁
  have hlam₀_pos : 0 < lam₀ := inv_pos.mpr (by positivity)
  let lam₁ : ℝ := lam₀ / 2
  have hlam₁_pos : 0 < lam₁ := half_pos hlam₀_pos
  have hLam₁_ge : lam₁ ≤ Lam₁ := by dsimp only [lam₁, Lam₁]; linarith
  have hLam₁_pos : 0 < Lam₁ := hlam₁_pos.trans_le hLam₁_ge
  have hsqn_ge1 : (1 : ℝ) ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hn)
  obtain ⟨N, γ, δ₁, δ₂, hN_pos, hδ₁_pos, _, hγ_norm, hdecomp, hrecon⟩ :=
    TauCeti.PDE.exists_rankOne_cone_decomposition (n := n) hn hlam₁_pos hLam₁_ge
  choose α hα using hrecon
  obtain ⟨p₀, C_wh, hp₀_pos, hp₀_half, hC_wh_pos, hwh⟩ :=
    TauCeti.PDE.parabolic_weak_harnack (n := n) hn hlam₁_pos hLam₁_ge
  have hp₀_le1 : p₀ ≤ 1 := hp₀_half.trans (by norm_num)
  let δ₁' : ℝ := min 1 δ₁; let δ₂' : ℝ := max 1 δ₂
  have hδ₁'_pos : 0 < δ₁' := lt_min zero_lt_one hδ₁_pos
  have hδ_ratio : 0 ≤ δ₂' / δ₁' :=
    div_nonneg (hδ₁'_pos.le.trans ((min_le_left _ _).trans (le_max_left _ _))) hδ₁'_pos.le
  let K_p0 : ℝ := (2 : ℝ) ^ p₀⁻¹ * (δ₂' / δ₁') * ((N + 1 : ℕ) : ℝ) ^ p₀⁻¹
  let C₃ : ℝ := K_p0 * C_wh
  let C₄ : ℝ := C₃ * (N : ℝ) + (2 : ℝ) ^ p₀⁻¹ * ((δ₂' / δ₁') * (N : ℝ))
  let K₁ : ℝ := max 2 (((N + 1 : ℕ) : ℝ) * C₃)
  have hK₁_ge2 : 2 ≤ K₁ := le_max_left _ _
  have hK₁_pos : 0 < K₁ := by linarith
  let η : ℝ := (K₁ - 1) / K₁; let C_E : ℝ := (((N + 1 : ℕ) : ℝ) * C₄) / K₁
  refine ⟨N, γ, α, η, hN_pos, hγ_norm, hα, div_pos (by linarith) hK₁_pos,
    (div_lt_one hK₁_pos).mpr (by linarith), ?_⟩
  intro w x_c t_c r hr hw_sm hw_psd hw_bd hw_pde
  let Q2 := parabolicCylinder n Lam₁ x_c t_c (2 * r)
  let Q1 := parabolicCylinder n Lam₁ x_c t_c r
  let Qbot := TauCeti.PDE.parabolicBottomCylinder n Lam₁ x_c t_c r
  let Qtop := TauCeti.PDE.parabolicTopCylinder n Lam₁ x_c t_c r
  let Qs := parabolicCylinder n Lam₁ x_c t_c (TauCeti.PDE.parabolicShrinkFactor n * r)
  have hh₀_pos : 0 < TauCeti.PDE.parabolicTimeScale n Lam₁ :=
    TauCeti.PDE.parabolicTimeScale_pos hn hLam₁_pos
  have ht_r2_pos : 0 < 8 * TauCeti.PDE.parabolicTimeScale n Lam₁ * r ^ 2 := by positivity
  have hQ1_sub_Q2 : Q1 ⊆ Q2 := by
    rintro ⟨x, t⟩ hxt; dsimp only [Q1, Q2] at hxt ⊢; rw [TauCeti.PDE.parabolicCylinder_eq] at hxt ⊢
    exact ⟨mem_closedBall.mpr ((mem_closedBall.mp hxt.1).trans
      (by linarith [show 0 ≤ 10 * √(n : ℝ) * r by positivity])), by linarith [hxt.2.1], hxt.2.2⟩
  have hQbot_sub_Q1 : Qbot ⊆ Q1 := TauCeti.PDE.parabolicBottomCylinder_subset hn hLam₁_pos x_c hr
  have hQtop_sub_Q1 : Qtop ⊆ Q1 := TauCeti.PDE.parabolicTopCylinder_subset hn hLam₁_pos x_c hr
  have hQs_sub_Qtop : Qs ⊆ Qtop :=
    TauCeti.PDE.parabolicCylinder_shrink_subset_top hn hLam₁_pos x_c hr
  have hQs_sub_Q2 : Qs ⊆ Q2 := hQs_sub_Qtop.trans (hQtop_sub_Q1.trans hQ1_sub_Q2)
  have hQs_ne : Qs.Nonempty := ⟨(x_c, t_c), by
    dsimp only [Qs]; rw [TauCeti.PDE.parabolicCylinder_eq]
    have hθ := TauCeti.PDE.parabolicShrinkFactor_pos hn
    exact ⟨mem_closedBall_self (by positivity),
      by linarith [show 0 ≤ 8 * TauCeti.PDE.parabolicTimeScale n Lam₁ *
        (TauCeti.PDE.parabolicShrinkFactor n * r) ^ 2 by positivity], le_rfl⟩⟩
  let W := TauCeti.PDE.evansKrylovFuncs γ w
  have hW_cont : ∀ j : Fin (N + 1), ContinuousOn (W j) Q2 := fun j ↦ Fin.cases
    (by rw [show W 0 = fun z : Euc n × ℝ ↦ -deriv (w z.1) z.2 from
          funext (TauCeti.PDE.evansKrylovFuncs_zero γ w)]
        exact fun z hz ↦
          (TauCeti.PDE.contDiffAt_deriv_slice (hw_sm z hz)).continuousAt.neg.continuousWithinAt)
    (fun k ↦ by
      rw [show W k.succ = fun z : Euc n × ℝ ↦
        TauCeti.PDE.quadForm (TauCeti.PDE.hessianMatrix (fun y ↦ w y z.2) z.1) (γ k) from
        funext (TauCeti.PDE.evansKrylovFuncs_succ γ w k)]; intro z hz
      have hqf : Continuous (fun M : Mat n ↦ TauCeti.PDE.quadForm M (γ k)) := by
        rw [funext fun M ↦ TauCeti.PDE.quadForm_eq M (γ k)]
        exact continuous_finset_sum_osc _ _ fun a _ ↦ continuous_finset_sum_osc _ _ fun b _ ↦
          (((continuous_apply b).comp (continuous_apply a) :
            Continuous fun M : Mat n ↦ M a b).mul continuous_const).mul continuous_const
      exact (hqf.continuousAt.comp
        (TauCeti.PDE.contDiffAt_jetTuple (hw_sm z hz)).continuousAt.snd.snd.snd.snd
          ).continuousWithinAt) j
  have hQ2_cpt : IsCompact Q2 := by
    dsimp only [Q2]; rw [TauCeti.PDE.parabolicCylinder_eq]
    exact (isCompact_closedBall _ _).prod isCompact_Icc
  have hQs_cpt : IsCompact Qs := by
    dsimp only [Qs]; rw [TauCeti.PDE.parabolicCylinder_eq]
    exact (isCompact_closedBall _ _).prod isCompact_Icc
  let M : Fin (N + 1) → ℝ := fun j ↦ sSup (W j '' Q2)
  let m : Fin (N + 1) → ℝ := fun j ↦ sInf (W j '' Q2)
  let M' : Fin (N + 1) → ℝ := fun j ↦ sSup (W j '' Qs)
  let m' : Fin (N + 1) → ℝ := fun j ↦ sInf (W j '' Qs)
  have hW_le_M : ∀ j, ∀ z ∈ Q2, W j z ≤ M j := fun j z hz ↦
    le_csSup (hQ2_cpt.image_of_continuousOn (hW_cont j)).bddAbove (mem_image_of_mem (W j) hz)
  have hm_le_W : ∀ j, ∀ z ∈ Q2, m j ≤ W j z := fun j z hz ↦
    csInf_le (hQ2_cpt.image_of_continuousOn (hW_cont j)).bddBelow (mem_image_of_mem (W j) hz)
  have hex_max : ∀ j, ∃ z ∈ Qs, W j z = M' j := fun j ↦ by
    obtain ⟨z, hz, hmax⟩ := hQs_cpt.exists_isMaxOn hQs_ne ((hW_cont j).mono hQs_sub_Q2)
    have hb := (hQs_cpt.image_of_continuousOn ((hW_cont j).mono hQs_sub_Q2)).bddAbove
    exact ⟨z, hz, le_antisymm (le_csSup hb (mem_image_of_mem _ hz))
      (csSup_le (hQs_ne.image _) fun _ ⟨p, hp, hpeq⟩ ↦ hpeq ▸ hmax hp)⟩
  have hex_min : ∀ j, ∃ z ∈ Qs, W j z = m' j := fun j ↦ by
    obtain ⟨z, hz, hmin⟩ := hQs_cpt.exists_isMinOn hQs_ne ((hW_cont j).mono hQs_sub_Q2)
    have hb := (hQs_cpt.image_of_continuousOn ((hW_cont j).mono hQs_sub_Q2)).bddBelow
    exact ⟨z, hz, le_antisymm (le_csInf (hQs_ne.image _) fun _ ⟨p, hp, hpeq⟩ ↦ hpeq ▸ hmin hp)
      (csInf_le hb (mem_image_of_mem _ hz))⟩
  choose z_max hz_max_mem hz_max_eq using hex_max; choose z_min hz_min_mem hz_min_eq using hex_min
  refine le_of_forall_pos_le_add fun ε hε_pos ↦ ?_
  have htuple_uc : UniformContinuousOn (fun z : Euc n × ℝ ↦ fun k : Fin N ↦ W k.succ z) Q2 :=
    hQ2_cpt.uniformContinuousOn_of_continuous (continuousOn_pi.mpr fun k ↦ hW_cont k.succ)
  let ε₀ : ℝ := ε / (C_E + 1)
  have hε₀_pos : 0 < ε₀ := div_pos hε_pos (by dsimp only [C_E, C₄, C₃, K_p0]; positivity)
  obtain ⟨δ_uc, hδ_uc_pos, huc⟩ := Metric.uniformContinuousOn_iff.mp htuple_uc ε₀ hε₀_pos
  let h : ℝ := min r (δ_uc / 2)
  have hh_pos : 0 < h := lt_min hr (half_pos hδ_uc_pos)
  have hh_le_r : h ≤ r := min_le_left _ _
  have hh_lt_δ : h < δ_uc := (min_le_right _ _).trans_lt (half_lt_self hδ_uc_pos)
  have hshift_Q2 : ∀ (k : Fin N) (z : Euc n × ℝ) (s : ℝ),
      z ∈ Q1 → |s| ≤ h → (z.1 + s • γ k, z.2) ∈ Q2 := by
    rintro k ⟨x, t⟩ s hxt hs; dsimp only [Q1, Q2] at hxt ⊢
    rw [TauCeti.PDE.parabolicCylinder_eq] at hxt ⊢; rcases hxt with ⟨hx_b, ht_b⟩
    refine ⟨?_, by linarith [ht_b.1], ht_b.2⟩
    rw [mem_closedBall, dist_eq_norm] at hx_b ⊢; change ‖(x + s • γ k) - x_c‖ ≤ _
    rw [show (x + s • γ k) - x_c = (x - x_c) + s • γ k by abel]
    have htri := norm_add_le (x - x_c) (s • γ k)
    rw [norm_smul, Real.norm_eq_abs, hγ_norm k, mul_one] at htri
    linarith [le_mul_of_one_le_left hr.le (by linarith : (1 : ℝ) ≤ 10 * √(n : ℝ))]
  have hE_mod : ∀ (k : Fin N) (z : Euc n × ℝ) (s : ℝ),
      z ∈ Q1 → |s| ≤ h → |W k.succ (z.1 + s • γ k, z.2) - W k.succ z| ≤ ε₀ := fun k z s hz hs ↦ by
    have hdist : dist (z.1 + s • γ k, z.2) z < δ_uc := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm, add_sub_cancel_left,
        norm_smul, Real.norm_eq_abs, hγ_norm k, mul_one]; exact hs.trans_lt hh_lt_δ
    have hlt := (dist_pi_lt_iff hε₀_pos).mp
      (huc (z.1 + s • γ k, z.2) (hshift_Q2 k z s hz hs) z (hQ1_sub_Q2 hz) hdist) k
    rw [Real.dist_eq] at hlt; exact hlt.le
  let v₀ : Euc n → ℝ → ℝ := fun y s ↦ M 0 + deriv (w y) s
  let w_diff : Fin N → Euc n → ℝ → ℝ := fun k y s ↦
    (w (y + h • γ k) s + w (y - h • γ k) s - 2 * w y s) / h ^ 2
  let v_k : Fin N → Euc n → ℝ → ℝ := fun k y s ↦ M k.succ - w_diff k y s
  let g : Fin (N + 1) → Euc n → ℝ → ℝ := Fin.cons v₀ v_k
  have hw_mvt : ∀ (k : Fin N), ∀ z ∈ Q1, ∃ c ∈ Ioo (-h) h, w_diff k z.1 z.2 =
      W k.succ (z.1 + c • γ k, z.2) := fun k z hz ↦ by
    obtain ⟨c, hc, hce⟩ := TauCeti.PDE.second_diff_eq_quadForm_hessian (f := fun y ↦ w y z.2)
      (x := z.1) (v := γ k) hh_pos fun s hs ↦
        ((hw_sm (z.1 + s • γ k, z.2) (hshift_Q2 k z s hz
          (abs_le.mpr hs))).comp (z.1 + s • γ k) (contDiffAt_id.prodMk contDiffAt_const)).of_le
          (natCast_le_infty_osc 2)
    exact ⟨c, hc, by dsimp only [W]; rw [TauCeti.PDE.evansKrylovFuncs_succ]; exact hce⟩
  have hg_c2 : ∀ j : Fin (N + 1), ∀ z ∈ Q1, ContDiffAt ℝ 2 (uncurry (g j)) z := fun j z hz ↦
    Fin.cases ((contDiffAt_const.add
      (TauCeti.PDE.contDiffAt_deriv_slice (hw_sm z (hQ1_sub_Q2 hz)))).of_le
        (natCast_le_infty_osc 2))
      (fun k ↦ by
        have h0 := (hw_sm z (hQ1_sub_Q2 hz)).of_le (natCast_le_infty_osc 2)
        have hp : ContDiffAt ℝ 2 (fun p : Euc n × ℝ ↦ w (p.1 + h • γ k) p.2) z :=
          ((hw_sm _ (hshift_Q2 k z h hz (by rw [abs_of_pos hh_pos]))).of_le
            (natCast_le_infty_osc 2)).comp z ((contDiffAt_fst.add contDiffAt_const).prodMk
              contDiffAt_snd)
        have hm : ContDiffAt ℝ 2 (fun p : Euc n × ℝ ↦ w (p.1 - h • γ k) p.2) z := by
          have hzm := hshift_Q2 k z (-h) hz (by rw [abs_neg, abs_of_pos hh_pos])
          rw [neg_smul, ← sub_eq_add_neg] at hzm
          exact ((hw_sm _ hzm).of_le (natCast_le_infty_osc 2)).comp z
            ((contDiffAt_fst.sub contDiffAt_const).prodMk contDiffAt_snd)
        exact contDiffAt_const.sub (((hp.add hm).sub (h0.const_smul (2 : ℝ))).div_const (h ^ 2))) j
  have hg_nn : ∀ j : Fin (N + 1), ∀ z ∈ Q1, 0 ≤ g j z.1 z.2 := fun j z hz ↦ Fin.cases
    (by have h0 := hW_le_M 0 z (hQ1_sub_Q2 hz)
        simp only [W, TauCeti.PDE.evansKrylovFuncs_zero, g, Fin.cons_zero, v₀] at h0 ⊢; linarith)
    (fun k ↦ by
      obtain ⟨c, hc, hce⟩ := hw_mvt k z hz
      have hle := hW_le_M k.succ (z.1 + c • γ k, z.2)
        (hshift_Q2 k z c hz (abs_le.mpr ⟨hc.1.le, hc.2.le⟩))
      dsimp only [g, v_k]; rw [Fin.cons_succ, hce]; linarith) j
  let A_lin : Euc n → ℝ → Mat n := fun y s ↦
    (1 + (TauCeti.PDE.hessianMatrix (fun x ↦ w x s) y) ^ 2)⁻¹
  have hA_par : ∀ z ∈ Q2, TauCeti.PDE.IsUniformlyParabolicMatrix lam₀ 1 (A_lin z.1 z.2) :=
    fun z hz ↦ by
      have hsymm : (TauCeti.PDE.hessianMatrix (fun x ↦ w x z.2) z.1).IsSymm :=
        isHermitian_iff_isSymm.mp (hw_psd z hz).isHermitian
      have hpar := isUniformlyParabolicMatrix_lagrangianHessianAngle hsymm hΛ (hw_bd z hz)
      rwa [symPart_matrixPartialDeriv_lagrangianHessianAngle_of_isSymm hsymm] at hpar
  have hA_sym_Q2 : ∀ z ∈ Q2, (A_lin z.1 z.2).IsSymm := fun z hz ↦
    (TauCeti.PDE.isUniformlyParabolicMatrix_iff.mp (hA_par z hz)).2.2.1
  have hA_lo_Q2 : ∀ z ∈ Q2, ∀ ξ : Euc n,
      lam₁ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, A_lin z.1 z.2 i j * ξ i * ξ j := fun z hz ξ ↦ by
    have hq := ((TauCeti.PDE.isUniformlyParabolicMatrix_iff.mp (hA_par z hz)).2.2.2 ξ).1
    dsimp only [lam₁]; linarith [show 0 ≤ (lam₀ / 2) * ‖ξ‖ ^ 2 by positivity]
  have hA_hi_Q2 : ∀ z ∈ Q2, ∀ ξ : Euc n,
      ∑ i, ∑ j, A_lin z.1 z.2 i j * ξ i * ξ j ≤ Lam₁ * ‖ξ‖ ^ 2 := fun z hz ξ ↦ by
    have hq := ((TauCeti.PDE.isUniformlyParabolicMatrix_iff.mp (hA_par z hz)).2.2.2 ξ).2
    dsimp only [Lam₁]; linarith [show 0 ≤ (lam₀ / 2) * ‖ξ‖ ^ 2 by positivity]
  have hdrift_0 : ∀ z ∈ Q1,
      r * ‖(0 : Euc n)‖ ≤ TauCeti.PDE.parabolicMaxDrift lam₁ / (8 * √(n : ℝ)) := fun _ _ ↦ by
    rw [norm_zero, mul_zero]
    exact div_nonneg (TauCeti.PDE.parabolicMaxDrift_pos hlam₁_pos).le (by positivity)
  have hwh_all : ∀ j : Fin (N + 1),
      (⨍ z in Qbot, (g j z.1 z.2) ^ p₀) ^ p₀⁻¹ ≤
        C_wh * ((M j - M' j) + if j = 0 then 0 else ε₀) := fun j ↦ Fin.cases
    (by simp only [↓reduceIte, add_zero, g, Fin.cons_zero]
        have hres := hwh (u := v₀) (a := A_lin) (b := fun _ _ ↦ 0) (x_c := x_c) (t_c := t_c)
          (r := r) (F₀ := 0) hr le_rfl (fun z hz ↦ hg_c2 0 z hz) (fun z hz ↦ hg_nn 0 z hz)
          (fun z hz ↦ hA_sym_Q2 z (hQ1_sub_Q2 hz)) (fun z hz ↦ hA_lo_Q2 z (hQ1_sub_Q2 hz))
          (fun z hz ↦ hA_hi_Q2 z (hQ1_sub_Q2 hz)) hdrift_0
          (fun z hz ↦ by
            have hz2 : z ∈ Q2 := hQ1_sub_Q2 hz
            have hz2' := (TauCeti.PDE.mem_parabolicCylinder).mp hz2
            have hlt_ab :
                t_c - 8 * TauCeti.PDE.parabolicTimeScale n Lam₁ * (2 * r) ^ 2 < t_c := by
              linarith
            rw [neg_zero]
            exact time_deriv_supersol_lagrangian hlt_ab hz2'.2 (hw_sm z hz2) fun s hs ↦
              hw_pde (z.1, s) (TauCeti.PDE.mem_parabolicCylinder.mpr ⟨hz2'.1, hs⟩))
          (x := (z_max 0).1) (t := (z_max 0).2) (hQs_sub_Qtop (hz_max_mem 0))
        have hv0_val : v₀ (z_max 0).1 (z_max 0).2 = M 0 - M' 0 := by
          have h0 := hz_max_eq 0
          simp only [W, TauCeti.PDE.evansKrylovFuncs_zero] at h0; dsimp only [v₀]; linarith
        rw [hv0_val, mul_zero, add_zero] at hres; exact hres)
    (fun k ↦ by
      simp only [Fin.succ_ne_zero, ↓reduceIte, g, Fin.cons_succ]
      have hres := hwh (u := v_k k) (a := A_lin) (b := fun _ _ ↦ 0) (x_c := x_c) (t_c := t_c)
        (r := r) (F₀ := 0) hr le_rfl (fun z hz ↦ hg_c2 k.succ z hz)
        (fun z hz ↦ hg_nn k.succ z hz)
        (fun z hz ↦ hA_sym_Q2 z (hQ1_sub_Q2 hz)) (fun z hz ↦ hA_lo_Q2 z (hQ1_sub_Q2 hz))
        (fun z hz ↦ hA_hi_Q2 z (hQ1_sub_Q2 hz)) hdrift_0
        (fun z hz ↦ by
          have hz2 := hQ1_sub_Q2 hz
          have hzp := hshift_Q2 k z h hz (by rw [abs_of_pos hh_pos])
          have hzm : (z.1 - h • γ k, z.2) ∈ Q2 := by
            have hm := hshift_Q2 k z (-h) hz (by rw [abs_neg, abs_of_pos hh_pos])
            rwa [neg_smul, ← sub_eq_add_neg] at hm
          rw [neg_zero]
          exact second_diff_supersol_lagrangian hh_pos (hw_sm z hz2) (hw_sm _ hzp) (hw_sm _ hzm)
            (hw_psd z hz2) (hw_psd _ hzp) (hw_psd _ hzm)
            (hw_pde z hz2) (hw_pde _ hzp) (hw_pde _ hzm))
        (x := (z_max k.succ).1) (t := (z_max k.succ).2) (hQs_sub_Qtop (hz_max_mem k.succ))
      have hvk_top : v_k k (z_max k.succ).1 (z_max k.succ).2 ≤ (M k.succ - M' k.succ) + ε₀ := by
        obtain ⟨c, hc, hce⟩ := hw_mvt k (z_max k.succ)
          (hQtop_sub_Q1 (hQs_sub_Qtop (hz_max_mem k.succ)))
        have hmod := hE_mod k (z_max k.succ) c
          (hQtop_sub_Q1 (hQs_sub_Qtop (hz_max_mem k.succ))) (abs_le.mpr ⟨hc.1.le, hc.2.le⟩)
        have hmax := hz_max_eq k.succ
        dsimp only [v_k]; rw [hce]; linarith [(abs_le.mp hmod).1]
      rw [mul_zero, add_zero] at hres
      exact hres.trans (mul_le_mul_of_nonneg_left hvk_top hC_wh_pos.le)) j
  have hQbot_meas_ne0 : volume Qbot ≠ 0 := by
    dsimp only [Qbot]; rw [TauCeti.PDE.volume_parabolicBottomCylinder n Lam₁ x_c hr]
    exact (ENNReal.ofReal_pos.mpr (mul_pos (pow_pos hr (n + 2)) hh₀_pos)).ne'
  have hQbot_meas_top : volume Qbot ≠ ⊤ := by
    rw [show Qbot = _ from rfl, TauCeti.PDE.volume_parabolicBottomCylinder n Lam₁ x_c hr]
    exact ENNReal.ofReal_ne_top
  have hQbot_meas : MeasurableSet Qbot :=
    TauCeti.PDE.measurableSet_parabolicBottomCylinder n Lam₁ x_c hr
  have hint_g : ∀ j : Fin (N + 1), IntegrableOn (fun z : Euc n × ℝ ↦ (g j z.1 z.2) ^ p₀) Qbot :=
    fun j ↦ TauCeti.PDE.integrableOn_rpow_parabolicBottomCylinder hn hLam₁_pos hr hp₀_pos (hg_c2 j)
  have hint_sum : IntegrableOn (fun z : Euc n × ℝ ↦ ∑ j : Fin (N + 1), (g j z.1 z.2) ^ p₀) Qbot :=
    (show ∀ s : Finset (Fin (N + 1)), IntegrableOn (fun z ↦ ∑ j ∈ s, (g j z.1 z.2) ^ p₀) Qbot
      volume by classical
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [show (fun z : Euc n × ℝ ↦ ∑ j ∈ insert a s, (g j z.1 z.2) ^ p₀) =
          fun z ↦ (g a z.1 z.2) ^ p₀ + ∑ j ∈ s, (g j z.1 z.2) ^ p₀ from
          funext fun _ ↦ Finset.sum_insert ha]; exact (hint_g a).add ih) .univ
  have havg_nn : ∀ j : Fin (N + 1), 0 ≤ ⨍ z in Qbot, (g j z.1 z.2) ^ p₀ := fun j ↦ by
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (setIntegral_nonneg hQbot_meas
      fun z hz ↦ Real.rpow_nonneg (hg_nn j z (hQbot_sub_Q1 hz)) p₀)
  have hMi_bound : ∀ i₀ : Fin (N + 1),
      M i₀ - m' i₀ ≤ C₃ * (∑ j : Fin (N + 1), (M j - M' j)) + C₄ * ε₀ := fun i₀ ↦ by
    let z' := z_min i₀
    have hz'_Q2 : z' ∈ Q2 := hQs_sub_Q2 (hz_min_mem i₀)
    let val := M i₀ - m' i₀
    have hval_nn : 0 ≤ val := by
      dsimp only [val]; rw [← hz_min_eq i₀]; linarith [hW_le_M i₀ z' hz'_Q2]
    let R_err : ℝ := (δ₂' / δ₁') * (N : ℝ) * ε₀
    have hRerr_nn : 0 ≤ R_err := by dsimp only [R_err]; positivity
    have hpt : ∀ z ∈ Qbot,
        val ≤ (δ₂' / δ₁') * (∑ j : Fin (N + 1), g j z.1 z.2) + R_err := fun z hz ↦ by
      have hz1 := hQbot_sub_Q1 hz; have hz2 := hQ1_sub_Q2 hz1
      let R := TauCeti.PDE.hessianMatrix (fun y ↦ w y z.2) z.1
      let R' := TauCeti.PDE.hessianMatrix (fun y ↦ w y z'.2) z'.1
      have hfo :=
        lagrangianHessianAngle_sub_le_trace_of_posSemidef (hw_psd z hz2) (hw_psd z' hz'_Q2)
      obtain ⟨c, hc_bd, hc_eq⟩ := hdecomp (A_lin z.1 z.2) (hA_sym_Q2 z hz2) (fun ξ ↦ by
        rw [TauCeti.PDE.quadForm_eq]; exact ⟨hA_lo_Q2 z hz2 ξ, hA_hi_Q2 z hz2 ξ⟩)
      have htr_c : ((1 + R ^ 2)⁻¹ * (R' - R)).trace =
          ∑ k : Fin N, c k * (W k.succ z' - W k.succ z) := by
        calc ((1 + R ^ 2)⁻¹ * (R' - R)).trace
            = ∑ a : Fin n, ∑ b : Fin n, A_lin z.1 z.2 a b * (R' - R) a b := by
              rw [Matrix.trace]; exact Finset.sum_congr rfl fun a _ ↦ by
                rw [Matrix.diag_apply, Matrix.mul_apply]; exact Finset.sum_congr rfl fun b _ ↦ by
                  change A_lin z.1 z.2 a b * _ = _
                  rw [show (R' - R) b a = (R' - R) a b from congrFun (congrFun
                    ((isHermitian_iff_isSymm.mp (hw_psd z' hz'_Q2).isHermitian).sub
                      (isHermitian_iff_isSymm.mp (hw_psd z hz2).isHermitian)).eq a) b]
          _ = ∑ a : Fin n, ∑ b : Fin n, ∑ k : Fin N, c k * (γ k a * γ k b) * (R' a b - R a b) :=
              Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
                rw [hc_eq a b, Finset.sum_mul, Matrix.sub_apply]
          _ = ∑ k : Fin N, ∑ a : Fin n, ∑ b : Fin n, c k * (γ k a * γ k b) * (R' a b - R a b) := by
              conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
          _ = ∑ k : Fin N, c k * (W k.succ z' - W k.succ z) := Finset.sum_congr rfl fun k _ ↦ by
                simp only [W, TauCeti.PDE.evansKrylovFuncs_succ, TauCeti.PDE.quadForm_eq,
                  ← Finset.sum_sub_distrib, Finset.mul_sum]
                exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
                  dsimp only [R', R]; ring
      have hdt_eq : -(W 0 z' - W 0 z) =
          lagrangianHessianAngle R' - lagrangianHessianAngle R := by
        simp only [W, TauCeti.PDE.evansKrylovFuncs_zero, hw_pde z hz2, hw_pde z' hz'_Q2]; ring
      let c_ext : Fin (N + 1) → ℝ := Fin.cons 1 c
      have hc_ext_bd : ∀ j : Fin (N + 1), δ₁' ≤ c_ext j ∧ c_ext j ≤ δ₂' := fun j ↦
        Fin.cases ⟨min_le_left _ _, le_max_left _ _⟩
          (fun k ↦ ⟨(min_le_right _ _).trans (hc_bd k).1, (hc_bd k).2.trans (le_max_right _ _)⟩) j
      have hsum_nn : 0 ≤ ∑ j : Fin (N + 1), c_ext j * (W j z' - W j z) := by
        rw [Fin.sum_univ_succ]; simp only [c_ext, Fin.cons_zero, Fin.cons_succ, one_mul]
        linarith [htr_c ▸ hfo]
      have hrearr : ∑ j : Fin (N + 1), c_ext j * (M j - W j z') ≤
          ∑ j : Fin (N + 1), c_ext j * (M j - W j z) := by
        linarith [show (∑ j : Fin (N + 1), c_ext j * (M j - W j z)) -
          (∑ j : Fin (N + 1), c_ext j * (M j - W j z')) =
          ∑ j : Fin (N + 1), c_ext j * (W j z' - W j z) by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      have hlhs : δ₁' * val ≤ ∑ j : Fin (N + 1), c_ext j * (M j - W j z') := by
        refine le_trans ?_ (Finset.single_le_sum (fun j _ ↦ mul_nonneg
          (hδ₁'_pos.le.trans (hc_ext_bd j).1) (sub_nonneg.mpr (hW_le_M j z' hz'_Q2)))
          (Finset.mem_univ i₀))
        dsimp only [val]; rw [hz_min_eq i₀]
        exact mul_le_mul_of_nonneg_right (hc_ext_bd i₀).1 hval_nn
      have hrhs : ∑ j : Fin (N + 1), c_ext j * (M j - W j z) ≤
          δ₂' * (∑ j : Fin (N + 1), (M j - W j z)) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (hc_ext_bd j).2 (sub_nonneg.mpr (hW_le_M j z hz2))
      have hMW_le_g : ∑ j : Fin (N + 1), (M j - W j z) ≤
          (∑ j : Fin (N + 1), g j z.1 z.2) + (N : ℝ) * ε₀ := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
        have h0 : M 0 - W 0 z = g 0 z.1 z.2 := by
          simp only [W, TauCeti.PDE.evansKrylovFuncs_zero, g, Fin.cons_zero, v₀]; ring
        have hk : ∑ k : Fin N, (M k.succ - W k.succ z) ≤
            (∑ k : Fin N, g k.succ z.1 z.2) + (N : ℝ) * ε₀ := by
          calc ∑ k : Fin N, (M k.succ - W k.succ z)
              ≤ ∑ k : Fin N, (g k.succ z.1 z.2 + ε₀) := Finset.sum_le_sum fun k _ ↦ by
                obtain ⟨c0, hc0, hce0⟩ := hw_mvt k z hz1
                have hmod := hE_mod k z c0 hz1 (abs_le.mpr ⟨hc0.1.le, hc0.2.le⟩)
                simp only [g, Fin.cons_succ, v_k, hce0]; linarith [(abs_le.mp hmod).2]
            _ = (∑ k : Fin N, g k.succ z.1 z.2) + (N : ℝ) * ε₀ := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  nsmul_eq_mul]
        linarith
      have hdiv : val ≤ (δ₂' / δ₁') * (∑ j : Fin (N + 1), (M j - W j z)) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ₁'_pos]; linarith
      linarith [mul_le_mul_of_nonneg_left hMW_le_g hδ_ratio,
        show (δ₂' / δ₁') * ((∑ j, g j z.1 z.2) + (N : ℝ) * ε₀) =
          (δ₂' / δ₁') * (∑ j, g j z.1 z.2) + R_err by dsimp only [R_err]; ring]
    have hpt_rpow : ∀ z ∈ Qbot, val ^ p₀ ≤
        (δ₂' / δ₁') ^ p₀ * (∑ j : Fin (N + 1), (g j z.1 z.2) ^ p₀) + R_err ^ p₀ := fun z hz ↦ by
      have hsum_g_nn : 0 ≤ ∑ j : Fin (N + 1), g j z.1 z.2 :=
        Finset.sum_nonneg fun j _ ↦ hg_nn j z (hQbot_sub_Q1 hz)
      calc val ^ p₀ ≤ ((δ₂' / δ₁') * (∑ j, g j z.1 z.2) + R_err) ^ p₀ :=
            Real.rpow_le_rpow hval_nn (hpt z hz) hp₀_pos.le
        _ ≤ ((δ₂' / δ₁') * (∑ j, g j z.1 z.2)) ^ p₀ + R_err ^ p₀ :=
            rpow_add_le_of_le_one (mul_nonneg hδ_ratio hsum_g_nn) hRerr_nn hp₀_pos hp₀_le1
        _ = (δ₂' / δ₁') ^ p₀ * (∑ j, g j z.1 z.2) ^ p₀ + R_err ^ p₀ := by
            rw [Real.mul_rpow hδ_ratio hsum_g_nn]
        _ ≤ (δ₂' / δ₁') ^ p₀ * (∑ j, (g j z.1 z.2) ^ p₀) + R_err ^ p₀ := by
            gcongr; exact rpow_finset_sum_le_of_le_one Finset.univ
              (fun j _ ↦ hg_nn j z (hQbot_sub_Q1 hz)) hp₀_pos hp₀_le1
    have hint_const : ∀ c0 : ℝ, IntegrableOn (fun _ : Euc n × ℝ ↦ c0) Qbot :=
      fun _ ↦ integrableOn_const (hs := hQbot_meas_top)
    have havg_ineq : val ^ p₀ ≤
        (δ₂' / δ₁') ^ p₀ * (∑ j : Fin (N + 1), ⨍ z in Qbot, (g j z.1 z.2) ^ p₀) + R_err ^ p₀ := by
      have h1 : ⨍ _z in Qbot, val ^ p₀ ≤ ⨍ z in Qbot,
          ((δ₂' / δ₁') ^ p₀ * (∑ j : Fin (N + 1), (g j z.1 z.2) ^ p₀) + R_err ^ p₀) := by
        rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left
          (setIntegral_mono_on (hint_const _) ((hint_sum.const_mul _).add (hint_const _))
            hQbot_meas hpt_rpow) (inv_nonneg.mpr ENNReal.toReal_nonneg)
      have h2 := setAverage_const hQbot_meas_ne0 hQbot_meas_top (val ^ p₀)
      have h3 : ⨍ z in Qbot,
            ((δ₂' / δ₁') ^ p₀ * (∑ j : Fin (N + 1), (g j z.1 z.2) ^ p₀) + R_err ^ p₀) =
          (δ₂' / δ₁') ^ p₀ * (∑ j : Fin (N + 1), ⨍ z in Qbot, (g j z.1 z.2) ^ p₀) + R_err ^ p₀ := by
        rw [setAverage_fun_add (hint_sum.const_mul _) (hint_const _),
          setAverage_const hQbot_meas_ne0 hQbot_meas_top, average_const_mul,
          setAverage_fun_finsetSum fun j _ ↦ hint_g j]
      linarith
    have hinv_pos : 0 < p₀⁻¹ := inv_pos.mpr hp₀_pos
    have hstep_inv : val ≤ K_p0 * (∑ j : Fin (N + 1), (⨍ z in Qbot, (g j z.1 z.2) ^ p₀) ^ p₀⁻¹) +
        (2 : ℝ) ^ p₀⁻¹ * R_err := by
      conv_lhs => rw [(Real.rpow_rpow_inv hval_nn hp₀_pos.ne').symm]
      calc (val ^ p₀) ^ p₀⁻¹
          ≤ ((δ₂' / δ₁') ^ p₀ * (∑ j, ⨍ z in Qbot, (g j z.1 z.2) ^ p₀) + R_err ^ p₀) ^ p₀⁻¹ :=
            Real.rpow_le_rpow (Real.rpow_nonneg hval_nn p₀) havg_ineq hinv_pos.le
        _ ≤ (2 : ℝ) ^ p₀⁻¹ * (((δ₂' / δ₁') ^ p₀ * (∑ j, ⨍ z in Qbot, (g j z.1 z.2) ^ p₀)) ^ p₀⁻¹ +
              (R_err ^ p₀) ^ p₀⁻¹) :=
            add_rpow_le_two_rpow_mul
              (mul_nonneg (Real.rpow_nonneg hδ_ratio p₀) (Finset.sum_nonneg fun j _ ↦ havg_nn j))
              (Real.rpow_nonneg hRerr_nn p₀) hinv_pos
        _ = (2 : ℝ) ^ p₀⁻¹ *
              ((δ₂' / δ₁') * (∑ j, ⨍ z in Qbot, (g j z.1 z.2) ^ p₀) ^ p₀⁻¹ + R_err) := by
            rw [Real.mul_rpow (Real.rpow_nonneg hδ_ratio p₀)
                (Finset.sum_nonneg fun j _ ↦ havg_nn j),
              Real.rpow_rpow_inv hδ_ratio hp₀_pos.ne', Real.rpow_rpow_inv hRerr_nn hp₀_pos.ne']
        _ ≤ (2 : ℝ) ^ p₀⁻¹ * ((δ₂' / δ₁') * (((N + 1 : ℕ) : ℝ) ^ p₀⁻¹ *
              ∑ j, (⨍ z in Qbot, (g j z.1 z.2) ^ p₀) ^ p₀⁻¹) + R_err) := by
            gcongr; exact sum_rpow_le_card_rpow (Nat.succ_pos N) havg_nn hinv_pos
        _ = K_p0 * (∑ j, (⨍ z in Qbot, (g j z.1 z.2) ^ p₀) ^ p₀⁻¹) + (2 : ℝ) ^ p₀⁻¹ * R_err := by
            dsimp only [K_p0]; ring
    have hsum_wh : ∑ j : Fin (N + 1), (⨍ z in Qbot, (g j z.1 z.2) ^ p₀) ^ p₀⁻¹ ≤
        C_wh * ((∑ j : Fin (N + 1), (M j - M' j)) + (N : ℝ) * ε₀) :=
      (Finset.sum_le_sum fun j _ ↦ hwh_all j).trans_eq (by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]; congr 2; rw [Fin.sum_univ_succ]; simp)
    have hm := mul_le_mul_of_nonneg_left hsum_wh (by dsimp only [K_p0]; positivity : 0 ≤ K_p0)
    exact (hstep_inv.trans (add_le_add hm le_rfl)).trans_eq (by dsimp only [C₃, C₄, R_err]; ring)
  have hM_sum_nn : 0 ≤ ∑ j : Fin (N + 1), (M j - M' j) := Finset.sum_nonneg fun j _ ↦ by
    rw [← hz_max_eq j]; linarith [hW_le_M j (z_max j) (hQs_sub_Q2 (hz_max_mem j))]
  have hm_sum_nn : 0 ≤ ∑ j : Fin (N + 1), (m' j - m j) := Finset.sum_nonneg fun j _ ↦ by
    rw [← hz_min_eq j]; linarith [hm_le_W j (z_min j) (hQs_sub_Q2 (hz_min_mem j))]
  have h1 : ∑ i₀ : Fin (N + 1), (M i₀ - m i₀) =
      (∑ i₀ : Fin (N + 1), (M i₀ - m' i₀)) + (∑ i₀ : Fin (N + 1), (m' i₀ - m i₀)) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 := (Finset.sum_le_sum fun i₀ (_ : i₀ ∈ Finset.univ) ↦ hMi_bound i₀).trans_eq
    (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring :
      _ = (((N + 1 : ℕ) : ℝ) * C₃) * (∑ j, (M j - M' j)) + ((N + 1 : ℕ) : ℝ) * C₄ * ε₀)
  have h3 : (∑ j : Fin (N + 1), (M j - m j)) - (∑ j : Fin (N + 1), (M' j - m' j)) =
      (∑ j : Fin (N + 1), (M j - M' j)) + (∑ j : Fin (N + 1), (m' j - m j)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hM_mul := mul_le_mul_of_nonneg_right (le_max_right 2 (((N + 1 : ℕ) : ℝ) * C₃)) hM_sum_nn
  have hdiv := ((le_div_iff₀ hK₁_pos).mpr (by nlinarith : (∑ j : Fin (N + 1), (M' j - m' j)) * K₁ ≤
    (K₁ - 1) * (∑ j : Fin (N + 1), (M j - m j)) + ((N + 1 : ℕ) : ℝ) * C₄ * ε₀)).trans_eq
    (by dsimp only [η, C_E]; ring : _ = η * (∑ j, (M j - m j)) + C_E * ε₀)
  have hCE_nn : 0 ≤ C_E := by dsimp only [C_E, C₄, C₃, K_p0]; positivity
  have hCE_lt : C_E * ε₀ ≤ ε := by
    dsimp only [ε₀]; rw [mul_div_assoc', div_le_iff₀ (by linarith)]; linarith
  rw [Finset.sum_congr rfl fun j _ ↦ TauCeti.PDE.parabolicOscillation_def (W j) Qs,
    Finset.sum_congr rfl fun j _ ↦ TauCeti.PDE.parabolicOscillation_def (W j) Q2]
  linarith

end OscillationContraction

section Fin2Witness

/-- **Positive witness on `Fin 2`** for `second_diff_supersol_lagrangian`: on
$w(x, t) = \frac{1}{2}(x_0^2 + 2 x_1^2) + (\frac{\pi}{4} + \arctan 2) t$, $D^2 w = \mathrm{diag}(1,
2)$ is strictly positive definite, $\partial_t w = \Theta(D^2 w)$, and $v(y, s) = 2 - (w(y + e_0,
s) + w(y - e_0, s) - 2 w(y, s))$ satisfies $v(0, 0) = 1$ and the linearized supersolution
inequality at $(0, 0)$. -/
theorem second_diff_supersol_lagrangian_fin2_witness :
    let w : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun x t ↦
      (2⁻¹ : ℝ) * ((x 0) ^ 2 + 2 * (x 1) ^ 2) + (Real.pi / 4 + Real.arctan 2) * t
    let e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let v : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun y s ↦
      2 - (w (y + e) s + w (y - e) s - 2 * w y s) / (1 : ℝ) ^ 2
    (∀ x t, (TauCeti.PDE.hessianMatrix (fun y ↦ w y t) x).PosDef) ∧
    (∀ x t, deriv (w x) t =
      lagrangianHessianAngle (TauCeti.PDE.hessianMatrix (fun y ↦ w y t) x)) ∧
    v 0 0 = 1 ∧
    0 ≤ deriv (v 0) 0 -
      (∑ i : Fin 2, ∑ j : Fin 2,
        ((1 + (TauCeti.PDE.hessianMatrix (fun y ↦ w y 0) 0) ^ 2)⁻¹ :
          Matrix (Fin 2) (Fin 2) ℝ) i j * TauCeti.PDE.hessianMatrix (fun y ↦ v y 0) 0 i j) -
      ⟪(0 : EuclideanSpace ℝ (Fin 2)), gradient (fun y ↦ v y 0) 0⟫ := by
  intro w e v
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  have hA_symm : A.IsSymm := Matrix.isSymm_diagonal _
  have hA_pd : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hΘ : lagrangianHessianAngle A = Real.pi / 4 + Real.arctan 2 := by
    dsimp only [A]; rw [lagrangianHessianAngle_diagonal, Fin.sum_univ_two]; simp [Real.arctan_one]
  have hw_eq : w = fun x t ↦ lagrangianQuadraticPotential A 0 0 0 t x := by
    ext x t; rw [lagrangianQuadraticPotential_apply, hΘ]
    simp only [w, A, inner_zero_left, zero_add, sub_zero, Fin.sum_univ_two, Fin.isValue,
      Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0)]; ring
  have hw_cd : ContDiff ℝ ∞ (Function.uncurry w) :=
    hw_eq ▸ (contDiff_lagrangianQuadraticPotential A 0 0 0).comp (contDiff_snd.prodMk contDiff_fst)
  have hw_hess : ∀ x t, TauCeti.PDE.hessianMatrix (fun y ↦ w y t) x = A := fun x t ↦ by
    rw [hw_eq]; exact hessianMatrix_lagrangianQuadraticPotential hA_symm 0 0 0 t x
  have hw_pde : ∀ x t, deriv (w x) t =
      lagrangianHessianAngle (TauCeti.PDE.hessianMatrix (fun y ↦ w y t) x) - 0 := fun x t ↦ by
    rw [hw_hess, hw_eq, deriv_time_lagrangianQuadraticPotential]
  refine ⟨fun x t ↦ hw_hess x t ▸ hA_pd, fun x t ↦ by simpa using hw_pde x t,
    by simp [v, w, e, EuclideanSpace.single]; ring, ?_⟩
  simpa only [one_smul] using second_diff_supersol_lagrangian (w := w) (x := 0) (e := e)
    (t := 0) (h := 1) (M_k := 2) (Θ₀ := 0) zero_lt_one hw_cd.contDiffAt hw_cd.contDiffAt
    hw_cd.contDiffAt (hw_hess _ _ ▸ hA_pd.posSemidef) (hw_hess _ _ ▸ hA_pd.posSemidef)
    (hw_hess _ _ ▸ hA_pd.posSemidef) (hw_pde _ _) (hw_pde _ _) (hw_pde _ _)

end Fin2Witness

end CurvatureFlow
end
