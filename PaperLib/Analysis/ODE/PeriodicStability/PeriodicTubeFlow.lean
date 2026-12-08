module

public import PaperLib.Analysis.ODE.PeriodicStability.PoincareStability
public import TauCeti.Dynamics.Flow.TimeDependent

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.ODE.Gronwall.TwoSided
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Dynamics.Flow.Variational

/-!
# Periodic Tube Cutoff Extensions, Monodromy Perturbations, and Flow Derivatives

This module establishes the linear monodromy, perturbation, and tubular extension tools for
planar `T`-periodic differential equations, proved under standard Lean axioms:

* `ODE.monodromyOp_const_hurwitz_schurCohn`: Hurwitz-to-Schur--Cohn criterion for constant
  `2 × 2` monodromy matrices.
* `ODE.dysonSeriesLeft_sub_le` and `ODE.schurCohn_open_ball`: Grönwall perturbation estimates for
  Dyson series and openness of the strict Schur--Cohn stability locus.
* `ODE.prodFinTwo_posDef_norm_equiv` and `ODE.posDef_norm_triangle`: norm equivalence and
  triangle inequality for `2 × 2` symmetric positive-definite quadratic norms on `ℝ × ℝ`.
* `ODE.smooth_periodic_tube_extension` and `ODE.fderiv_timeDependentFlow_period_eq_monodromy`:
  smooth `T`-periodic tubular cutoff extensions with `v`-independent spatial derivative factor
  and exact period-`T` variational monodromy identification.

## Main declarations

* `ODE.monodromyOp_const_hurwitz_schurCohn`
* `ODE.dysonSeriesLeft_sub_le`
* `ODE.schurCohn_open_ball`
* `ODE.prodFinTwo_posDef_norm_equiv`
* `ODE.posDef_norm_triangle`
* `ODE.smooth_periodic_tube_extension`
* `ODE.fderiv_timeDependentFlow_period_eq_monodromy`
-/

public section

open Filter Function Matrix Metric Set Topology
open scoped ContDiff ENNReal Matrix.Norms.Operator NNReal

namespace ODE

section PeriodicTubeFlowTools

private lemma periodic_shift_mem_Icc_tube {T : ℝ} (hT : 0 < T) (t : ℝ) :
    ∃ k : ℤ, t - (k : ℝ) * T ∈ Icc (0 : ℝ) T := by
  refine ⟨⌊t / T⌋, ?_, ?_⟩
  · have hfl := Int.floor_le (t / T); rw [le_div_iff₀ hT] at hfl; linarith
  · have hlt := Int.lt_floor_add_one (t / T); rw [div_lt_iff₀ hT] at hlt; linarith

private noncomputable def clmToMatTube (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    let v := L (if j = 0 then (1, 0) else (0, 1))
    if i = 0 then v.1 else v.2

private lemma prodMatrixCLM_clmToMatTube (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
    prodMatrixCLM (clmToMatTube L) = L := by
  refine ContinuousLinearMap.ext fun p ↦ ?_
  have hp : p = p.1 • (1, (0 : ℝ)) + p.2 • (0, (1 : ℝ)) := by ext <;> simp
  conv_rhs => rw [hp, map_add, map_smul, map_smul]
  ext <;> simp [prodMatrixCLM_apply, clmToMatTube] <;> ring

private lemma norm_prodMatrixCLM_le_tube (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖prodMatrixCLM M‖ ≤ 2 * ‖M‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p ↦ ?_
  have hbd : ∀ i : Fin 2, ‖M i 0 * p.1 + M i 1 * p.2‖ ≤ 2 * ‖M‖ * ‖p‖ := fun i ↦ by
    have hi0 : |M i 0| ≤ ‖M‖ := by
      simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_linfty_opNorm M i 0
    have hi1 : |M i 1| ≤ ‖M‖ := by
      simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_linfty_opNorm M i 1
    calc ‖M i 0 * p.1 + M i 1 * p.2‖
        ≤ |M i 0| * |p.1| + |M i 1| * |p.2| := by
          simpa [Real.norm_eq_abs, abs_mul] using norm_add_le (M i 0 * p.1) (M i 1 * p.2)
      _ ≤ ‖M‖ * ‖p‖ + ‖M‖ * ‖p‖ := add_le_add
          (mul_le_mul hi0 (le_max_left _ _) (abs_nonneg _) (norm_nonneg _))
          (mul_le_mul hi1 (le_max_right _ _) (abs_nonneg _) (norm_nonneg _))
      _ = 2 * ‖M‖ * ‖p‖ := by ring
  simpa [prodMatrixCLM_apply, Prod.norm_def] using max_le (hbd 0) (hbd 1)

/-- **Schur–Cohn criterion for constant Hurwitz monodromy**: if `0 < T` and
`A : Matrix (Fin 2) (Fin 2) ℝ` is Hurwitz (`A.trace < 0` and `0 < A.det`), then the period-`T`
monodromy matrix `M := TauCeti.monodromyOp (fun _ ↦ A) T 0` satisfies the strict Schur--Cohn
stability inequalities `|M.det| < 1` and `|M.trace| < 1 + M.det`. -/
theorem monodromyOp_const_hurwitz_schurCohn {T : ℝ} (hT : 0 < T)
    {A : Matrix (Fin 2) (Fin 2) ℝ} (htr : A.trace < 0) (hdet : 0 < A.det) :
    let M := TauCeti.monodromyOp (fun _ ↦ A) T 0
    |M.det| < 1 ∧ |M.trace| < 1 + M.det := by
  intro M
  have hM_eq : M = TauCeti.dysonSeriesLeft (fun _ ↦ A) T := TauCeti.monodromyOp_zero_right _ _
  have hM_det : M.det = Real.exp (T * A.trace) := by
    rw [hM_eq, TauCeti.det_dysonSeriesLeft_matrix continuous_const T]
    simp [intervalIntegral.integral_const, smul_eq_mul]
  have hdet_Ioo : M.det ∈ Ioo 0 1 := by
    rw [hM_det]; exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hT htr)⟩
  have hgas := isGloballyAsymptoticallyStableIn_prodMatrixCLM htr hdet
  have hex_eig : ∀ ⦃ρ : ℝ⦄ ⦃v : Fin 2 → ℝ⦄, 1 ≤ |ρ| → v ≠ 0 → M *ᵥ v = ρ • v → False := by
    intro ρ v hρ hv heig
    let x : ℝ → ℝ × ℝ := fun t ↦
      let y := TauCeti.dysonSeriesLeft (fun _ ↦ A) t *ᵥ v
      (y 0, y 1)
    have hx_sol : IsGlobalForwardODESol (prodMatrixCLM A) univ (x 0) x := by
      refine ⟨rfl, fun _ _ ↦ mem_univ _, fun t _ ↦ ?_⟩
      have hd := TauCeti.hasDerivAt_dysonSeriesLeft_mulVec (A := fun _ : ℝ ↦ A) continuous_const v t
      have h0 := hasDerivAt_pi.mp hd 0
      have h1 := hasDerivAt_pi.mp hd 1
      have h_eq : (A *ᵥ (TauCeti.dysonSeriesLeft (fun _ ↦ A) t *ᵥ v)) 0 =
          (prodMatrixCLM A (x t)).1 ∧
          (A *ᵥ (TauCeti.dysonSeriesLeft (fun _ ↦ A) t *ᵥ v)) 1 =
          (prodMatrixCLM A (x t)).2 := by
        simp [x, prodMatrixCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      exact ((h_eq.1 ▸ h0).prodMk (h_eq.2 ▸ h1)).hasDerivWithinAt
    have htend : Tendsto x atTop (𝓝 0) := hgas.2.2 x hx_sol (mem_univ _)
    have hpow : ∀ n : ℕ, M ^ n *ᵥ v = (ρ ^ n) • v := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, heig, smul_smul,
          mul_comm, pow_succ']
    have hx_n : ∀ n : ℕ, ‖x ((n : ℝ) * T)‖ = |ρ| ^ n * max |v 0| |v 1| := fun n ↦ by
      have hdys : TauCeti.dysonSeriesLeft (fun _ ↦ A) ((n : ℝ) * T) = M ^ n := by
        rw [hM_eq]; exact TauCeti.dysonSeriesLeft_natCast_mul_of_periodic continuous_const
          (fun _ ↦ rfl) n
      have hvec : TauCeti.dysonSeriesLeft (fun _ ↦ A) ((n : ℝ) * T) *ᵥ v = (ρ ^ n) • v := by
        rw [hdys, hpow n]
      simp only [x, hvec, Pi.smul_apply, smul_eq_mul, Prod.norm_def, Real.norm_eq_abs, abs_mul,
        abs_pow]
      rw [← mul_max_of_nonneg _ _ (pow_nonneg (abs_nonneg ρ) n)]
    have hv_pos : 0 < max |v 0| |v 1| := by
      by_contra hle; push Not at hle
      exact hv (by
        ext i; fin_cases i <;>
          simp [abs_nonpos_iff.mp ((le_max_left _ _).trans hle),
            abs_nonpos_iff.mp ((le_max_right _ _).trans hle)])
    have htend_n : Tendsto (fun n : ℕ ↦ ‖x ((n : ℝ) * T)‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, norm_zero] using
        htend.norm.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hT)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend_n (max |v 0| |v 1| / 2) (half_pos hv_pos)
    have hge : max |v 0| |v 1| ≤ ‖x ((N : ℝ) * T)‖ := by
      rw [hx_n N]; exact le_mul_of_one_le_left hv_pos.le (one_le_pow₀ hρ)
    have hlt := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
    linarith
  have htr_abs : |M.trace| < 1 + M.det := by
    rw [abs_lt]; refine ⟨?_, ?_⟩
    · by_contra hle; push Not at hle
      rcases lt_or_eq_of_le hle with hlt | heq
      · obtain ⟨ρ, v, hρ, hv, heig⟩ :=
          exists_eigenvector_norm_gt_one_of_not_schurCohn (M := M) (Or.inl (by linarith))
        exact hex_eig hρ.le hv heig
      · have hdet_eq : (1 + M).det = 0 := by
          rw [Matrix.det_fin_two]
          simp only [Matrix.add_apply, Matrix.one_apply_eq,
            Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
            Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
          have htr_m := Matrix.trace_fin_two M
          have hdet_m := Matrix.det_fin_two M
          linarith
        obtain ⟨v, hv, hmv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet_eq
        have heig : M *ᵥ v = (-1 : ℝ) • v := by
          rw [Matrix.add_mulVec, Matrix.one_mulVec] at hmv
          ext i; have hi := congrFun hmv i; simp [eq_neg_of_add_eq_zero_right hi]
        exact hex_eig (by norm_num) hv heig
    · by_contra hle; push Not at hle
      rcases lt_or_eq_of_le hle with hlt | heq
      · obtain ⟨ρ, v, hρ, hv, heig⟩ :=
          exists_eigenvector_norm_gt_one_of_not_schurCohn (M := M) (Or.inr (by linarith))
        exact hex_eig hρ.le hv heig
      · have hdet_eq : (1 - M).det = 0 := by
          rw [Matrix.det_fin_two]
          simp only [Matrix.sub_apply, Matrix.one_apply_eq,
            Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
            Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), zero_sub]
          have htr_m := Matrix.trace_fin_two M
          have hdet_m := Matrix.det_fin_two M
          linarith
        obtain ⟨v, hv, hmv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet_eq
        have heig : M *ᵥ v = (1 : ℝ) • v := by
          rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hmv
          ext i; have hi := congrFun hmv i; simp [eq_of_sub_eq_zero hi |>.symm]
        exact hex_eig (by norm_num) hv heig
  exact ⟨abs_lt.mpr ⟨by linarith [hdet_Ioo.1], hdet_Ioo.2⟩, htr_abs⟩

/-- **Grönwall perturbation bound for matrix Dyson series**: on `[0, T]` (`0 ≤ T`), if
`‖A₁ t‖ ≤ K₁`, `‖A₂ t‖ ≤ K₂`, and `‖A₁ t - A₂ t‖ ≤ δ`, then
`‖dysonSeriesLeft A₁ T - dysonSeriesLeft A₂ T‖ ≤ T * Real.exp ((K₁ + K₂) * T) * δ`. -/
theorem dysonSeriesLeft_sub_le {T K₁ K₂ δ : ℝ} (hT : 0 ≤ T) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hδ : 0 ≤ δ) {A₁ A₂ : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hA₁ : Continuous A₁) (hA₂ : Continuous A₂)
    (hbd₁ : ∀ t ∈ Icc 0 T, ‖A₁ t‖ ≤ K₁) (hbd₂ : ∀ t ∈ Icc 0 T, ‖A₂ t‖ ≤ K₂)
    (hdiff : ∀ t ∈ Icc 0 T, ‖A₁ t - A₂ t‖ ≤ δ) :
    ‖TauCeti.dysonSeriesLeft A₁ T - TauCeti.dysonSeriesLeft A₂ T‖ ≤
      T * Real.exp ((K₁ + K₂) * T) * δ := by
  let Z₁ := TauCeti.dysonSeriesLeft A₁
  let Z₂ := TauCeti.dysonSeriesLeft A₂
  have hZ₂_bd : ∀ t ∈ Icc 0 T, ‖Z₂ t‖ ≤ Real.exp (K₂ * T) := fun t ht ↦ by
    have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := Z₂) (f' := fun s ↦ A₂ s * Z₂ s) (a := 0) (b := T) (δ := 1) (K := K₂) (ε := 0)
      (TauCeti.continuous_dysonSeriesLeft hA₂).continuousOn
      (fun s _ ↦ (TauCeti.hasDerivAt_dysonSeriesLeft hA₂ s).hasDerivWithinAt)
      (by
        simp only [Z₂, TauCeti.dysonSeriesLeft_zero]
        change ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 1
        rw [Matrix.linfty_opNorm_def]
        exact_mod_cast Finset.sup_le fun i _ ↦ by
          fin_cases i <;> simp [Fin.sum_univ_two, Matrix.one_apply])
      (fun s hs ↦ by
        rw [add_zero]
        exact (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (hbd₂ s (Ico_subset_Icc_self hs)) (norm_nonneg _)))
      t ht
    rw [gronwallBound_ε0, one_mul, sub_zero] at hgr
    exact hgr.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK₂))
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := fun s ↦ Z₁ s - Z₂ s) (f' := fun s ↦ A₁ s * (Z₁ s - Z₂ s) + (A₁ s - A₂ s) * Z₂ s)
    (a := 0) (b := T) (δ := 0) (K := K₁) (ε := Real.exp (K₂ * T) * δ)
    ((TauCeti.continuous_dysonSeriesLeft hA₁).sub
      (TauCeti.continuous_dysonSeriesLeft hA₂)).continuousOn
    (fun s _ ↦ (((TauCeti.hasDerivAt_dysonSeriesLeft hA₁ s).sub
      (TauCeti.hasDerivAt_dysonSeriesLeft hA₂ s)).congr_deriv (by
        simp only [mul_sub, sub_mul]; abel)).hasDerivWithinAt)
    (by simp [Z₁, Z₂, TauCeti.dysonSeriesLeft_zero])
    (fun s hs ↦ by
      have hsIcc := Ico_subset_Icc_self hs
      calc ‖A₁ s * (Z₁ s - Z₂ s) + (A₁ s - A₂ s) * Z₂ s‖
          ≤ ‖A₁ s * (Z₁ s - Z₂ s)‖ + ‖(A₁ s - A₂ s) * Z₂ s‖ := norm_add_le _ _
        _ ≤ ‖A₁ s‖ * ‖Z₁ s - Z₂ s‖ + ‖A₁ s - A₂ s‖ * ‖Z₂ s‖ :=
            add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ ≤ K₁ * ‖Z₁ s - Z₂ s‖ + Real.exp (K₂ * T) * δ := by
            rw [mul_comm (Real.exp (K₂ * T)) δ]
            exact add_le_add (mul_le_mul_of_nonneg_right (hbd₁ s hsIcc) (norm_nonneg _))
              (mul_le_mul (hdiff s hsIcc) (hZ₂_bd s hsIcc) (norm_nonneg _) hδ))
    T ⟨hT, le_rfl⟩
  rw [sub_zero] at hgr
  have hgb := TauCeti.gronwallBound_zero_le_mul_exp (x := T) hK₁
    (mul_nonneg (Real.exp_pos (K₂ * T)).le hδ)
  calc ‖Z₁ T - Z₂ T‖ ≤ gronwallBound 0 K₁ (Real.exp (K₂ * T) * δ) T := hgr
    _ ≤ Real.exp (K₂ * T) * δ * T * Real.exp (K₁ * T) := hgb
    _ = T * (Real.exp (K₁ * T) * Real.exp (K₂ * T)) * δ := by ring
    _ = T * Real.exp ((K₁ + K₂) * T) * δ := by rw [← Real.exp_add]; ring_nf

/-- **Openness of the `2 × 2` strict Schur--Cohn triangle**: any matrix `M₀` satisfying
`|M₀.det| < 1` and `|M₀.trace| < 1 + M₀.det` admits a positive operator-norm ball in which
these strict inequalities persist. -/
theorem schurCohn_open_ball {M₀ : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : |M₀.det| < 1) (htr : |M₀.trace| < 1 + M₀.det) :
    ∃ η > 0, ∀ M : Matrix (Fin 2) (Fin 2) ℝ, ‖M - M₀‖ < η →
      |M.det| < 1 ∧ |M.trace| < 1 + M.det := by
  let φ : Matrix (Fin 2) (Fin 2) ℝ → ℝ := fun M ↦ min (1 - |M.det|) (1 + M.det - |M.trace|)
  have hφ_cont : Continuous φ := by
    have hdet_c : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M.det) := continuous_id.matrix_det
    have h00 : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) :=
      continuous_pi_iff.mp (continuous_pi_iff.mp continuous_id 0) 0
    have h11 : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) :=
      continuous_pi_iff.mp (continuous_pi_iff.mp continuous_id 1) 1
    have htr_c : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M.trace) :=
      (h00.add h11).congr fun M ↦ (Matrix.trace_fin_two M).symm
    exact (continuous_const.sub hdet_c.abs).min ((continuous_const.add hdet_c).sub htr_c.abs)
  have hφ0 : 0 < φ M₀ := lt_min (by linarith) (by linarith)
  obtain ⟨η, hη, hη_ball⟩ := Metric.continuousAt_iff.mp hφ_cont.continuousAt (φ M₀ / 2)
    (half_pos hφ0)
  refine ⟨η, hη, fun M hM ↦ ?_⟩
  have hd : |φ M - φ M₀| < φ M₀ / 2 := hη_ball (by simpa [dist_eq_norm] using hM)
  have hφM : 0 < φ M := by linarith [(abs_lt.mp hd).1]
  exact ⟨by linarith [lt_min_iff.mp hφM |>.1], by linarith [lt_min_iff.mp hφM |>.2]⟩

/-- **Quadratic-norm equivalence on `ℝ × ℝ`**: for any symmetric positive-definite matrix
`P : Matrix (Fin 2) (Fin 2) ℝ`, there exist `0 < c₁ ≤ c₂` such that
`c₁ * ‖v‖ ≤ √(dotProduct ![v.1, v.2] (P *ᵥ ![v.1, v.2])) ≤ c₂ * ‖v‖` for all `v : ℝ × ℝ`. -/
theorem prodFinTwo_posDef_norm_equiv (P : Matrix (Fin 2) (Fin 2) ℝ) (hP : P.PosDef) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ v : ℝ × ℝ,
      let nP := Real.sqrt (dotProduct ![v.1, v.2] (P *ᵥ ![v.1, v.2]))
      c₁ * ‖v‖ ≤ nP ∧ nP ≤ c₂ * ‖v‖ := by
  let S_sph : Set (ℝ × ℝ) := {v : ℝ × ℝ | max |v.1| |v.2| = 1}
  have hS_comp : IsCompact S_sph :=
    isCompact_of_isClosed_isBounded (isClosed_eq (by fun_prop) continuous_const)
      (isBounded_iff_forall_norm_le.mpr ⟨1, fun v hv ↦ by simpa [Prod.norm_def] using le_of_eq hv⟩)
  let q : ℝ × ℝ → ℝ := fun v ↦ dotProduct ![v.1, v.2] (P *ᵥ ![v.1, v.2])
  have hq_cont : Continuous q := by
    dsimp [q]; simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; fun_prop
  obtain ⟨w_min, hw_mem, hw_min⟩ :=
    hS_comp.exists_isMinOn ⟨(1, 0), by simp [S_sph]⟩ hq_cont.continuousOn
  have hw_ne : (![w_min.1, w_min.2] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by
    have hm : max |w_min.1| |w_min.2| = 1 := hw_mem
    simp [show w_min.1 = 0 by simpa using congrFun h0 0,
      show w_min.2 = 0 by simpa using congrFun h0 1] at hm
  have hm_pos : 0 < q w_min := by
    simpa only [q, star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hP).2 hw_ne
  let c₁ : ℝ := Real.sqrt (q w_min)
  let B : ℝ := Real.sqrt (2 * (|P 0 0| + |P 0 1| + |P 1 0| + |P 1 1| + 1))
  let c₂ : ℝ := B + c₁
  have hc₁ : 0 < c₁ := Real.sqrt_pos.mpr hm_pos
  have hc₁₂ : c₁ ≤ c₂ := by
    dsimp [c₂]; linarith [Real.sqrt_nonneg (2 * (|P 0 0| + |P 0 1| + |P 1 0| + |P 1 1| + 1))]
  refine ⟨c₁, c₂, hc₁, hc₁₂, fun v ↦ ?_⟩
  dsimp only; refine ⟨?_, ?_⟩
  · by_cases hv0 : ‖v‖ = 0
    · simp [hv0]
    · have hnv : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
      let u : ℝ × ℝ := (‖v‖⁻¹ * v.1, ‖v‖⁻¹ * v.2)
      have hu_mem : u ∈ S_sph := by
        have hmax : max |v.1| |v.2| = ‖v‖ := by simp [Prod.norm_def]
        dsimp [S_sph, u]
        rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hnv),
          ← mul_max_of_nonneg _ _ (inv_nonneg.mpr hnv.le), hmax, inv_mul_cancel₀ hnv.ne']
      have hqv_eq : q v = ‖v‖ ^ 2 * q u := by
        dsimp [q, u]; simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [hnv.ne']
      have hsq : (c₁ * ‖v‖) ^ 2 ≤ q v := by
        rw [hqv_eq, mul_pow, Real.sq_sqrt hm_pos.le, mul_comm (q w_min)]
        exact mul_le_mul_of_nonneg_left (hw_min hu_mem) (sq_nonneg _)
      exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq)
  · have h1 : q v ≤ (|P 0 0| + |P 0 1| + |P 1 0| + |P 1 1| + 1) * (v.1 ^ 2 + v.2 ^ 2) := by
      have hval : q v = P 0 0 * v.1 ^ 2 + (P 0 1 + P 1 0) * (v.1 * v.2) + P 1 1 * v.2 ^ 2 := by
        dsimp [q]; simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one]; ring
      have hxy : |v.1 * v.2| ≤ v.1 ^ 2 + v.2 ^ 2 := by
        rw [abs_mul]; nlinarith [sq_nonneg (|v.1| - |v.2|), sq_abs v.1, sq_abs v.2]
      have ha : P 0 0 * v.1 ^ 2 ≤ |P 0 0| * (v.1 ^ 2 + v.2 ^ 2) :=
        (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (abs_nonneg _))
      have hb : P 1 1 * v.2 ^ 2 ≤ |P 1 1| * (v.1 ^ 2 + v.2 ^ 2) :=
        (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (abs_nonneg _))
      have hc : (P 0 1 + P 1 0) * (v.1 * v.2) ≤ (|P 0 1| + |P 1 0|) * (v.1 ^ 2 + v.2 ^ 2) :=
        (le_abs_self _).trans (by
          rw [abs_mul]; exact mul_le_mul (abs_add_le _ _) hxy (abs_nonneg _) (by positivity))
      nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    have h2 : v.1 ^ 2 + v.2 ^ 2 ≤ 2 * ‖v‖ ^ 2 := by
      have hv1 : |v.1| ≤ ‖v‖ := le_max_left _ _
      have hv2 : |v.2| ≤ ‖v‖ := le_max_right _ _
      nlinarith [sq_abs v.1, sq_abs v.2, abs_nonneg v.1, abs_nonneg v.2, norm_nonneg v]
    have hB_sq : B ^ 2 = 2 * (|P 0 0| + |P 0 1| + |P 1 0| + |P 1 1| + 1) :=
      Real.sq_sqrt (by positivity)
    have hsq : q v ≤ (c₂ * ‖v‖) ^ 2 := by
      have hqB : q v ≤ B ^ 2 * ‖v‖ ^ 2 :=
        (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq (by rw [hB_sq]; ring)
      have hBc₂ : B ^ 2 ≤ c₂ ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) (by dsimp [c₂]; linarith) 2
      exact (hqB.trans (mul_le_mul_of_nonneg_right hBc₂ (sq_nonneg _))).trans_eq (by ring)
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))

/-- **Triangle inequality for `2 × 2` positive-definite quadratic norms on `ℝ × ℝ`**. -/
theorem posDef_norm_triangle (P : Matrix (Fin 2) (Fin 2) ℝ) (hP : P.PosDef) (a b : ℝ × ℝ) :
    Real.sqrt (dotProduct ![(a + b).1, (a + b).2] (P *ᵥ ![(a + b).1, (a + b).2])) ≤
      Real.sqrt (dotProduct ![a.1, a.2] (P *ᵥ ![a.1, a.2])) +
        Real.sqrt (dotProduct ![b.1, b.2] (P *ᵥ ![b.1, b.2])) := by
  let nP : ℝ × ℝ → ℝ := fun z ↦ Real.sqrt (dotProduct ![z.1, z.2] (P *ᵥ ![z.1, z.2]))
  have hnonneg : ∀ z : ℝ × ℝ, 0 ≤ dotProduct ![z.1, z.2] (P *ᵥ ![z.1, z.2]) := fun z ↦ by
    by_cases hz : (![z.1, z.2] : Fin 2 → ℝ) = 0
    · simp [hz]
    · simpa only [star_trivial] using ((Matrix.posDef_iff_dotProduct_mulVec.mp hP).2 hz).le
  have hP01 : P 0 1 = P 1 0 :=
    congrFun (congrFun (Matrix.posDef_iff_dotProduct_mulVec.mp hP).1 1) 0
  have hexp : ∀ t : ℝ,
      dotProduct ![a.1 + t * b.1, a.2 + t * b.2] (P *ᵥ ![a.1 + t * b.1, a.2 + t * b.2]) =
        nP a ^ 2 + 2 * t * dotProduct ![a.1, a.2] (P *ᵥ ![b.1, b.2]) + t ^ 2 * nP b ^ 2 :=
    fun t ↦ by
      dsimp [nP]; rw [Real.sq_sqrt (hnonneg a), Real.sq_sqrt (hnonneg b)]
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, hP01]; ring
  have h_cs : |dotProduct ![a.1, a.2] (P *ᵥ ![b.1, b.2])| ≤ nP a * nP b := by
    have hdisc : dotProduct ![a.1, a.2] (P *ᵥ ![b.1, b.2]) ^ 2 ≤ nP a ^ 2 * nP b ^ 2 := by
      by_cases hb0 : nP b = 0
      · by_contra hgt
        let d := dotProduct ![a.1, a.2] (P *ᵥ ![b.1, b.2])
        have hd0 : d ≠ 0 := fun h ↦ hgt (by simp [d, h, hb0])
        have h1 := hnonneg (a.1 + (-(nP a ^ 2 + 1) / (2 * d)) * b.1,
          a.2 + (-(nP a ^ 2 + 1) / (2 * d)) * b.2)
        dsimp only at h1; rw [hexp, hb0] at h1
        have hval : nP a ^ 2 + 2 * (-(nP a ^ 2 + 1) / (2 * d)) * d +
            (-(nP a ^ 2 + 1) / (2 * d)) ^ 2 * 0 ^ 2 = -1 := by
          field_simp [hd0]; ring
        linarith
      · have hb_pos : 0 < nP b := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hb0)
        have h1 := hnonneg (a.1 + (-dotProduct ![a.1, a.2] (P *ᵥ ![b.1, b.2]) / nP b ^ 2) * b.1,
            a.2 + (-dotProduct ![a.1, a.2] (P *ᵥ ![b.1, b.2]) / nP b ^ 2) * b.2)
        dsimp only at h1; rw [hexp] at h1; field_simp [pow_ne_zero 2 hb_pos.ne'] at h1; nlinarith
    have h1 : |dotProduct ![a.1, a.2] (P *ᵥ ![b.1, b.2])| ≤ Real.sqrt (nP a ^ 2 * nP b ^ 2) :=
      abs_le.mpr (abs_le_of_sq_le_sq' (by rw [Real.sq_sqrt (by positivity)]; exact hdisc)
        (Real.sqrt_nonneg _))
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.sqrt_nonneg _),
      Real.sqrt_sq (Real.sqrt_nonneg _)] at h1
  have hsq : nP (a + b) ^ 2 ≤ (nP a + nP b) ^ 2 := by
    dsimp [nP]
    rw [Real.sq_sqrt (by simpa [Prod.fst_add, Prod.snd_add] using hnonneg (a + b))]
    have h1 := hexp 1; simp only [one_mul, one_pow] at h1; rw [h1]
    nlinarith [le_abs_self (dotProduct ![a.1, a.2] (P *ᵥ ![b.1, b.2]))]
  calc nP (a + b) = Real.sqrt (nP (a + b) ^ 2) := (Real.sqrt_sq (Real.sqrt_nonneg _)).symm
    _ ≤ Real.sqrt ((nP a + nP b) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = nP a + nP b := Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

private noncomputable def tubeCutoff (xBar : ℝ → ℝ × ℝ) (r₁ r₂ t : ℝ) (z : ℝ × ℝ) : ℝ :=
  Real.smoothTransition
    ((r₂ ^ 2 - ((z.1 - (xBar t).1) ^ 2 + (z.2 - (xBar t).2) ^ 2)) / (r₂ ^ 2 - r₁ ^ 2))

/-- **Smooth periodic tubular cutoff extension**: for any `0 < r₁ < r₂`, there exists a constant
`C_chi ≥ 0` (depending only on `(r₁, r₂)`) such that for any period `T > 0`, `T`-periodic `C¹`
curve `xBar`, and `T`-periodic `C¹` field `v` defined on `{q | ‖q.2 - xBar q.1‖ < 2 * r₂}`,
multiplying `v` by a smooth cutoff around `xBar` yields a globally `C¹`, `T`-periodic extension
`v_cut` with globally Lipschitz suspension, agreeing with `v` on `{‖z - xBar t‖ ≤ r₁ / 2}`, such
that whenever `‖v t z‖ ≤ Mv` and `‖fderiv ℝ (v t) z‖ ≤ M_Dv` on `[0, T] × {‖z - xBar t‖ ≤ r₂}`,
we have `‖v_cut t z‖ ≤ Mv` and `‖fderiv ℝ (v_cut t) z‖ ≤ C_chi * Mv + M_Dv` everywhere. -/
theorem smooth_periodic_tube_extension {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) :
    ∃ C_chi ≥ 0, ∀ {T : ℝ}, 0 < T →
      ∀ {xBar : ℝ → ℝ × ℝ}, ContDiff ℝ 1 xBar → Function.Periodic xBar T →
      ∀ {v : ℝ → (ℝ × ℝ) → (ℝ × ℝ)},
        ContDiffOn ℝ 1 (Function.uncurry v) {q : ℝ × (ℝ × ℝ) | ‖q.2 - xBar q.1‖ < 2 * r₂} →
        (∀ t z, v (t + T) z = v t z) →
        ∃ v_cut : ℝ → (ℝ × ℝ) → (ℝ × ℝ),
          (∀ t z, v_cut (t + T) z = v_cut t z) ∧
          ContDiff ℝ 1 (Function.uncurry v_cut) ∧
          (∃ K_lip : ℝ≥0, LipschitzWith K_lip (TauCeti.timeDependentSuspension v_cut)) ∧
          (∀ t z, ‖z - xBar t‖ ≤ r₁ / 2 → v_cut t z = v t z) ∧
          (∀ {Mv M_Dv : ℝ},
            (∀ t ∈ Icc (0 : ℝ) T, ∀ z : ℝ × ℝ, ‖z - xBar t‖ ≤ r₂ →
              ‖v t z‖ ≤ Mv ∧ ‖fderiv ℝ (v t) z‖ ≤ M_Dv) →
            (∀ t z, ‖v_cut t z‖ ≤ Mv) ∧
            (∀ t z, ‖fderiv ℝ (v_cut t) z‖ ≤ C_chi * Mv + M_Dv)) := by
  obtain ⟨L_st, hL_st⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  have hL_st0 : 0 ≤ L_st := (norm_nonneg _).trans (hL_st 0)
  have hden_pos : 0 < r₂ ^ 2 - r₁ ^ 2 := by nlinarith
  let C_chi : ℝ := L_st * (4 * r₂) / (r₂ ^ 2 - r₁ ^ 2)
  have hC_chi0 : 0 ≤ C_chi := div_nonneg (mul_nonneg hL_st0 (by linarith)) hden_pos.le
  refine ⟨C_chi, hC_chi0, fun {T} hT {xBar} hxBar_c1 hxBar_per {v} hv_c1 hv_per ↦ ?_⟩
  let χ : ℝ × (ℝ × ℝ) → ℝ := fun q ↦ tubeCutoff xBar r₁ r₂ q.1 q.2
  have hχ_nonneg : ∀ q, 0 ≤ χ q := fun q ↦ Real.smoothTransition.nonneg _
  have hχ_le_one : ∀ q, χ q ≤ 1 := fun q ↦ Real.smoothTransition.le_one _
  have hχ_cd : ContDiff ℝ 1 χ := by
    have h1 : ContDiff ℝ 1 (fun q : ℝ × (ℝ × ℝ) ↦ q.2.1 - (xBar q.1).1) :=
      (contDiff_fst.comp contDiff_snd).sub (contDiff_fst.comp (hxBar_c1.comp contDiff_fst))
    have h2 : ContDiff ℝ 1 (fun q : ℝ × (ℝ × ℝ) ↦ q.2.2 - (xBar q.1).2) :=
      (contDiff_snd.comp contDiff_snd).sub (contDiff_snd.comp (hxBar_c1.comp contDiff_fst))
    exact (Real.smoothTransition.contDiff (n := 1)).comp
      ((contDiff_const.sub ((h1.pow 2).add (h2.pow 2))).div_const _)
  have hχ_per : ∀ t z, χ (t + T, z) = χ (t, z) := fun t z ↦ by
    dsimp [χ, tubeCutoff]; rw [hxBar_per t]
  have hχ_one : ∀ t z, ‖z - xBar t‖ ≤ r₁ / 2 → χ (t, z) = 1 := fun t z hz ↦ by
    have hsq1 : (z.1 - (xBar t).1) ^ 2 ≤ (r₁ / 2) ^ 2 := by
      simpa only [Real.norm_eq_abs, sq_abs, Prod.fst_sub] using
        pow_le_pow_left₀ (norm_nonneg _) ((le_max_left _ _).trans hz) 2
    have hsq2 : (z.2 - (xBar t).2) ^ 2 ≤ (r₁ / 2) ^ 2 := by
      simpa only [Real.norm_eq_abs, sq_abs, Prod.snd_sub] using
        pow_le_pow_left₀ (norm_nonneg _) ((le_max_right _ _).trans hz) 2
    exact Real.smoothTransition.one_of_one_le ((one_le_div hden_pos).mpr (by nlinarith))
  have hχ_zero : ∀ t z, r₂ ≤ ‖z - xBar t‖ → χ (t, z) = 0 := fun t z hz ↦ by
    have hmax : r₂ ^ 2 ≤ ‖z - xBar t‖ ^ 2 := pow_le_pow_left₀ (by linarith) hz 2
    have hnorm : ‖z - xBar t‖ ^ 2 ≤ (z.1 - (xBar t).1) ^ 2 + (z.2 - (xBar t).2) ^ 2 := by
      rw [Prod.norm_def, max_def]; split_ifs <;> simp [sq_abs] <;>
        nlinarith [sq_nonneg (z.1 - (xBar t).1), sq_nonneg (z.2 - (xBar t).2)]
    exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hden_pos.le)
  let W₁ : Set (ℝ × (ℝ × ℝ)) := {q : ℝ × (ℝ × ℝ) | ‖q.2 - xBar q.1‖ < 2 * r₂}
  let W₂ : Set (ℝ × (ℝ × ℝ)) := {q : ℝ × (ℝ × ℝ) | r₂ < ‖q.2 - xBar q.1‖}
  have hW₁_open : IsOpen W₁ :=
    isOpen_lt (continuous_snd.sub (hxBar_c1.continuous.comp continuous_fst)).norm continuous_const
  have hW₂_open : IsOpen W₂ :=
    isOpen_lt continuous_const (continuous_snd.sub (hxBar_c1.continuous.comp continuous_fst)).norm
  let v_cut : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun t z ↦
    if ‖z - xBar t‖ < 2 * r₂ then χ (t, z) • v t z else 0
  have hv_cut_per : ∀ t z, v_cut (t + T) z = v_cut t z := fun t z ↦ by
    dsimp [v_cut]; rw [hxBar_per t, hχ_per t z, hv_per t z]
  have hv_cut_cd : ContDiff ℝ 1 (Function.uncurry v_cut) := by
    rw [contDiff_iff_contDiffAt]; intro q
    by_cases hq : ‖q.2 - xBar q.1‖ < 2 * r₂
    · have hev : Function.uncurry v_cut =ᶠ[𝓝 q] fun p : ℝ × (ℝ × ℝ) ↦ χ p • v p.1 p.2 :=
        Filter.mem_of_superset (hW₁_open.mem_nhds hq) fun p (hp : ‖p.2 - xBar p.1‖ < 2 * r₂) ↦
          by simp [Function.uncurry, v_cut, hp]
      exact (hχ_cd.contDiffAt.smul (hv_c1.contDiffAt (hW₁_open.mem_nhds hq))).congr_of_eventuallyEq
        hev
    · have hq_gt : q ∈ W₂ := by
        change r₂ < ‖q.2 - xBar q.1‖
        linarith [not_lt.mp hq, hr₁, hr₁₂]
      have hev : Function.uncurry v_cut =ᶠ[𝓝 q] fun _ ↦ (0 : ℝ × ℝ) :=
        Filter.mem_of_superset (hW₂_open.mem_nhds hq_gt)
          fun p (hp : r₂ < ‖p.2 - xBar p.1‖) ↦ by
            change (if ‖p.2 - xBar p.1‖ < 2 * r₂ then χ (p.1, p.2) • v p.1 p.2 else 0) = 0
            split_ifs with hp1
            · rw [hχ_zero p.1 p.2 hp.le, zero_smul]
            · rfl
      exact (contDiffAt_const (c := (0 : ℝ × ℝ))).congr_of_eventuallyEq hev
  have hv_cut_lip : ∃ K_lip : ℝ≥0, LipschitzWith K_lip (TauCeti.timeDependentSuspension v_cut) := by
    let K_box : Set (ℝ × (ℝ × ℝ)) := {q : ℝ × (ℝ × ℝ) | q.1 ∈ Icc 0 T ∧ ‖q.2 - xBar q.1‖ ≤ r₂}
    have hK_cpt : IsCompact K_box := by
      refine isCompact_of_isClosed_isBounded
        ((isClosed_Icc.preimage continuous_fst).inter (isClosed_le
          (continuous_snd.sub (hxBar_c1.continuous.comp continuous_fst)).norm continuous_const))
        ?_
      obtain ⟨Mx, hMx⟩ := isCompact_Icc.bddAbove_image
        (hxBar_c1.continuous.norm.continuousOn (s := Icc 0 T))
      refine isBounded_iff_forall_norm_le.mpr ⟨max T (max Mx 0 + r₂), fun q hq ↦ max_le
        (by rw [Real.norm_eq_abs, abs_of_nonneg hq.1.1]; exact hq.1.2.trans (le_max_left _ _)) ?_⟩
      have htri : ‖q.2‖ ≤ ‖q.2 - xBar q.1‖ + ‖xBar q.1‖ := by
        simpa using norm_add_le (q.2 - xBar q.1) (xBar q.1)
      have hxb : ‖xBar q.1‖ ≤ max Mx 0 := (hMx ⟨q.1, hq.1, rfl⟩).trans (le_max_left _ _)
      exact (htri.trans (by linarith [hq.2])).trans (le_max_right _ _)
    obtain ⟨M₀, hM₀⟩ := hK_cpt.bddAbove_image
      ((hv_cut_cd.continuous_fderiv one_ne_zero).norm.continuousOn (s := K_box))
    let M_bd : ℝ := max M₀ 0
    have hfd_bd : ∀ q : ℝ × (ℝ × ℝ), ‖fderiv ℝ (Function.uncurry v_cut) q‖ ≤ M_bd := fun q ↦ by
      obtain ⟨k, hk⟩ := periodic_shift_mem_Icc_tube hT q.1
      let q₀ : ℝ × (ℝ × ℝ) := (q.1 - (k : ℝ) * T, q.2)
      have hper_ev : Function.uncurry v_cut =ᶠ[𝓝 q]
          fun p : ℝ × (ℝ × ℝ) ↦ Function.uncurry v_cut (p.1 - (k : ℝ) * T, p.2) :=
        Eventually.of_forall fun p ↦ by
          have hp : Function.Periodic (fun r ↦ v_cut r p.2) T := fun r ↦ hv_cut_per r p.2
          simpa [Function.uncurry] using (hp.sub_int_mul_eq k).symm
      have hfd_eq : ‖fderiv ℝ (Function.uncurry v_cut) q‖ =
          ‖fderiv ℝ (Function.uncurry v_cut) q₀‖ := by
        have hTmap : HasFDerivAt (fun p : ℝ × (ℝ × ℝ) ↦ (p.1 - (k : ℝ) * T, p.2))
            (ContinuousLinearMap.id ℝ (ℝ × (ℝ × ℝ))) q :=
          (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.sub_const ((k : ℝ) * T)).prodMk
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt).congr_fderiv
            (ContinuousLinearMap.ext fun v ↦ by ext <;> simp)
        have hcomp :=
          ((hv_cut_cd.differentiable one_ne_zero q₀).hasFDerivAt.comp q hTmap).congr_of_eventuallyEq
            hper_ev
        rw [hcomp.fderiv, ContinuousLinearMap.comp_id]
      rw [hfd_eq]
      by_cases hq₀ : q₀ ∈ K_box
      · exact (hM₀ ⟨q₀, hq₀, rfl⟩).trans (le_max_left _ _)
      · have hr2_lt : r₂ < ‖q₀.2 - xBar q₀.1‖ := by
          by_contra hle; push Not at hle; exact hq₀ ⟨hk, hle⟩
        have hev0 : Function.uncurry v_cut =ᶠ[𝓝 q₀] fun _ ↦ (0 : ℝ × ℝ) :=
          Filter.mem_of_superset (hW₂_open.mem_nhds hr2_lt)
            fun p (hp : r₂ < ‖p.2 - xBar p.1‖) ↦ by
              change (if ‖p.2 - xBar p.1‖ < 2 * r₂ then χ (p.1, p.2) • v p.1 p.2 else 0) = 0
              split_ifs
              · rw [hχ_zero p.1 p.2 hp.le, zero_smul]
              · rfl
        rw [hev0.fderiv_eq, fderiv_const_apply, norm_zero]; exact le_max_right _ _
    let K_lip : ℝ≥0 := ⟨M_bd + 1, by positivity⟩
    refine ⟨K_lip, ?_⟩
    rw [show TauCeti.timeDependentSuspension v_cut =
        fun q : ℝ × (ℝ × ℝ) ↦ ((1 : ℝ), Function.uncurry v_cut q) from
      funext fun ⟨τ, y⟩ ↦ by simp [TauCeti.timeDependentSuspension_apply]]
    refine lipschitzWith_of_nnNorm_fderiv_le
      ((differentiable_const (1 : ℝ)).prodMk (hv_cut_cd.differentiable one_ne_zero)) fun q ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    have hd2 := (hv_cut_cd.differentiable one_ne_zero q).hasFDerivAt
    rw [((hasFDerivAt_const (1 : ℝ) q).prodMk hd2).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ K_lip.2 fun w ↦ ?_
    simp only [ContinuousLinearMap.prod_apply, zero_apply, K_lip]
    rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
    exact ((fderiv ℝ (Function.uncurry v_cut) q).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right ((hfd_bd q).trans (le_add_of_nonneg_right zero_le_one))
        (norm_nonneg w))
  refine ⟨v_cut, hv_cut_per, hv_cut_cd, hv_cut_lip,
    fun t z hz ↦ by
      have hlt : ‖z - xBar t‖ < 2 * r₂ := by linarith
      simp [v_cut, hlt, hχ_one t z hz],
    fun {Mv M_Dv} hv_bd ↦ ?_⟩
  have hbd0 := hv_bd 0 ⟨le_rfl, hT.le⟩ (xBar 0) (by rw [sub_self, norm_zero]; linarith)
  have hMv : 0 ≤ Mv := (norm_nonneg _).trans hbd0.1
  have hMDv : 0 ≤ M_Dv := (norm_nonneg _).trans hbd0.2
  have hv_cut_bd_val : ∀ t z, ‖v_cut t z‖ ≤ Mv := fun t z ↦ by
    obtain ⟨k, hk⟩ := periodic_shift_mem_Icc_tube hT t
    let t₀ : ℝ := t - (k : ℝ) * T
    have hpeq : v_cut t z = v_cut t₀ z :=
      ((show Function.Periodic (fun r ↦ v_cut r z) T from fun r ↦ hv_cut_per r z).sub_int_mul_eq
        k).symm
    rw [hpeq]
    by_cases hz : ‖z - xBar t₀‖ ≤ r₂
    · have hz2 : ‖z - xBar t₀‖ < 2 * r₂ := by linarith
      simp only [v_cut, hz2, ↓reduceIte, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (hχ_nonneg (t₀, z))]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχ_le_one (t₀, z))).trans
        (hv_bd t₀ hk z hz).1
    · push Not at hz
      dsimp [v_cut]; split_ifs
      · rw [hχ_zero t₀ z hz.le, zero_smul, norm_zero]; exact hMv
      · rw [norm_zero]; exact hMv
  have hv_cut_bd_fd : ∀ t z, ‖fderiv ℝ (v_cut t) z‖ ≤ C_chi * Mv + M_Dv := fun t z ↦ by
    obtain ⟨k, hk⟩ := periodic_shift_mem_Icc_tube hT t
    let t₀ : ℝ := t - (k : ℝ) * T
    have hfun_eq : v_cut t = v_cut t₀ := funext fun z' ↦
      ((show Function.Periodic (fun r ↦ v_cut r z') T from fun r ↦ hv_cut_per r z').sub_int_mul_eq
        k).symm
    rw [hfun_eq]
    by_cases hz : r₂ < ‖z - xBar t₀‖
    · have hopen_gt : IsOpen {w : ℝ × ℝ | r₂ < ‖w - xBar t₀‖} :=
        isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
      have hev0 : v_cut t₀ =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ × ℝ) := by
        filter_upwards [hopen_gt.mem_nhds hz] with w (hw : r₂ < ‖w - xBar t₀‖)
        simp only [v_cut]; split_ifs
        · rw [hχ_zero t₀ w hw.le, zero_smul]
        · rfl
      rw [hev0.fderiv_eq, fderiv_const_apply, norm_zero]; positivity
    · push Not at hz
      have hz2 : ‖z - xBar t₀‖ < 2 * r₂ := by linarith
      have hW₁_slice : IsOpen {w : ℝ × ℝ | ‖w - xBar t₀‖ < 2 * r₂} :=
        isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
      have hev : v_cut t₀ =ᶠ[𝓝 z] fun w ↦ χ (t₀, w) • v t₀ w :=
        Filter.mem_of_superset (hW₁_slice.mem_nhds hz2)
          fun w (hw : ‖w - xBar t₀‖ < 2 * r₂) ↦ by simp [v_cut, hw]
      rw [hev.fderiv_eq]
      have hχ_slice : HasFDerivAt (fun w ↦ χ (t₀, w))
          (fderiv ℝ (fun w ↦ χ (t₀, w)) z) z :=
        ((hχ_cd.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero z).hasFDerivAt
      have hv_slice : HasFDerivAt (v t₀) (fderiv ℝ (v t₀) z) z := by
        have hcd := hv_c1.comp ((contDiff_const.prodMk contDiff_id :
            ContDiff ℝ 1 fun w : ℝ × ℝ ↦ (t₀, w)).contDiffOn
            (s := {w : ℝ × ℝ | ‖w - xBar t₀‖ < 2 * r₂}))
          (fun w (hw : ‖w - xBar t₀‖ < 2 * r₂) ↦ hw)
        exact (hcd.contDiffAt (hW₁_slice.mem_nhds hz2)).differentiableAt one_ne_zero |>.hasFDerivAt
      have hfd_prod := (hχ_slice.smul hv_slice).fderiv
      change ‖fderiv ℝ (fun w ↦ χ (t₀, w) • v t₀ w) z‖ ≤ C_chi * Mv + M_Dv
      rw [show (fun w ↦ χ (t₀, w) • v t₀ w) = (fun w ↦ χ (t₀, w)) • v t₀ from rfl, hfd_prod]
      have hχ_fd_bd : ‖fderiv ℝ (fun w ↦ χ (t₀, w)) z‖ ≤ C_chi := by
        let g_sq : ℝ × ℝ → ℝ := fun w ↦
          (r₂ ^ 2 - ((w.1 - (xBar t₀).1) ^ 2 + (w.2 - (xBar t₀).2) ^ 2)) / (r₂ ^ 2 - r₁ ^ 2)
        have hg1 : HasFDerivAt (fun w : ℝ × ℝ ↦ (w.1 - (xBar t₀).1) ^ 2)
            ((2 * (z.1 - (xBar t₀).1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
          (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.sub_const _).pow 2).congr_fderiv
            (ContinuousLinearMap.ext fun p ↦ by simp)
        have hg2 : HasFDerivAt (fun w : ℝ × ℝ ↦ (w.2 - (xBar t₀).2) ^ 2)
            ((2 * (z.2 - (xBar t₀).2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
          (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.sub_const _).pow 2).congr_fderiv
            (ContinuousLinearMap.ext fun p ↦ by simp)
        have hg_tot : HasFDerivAt g_sq
            ((-(r₂ ^ 2 - r₁ ^ 2)⁻¹) •
              ((2 * (z.1 - (xBar t₀).1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
                (2 * (z.2 - (xBar t₀).2)) • ContinuousLinearMap.snd ℝ ℝ ℝ)) z :=
          ((((hasFDerivAt_const (r₂ ^ 2) z).sub (hg1.add hg2)).mul_const
            (r₂ ^ 2 - r₁ ^ 2)⁻¹).congr_of_eventuallyEq
              (Eventually.of_forall fun w ↦ by simp [g_sq, div_eq_mul_inv])).congr_fderiv
                (ContinuousLinearMap.ext fun p ↦ by simp; ring)
        have hst_eq : (fun w ↦ Real.smoothTransition (g_sq w)) = fun w ↦ χ (t₀, w) := rfl
        rw [← hst_eq, hg_tot.smoothTransition.fderiv]
        refine ContinuousLinearMap.opNorm_le_bound _ hC_chi0 fun p ↦ ?_
        rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, norm_mul, norm_mul,
          Real.norm_eq_abs, Real.norm_eq_abs]
        have hlin : |2 * (z.1 - (xBar t₀).1) * p.1 + 2 * (z.2 - (xBar t₀).2) * p.2| ≤
            4 * r₂ * ‖p‖ := by
          have hz1 : |z.1 - (xBar t₀).1| ≤ r₂ := (le_max_left _ _).trans hz
          have hz2' : |z.2 - (xBar t₀).2| ≤ r₂ := (le_max_right _ _).trans hz
          have hp1 : |p.1| ≤ ‖p‖ := le_max_left _ _
          have hp2 : |p.2| ≤ ‖p‖ := le_max_right _ _
          calc |2 * (z.1 - (xBar t₀).1) * p.1 + 2 * (z.2 - (xBar t₀).2) * p.2|
              ≤ 2 * |z.1 - (xBar t₀).1| * |p.1| + 2 * |z.2 - (xBar t₀).2| * |p.2| := by
                simpa only [abs_mul, abs_two, mul_assoc] using
                  abs_add_le (2 * (z.1 - (xBar t₀).1) * p.1) (2 * (z.2 - (xBar t₀).2) * p.2)
            _ ≤ 2 * r₂ * ‖p‖ + 2 * r₂ * ‖p‖ := by gcongr <;> linarith
            _ = 4 * r₂ * ‖p‖ := by ring
        have hden_abs : |-(r₂ ^ 2 - r₁ ^ 2)⁻¹| = (r₂ ^ 2 - r₁ ^ 2)⁻¹ := by
          rw [abs_neg, abs_of_pos (inv_pos.mpr hden_pos)]
        simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', smul_eq_mul, Real.norm_eq_abs]
        rw [hden_abs]
        calc |deriv Real.smoothTransition (g_sq z)| *
              ((r₂ ^ 2 - r₁ ^ 2)⁻¹ *
                |2 * (z.1 - (xBar t₀).1) * p.1 + 2 * (z.2 - (xBar t₀).2) * p.2|)
            ≤ L_st * ((r₂ ^ 2 - r₁ ^ 2)⁻¹ * (4 * r₂ * ‖p‖)) :=
              mul_le_mul (by simpa [Real.norm_eq_abs] using hL_st (g_sq z))
                (mul_le_mul_of_nonneg_left hlin (inv_pos.mpr hden_pos).le) (by positivity) hL_st0
          _ = C_chi * ‖p‖ := by dsimp [C_chi]; ring
      have hv_t0 := hv_bd t₀ hk z hz
      have hsmulRight_bd : ‖(fderiv ℝ (fun w ↦ χ (t₀, w)) z).smulRight (v t₀ z)‖ ≤
          ‖fderiv ℝ (fun w ↦ χ (t₀, w)) z‖ * ‖v t₀ z‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p ↦ by
          simpa [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs,
            mul_right_comm] using mul_le_mul_of_nonneg_right
              (ContinuousLinearMap.le_opNorm (fderiv ℝ (fun w ↦ χ (t₀, w)) z) p)
              (norm_nonneg (v t₀ z))
      calc ‖χ (t₀, z) • fderiv ℝ (v t₀) z + (fderiv ℝ (fun w ↦ χ (t₀, w)) z).smulRight (v t₀ z)‖
          ≤ ‖χ (t₀, z) • fderiv ℝ (v t₀) z‖ +
              ‖(fderiv ℝ (fun w ↦ χ (t₀, w)) z).smulRight (v t₀ z)‖ := norm_add_le _ _
        _ ≤ |χ (t₀, z)| * ‖fderiv ℝ (v t₀) z‖ +
              ‖fderiv ℝ (fun w ↦ χ (t₀, w)) z‖ * ‖v t₀ z‖ :=
            add_le_add (by rw [norm_smul, Real.norm_eq_abs]) hsmulRight_bd
        _ ≤ 1 * M_Dv + C_chi * Mv := add_le_add
            (mul_le_mul (by rw [abs_of_nonneg (hχ_nonneg (t₀, z))]; exact hχ_le_one (t₀, z))
              hv_t0.2 (norm_nonneg _) zero_le_one)
            (mul_le_mul hχ_fd_bd hv_t0.1 (norm_nonneg _) hC_chi0)
        _ = C_chi * Mv + M_Dv := by ring
  exact ⟨hv_cut_bd_val, hv_cut_bd_fd⟩

/-- **Period-`T` flow derivative equals variational monodromy**: if `v_cut` is globally `C¹` with
globally Lipschitz suspension, agrees locally with `f` near every `(t, xStar t)` (`t ∈ [0, T]`),
and `xStar` is a `T`-periodic solution of `f` (and `v_cut`), then the Fréchet derivative of
`TauCeti.timeDependentFlow v_cut hv_lip 0 T` at `xStar 0` equals `prodMatrixCLM` of the period-`T`
variational monodromy matrix of `f` along `xStar`. -/
theorem fderiv_timeDependentFlow_period_eq_monodromy {T : ℝ} (hT : 0 < T)
    {f v_cut : ℝ → (ℝ × ℝ) → (ℝ × ℝ)} {K_lip : ℝ≥0}
    (hv_lip : LipschitzWith K_lip (TauCeti.timeDependentSuspension v_cut))
    (hv_c1 : ContDiff ℝ 1 (Function.uncurry v_cut))
    {xStar : ℝ → ℝ × ℝ} (hxStar : IsNonautPeriodicODESol T f xStar)
    (hv_nhds : ∀ t ∈ Icc (0 : ℝ) T, ∃ r > 0, ∀ w ∈ Metric.ball (xStar t) r, v_cut t w = f t w)
    (hv_on : ∀ t : ℝ, HasDerivAt xStar (v_cut t (xStar t)) t) :
    let A₀ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦
      Matrix.of fun i j : Fin 2 ↦
        let vec := fderiv ℝ (fun z ↦ f (projIcc 0 T hT.le t) z)
          (xStar (projIcc 0 T hT.le t)) (if j = 0 then (1, 0) else (0, 1))
        if i = 0 then vec.1 else vec.2
    HasFDerivAt (TauCeti.timeDependentFlow v_cut hv_lip 0 T)
      (prodMatrixCLM (TauCeti.monodromyOp A₀ T 0)) (xStar 0) := by
  intro A₀
  have hflow_xStar : ∀ r : ℝ,
      TauCeti.timeDependentFlow v_cut hv_lip 0 r (xStar 0) = xStar r := fun r ↦
    (TauCeti.eq_timeDependentFlow v_cut hv_lip hv_on 0 r).symm
  have hcont_dz : Continuous (fun q : ℝ × (ℝ × ℝ) ↦ fderiv ℝ (v_cut q.1) q.2) := by
    have h1 := hv_c1.continuous_fderiv one_ne_zero
    let L : ((ℝ × (ℝ × ℝ)) →L[ℝ] (ℝ × ℝ)) →L[ℝ] ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :=
      (ContinuousLinearMap.compL ℝ (ℝ × ℝ) (ℝ × (ℝ × ℝ)) (ℝ × ℝ)).flip
        (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))
    refine (L.continuous.comp h1).congr fun q ↦ ?_
    have hd := (hv_c1.differentiable one_ne_zero (q.1, q.2)).hasFDerivAt
    have hprod : HasFDerivAt (fun y : ℝ × ℝ ↦ (q.1, y))
        (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) q.2 :=
      ((hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)).congr_fderiv
        (ContinuousLinearMap.ext fun y ↦ by ext <;> simp)
    simpa [L, Function.comp_def] using ((hd.comp q.2 hprod).fderiv).symm
  have hfd_eq : ∀ r ∈ Icc (0 : ℝ) T,
      fderiv ℝ (v_cut r) (xStar r) = prodMatrixCLM (Matrix.of fun i j : Fin 2 ↦
        let vec := fderiv ℝ (f r) (xStar r) (if j = 0 then (1, 0) else (0, 1))
        if i = 0 then vec.1 else vec.2) := fun r hr ↦ by
    obtain ⟨ρ, hρ, hρ_ball⟩ := hv_nhds r hr
    have hev : v_cut r =ᶠ[𝓝 (xStar r)] f r :=
      Filter.mem_of_superset (Metric.ball_mem_nhds (xStar r) hρ) hρ_ball
    rw [hev.fderiv_eq]
    exact (prodMatrixCLM_clmToMatTube (fderiv ℝ (f r) (xStar r))).symm
  have hA₀_cont : Continuous A₀ := by
    refine continuous_matrix fun i j ↦ ?_
    have hpath : Continuous (fun r : ℝ ↦
        ((projIcc 0 T hT.le r : ℝ), xStar (projIcc 0 T hT.le r))) :=
      (continuous_subtype_val.comp (continuous_projIcc (h := hT.le))).prodMk
        (hxStar.continuous.comp (continuous_subtype_val.comp (continuous_projIcc (h := hT.le))))
    have hev : ∀ r : ℝ,
        fderiv ℝ (fun z ↦ f (projIcc 0 T hT.le r) z) (xStar (projIcc 0 T hT.le r)) =
        fderiv ℝ (v_cut (projIcc 0 T hT.le r)) (xStar (projIcc 0 T hT.le r)) := fun r ↦ by
      obtain ⟨ρ, hρ, hρ_ball⟩ := hv_nhds _ (projIcc 0 T hT.le r).2
      have hev_r : v_cut (projIcc 0 T hT.le r) =ᶠ[𝓝 (xStar (projIcc 0 T hT.le r))]
          f (projIcc 0 T hT.le r) :=
        Filter.mem_of_superset (Metric.ball_mem_nhds (xStar (projIcc 0 T hT.le r)) hρ) hρ_ball
      exact hev_r.fderiv_eq.symm
    have hcomp := (ContinuousLinearMap.apply ℝ (ℝ × ℝ)
      (if j = 0 then (1, 0) else (0, 1))).continuous.comp (hcont_dz.comp hpath)
    have hproj : Continuous (fun p : ℝ × ℝ ↦ if i = 0 then p.1 else p.2) := by
      fin_cases i <;> [exact continuous_fst; exact continuous_snd]
    exact (hproj.comp hcomp).congr fun r ↦ by
      fin_cases i <;> simp only [Function.comp_apply] <;>
        dsimp only [A₀, Matrix.of_apply] <;> rw [hev r] <;> rfl
  let L_clm : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :=
    LinearMap.mkContinuous
      { toFun := prodMatrixCLM
        map_add' := fun M N ↦ ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ by
          ext <;> simp [prodMatrixCLM_apply] <;> ring
        map_smul' := fun c M ↦ ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ by
          ext <;> simp [prodMatrixCLM_apply] <;> ring }
      2 norm_prodMatrixCLM_le_tube
  have hvar := TauCeti.fderiv_timeDependentFlow_eq_dysonSeriesLeft hv_lip hv_c1 0 T (xStar 0)
  rw [sub_zero] at hvar
  let Y : ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun r ↦ prodMatrixCLM (TauCeti.dysonSeriesLeft A₀ r)
  have hY : ∀ r : ℝ, HasDerivAt Y (prodMatrixCLM (A₀ r) * Y r) r := fun r ↦ by
    refine (L_clm.hasFDerivAt.comp_hasDerivAt r
      (TauCeti.hasDerivAt_dysonSeriesLeft hA₀_cont r)).congr_deriv ?_
    refine ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ ?_
    ext <;> simp [L_clm, Y, prodMatrixCLM_apply, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have heq : TauCeti.dysonSeriesLeft (fun r ↦ prodMatrixCLM (A₀ r)) T * Y 0 = Y T :=
    (TauCeti.eq_dysonSeriesLeft_mul (L_clm.continuous.comp hA₀_cont) hY T).symm
  have hY0 : Y 0 = 1 := by
    change prodMatrixCLM (TauCeti.dysonSeriesLeft A₀ 0) = ContinuousLinearMap.id ℝ (ℝ × ℝ)
    rw [TauCeti.dysonSeriesLeft_zero, prodMatrixCLM_one]
  have hcongr_dys :
      TauCeti.dysonSeriesLeft
        (fun r ↦ fderiv ℝ (v_cut (0 + r))
          (TauCeti.timeDependentFlow v_cut hv_lip 0 (0 + r) (xStar 0))) T =
      TauCeti.dysonSeriesLeft (fun r ↦ prodMatrixCLM (A₀ r)) T := by
    have hcont1 : Continuous (fun r : ℝ ↦
        fderiv ℝ (v_cut (0 + r))
          (TauCeti.timeDependentFlow v_cut hv_lip 0 (0 + r) (xStar 0))) :=
      hcont_dz.comp ((continuous_const.add continuous_id).prodMk
        ((TauCeti.continuous_timeDependentFlow v_cut hv_lip).comp
          ((continuous_const.prodMk (continuous_const.add continuous_id)).prodMk continuous_const)))
    have hagree : EqOn
        (fun r ↦ fderiv ℝ (v_cut (0 + r))
          (TauCeti.timeDependentFlow v_cut hv_lip 0 (0 + r) (xStar 0)))
        (fun r ↦ prodMatrixCLM (A₀ r)) (Icc 0 T) := fun r hr ↦ by
      dsimp only; rw [zero_add, hflow_xStar r, hfd_eq r hr]
      congr 1; ext i j; simp [A₀, projIcc_of_mem hT.le hr]
    let Z : ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      TauCeti.dysonSeriesLeft (fun s ↦ prodMatrixCLM (A₀ s))
    have hZ : ∀ r ∈ Icc (0 : ℝ) T, HasDerivAt Z
        ((fderiv ℝ (v_cut (0 + r))
          (TauCeti.timeDependentFlow v_cut hv_lip 0 (0 + r) (xStar 0))) * Z r) r := fun r hr ↦ by
      have heq' := hagree hr; dsimp only at heq'; rw [heq']
      exact TauCeti.hasDerivAt_dysonSeriesLeft (L_clm.continuous.comp hA₀_cont) r
    let Msup := sSup ((fun r ↦ ‖fderiv ℝ (v_cut (0 + r))
      (TauCeti.timeDependentFlow v_cut hv_lip 0 (0 + r) (xStar 0))‖) '' Icc 0 T)
    have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := fun r ↦ Z r - TauCeti.dysonSeriesLeft
        (fun s ↦ fderiv ℝ (v_cut (0 + s))
          (TauCeti.timeDependentFlow v_cut hv_lip 0 (0 + s) (xStar 0))) r)
      (f' := fun r ↦
        (fderiv ℝ (v_cut (0 + r))
          (TauCeti.timeDependentFlow v_cut hv_lip 0 (0 + r) (xStar 0))) *
        (Z r - TauCeti.dysonSeriesLeft
          (fun s ↦ fderiv ℝ (v_cut (0 + s))
            (TauCeti.timeDependentFlow v_cut hv_lip 0 (0 + s) (xStar 0))) r))
      (a := 0) (b := T) (δ := 0) (K := Msup + 1) (ε := 0)
      ((TauCeti.continuous_dysonSeriesLeft (L_clm.continuous.comp hA₀_cont)).sub
        (TauCeti.continuous_dysonSeriesLeft hcont1)).continuousOn
      (fun r hr ↦ (((hZ r (Ico_subset_Icc_self hr)).sub
        (TauCeti.hasDerivAt_dysonSeriesLeft hcont1 r)).congr_deriv
          (by rw [mul_sub])).hasDerivWithinAt)
      (by simp [Z, TauCeti.dysonSeriesLeft_zero])
      (fun r hr ↦ by
        rw [add_zero]
        have hbd := le_csSup (isCompact_Icc.bddAbove_image hcont1.norm.continuousOn)
          ⟨r, Ico_subset_Icc_self hr, rfl⟩
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))
      T ⟨hT.le, le_rfl⟩
    rw [gronwallBound_ε0_δ0] at hgr
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp hgr)).symm
  have hfd := (TauCeti.differentiable_timeDependentFlow hv_lip hv_c1 0 T (xStar 0)).hasFDerivAt
  rw [hvar, hcongr_dys, ← mul_one (TauCeti.dysonSeriesLeft _ T), ← hY0, heq] at hfd
  simpa only [Y, TauCeti.monodromyOp_zero_right] using hfd

end PeriodicTubeFlowTools

end ODE
