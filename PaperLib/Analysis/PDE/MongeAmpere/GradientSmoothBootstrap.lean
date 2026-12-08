module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.MetricSpace.Holder
public import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.SchauderBootstrap

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.Morse.Linearization
import TauCeti.Analysis.Convex.MongeAmpere.Linearization
import TauCeti.Analysis.Holder.JetBounds

/-!
# Interior Smoothness Bootstrap for Gradient-Dependent Exponential Monge–Ampère Equations

Under standard Lean axioms, this module proves:

1. Closure of local `C^{k,α}` Hölder regularity under post-composition with smooth maps
   `g : EuclideanSpace ℝ (Fin d) → ℝ` (`PaperLib.MongeAmpere.isLocHolderContDiff_comp_contDiffOn`).
2. Interior `C^{2,α} → C^∞` Schauder regularity bootstrap for strictly convex classical solutions
   of the gradient-dependent exponential Monge–Ampère equation
   `det (D² u x) = exp (W (∇ u x) - V x)` with smooth potentials `V, W`
   (`PaperLib.MongeAmpere.contDiffOn_infty_of_mongeAmpere_exp_grad`).

## Main results

- `PaperLib.MongeAmpere.isLocHolderContDiff_comp_contDiffOn`: post-composition of a locally
  `C^{k,α}` map with a globally `C^∞` scalar function is locally `C^{k,α}`.
- `PaperLib.MongeAmpere.contDiffOn_infty_of_mongeAmpere_exp_grad`: a locally `C^{2,α}` strictly
  convex solution of `det (D² u) = exp (W ∘ ∇ u - V)` with `V, W ∈ C^∞` is `C^∞` on `Ω`.

## References

- L. A. Caffarelli, *Interior $W^{2,p}$ estimates for solutions of the Monge–Ampère equation*,
  Ann. of Math. (2) **131** (1990), 135–150.
- D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  2nd ed., Springer, 1983 (interior Schauder regularity).
-/

public section

open Filter Metric Module Set Topology InnerProductSpace MeasureTheory TauCeti
open scoped ContDiff Gradient Matrix Matrix.Norms.Operator NNReal RealInnerProductSpace

namespace PaperLib.MongeAmpere

section CompositionRegularity

private lemma eq_sum_smul_single_fin {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    v = ∑ j : Fin d, v j • EuclideanSpace.single j (1 : ℝ) := by
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

/-- Post-composition of a locally `C^{k,α}` map into `EuclideanSpace ℝ (Fin d)` with a globally
smooth scalar function is locally `C^{k,α}` on an open set `Ω` for `α ≤ 1`. -/
theorem isLocHolderContDiff_comp_contDiffOn {m d : ℕ} {α : ℝ≥0} (hα1 : α ≤ 1)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsOpen Ω)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ ∞ g) :
    ∀ (k : ℕ) {f : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin d)},
      TauCeti.IsLocHolderContDiff α k f Ω →
      TauCeti.IsLocHolderContDiff α k (g ∘ f) Ω := by
  intro k
  induction k generalizing g with
  | zero =>
    intro f hf
    have hf0 := TauCeti.isLocHolderContDiff_iff.mp hf
    refine TauCeti.isLocHolderContDiff_iff.mpr
      ⟨(hg.of_le (by simp)).comp_contDiffOn hf0.1, fun x hx ↦ ?_⟩
    obtain ⟨r, hr, hrΩ, K, hK⟩ := hf0.2 x hx
    have hKf : HolderOnWith K α f (closedBall x r) :=
      holderOnWith_iteratedFDeriv_zero_iff.mp hK
    obtain ⟨R, hR⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn
      (hf0.1.continuousOn.mono hrΩ)
    have hg1 : ContDiff ℝ 1 g := hg.of_le (by simp)
    obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
      |>.exists_bound_of_continuousOn (hg1.continuous_fderiv one_ne_zero).continuousOn
    have hglip : LipschitzOnWith L.toNNReal g (closedBall 0 R) :=
      (convex_closedBall 0 R).lipschitzOnWith_of_nnNorm_fderiv_le
        (fun y _ ↦ hg1.differentiable one_ne_zero y) fun y hy ↦ by
          rw [← NNReal.coe_le_coe, coe_nnNorm]
          exact (hL y hy).trans (Real.le_coe_toNNReal L)
    have hcomp : HolderOnWith (L.toNNReal * K) α (g ∘ f) (closedBall x r) := by
      refine HolderOnWith.of_dist_le fun y hy z hz ↦ ?_
      have hfy : f y ∈ closedBall 0 R := mem_closedBall_zero_iff.mpr (hR y hy)
      have hfz : f z ∈ closedBall 0 R := mem_closedBall_zero_iff.mpr (hR z hz)
      have h1 : dist (g (f y)) (g (f z)) ≤ (L.toNNReal : ℝ) * dist (f y) (f z) := by
        simpa using hglip.holderOnWith.dist_le hfy hfz
      calc dist ((g ∘ f) y) ((g ∘ f) z)
          ≤ (L.toNNReal : ℝ) * dist (f y) (f z) := h1
        _ ≤ (L.toNNReal : ℝ) * ((K : ℝ) * dist y z ^ (α : ℝ)) :=
            mul_le_mul_of_nonneg_left (hKf.dist_le hy hz) (NNReal.coe_nonneg _)
        _ = ((L.toNNReal * K : ℝ≥0) : ℝ) * dist y z ^ (α : ℝ) := by push_cast; ring
    exact ⟨r, hr, hrΩ, L.toNNReal * K, holderOnWith_iteratedFDeriv_zero_iff.mpr hcomp⟩
  | succ k ih =>
    intro f hf
    have hf_cd : ContDiffOn ℝ (k + 1 : ℕ) f Ω := (TauCeti.isLocHolderContDiff_iff.mp hf).1
    have hf1 : ContDiffOn ℝ 1 f Ω :=
      hf_cd.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
    have hcomp1 : ContDiffOn ℝ 1 (g ∘ f) Ω := (hg.of_le (by simp)).comp_contDiffOn hf1
    refine TauCeti.isLocHolderContDiff_succ_of_forall_single hα1 hΩ hcomp1 fun l ↦ ?_
    let el : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single l (1 : ℝ)
    have hfk : TauCeti.IsLocHolderContDiff α k f Ω :=
      TauCeti.isLocHolderContDiff_of_le hα1 (Nat.le_succ k) hΩ hf
    have hsum : TauCeti.IsLocHolderContDiff α k
        (fun x ↦ ∑ j : Fin d,
          (fun y ↦ fderiv ℝ g y (EuclideanSpace.single j (1 : ℝ))) (f x) *
            (fderiv ℝ f x el) j) Ω := by
      refine TauCeti.isLocHolderContDiff_sum hα1 hΩ Finset.univ fun j _ ↦ ?_
      have hgj : ContDiff ℝ ∞ (fun y ↦ fderiv ℝ g y (EuclideanSpace.single j (1 : ℝ))) :=
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).contDiff.comp
          (hg.fderiv_right (by simp))
      have h1 : TauCeti.IsLocHolderContDiff α k
          ((fun y ↦ fderiv ℝ g y (EuclideanSpace.single j (1 : ℝ))) ∘ f) Ω :=
        ih hgj hfk
      have h2 : TauCeti.IsLocHolderContDiff α k (fun x ↦ (fderiv ℝ f x el) j) Ω :=
        TauCeti.isLocHolderContDiff_comp_clm (EuclideanSpace.proj j) hΩ
          (TauCeti.isLocHolderContDiff_fderiv_apply hΩ hf el)
      exact TauCeti.isLocHolderContDiff_mul hα1 hΩ h1 h2
    refine TauCeti.isLocHolderContDiff_congr hΩ (fun x hx ↦ ?_) hsum
    have hfx : DifferentiableAt ℝ f x :=
      (hf1.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero
    have hgx : DifferentiableAt ℝ g (f x) := hg.differentiable (by simp) (f x)
    rw [fderiv_comp x hgx hfx, ContinuousLinearMap.comp_apply]
    conv_rhs => rw [eq_sum_smul_single_fin (fderiv ℝ f x el)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]

private lemma isLocHolderContDiff_comp_real {m : ℕ} {α : ℝ≥0} (hα1 : α ≤ 1)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsOpen Ω)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (k : ℕ) {f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hf : TauCeti.IsLocHolderContDiff α k f Ω) :
    TauCeti.IsLocHolderContDiff α k (g ∘ f) Ω := by
  let ι : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (EuclideanSpace.single 0 (1 : ℝ))
  let p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let g₁ : EuclideanSpace ℝ (Fin 1) → ℝ := g ∘ p
  have hg₁ : ContDiff ℝ ∞ g₁ := hg.comp p.contDiff
  have hf₁ : TauCeti.IsLocHolderContDiff α k (fun x ↦ ι (f x)) Ω :=
    TauCeti.isLocHolderContDiff_comp_clm ι hΩ hf
  have hcomp := isLocHolderContDiff_comp_contDiffOn hα1 hΩ hg₁ k hf₁
  refine TauCeti.isLocHolderContDiff_congr hΩ (fun x _ ↦ ?_) hcomp
  simp [g₁, p, ι]

end CompositionRegularity

section NonlinearBootstrap

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (m + 1))

private lemma hessian_quad_bounds_on_compact {Ω S : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    (hpd : ∀ x ∈ Ω, ∀ v : E, v ≠ 0 → 0 < ⟪fderiv ℝ (∇ u) x v, v⟫_ℝ)
    (hS : IsCompact S) (hSne : S.Nonempty) (hSΩ : S ⊆ Ω) :
    ∃ lam₀ Lam₀ : ℝ, 0 < lam₀ ∧ lam₀ ≤ Lam₀ ∧
      ∀ x ∈ S, ∀ ξ : E,
        lam₀ * ‖ξ‖ ^ 2 ≤ ⟪fderiv ℝ (∇ u) x ξ, ξ⟫_ℝ ∧
          ⟪fderiv ℝ (∇ u) x ξ, ξ⟫_ℝ ≤ Lam₀ * ‖ξ‖ ^ 2 := by
  have hH_cont : ContinuousOn (fderiv ℝ (∇ u)) S := by
    have h1 : ContDiffOn ℝ 1 (∇ u) Ω :=
      (toDual ℝ E).symm.contDiff.comp_contDiffOn (hu.fderiv_of_isOpen hΩ (by norm_num))
    exact (h1.continuousOn_fderiv_of_isOpen hΩ le_rfl).mono hSΩ
  have hq_cont : ContinuousOn (fun p : E × E ↦ ⟪fderiv ℝ (∇ u) p.1 p.2, p.2⟫_ℝ)
      (S ×ˢ sphere (0 : E) 1) :=
    ((hH_cont.comp continuousOn_fst mapsTo_fst_prod).clm_apply
      continuousOn_snd).inner continuousOn_snd
  obtain ⟨x₁, hx₁⟩ := hSne
  have hK_ne : (S ×ˢ sphere (0 : E) 1).Nonempty :=
    ⟨(x₁, EuclideanSpace.single 0 1), hx₁, by simp⟩
  have hK_comp : IsCompact (S ×ˢ sphere (0 : E) 1) := hS.prod (isCompact_sphere 0 1)
  obtain ⟨p_min, hp_min, hmin⟩ := hK_comp.exists_isMinOn hK_ne hq_cont
  obtain ⟨p_max, hp_max, hmax⟩ := hK_comp.exists_isMaxOn hK_ne hq_cont
  set lam₀ : ℝ := ⟪fderiv ℝ (∇ u) p_min.1 p_min.2, p_min.2⟫_ℝ
  set Lam₀ : ℝ := ⟪fderiv ℝ (∇ u) p_max.1 p_max.2, p_max.2⟫_ℝ
  have hlam₀ : 0 < lam₀ := hpd p_min.1 (hSΩ hp_min.1) p_min.2 fun h0 ↦ by
    have := mem_sphere_zero_iff_norm.mp hp_min.2; simp [h0] at this
  refine ⟨lam₀, Lam₀, hlam₀, hmin hp_max, fun x hx ξ ↦ ?_⟩
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  · set e := ‖ξ‖⁻¹ • ξ
    have he : e ∈ sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ)]
    have hlo : lam₀ ≤ ⟪fderiv ℝ (∇ u) x e, e⟫_ℝ := hmin (a := (x, e)) ⟨hx, he⟩
    have hhi : ⟪fderiv ℝ (∇ u) x e, e⟫_ℝ ≤ Lam₀ := hmax (a := (x, e)) ⟨hx, he⟩
    have hsc :
        ⟪fderiv ℝ (∇ u) x e, e⟫_ℝ = ‖ξ‖⁻¹ ^ 2 * ⟪fderiv ℝ (∇ u) x ξ, ξ⟫_ℝ := by
      dsimp only [e]
      rw [map_smul, real_inner_smul_left, real_inner_smul_right]
      ring
    rw [hsc] at hlo hhi
    have hsq : 0 < ‖ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hξ)
    constructor
    · have h := mul_le_mul_of_nonneg_right hlo hsq.le; field_simp at h; linarith
    · have h := mul_le_mul_of_nonneg_right hhi hsq.le; field_simp at h; linarith

private lemma adjugate_elliptic_of_isHermitian
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {lam₀ Lam₀ : ℝ}
    (hlam₀ : 0 < lam₀) (hLam₀ : lam₀ ≤ Lam₀) (hA : A.IsHermitian)
    (hlow : ∀ ξ : E, lam₀ * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ)
    (hup : ∀ ξ : E, A.toQuadraticForm' ξ ≤ Lam₀ * ‖ξ‖ ^ 2) :
    (∀ ξ : E, (lam₀ ^ (m + 1) / Lam₀) * ‖ξ‖ ^ 2 ≤ A.adjugate.toQuadraticForm' ξ) ∧
      (∀ η ξ : E,
        |η ⬝ᵥ (A.adjugate *ᵥ ξ)| ≤ (Lam₀ ^ (m + 1) / lam₀) * ‖η‖ * ‖ξ‖) := by
  have hLam₀_pos : 0 < Lam₀ := hlam₀.trans_le hLam₀
  let b := hA.eigenvectorBasis
  let ev := hA.eigenvalues
  have hev_bounds : ∀ i, lam₀ ≤ ev i ∧ ev i ≤ Lam₀ := fun i ↦ by
    have hnorm : ‖b i‖ = 1 := b.orthonormal.1 i
    have hq : A.toQuadraticForm' (b i) = ev i := by
      rw [Matrix.toQuadraticForm'_apply, hA.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul]
      have hdot :
          (b i : Fin (m + 1) → ℝ) ⬝ᵥ (b i : Fin (m + 1) → ℝ) = ‖b i‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      rw [hdot, hnorm, one_pow, mul_one]
    have hl := hlow (b i); have hu := hup (b i)
    rw [hnorm, one_pow, mul_one, hq] at hl hu
    exact ⟨hl, hu⟩
  have hdet_eq : A.det = ∏ i, ev i := hA.det_eq_prod_eigenvalues
  have hdet_low : lam₀ ^ (m + 1) ≤ A.det := by
    rw [hdet_eq]
    calc lam₀ ^ (m + 1) = ∏ _i : Fin (m + 1), lam₀ := by simp
      _ ≤ ∏ i, ev i :=
          Finset.prod_le_prod₀ (fun _ _ ↦ hlam₀.le) fun i _ ↦ (hev_bounds i).1
  have hdet_up : A.det ≤ Lam₀ ^ (m + 1) := by
    rw [hdet_eq]
    calc ∏ i, ev i ≤ ∏ _i : Fin (m + 1), Lam₀ :=
          Finset.prod_le_prod₀ (fun i _ ↦ hlam₀.le.trans (hev_bounds i).1)
            fun i _ ↦ (hev_bounds i).2
      _ = Lam₀ ^ (m + 1) := by simp
  have hdet_pos : 0 < A.det := (pow_pos hlam₀ (m + 1)).trans_le hdet_low
  have hadj_mul : ∀ i, A.adjugate *ᵥ (b i : Fin (m + 1) → ℝ) =
      (A.det / ev i) • (b i : Fin (m + 1) → ℝ) := fun i ↦ by
    have h1 := congrArg A.adjugate.mulVec (hA.mulVec_eigenvectorBasis i)
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_smul] at h1
    have h2 := congrArg ((ev i)⁻¹ • ·) h1
    have hev_ne : ev i ≠ 0 := (hlam₀.trans_le (hev_bounds i).1).ne'
    rw [smul_smul, smul_smul, inv_mul_cancel₀ hev_ne, one_smul] at h2
    simpa only [div_eq_inv_mul] using h2.symm
  have hbilin : ∀ η ξ : E, η ⬝ᵥ (A.adjugate *ᵥ ξ) =
      ∑ i, (A.det / ev i) * (⟪b i, η⟫_ℝ * ⟪b i, ξ⟫_ℝ) := fun η ξ ↦ by
    have hofLp : ∀ v : E,
        (v : Fin (m + 1) → ℝ) = ∑ i, ⟪b i, v⟫_ℝ • (b i : Fin (m + 1) → ℝ) := fun v ↦ by
      ext j
      have := congrArg (fun u : E ↦ u j) (b.sum_repr' v).symm
      simpa [Finset.sum_apply] using this
    have hvec : A.adjugate *ᵥ (ξ : Fin (m + 1) → ℝ) =
        ∑ i, (⟪b i, ξ⟫_ℝ * (A.det / ev i)) • (b i : Fin (m + 1) → ℝ) := by
      rw [hofLp ξ, Matrix.mulVec_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.mulVec_smul, hadj_mul i, smul_smul]
    rw [hvec, hofLp η, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_dotProduct]
    have hterm : ∀ j, (⟪b j, η⟫_ℝ • (b j : Fin (m + 1) → ℝ)) ⬝ᵥ
        ((⟪b i, ξ⟫_ℝ * (A.det / ev i)) • (b i : Fin (m + 1) → ℝ)) =
        if j = i then (A.det / ev i) * (⟪b i, η⟫_ℝ * ⟪b i, ξ⟫_ℝ) else 0 := by
      intro j
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have horth :
          (b j : Fin (m + 1) → ℝ) ⬝ᵥ (b i : Fin (m + 1) → ℝ) = ⟪b j, b i⟫_ℝ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      rw [horth, orthonormal_iff_ite.mp b.orthonormal j i]
      split_ifs with hji
      · subst hji; ring
      · simp
    simp_rw [hterm]
    simp
  refine ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩
  · rw [Matrix.toQuadraticForm'_apply, hbilin ξ ξ]
    have hsq : ‖ξ‖ ^ 2 = ∑ i, ⟪b i, ξ⟫_ℝ ^ 2 := by
      simpa only [Real.norm_eq_abs, sq_abs] using (b.sum_sq_norm_inner_right ξ).symm
    rw [hsq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← sq]
    exact mul_le_mul_of_nonneg_right
      (div_le_div₀ hdet_pos.le hdet_low (hlam₀.trans_le (hev_bounds i).1) (hev_bounds i).2)
      (sq_nonneg _)
  · rw [hbilin η ξ]
    have hcoef_nn : 0 ≤ Lam₀ ^ (m + 1) / lam₀ :=
      div_nonneg (pow_nonneg hLam₀_pos.le _) hlam₀.le
    calc |∑ i, (A.det / ev i) * (⟪b i, η⟫_ℝ * ⟪b i, ξ⟫_ℝ)|
        ≤ ∑ i, |(A.det / ev i) * (⟪b i, η⟫_ℝ * ⟪b i, ξ⟫_ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, (Lam₀ ^ (m + 1) / lam₀) * (|⟪b i, η⟫_ℝ| * |⟪b i, ξ⟫_ℝ|) :=
          Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul, abs_mul,
              abs_of_pos (div_pos hdet_pos (hlam₀.trans_le (hev_bounds i).1))]
            exact mul_le_mul_of_nonneg_right
              (div_le_div₀ (pow_nonneg hLam₀_pos.le _) hdet_up hlam₀ (hev_bounds i).1)
              (by positivity)
      _ = (Lam₀ ^ (m + 1) / lam₀) * ∑ i, |⟪b i, η⟫_ℝ| * |⟪b i, ξ⟫_ℝ| := by
          rw [Finset.mul_sum]
      _ ≤ (Lam₀ ^ (m + 1) / lam₀) * (‖η‖ * ‖ξ‖) := by
          refine mul_le_mul_of_nonneg_left ?_ hcoef_nn
          have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
            (fun i ↦ |⟪b i, η⟫_ℝ|) (fun i ↦ |⟪b i, ξ⟫_ℝ|)
          have hnorm_sum : ∀ v : E, √(∑ i, |⟪b i, v⟫_ℝ| ^ 2) = ‖v‖ := fun v ↦ by
            simp_rw [sq_abs]
            have h := b.sum_sq_norm_inner_right v
            simp only [Real.norm_eq_abs, sq_abs] at h
            rw [h, Real.sqrt_sq (norm_nonneg v)]
          simpa only [hnorm_sum] using hcs
      _ = (Lam₀ ^ (m + 1) / lam₀) * ‖η‖ * ‖ξ‖ := by ring

private noncomputable def matrixEntryCLM (a b : Fin (m + 1)) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M a b
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun M ↦ by
      change ‖M a b‖ ≤ 1 * ‖M‖
      simpa only [one_mul] using Matrix.norm_apply_le_linfty_opNorm M a b

private lemma linfty_opNorm_le_of_entry_le
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ i j, ‖A i j‖ ≤ C) :
    ‖A‖ ≤ ((m : ℝ) + 1) * C := by
  rw [Matrix.linfty_opNorm_def]
  have hle : (Finset.univ.sup fun i : Fin (m + 1) ↦ ∑ j : Fin (m + 1), ‖A i j‖₊) ≤
      ((m + 1 : ℕ) : ℝ≥0) * C.toNNReal := by
    refine Finset.sup_le fun i _ ↦ ?_
    calc ∑ j : Fin (m + 1), ‖A i j‖₊
        ≤ ∑ _j : Fin (m + 1), C.toNNReal := Finset.sum_le_sum fun j _ ↦ by
            rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hC]; exact hA i j
      _ = ((m + 1 : ℕ) : ℝ≥0) * C.toNNReal := by simp
  have hcast : (((Finset.univ.sup fun i : Fin (m + 1) ↦
      ∑ j : Fin (m + 1), ‖A i j‖₊) : ℝ≥0) : ℝ) ≤
      ((((m + 1 : ℕ) : ℝ≥0) * C.toNNReal : ℝ≥0) : ℝ) := by exact_mod_cast hle
  simpa [Real.coe_toNNReal _ hC] using hcast

private lemma exists_lipschitzOnWith_adjugate_entry (B : ℝ) (i j : Fin (m + 1)) :
    ∃ L : ℝ≥0, LipschitzOnWith L
      (fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ ↦ M.adjugate i j)
      (closedBall 0 B) := by
  have hcd :
      ContDiff ℝ 1 (fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ ↦ M.adjugate i j) := by
    have hfun : (fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ ↦ M.adjugate i j) =
        fun M ↦ ∑ σ : Equiv.Perm (Fin (m + 1)),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) •
            ∏ p : Fin (m + 1), if σ p = j then Pi.single i (1 : ℝ) p else M (σ p) p := by
      funext M
      rw [Matrix.adjugate_apply, Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp only [Units.smul_def, zsmul_eq_mul]
      congr 1
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      by_cases hp : σ p = j
      · simp [hp]
      · simp [hp, Matrix.updateRow_ne]
    rw [hfun]
    refine ContDiff.sum fun σ _ ↦ ContDiff.const_smul _ (contDiff_prod
      (f := fun p (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) ↦
        if σ p = j then Pi.single i (1 : ℝ) p else M (σ p) p) fun p _ ↦ ?_)
    by_cases hp : σ p = j
    · simp only [hp, ite_true]; exact contDiff_const
    · simp only [hp, ite_false]
      exact (matrixEntryCLM (m := m) (σ p) p).contDiff
  obtain ⟨L, hL⟩ :=
    (isCompact_closedBall (0 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
      B).exists_bound_of_continuousOn (hcd.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨L.toNNReal, (convex_closedBall 0 B).lipschitzOnWith_of_nnNorm_fderiv_le
    (fun M _ ↦ hcd.differentiable one_ne_zero M) fun M hM ↦ ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  exact (hL M hM).trans (Real.le_coe_toNNReal L)

private lemma continuous_adjugate_segment_entry
    (A₀ A₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (i j : Fin (m + 1)) :
    Continuous (fun t : ℝ ↦ ((1 - t) • A₀ + t • A₁).adjugate i j) := by
  have hM_cont : Continuous (fun t : ℝ ↦ (1 - t) • A₀ + t • A₁) :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hfun : (fun t : ℝ ↦ ((1 - t) • A₀ + t • A₁).adjugate i j) =
      fun t ↦ (((1 - t) • A₀ + t • A₁).updateRow j (Pi.single i (1 : ℝ))).det :=
    funext fun t ↦ Matrix.adjugate_apply _ i j
  rw [hfun]
  refine Continuous.matrix_det (continuous_matrix fun a b ↦ ?_)
  by_cases ha : a = j
  · subst ha; simpa [Matrix.updateRow_self] using continuous_const
  · simp only [Matrix.updateRow_ne ha]
    exact (matrixEntryCLM (m := m) a b).continuous.comp hM_cont

private lemma adjugate_segment_elliptic
    {A₀ A₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {lam₀ Lam₀ : ℝ}
    (hlam₀ : 0 < lam₀) (hLam₀ : lam₀ ≤ Lam₀)
    (hA₀ : A₀.IsHermitian) (hA₁ : A₁.IsHermitian)
    (h0 : ∀ ξ : E, lam₀ * ‖ξ‖ ^ 2 ≤ A₀.toQuadraticForm' ξ ∧
      A₀.toQuadraticForm' ξ ≤ Lam₀ * ‖ξ‖ ^ 2)
    (h1 : ∀ ξ : E, lam₀ * ‖ξ‖ ^ 2 ≤ A₁.toQuadraticForm' ξ ∧
      A₁.toQuadraticForm' ξ ≤ Lam₀ * ‖ξ‖ ^ 2) :
    let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      Matrix.of fun i j ↦ ∫ t in (0 : ℝ)..1, ((1 - t) • A₀ + t • A₁).adjugate i j
    (∀ ξ : E, (lam₀ ^ (m + 1) / Lam₀) * ‖ξ‖ ^ 2 ≤ B.toQuadraticForm' ξ) ∧
      (∀ η ξ : E, |η ⬝ᵥ (B *ᵥ ξ)| ≤ (Lam₀ ^ (m + 1) / lam₀) * ‖η‖ * ‖ξ‖) := by
  intro B
  let M : ℝ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := fun t ↦ (1 - t) • A₀ + t • A₁
  have hadj_c : ∀ i j, Continuous (fun t : ℝ ↦ (M t).adjugate i j) :=
    fun i j ↦ continuous_adjugate_segment_entry A₀ A₁ i j
  have hM_ell : ∀ t ∈ Icc (0 : ℝ) 1,
      (∀ ξ : E, (lam₀ ^ (m + 1) / Lam₀) * ‖ξ‖ ^ 2 ≤ (M t).adjugate.toQuadraticForm' ξ) ∧
      (∀ η ξ : E,
        |η ⬝ᵥ ((M t).adjugate *ᵥ ξ)| ≤ (Lam₀ ^ (m + 1) / lam₀) * ‖η‖ * ‖ξ‖) := by
    intro t ht
    have hMt_herm : (M t).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_smul, star_trivial, star_trivial, hA₀, hA₁]
    have hq : ∀ ξ : E, (M t).toQuadraticForm' ξ =
        (1 - t) * A₀.toQuadraticForm' ξ + t * A₁.toQuadraticForm' ξ :=
      fun ξ ↦ by simp [M, Matrix.toQuadraticForm'_apply, smul_eq_mul]
    refine adjugate_elliptic_of_isHermitian hlam₀ hLam₀ hMt_herm ?_ ?_
    · intro ξ; rw [hq ξ]; nlinarith [ht.1, ht.2, (h0 ξ).1, (h1 ξ).1]
    · intro ξ; rw [hq ξ]; nlinarith [ht.1, ht.2, (h0 ξ).2, (h1 ξ).2]
  have hdot_int : ∀ η ξ : E, η ⬝ᵥ (B *ᵥ ξ) =
      ∫ t in (0 : ℝ)..1, η ⬝ᵥ ((M t).adjugate *ᵥ ξ) := fun η ξ ↦ by
    have hL : η ⬝ᵥ (B *ᵥ ξ) =
        ∑ i, ∑ j, ∫ t in (0 : ℝ)..1, η i * ((M t).adjugate i j * ξ j) := by
      simp only [dotProduct, Matrix.mulVec, B, Matrix.of_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_const_mul]
    rw [hL]
    have hsum1 : ∀ i, ∑ j, ∫ t in (0 : ℝ)..1, η i * ((M t).adjugate i j * ξ j) =
        ∫ t in (0 : ℝ)..1, ∑ j, η i * ((M t).adjugate i j * ξ j) := fun i ↦
      (intervalIntegral.integral_finsetSum fun j _ ↦
        (continuous_const.mul ((hadj_c i j).mul continuous_const)).intervalIntegrable 0 1).symm
    simp_rw [hsum1]
    have hci : ∀ i : Fin (m + 1), Continuous
        (fun t : ℝ ↦ ∑ j : Fin (m + 1), η i * ((M t).adjugate i j * ξ j)) :=
      fun i ↦ continuous_finsetSum Finset.univ fun j _ ↦
        continuous_const.mul ((hadj_c i j).mul continuous_const)
    rw [← intervalIntegral.integral_finsetSum (s := Finset.univ)
      (f := fun i t ↦ ∑ j : Fin (m + 1), η i * ((M t).adjugate i j * ξ j))
      fun i _ ↦ (hci i).intervalIntegrable 0 1]
    exact intervalIntegral.integral_congr fun _ _ ↦ by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩
  · rw [Matrix.toQuadraticForm'_apply, hdot_int ξ ξ,
      show (lam₀ ^ (m + 1) / Lam₀) * ‖ξ‖ ^ 2 =
        ∫ _t in (0 : ℝ)..1, (lam₀ ^ (m + 1) / Lam₀) * ‖ξ‖ ^ 2 by simp]
    have hq_cont : Continuous (fun t : ℝ ↦ ξ.ofLp ⬝ᵥ ((M t).adjugate *ᵥ ξ.ofLp)) := by
      have hc : Continuous (fun t : ℝ ↦
          ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ξ i * ((M t).adjugate i j * ξ j)) :=
        continuous_finsetSum Finset.univ fun i _ ↦
          continuous_finsetSum Finset.univ fun j _ ↦
            continuous_const.mul ((hadj_c i j).mul continuous_const)
      exact hc.congr fun _ ↦ by simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
      (hq_cont.intervalIntegrable 0 1) fun t ht ↦ by
      simpa only [Matrix.toQuadraticForm'_apply] using (hM_ell t ht).1 ξ
  · rw [hdot_int η ξ, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := (Lam₀ ^ (m + 1) / lam₀) * ‖η‖ * ‖ξ‖) fun t ht ↦ ?_).trans (by simp)
    rw [uIoc_of_le zero_le_one] at ht
    rw [Real.norm_eq_abs]
    exact (hM_ell t (Ioc_subset_Icc_self ht)).2 η ξ

private lemma adjugate_segment_det_sub
    {A₀ A₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hA₀ : A₀.IsHermitian) (hA₁ : A₁.IsHermitian) :
    A₁.det - A₀.det =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (∫ t in (0 : ℝ)..1, ((1 - t) • A₀ + t • A₁).adjugate i j) * (A₁ i j - A₀ i j) := by
  let M : ℝ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := fun t ↦ (1 - t) • A₀ + t • A₁
  have hadj_c : ∀ i j, Continuous (fun t : ℝ ↦ (M t).adjugate i j) :=
    fun i j ↦ continuous_adjugate_segment_entry A₀ A₁ i j
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ (M s).det) (Matrix.trace ((M t).adjugate * (A₁ - A₀))) t := by
    intro t _
    have hM_d : HasDerivAt M (A₁ - A₀) t := by
      have h12 : HasDerivAt (fun s : ℝ ↦ (1 - s) • A₀ + s • A₁)
          ((0 - 1 : ℝ) • A₀ + (1 : ℝ) • A₁) t :=
        (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).smul_const A₀).add
          ((hasDerivAt_id' t).smul_const A₁)
      have hval : (0 - 1 : ℝ) • A₀ + (1 : ℝ) • A₁ = A₁ - A₀ := by module
      rwa [hval] at h12
    have hd : HasDerivAt (fun s : ℝ ↦ (M s).det) ((fderiv ℝ Matrix.det (M t)) (A₁ - A₀)) t :=
      (Matrix.differentiable_det (M t)).hasFDerivAt.comp_hasDerivAt t hM_d
    have hjac := Matrix.fderiv_det_apply_adjugate (𝕜 := ℝ) (M t) (A₁ - A₀)
    rwa [hjac] at hd
  have hcont : ContinuousOn (fun t : ℝ ↦ Matrix.trace ((M t).adjugate * (A₁ - A₀))) (uIcc 0 1) := by
    have hc : Continuous (fun t : ℝ ↦
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (M t).adjugate i j * (A₁ - A₀) j i) :=
      continuous_finsetSum Finset.univ fun i _ ↦
        continuous_finsetSum Finset.univ fun j _ ↦ (hadj_c i j).mul continuous_const
    exact hc.continuousOn.congr fun _ _ ↦ by simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hM1 : (M 1).det = A₁.det := by simp [M]
  have hM0 : (M 0).det = A₀.det := by simp [M]
  rw [hM1, hM0] at hftc
  rw [← hftc]
  have htrace_eq : ∀ t : ℝ, Matrix.trace ((M t).adjugate * (A₁ - A₀)) =
      ∑ i, ∑ j, (M t).adjugate i j * (A₁ i j - A₀ i j) := fun t ↦ by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.sub_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : A₁ j i = A₁ i j := by
      simpa [Matrix.conjTranspose_apply, star_trivial] using congrFun (congrFun hA₁ i) j
    have h0 : A₀ j i = A₀ i j := by
      simpa [Matrix.conjTranspose_apply, star_trivial] using congrFun (congrFun hA₀ i) j
    rw [h1, h0]
  simp_rw [htrace_eq]
  have hci : ∀ i : Fin (m + 1), Continuous (fun y : ℝ ↦
      ∑ j : Fin (m + 1), (M y).adjugate i j * (A₁ i j - A₀ i j)) :=
    fun i ↦ continuous_finsetSum Finset.univ fun j _ ↦ (hadj_c i j).mul continuous_const
  rw [intervalIntegral.integral_finsetSum (s := Finset.univ)
    (f := fun i y ↦ ∑ j : Fin (m + 1), (M y).adjugate i j * (A₁ i j - A₀ i j))
    fun i _ ↦ (hci i).intervalIntegrable 0 1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum (s := Finset.univ)
    (f := fun j y ↦ (M y).adjugate i j * (A₁ i j - A₀ i j))
    fun j _ ↦ ((hadj_c i j).mul continuous_const).intervalIntegrable 0 1]
  exact Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_mul_const _ _

private lemma mongeAmpere_boost_two_to_three
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {Ω : Set E} (hΩ : IsOpen Ω)
    {u G : E → ℝ} (hu : IsLocHolderContDiff α 2 u Ω) (hG : IsLocHolderContDiff α 1 G Ω)
    (hpd : ∀ x ∈ Ω, ∀ v : E, v ≠ 0 → 0 < ⟪fderiv ℝ (∇ u) x v, v⟫_ℝ)
    (hpde : ∀ x ∈ Ω, (fderiv ℝ (∇ u) x).det = G x) :
    IsLocHolderContDiff α 3 u Ω := by
  let Hmat : E → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    fun x ↦ Matrix.of fun i j ↦
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  have hu2 : ContDiffOn ℝ 2 u Ω := (isLocHolderContDiff_iff.mp hu).1
  have hG1 : ContDiffOn ℝ 1 G Ω := (isLocHolderContDiff_iff.mp hG).1
  have hH_symm : ∀ x ∈ Ω, (Hmat x).IsHermitian := fun x hx ↦ by
    ext i j
    simp only [Hmat, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    exact (hu2.contDiffAt (hΩ.mem_nhds hx)).isSymmSndFDerivAt (by norm_num) _ _
  have hH_quad :
      ∀ x ∈ Ω, ∀ ξ : E, (Hmat x).toQuadraticForm' ξ = ⟪fderiv ℝ (∇ u) x ξ, ξ⟫_ℝ :=
    fun x hx ξ ↦ by
      rw [Matrix.toQuadraticForm'_apply, fderiv_gradient, inner_hessianOperator_left]
      conv_rhs => rw [eq_sum_smul_single ξ]
      simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
        dotProduct, Matrix.mulVec, Hmat, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [(hu2.contDiffAt (hΩ.mem_nhds hx)).isSymmSndFDerivAt (by norm_num) _ _]
      ring
  have hH_det : ∀ x ∈ Ω, (Hmat x).det = G x := fun x hx ↦ by
    rw [← hpde x hx, fderiv_gradient,
      (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).det_hessianOperator u x]
    congr 1; ext i j
    simp only [Hmat, Matrix.of_apply, EuclideanSpace.basisFun_apply]
    exact ((hu2.contDiffAt (hΩ.mem_nhds hx)).isSymmSndFDerivAt (by norm_num) _ _).symm
  refine isLocHolderContDiff_succ_of_forall_single hα1.le hΩ
    (hu2.of_le (by norm_num)) fun k ↦ ?_
  have hloc : ∀ x₀ ∈ Ω, ∃ r > 0, ball x₀ (r / 2) ⊆ Ω ∧
      ContDiffOn ℝ 2 (fun x ↦ fderiv ℝ u x (EuclideanSpace.single k 1))
        (ball x₀ (r / 2)) ∧
      ∃ H : ℝ≥0, HolderOnWith H α
        (iteratedFDeriv ℝ 2 (fun x ↦ fderiv ℝ u x (EuclideanSpace.single k 1)))
        (closedBall x₀ (r / 4)) := by
    intro x₀ hx₀
    obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
    set r := ε / 8
    have hr : 0 < r := by positivity
    have h4r_sub : closedBall x₀ (4 * r) ⊆ Ω :=
      (closedBall_subset_ball (by simp only [r]; linarith)).trans hεΩ
    have hc4 : IsCompact (closedBall x₀ (4 * r)) := isCompact_closedBall x₀ (4 * r)
    obtain ⟨lam₀, Lam₀, hlam₀, hlam₀_le, hH_qbounds⟩ :=
      hessian_quad_bounds_on_compact hΩ hu2 hpd hc4
        (nonempty_closedBall.mpr (by positivity)) h4r_sub
    have hH_bounds : ∀ x ∈ closedBall x₀ (4 * r), ∀ ξ : E,
        lam₀ * ‖ξ‖ ^ 2 ≤ (Hmat x).toQuadraticForm' ξ ∧
          (Hmat x).toQuadraticForm' ξ ≤ Lam₀ * ‖ξ‖ ^ 2 := fun x hx ξ ↦ by
      rw [hH_quad x (h4r_sub hx) ξ]; exact hH_qbounds x hx ξ
    obtain ⟨Mu2, hMu2⟩ := hc4.exists_bound_of_continuousOn
      ((continuousOn_iteratedFDeriv_of_isOpen hΩ hu2 le_rfl).mono h4r_sub)
    obtain ⟨Ku2, hKu2⟩ := isLocHolderContDiff_holderOnWith_of_isCompact hΩ hu hc4 h4r_sub
    obtain ⟨KdG, hKdG⟩ := isLocHolderContDiff_holderOnWith_of_isCompact hΩ
      (isLocHolderContDiff_fderiv_apply hΩ hG (EuclideanSpace.single k 1)) hc4 h4r_sub
    set B : ℝ := ((m : ℝ) + 1) * max Mu2 0
    have hHmat_norm :
        ∀ x ∈ closedBall x₀ (4 * r), ‖Hmat x‖ ≤ B := fun x hx ↦ by
      refine linfty_opNorm_le_of_entry_le (le_max_right _ _) fun i j ↦ ?_
      simp only [Hmat, Matrix.of_apply]
      exact (ContinuousLinearMap.le_opNorm₂ _ _ _).trans <| by
        rw [PiLp.norm_single, PiLp.norm_single, norm_one, mul_one, mul_one,
          ← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
        exact (hMu2 x hx).trans (le_max_left _ _)
    set KH : ℝ≥0 := ((m + 1 : ℕ) : ℝ≥0) * Ku2
    have hHmat_hol : HolderOnWith KH α Hmat (closedBall x₀ (4 * r)) := by
      have hf2 := (holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two u).mpr hKu2
      refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
      rw [dist_eq_norm]
      have hentry : ∀ i j, ‖(Hmat x - Hmat y) i j‖ ≤ (Ku2 : ℝ) * dist x y ^ (α : ℝ) := by
        intro i j
        simp only [Matrix.sub_apply, Hmat, Matrix.of_apply]
        let ei : E := EuclideanSpace.single i 1
        let ej : E := EuclideanSpace.single j 1
        calc ‖fderiv ℝ (fderiv ℝ u) x ei ej - fderiv ℝ (fderiv ℝ u) y ei ej‖
            = ‖(fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y) ei ej‖ := by simp
          _ ≤ ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ * ‖ei‖ * ‖ej‖ := by
              exact ContinuousLinearMap.le_opNorm₂ _ _ _
          _ ≤ (Ku2 : ℝ) * dist x y ^ (α : ℝ) := by
              simp only [ei, ej, PiLp.norm_single, norm_one, mul_one]
              rw [← dist_eq_norm]
              exact hf2.dist_le hx hy
      have hbd := linfty_opNorm_le_of_entry_le (by positivity) hentry
      have hKH_coe : (KH : ℝ) = ((m : ℝ) + 1) * (Ku2 : ℝ) := by
        simp only [KH]; push_cast; rfl
      rw [hKH_coe, mul_assoc]
      exact hbd
    choose Ladj hLadj using fun i j ↦
      exists_lipschitzOnWith_adjugate_entry (m := m) B i j
    set Ka : ℝ≥0 := (∑ i, ∑ j, Ladj i j) * KH
    let hseq : ℕ → ℝ := fun p ↦ r / ((p : ℝ) + 2)
    have hh_pos : ∀ p, 0 < hseq p := fun p ↦ by positivity
    have hh_lt : ∀ p, hseq p < r := fun p ↦ div_lt_self hr (by linarith)
    let M_seg : ℕ → ℝ → E → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      fun p t x ↦ (1 - t) • Hmat x + t • Hmat (x + hseq p • EuclideanSpace.single k 1)
    let a_seq : ℕ → E → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      fun p x ↦ Matrix.of fun i j ↦ ∫ t in (0 : ℝ)..1, (M_seg p t x).adjugate i j
    set lam_a : ℝ := lam₀ ^ (m + 1) / Lam₀
    set Lam_a : ℝ := Lam₀ ^ (m + 1) / lam₀
    have ha_ell_seq : ∀ p, PDE.UniformlyEllipticOn (ball x₀ (2 * r)) (a_seq p) lam_a Lam_a := by
      intro p
      rw [PDE.uniformlyEllipticOn_iff]
      refine ⟨div_pos (pow_pos hlam₀ _) (hlam₀.trans_le hlam₀_le),
        div_le_div₀ (pow_nonneg (hlam₀.trans_le hlam₀_le).le _)
          (pow_le_pow_left₀ hlam₀.le hlam₀_le _) hlam₀ hlam₀_le, fun {x} hx ↦ ?_⟩
      have hx4 : x ∈ closedBall x₀ (4 * r) :=
        ball_subset_closedBall (ball_subset_ball (by linarith) hx)
      have hxh4 : x + hseq p • EuclideanSpace.single k 1 ∈ closedBall x₀ (4 * r) :=
        mem_closedBall_shift k hx (hh_pos p) (hh_lt p)
      exact adjugate_segment_elliptic hlam₀ hlam₀_le (hH_symm x (h4r_sub hx4))
        (hH_symm _ (h4r_sub hxh4)) (hH_bounds x hx4) (hH_bounds _ hxh4)
    have ha_hol_seq :
        ∀ p i j, HolderOnWith Ka α (fun x ↦ a_seq p x i j) (ball x₀ (2 * r)) := by
      intro p i j
      refine holderOnWith_intervalIntegral_on (s := ball x₀ (2 * r))
        (q := fun t x ↦ (M_seg p t x).adjugate i j)
        (fun x _ ↦ (continuous_adjugate_segment_entry _ _ i j).intervalIntegrable 0 1)
        fun t ht ↦ ?_
      have hM_in :
          ∀ x ∈ ball x₀ (2 * r), M_seg p t x ∈ closedBall 0 B := fun x hx ↦ by
        rw [mem_closedBall_zero_iff]
        have h1 := hHmat_norm x (ball_subset_closedBall (ball_subset_ball (by linarith) hx))
        have h2 := hHmat_norm _ (mem_closedBall_shift k hx (hh_pos p) (hh_lt p))
        let xh := x + hseq p • EuclideanSpace.single k 1
        calc ‖M_seg p t x‖
            ≤ ‖(1 - t) • Hmat x‖ + ‖t • Hmat xh‖ := norm_add_le _ _
          _ = (1 - t) * ‖Hmat x‖ + t * ‖Hmat xh‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
                Real.norm_of_nonneg ht.1]
          _ ≤ (1 - t) * B + t * B := by
              have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
              nlinarith [ht.1]
          _ = B := by ring
      have hM_hol : HolderOnWith KH α (M_seg p t) (ball x₀ (2 * r)) := by
        refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
        have hx4 : x ∈ closedBall x₀ (4 * r) :=
          ball_subset_closedBall (ball_subset_ball (by linarith) hx)
        have hy4 : y ∈ closedBall x₀ (4 * r) :=
          ball_subset_closedBall (ball_subset_ball (by linarith) hy)
        rw [dist_eq_norm, show M_seg p t x - M_seg p t y =
          (1 - t) • (Hmat x - Hmat y) + t • (Hmat (x + hseq p • EuclideanSpace.single k 1) -
            Hmat (y + hseq p • EuclideanSpace.single k 1)) by simp only [M_seg]; module]
        have hd1 := hHmat_hol.dist_le hx4 hy4
        have hd2 := hHmat_hol.dist_le (mem_closedBall_shift k hx (hh_pos p) (hh_lt p))
          (mem_closedBall_shift k hy (hh_pos p) (hh_lt p))
        rw [dist_add_right] at hd2
        rw [dist_eq_norm] at hd1 hd2
        calc _ ≤ (1 - t) * ‖Hmat x - Hmat y‖ +
                t * ‖Hmat (x + hseq p • EuclideanSpace.single k 1) -
                  Hmat (y + hseq p • EuclideanSpace.single k 1)‖ :=
              (norm_add_le _ _).trans_eq (by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
                  Real.norm_of_nonneg ht.1])
          _ ≤ (1 - t) * ((KH : ℝ) * dist x y ^ (α : ℝ)) +
                t * ((KH : ℝ) * dist x y ^ (α : ℝ)) := by
              have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
              nlinarith [ht.1]
          _ = (KH : ℝ) * dist x y ^ (α : ℝ) := by ring
      refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
      have hLle : (Ladj i j : ℝ) ≤ (∑ a, ∑ b, Ladj a b : ℝ≥0) := by
        exact_mod_cast (Finset.single_le_sum (f := fun b ↦ Ladj i b) (fun _ _ ↦ zero_le)
          (Finset.mem_univ j)).trans
          (Finset.single_le_sum (f := fun a ↦ ∑ b, Ladj a b) (fun _ _ ↦ zero_le)
            (Finset.mem_univ i))
      have hlip : dist ((M_seg p t x).adjugate i j) ((M_seg p t y).adjugate i j) ≤
          (Ladj i j : ℝ) * dist (M_seg p t x) (M_seg p t y) := by
        simpa using (hLadj i j).holderOnWith.dist_le (hM_in x hx) (hM_in y hy)
      calc dist ((M_seg p t x).adjugate i j) ((M_seg p t y).adjugate i j)
          ≤ (Ladj i j : ℝ) * dist (M_seg p t x) (M_seg p t y) := hlip
        _ ≤ (Ladj i j : ℝ) * ((KH : ℝ) * dist x y ^ (α : ℝ)) :=
            mul_le_mul_of_nonneg_left (hM_hol.dist_le hx hy) (NNReal.coe_nonneg _)
        _ ≤ (Ka : ℝ) * dist x y ^ (α : ℝ) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hLle (NNReal.coe_nonneg _)) (by positivity)
    have hrhs_hol : ∀ p, HolderOnWith KdG α (fun x ↦
        ∑ i, ∑ j, a_seq p x i j •
          fderiv ℝ (fderiv ℝ (diffQuot u k (r / ((p : ℝ) + 2)))) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) (ball x₀ (2 * r)) := by
      intro p
      have heq : EqOn (diffQuot G k (hseq p))
          (fun x ↦ ∑ i, ∑ j, a_seq p x i j •
            fderiv ℝ (fderiv ℝ (diffQuot u k (hseq p))) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) (ball x₀ (2 * r)) := by
        intro x hx
        have hx4 : x ∈ closedBall x₀ (4 * r) :=
          ball_subset_closedBall (ball_subset_ball (by linarith) hx)
        have hxh4 : x + hseq p • EuclideanSpace.single k 1 ∈ closedBall x₀ (4 * r) :=
          mem_closedBall_shift k hx (hh_pos p) (hh_lt p)
        rw [diffQuot_apply, ← hH_det _ (h4r_sub hxh4), ← hH_det x (h4r_sub hx4),
          adjugate_segment_det_sub (hH_symm x (h4r_sub hx4)) (hH_symm _ (h4r_sub hxh4)),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hfd2 := PaperLib.Geometry.AffineDifferentialGeometry.fderiv_fderiv_diffQuot
          hΩ hu2 (h4r_sub hx4) (h4r_sub hxh4)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
        simp only [smul_eq_mul, a_seq, M_seg, Matrix.of_apply, hfd2, Hmat]
        ring
      have hsub_ball : closedBall x₀ (2 * r + |hseq p|) ⊆ closedBall x₀ (4 * r) :=
        closedBall_subset_closedBall (by rw [abs_of_pos (hh_pos p)]; linarith [hh_lt p])
      exact holderOnWith_congr (holderOnWith_diffQuot hΩ (hh_pos p).ne' hG1
        (hsub_ball.trans h4r_sub)
        ((holderOnWith_iteratedFDeriv_zero_iff.mp hKdG).mono hsub_ball)) heq
    obtain ⟨hcd2, H_lim, hH_lim⟩ := diffQuot_boost_from_schauder hα hα1 hΩ hr hu h4r_sub
      ha_ell_seq ha_hol_seq hrhs_hol
    have hsub_half : ball x₀ (r / 2) ⊆ Ω :=
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans h4r_sub
    exact ⟨r, hr, hsub_half, hcd2, H_lim, hH_lim⟩
  refine isLocHolderContDiff_iff.mpr ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨r, hr, -, hcd2, -⟩ := hloc x hx
    exact (hcd2.contDiffAt (ball_mem_nhds x (half_pos hr))).contDiffWithinAt
  · obtain ⟨r, hr, hsub, -, H, hH⟩ := hloc x hx
    exact ⟨r / 4, by positivity, (closedBall_subset_ball (by linarith)).trans hsub, H, hH⟩

private lemma mongeAmpere_boost_succ
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {Ω : Set E} (hΩ : IsOpen Ω)
    {u G : E → ℝ} {k : ℕ}
    (hu : IsLocHolderContDiff α (k + 3) u Ω) (hG : IsLocHolderContDiff α (k + 2) G Ω)
    (hpd : ∀ x ∈ Ω, ∀ v : E, v ≠ 0 → 0 < ⟪fderiv ℝ (∇ u) x v, v⟫_ℝ)
    (hpde : ∀ x ∈ Ω, (fderiv ℝ (∇ u) x).det = G x) :
    IsLocHolderContDiff α (k + 4) u Ω := by
  let b := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
  let A : E → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    fun x ↦ LinearMap.toMatrix b.toBasis b.toBasis (fderiv ℝ (∇ u) x).toLinearMap
  have huk3 : ContDiffOn ℝ (k + 3 : ℕ) u Ω := (isLocHolderContDiff_iff.mp hu).1
  have hu2 : ContDiffOn ℝ 2 u Ω := huk3.of_le (by exact_mod_cast (by omega : 2 ≤ k + 3))
  have hu3 : ContDiffOn ℝ 3 u Ω := huk3.of_le (by exact_mod_cast (by omega : 3 ≤ k + 3))
  have hA_entry : ∀ x ∈ Ω, ∀ i j,
      A x i j =
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
    fun x hx i j ↦ by
      have hux : ContDiffAt ℝ 2 u x := hu2.contDiffAt (hΩ.mem_nhds hx)
      have hMat : A x i j =
          LinearMap.toMatrix b.toBasis b.toBasis (hessianOperator u x).toLinearMap i j := by
        simp only [A, fderiv_gradient]
      rw [hMat, b.toMatrix_hessianOperator_apply]
      simpa [b, EuclideanSpace.basisFun_apply] using (hux.isSymmSndFDerivAt (by norm_num) _ _).symm
  have hA_herm : ∀ x ∈ Ω, (A x).IsHermitian := fun x hx ↦ by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, hA_entry x hx]
    exact (hu2.contDiffAt (hΩ.mem_nhds hx)).isSymmSndFDerivAt (by norm_num) _ _
  have hA_quad :
      ∀ x ∈ Ω, ∀ ξ : E, (A x).toQuadraticForm' ξ = ⟪fderiv ℝ (∇ u) x ξ, ξ⟫_ℝ :=
    fun x hx ξ ↦ by
      rw [Matrix.toQuadraticForm'_apply, fderiv_gradient, inner_hessianOperator_left]
      conv_rhs => rw [eq_sum_smul_single ξ]
      simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
        dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [hA_entry x hx i j,
          (hu2.contDiffAt (hΩ.mem_nhds hx)).isSymmSndFDerivAt (by norm_num) _ _]
        ring
  have hA_det_pos : ∀ x ∈ Ω, 0 < (A x).det := fun x hx ↦ by
    have hAh := hA_herm x hx
    rw [hAh.det_eq_prod_eigenvalues]
    refine Finset.prod_pos fun i _ ↦ ?_
    have hvi : hAh.eigenvectorBasis i ≠ 0 := fun h0 ↦ by
      have h1 := hAh.eigenvectorBasis.orthonormal.1 i; simp [h0] at h1
    have hpos := hpd x hx (hAh.eigenvectorBasis i) hvi
    rw [← hA_quad x hx, Matrix.toQuadraticForm'_apply, hAh.mulVec_eigenvectorBasis i,
      dotProduct_smul, smul_eq_mul] at hpos
    have hdot : (hAh.eigenvectorBasis i : Fin (m + 1) → ℝ) ⬝ᵥ
        (hAh.eigenvectorBasis i : Fin (m + 1) → ℝ) = 1 := by
      have h1 : ⟪hAh.eigenvectorBasis i, hAh.eigenvectorBasis i⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, hAh.eigenvectorBasis.orthonormal.1 i, one_pow]
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h1
      exact h1
    simpa [hdot] using hpos
  have hG_pos : ∀ x ∈ Ω, 0 < G x := fun x hx ↦ by
    rw [← hpde x hx, ContinuousLinearMap.det, ← LinearMap.det_toMatrix b.toBasis]
    exact hA_det_pos x hx
  have hA_reg : ∀ i j, IsLocHolderContDiff α (k + 1) (fun x ↦ A x i j) Ω := fun i j ↦
    isLocHolderContDiff_congr hΩ (fun x hx ↦ (hA_entry x hx i j).symm)
      (isLocHolderContDiff_comp_clm
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)) hΩ
        (isLocHolderContDiff_fderiv_apply hΩ (isLocHolderContDiff_fderiv hΩ hu) _))
  have ha_reg : ∀ i j, IsLocHolderContDiff α (k + 1) (fun x ↦ (A x)⁻¹ i j) Ω := fun i j ↦
    isLocHolderContDiff_matrix_inv hα1.le hΩ hA_reg (fun x hx ↦ (hA_det_pos x hx).ne') i j
  have ha_ell : ∀ x ∈ Ω, ∃ lam > 0, ∀ ξ : E,
      lam * ‖ξ‖ ^ 2 ≤ ((A x)⁻¹).toQuadraticForm' ξ := by
    intro x hx
    obtain ⟨lam₀, Lam₀, hlam₀, hlam₀_le, hqb⟩ := hessian_quad_bounds_on_compact hΩ
      hu2 hpd isCompact_singleton (singleton_nonempty x) (singleton_subset_iff.mpr hx)
    have hadj := (adjugate_elliptic_of_isHermitian hlam₀ hlam₀_le (hA_herm x hx)
      (fun ξ ↦ by rw [hA_quad x hx ξ]; exact (hqb x rfl ξ).1)
      (fun ξ ↦ by rw [hA_quad x hx ξ]; exact (hqb x rfl ξ).2)).1
    refine ⟨(A x).det⁻¹ * (lam₀ ^ (m + 1) / Lam₀),
      mul_pos (inv_pos.mpr (hA_det_pos x hx))
        (div_pos (pow_pos hlam₀ _) (hlam₀.trans_le hlam₀_le)), fun ξ ↦ ?_⟩
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.toQuadraticForm'_apply, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul, ← Matrix.toQuadraticForm'_apply, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hadj ξ) (inv_pos.mpr (hA_det_pos x hx)).le
  refine isLocHolderContDiff_succ_of_forall_single hα1.le hΩ
    (hu2.of_le (by norm_num)) fun l ↦ ?_
  have hw_pde : ∀ x ∈ Ω, ∑ i, ∑ j, (A x)⁻¹ i j •
      fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single l 1))) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      fderiv ℝ G x (EuclideanSpace.single l 1) * (G x)⁻¹ := fun x hx ↦ by
    have hdet_ne : (fderiv ℝ (∇ u) x).det ≠ 0 := by
      rw [hpde x hx]; exact (hG_pos x hx).ne'
    simpa only [A, b, EuclideanSpace.basisFun_apply, div_eq_mul_inv] using
      b.sum_inv_hessian_directional_eq (hu3.contDiffAt (hΩ.mem_nhds hx)) hdet_ne
        (Filter.eventually_of_mem (hΩ.mem_nhds hx) hpde) (EuclideanSpace.single l 1)
  exact isLocHolderContDiff_of_sum_smul_fderiv_fderiv_eq hα hα1 hΩ ha_ell (k + 1) ha_reg
    (isLocHolderContDiff_mul hα1.le hΩ (isLocHolderContDiff_fderiv_apply hΩ hG _)
      (isLocHolderContDiff_inv hα1.le hΩ
        (isLocHolderContDiff_of_le hα1.le (Nat.le_succ (k + 1)) hΩ hG)
        fun x hx ↦ (hG_pos x hx).ne'))
    (isLocHolderContDiff_fderiv_apply hΩ
      (isLocHolderContDiff_of_le hα1.le (by omega : 3 ≤ k + 3) hΩ hu) _)
    hw_pde

end NonlinearBootstrap

section PublicBootstrap

/-- **Interior `C^∞` bootstrap for the gradient-dependent exponential Monge–Ampère equation.**
Let `n ≥ 1`, let `Ω ⊆ EuclideanSpace ℝ (Fin n)` be open, and let `u` be locally `C^{2,α}` on
`Ω` (`0 < α < 1`) with strictly positive-definite Hessian everywhere on `Ω`, solving
`det (D² u x) = exp (W (∇ u x) - V x)` for globally smooth functions `V, W ∈ C^∞`.
Then `u` is `C^∞` on `Ω`. -/
theorem contDiffOn_infty_of_mongeAmpere_exp_grad {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u V W : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω)
    (hu_hol : ∀ x ∈ Ω, ∃ r > 0, Metric.closedBall x r ⊆ Ω ∧
      ∃ K : ℝ≥0, HolderOnWith K α (iteratedFDeriv ℝ 2 u) (Metric.closedBall x r))
    (hpd : ∀ x ∈ Ω, ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 → 0 < ⟪fderiv ℝ (∇ u) x v, v⟫_ℝ)
    (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W)
    (hpde : ∀ x ∈ Ω, (fderiv ℝ (∇ u) x).det = Real.exp (W (∇ u x) - V x)) :
    ContDiffOn ℝ ∞ u Ω := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let G : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦ Real.exp (W (∇ u x) - V x)
  have hG_of_u : ∀ k : ℕ, TauCeti.IsLocHolderContDiff α (k + 2) u Ω →
      TauCeti.IsLocHolderContDiff α (k + 1) G Ω := fun k huk ↦ by
    have hgrad : TauCeti.IsLocHolderContDiff α (k + 1) (∇ u) Ω :=
      TauCeti.isLocHolderContDiff_comp_clm
        (toDual ℝ (EuclideanSpace ℝ (Fin (m + 1)))).symm.toContinuousLinearMap hΩ
        (TauCeti.isLocHolderContDiff_fderiv hΩ huk)
    have hWgrad : TauCeti.IsLocHolderContDiff α (k + 1) (W ∘ ∇ u) Ω :=
      isLocHolderContDiff_comp_contDiffOn hα1.le hΩ hW (k + 1) hgrad
    have hV_reg : TauCeti.IsLocHolderContDiff α (k + 1) V Ω :=
      TauCeti.isLocHolderContDiff_of_contDiffOn_infty hα1.le (k + 1) hΩ hV.contDiffOn
    have hdiff : TauCeti.IsLocHolderContDiff α (k + 1) (fun x ↦ W (∇ u x) - V x) Ω :=
      TauCeti.isLocHolderContDiff_sub hΩ hWgrad hV_reg
    exact isLocHolderContDiff_comp_real hα1.le hΩ Real.contDiff_exp (k + 1) hdiff
  have hall : ∀ k : ℕ, TauCeti.IsLocHolderContDiff α (k + 2) u Ω := by
    intro k
    induction k with
    | zero => exact TauCeti.isLocHolderContDiff_iff.mpr ⟨hu, hu_hol⟩
    | succ k ih =>
      cases k with
      | zero =>
        exact mongeAmpere_boost_two_to_three hα hα1 hΩ ih (hG_of_u 0 ih) hpd hpde
      | succ k =>
        exact mongeAmpere_boost_succ hα hα1 hΩ ih (hG_of_u (k + 1) ih) hpd hpde
  rw [contDiffOn_infty]
  exact fun k ↦ (TauCeti.isLocHolderContDiff_iff.mp (hall k)).1.of_le
    (by exact_mod_cast Nat.le_add_right k 2)

end PublicBootstrap

end PaperLib.MongeAmpere
