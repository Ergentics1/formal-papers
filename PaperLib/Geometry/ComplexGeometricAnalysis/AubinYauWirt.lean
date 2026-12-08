module

public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerCharts
public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerCoords
import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerRicciFormula

/-!
# Wirtinger Calculus Identities and Holomorphic Kähler Symmetry

Reusable second-order Wirtinger calculus lemmas for complex geometric analysis:
- `wirtingerDel_comp_holo`, `wirtingerDelBar_comp_holo`: holomorphic chain rules.
- `wirtingerDel_matrix_inv`, `wirtingerDelBar_matrix_inv`: derivatives of matrix inverses.
- `wirtingerDelBar_wirtingerDel_log_det_re`: second Wirtinger derivative of `log (det H).re`.
- `wirtinger_fourth_comm`: fourth-order commutation
  `∂_{\bar k} ∂_k ∂_i ∂_{\bar i} = ∂_{\bar i} ∂_i ∂_k ∂_{\bar k}`.
- `wirtingerDel_chartHerm_symm`, `wirtingerDelBar_chartHerm_symm`: Kähler symmetry directly
  from `dσ = 0` and `J`-invariance.
-/

public section

open Filter Manifold Matrix Metric Module Set Topology
open scoped ContDiff ComplexOrder Matrix NNReal TauCeti.ComplexManifold

namespace TauCeti.SmoothTwoForm.IsKahler

section WirtingerCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem wirtingerDel_congr_of_eventuallyEq {ι : Type*} (b : Basis ι ℂ E) (α : ι)
    {f g : E → ℂ} {z : E} (h : f =ᶠ[𝓝 z] g) :
    wirtingerDel b α f z = wirtingerDel b α g z := by
  rw [wirtingerDel_def, wirtingerDel_def, h.fderiv_eq]

theorem wirtingerDelBar_congr_of_eventuallyEq {ι : Type*} (b : Basis ι ℂ E) (α : ι)
    {f g : E → ℂ} {z : E} (h : f =ᶠ[𝓝 z] g) :
    wirtingerDelBar b α f z = wirtingerDelBar b α g z := by
  rw [wirtingerDelBar_def, wirtingerDelBar_def, h.fderiv_eq]

theorem wirtingerDel_sub {ι : Type*} (b : Basis ι ℂ E) (α : ι)
    {f g : E → ℂ} {z : E} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    wirtingerDel b α (fun w ↦ f w - g w) z = wirtingerDel b α f z - wirtingerDel b α g z := by
  have hsub : (fun w ↦ f w - g w) = fun w ↦ f w + (-1 : ℂ) * g w := by
    ext w; ring
  rw [hsub, wirtingerDel_add b α hf (hg.const_mul _), wirtingerDel_const_mul b α _ hg]
  ring

theorem wirtingerDelBar_sub {ι : Type*} (b : Basis ι ℂ E) (α : ι)
    {f g : E → ℂ} {z : E} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    wirtingerDelBar b α (fun w ↦ f w - g w) z =
      wirtingerDelBar b α f z - wirtingerDelBar b α g z := by
  have hsub : (fun w ↦ f w - g w) = fun w ↦ f w + (-1 : ℂ) * g w := by
    ext w; ring
  rw [hsub, wirtingerDelBar_add b α hf (hg.const_mul _), wirtingerDelBar_const_mul b α _ hg]
  ring

theorem contDiffAt_wirtingerDel {ι : Type*} (b : Basis ι ℂ E) (α : ι)
    {n m : WithTop ℕ∞} (hm : n + 1 ≤ m) {f : E → ℂ} {z : E} (hf : ContDiffAt ℝ m f z) :
    ContDiffAt ℝ n (wirtingerDel b α f) z := by
  have hfd : ContDiffAt ℝ n (fderiv ℝ f) z := (hf.of_le hm).fderiv_right le_rfl
  have h1 : ContDiffAt ℝ n (fun w ↦ fderiv ℝ f w (b α)) z :=
    (ContinuousLinearMap.apply ℝ ℂ (b α)).contDiff.contDiffAt.comp z hfd
  have h2 : ContDiffAt ℝ n (fun w ↦ fderiv ℝ f w (Complex.I • b α)) z :=
    (ContinuousLinearMap.apply ℝ ℂ (Complex.I • b α)).contDiff.contDiffAt.comp z hfd
  have heq : wirtingerDel b α f =
      fun w ↦ (2 : ℂ)⁻¹ * (fderiv ℝ f w (b α) - Complex.I * fderiv ℝ f w (Complex.I • b α)) :=
    funext fun w ↦ wirtingerDel_def b α f w
  rw [heq]
  exact contDiffAt_const.mul (h1.sub (contDiffAt_const.mul h2))

theorem contDiffAt_wirtingerDelBar {ι : Type*} (b : Basis ι ℂ E) (α : ι)
    {n m : WithTop ℕ∞} (hm : n + 1 ≤ m) {f : E → ℂ} {z : E} (hf : ContDiffAt ℝ m f z) :
    ContDiffAt ℝ n (wirtingerDelBar b α f) z := by
  have hfd : ContDiffAt ℝ n (fderiv ℝ f) z := (hf.of_le hm).fderiv_right le_rfl
  have h1 : ContDiffAt ℝ n (fun w ↦ fderiv ℝ f w (b α)) z :=
    (ContinuousLinearMap.apply ℝ ℂ (b α)).contDiff.contDiffAt.comp z hfd
  have h2 : ContDiffAt ℝ n (fun w ↦ fderiv ℝ f w (Complex.I • b α)) z :=
    (ContinuousLinearMap.apply ℝ ℂ (Complex.I • b α)).contDiff.contDiffAt.comp z hfd
  have heq : wirtingerDelBar b α f =
      fun w ↦ (2 : ℂ)⁻¹ * (fderiv ℝ f w (b α) + Complex.I * fderiv ℝ f w (Complex.I • b α)) :=
    funext fun w ↦ wirtingerDelBar_def b α f w
  rw [heq]
  exact contDiffAt_const.mul (h1.add (contDiffAt_const.mul h2))

theorem wirtingerDelBar_wirtingerDelBar_comm {ι : Type*} (b : Basis ι ℂ E) (α β : ι)
    {f : E → ℂ} {z : E} (hf : ContDiffAt ℝ 2 f z) :
    wirtingerDelBar b α (wirtingerDelBar b β f) z =
      wirtingerDelBar b β (wirtingerDelBar b α f) z := by
  have hsf : ContDiffAt ℝ 2 (fun w ↦ star (f w)) z :=
    Complex.conjCLE.contDiff.contDiffAt.comp z hf
  have hstar_del (γ : ι) (w : E) (hd : DifferentiableAt ℝ f w) :
      wirtingerDelBar b γ f w = star (wirtingerDel b γ (fun y ↦ star (f y)) w) := by
    have h1 := star_wirtingerDel b γ (f := fun y ↦ star (f y)) (z := w)
      (Complex.conjCLE.differentiableAt.comp w hd)
    have hss : (fun y ↦ star (star (f y))) = f := funext fun y ↦ star_star _
    rw [hss] at h1
    exact h1.symm
  have hfn (γ : ι) : wirtingerDelBar b γ f =ᶠ[𝓝 z]
      fun w ↦ star (wirtingerDel b γ (fun y ↦ star (f y)) w) := by
    filter_upwards [hf.eventually (by simp : (2 : WithTop ℕ∞) ≠ ∞)] with w hw
    exact hstar_del γ w (hw.differentiableAt (by simp))
  have hstep (γ δ : ι) : wirtingerDelBar b γ (wirtingerDelBar b δ f) z =
      star (wirtingerDel b γ (wirtingerDel b δ (fun y ↦ star (f y))) z) := by
    rw [wirtingerDelBar_congr_of_eventuallyEq b γ (hfn δ)]
    have hd : DifferentiableAt ℝ (wirtingerDel b δ (fun y ↦ star (f y))) z :=
      (contDiffAt_wirtingerDel b δ (n := 1) (by norm_num) hsf).differentiableAt one_ne_zero
    exact (star_wirtingerDel b γ hd).symm
  rw [hstep α β, hstep β α, wirtingerDel_wirtingerDel_comm b α β hsf]

theorem wirtinger_fourth_comm {ι : Type*} (b : Basis ι ℂ E) (k i : ι)
    {u : E → ℂ} {z : E} (hu : ContDiffAt ℝ 4 u z) :
    wirtingerDelBar b k (wirtingerDel b k (wirtingerDel b i (wirtingerDelBar b i u))) z =
      wirtingerDelBar b i (wirtingerDel b i (wirtingerDel b k (wirtingerDelBar b k u))) z := by
  have hev : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ 4 u w :=
    hu.eventually (by simp : (4 : WithTop ℕ∞) ≠ ∞)
  have hcd_b (γ : ι) {w : E} (hw : ContDiffAt ℝ 4 u w) :
      ContDiffAt ℝ 3 (wirtingerDelBar b γ u) w :=
    contDiffAt_wirtingerDelBar b γ (n := 3) (by norm_num) hw
  have hcd_d (γ : ι) {w : E} (hw : ContDiffAt ℝ 4 u w) :
      ContDiffAt ℝ 3 (wirtingerDel b γ u) w :=
    contDiffAt_wirtingerDel b γ (n := 3) (by norm_num) hw
  have h1 : wirtingerDel b k (wirtingerDel b i (wirtingerDelBar b i u)) =ᶠ[𝓝 z]
      wirtingerDel b i (wirtingerDel b k (wirtingerDelBar b i u)) := by
    filter_upwards [hev] with w hw
    exact wirtingerDel_wirtingerDel_comm b k i ((hcd_b i hw).of_le (by norm_num))
  have h2 : wirtingerDel b k (wirtingerDelBar b i u) =ᶠ[𝓝 z]
      wirtingerDelBar b i (wirtingerDel b k u) := by
    filter_upwards [hev] with w hw
    exact wirtingerDel_wirtingerDelBar_comm b k i (hw.of_le (by norm_num))
  have h3 : wirtingerDelBar b k (wirtingerDelBar b i (wirtingerDel b k u)) =ᶠ[𝓝 z]
      wirtingerDelBar b i (wirtingerDelBar b k (wirtingerDel b k u)) := by
    filter_upwards [hev] with w hw
    exact wirtingerDelBar_wirtingerDelBar_comm b k i ((hcd_d k hw).of_le (by norm_num))
  have h4 : wirtingerDelBar b k (wirtingerDel b k u) =ᶠ[𝓝 z]
      wirtingerDel b k (wirtingerDelBar b k u) := by
    filter_upwards [hev] with w hw
    exact (wirtingerDel_wirtingerDelBar_comm b k k (hw.of_le (by norm_num))).symm
  have h5 : wirtingerDel b i (wirtingerDelBar b k (wirtingerDel b k u)) =ᶠ[𝓝 z]
      wirtingerDel b i (wirtingerDel b k (wirtingerDelBar b k u)) := by
    filter_upwards [h4.eventuallyEq_nhds] with w hw
    exact wirtingerDel_congr_of_eventuallyEq b i hw
  have h6 : wirtingerDelBar b k (wirtingerDel b k (wirtingerDelBar b i u)) =ᶠ[𝓝 z]
      wirtingerDelBar b k (wirtingerDelBar b i (wirtingerDel b k u)) := by
    filter_upwards [h2.eventuallyEq_nhds] with w hw
    exact wirtingerDelBar_congr_of_eventuallyEq b k hw
  have h7 : wirtingerDelBar b k (wirtingerDel b k (wirtingerDelBar b i u)) =ᶠ[𝓝 z]
      wirtingerDelBar b i (wirtingerDelBar b k (wirtingerDel b k u)) := h6.trans h3
  calc wirtingerDelBar b k (wirtingerDel b k (wirtingerDel b i (wirtingerDelBar b i u))) z
      = wirtingerDelBar b k (wirtingerDel b i (wirtingerDel b k (wirtingerDelBar b i u))) z :=
        wirtingerDelBar_congr_of_eventuallyEq b k h1
    _ = wirtingerDel b i (wirtingerDelBar b k (wirtingerDel b k (wirtingerDelBar b i u))) z :=
        (wirtingerDel_wirtingerDelBar_comm b i k
          (contDiffAt_wirtingerDel b k (n := 2) (by norm_num) (hcd_b i hu))).symm
    _ = wirtingerDel b i (wirtingerDelBar b i (wirtingerDelBar b k (wirtingerDel b k u))) z :=
        wirtingerDel_congr_of_eventuallyEq b i h7
    _ = wirtingerDelBar b i (wirtingerDel b i (wirtingerDelBar b k (wirtingerDel b k u))) z :=
        wirtingerDel_wirtingerDelBar_comm b i i
          (contDiffAt_wirtingerDelBar b k (n := 2) (by norm_num) (hcd_d k hu))
    _ = wirtingerDelBar b i (wirtingerDel b i (wirtingerDel b k (wirtingerDelBar b k u))) z :=
        wirtingerDelBar_congr_of_eventuallyEq b i h5

theorem wirtingerDel_clm_complex {ι : Type*} (b : Basis ι ℂ E) (γ : ι)
    (L : E →L[ℂ] ℂ) (z : E) :
    wirtingerDel b γ (fun w ↦ L w) z = L (b γ) := by
  have hfd : fderiv ℝ (fun w ↦ L w) z = L.restrictScalars ℝ :=
    (L.restrictScalars ℝ).hasFDerivAt.fderiv
  rw [wirtingerDel_def, hfd]
  simp only [ContinuousLinearMap.coe_restrictScalars', map_smul, smul_eq_mul]
  have hI : Complex.I * (Complex.I * L (b γ)) = -L (b γ) := by
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
  rw [hI]
  ring

theorem wirtingerDelBar_clm_complex {ι : Type*} (b : Basis ι ℂ E) (γ : ι)
    (L : E →L[ℂ] ℂ) (z : E) :
    wirtingerDelBar b γ (fun w ↦ L w) z = 0 := by
  have hfd : fderiv ℝ (fun w ↦ L w) z = L.restrictScalars ℝ :=
    (L.restrictScalars ℝ).hasFDerivAt.fderiv
  rw [wirtingerDelBar_def, hfd]
  simp only [ContinuousLinearMap.coe_restrictScalars', map_smul, smul_eq_mul]
  have hI : Complex.I * (Complex.I * L (b γ)) = -L (b γ) := by
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
  rw [hI]
  ring

theorem wirtingerDel_star_clm_complex {ι : Type*} (b : Basis ι ℂ E) (γ : ι)
    (L : E →L[ℂ] ℂ) (z : E) :
    wirtingerDel b γ (fun w ↦ star (L w)) z = 0 := by
  have hd : DifferentiableAt ℝ (fun w ↦ L w) z := (L.restrictScalars ℝ).differentiableAt
  have h := star_wirtingerDelBar b γ hd
  rw [wirtingerDelBar_clm_complex] at h
  simpa using h.symm

theorem wirtingerDelBar_star_clm_complex {ι : Type*} (b : Basis ι ℂ E) (γ : ι)
    (L : E →L[ℂ] ℂ) (z : E) :
    wirtingerDelBar b γ (fun w ↦ star (L w)) z = star (L (b γ)) := by
  have hd : DifferentiableAt ℝ (fun w ↦ L w) z := (L.restrictScalars ℝ).differentiableAt
  have h := star_wirtingerDel b γ hd
  rw [wirtingerDel_clm_complex] at h
  exact h.symm

theorem wirtingerDel_comp_holo {ι : Type*} [Fintype ι] (b : Basis ι ℂ E) (α : ι)
    {Φ : E → E} {D : E →L[ℂ] E} {f : E → ℂ} {w : E}
    (hΦ : HasFDerivAt Φ D w) (hf : DifferentiableAt ℝ f (Φ w)) :
    wirtingerDel b α (f ∘ Φ) w =
      ∑ r : ι, b.repr (D (b α)) r * wirtingerDel b r f (Φ w) := by
  have hcomp : fderiv ℝ (f ∘ Φ) w = (fderiv ℝ f (Φ w)).comp (D.restrictScalars ℝ) :=
    (hf.hasFDerivAt.comp w (hΦ.restrictScalars ℝ)).fderiv
  have hdecomp (v : E) :
      fderiv ℝ f (Φ w) v =
        ∑ r : ι, ((b.repr v r).re : ℂ) * fderiv ℝ f (Φ w) (b r) +
          ∑ r : ι, ((b.repr v r).im : ℂ) * fderiv ℝ f (Φ w) (Complex.I • b r) := by
    have hv : v = ∑ r : ι, ((b.repr v r).re • b r + (b.repr v r).im • (Complex.I • b r)) := by
      conv_lhs => rw [← b.sum_repr v]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hc : b.repr v r = ((b.repr v r).re : ℂ) + ((b.repr v r).im : ℂ) * Complex.I :=
        (Complex.re_add_im _).symm
      conv_lhs => rw [hc]
      rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
    conv_lhs => rw [hv]
    rw [map_sum]
    simp_rw [map_add]
    rw [Finset.sum_add_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun r _ ↦ by
      rw [map_smul, Complex.real_smul]
  have hI_repr (r : ι) : b.repr (D (Complex.I • b α)) r = Complex.I * b.repr (D (b α)) r := by
    rw [map_smul, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [wirtingerDel_def, hcomp]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars']
  rw [hdecomp (D (b α)), hdecomp (D (Complex.I • b α))]
  have hrhs : ∑ r : ι, b.repr (D (b α)) r * wirtingerDel b r f (Φ w) =
      (2 : ℂ)⁻¹ * (∑ r : ι, b.repr (D (b α)) r *
        (fderiv ℝ f (Φ w) (b r) - Complex.I * fderiv ℝ f (Φ w) (Complex.I • b r))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ by rw [wirtingerDel_def]; ring
  rw [hrhs]
  congr 1
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [hI_repr r, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  have hc : b.repr (D (b α)) r =
      ((b.repr (D (b α)) r).re : ℂ) + ((b.repr (D (b α)) r).im : ℂ) * Complex.I :=
    (Complex.re_add_im _).symm
  conv_rhs => rw [hc]
  simp only [zero_mul, one_mul, zero_sub, zero_add, Complex.ofReal_neg]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem wirtingerDelBar_comp_holo {ι : Type*} [Fintype ι] (b : Basis ι ℂ E) (β : ι)
    {Φ : E → E} {D : E →L[ℂ] E} {f : E → ℂ} {w : E}
    (hΦ : HasFDerivAt Φ D w) (hf : DifferentiableAt ℝ f (Φ w)) :
    wirtingerDelBar b β (f ∘ Φ) w =
      ∑ s : ι, star (b.repr (D (b β)) s) * wirtingerDelBar b s f (Φ w) := by
  have hsf : DifferentiableAt ℝ (fun y ↦ star (f y)) (Φ w) :=
    Complex.conjCLE.differentiableAt.comp (Φ w) hf
  have hcomp_s : DifferentiableAt ℝ (fun y ↦ star ((f ∘ Φ) y)) w :=
    Complex.conjCLE.differentiableAt.comp w (hf.comp w (hΦ.restrictScalars ℝ).differentiableAt)
  have h1 := star_wirtingerDel b β (f := fun y ↦ star ((f ∘ Φ) y)) hcomp_s
  have hss : (fun y ↦ star (star ((f ∘ Φ) y))) = f ∘ Φ := funext fun y ↦ star_star _
  rw [hss] at h1
  rw [← h1]
  change star (wirtingerDel b β ((fun y ↦ star (f y)) ∘ Φ) w) = _
  rw [wirtingerDel_comp_holo b β hΦ hsf, star_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [star_mul']
  have hs := star_wirtingerDel b s (f := fun y ↦ star (f y)) hsf
  have hss' : (fun y ↦ star (star (f y))) = f := funext fun y ↦ star_star _
  rw [hss'] at hs
  rw [hs, mul_comm]

theorem wirtingerDel_matrix_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℂ E) (γ : ι) {H : E → Matrix ι ι ℂ} {z : E}
    (hH : ∀ p q, DifferentiableAt ℝ (fun w ↦ H w p q) z)
    (hinv : ∀ p q, DifferentiableAt ℝ (fun w ↦ (H w)⁻¹ p q) z)
    (hdet : IsUnit (H z).det) (i j : ι) :
    wirtingerDel b γ (fun w ↦ (H w)⁻¹ i j) z =
      -∑ p : ι, ∑ q : ι, (H z)⁻¹ i p * wirtingerDel b γ (fun w ↦ H w p q) z * (H z)⁻¹ q j := by
  have hprod_eq (r : ι) : (fun w ↦ ∑ p : ι, (H w)⁻¹ i p * H w p r) =ᶠ[𝓝 z]
      fun _ ↦ (1 : Matrix ι ι ℂ) i r := by
    have hdet_cont : ContinuousAt (fun w ↦ (H w).det) z := by
      have hdet_fn : (fun w ↦ (H w).det) =
          fun w ↦ ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℂ) * ∏ a, H w (σ a) a := by
        funext w; rw [Matrix.det_apply]
        exact Finset.sum_congr rfl fun σ _ ↦ by rw [Units.smul_def, zsmul_eq_mul]
      rw [hdet_fn]
      have hprod_c (σ : Equiv.Perm ι) (s : Finset ι) :
          ContinuousAt (fun w ↦ ∏ a ∈ s, H w (σ a) a) z := by
        induction s using Finset.cons_induction with
        | empty => simpa using continuousAt_const
        | cons a t ha ih =>
          have hst : (fun w ↦ ∏ x ∈ Finset.cons a t ha, H w (σ x) x) =
              fun w ↦ H w (σ a) a * ∏ x ∈ t, H w (σ x) x := funext fun w ↦ Finset.prod_cons ha
          rw [hst]; exact (hH (σ a) a).continuousAt.mul ih
      have hsum_c (s : Finset (Equiv.Perm ι)) :
          ContinuousAt (fun w ↦ ∑ σ ∈ s, (Equiv.Perm.sign σ : ℂ) * ∏ a, H w (σ a) a) z := by
        induction s using Finset.cons_induction with
        | empty => simpa using continuousAt_const
        | cons a t ha ih =>
          have hst : (fun w ↦ ∑ σ ∈ Finset.cons a t ha,
              (Equiv.Perm.sign σ : ℂ) * ∏ c, H w (σ c) c) =
              fun w ↦ (Equiv.Perm.sign a : ℂ) * ∏ c, H w (a c) c +
                ∑ σ ∈ t, (Equiv.Perm.sign σ : ℂ) * ∏ c, H w (σ c) c :=
            funext fun w ↦ Finset.sum_cons ha
          rw [hst]; exact (continuousAt_const.mul (hprod_c a Finset.univ)).add ih
      exact hsum_c Finset.univ
    filter_upwards [hdet_cont.eventually_ne hdet.ne_zero] with w hw
    have hmul := Matrix.nonsing_inv_mul (H w) (isUnit_iff_ne_zero.2 hw)
    simpa [Matrix.mul_apply] using congrArg (fun M : Matrix ι ι ℂ ↦ M i r) hmul
  have hzero (r : ι) :
      ∑ p : ι, (wirtingerDel b γ (fun w ↦ (H w)⁻¹ i p) z * H z p r +
        (H z)⁻¹ i p * wirtingerDel b γ (fun w ↦ H w p r) z) = 0 := by
    have h1 := wirtingerDel_congr_of_eventuallyEq b γ (hprod_eq r)
    rw [wirtingerDel_const, wirtingerDel_sum b γ _ (fun p _ ↦ (hinv i p).fun_mul (hH p r))] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun p _ ↦ (wirtingerDel_mul b γ (hinv i p) (hH p r)).symm
  have hsum :
      ∑ r : ι, (∑ p : ι, (wirtingerDel b γ (fun w ↦ (H w)⁻¹ i p) z * H z p r +
        (H z)⁻¹ i p * wirtingerDel b γ (fun w ↦ H w p r) z)) * (H z)⁻¹ r j = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by rw [hzero r, zero_mul]
  have hsplit :
      ∑ r : ι, (∑ p : ι, (wirtingerDel b γ (fun w ↦ (H w)⁻¹ i p) z * H z p r +
        (H z)⁻¹ i p * wirtingerDel b γ (fun w ↦ H w p r) z)) * (H z)⁻¹ r j =
      wirtingerDel b γ (fun w ↦ (H w)⁻¹ i j) z +
        ∑ p : ι, ∑ q : ι, (H z)⁻¹ i p * wirtingerDel b γ (fun w ↦ H w p q) z * (H z)⁻¹ q j := by
    simp_rw [Finset.sum_add_distrib, add_mul, Finset.sum_add_distrib]
    congr 1
    · simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      calc ∑ p : ι, ∑ r : ι, wirtingerDel b γ (fun w ↦ (H w)⁻¹ i p) z * H z p r * (H z)⁻¹ r j
          = ∑ p : ι, wirtingerDel b γ (fun w ↦ (H w)⁻¹ i p) z *
              ∑ r : ι, H z p r * (H z)⁻¹ r j := by
            refine Finset.sum_congr rfl fun p _ ↦ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
        _ = ∑ p : ι, wirtingerDel b γ (fun w ↦ (H w)⁻¹ i p) z * (1 : Matrix ι ι ℂ) p j := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            have hmul := congrArg (fun M : Matrix ι ι ℂ ↦ M p j) (Matrix.mul_nonsing_inv (H z) hdet)
            rw [Matrix.mul_apply] at hmul
            rw [hmul]
        _ = wirtingerDel b γ (fun w ↦ (H w)⁻¹ i j) z := by
            simp [Matrix.one_apply]
    · simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
  rw [hsplit] at hsum
  exact eq_neg_of_add_eq_zero_left hsum

theorem wirtingerDelBar_matrix_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℂ E) (γ : ι) {H : E → Matrix ι ι ℂ} {z : E}
    (hH : ∀ p q, DifferentiableAt ℝ (fun w ↦ H w p q) z)
    (hinv : ∀ p q, DifferentiableAt ℝ (fun w ↦ (H w)⁻¹ p q) z)
    (hdet : IsUnit (H z).det) (i j : ι) :
    wirtingerDelBar b γ (fun w ↦ (H w)⁻¹ i j) z =
      -∑ p : ι, ∑ q : ι, (H z)⁻¹ i p * wirtingerDelBar b γ (fun w ↦ H w p q) z * (H z)⁻¹ q j := by
  let Hs : E → Matrix ι ι ℂ := fun w ↦ (H w).map star
  have hHs_inv (w : E) : (Hs w)⁻¹ = (H w)⁻¹.map star := by
    have hdet' : starRingEnd ℂ (H w).det = (Hs w).det := RingHom.map_det (starRingEnd ℂ) (H w)
    have hadj' : (H w).adjugate.map (starRingEnd ℂ) = (Hs w).adjugate :=
      RingHom.map_adjugate (starRingEnd ℂ) (H w)
    rw [Matrix.inv_def, Matrix.inv_def, ← hdet', ← hadj', ← map_ringInverse (starRingEnd ℂ)]
    ext p q
    simp [Matrix.map_apply]
  have hHs_diff (p q : ι) : DifferentiableAt ℝ (fun w ↦ Hs w p q) z :=
    Complex.conjCLE.differentiableAt.comp z (hH p q)
  have hHs_inv_diff (p q : ι) : DifferentiableAt ℝ (fun w ↦ (Hs w)⁻¹ p q) z := by
    have heq : (fun w ↦ (Hs w)⁻¹ p q) = fun w ↦ star ((H w)⁻¹ p q) := funext fun w ↦ by
      rw [hHs_inv w, Matrix.map_apply]
    rw [heq]; exact Complex.conjCLE.differentiableAt.comp z (hinv p q)
  have hHs_det : IsUnit (Hs z).det := by
    have h1 : (Hs z).det = star (H z).det := by
      simpa [Hs] using (RingHom.map_det (starRingEnd ℂ) (H z)).symm
    rw [h1]
    exact isUnit_iff_ne_zero.2 (star_ne_zero.2 hdet.ne_zero)
  have hdel := wirtingerDel_matrix_inv b γ hHs_diff hHs_inv_diff hHs_det i j
  have hlhs : wirtingerDel b γ (fun w ↦ (Hs w)⁻¹ i j) z =
      star (wirtingerDelBar b γ (fun w ↦ (H w)⁻¹ i j) z) := by
    have heq : (fun w ↦ (Hs w)⁻¹ i j) = fun w ↦ star ((H w)⁻¹ i j) := funext fun w ↦ by
      rw [hHs_inv w, Matrix.map_apply]
    rw [heq]
    exact (star_wirtingerDelBar b γ (hinv i j)).symm
  rw [hlhs] at hdel
  have hst := congrArg star hdel
  rw [star_star, star_neg, star_sum] at hst
  rw [hst]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [star_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [star_mul, star_mul, hHs_inv z, Matrix.map_apply, Matrix.map_apply, star_star, star_star]
  have hHp : star (wirtingerDel b γ (fun w ↦ Hs w p q) z) =
      wirtingerDelBar b γ (fun w ↦ H w p q) z := by
    have h2 := star_wirtingerDel b γ (f := fun w ↦ star (H w p q)) (hHs_diff p q)
    have hss : (fun w ↦ star (star (H w p q))) = fun w ↦ H w p q := funext fun w ↦ star_star _
    rw [hss] at h2
    exact h2
  rw [hHp]; ring

theorem wirtingerDelBar_wirtingerDel_log_det_re {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℂ E) (γ : ι) {H : E → Matrix ι ι ℂ} {z : E}
    (hH : ∀ p q, ContDiffAt ℝ 2 (fun w ↦ H w p q) z)
    (hinv : ∀ p q, ContDiffAt ℝ 1 (fun w ↦ (H w)⁻¹ p q) z)
    (hre : ∀ᶠ w in 𝓝 z, (H w).det.im = 0)
    (hpos : 0 < (H z).det.re) :
    wirtingerDelBar b γ (wirtingerDel b γ (fun w ↦ (Real.log (H w).det.re : ℂ))) z =
      (∑ α : ι, ∑ β : ι, (H z)⁻¹ β α *
          wirtingerDelBar b γ (wirtingerDel b γ (fun w ↦ H w α β)) z) -
        ∑ α : ι, ∑ β : ι, ∑ p : ι, ∑ q : ι,
          (H z)⁻¹ β p * wirtingerDelBar b γ (fun w ↦ H w p q) z *
            (H z)⁻¹ q α * wirtingerDel b γ (fun w ↦ H w α β) z := by
  have hdet_ne : (H z).det ≠ 0 := fun h0 ↦ by rw [h0] at hpos; simp at hpos
  have hdet_u : IsUnit (H z).det := isUnit_iff_ne_zero.2 hdet_ne
  have hdet_cont : ContinuousAt (fun w ↦ (H w).det.re) z := by
    have hdet_fn : (fun w ↦ (H w).det) =
        fun w ↦ ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℂ) * ∏ a, H w (σ a) a := by
      funext w; rw [Matrix.det_apply]
      exact Finset.sum_congr rfl fun σ _ ↦ by rw [Units.smul_def, zsmul_eq_mul]
    have hcd : ContDiffAt ℝ 2 (fun w ↦ (H w).det) z := by
      rw [hdet_fn]
      have hprod (σ : Equiv.Perm ι) (s : Finset ι) :
          ContDiffAt ℝ 2 (fun w ↦ ∏ a ∈ s, H w (σ a) a) z := by
        induction s using Finset.cons_induction with
        | empty => simpa using contDiffAt_const
        | cons a t ha ih =>
          have hst : (fun w ↦ ∏ x ∈ Finset.cons a t ha, H w (σ x) x) =
              fun w ↦ H w (σ a) a * ∏ x ∈ t, H w (σ x) x := funext fun w ↦ Finset.prod_cons ha
          rw [hst]; exact (hH (σ a) a).mul ih
      exact ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul (hprod σ Finset.univ)
    exact (Complex.reCLM.contDiff.contDiffAt.comp z hcd).continuousAt
  have hH_ev : ∀ᶠ w in 𝓝 z, ∀ p q, DifferentiableAt ℝ (fun y ↦ H y p q) w := by
    have hall : ∀ p q : ι, ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ (fun y ↦ H y p q) w := fun p q ↦ by
      filter_upwards [(hH p q).eventually (by simp : (2 : WithTop ℕ∞) ≠ ∞)] with w hw
      exact hw.differentiableAt (by simp)
    exact Filter.eventually_all.2 fun p ↦ Filter.eventually_all.2 fun q ↦ hall p q
  have hev : wirtingerDel b γ (fun w ↦ (Real.log (H w).det.re : ℂ)) =ᶠ[𝓝 z]
      fun w ↦ ∑ α : ι, ∑ β : ι, (H w)⁻¹ β α * wirtingerDel b γ (fun y ↦ H y α β) w := by
    filter_upwards [hH_ev, hre.eventually_nhds, hdet_cont.eventually (Ioi_mem_nhds hpos)]
      with w hw hrew hposw
    exact wirtingerDel_log_det_re b γ hw hrew hposw
  rw [wirtingerDelBar_congr_of_eventuallyEq b γ hev]
  have hd_inv (p q : ι) : DifferentiableAt ℝ (fun w ↦ (H w)⁻¹ p q) z :=
    (hinv p q).differentiableAt one_ne_zero
  have hd_del (p q : ι) : DifferentiableAt ℝ (wirtingerDel b γ (fun y ↦ H y p q)) z :=
    (contDiffAt_wirtingerDel b γ (n := 1) (by norm_num) (hH p q)).differentiableAt one_ne_zero
  rw [wirtingerDelBar_sum b γ _ fun α _ ↦
    DifferentiableAt.fun_sum fun β _ ↦ (hd_inv β α).fun_mul (hd_del α β)]
  have hterm (α : ι) :
      wirtingerDelBar b γ
        (fun w ↦ ∑ β : ι, (H w)⁻¹ β α * wirtingerDel b γ (fun y ↦ H y α β) w) z =
      (∑ β : ι, (H z)⁻¹ β α * wirtingerDelBar b γ (wirtingerDel b γ (fun y ↦ H y α β)) z) -
        ∑ β : ι, ∑ p : ι, ∑ q : ι,
          (H z)⁻¹ β p * wirtingerDelBar b γ (fun w ↦ H w p q) z *
            (H z)⁻¹ q α * wirtingerDel b γ (fun y ↦ H y α β) z := by
    rw [wirtingerDelBar_sum b γ _ fun β _ ↦ (hd_inv β α).fun_mul (hd_del α β),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [wirtingerDelBar_mul b γ (hd_inv β α) (hd_del α β),
      wirtingerDelBar_matrix_inv b γ (fun p q ↦ (hH p q).differentiableAt (by simp))
        hd_inv hdet_u β α, neg_mul, Finset.sum_mul]
    have hinner : ∑ p : ι, (∑ q : ι, (H z)⁻¹ β p * wirtingerDelBar b γ (fun w ↦ H w p q) z *
          (H z)⁻¹ q α) * wirtingerDel b γ (fun y ↦ H y α β) z =
        ∑ p : ι, ∑ q : ι, (H z)⁻¹ β p * wirtingerDelBar b γ (fun w ↦ H w p q) z *
          (H z)⁻¹ q α * wirtingerDel b γ (fun y ↦ H y α β) z :=
      Finset.sum_congr rfl fun p _ ↦ Finset.sum_mul _ _ _
    rw [hinner]; ring
  simp_rw [hterm, Finset.sum_sub_distrib]

theorem norm_wirtingerDel_le {ι : Type*} (b : Basis ι ℂ E) (γ : ι)
    {f : E → ℂ} {z : E} :
    ‖wirtingerDel b γ f z‖ ≤ ‖fderiv ℝ f z‖ * ‖b γ‖ := by
  rw [wirtingerDel_def, norm_mul]
  have hhalf : ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ := by simp
  rw [hhalf]
  have h1 : ‖fderiv ℝ f z (b γ)‖ ≤ ‖fderiv ℝ f z‖ * ‖b γ‖ :=
    (fderiv ℝ f z).le_opNorm (b γ)
  have h2 : ‖Complex.I * fderiv ℝ f z (Complex.I • b γ)‖ ≤ ‖fderiv ℝ f z‖ * ‖b γ‖ := by
    rw [norm_mul, Complex.norm_I, one_mul]
    calc ‖fderiv ℝ f z (Complex.I • b γ)‖ ≤ ‖fderiv ℝ f z‖ * ‖Complex.I • b γ‖ :=
          (fderiv ℝ f z).le_opNorm _
      _ = ‖fderiv ℝ f z‖ * ‖b γ‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  calc (2 : ℝ)⁻¹ * ‖fderiv ℝ f z (b γ) - Complex.I * fderiv ℝ f z (Complex.I • b γ)‖
      ≤ (2 : ℝ)⁻¹ * (‖fderiv ℝ f z (b γ)‖ + ‖Complex.I * fderiv ℝ f z (Complex.I • b γ)‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
    _ ≤ (2 : ℝ)⁻¹ * (‖fderiv ℝ f z‖ * ‖b γ‖ + ‖fderiv ℝ f z‖ * ‖b γ‖) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
    _ = ‖fderiv ℝ f z‖ * ‖b γ‖ := by ring

theorem norm_wirtingerDelBar_wirtingerDel_le {ι : Type*} (b : Basis ι ℂ E) (k : ι)
    {f : E → ℂ} {z : E} (hf : ContDiffAt ℝ 2 f z) :
    ‖wirtingerDelBar b k (wirtingerDel b k f) z‖ ≤
      ‖fderiv ℝ (fderiv ℝ f) z‖ * ‖b k‖ ^ 2 := by
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h1 : HasFDerivAt (fun w ↦ fderiv ℝ f w (b k))
      ((ContinuousLinearMap.apply ℝ ℂ (b k)).comp (fderiv ℝ (fderiv ℝ f) z)) z :=
    (ContinuousLinearMap.apply ℝ ℂ (b k)).hasFDerivAt.comp z hfd_diff.hasFDerivAt
  have h2 : HasFDerivAt (fun w ↦ fderiv ℝ f w (Complex.I • b k))
      ((ContinuousLinearMap.apply ℝ ℂ (Complex.I • b k)).comp (fderiv ℝ (fderiv ℝ f) z)) z :=
    (ContinuousLinearMap.apply ℝ ℂ (Complex.I • b k)).hasFDerivAt.comp z hfd_diff.hasFDerivAt
  have h3 : HasFDerivAt (wirtingerDel b k f)
      ((2 : ℂ)⁻¹ • (((ContinuousLinearMap.apply ℝ ℂ (b k)).comp (fderiv ℝ (fderiv ℝ f) z)) -
        Complex.I • ((ContinuousLinearMap.apply ℝ ℂ (Complex.I • b k)).comp
          (fderiv ℝ (fderiv ℝ f) z)))) z := by
    have heq : wirtingerDel b k f = fun w ↦
        (2 : ℂ)⁻¹ • (fderiv ℝ f w (b k) - Complex.I • fderiv ℝ f w (Complex.I • b k)) :=
      funext fun w ↦ by simp [wirtingerDel_def]
    rw [heq]
    exact (h1.sub (h2.const_smul Complex.I)).const_smul (2 : ℂ)⁻¹
  have hfd_del (v : E) :
      ‖fderiv ℝ (wirtingerDel b k f) z v‖ ≤ ‖fderiv ℝ (fderiv ℝ f) z‖ * ‖v‖ * ‖b k‖ := by
    rw [h3.fderiv]
    simp only [smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, smul_eq_mul]
    rw [norm_mul]
    have hhalf : ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ := by simp
    rw [hhalf]
    have ha : ‖fderiv ℝ (fderiv ℝ f) z v (b k)‖ ≤ ‖fderiv ℝ (fderiv ℝ f) z‖ * ‖v‖ * ‖b k‖ :=
      ((fderiv ℝ (fderiv ℝ f) z v).le_opNorm (b k)).trans
        (mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ f) z).le_opNorm v) (norm_nonneg _))
    have hb : ‖Complex.I * fderiv ℝ (fderiv ℝ f) z v (Complex.I • b k)‖ ≤
        ‖fderiv ℝ (fderiv ℝ f) z‖ * ‖v‖ * ‖b k‖ := by
      rw [norm_mul, Complex.norm_I, one_mul]
      calc ‖fderiv ℝ (fderiv ℝ f) z v (Complex.I • b k)‖
          ≤ ‖fderiv ℝ (fderiv ℝ f) z v‖ * ‖Complex.I • b k‖ :=
            (fderiv ℝ (fderiv ℝ f) z v).le_opNorm _
        _ = ‖fderiv ℝ (fderiv ℝ f) z v‖ * ‖b k‖ := by rw [norm_smul, Complex.norm_I, one_mul]
        _ ≤ ‖fderiv ℝ (fderiv ℝ f) z‖ * ‖v‖ * ‖b k‖ :=
            mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ f) z).le_opNorm v) (norm_nonneg _)
    calc (2 : ℝ)⁻¹ * ‖fderiv ℝ (fderiv ℝ f) z v (b k) -
            Complex.I * fderiv ℝ (fderiv ℝ f) z v (Complex.I • b k)‖
        ≤ (2 : ℝ)⁻¹ * (‖fderiv ℝ (fderiv ℝ f) z v (b k)‖ +
            ‖Complex.I * fderiv ℝ (fderiv ℝ f) z v (Complex.I • b k)‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
      _ ≤ (2 : ℝ)⁻¹ * (‖fderiv ℝ (fderiv ℝ f) z‖ * ‖v‖ * ‖b k‖ +
            ‖fderiv ℝ (fderiv ℝ f) z‖ * ‖v‖ * ‖b k‖) :=
          mul_le_mul_of_nonneg_left (add_le_add ha hb) (by positivity)
      _ = ‖fderiv ℝ (fderiv ℝ f) z‖ * ‖v‖ * ‖b k‖ := by ring
  rw [wirtingerDelBar_def, norm_mul]
  have hhalf : ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ := by simp
  rw [hhalf]
  have hA := hfd_del (b k)
  have hB : ‖Complex.I * fderiv ℝ (wirtingerDel b k f) z (Complex.I • b k)‖ ≤
      ‖fderiv ℝ (fderiv ℝ f) z‖ * ‖b k‖ * ‖b k‖ := by
    rw [norm_mul, Complex.norm_I, one_mul]
    simpa [norm_smul, Complex.norm_I] using hfd_del (Complex.I • b k)
  calc (2 : ℝ)⁻¹ * ‖fderiv ℝ (wirtingerDel b k f) z (b k) +
          Complex.I * fderiv ℝ (wirtingerDel b k f) z (Complex.I • b k)‖
      ≤ (2 : ℝ)⁻¹ * (‖fderiv ℝ (wirtingerDel b k f) z (b k)‖ +
          ‖Complex.I * fderiv ℝ (wirtingerDel b k f) z (Complex.I • b k)‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ ≤ (2 : ℝ)⁻¹ * (‖fderiv ℝ (fderiv ℝ f) z‖ * ‖b k‖ * ‖b k‖ +
          ‖fderiv ℝ (fderiv ℝ f) z‖ * ‖b k‖ * ‖b k‖) :=
        mul_le_mul_of_nonneg_left (add_le_add hA hB) (by positivity)
    _ = ‖fderiv ℝ (fderiv ℝ f) z‖ * ‖b k‖ ^ 2 := by ring

end WirtingerCalculus

section KahlerSymmetry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- **Kähler symmetry in holomorphic coordinates**: for any Kähler form `σ` and complex basis `b`,
`∂_γ H_{σ, α β}(z) = ∂_α H_{σ, γ β}(z)`, proved directly from `dσ = 0` and `J`-invariance. -/
theorem wirtingerDel_chartHerm_symm [FiniteDimensional ℂ E] {ι : Type*} (b : Basis ι ℂ E)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (x₀ : M) {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target) (γ α β : ι) :
    wirtingerDel b γ (fun w ↦ chartHerm b σ x₀ w α β) z =
      wirtingerDel b α (fun w ↦ chartHerm b σ x₀ w γ β) z := by
  have : IsManifold 𝓘(ℝ, E) (∞ + 1) M := by
    simpa using (inferInstance : IsManifold 𝓘(ℝ, E) ∞ M)
  let η : E → E [⋀^Fin 2]→L[ℝ] ℝ := RoughForm.inChartAt (I := 𝓘(ℝ, E)) σ.1 x₀
  have hz_int : z ∈ interior (extChartAt 𝓘(ℝ, E) x₀).target := by
    rwa [(isOpen_extChartAt_target x₀).interior_eq]
  have hη_cd : ContDiffOn ℝ ∞ η (interior (extChartAt 𝓘(ℝ, E) x₀).target) :=
    σ.isSmoothForm.contDiffOn_inChartAt_interior_target x₀
  have hη_diff : DifferentiableAt ℝ η z :=
    ((hη_cd z hz_int).contDiffAt (isOpen_interior.mem_nhds hz_int)).differentiableAt (by simp)
  have hclosed : extDeriv η z = 0 := hσ.isClosed.extDeriv_inChartAt_eq_zero x₀ hz_int
  have hJac (u v w : E) :
      fderiv ℝ (fun y ↦ η y ![v, w]) z u - fderiv ℝ (fun y ↦ η y ![u, w]) z v +
        fderiv ℝ (fun y ↦ η y ![u, v]) z w = 0 := by
    have h0 := congrArg (fun A : E [⋀^Fin 3]→L[ℝ] ℝ ↦ A ![u, v, w]) hclosed
    change extDeriv η z ![u, v, w] = (0 : ℝ) at h0
    rw [extDeriv_apply hη_diff ![u, v, w]] at h0
    change ∑ i : Fin 3, (-1 : ℤ) ^ i.val • fderiv ℝ (fun y ↦ η y (i.removeNth ![u, v, w])) z
      (![u, v, w] i) = 0 at h0
    simp only [Fin.sum_univ_three, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one,
      neg_smul, Fin.val_two, Even.neg_pow (by decide : Even 2), one_pow] at h0
    have hr0 : (0 : Fin 3).removeNth ![u, v, w] = ![v, w] := by ext i; fin_cases i <;> rfl
    have hr1 : (1 : Fin 3).removeNth ![u, v, w] = ![u, w] := by ext i; fin_cases i <;> rfl
    have hr2 : (2 : Fin 3).removeNth ![u, v, w] = ![u, v] := by ext i; fin_cases i <;> rfl
    simp only [hr0, hr1, hr2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at h0
    linarith
  have hinv_ev (u v : E) : (fun y ↦ η y ![Complex.I • u, Complex.I • v]) =ᶠ[𝓝 z]
      fun y ↦ η y ![u, v] := by
    filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds hz] with y hy
    exact inChartAt_invariant hσ.invariant x₀ hy u v
  have hinv_fd (u v d : E) :
      fderiv ℝ (fun y ↦ η y ![Complex.I • u, Complex.I • v]) z d =
        fderiv ℝ (fun y ↦ η y ![u, v]) z d :=
    congrArg (fun L : E →L[ℝ] ℝ ↦ L d) (hinv_ev u v).fderiv_eq
  have hinv_neg_fd (u v d : E) :
      fderiv ℝ (fun y ↦ η y ![Complex.I • u, v]) z d =
        -fderiv ℝ (fun y ↦ η y ![u, Complex.I • v]) z d := by
    have hev : (fun y ↦ η y ![Complex.I • u, v]) =ᶠ[𝓝 z] fun y ↦ -(η y ![u, Complex.I • v]) := by
      filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds hz] with y hy
      have h1 := inChartAt_invariant hσ.invariant x₀ hy (Complex.I • u) v
      rw [smul_smul, Complex.I_mul_I, neg_one_smul] at h1
      have h2 : η y ![-u, Complex.I • v] = -(η y ![u, Complex.I • v]) := by
        have hm := (η y).map_update_smul ![u, Complex.I • v] 0 (-1 : ℝ) u
        have hu0 : Function.update ![u, Complex.I • v] 0 ((-1 : ℝ) • u) = ![-u, Complex.I • v] := by
          ext i; fin_cases i <;> simp
        have hu1 : Function.update ![u, Complex.I • v] 0 u = ![u, Complex.I • v] := by
          ext i; fin_cases i <;> rfl
        rw [hu0, hu1] at hm; simpa using hm
      rw [← h1, h2]
    rw [hev.fderiv_eq]
    have hneg : fderiv ℝ (fun y ↦ -(η y ![u, Complex.I • v])) z =
        -(fderiv ℝ (fun y ↦ η y ![u, Complex.I • v]) z) :=
      fderiv_neg (f := fun y ↦ η y ![u, Complex.I • v])
    rw [hneg, neg_apply]
  have heval_diff (u v : E) : DifferentiableAt ℝ (fun y ↦ η y ![u, v]) z := by
    let ev : (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
      LinearMap.mkContinuous ⟨⟨fun A ↦ A ![u, v], fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
        (‖u‖ * ‖v‖) fun A ↦ by
          have hle := A.le_opNorm ![u, v]
          have hprod : ∏ i : Fin 2, ‖(![u, v] : Fin 2 → E) i‖ = ‖u‖ * ‖v‖ := by
            simp [Fin.prod_univ_two]
          rw [hprod] at hle
          exact hle.trans (le_of_eq (by ring))
    exact ev.differentiableAt.comp z hη_diff
  have hch_fd (p q : ι) (d : E) :
      fderiv ℝ (fun w ↦ chartHerm b σ x₀ w p q) z d =
        (fderiv ℝ (fun y ↦ η y ![b p, Complex.I • b q]) z d : ℂ) -
          Complex.I * (fderiv ℝ (fun y ↦ η y ![b p, b q]) z d : ℂ) := by
    have hfun : (fun w ↦ chartHerm b σ x₀ w p q) =
        (fun w ↦ (η w ![b p, Complex.I • b q] : ℂ)) -
          (fun w ↦ Complex.I * (η w ![b p, b q] : ℂ)) :=
      funext fun w ↦ by rw [chartHerm_apply]; rfl
    rw [hfun]
    have hA : HasFDerivAt (fun w ↦ (η w ![b p, Complex.I • b q] : ℂ))
        (Complex.ofRealCLM.comp (fderiv ℝ (fun y ↦ η y ![b p, Complex.I • b q]) z)) z :=
      Complex.ofRealCLM.hasFDerivAt.comp z (heval_diff (b p) (Complex.I • b q)).hasFDerivAt
    have hB : HasFDerivAt (fun w ↦ Complex.I * (η w ![b p, b q] : ℂ))
        (Complex.I • (Complex.ofRealCLM.comp (fderiv ℝ (fun y ↦ η y ![b p, b q]) z))) z :=
      (Complex.ofRealCLM.hasFDerivAt.comp z (heval_diff (b p) (b q)).hasFDerivAt).const_smul
        Complex.I
    rw [(hA.sub hB).fderiv]
    simp [Complex.ofRealCLM_apply]
  have h1 := hJac (b γ) (b α) (Complex.I • b β)
  have h2 := hJac (Complex.I • b γ) (Complex.I • b α) (Complex.I • b β)
  rw [hinv_fd (b α) (b β), hinv_fd (b γ) (b β), hinv_fd (b γ) (b α)] at h2
  have h3 := hJac (b γ) (b α) (b β)
  have h4 := hJac (Complex.I • b γ) (Complex.I • b α) (b β)
  rw [hinv_neg_fd (b α) (b β), hinv_neg_fd (b γ) (b β), hinv_fd (b γ) (b α)] at h4
  rw [wirtingerDel_def, wirtingerDel_def, hch_fd α β (b γ), hch_fd α β (Complex.I • b γ),
    hch_fd γ β (b α), hch_fd γ β (Complex.I • b α)]
  congr 1
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, sub_zero, zero_sub, zero_add, sub_neg_eq_add]
    linarith
  · simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, sub_zero, zero_sub, zero_add]
    linarith

theorem wirtingerDelBar_chartHerm_symm [FiniteDimensional ℂ E] {ι : Type*} (b : Basis ι ℂ E)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (x₀ : M) {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target) (γ α β : ι) :
    wirtingerDelBar b γ (fun w ↦ chartHerm b σ x₀ w α β) z =
      wirtingerDelBar b β (fun w ↦ chartHerm b σ x₀ w α γ) z := by
  have hdiff (p q : ι) : DifferentiableAt ℝ (fun w ↦ chartHerm b σ x₀ w p q) z :=
    ((contDiffOn_chartHerm_entry b σ x₀ p q z hz).contDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hz)).differentiableAt (by simp)
  have hherm (p q : ι) : (fun w ↦ chartHerm b σ x₀ w p q) =ᶠ[𝓝 z]
      fun w ↦ star (chartHerm b σ x₀ w q p) := by
    filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds hz] with w hw
    have h := congrArg (fun A : Matrix ι ι ℂ ↦ A p q) (chartHerm_isHermitian b hσ.invariant x₀ hw)
    simpa [Matrix.conjTranspose_apply] using h.symm
  rw [wirtingerDelBar_congr_of_eventuallyEq b γ (hherm α β),
    wirtingerDelBar_congr_of_eventuallyEq b β (hherm α γ),
    ← star_wirtingerDel b γ (hdiff β α), ← star_wirtingerDel b β (hdiff γ α),
    wirtingerDel_chartHerm_symm b hσ x₀ hz γ β α]

/-- Complex linear equivalence of `E` whose matrix in basis `b` is an invertible matrix `P`. -/
noncomputable def basisChangeEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℂ E)
    {P : Matrix ι ι ℂ} (hP : IsUnit P) : E ≃ₗ[ℂ] E :=
  have hP_det : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  LinearEquiv.ofLinearMap (Matrix.toLin b b P) (Matrix.toLin b b P⁻¹)
    (by rw [← Matrix.toLin_mul, Matrix.mul_nonsing_inv P hP_det, Matrix.toLin_one])
    (by rw [← Matrix.toLin_mul, Matrix.nonsing_inv_mul P hP_det, Matrix.toLin_one])

theorem basisChangeEquiv_apply_basis {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℂ E)
    {P : Matrix ι ι ℂ} (hP : IsUnit P) (i : ι) :
    basisChangeEquiv b hP (b i) = ∑ r : ι, P r i • b r := by
  change Matrix.toLin b b P (b i) = ∑ r : ι, P r i • b r
  rw [Matrix.toLin_self]

/-- Basis-change formula for `chartHerm` at any point `z` in the chart target. -/
theorem chartHerm_map_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    [FiniteDimensional ℂ E] (b : Basis ι ℂ E) {P : Matrix ι ι ℂ} (hP : IsUnit P)
    {η : SmoothTwoForm 𝓘(ℝ, E) M}
    (hinv : η.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (x₀ : M) {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target) :
    chartHerm (b.map (basisChangeEquiv b hP)) η x₀ z =
      Pᵀ * chartHerm b η x₀ z * P.map star := by
  let A : E ≃ₗ[ℂ] E := basisChangeEquiv b hP
  let b' := b.map A
  let ω₂ : E [⋀^Fin 2]→L[ℝ] ℝ := RoughForm.inChartAt (I := 𝓘(ℝ, E)) η.1 x₀ z
  have hA_mat : LinearMap.toMatrix b b A.toLinearMap = P := by
    change LinearMap.toMatrix b b (Matrix.toLin b b P) = P
    exact LinearMap.toMatrix_toLin b b P
  have hcomp : hermMatrixOfForm b' ω₂ =
      hermMatrixOfForm b (ω₂.compContinuousLinearMap
        (A.toLinearMap.toContinuousLinearMap.restrictScalars ℝ)) := by
    have hv (u w : E) : (⇑A.toLinearMap ∘ ![u, w]) = ![A u, A w] := by ext k; fin_cases k <;> rfl
    ext i j
    simp only [hermMatrixOfForm_apply, b', Basis.map_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousLinearMap.coe_restrictScalars', LinearMap.coe_toContinuousLinearMap',
      hv, map_smul]
  have h := hermMatrixOfForm_compCLM b (inChartAt_invariant hinv x₀ hz)
    A.toLinearMap.toContinuousLinearMap
  rw [chartHerm_def, chartHerm_def]
  change hermMatrixOfForm b' ω₂ = Pᵀ * hermMatrixOfForm b ω₂ * P.map star
  rw [hcomp, h]
  change (LinearMap.toMatrix b b A.toLinearMap)ᵀ *
      hermMatrixOfForm b ω₂ * (LinearMap.toMatrix b b A.toLinearMap).map star =
    Pᵀ * hermMatrixOfForm b ω₂ * P.map star
  rw [hA_mat]

end KahlerSymmetry

end TauCeti.SmoothTwoForm.IsKahler
