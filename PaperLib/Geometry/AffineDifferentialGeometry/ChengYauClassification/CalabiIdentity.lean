module

public import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.CalabiInvariant

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Calabi's Elliptic Differential Inequality at Normalized Hessian Points

This file establishes Calabi's second-derivative identity and elliptic lower bound for
`∑_a ∂_a² (calabiS u) x` at any point `x` where `hessMat (stdBasis n) u x = 1` and
`log det (D² u) = f` near `x`.

## Main declarations

- `TauCeti.dirDeriv_dirDeriv_mul`: second directional product rule.
- `TauCeti.dirDeriv_dirDeriv_calabiS_at_id`: exact identity for `∑_a ∂_a² (calabiS u) x` when
  `hessMat (stdBasis n) u x = 1`.
- `TauCeti.calabi_laplacian_lower_bound_at_id`: coercive lower bound
  `(1 / (4 n)) S² - (2 K₀ + 1) S - 9 n² F₂² - n³ F₃² ≤ ∑_a ∂_a² (calabiS u) x`.
-/

@[expose] public section

noncomputable section

open Filter Function Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace Matrix NNReal Real

namespace TauCeti

open PaperLib.ChengYauClassification

section CalabiLaplacian

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Second directional derivative product rule. -/
lemma dirDeriv_dirDeriv_mul {v : E} {f g : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    dirDeriv v (dirDeriv v (fun y ↦ f y * g y)) x =
      dirDeriv v (dirDeriv v f) x * g x +
        2 * dirDeriv v f x * dirDeriv v g x +
        f x * dirDeriv v (dirDeriv v g) x := by
  have hev : dirDeriv v (fun y ↦ f y * g y) =ᶠ[𝓝 x]
      fun y ↦ dirDeriv v f y * g y + f y * dirDeriv v g y := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hfy hgy
    exact dirDeriv_mul (hfy.differentiableAt (by norm_num)) (hgy.differentiableAt (by norm_num))
  rw [dirDeriv_congr_of_eventuallyEq hev]
  have hdf : DifferentiableAt ℝ f x := hf.differentiableAt (by norm_num)
  have hdg : DifferentiableAt ℝ g x := hg.differentiableAt (by norm_num)
  have hd_df : DifferentiableAt ℝ (dirDeriv v f) x :=
    (contDiffAt_dirDeriv (r := 1) (hf.of_le (by norm_num))).differentiableAt one_ne_zero
  have hd_dg : DifferentiableAt ℝ (dirDeriv v g) x :=
    (contDiffAt_dirDeriv (r := 1) (hg.of_le (by norm_num))).differentiableAt one_ne_zero
  rw [dirDeriv_add (hd_df.fun_mul hdg) (hdf.fun_mul hd_dg),
    dirDeriv_mul hd_df hdg, dirDeriv_mul hdf hd_dg]
  ring

private lemma dirDeriv_dirDeriv_sum {ι : Type*} (s : Finset ι) {v : E} {F : ι → E → ℝ} {x : E}
    (hF : ∀ i ∈ s, ContDiffAt ℝ 2 (F i) x) :
    dirDeriv v (dirDeriv v (fun y ↦ ∑ i ∈ s, F i y)) x =
      ∑ i ∈ s, dirDeriv v (dirDeriv v (F i)) x := by
  have hev : dirDeriv v (fun y ↦ ∑ i ∈ s, F i y) =ᶠ[𝓝 x]
      fun y ↦ ∑ i ∈ s, dirDeriv v (F i) y := by
    have hall : ∀ᶠ y in 𝓝 x, ∀ i ∈ s, ContDiffAt ℝ 2 (F i) y :=
      (Filter.eventually_all_finset s).mpr fun i hi ↦ (hF i hi).eventually (by simp)
    filter_upwards [hall] with y hy
    exact dirDeriv_sum s (F := F) fun i hi ↦ (hy i hi).differentiableAt (by norm_num)
  rw [dirDeriv_congr_of_eventuallyEq hev]
  exact dirDeriv_sum s (F := fun i y ↦ dirDeriv v (F i) y) fun i hi ↦
    (contDiffAt_dirDeriv (r := 1) ((hF i hi).of_le (by norm_num))).differentiableAt one_ne_zero

private lemma dirDeriv_dirDeriv_hessMat_inv_at_id {u f : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 4 u x) (hid : hessMat (stdBasis n) u x = 1)
    (hpde : (fun y ↦ Real.log (fderiv ℝ (∇ u) y).det) =ᶠ[𝓝 x] f) (i p : Fin n) :
    ∑ a : Fin n,
      dirDeriv (stdBasis n a) (dirDeriv (stdBasis n a)
        (fun y ↦ (hessMat (stdBasis n) u y)⁻¹ i p)) x =
      -dirDeriv (stdBasis n i) (dirDeriv (stdBasis n p) f) x +
        ∑ a : Fin n, ∑ s : Fin n,
          dirDeriv (stdBasis n i) (dirDeriv (stdBasis n s) (dirDeriv (stdBasis n a) u)) x *
          dirDeriv (stdBasis n p) (dirDeriv (stdBasis n s) (dirDeriv (stdBasis n a) u)) x := by
  set b := stdBasis n
  have hu3 : ContDiffAt ℝ 3 u x := hu.of_le (by norm_num)
  have hu12 : ContDiffAt ℝ ((1 : ℕ∞ω) + 2) u x := hu3.of_le (by norm_num)
  have hdet_pos : 0 < (fderiv ℝ (∇ u) x).det := by
    rw [← hessMat_det_eq b (hu.of_le (by norm_num)), hid, Matrix.det_one]; exact one_pos
  have hinv_id : (hessMat b u x)⁻¹ = 1 := by
    rw [hid]; exact Matrix.inv_eq_right_inv (by simp)
  have hdet_eq : (fun y ↦ (fderiv ℝ (∇ u) y).det) =ᶠ[𝓝 x] (fun y ↦ (hessMat b u y).det) :=
    (hu.eventually (by simp)).mono fun y hy ↦ (hessMat_det_eq b (hy.of_le (by norm_num))).symm
  have hdet_ev : ∀ᶠ y in 𝓝 x, (fderiv ℝ (∇ u) y).det ≠ 0 :=
    (((contDiffAt_hessMat_det b hu12).continuousAt).congr hdet_eq.symm).eventually_ne hdet_pos.ne'
  have hdiff_inv : ∀ c d : Fin n, DifferentiableAt ℝ (fun y ↦ (hessMat b u y)⁻¹ c d) x :=
    fun c d ↦ (contDiffAt_hessMat_inv_entry b hu12 hdet_pos.ne' c d).differentiableAt one_ne_zero
  have hdiff_u3 : ∀ (a c d : Fin n),
      DifferentiableAt ℝ (fun y ↦ dirDeriv (b a) (dirDeriv (b c) (dirDeriv (b d) u)) y) x :=
    fun a c d ↦ (contDiffAt_dirDeriv (r := 1) (contDiffAt_dirDeriv (r := 2)
      (contDiffAt_dirDeriv (r := 3) (hu.of_le (by norm_num))))).differentiableAt one_ne_zero
  have hd_inv : ∀ (a c d : Fin n),
      dirDeriv (b a) (fun y ↦ (hessMat b u y)⁻¹ c d) x =
        -dirDeriv (b a) (dirDeriv (b c) (dirDeriv (b d) u)) x := fun a c d ↦ by
    rw [dirDeriv_hessMat_inv_entry b hu3 hdet_pos.ne' (b a) c d, hinv_id]
    simp [Matrix.one_apply, eq_comm]
  have hsym3 : ∀ (a c d : Fin n),
      dirDeriv (b a) (dirDeriv (b c) (dirDeriv (b d) u)) x =
      dirDeriv (b c) (dirDeriv (b d) (dirDeriv (b a) u)) x := fun a c d ↦ by
    have h1 := dirDeriv_comm (v := b a) (w := b c) (f := dirDeriv (b d) u)
      (contDiffAt_dirDeriv (r := 2) (hu3.of_le (by norm_num)))
    have hev : (fun y ↦ dirDeriv (b a) (dirDeriv (b d) u) y) =ᶠ[𝓝 x]
        (fun y ↦ dirDeriv (b d) (dirDeriv (b a) u) y) :=
      (hu.eventually (by simp)).mono fun y hy ↦ dirDeriv_comm (hy.of_le (by norm_num))
    exact h1.trans (dirDeriv_congr_of_eventuallyEq hev)
  have hterm : ∀ a : Fin n,
      dirDeriv (b a) (dirDeriv (b a) (fun y ↦ (hessMat b u y)⁻¹ i p)) x =
        -dirDeriv (b a) (dirDeriv (b a) (dirDeriv (b i) (dirDeriv (b p) u))) x +
          2 * ∑ s : Fin n,
            dirDeriv (b i) (dirDeriv (b s) (dirDeriv (b a) u)) x *
            dirDeriv (b p) (dirDeriv (b s) (dirDeriv (b a) u)) x := by
    intro a
    have hev : dirDeriv (b a) (fun y ↦ (hessMat b u y)⁻¹ i p) =ᶠ[𝓝 x]
        fun y ↦ -∑ s : Fin n, ∑ t : Fin n,
          (hessMat b u y)⁻¹ i s * dirDeriv (b a) (dirDeriv (b s) (dirDeriv (b t) u)) y *
            (hessMat b u y)⁻¹ t p := by
      filter_upwards [hu.eventually (by simp), hdet_ev] with y hy hdy
      exact dirDeriv_hessMat_inv_entry b (hy.of_le (by norm_num)) hdy (b a) i p
    rw [dirDeriv_congr_of_eventuallyEq hev, dirDeriv_neg]
    rw [dirDeriv_sum Finset.univ
      (F := fun s y ↦ ∑ t : Fin n,
        (hessMat b u y)⁻¹ i s * dirDeriv (b a) (dirDeriv (b s) (dirDeriv (b t) u)) y *
          (hessMat b u y)⁻¹ t p)
      fun s _ ↦ DifferentiableAt.fun_sum (u := Finset.univ)
        (A := fun t y ↦
          (hessMat b u y)⁻¹ i s * dirDeriv (b a) (dirDeriv (b s) (dirDeriv (b t) u)) y *
            (hessMat b u y)⁻¹ t p)
        fun t _ ↦ ((hdiff_inv i s).fun_mul (hdiff_u3 a s t)).fun_mul (hdiff_inv t p)]
    have hrow : ∀ s : Fin n,
        dirDeriv (b a) (fun y ↦ ∑ t : Fin n,
          (hessMat b u y)⁻¹ i s * dirDeriv (b a) (dirDeriv (b s) (dirDeriv (b t) u)) y *
            (hessMat b u y)⁻¹ t p) x =
        ∑ t : Fin n,
          (-dirDeriv (b a) (dirDeriv (b i) (dirDeriv (b s) u)) x *
            dirDeriv (b a) (dirDeriv (b s) (dirDeriv (b t) u)) x * (if t = p then 1 else 0) +
          (if i = s then 1 else 0) *
            dirDeriv (b a) (dirDeriv (b a) (dirDeriv (b s) (dirDeriv (b t) u))) x *
            (if t = p then 1 else 0) +
          (if i = s then 1 else 0) *
            dirDeriv (b a) (dirDeriv (b s) (dirDeriv (b t) u)) x *
            (-dirDeriv (b a) (dirDeriv (b t) (dirDeriv (b p) u)) x)) := fun s ↦ by
      rw [dirDeriv_sum Finset.univ
        (F := fun t y ↦
          (hessMat b u y)⁻¹ i s * dirDeriv (b a) (dirDeriv (b s) (dirDeriv (b t) u)) y *
            (hessMat b u y)⁻¹ t p)
        fun t _ ↦ ((hdiff_inv i s).fun_mul (hdiff_u3 a s t)).fun_mul (hdiff_inv t p)]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [dirDeriv_mul ((hdiff_inv i s).fun_mul (hdiff_u3 a s t)) (hdiff_inv t p),
        dirDeriv_mul (hdiff_inv i s) (hdiff_u3 a s t),
        hd_inv a i s, hd_inv a t p, hinv_id, Matrix.one_apply, Matrix.one_apply]
      ring
    simp_rw [hrow, Finset.sum_add_distrib]
    have hA :
        (∑ s : Fin n, ∑ t : Fin n,
          -dirDeriv (b a) (dirDeriv (b i) (dirDeriv (b s) u)) x *
            dirDeriv (b a) (dirDeriv (b s) (dirDeriv (b t) u)) x * (if t = p then 1 else 0)) =
        -∑ s : Fin n,
          dirDeriv (b i) (dirDeriv (b s) (dirDeriv (b a) u)) x *
          dirDeriv (b p) (dirDeriv (b s) (dirDeriv (b a) u)) x := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_eq_single p]
      · simp only [ite_true, mul_one, hsym3 a i s, hsym3 a s p]
        have hsp : dirDeriv (b s) (dirDeriv (b p) (dirDeriv (b a) u)) x =
            dirDeriv (b p) (dirDeriv (b s) (dirDeriv (b a) u)) x :=
          dirDeriv_comm (contDiffAt_dirDeriv (r := 2) (hu3.of_le (by norm_num)))
        rw [hsp]; ring
      · intro t _ htp; simp [htp]
      · intro hp; exact absurd (Finset.mem_univ p) hp
    have hB :
        (∑ s : Fin n, ∑ t : Fin n,
          (if i = s then 1 else 0) *
            dirDeriv (b a) (dirDeriv (b a) (dirDeriv (b s) (dirDeriv (b t) u))) x *
            (if t = p then 1 else 0)) =
        dirDeriv (b a) (dirDeriv (b a) (dirDeriv (b i) (dirDeriv (b p) u))) x := by
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single p]
        · simp
        · intro t _ htp; simp [htp]
        · intro hp; exact absurd (Finset.mem_univ p) hp
      · intro s _ hsi; simp [Ne.symm hsi]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hC :
        (∑ s : Fin n, ∑ t : Fin n,
          (if i = s then 1 else 0) *
            dirDeriv (b a) (dirDeriv (b s) (dirDeriv (b t) u)) x *
            (-dirDeriv (b a) (dirDeriv (b t) (dirDeriv (b p) u)) x)) =
        -∑ s : Fin n,
          dirDeriv (b i) (dirDeriv (b s) (dirDeriv (b a) u)) x *
          dirDeriv (b p) (dirDeriv (b s) (dirDeriv (b a) u)) x := by
      rw [Finset.sum_eq_single i]
      · rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp only [ite_true, one_mul, hsym3 a i s, hsym3 a s p]
        have hsp : dirDeriv (b s) (dirDeriv (b p) (dirDeriv (b a) u)) x =
            dirDeriv (b p) (dirDeriv (b s) (dirDeriv (b a) u)) x :=
          dirDeriv_comm (contDiffAt_dirDeriv (r := 2) (hu3.of_le (by norm_num)))
        rw [hsp]; ring
      · intro s _ hsi; simp [Ne.symm hsi]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hA, hB, hC]; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
  have hma := mongeAmpere_second_deriv_diag b hu (d := fun _ ↦ (1 : ℝ)) (fun _ ↦ one_pos)
    (by simpa [Matrix.diagonal_one] using hid) hpde (b p) (b i)
  have hcomm4 : ∀ a : Fin n,
      dirDeriv (b a) (dirDeriv (b a) (dirDeriv (b i) (dirDeriv (b p) u))) x =
      dirDeriv (b i) (dirDeriv (b p) (dirDeriv (b a) (dirDeriv (b a) u))) x := fun a ↦ by
    have h1 : (fun y ↦ dirDeriv (b a) (dirDeriv (b i) (dirDeriv (b p) u)) y) =ᶠ[𝓝 x]
        fun y ↦ dirDeriv (b i) (dirDeriv (b p) (dirDeriv (b a) u)) y :=
      (hu.eventually (by simp)).mono fun y hy ↦ by
        have h1a := dirDeriv_comm (v := b a) (w := b i) (f := dirDeriv (b p) u)
          (contDiffAt_dirDeriv (r := 2) (hy.of_le (by norm_num)))
        have h1b : (fun z ↦ dirDeriv (b a) (dirDeriv (b p) u) z) =ᶠ[𝓝 y]
            fun z ↦ dirDeriv (b p) (dirDeriv (b a) u) z :=
          (hy.eventually (by simp)).mono fun z hz ↦ dirDeriv_comm (hz.of_le (by norm_num))
        exact h1a.trans (dirDeriv_congr_of_eventuallyEq h1b)
    rw [dirDeriv_congr_of_eventuallyEq h1,
      dirDeriv_comm (v := b a) (w := b i)
        (contDiffAt_dirDeriv (r := 2) (contDiffAt_dirDeriv (r := 3) (hu.of_le (by norm_num))))]
    have h2 : (fun y ↦ dirDeriv (b a) (dirDeriv (b p) (dirDeriv (b a) u)) y) =ᶠ[𝓝 x]
        fun y ↦ dirDeriv (b p) (dirDeriv (b a) (dirDeriv (b a) u)) y :=
      (hu.eventually (by simp)).mono fun y hy ↦
        dirDeriv_comm (v := b a) (w := b p) (f := dirDeriv (b a) u)
          (contDiffAt_dirDeriv (r := 2) (hy.of_le (by norm_num)))
    exact dirDeriv_congr_of_eventuallyEq h2
  have hma_simp :
      ∑ a : Fin n, dirDeriv (b a) (dirDeriv (b a) (dirDeriv (b i) (dirDeriv (b p) u))) x =
      dirDeriv (b i) (dirDeriv (b p) f) x +
        ∑ a : Fin n, ∑ s : Fin n,
          dirDeriv (b i) (dirDeriv (b s) (dirDeriv (b a) u)) x *
          dirDeriv (b p) (dirDeriv (b s) (dirDeriv (b a) u)) x := by
    simp_rw [hcomm4]
    have hma' :
        ∑ a : Fin n, dirDeriv (b i) (dirDeriv (b p) (dirDeriv (b a) (dirDeriv (b a) u))) x =
        dirDeriv (b i) (dirDeriv (b p) f) x +
          ∑ a : Fin n, ∑ s : Fin n,
            dirDeriv (b i) (dirDeriv (b a) (dirDeriv (b s) u)) x *
            dirDeriv (b p) (dirDeriv (b a) (dirDeriv (b s) u)) x := by
      simpa only [inv_one, one_mul] using hma
    rw [hma']
    congr 1
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun s _ ↦ by
      have ha1 : dirDeriv (b i) (dirDeriv (b a) (dirDeriv (b s) u)) x =
          dirDeriv (b i) (dirDeriv (b s) (dirDeriv (b a) u)) x :=
        dirDeriv_congr_of_eventuallyEq ((hu.eventually (by simp)).mono fun y hy ↦
          dirDeriv_comm (hy.of_le (by norm_num)))
      have ha2 : dirDeriv (b p) (dirDeriv (b a) (dirDeriv (b s) u)) x =
          dirDeriv (b p) (dirDeriv (b s) (dirDeriv (b a) u)) x :=
        dirDeriv_congr_of_eventuallyEq ((hu.eventually (by simp)).mono fun y hy ↦
          dirDeriv_comm (hy.of_le (by norm_num)))
      rw [ha1, ha2]
  rw [hma_simp]; ring

private lemma calabi_term1_inner {n : ℕ}
    (d2inv : Fin n → Fin n → Fin n → ℝ) (u3 : Fin n → Fin n → Fin n → ℝ) (a i j k : Fin n) :
    (∑ p, ∑ q, ∑ r,
      (d2inv a i p * (if j = q then 1 else 0) * (if k = r then 1 else 0) +
        (if i = p then 1 else 0) * d2inv a j q * (if k = r then 1 else 0) +
        (if i = p then 1 else 0) * (if j = q then 1 else 0) * d2inv a k r +
        2 * u3 i p a * u3 j q a * (if k = r then 1 else 0) +
        2 * u3 i p a * (if j = q then 1 else 0) * u3 k r a +
        2 * (if i = p then 1 else 0) * u3 j q a * u3 k r a) * (u3 i j k * u3 p q r)) =
    (∑ p, d2inv a i p * (u3 i j k * u3 p j k)) +
    (∑ q, d2inv a j q * (u3 i j k * u3 i q k)) +
    (∑ r, d2inv a k r * (u3 i j k * u3 i j r)) +
    (∑ p, ∑ q, 2 * u3 i p a * u3 j q a * (u3 i j k * u3 p q k)) +
    (∑ p, ∑ r, 2 * u3 i p a * u3 k r a * (u3 i j k * u3 p j r)) +
    (∑ q, ∑ r, 2 * u3 j q a * u3 k r a * (u3 i j k * u3 i q r)) := by
  simp_rw [add_mul, Finset.sum_add_distrib]
  have h1 : (∑ p, ∑ q, ∑ r,
      d2inv a i p * (if j = q then 1 else 0) * (if k = r then 1 else 0) * (u3 i j k * u3 p q r)) =
      ∑ p, d2inv a i p * (u3 i j k * u3 p j k) :=
    Finset.sum_congr rfl fun p _ ↦ by
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single k]
        · simp
        · intro r _ hrk; simp [Ne.symm hrk]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      · intro q _ hqj; simp [Ne.symm hqj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
  have h2 : (∑ p, ∑ q, ∑ r,
      (if i = p then 1 else 0) * d2inv a j q * (if k = r then 1 else 0) * (u3 i j k * u3 p q r)) =
      ∑ q, d2inv a j q * (u3 i j k * u3 i q k) := by
    rw [Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.sum_eq_single k]
      · simp
      · intro r _ hrk; simp [Ne.symm hrk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    · intro p _ hpi; simp [Ne.symm hpi]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have h3 : (∑ p, ∑ q, ∑ r,
      (if i = p then 1 else 0) * (if j = q then 1 else 0) * d2inv a k r * (u3 i j k * u3 p q r)) =
      ∑ r, d2inv a k r * (u3 i j k * u3 i j r) := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro q _ hqj; simp [Ne.symm hqj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro p _ hpi; simp [Ne.symm hpi]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have h4 : (∑ p, ∑ q, ∑ r,
      2 * u3 i p a * u3 j q a * (if k = r then 1 else 0) * (u3 i j k * u3 p q r)) =
      ∑ p, ∑ q, 2 * u3 i p a * u3 j q a * (u3 i j k * u3 p q k) :=
    Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
      rw [Finset.sum_eq_single k]
      · simp
      · intro r _ hrk; simp [Ne.symm hrk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
  have h5 : (∑ p, ∑ q, ∑ r,
      2 * u3 i p a * (if j = q then 1 else 0) * u3 k r a * (u3 i j k * u3 p q r)) =
      ∑ p, ∑ r, 2 * u3 i p a * u3 k r a * (u3 i j k * u3 p j r) :=
    Finset.sum_congr rfl fun p _ ↦ by
      rw [Finset.sum_eq_single j]
      · refine Finset.sum_congr rfl fun r _ ↦ by simp
      · intro q _ hqj; simp [Ne.symm hqj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
  have h6 : (∑ p, ∑ q, ∑ r,
      2 * (if i = p then 1 else 0) * u3 j q a * u3 k r a * (u3 i j k * u3 p q r)) =
      ∑ q, ∑ r, 2 * u3 j q a * u3 k r a * (u3 i j k * u3 i q r) := by
    rw [Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦ by simp
    · intro p _ hpi; simp [Ne.symm hpi]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [h1, h2, h3, h4, h5, h6]

private lemma calabi_term1_lin {n : ℕ}
    (d2inv : Fin n → Fin n → Fin n → ℝ)
    (u3 : Fin n → Fin n → Fin n → ℝ)
    (f2 : Fin n → Fin n → ℝ)
    (hu3_12 : ∀ i j k, u3 i j k = u3 j i k)
    (hu3_23 : ∀ i j k, u3 i j k = u3 i k j)
    (hd2 : ∀ i p, ∑ a : Fin n, d2inv a i p = -f2 i p + ∑ j, ∑ k, u3 i j k * u3 p j k) :
    let M : Fin n → Fin n → ℝ := fun i p ↦ ∑ j : Fin n, ∑ k : Fin n, u3 i j k * u3 p j k
    (∑ a, ∑ i, ∑ j, ∑ k, ∑ p, d2inv a i p * (u3 i j k * u3 p j k)) +
    (∑ a, ∑ i, ∑ j, ∑ k, ∑ q, d2inv a j q * (u3 i j k * u3 i q k)) +
    (∑ a, ∑ i, ∑ j, ∑ k, ∑ r, d2inv a k r * (u3 i j k * u3 i j r)) =
    3 * (∑ i, ∑ p, (M i p) ^ 2) - 3 * (∑ i, ∑ p, f2 i p * M i p) := by
  intro M
  have hu3_13 : ∀ i j k, u3 i j k = u3 k j i := fun i j k ↦ by
    rw [hu3_12, hu3_23, hu3_12]
  have h1a :
      (∑ a, ∑ i, ∑ j, ∑ k, ∑ p, d2inv a i p * (u3 i j k * u3 p j k)) =
      (∑ i, ∑ p, (M i p) ^ 2) - ∑ i, ∑ p, f2 i p * M i p := by
    have hmid : ∀ a i, (∑ j, ∑ k, ∑ p, d2inv a i p * (u3 i j k * u3 p j k)) =
        ∑ p, d2inv a i p * M i p := fun a i ↦ by
      calc ∑ j, ∑ k, ∑ p, d2inv a i p * (u3 i j k * u3 p j k)
          = ∑ j, ∑ p, ∑ k, _ := Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
        _ = ∑ p, ∑ j, ∑ k, _ := Finset.sum_comm
        _ = ∑ p, d2inv a i p * M i p :=
            Finset.sum_congr rfl fun p _ ↦ by dsimp only [M]; simp_rw [← Finset.mul_sum]
    simp_rw [hmid]
    rw [Finset.sum_comm]
    calc ∑ i, ∑ a, ∑ p, d2inv a i p * M i p
        = ∑ i, ∑ p, ∑ a, d2inv a i p * M i p := Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ i, ∑ p, (-f2 i p + M i p) * M i p :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun p _ ↦ by
            rw [← Finset.sum_mul, hd2 i p]
      _ = _ := by
          have hpt : ∀ i p, (-f2 i p + M i p) * M i p = (M i p) ^ 2 - f2 i p * M i p :=
            fun _ _ ↦ by ring
          simp_rw [hpt, Finset.sum_sub_distrib]
  have h1b :
      (∑ a, ∑ i, ∑ j, ∑ k, ∑ q, d2inv a j q * (u3 i j k * u3 i q k)) =
      (∑ i, ∑ p, (M i p) ^ 2) - ∑ i, ∑ p, f2 i p * M i p := by
    rw [← h1a]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun q _ ↦ by
        rw [hu3_12 i j k, hu3_12 i q k]
  have h1c :
      (∑ a, ∑ i, ∑ j, ∑ k, ∑ r, d2inv a k r * (u3 i j k * u3 i j r)) =
      (∑ i, ∑ p, (M i p) ^ 2) - ∑ i, ∑ p, f2 i p * M i p := by
    rw [← h1a]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    calc ∑ i, ∑ j, ∑ k, ∑ r, d2inv a k r * (u3 i j k * u3 i j r)
        = ∑ i, ∑ k, ∑ j, ∑ r, _ := Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ j, ∑ r, _ := Finset.sum_comm
      _ = ∑ k, ∑ j, ∑ i, ∑ r, _ := Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ by
              rw [hu3_13 i j k, hu3_13 i j r]
  rw [h1a, h1b, h1c]; ring

private lemma calabi_term1_quad {n : ℕ}
    (u3 : Fin n → Fin n → Fin n → ℝ)
    (hu3_12 : ∀ i j k, u3 i j k = u3 j i k)
    (hu3_23 : ∀ i j k, u3 i j k = u3 i k j) :
    let Q : ℝ := ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ a : Fin n, ∑ c : Fin n, ∑ d : Fin n,
      u3 i j k * u3 i a c * u3 j c d * u3 k d a
    (∑ a, ∑ i, ∑ j, ∑ k, ∑ p, ∑ q, 2 * u3 i p a * u3 j q a * (u3 i j k * u3 p q k)) +
    (∑ a, ∑ i, ∑ j, ∑ k, ∑ p, ∑ r, 2 * u3 i p a * u3 k r a * (u3 i j k * u3 p j r)) +
    (∑ a, ∑ i, ∑ j, ∑ k, ∑ q, ∑ r, 2 * u3 j q a * u3 k r a * (u3 i j k * u3 i q r)) =
    6 * Q := by
  intro Q
  have hu3_13 : ∀ i j k, u3 i j k = u3 k j i := fun i j k ↦ by
    rw [hu3_12, hu3_23, hu3_12]
  have hQ1 :
      (∑ a, ∑ i, ∑ j, ∑ k, ∑ p, ∑ q, 2 * u3 i p a * u3 j q a * (u3 i j k * u3 p q k)) = 2 * Q := by
    have hpt : ∀ a i j k p q,
        2 * u3 i p a * u3 j q a * (u3 i j k * u3 p q k) =
        2 * (u3 i j k * u3 i p a * u3 j a q * u3 k q p) := fun a i j k p q ↦ by
      rw [hu3_23 j a q, hu3_13 k q p]; ring
    simp_rw [hpt, ← Finset.mul_sum]
    apply congrArg (2 * ·)
    dsimp only [Q]
    calc ∑ a, ∑ i, ∑ j, ∑ k, ∑ p, ∑ q, u3 i j k * u3 i p a * u3 j a q * u3 k q p
        = ∑ i, ∑ a, ∑ j, ∑ k, ∑ p, ∑ q, u3 i j k * u3 i p a * u3 j a q * u3 k q p :=
          Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ a, ∑ k, ∑ p, ∑ q, u3 i j k * u3 i p a * u3 j a q * u3 k q p :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ k, ∑ a, ∑ p, ∑ q, u3 i j k * u3 i p a * u3 j a q * u3 k q p :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ k, ∑ p, ∑ a, ∑ q, u3 i j k * u3 i p a * u3 j a q * u3 k q p :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
  have hQ2 :
      (∑ a, ∑ i, ∑ j, ∑ k, ∑ p, ∑ r, 2 * u3 i p a * u3 k r a * (u3 i j k * u3 p j r)) = 2 * Q := by
    rw [← hQ1]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun r _ ↦ by
        rw [hu3_23 i j k, hu3_23 p j r]
  have hQ3 :
      (∑ a, ∑ i, ∑ j, ∑ k, ∑ q, ∑ r, 2 * u3 j q a * u3 k r a * (u3 i j k * u3 i q r)) = 2 * Q := by
    rw [← hQ1]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    calc ∑ i, ∑ j, ∑ k, ∑ q, ∑ r, 2 * u3 j q a * u3 k r a * (u3 i j k * u3 i q r)
        = ∑ j, ∑ i, ∑ k, ∑ q, ∑ r, 2 * u3 j q a * u3 k r a * (u3 i j k * u3 i q r) :=
          Finset.sum_comm
      _ = ∑ j, ∑ k, ∑ i, ∑ q, ∑ r, 2 * u3 j q a * u3 k r a * (u3 i j k * u3 i q r) :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ = ∑ j, ∑ k, ∑ i, ∑ q, ∑ r, 2 * u3 j q a * u3 k r a * (u3 j k i * u3 q r i) :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun q _ ↦
            Finset.sum_congr rfl fun r _ ↦ by
              rw [hu3_12 i j k, hu3_23 j i k, hu3_12 i q r, hu3_23 q i r]
  rw [hQ1, hQ2, hQ3]; ring

/-- Pure algebraic evaluation of Term 1 (`(∂_a² G) H`) in `∑_a ∂_a² (calabiS u)`. -/
private lemma calabi_term1_sum {n : ℕ}
    (d2inv : Fin n → Fin n → Fin n → ℝ)
    (u3 : Fin n → Fin n → Fin n → ℝ)
    (f2 : Fin n → Fin n → ℝ)
    (hu3_12 : ∀ i j k, u3 i j k = u3 j i k)
    (hu3_23 : ∀ i j k, u3 i j k = u3 i k j)
    (hd2 : ∀ i p, ∑ a : Fin n, d2inv a i p = -f2 i p + ∑ j, ∑ k, u3 i j k * u3 p j k) :
    let M : Fin n → Fin n → ℝ := fun i p ↦ ∑ j : Fin n, ∑ k : Fin n, u3 i j k * u3 p j k
    let Q : ℝ := ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ a : Fin n, ∑ c : Fin n, ∑ d : Fin n,
      u3 i j k * u3 i a c * u3 j c d * u3 k d a
    (∑ a, ∑ i, ∑ j, ∑ k, ∑ p, ∑ q, ∑ r,
      (d2inv a i p * (if j = q then 1 else 0) * (if k = r then 1 else 0) +
        (if i = p then 1 else 0) * d2inv a j q * (if k = r then 1 else 0) +
        (if i = p then 1 else 0) * (if j = q then 1 else 0) * d2inv a k r +
        2 * u3 i p a * u3 j q a * (if k = r then 1 else 0) +
        2 * u3 i p a * (if j = q then 1 else 0) * u3 k r a +
        2 * (if i = p then 1 else 0) * u3 j q a * u3 k r a) * (u3 i j k * u3 p q r)) =
    3 * (∑ i, ∑ p, (M i p) ^ 2) - 3 * (∑ i, ∑ p, f2 i p * M i p) + 6 * Q := by
  intro M Q
  simp_rw [calabi_term1_inner d2inv u3, Finset.sum_add_distrib]
  have hlin := calabi_term1_lin d2inv u3 f2 hu3_12 hu3_23 hd2
  have hquad := calabi_term1_quad u3 hu3_12 hu3_23
  dsimp only [M, Q] at hlin hquad ⊢
  linarith

/-- Pure algebraic evaluation of Term 2 (`2 (∂_a G) (∂_a H)`) in `∑_a ∂_a² (calabiS u)`. -/
private lemma calabi_term2_sum {n : ℕ}
    (u3 : Fin n → Fin n → Fin n → ℝ)
    (u4 : Fin n → Fin n → Fin n → Fin n → ℝ)
    (hu3_12 : ∀ i j k, u3 i j k = u3 j i k)
    (hu3_23 : ∀ i j k, u3 i j k = u3 i k j)
    (hu4_12 : ∀ i j k a, u4 i j k a = u4 j i k a)
    (hu4_23 : ∀ i j k a, u4 i j k a = u4 i k j a) :
    2 * (∑ a, ∑ i, ∑ j, ∑ k, ∑ p, ∑ q, ∑ r,
      (-(u3 i p a * (if j = q then 1 else 0) * (if k = r then 1 else 0) * u4 i j k a * u3 p q r) -
        u3 i p a * (if j = q then 1 else 0) * (if k = r then 1 else 0) * u3 i j k * u4 p q r a -
        (if i = p then 1 else 0) * u3 j q a * (if k = r then 1 else 0) * u4 i j k a * u3 p q r -
        (if i = p then 1 else 0) * u3 j q a * (if k = r then 1 else 0) * u3 i j k * u4 p q r a -
        (if i = p then 1 else 0) * (if j = q then 1 else 0) * u3 k r a * u4 i j k a * u3 p q r -
        (if i = p then 1 else 0) * (if j = q then 1 else 0) * u3 k r a * u3 i j k * u4 p q r a)) =
    -12 * (∑ i, ∑ j, ∑ k, ∑ a, ∑ c, u3 i j k * u3 k a c * u4 i j a c) := by
  simp_rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  let Csum := ∑ i, ∑ j, ∑ k, ∑ a, ∑ c, u3 i j k * u3 k a c * u4 i j a c
  have hbase : ∀ (a : Fin n),
      (∑ i, ∑ j, ∑ k, ∑ p, u3 j k p * u3 p i a * u4 j k i a) =
      ∑ j, ∑ k, ∑ p, ∑ i, u3 j k p * u3 p i a * u4 j k i a := fun a ↦ by
    calc ∑ i, ∑ j, ∑ k, ∑ p, u3 j k p * u3 p i a * u4 j k i a
        = ∑ j, ∑ i, ∑ k, ∑ p, _ := Finset.sum_comm
      _ = ∑ j, ∑ k, ∑ i, ∑ p, _ := Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ = ∑ j, ∑ k, ∑ p, ∑ i, _ :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
  have hbase_sum : (∑ a, ∑ i, ∑ j, ∑ k, ∑ p, u3 j k p * u3 p i a * u4 j k i a) = Csum := by
    simp_rw [hbase]
    dsimp only [Csum]
    calc ∑ a, ∑ j, ∑ k, ∑ p, ∑ i, u3 j k p * u3 p i a * u4 j k i a
        = ∑ j, ∑ a, ∑ k, ∑ p, ∑ i, _ := Finset.sum_comm
      _ = ∑ j, ∑ k, ∑ a, ∑ p, ∑ i, _ := Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ = ∑ j, ∑ k, ∑ p, ∑ a, ∑ i, _ :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
      _ = ∑ j, ∑ k, ∑ p, ∑ i, ∑ a, _ :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
            Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm
  have hK1 :
      (∑ a, ∑ i, ∑ j, ∑ k, ∑ p, ∑ q, ∑ r,
        u3 i p a * (if j = q then 1 else 0) * (if k = r then 1 else 0) * u4 i j k a * u3 p q r) =
      Csum := by
    rw [← hbase_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single k]
      · simp only [ite_true, mul_one]
        rw [hu3_12 i p a, hu3_12 p j k, hu3_23 j p k, hu4_12 i j k a, hu4_23 j i k a]; ring
      · intro r _ hrk; simp [Ne.symm hrk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    · intro q _ hqj; simp [Ne.symm hqj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hK2 :
      (∑ a, ∑ i, ∑ j, ∑ k, ∑ p, ∑ q, ∑ r,
        u3 i p a * (if j = q then 1 else 0) * (if k = r then 1 else 0) * u3 i j k * u4 p q r a) =
      Csum := by
    rw [← hbase_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hcol : ∀ i j k p,
        (∑ q, ∑ r, u3 i p a * (if j = q then 1 else 0) * (if k = r then 1 else 0) *
          u3 i j k * u4 p q r a) = u3 j k i * u3 i p a * u4 j k p a := fun i j k p ↦ by
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single k]
        · simp only [ite_true, mul_one]
          rw [hu3_12 i j k, hu3_23 j i k, hu4_12 p j k a, hu4_23 j p k a]; ring
        · intro r _ hrk; simp [Ne.symm hrk]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      · intro q _ hqj; simp [Ne.symm hqj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    simp_rw [hcol]
    calc ∑ i, ∑ j, ∑ k, ∑ p, u3 j k i * u3 i p a * u4 j k p a
        = ∑ i, ∑ j, ∑ p, ∑ k, _ := Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_comm
      _ = ∑ i, ∑ p, ∑ j, ∑ k, _ := Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ p, ∑ i, ∑ j, ∑ k, _ := Finset.sum_comm
      _ = ∑ p, ∑ j, ∑ i, ∑ k, _ := Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm
      _ = ∑ p, ∑ j, ∑ k, ∑ i, _ :=
          Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
  have hK3 :
      (∑ a, ∑ i, ∑ j, ∑ k, ∑ p, ∑ q, ∑ r,
        (if i = p then 1 else 0) * u3 j q a * (if k = r then 1 else 0) * u4 i j k a * u3 p q r) =
      Csum := by
    rw [← hK1]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦
      Finset.sum_congr rfl fun r _ ↦ by rw [hu4_12 i j k a, hu3_12 p q r]; ring
  have hK4 :
      (∑ a, ∑ i, ∑ j, ∑ k, ∑ p, ∑ q, ∑ r,
        (if i = p then 1 else 0) * u3 j q a * (if k = r then 1 else 0) * u3 i j k * u4 p q r a) =
      Csum := by
    rw [← hK2]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦
      Finset.sum_congr rfl fun r _ ↦ by rw [hu3_12 i j k, hu4_12 p q r a]; ring
  have hK5 :
      (∑ a, ∑ i, ∑ j, ∑ k, ∑ p, ∑ q, ∑ r,
        (if i = p then 1 else 0) * (if j = q then 1 else 0) * u3 k r a * u4 i j k a * u3 p q r) =
      Csum := by
    rw [← hbase_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hcol : ∀ i j k,
        (∑ p, ∑ q, ∑ r, (if i = p then 1 else 0) * (if j = q then 1 else 0) *
          u3 k r a * u4 i j k a * u3 p q r) =
        ∑ r, u3 i j r * u3 r k a * u4 i j k a := fun i j k ↦ by
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp only [ite_true, one_mul, hu3_12 k r a]; ring
        · intro q _ hqj; simp [Ne.symm hqj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · intro p _ hpi; simp [Ne.symm hpi]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp_rw [hcol]
    calc ∑ i, ∑ j, ∑ k, ∑ r, u3 i j r * u3 r k a * u4 i j k a
        = ∑ i, ∑ k, ∑ j, ∑ r, _ := Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ j, ∑ r, _ := Finset.sum_comm
  have hK6 :
      (∑ a, ∑ i, ∑ j, ∑ k, ∑ p, ∑ q, ∑ r,
        (if i = p then 1 else 0) * (if j = q then 1 else 0) * u3 k r a * u3 i j k * u4 p q r a) =
      Csum := by
    rw [← hbase_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hcol : ∀ i j k,
        (∑ p, ∑ q, ∑ r, (if i = p then 1 else 0) * (if j = q then 1 else 0) *
          u3 k r a * u3 i j k * u4 p q r a) =
        ∑ r, u3 i j k * u3 k r a * u4 i j r a := fun i j k ↦ by
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp only [ite_true, one_mul]; ring
        · intro q _ hqj; simp [Ne.symm hqj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · intro p _ hpi; simp [Ne.symm hpi]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp_rw [hcol]
    calc ∑ i, ∑ j, ∑ k, ∑ r, u3 i j k * u3 k r a * u4 i j r a
        = ∑ i, ∑ j, ∑ r, ∑ k, _ := Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_comm
      _ = ∑ i, ∑ r, ∑ j, ∑ k, _ := Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ r, ∑ i, ∑ j, ∑ k, _ := Finset.sum_comm
  rw [hK1, hK2, hK3, hK4, hK5, hK6]; ring

/-- Pure algebraic square completion in Calabi's third-derivative calculation:
`2 ∑ u4^2 - 6 ∑ u3 u3 u4 + 3 ∑ M^2 + 2 Q ≥ (1 / 2) ∑ M^2`. -/
private lemma calabi_square_completion {n : ℕ}
    (u3 : Fin n → Fin n → Fin n → ℝ)
    (u4 : Fin n → Fin n → Fin n → Fin n → ℝ)
    (hu3_12 : ∀ i j k, u3 i j k = u3 j i k)
    (hu3_23 : ∀ i j k, u3 i j k = u3 i k j)
    (hu4_12 : ∀ i j k a, u4 i j k a = u4 j i k a)
    (hu4_23 : ∀ i j k a, u4 i j k a = u4 i k j a) :
    let M : Fin n → Fin n → ℝ := fun i p ↦ ∑ j : Fin n, ∑ k : Fin n, u3 i j k * u3 p j k
    let Q : ℝ := ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ a : Fin n, ∑ c : Fin n, ∑ d : Fin n,
      u3 i j k * u3 i a c * u3 j c d * u3 k d a
    (1 / 2) * (∑ i : Fin n, ∑ p : Fin n, (M i p) ^ 2) ≤
      2 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ a : Fin n, (u4 i j k a) ^ 2) -
      6 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ a : Fin n, ∑ c : Fin n,
        u3 i j k * u3 k a c * u4 i j a c) +
      3 * (∑ i : Fin n, ∑ p : Fin n, (M i p) ^ 2) +
      2 * Q := by
  intro M Q
  have hu3_13 : ∀ i j k, u3 i j k = u3 k j i := fun i j k ↦ by
    rw [hu3_12, hu3_23, hu3_12]
  have hu3_cyc : ∀ i j k, u3 i j k = u3 j k i := fun i j k ↦ by
    rw [hu3_12, hu3_23]
  have hQ_le : Q ≤ ∑ i : Fin n, ∑ p : Fin n, (M i p) ^ 2 := by
    let X : Fin n → Fin n → Fin n → Fin n → ℝ := fun j k a c ↦ ∑ i : Fin n, u3 i j k * u3 i a c
    let Y : Fin n → Fin n → Fin n → Fin n → ℝ := fun j k a c ↦ ∑ d : Fin n, u3 j c d * u3 k d a
    have hXY : Q = ∑ j, ∑ k, ∑ a, ∑ c, X j k a c * Y j k a c := by
      dsimp only [Q, X, Y]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      calc ∑ i, ∑ j, ∑ k, ∑ a, ∑ c, ∑ d, u3 i j k * u3 i a c * u3 j c d * u3 k d a
          = ∑ j, ∑ i, ∑ k, ∑ a, ∑ c, ∑ d, _ := Finset.sum_comm
        _ = ∑ j, ∑ k, ∑ i, ∑ a, ∑ c, ∑ d, _ := Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
        _ = ∑ j, ∑ k, ∑ a, ∑ i, ∑ c, ∑ d, _ :=
            Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
        _ = ∑ j, ∑ k, ∑ a, ∑ c, ∑ i, ∑ d, _ :=
            Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
              Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
              Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring
    have hX2 : ∑ j, ∑ k, ∑ a, ∑ c, (X j k a c) ^ 2 = ∑ i, ∑ p, (M i p) ^ 2 := by
      have hsq : ∀ j k a c, (X j k a c) ^ 2 =
          ∑ i : Fin n, ∑ p : Fin n, (u3 i j k * u3 p j k) * (u3 i a c * u3 p a c) :=
        fun j k a c ↦ by
          dsimp only [X]
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ ↦ by ring
      simp_rw [hsq]
      let g : (Fin n × Fin n × Fin n × Fin n) → (Fin n × Fin n) → ℝ :=
        fun u v ↦ (u3 v.1 u.1 u.2.1 * u3 v.2 u.1 u.2.1) *
          (u3 v.1 u.2.2.1 u.2.2.2 * u3 v.2 u.2.2.1 u.2.2.2)
      have hL : (∑ j, ∑ k, ∑ a, ∑ c, ∑ i, ∑ p,
          (u3 i j k * u3 p j k) * (u3 i a c * u3 p a c)) =
          ∑ u : Fin n × Fin n × Fin n × Fin n, ∑ v : Fin n × Fin n, g u v := by
        simp_rw [Fintype.sum_prod_type, g]
      have hR : (∑ i, ∑ p, (M i p) ^ 2) =
          ∑ v : Fin n × Fin n, ∑ u : Fin n × Fin n × Fin n × Fin n, g u v := by
        simp_rw [Fintype.sum_prod_type, g, M, sq, Finset.sum_mul, Finset.mul_sum]
      rw [hL, hR, Finset.sum_comm]
    have hY2 : ∑ j, ∑ k, ∑ a, ∑ c, (Y j k a c) ^ 2 = ∑ i, ∑ p, (M i p) ^ 2 := by
      have hsq : ∀ j k a c, (Y j k a c) ^ 2 =
          ∑ d : Fin n, ∑ e : Fin n, (u3 d j c * u3 e j c) * (u3 d k a * u3 e k a) :=
        fun j k a c ↦ by
          dsimp only [Y]
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [hu3_13 d j c, hu3_13 e j c, hu3_23 d k a, hu3_12 d a k, hu3_23 e k a, hu3_12 e a k]
          rw [hu3_12 c j d, hu3_23 j c d, hu3_12 c j e, hu3_23 j c e]
          have h1 : u3 a d k = u3 k d a := hu3_13 a d k
          have h2 : u3 a e k = u3 k e a := hu3_13 a e k
          rw [h1, h2]; ring
      simp_rw [hsq]
      let g : (Fin n × Fin n × Fin n × Fin n) → (Fin n × Fin n) → ℝ :=
        fun u v ↦ (u3 v.1 u.1 u.2.2.2 * u3 v.2 u.1 u.2.2.2) *
          (u3 v.1 u.2.1 u.2.2.1 * u3 v.2 u.2.1 u.2.2.1)
      have hL : (∑ j, ∑ k, ∑ a, ∑ c, ∑ d, ∑ e,
          (u3 d j c * u3 e j c) * (u3 d k a * u3 e k a)) =
          ∑ u : Fin n × Fin n × Fin n × Fin n, ∑ v : Fin n × Fin n, g u v := by
        simp_rw [Fintype.sum_prod_type, g]
      have hR : (∑ d, ∑ e, (M d e) ^ 2) =
          ∑ v : Fin n × Fin n, ∑ u : Fin n × Fin n × Fin n × Fin n, g u v := by
        simp_rw [Fintype.sum_prod_type, g, M, sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
        calc ∑ j, ∑ c, ∑ k, ∑ a, (u3 d j c * u3 e j c) * (u3 d k a * u3 e k a)
            = ∑ j, ∑ k, ∑ c, ∑ a, _ := Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
          _ = ∑ j, ∑ k, ∑ a, ∑ c, _ :=
              Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
      rw [hL, hR, Finset.sum_comm]
    have hdiff : 0 ≤ ∑ j, ∑ k, ∑ a, ∑ c, (X j k a c - Y j k a c) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexp : ∑ j, ∑ k, ∑ a, ∑ c, (X j k a c - Y j k a c) ^ 2 =
        (∑ j, ∑ k, ∑ a, ∑ c, (X j k a c) ^ 2) - 2 * Q +
          (∑ j, ∑ k, ∑ a, ∑ c, (Y j k a c) ^ 2) := by
      rw [hXY]
      have hpt : ∀ j k a c, (X j k a c - Y j k a c) ^ 2 =
          (X j k a c) ^ 2 - 2 * (X j k a c * Y j k a c) + (Y j k a c) ^ 2 := fun _ _ _ _ ↦ by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith
  let D : Fin n → Fin n → Fin n → Fin n → ℝ := fun i j k a ↦
    u4 i j k a - (1 / 2) * ∑ c : Fin n, (u3 i j c * u3 k a c + u3 i k c * u3 j a c +
      u3 j k c * u3 i a c)
  have hD_nn : 0 ≤ 2 * ∑ i, ∑ j, ∑ k, ∑ a, (D i j k a) ^ 2 :=
    mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  let P1 : Fin n → Fin n → Fin n → Fin n → ℝ := fun i j k a ↦ ∑ c : Fin n, u3 i j c * u3 k a c
  let P2 : Fin n → Fin n → Fin n → Fin n → ℝ := fun i j k a ↦ ∑ c : Fin n, u3 i k c * u3 j a c
  let P3 : Fin n → Fin n → Fin n → Fin n → ℝ := fun i j k a ↦ ∑ c : Fin n, u3 j k c * u3 i a c
  have hD_expand :
      2 * ∑ i, ∑ j, ∑ k, ∑ a, (D i j k a) ^ 2 =
      2 * (∑ i, ∑ j, ∑ k, ∑ a, (u4 i j k a) ^ 2) -
      2 * (∑ i, ∑ j, ∑ k, ∑ a, u4 i j k a * P1 i j k a) -
      2 * (∑ i, ∑ j, ∑ k, ∑ a, u4 i j k a * P2 i j k a) -
      2 * (∑ i, ∑ j, ∑ k, ∑ a, u4 i j k a * P3 i j k a) +
      (1 / 2) * (∑ i, ∑ j, ∑ k, ∑ a, (P1 i j k a) ^ 2) +
      (1 / 2) * (∑ i, ∑ j, ∑ k, ∑ a, (P2 i j k a) ^ 2) +
      (1 / 2) * (∑ i, ∑ j, ∑ k, ∑ a, (P3 i j k a) ^ 2) +
      (∑ i, ∑ j, ∑ k, ∑ a, P1 i j k a * P2 i j k a) +
      (∑ i, ∑ j, ∑ k, ∑ a, P1 i j k a * P3 i j k a) +
      (∑ i, ∑ j, ∑ k, ∑ a, P2 i j k a * P3 i j k a) := by
    have hpt : ∀ i j k a, 2 * (D i j k a) ^ 2 =
        2 * (u4 i j k a) ^ 2 -
        2 * (u4 i j k a * P1 i j k a) - 2 * (u4 i j k a * P2 i j k a) -
        2 * (u4 i j k a * P3 i j k a) +
        (1 / 2) * (P1 i j k a) ^ 2 + (1 / 2) * (P2 i j k a) ^ 2 + (1 / 2) * (P3 i j k a) ^ 2 +
        P1 i j k a * P2 i j k a + P1 i j k a * P3 i j k a + P2 i j k a * P3 i j k a := by
      intro i j k a
      have hD_eq : D i j k a = u4 i j k a - (1 / 2) * (P1 i j k a + P2 i j k a + P3 i j k a) := by
        simp only [D, P1, P2, P3, Finset.sum_add_distrib]
      rw [hD_eq]; ring
    simp_rw [Finset.mul_sum, hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hC1 : ∑ i, ∑ j, ∑ k, ∑ a, u4 i j k a * P1 i j k a =
      ∑ i, ∑ j, ∑ k, ∑ a, ∑ c, u3 i j k * u3 k a c * u4 i j a c := by
    simp_rw [P1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    calc ∑ k, ∑ a, ∑ c, u4 i j k a * (u3 i j c * u3 k a c)
        = ∑ k, ∑ c, ∑ a, _ := Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
      _ = ∑ c, ∑ k, ∑ a, _ := Finset.sum_comm
      _ = ∑ c, ∑ k, ∑ a, u3 i j c * u3 c k a * u4 i j k a := by
          refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun k _ ↦
            Finset.sum_congr rfl fun a _ ↦ ?_
          rw [hu3_cyc k a c, hu3_cyc a c k]; ring
  have hC2 : ∑ i, ∑ j, ∑ k, ∑ a, u4 i j k a * P2 i j k a =
      ∑ i, ∑ j, ∑ k, ∑ a, u4 i j k a * P1 i j k a := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun a _ ↦ by rw [hu4_23 i k j a]
  have hC3 : ∑ i, ∑ j, ∑ k, ∑ a, u4 i j k a * P3 i j k a =
      ∑ i, ∑ j, ∑ k, ∑ a, u4 i j k a * P1 i j k a := by
    have h1 : ∑ i, ∑ j, ∑ k, ∑ a, u4 i j k a * P3 i j k a =
        ∑ j, ∑ k, ∑ i, ∑ a, u4 i j k a * P3 i j k a := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
    rw [h1]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ by
        rw [hu4_12 i j k a, hu4_23 j i k a]
  have hS1 : ∑ i, ∑ j, ∑ k, ∑ a, (P1 i j k a) ^ 2 = ∑ c, ∑ d, (M c d) ^ 2 := by
    have hsq : ∀ i j k a, (P1 i j k a) ^ 2 =
        ∑ c, ∑ d, (u3 c i j * u3 d i j) * (u3 c k a * u3 d k a) := fun i j k a ↦ by
      dsimp only [P1]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [hu3_cyc i j c, hu3_cyc j c i, hu3_cyc k a c, hu3_cyc a c k,
        hu3_cyc i j d, hu3_cyc j d i, hu3_cyc k a d, hu3_cyc a d k]; ring
    simp_rw [hsq]
    let g : (Fin n × Fin n × Fin n × Fin n) → (Fin n × Fin n) → ℝ :=
      fun u v ↦ (u3 v.1 u.1 u.2.1 * u3 v.2 u.1 u.2.1) *
        (u3 v.1 u.2.2.1 u.2.2.2 * u3 v.2 u.2.2.1 u.2.2.2)
    have hL : (∑ i, ∑ j, ∑ k, ∑ a, ∑ c, ∑ d,
        (u3 c i j * u3 d i j) * (u3 c k a * u3 d k a)) =
        ∑ u : Fin n × Fin n × Fin n × Fin n, ∑ v : Fin n × Fin n, g u v := by
      simp_rw [Fintype.sum_prod_type, g]
    have hR : (∑ c, ∑ d, (M c d) ^ 2) =
        ∑ v : Fin n × Fin n, ∑ u : Fin n × Fin n × Fin n × Fin n, g u v := by
      simp_rw [Fintype.sum_prod_type, g, M, sq, Finset.sum_mul, Finset.mul_sum]
    rw [hL, hR, Finset.sum_comm]
  have hS2 : ∑ i, ∑ j, ∑ k, ∑ a, (P2 i j k a) ^ 2 = ∑ i, ∑ j, ∑ k, ∑ a, (P1 i j k a) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
  have hS3 : ∑ i, ∑ j, ∑ k, ∑ a, (P3 i j k a) ^ 2 = ∑ i, ∑ j, ∑ k, ∑ a, (P1 i j k a) ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
  have hP12 : ∑ i, ∑ j, ∑ k, ∑ a, P1 i j k a * P2 i j k a = Q := by
    dsimp only [P1, P2, Q]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    have hterm : ∀ i j k a c d,
        u3 i j c * u3 k a c * (u3 i k d * u3 j a d) =
        u3 i j c * u3 i k d * u3 j d a * u3 c a k := fun i j k a c d ↦ by
      rw [hu3_23 j d a, hu3_cyc k a c, hu3_cyc a c k, hu3_23 c k a]; ring
    simp_rw [hterm]
    calc ∑ i, ∑ j, ∑ k, ∑ a, ∑ c, ∑ d, u3 i j c * u3 i k d * u3 j d a * u3 c a k
        = ∑ i, ∑ j, ∑ c, ∑ k, ∑ a, ∑ d, _ := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          calc ∑ k, ∑ a, ∑ c, ∑ d, _
              = ∑ k, ∑ c, ∑ a, ∑ d, _ := Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
            _ = ∑ c, ∑ k, ∑ a, ∑ d, _ := Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ c, ∑ k, ∑ d, ∑ a, _ := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun a _ ↦
            Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring
  have hP13 : ∑ i, ∑ j, ∑ k, ∑ a, P1 i j k a * P3 i j k a =
      ∑ i, ∑ j, ∑ k, ∑ a, P1 i j k a * P2 i j k a := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp only [P1, P2, P3]
    congr 1
    exact Finset.sum_congr rfl fun c _ ↦ by rw [hu3_12 j i c]
  have hP23 : ∑ i, ∑ j, ∑ k, ∑ a, P2 i j k a * P3 i j k a =
      ∑ i, ∑ j, ∑ k, ∑ a, P1 i j k a * P2 i j k a := by
    calc ∑ i, ∑ j, ∑ k, ∑ a, P2 i j k a * P3 i j k a
        = ∑ i, ∑ k, ∑ j, ∑ a, P2 i j k a * P3 i j k a :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ j, ∑ a, P2 i j k a * P3 i j k a := Finset.sum_comm
      _ = ∑ k, ∑ j, ∑ i, ∑ a, P2 i j k a * P3 i j k a :=
          Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
          dsimp only [P1, P2, P3]
          rw [mul_comm]
          exact congrArg₂ (· * ·)
            (Finset.sum_congr rfl fun c _ ↦ by rw [hu3_12 j k c])
            (Finset.sum_congr rfl fun c _ ↦ by rw [hu3_12 i k c])
  rw [hC2, hC3, hC1, hS2, hS3, hS1, hP13, hP23, hP12] at hD_expand
  linarith

private lemma calabi_term3_sum {n : ℕ}
    (u3 f3 : Fin n → Fin n → Fin n → ℝ)
    (u4 : Fin n → Fin n → Fin n → Fin n → ℝ)
    (hu3_12 : ∀ i j k, u3 i j k = u3 j i k)
    (hu3_23 : ∀ i j k, u3 i j k = u3 i k j) :
    let Q : ℝ := ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ a : Fin n, ∑ c : Fin n, ∑ d : Fin n,
      u3 i j k * u3 i a c * u3 j c d * u3 k d a
    (∑ i, ∑ j, ∑ k, u3 i j k *
      (f3 i j k +
        (∑ a, ∑ c, u3 i a c * u4 j k a c) +
        (∑ a, ∑ c, u3 k a c * u4 i j a c) +
        (∑ a, ∑ c, u3 j a c * u4 i k a c) -
        2 * ∑ a, ∑ c, ∑ d, u3 k a c * u3 j c d * u3 i d a)) =
    (∑ i, ∑ j, ∑ k, f3 i j k * u3 i j k) +
    3 * (∑ i, ∑ j, ∑ k, ∑ a, ∑ c, u3 i j k * u3 k a c * u4 i j a c) - 2 * Q := by
  intro Q
  have hu3_13 : ∀ i j k, u3 i j k = u3 k j i := fun i j k ↦ by
    rw [hu3_12, hu3_23, hu3_12]
  simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hS_a :
      (∑ i, ∑ j, ∑ k, u3 i j k * ∑ a, ∑ c, u3 i a c * u4 j k a c) =
      ∑ i, ∑ j, ∑ k, ∑ a, ∑ c, u3 i j k * u3 k a c * u4 i j a c := by
    simp_rw [Finset.mul_sum]
    calc ∑ i, ∑ j, ∑ k, ∑ a, ∑ c, u3 i j k * (u3 i a c * u4 j k a c)
        = ∑ j, ∑ i, ∑ k, ∑ a, ∑ c, _ := Finset.sum_comm
      _ = ∑ j, ∑ k, ∑ i, ∑ a, ∑ c, _ := Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦
            Finset.sum_congr rfl fun c _ ↦ by rw [hu3_12 i j k, hu3_23 j i k]; ring
  have hS_b :
      (∑ i, ∑ j, ∑ k, u3 i j k * ∑ a, ∑ c, u3 k a c * u4 i j a c) =
      ∑ i, ∑ j, ∑ k, ∑ a, ∑ c, u3 i j k * u3 k a c * u4 i j a c := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun c _ ↦ by ring
  have hS_c :
      (∑ i, ∑ j, ∑ k, u3 i j k * ∑ a, ∑ c, u3 j a c * u4 i k a c) =
      ∑ i, ∑ j, ∑ k, ∑ a, ∑ c, u3 i j k * u3 k a c * u4 i j a c := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ by
        rw [hu3_23 i j k]; ring
  have hQ_eq :
      (∑ i, ∑ j, ∑ k, u3 i j k * (2 * ∑ a, ∑ c, ∑ d, u3 k a c * u3 j c d * u3 i d a)) =
      2 * Q := by
    have hmul_2 : ∀ i j k,
        u3 i j k * (2 * ∑ a, ∑ c, ∑ d, u3 k a c * u3 j c d * u3 i d a) =
        2 * ∑ a, ∑ c, ∑ d, u3 i j k * (u3 k a c * u3 j c d * u3 i d a) := fun i j k ↦ by
      rw [← mul_assoc, mul_comm (u3 i j k) 2, mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.mul_sum]
    simp_rw [hmul_2, ← Finset.mul_sum]
    apply congrArg (2 * ·)
    dsimp only [Q]
    simp_rw [Finset.mul_sum]
    calc ∑ i, ∑ j, ∑ k, ∑ a, ∑ c, ∑ d, u3 i j k * (u3 k a c * u3 j c d * u3 i d a)
        = ∑ i, ∑ k, ∑ j, ∑ a, ∑ c, ∑ d, u3 i j k * (u3 k a c * u3 j c d * u3 i d a) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ j, ∑ a, ∑ c, ∑ d, u3 i j k * (u3 k a c * u3 j c d * u3 i d a) :=
          Finset.sum_comm
      _ = ∑ k, ∑ j, ∑ i, ∑ a, ∑ c, ∑ d, u3 i j k * (u3 k a c * u3 j c d * u3 i d a) :=
          Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
      _ = ∑ k, ∑ j, ∑ i, ∑ a, ∑ c, ∑ d, u3 k j i * u3 k a c * u3 j c d * u3 i d a :=
          Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦
            Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ by
              rw [hu3_13 i j k]; ring
  have hF_eq :
      (∑ i, ∑ j, ∑ k, u3 i j k * f3 i j k) = ∑ i, ∑ j, ∑ k, f3 i j k * u3 i j k :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [hS_a, hS_b, hS_c, hQ_eq, hF_eq]; ring

/-- Calabi's exact second-derivative identity for `∑_a ∂_a² (calabiS u) x` at a point where
`hessMat (stdBasis n) u x = 1` and `log det (D² u) = f` near `x`. -/
lemma dirDeriv_dirDeriv_calabiS_at_id {u f : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 5 u x) (hid : hessMat (stdBasis n) u x = 1)
    (hpde : (fun y ↦ Real.log (fderiv ℝ (∇ u) y).det) =ᶠ[𝓝 x] f) :
    let b := stdBasis n
    let u3 : Fin n → Fin n → Fin n → ℝ := fun i j k ↦
      dirDeriv (b i) (dirDeriv (b j) (dirDeriv (b k) u)) x
    let u4 : Fin n → Fin n → Fin n → Fin n → ℝ := fun i j k a ↦
      dirDeriv (b a) (dirDeriv (b i) (dirDeriv (b j) (dirDeriv (b k) u))) x
    let M : Fin n → Fin n → ℝ := fun i p ↦ ∑ j : Fin n, ∑ k : Fin n, u3 i j k * u3 p j k
    let Q : ℝ := ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ a : Fin n, ∑ c : Fin n, ∑ d : Fin n,
      u3 i j k * u3 i a c * u3 j c d * u3 k d a
    ∑ a : Fin n, dirDeriv (b a) (dirDeriv (b a) (calabiS u)) x =
      2 * (∑ i, ∑ j, ∑ k, ∑ a, (u4 i j k a) ^ 2) -
      6 * (∑ i, ∑ j, ∑ k, ∑ a, ∑ c, u3 i j k * u3 k a c * u4 i j a c) +
      3 * (∑ i, ∑ p, (M i p) ^ 2) +
      2 * Q -
      3 * (∑ i, ∑ p, dirDeriv (b i) (dirDeriv (b p) f) x * M i p) +
      2 * (∑ i, ∑ j, ∑ k, dirDeriv (b i) (dirDeriv (b j) (dirDeriv (b k) f)) x * u3 i j k) := by
  intro b u3 u4 M Q
  have hu4 : ContDiffAt ℝ 4 u x := hu.of_le (by norm_num)
  have hu3 : ContDiffAt ℝ 3 u x := hu.of_le (by norm_num)
  have hu22 : ContDiffAt ℝ ((2 : ℕ∞ω) + 2) u x := hu4.of_le (by norm_num)
  have hdet_pos : 0 < (fderiv ℝ (∇ u) x).det := by
    rw [← hessMat_det_eq b (hu.of_le (by norm_num)), hid, Matrix.det_one]; exact one_pos
  have hinv_id : (hessMat b u x)⁻¹ = 1 := by
    rw [hid]; exact Matrix.inv_eq_right_inv (by simp)
  have hcd_inv : ∀ c d : Fin n, ContDiffAt ℝ 2 (fun y ↦ (hessMat b u y)⁻¹ c d) x :=
    fun c d ↦ contDiffAt_hessMat_inv_entry b hu22 hdet_pos.ne' c d
  have hcd_u3 : ∀ c d e : Fin n,
      ContDiffAt ℝ 2 (dirDeriv (b c) (dirDeriv (b d) (dirDeriv (b e) u))) x := fun c d e ↦
    contDiffAt_dirDeriv (r := 2) (contDiffAt_dirDeriv (r := 3) (contDiffAt_dirDeriv (r := 4)
      (hu.of_le (by norm_num))))
  have hu3_12 : ∀ i j k, u3 i j k = u3 j i k := fun i j k ↦
    dirDeriv_comm (contDiffAt_dirDeriv (r := 2) (hu3.of_le (by norm_num)))
  have hu3_23 : ∀ i j k, u3 i j k = u3 i k j := fun i j k ↦
    dirDeriv_congr_of_eventuallyEq ((hu.eventually (by simp)).mono fun y hy ↦
      dirDeriv_comm (hy.of_le (by norm_num)))
  have hu3_13 : ∀ i j k, u3 i j k = u3 k j i := fun i j k ↦ by
    rw [hu3_12, hu3_23, hu3_12]
  have hu4_12 : ∀ i j k a, u4 i j k a = u4 j i k a := fun i j k a ↦
    dirDeriv_congr_of_eventuallyEq ((hu.eventually (by simp)).mono fun y hy ↦
      dirDeriv_comm (contDiffAt_dirDeriv (r := 2) (hy.of_le (by norm_num))))
  have hu4_23 : ∀ i j k a, u4 i j k a = u4 i k j a := fun i j k a ↦
    dirDeriv_congr_of_eventuallyEq ((hu.eventually (by simp)).mono fun y hy ↦
      dirDeriv_congr_of_eventuallyEq ((hy.eventually (by simp)).mono fun z hz ↦
        dirDeriv_comm (hz.of_le (by norm_num))))
  have hu4_34 : ∀ i j k a, u4 i j k a = u4 i j a k := fun i j k a ↦ by
    have h1 := dirDeriv_comm (v := b a) (w := b i) (f := dirDeriv (b j) (dirDeriv (b k) u))
      (contDiffAt_dirDeriv (r := 2) (contDiffAt_dirDeriv (r := 3) (hu4.of_le (by norm_num))))
    have h2 : (fun y ↦ dirDeriv (b a) (dirDeriv (b j) (dirDeriv (b k) u)) y) =ᶠ[𝓝 x]
        fun y ↦ dirDeriv (b j) (dirDeriv (b a) (dirDeriv (b k) u)) y :=
      (hu.eventually (by simp)).mono fun y hy ↦
        dirDeriv_comm (contDiffAt_dirDeriv (r := 2) (hy.of_le (by norm_num)))
    have h3 : (fun y ↦ dirDeriv (b a) (dirDeriv (b k) u) y) =ᶠ[𝓝 x]
        fun y ↦ dirDeriv (b k) (dirDeriv (b a) u) y :=
      (hu.eventually (by simp)).mono fun y hy ↦ dirDeriv_comm (hy.of_le (by norm_num))
    have h4 : dirDeriv (b a) (dirDeriv (b i) (dirDeriv (b j) (dirDeriv (b k) u))) x =
        dirDeriv (b i) (dirDeriv (b j) (dirDeriv (b k) (dirDeriv (b a) u))) x := by
      rw [h1, dirDeriv_congr_of_eventuallyEq h2]
      exact dirDeriv_congr_of_eventuallyEq (h3.eventually_nhds.mono fun y hy ↦
        dirDeriv_congr_of_eventuallyEq hy)
    have h5 : dirDeriv (b k) (dirDeriv (b i) (dirDeriv (b j) (dirDeriv (b a) u))) x =
        dirDeriv (b i) (dirDeriv (b j) (dirDeriv (b k) (dirDeriv (b a) u))) x := by
      have h5a := dirDeriv_comm (v := b k) (w := b i) (f := dirDeriv (b j) (dirDeriv (b a) u))
        (contDiffAt_dirDeriv (r := 2) (contDiffAt_dirDeriv (r := 3) (hu4.of_le (by norm_num))))
      have h5b : (fun y ↦ dirDeriv (b k) (dirDeriv (b j) (dirDeriv (b a) u)) y) =ᶠ[𝓝 x]
          fun y ↦ dirDeriv (b j) (dirDeriv (b k) (dirDeriv (b a) u)) y :=
        (hu.eventually (by simp)).mono fun y hy ↦
          dirDeriv_comm (contDiffAt_dirDeriv (r := 2) (hy.of_le (by norm_num)))
      rw [h5a, dirDeriv_congr_of_eventuallyEq h5b]
    exact h4.trans h5.symm
  have hd_inv : ∀ (a c d : Fin n),
      dirDeriv (b a) (fun y ↦ (hessMat b u y)⁻¹ c d) x = -u3 c d a := fun a c d ↦ by
    rw [dirDeriv_hessMat_inv_entry b hu3 hdet_pos.ne' (b a) c d, hinv_id]
    simp only [Matrix.one_apply, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, one_mul, mul_one]
    congr 1
    dsimp only [u3]
    have h1 := dirDeriv_comm (v := b a) (w := b c) (f := dirDeriv (b d) u)
      (contDiffAt_dirDeriv (r := 2) (hu3.of_le (by norm_num)))
    rw [h1]
    exact dirDeriv_congr_of_eventuallyEq ((hu.eventually (by simp)).mono fun y hy ↦
      dirDeriv_comm (hy.of_le (by norm_num)))
  let G : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → E → ℝ := fun i j k p q r y ↦
    (hessMat b u y)⁻¹ i p * (hessMat b u y)⁻¹ j q * (hessMat b u y)⁻¹ k r
  let H : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → E → ℝ := fun i j k p q r y ↦
    dirDeriv (b i) (dirDeriv (b j) (dirDeriv (b k) u)) y *
    dirDeriv (b p) (dirDeriv (b q) (dirDeriv (b r) u)) y
  have hcd_G : ∀ i j k p q r, ContDiffAt ℝ 2 (G i j k p q r) x := fun i j k p q r ↦
    ((hcd_inv i p).mul (hcd_inv j q)).mul (hcd_inv k r)
  have hcd_H : ∀ i j k p q r, ContDiffAt ℝ 2 (H i j k p q r) x := fun i j k p q r ↦
    (hcd_u3 i j k).mul (hcd_u3 p q r)
  have hS_eq : calabiS u = fun y ↦ ∑ i, ∑ j, ∑ k, ∑ p, ∑ q, ∑ r,
      G i j k p q r y * H i j k p q r y := by
    funext y; rw [calabiS_def]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun p _ ↦
      Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦ by dsimp only [G, H]; ring
  have hd2_S : ∀ a : Fin n,
      dirDeriv (b a) (dirDeriv (b a) (calabiS u)) x =
      (∑ i, ∑ j, ∑ k, ∑ p, ∑ q, ∑ r,
        dirDeriv (b a) (dirDeriv (b a) (G i j k p q r)) x * H i j k p q r x) +
      2 * (∑ i, ∑ j, ∑ k, ∑ p, ∑ q, ∑ r,
        dirDeriv (b a) (G i j k p q r) x * dirDeriv (b a) (H i j k p q r) x) +
      (∑ i, ∑ j, ∑ k, ∑ p, ∑ q, ∑ r,
        G i j k p q r x * dirDeriv (b a) (dirDeriv (b a) (H i j k p q r)) x) := fun a ↦ by
    rw [hS_eq]
    rw [dirDeriv_dirDeriv_sum Finset.univ fun i _ ↦ ContDiffAt.sum fun j _ ↦
      ContDiffAt.sum fun k _ ↦ ContDiffAt.sum fun p _ ↦ ContDiffAt.sum fun q _ ↦
      ContDiffAt.sum fun r _ ↦ (hcd_G i j k p q r).mul (hcd_H i j k p q r)]
    have hstep : ∀ i j k p q r,
        dirDeriv (b a) (dirDeriv (b a) (fun y ↦ G i j k p q r y * H i j k p q r y)) x =
        dirDeriv (b a) (dirDeriv (b a) (G i j k p q r)) x * H i j k p q r x +
        2 * (dirDeriv (b a) (G i j k p q r) x * dirDeriv (b a) (H i j k p q r) x) +
        G i j k p q r x * dirDeriv (b a) (dirDeriv (b a) (H i j k p q r)) x := fun i j k p q r ↦ by
      rw [dirDeriv_dirDeriv_mul (hcd_G i j k p q r) (hcd_H i j k p q r)]; ring
    have h6 : ∀ i, dirDeriv (b a) (dirDeriv (b a) (fun y ↦ ∑ j, ∑ k, ∑ p, ∑ q, ∑ r,
        G i j k p q r y * H i j k p q r y)) x =
        ∑ j, ∑ k, ∑ p, ∑ q, ∑ r,
          dirDeriv (b a) (dirDeriv (b a) (fun y ↦ G i j k p q r y * H i j k p q r y)) x := by
      intro i
      rw [dirDeriv_dirDeriv_sum Finset.univ fun j _ ↦ ContDiffAt.sum fun k _ ↦
        ContDiffAt.sum fun p _ ↦ ContDiffAt.sum fun q _ ↦ ContDiffAt.sum fun r _ ↦
        (hcd_G i j k p q r).mul (hcd_H i j k p q r)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [dirDeriv_dirDeriv_sum Finset.univ fun k _ ↦ ContDiffAt.sum fun p _ ↦
        ContDiffAt.sum fun q _ ↦ ContDiffAt.sum fun r _ ↦
        (hcd_G i j k p q r).mul (hcd_H i j k p q r)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [dirDeriv_dirDeriv_sum Finset.univ fun p _ ↦ ContDiffAt.sum fun q _ ↦
        ContDiffAt.sum fun r _ ↦ (hcd_G i j k p q r).mul (hcd_H i j k p q r)]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [dirDeriv_dirDeriv_sum Finset.univ fun q _ ↦ ContDiffAt.sum fun r _ ↦
        (hcd_G i j k p q r).mul (hcd_H i j k p q r)]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      exact dirDeriv_dirDeriv_sum Finset.univ fun r _ ↦ (hcd_G i j k p q r).mul (hcd_H i j k p q r)
    simp_rw [h6, hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp_rw [hd2_S, Finset.sum_add_distrib, ← Finset.mul_sum]
  let d2inv : Fin n → Fin n → Fin n → ℝ := fun a i p ↦
    dirDeriv (b a) (dirDeriv (b a) (fun y ↦ (hessMat b u y)⁻¹ i p)) x
  let f2 : Fin n → Fin n → ℝ := fun i p ↦ dirDeriv (b i) (dirDeriv (b p) f) x
  have hT1 :
      (∑ a, ∑ i, ∑ j, ∑ k, ∑ p, ∑ q, ∑ r,
        dirDeriv (b a) (dirDeriv (b a) (G i j k p q r)) x * H i j k p q r x) =
      3 * (∑ i, ∑ p, (M i p) ^ 2) - 3 * (∑ i, ∑ p, f2 i p * M i p) + 6 * Q := by
    have hG2 : ∀ a i j k p q r,
        dirDeriv (b a) (dirDeriv (b a) (G i j k p q r)) x =
        d2inv a i p * (if j = q then 1 else 0) * (if k = r then 1 else 0) +
        (if i = p then 1 else 0) * d2inv a j q * (if k = r then 1 else 0) +
        (if i = p then 1 else 0) * (if j = q then 1 else 0) * d2inv a k r +
        2 * u3 i p a * u3 j q a * (if k = r then 1 else 0) +
        2 * u3 i p a * (if j = q then 1 else 0) * u3 k r a +
        2 * (if i = p then 1 else 0) * u3 j q a * u3 k r a := fun a i j k p q r ↦ by
      dsimp only [G, d2inv]
      rw [dirDeriv_dirDeriv_mul ((hcd_inv i p).mul (hcd_inv j q)) (hcd_inv k r),
        dirDeriv_dirDeriv_mul (hcd_inv i p) (hcd_inv j q),
        dirDeriv_mul ((hcd_inv i p).differentiableAt (by norm_num))
          ((hcd_inv j q).differentiableAt (by norm_num)),
        hd_inv a i p, hd_inv a j q, hd_inv a k r, hinv_id,
        Matrix.one_apply, Matrix.one_apply, Matrix.one_apply]
      ring
    simp_rw [hG2]
    exact calabi_term1_sum d2inv u3 f2 hu3_12 hu3_23 fun i p ↦ by
      rw [dirDeriv_dirDeriv_hessMat_inv_at_id hu4 hid hpde i p]
      congr 1; dsimp only [u3]; rw [Finset.sum_comm]
  have hT2 :
      2 * (∑ a, ∑ i, ∑ j, ∑ k, ∑ p, ∑ q, ∑ r,
        dirDeriv (b a) (G i j k p q r) x * dirDeriv (b a) (H i j k p q r) x) =
      -12 * (∑ i, ∑ j, ∑ k, ∑ a, ∑ c, u3 i j k * u3 k a c * u4 i j a c) := by
    have hGH : ∀ a i j k p q r,
        dirDeriv (b a) (G i j k p q r) x * dirDeriv (b a) (H i j k p q r) x =
        -(u3 i p a * (if j = q then 1 else 0) * (if k = r then 1 else 0) * u4 i j k a * u3 p q r) -
        u3 i p a * (if j = q then 1 else 0) * (if k = r then 1 else 0) * u3 i j k * u4 p q r a -
        (if i = p then 1 else 0) * u3 j q a * (if k = r then 1 else 0) * u4 i j k a * u3 p q r -
        (if i = p then 1 else 0) * u3 j q a * (if k = r then 1 else 0) * u3 i j k * u4 p q r a -
        (if i = p then 1 else 0) * (if j = q then 1 else 0) * u3 k r a * u4 i j k a * u3 p q r -
        (if i = p then 1 else 0) * (if j = q then 1 else 0) * u3 k r a * u3 i j k * u4 p q r a :=
      fun a i j k p q r ↦ by
        dsimp only [G, H]
        rw [dirDeriv_mul (((hcd_inv i p).mul (hcd_inv j q)).differentiableAt (by norm_num))
            ((hcd_inv k r).differentiableAt (by norm_num)),
          dirDeriv_mul ((hcd_inv i p).differentiableAt (by norm_num))
            ((hcd_inv j q).differentiableAt (by norm_num)),
          dirDeriv_mul ((hcd_u3 i j k).differentiableAt (by norm_num))
            ((hcd_u3 p q r).differentiableAt (by norm_num)),
          hd_inv a i p, hd_inv a j q, hd_inv a k r, hinv_id,
          Matrix.one_apply, Matrix.one_apply, Matrix.one_apply]
        change _ * (u4 i j k a * u3 p q r + u3 i j k * u4 p q r a) = _
        ring
    simp_rw [hGH]
    exact calabi_term2_sum u3 u4 hu3_12 hu3_23 hu4_12 hu4_23
  have hT3 :
      (∑ a, ∑ i, ∑ j, ∑ k, ∑ p, ∑ q, ∑ r,
        G i j k p q r x * dirDeriv (b a) (dirDeriv (b a) (H i j k p q r)) x) =
      2 * (∑ i, ∑ j, ∑ k, ∑ a, (u4 i j k a) ^ 2) +
      2 * (∑ i, ∑ j, ∑ k, dirDeriv (b i) (dirDeriv (b j) (dirDeriv (b k) f)) x * u3 i j k) +
      6 * (∑ i, ∑ j, ∑ k, ∑ a, ∑ c, u3 i j k * u3 k a c * u4 i j a c) -
      4 * Q := by
    have hcol : ∀ a i j k,
        (∑ p, ∑ q, ∑ r, G i j k p q r x * dirDeriv (b a) (dirDeriv (b a) (H i j k p q r)) x) =
        2 * (u4 i j k a) ^ 2 +
          2 * (u3 i j k * dirDeriv (b a) (dirDeriv (b a)
            (dirDeriv (b i) (dirDeriv (b j) (dirDeriv (b k) u)))) x) := fun a i j k ↦ by
      dsimp only [G, H]
      rw [hinv_id]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · rw [Finset.sum_eq_single k]
          · simp only [Matrix.one_apply_eq, one_mul]
            rw [dirDeriv_dirDeriv_mul (hcd_u3 i j k) (hcd_u3 i j k)]
            change _ * u3 i j k + 2 * u4 i j k a * u4 i j k a + u3 i j k * _ = _
            ring
          · intro r _ hrk; simp [Matrix.one_apply_ne (Ne.symm hrk)]
          · intro hk; exact absurd (Finset.mem_univ k) hk
        · intro q _ hqj; simp [Matrix.one_apply_ne (Ne.symm hqj)]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · intro p _ hpi; simp [Matrix.one_apply_ne (Ne.symm hpi)]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp_rw [hcol, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hu4_comm :
        (∑ a, ∑ i, ∑ j, ∑ k, (u4 i j k a) ^ 2) = ∑ i, ∑ j, ∑ k, ∑ a, (u4 i j k a) ^ 2 := by
      calc ∑ a, ∑ i, ∑ j, ∑ k, (u4 i j k a) ^ 2
          = ∑ i, ∑ a, ∑ j, ∑ k, _ := Finset.sum_comm
        _ = ∑ i, ∑ j, ∑ a, ∑ k, _ := Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        _ = ∑ i, ∑ j, ∑ k, ∑ a, _ :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
    have hu5_sum :
        (∑ a, ∑ i, ∑ j, ∑ k, u3 i j k * dirDeriv (b a) (dirDeriv (b a)
          (dirDeriv (b i) (dirDeriv (b j) (dirDeriv (b k) u)))) x) =
        ∑ i, ∑ j, ∑ k, u3 i j k *
          (∑ a, dirDeriv (b i) (dirDeriv (b j) (dirDeriv (b k)
            (dirDeriv (b a) (dirDeriv (b a) u)))) x) := by
      have hswap : ∀ a i j k,
          dirDeriv (b a) (dirDeriv (b a) (dirDeriv (b i) (dirDeriv (b j) (dirDeriv (b k) u)))) x =
          dirDeriv (b i) (dirDeriv (b j) (dirDeriv (b k) (dirDeriv (b a) (dirDeriv (b a) u)))) x :=
        fun a i j k ↦ by
          have hstep1 : (fun y ↦ dirDeriv (b a) (dirDeriv (b i) (dirDeriv (b j)
              (dirDeriv (b k) u))) y) =ᶠ[𝓝 x]
              fun y ↦ dirDeriv (b i) (dirDeriv (b j) (dirDeriv (b k) (dirDeriv (b a) u))) y :=
            (hu.eventually (by simp)).mono fun y hy ↦ by
              have h1 := dirDeriv_comm (v := b a) (w := b i)
                (f := dirDeriv (b j) (dirDeriv (b k) u))
                (contDiffAt_dirDeriv (r := 2) (contDiffAt_dirDeriv (r := 3)
                  (hy.of_le (by norm_num))))
              have h2 : (fun z ↦ dirDeriv (b a) (dirDeriv (b j) (dirDeriv (b k) u)) z) =ᶠ[𝓝 y]
                  fun z ↦ dirDeriv (b j) (dirDeriv (b a) (dirDeriv (b k) u)) z :=
                (hy.eventually (by simp)).mono fun z hz ↦
                  dirDeriv_comm (contDiffAt_dirDeriv (r := 2) (hz.of_le (by norm_num)))
              have h3 : (fun z ↦ dirDeriv (b a) (dirDeriv (b k) u) z) =ᶠ[𝓝 y]
                  fun z ↦ dirDeriv (b k) (dirDeriv (b a) u) z :=
                (hy.eventually (by simp)).mono fun z hz ↦ dirDeriv_comm (hz.of_le (by norm_num))
              dsimp only
              rw [h1, dirDeriv_congr_of_eventuallyEq h2]
              exact dirDeriv_congr_of_eventuallyEq (h3.eventually_nhds.mono fun z hz ↦
                dirDeriv_congr_of_eventuallyEq hz)
          rw [dirDeriv_congr_of_eventuallyEq hstep1]
          have h1 := dirDeriv_comm (v := b a) (w := b i)
            (f := dirDeriv (b j) (dirDeriv (b k) (dirDeriv (b a) u)))
            (contDiffAt_dirDeriv (r := 2) (contDiffAt_dirDeriv (r := 3)
              (contDiffAt_dirDeriv (r := 4) (hu.of_le (by norm_num)))))
          have h2 : (fun y ↦ dirDeriv (b a) (dirDeriv (b j) (dirDeriv (b k)
              (dirDeriv (b a) u))) y) =ᶠ[𝓝 x]
              fun y ↦ dirDeriv (b j) (dirDeriv (b a) (dirDeriv (b k) (dirDeriv (b a) u))) y :=
            (hu.eventually (by simp)).mono fun y hy ↦
              dirDeriv_comm (contDiffAt_dirDeriv (r := 2) (contDiffAt_dirDeriv (r := 3)
                (hy.of_le (by norm_num))))
          have h3 : (fun y ↦ dirDeriv (b a) (dirDeriv (b k) (dirDeriv (b a) u)) y) =ᶠ[𝓝 x]
              fun y ↦ dirDeriv (b k) (dirDeriv (b a) (dirDeriv (b a) u)) y :=
            (hu.eventually (by simp)).mono fun y hy ↦
              dirDeriv_comm (contDiffAt_dirDeriv (r := 2) (hy.of_le (by norm_num)))
          rw [h1, dirDeriv_congr_of_eventuallyEq h2]
          exact dirDeriv_congr_of_eventuallyEq (h3.eventually_nhds.mono fun y hy ↦
            dirDeriv_congr_of_eventuallyEq hy)
      have hswap_sum :
          (∑ a, ∑ i, ∑ j, ∑ k, u3 i j k * dirDeriv (b a) (dirDeriv (b a)
            (dirDeriv (b i) (dirDeriv (b j) (dirDeriv (b k) u)))) x) =
          ∑ a, ∑ i, ∑ j, ∑ k, u3 i j k * dirDeriv (b i) (dirDeriv (b j)
            (dirDeriv (b k) (dirDeriv (b a) (dirDeriv (b a) u)))) x :=
        Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [hswap a i j k]
      rw [hswap_sum]
      calc ∑ a, ∑ i, ∑ j, ∑ k, u3 i j k *
              dirDeriv (b i) (dirDeriv (b j) (dirDeriv (b k) (dirDeriv (b a) (dirDeriv (b a) u)))) x
          = ∑ i, ∑ a, ∑ j, ∑ k, _ := Finset.sum_comm
        _ = ∑ i, ∑ j, ∑ a, ∑ k, _ := Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        _ = ∑ i, ∑ j, ∑ k, ∑ a, _ :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum ..).symm
    rw [hu4_comm, hu5_sum]
    have hma3 : ∀ i j k : Fin n,
        ∑ a : Fin n,
          dirDeriv (b i) (dirDeriv (b j) (dirDeriv (b k) (dirDeriv (b a) (dirDeriv (b a) u)))) x =
        dirDeriv (b i) (dirDeriv (b j) (dirDeriv (b k) f)) x +
          (∑ a, ∑ c, u3 i a c * u4 j k a c) +
          (∑ a, ∑ c, u3 k a c * u4 i j a c) +
          (∑ a, ∑ c, u3 j a c * u4 i k a c) -
          2 * ∑ a, ∑ c, ∑ d, u3 k a c * u3 j c d * u3 i d a := fun i j k ↦ by
      have h := mongeAmpere_third_deriv_id b hu hid hpde (b k) (b j) (b i)
      rw [h]
      have h4_eq : ∀ p q a c,
          dirDeriv (b p) (dirDeriv (b q) (dirDeriv (b a) (dirDeriv (b c) u))) x = u4 p q a c :=
        fun p q a c ↦ by
          have h1 : dirDeriv (b p) (dirDeriv (b q) (dirDeriv (b a) (dirDeriv (b c) u))) x =
              u4 q a c p := rfl
          rw [h1, hu4_34 q a c p, hu4_23 q a p c, hu4_12 q p a c]
      simp_rw [h4_eq]; rfl
    simp_rw [hma3]
    let f3 : Fin n → Fin n → Fin n → ℝ := fun i j k ↦
      dirDeriv (b i) (dirDeriv (b j) (dirDeriv (b k) f)) x
    have hsum3 := calabi_term3_sum u3 f3 u4 hu3_12 hu3_23
    dsimp only [f3, Q] at hsum3 ⊢
    rw [hsum3]; ring
  rw [hT1, hT2, hT3]; ring

/-- Calabi's elliptic lower bound on `∑_a ∂_a² (calabiS u) x` at a point where `hessMat = 1`,
allowing a linear-in-`D³ u` term in `D³ f` (handling both pure Monge–Ampère and Cheng–Yau PDEs). -/
theorem calabi_laplacian_lower_bound_at_id (hn : 1 ≤ n) {u f : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 5 u x) (hid : hessMat (stdBasis n) u x = 1)
    (hpde : (fun y ↦ Real.log (fderiv ℝ (∇ u) y).det) =ᶠ[𝓝 x] f)
    {K₀ F₂ F₃ : ℝ} (_hK₀ : 0 ≤ K₀) (_hF₂ : 0 ≤ F₂) (_hF₃ : 0 ≤ F₃)
    (hf2 : ∀ i p : Fin n, |dirDeriv (stdBasis n i) (dirDeriv (stdBasis n p) f) x| ≤ F₂)
    (hf3 : ∀ i j k : Fin n,
      |dirDeriv (stdBasis n i) (dirDeriv (stdBasis n j) (dirDeriv (stdBasis n k) f)) x| ≤
        K₀ * |dirDeriv (stdBasis n i) (dirDeriv (stdBasis n j) (dirDeriv (stdBasis n k) u)) x| +
          F₃) :
    (1 / (4 * (n : ℝ))) * (calabiS u x) ^ 2 - (2 * K₀ + 1) * calabiS u x -
      9 * (n : ℝ) ^ 2 * F₂ ^ 2 - (n : ℝ) ^ 3 * F₃ ^ 2 ≤
    ∑ a : Fin n, dirDeriv (stdBasis n a) (dirDeriv (stdBasis n a) (calabiS u)) x := by
  set b := stdBasis n
  let u3 : Fin n → Fin n → Fin n → ℝ := fun i j k ↦
    dirDeriv (b i) (dirDeriv (b j) (dirDeriv (b k) u)) x
  let u4 : Fin n → Fin n → Fin n → Fin n → ℝ := fun i j k a ↦
    dirDeriv (b a) (dirDeriv (b i) (dirDeriv (b j) (dirDeriv (b k) u))) x
  let M : Fin n → Fin n → ℝ := fun i p ↦ ∑ j : Fin n, ∑ k : Fin n, u3 i j k * u3 p j k
  have hu3 : ContDiffAt ℝ 3 u x := hu.of_le (by norm_num)
  have hu3_12 : ∀ i j k, u3 i j k = u3 j i k := fun i j k ↦
    dirDeriv_comm (contDiffAt_dirDeriv (r := 2) (hu3.of_le (by norm_num)))
  have hu3_23 : ∀ i j k, u3 i j k = u3 i k j := fun i j k ↦
    dirDeriv_congr_of_eventuallyEq ((hu.eventually (by simp)).mono fun y hy ↦
      dirDeriv_comm (hy.of_le (by norm_num)))
  have hu4_12 : ∀ i j k a, u4 i j k a = u4 j i k a := fun i j k a ↦
    dirDeriv_congr_of_eventuallyEq ((hu.eventually (by simp)).mono fun y hy ↦
      dirDeriv_comm (contDiffAt_dirDeriv (r := 2) (hy.of_le (by norm_num))))
  have hu4_23 : ∀ i j k a, u4 i j k a = u4 i k j a := fun i j k a ↦
    dirDeriv_congr_of_eventuallyEq ((hu.eventually (by simp)).mono fun y hy ↦
      dirDeriv_congr_of_eventuallyEq ((hy.eventually (by simp)).mono fun z hz ↦
        dirDeriv_comm (hz.of_le (by norm_num))))
  have hid_eq := dirDeriv_dirDeriv_calabiS_at_id hu hid hpde
  have hsq_comp := calabi_square_completion u3 u4 hu3_12 hu3_23 hu4_12 hu4_23
  have hS_tr : calabiS u x = ∑ i : Fin n, M i i := by
    rw [calabiS_at_id hid]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ by dsimp only [M, u3]; ring
  have hM_ge_S2 : (calabiS u x) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, ∑ p : Fin n, (M i p) ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun _ ↦ (1 : ℝ)) (fun i ↦ M i i)
    have h1 : (∑ i : Fin n, (1 : ℝ) * M i i) ^ 2 = (calabiS u x) ^ 2 := by
      rw [hS_tr]; simp
    have h2 : ∑ _i : Fin n, (1 : ℝ) ^ 2 = (n : ℝ) := by simp
    have h3 : ∑ i : Fin n, (M i i) ^ 2 ≤ ∑ i : Fin n, ∑ p : Fin n, (M i p) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦
        Finset.single_le_sum (f := fun p ↦ (M i p) ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    rw [h1, h2] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg n))
  have hF2_bound :
      3 * (∑ i : Fin n, ∑ p : Fin n, dirDeriv (b i) (dirDeriv (b p) f) x * M i p) ≤
      (1 / 4) * (∑ i : Fin n, ∑ p : Fin n, (M i p) ^ 2) + 9 * (n : ℝ) ^ 2 * F₂ ^ 2 := by
    have hpt : ∀ i p : Fin n,
        3 * (dirDeriv (b i) (dirDeriv (b p) f) x * M i p) ≤
          (1 / 4) * (M i p) ^ 2 + 9 * F₂ ^ 2 := fun i p ↦ by
      have hsq : 0 ≤ ((1 / 2) * M i p - 3 * dirDeriv (b i) (dirDeriv (b p) f) x) ^ 2 :=
        sq_nonneg _
      have hf2_sq : (dirDeriv (b i) (dirDeriv (b p) f) x) ^ 2 ≤ F₂ ^ 2 := by
        have h := hf2 i p
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h 2
      nlinarith
    calc 3 * ∑ i, ∑ p, dirDeriv (b i) (dirDeriv (b p) f) x * M i p
        = ∑ i, ∑ p, 3 * (dirDeriv (b i) (dirDeriv (b p) f) x * M i p) := by
          simp_rw [Finset.mul_sum]
      _ ≤ ∑ i : Fin n, ∑ p : Fin n, ((1 / 4) * (M i p) ^ 2 + 9 * F₂ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun p _ ↦ hpt i p
      _ = (1 / 4) * (∑ i, ∑ p, (M i p) ^ 2) + 9 * (n : ℝ) ^ 2 * F₂ ^ 2 := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          ring
  have hF3_bound :
      -((2 * K₀ + 1) * calabiS u x + (n : ℝ) ^ 3 * F₃ ^ 2) ≤
      2 * ∑ i, ∑ j, ∑ k, dirDeriv (b i) (dirDeriv (b j) (dirDeriv (b k) f)) x * u3 i j k := by
    have hpt : ∀ i j k : Fin n,
        -((2 * K₀ + 1) * (u3 i j k) ^ 2 + F₃ ^ 2) ≤
          2 * (dirDeriv (b i) (dirDeriv (b j) (dirDeriv (b k) f)) x * u3 i j k) := fun i j k ↦ by
      have habs :
          |dirDeriv (b i) (dirDeriv (b j) (dirDeriv (b k) f)) x * u3 i j k| ≤
            K₀ * (u3 i j k) ^ 2 + F₃ * |u3 i j k| := by
        rw [abs_mul]
        calc |dirDeriv (b i) (dirDeriv (b j) (dirDeriv (b k) f)) x| * |u3 i j k|
            ≤ (K₀ * |u3 i j k| + F₃) * |u3 i j k| :=
              mul_le_mul_of_nonneg_right (hf3 i j k) (abs_nonneg _)
          _ = K₀ * |u3 i j k| ^ 2 + F₃ * |u3 i j k| := by ring
          _ = K₀ * (u3 i j k) ^ 2 + F₃ * |u3 i j k| := by rw [sq_abs]
      have ham : 2 * (F₃ * |u3 i j k|) ≤ (u3 i j k) ^ 2 + F₃ ^ 2 := by
        have h := sq_nonneg (|u3 i j k| - F₃)
        rw [sub_sq, sq_abs] at h
        linarith
      have hlow := (abs_le.mp habs).1
      linarith
    calc -((2 * K₀ + 1) * calabiS u x + (n : ℝ) ^ 3 * F₃ ^ 2)
        = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, -((2 * K₀ + 1) * (u3 i j k) ^ 2 + F₃ ^ 2) := by
          rw [calabiS_at_id hid]
          simp_rw [neg_add, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp only [u3]; ring
      _ ≤ ∑ i, ∑ j, ∑ k,
            2 * (dirDeriv (b i) (dirDeriv (b j) (dirDeriv (b k) f)) x * u3 i j k) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            Finset.sum_le_sum fun k _ ↦ hpt i j k
      _ = 2 * ∑ i, ∑ j, ∑ k,
            dirDeriv (b i) (dirDeriv (b j) (dirDeriv (b k) f)) x * u3 i j k := by
          simp_rw [← Finset.mul_sum]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h14 : (1 / (4 * (n : ℝ))) * (calabiS u x) ^ 2 ≤
      (1 / 4) * (∑ i, ∑ p, (M i p) ^ 2) := by
    have hdiv := mul_le_mul_of_nonneg_left hM_ge_S2
      (div_nonneg (by norm_num : (0 : ℝ) ≤ 1) (mul_pos (by norm_num : (0 : ℝ) < 4) hn_pos).le)
    have hrhs : (1 / (4 * (n : ℝ))) * ((n : ℝ) * ∑ i, ∑ p, (M i p) ^ 2) =
        (1 / 4) * (∑ i, ∑ p, (M i p) ^ 2) := by
      field_simp [hn_pos.ne']
    linarith
  dsimp only [b, u3, u4, M] at hid_eq hsq_comp hF2_bound hF3_bound h14 ⊢
  linarith

end CalabiLaplacian

end TauCeti
