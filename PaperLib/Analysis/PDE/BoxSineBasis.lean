module

public import PaperLib.Analysis.PDE.RectangleSpectrum

import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Fourier.SineSeries
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
import TauCeti.Analysis.InnerProductSpace.L2.Product
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Order.Northcott.Enumeration

/-!
# Canonical Dirichlet Sine Hilbert Basis on Open Coordinate Boxes

This module constructs and characterizes the canonical $L^2$-orthonormal Dirichlet sine
`HilbertBasis` on an arbitrary $d$-dimensional open coordinate box
$Q = \prod_{i \in \iota} (a_i, b_i) \subset \mathbb{R}^\iota$, building directly on the product
sine modes and spectral calculus of `PaperLib.Analysis.PDE.RectangleSpectrum`.

## Main declarations

* `TauCeti.PDE.volume_openBox`, `TauCeti.PDE.norm_const_lp_openBox`: exact Lebesgue volume
  $\prod_i (b_i - a_i)$ of an open coordinate box and the exact $L^2(Q)$ norm
  $|c| \sqrt{\prod_i (b_i - a_i)}$ of a constant function.
* `TauCeti.PDE.memLp_normalizedBoxSineMode`, `TauCeti.PDE.openBoxSineModeLp`,
  `TauCeti.PDE.coeFn_openBoxSineModeLp`, `TauCeti.PDE.orthonormal_openBoxSineModeLp`,
  `TauCeti.PDE.orthogonal_span_range_openBoxSineModeLp_eq_bot`: the $L^2(Q)$-normalized product
  sine modes indexed by $k : \iota \to \mathbb{N}$ (frequencies $k_i + 1 \ge 1$), their
  orthonormality, and their completeness.
* `TauCeti.PDE.openBoxSineHilbertBasis`, `TauCeti.PDE.openBoxSineHilbertBasis_apply`,
  `TauCeti.PDE.coeFn_openBoxSineHilbertBasis`,
  `TauCeti.PDE.openBoxSineHilbertBasis_repr_eq_setIntegral`: the canonical Dirichlet sine
  `HilbertBasis (ι → ℕ) ℝ (Lp ℝ 2 (volume.restrict (openBox a b)))` and its integral
  representation of Fourier sine coefficients.
* `TauCeti.PDE.openBoxDirichletEigenvalue`, `TauCeti.PDE.openBoxDirichletEigenvalue_pos`,
  `TauCeti.PDE.openBoxDirichletEigenvalue_zero_pi_finTwo`,
  `TauCeti.PDE.exists_w1p0_openBoxSineHilbertBasis`: the indexed Dirichlet eigenvalues
  $\lambda_k = \sum_i ((k_i + 1)\pi / (b_i - a_i))^2$, a concrete witness on $(0, \pi)^2$, and the
  weak $H^1_0(Q)$ eigenfunction pairing for every basis mode.
* `TauCeti.PDE.finite_setOf_openBoxDirichletEigenvalue_le`,
  `TauCeti.PDE.exists_openBoxSineHilbertBasis_nat_monotone`: finiteness of sublevel sets of box
  eigenvalues and monotone $\mathbb{N}$-enumeration of the Dirichlet sine Hilbert basis.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace _root_.MeasureTheory Set
open scoped ENNReal InnerProductSpace Real

/-! ### Volume and constant-function $L^2$ norm on open coordinate boxes -/

section OpenBoxVolume

variable {ι : Type*} [Fintype ι]

/-- The Lebesgue volume of an open coordinate box $\prod_{i \in \iota} (a_i, b_i)$ with
$a_i \le b_i$ equals $\prod_{i \in \iota} (b_i - a_i)$. -/
theorem volume_openBox {a b : ι → ℝ} (hab : ∀ i, a i ≤ b i) :
    volume (openBox a b : Set (EuclideanSpace ℝ ι)) =
      ENNReal.ofReal (∏ i : ι, (b i - a i)) := by
  have hpre : (MeasurableEquiv.toLp 2 (ι → ℝ)).symm ⁻¹' (univ.pi fun i ↦ Ioo (a i) (b i)) =
      (openBox a b : Set (EuclideanSpace ℝ ι)) := by ext x; simp
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp ι
  rw [← hpre, hmp.measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet,
    volume_pi_pi]
  simp_rw [Real.volume_Ioo]
  rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ sub_nonneg.2 (hab i)]

/-- Exact $L^2(Q)$ norm of a constant function $c$ on `TauCeti.PDE.openBox a b`:
$\|c\|_{L^2(Q)} = |c| \sqrt{\prod_{i \in \iota} (b_i - a_i)}$. -/
theorem norm_const_lp_openBox {a b : ι → ℝ} (hab : ∀ i, a i ≤ b i) (c : ℝ)
    (f : Lp ℝ 2 (volume.restrict (openBox a b : Set (EuclideanSpace ℝ ι))))
    (hf : ⇑f =ᵐ[volume.restrict (openBox a b : Set (EuclideanSpace ℝ ι))] fun _ ↦ c) :
    ‖f‖ = |c| * Real.sqrt (∏ i : ι, (b i - a i)) := by
  have hprod : 0 ≤ ∏ i : ι, (b i - a i) := Finset.prod_nonneg fun i _ ↦ sub_nonneg.2 (hab i)
  refine (sq_eq_sq₀ (norm_nonneg f) (by positivity)).1 ?_
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hint : ∫ x in (openBox a b : Set (EuclideanSpace ℝ ι)), inner ℝ (f x) (f x) =
      ∫ _ in (openBox a b : Set (EuclideanSpace ℝ ι)), c ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hf] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, sq]
  rw [hint, setIntegral_const, smul_eq_mul, Measure.real, volume_openBox hab,
    ENNReal.toReal_ofReal hprod, mul_pow, sq_abs, Real.sq_sqrt hprod, mul_comm]

end OpenBoxVolume

/-! ### Canonical Dirichlet sine Hilbert basis on open coordinate boxes -/

section OpenBoxHilbertBasis

variable {ι : Type*} [Fintype ι]

/-- Every normalized product sine mode belongs to $L^2(\prod_i (a_i, b_i))$ when $a_i < b_i$. -/
theorem memLp_normalizedBoxSineMode {a b : ι → ℝ} (hab : ∀ i, a i < b i) (k : ι → ℕ) :
    MemLp (normalizedBoxSineMode a b k) 2
      (volume.restrict (openBox a b : Set (EuclideanSpace ℝ ι))) := by
  have : IsFiniteMeasure (volume.restrict (openBox a b : Set (EuclideanSpace ℝ ι))) :=
    isFiniteMeasure_restrict.2 (by
      rw [volume_openBox fun i ↦ (hab i).le]; exact ENNReal.ofReal_ne_top)
  refine MemLp.of_bound (contDiff_normalizedBoxSineMode a b k).continuous.aestronglyMeasurable
    (∏ i : ι, Real.sqrt (2 / (b i - a i))) (Eventually.of_forall fun x ↦ ?_)
  have hnonneg : 0 ≤ ∏ i : ι, Real.sqrt (2 / (b i - a i)) :=
    Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  rw [Real.norm_eq_abs, normalizedBoxSineMode_apply, abs_mul, abs_of_nonneg hnonneg]
  refine mul_le_of_le_one_right hnonneg ?_
  rw [boxSineMode_apply, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun _ _ ↦ Real.abs_sin_le_one _

/-- The $k$-th normalized Dirichlet sine mode in $L^2(\prod_i (a_i, b_i))$, with mode frequency
$k_i + 1 \ge 1$ in each coordinate $i \in \iota$. -/
def openBoxSineModeLp {a b : ι → ℝ} (hab : ∀ i, a i < b i) (k : ι → ℕ) :
    Lp ℝ 2 (volume.restrict (openBox a b : Set (EuclideanSpace ℝ ι))) :=
  (memLp_normalizedBoxSineMode hab (fun i ↦ k i + 1)).toLp
    (normalizedBoxSineMode a b (fun i ↦ k i + 1))

/-- Definitional expansion of `TauCeti.PDE.openBoxSineModeLp`. -/
theorem openBoxSineModeLp_def {a b : ι → ℝ} (hab : ∀ i, a i < b i) (k : ι → ℕ) :
    openBoxSineModeLp hab k =
      (memLp_normalizedBoxSineMode hab (fun i ↦ k i + 1)).toLp
        (normalizedBoxSineMode a b (fun i ↦ k i + 1)) := (rfl)

/-- Almost-everywhere representative of `TauCeti.PDE.openBoxSineModeLp`. -/
theorem coeFn_openBoxSineModeLp {a b : ι → ℝ} (hab : ∀ i, a i < b i) (k : ι → ℕ) :
    ⇑(openBoxSineModeLp hab k) =ᵐ[volume.restrict (openBox a b : Set (EuclideanSpace ℝ ι))]
      normalizedBoxSineMode a b (fun i ↦ k i + 1) :=
  (memLp_normalizedBoxSineMode hab (fun i ↦ k i + 1)).coeFn_toLp

/-- The normalized product sine modes `TauCeti.PDE.openBoxSineModeLp` form an orthonormal family in
$L^2(\prod_i (a_i, b_i))$. -/
theorem orthonormal_openBoxSineModeLp {a b : ι → ℝ} (hab : ∀ i, a i < b i) :
    Orthonormal ℝ (openBoxSineModeLp hab) := by
  classical
  rw [orthonormal_iff_ite]
  intro k k'
  rw [L2.inner_def]
  have hint : ∫ x in (openBox a b : Set (EuclideanSpace ℝ ι)),
      inner ℝ (openBoxSineModeLp hab k x) (openBoxSineModeLp hab k' x) =
      ∫ x in (openBox a b : Set (EuclideanSpace ℝ ι)),
        normalizedBoxSineMode a b (fun i ↦ k i + 1) x *
          normalizedBoxSineMode a b (fun i ↦ k' i + 1) x := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_openBoxSineModeLp hab k, coeFn_openBoxSineModeLp hab k'] with x hx hx'
    rw [hx, hx', RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hint]
  by_cases hkk' : k = k'
  · subst hkk'
    rw [ite_eq_left rfl]
    simp_rw [← sq]
    exact setIntegral_sq_normalizedBoxSineMode hab (fun _ ↦ Nat.succ_pos _)
  · rw [ite_eq_right hkk']
    refine setIntegral_normalizedBoxSineMode_mul_eq_zero hab
      (fun _ ↦ Nat.succ_pos _) (fun _ ↦ Nat.succ_pos _) ?_
    exact fun h ↦ hkk' (funext fun i ↦ Nat.succ.inj (congrFun h i))

private lemma mp_toLp_symm_openBox (a b : ι → ℝ) :
    MeasurePreserving (MeasurableEquiv.toLp 2 (ι → ℝ)).symm
      (volume.restrict (openBox a b : Set (EuclideanSpace ℝ ι)))
      (Measure.pi fun i : ι ↦ volume.restrict (Ioo (a i) (b i))) := by
  have hpre : (MeasurableEquiv.toLp 2 (ι → ℝ)).symm ⁻¹' (univ.pi fun i ↦ Ioo (a i) (b i)) =
      (openBox a b : Set (EuclideanSpace ℝ ι)) := by ext x; simp
  rw [← Measure.restrict_pi_pi, ← volume_pi, ← hpre]
  exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp ι).restrict_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)

private def sineHilbertBasis1D {a b : ℝ} (hab : a < b) :
    {B : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ioo a b))) //
      ∀ m, ⇑(B m) =ᵐ[volume.restrict (Ioo a b)] fun t ↦ Real.sqrt (2 / (b - a)) *
        Real.sin (((m + 1 : ℕ) : ℝ) * π * (t - a) / (b - a))} := by
  have hba : 0 < b - a := sub_pos.2 hab
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.2 (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  let fn : ℕ → ℝ → ℝ := fun m t ↦ Real.sqrt (2 / (b - a)) *
    Real.sin (((m + 1 : ℕ) : ℝ) * π * (t - a) / (b - a))
  have hm : ∀ m, MemLp (fn m) 2 (volume.restrict (Ioo a b)) := fun m ↦
    MemLp.of_bound (by fun_prop) |Real.sqrt (2 / (b - a))| (Eventually.of_forall fun t ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
  refine ⟨HilbertBasis.mkOfOrthogonalEqBot (v := fun m ↦ (hm m).toLp (fn m)) ?_ ?_, fun m ↦ by
    rw [HilbertBasis.coe_mkOfOrthogonalEqBot]; exact (hm m).coeFn_toLp⟩
  · rw [orthonormal_iff_ite]; intro m n; rw [L2.inner_def]
    have hcongr : ∫ t in Ioo a b, inner ℝ ((hm m).toLp (fn m) t) ((hm n).toLp (fn n) t) =
        (2 / (b - a)) * ∫ t in Ioo a b,
          Real.sin (((m + 1 : ℕ) : ℝ) * π * (t - a) / (b - a)) *
            Real.sin (((n + 1 : ℕ) : ℝ) * π * (t - a) / (b - a)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [(hm m).coeFn_toLp, (hm n).coeFn_toLp] with t h1 h2
      rw [RCLike.inner_apply, conj_trivial, h1, h2]; dsimp only [fn]
      linear_combination (Real.sin (((m + 1 : ℕ) : ℝ) * π * (t - a) / (b - a)) *
        Real.sin (((n + 1 : ℕ) : ℝ) * π * (t - a) / (b - a))) *
        Real.mul_self_sqrt (div_nonneg zero_le_two hba.le)
    rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
    let g : ℝ → ℝ := fun θ ↦ Real.sin (((m + 1 : ℕ) : ℝ) * θ) * Real.sin (((n + 1 : ℕ) : ℝ) * θ)
    have hrew : (fun t : ℝ ↦ Real.sin (((m + 1 : ℕ) : ℝ) * π * (t - a) / (b - a)) *
        Real.sin (((n + 1 : ℕ) : ℝ) * π * (t - a) / (b - a))) =
        fun t : ℝ ↦ g ((π / (b - a)) * t + (-(π * a / (b - a)))) := by
      ext t; simp only [g]; congr 2 <;> field_simp [hba.ne'] <;> ring
    rw [hrew, intervalIntegral.integral_comp_mul_add g (div_ne_zero Real.pi_ne_zero hba.ne'),
      show π / (b - a) * a + -(π * a / (b - a)) = 0 by field_simp [hba.ne']; ring,
      show π / (b - a) * b + -(π * a / (b - a)) = π by field_simp [hba.ne']; ring, smul_eq_mul,
      show ∫ θ in (0 : ℝ)..π, g θ = if m = n then π / 2 else 0 by
        simpa [g, Nat.cast_succ] using TauCeti.integral_sin_succ_mul_sin_succ m n]
    by_cases hmn : m = n
    · subst hmn; simp only [↓reduceIte]; field_simp [hba.ne']
    · simp [hmn]
  · rw [Submodule.eq_bot_iff]; intro f hf
    have hf_oc : IntegrableOn f (Ioc a b) := by
      have hmem : MemLp f 2 (volume.restrict (Ioc a b)) := by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]; exact Lp.memLp f
      exact hmem.integrable one_le_two
    have h0 := TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero hf_oc fun k hk ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      have hin := (Submodule.mem_orthogonal _ _).1 hf _ (Submodule.subset_span ⟨m, rfl⟩)
      rw [L2.inner_def] at hin
      have hmul0 : Real.sqrt (2 / (b - a)) * ∫ t in Ioo a b,
          f t * Real.sin (((m + 1 : ℕ) : ℝ) * π * (t - a) / (b - a)) = 0 := by
        rw [← integral_const_mul]
        refine (integral_congr_ae ((hm m).coeFn_toLp.mono fun t ht ↦ ?_)).trans hin
        rw [RCLike.inner_apply, conj_trivial, ht]; dsimp only [fn]; ring
      rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
      exact (mul_eq_zero.1 hmul0).resolve_left (Real.sqrt_pos.2 (div_pos two_pos hba)).ne'
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h0
    exact Lp.ext (h0.trans (Lp.coeFn_zero ℝ 2 _).symm)

private def sineHilbertBasisFin :
    ∀ {n : ℕ} {a b : Fin n → ℝ}, (∀ m, a m < b m) →
      {B : HilbertBasis (Fin n → ℕ) ℝ
          (Lp ℝ 2 (Measure.pi fun m : Fin n ↦ volume.restrict (Ioo (a m) (b m)))) //
        ∀ k, ⇑(B k) =ᵐ[Measure.pi fun m : Fin n ↦ volume.restrict (Ioo (a m) (b m))]
          fun x ↦ ∏ m : Fin n, Real.sqrt (2 / (b m - a m)) *
            Real.sin (((k m + 1 : ℕ) : ℝ) * π * (x m - a m) / (b m - a m))}
  | 0, a, b, _ => by
      let μ := Measure.pi fun m : Fin 0 ↦ volume.restrict (Ioo (a m) (b m))
      have huniv : (univ : Set (Fin 0 → ℝ)) = {0} := by ext x; simp [Subsingleton.elim x 0]
      have hvol : μ {0} = 1 := by
        rw [← huniv, show (univ : Set (Fin 0 → ℝ)) = univ.pi fun _ ↦ univ by simp, Measure.pi_pi]
        simp
      have : IsFiniteMeasure μ := ⟨by rw [huniv, hvol]; exact ENNReal.one_lt_top⟩
      have hm : MemLp (fun _ : Fin 0 → ℝ ↦ (1 : ℝ)) 2 μ := memLp_const 1
      refine ⟨HilbertBasis.mkOfOrthogonalEqBot (v := fun _ : Fin 0 → ℕ ↦ hm.toLp _) ?_ ?_,
        fun _ ↦ by
          rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
          exact hm.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx]; simp⟩
      · rw [orthonormal_iff_ite]; intro k k'
        rw [Subsingleton.elim k k', ite_eq_left rfl, L2.inner_def]
        have hint : ∫ x, inner ℝ (hm.toLp _ x) (hm.toLp _ x) ∂μ = ∫ _ : Fin 0 → ℝ, (1 : ℝ) ∂μ :=
          integral_congr_ae (hm.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx]; simp)
        rw [hint, ← setIntegral_univ, huniv, integral_singleton]
        simp only [Measure.real, hvol, ENNReal.toReal_one, smul_eq_mul, mul_one]
      · rw [Submodule.eq_bot_iff]; intro f hf
        have hin := (Submodule.mem_orthogonal _ _).1 hf _ (Submodule.subset_span ⟨Fin.elim0, rfl⟩)
        rw [L2.inner_def] at hin
        have h0 : f 0 = 0 := by
          have hint : ∫ x, f x ∂μ = 0 :=
            (integral_congr_ae (hm.coeFn_toLp.mono fun x hx ↦ by
              rw [RCLike.inner_apply, conj_trivial, hx, mul_one])).trans hin
          rwa [← setIntegral_univ, huniv, integral_singleton, Measure.real, hvol,
            ENNReal.toReal_one, one_smul] at hint
        exact Lp.ext ((Lp.coeFn_zero ℝ 2 μ).mono fun x hx ↦ by
          rw [hx, Subsingleton.elim x 0]; exact h0)
  | n + 1, a, b, hab => by
      let μ₀ := volume.restrict (Ioo (a 0) (b 0))
      let μ' := Measure.pi fun m : Fin n ↦ volume.restrict (Ioo (a m.succ) (b m.succ))
      let μ := Measure.pi fun m : Fin (n + 1) ↦ volume.restrict (Ioo (a m) (b m))
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
      have hmp : MeasurePreserving e μ (μ₀.prod μ') := measurePreserving_piFinSuccAbove _ 0
      obtain ⟨B₀, hB₀⟩ := sineHilbertBasis1D (hab 0)
      obtain ⟨B', hB'⟩ := sineHilbertBasisFin (a := fun m ↦ a m.succ) (b := fun m ↦ b m.succ)
        (fun m ↦ hab m.succ)
      let U : Lp ℝ 2 (μ₀.prod μ') ≃ₗᵢ[ℝ] Lp ℝ 2 μ :=
        Lp.compMeasurePreservingₗᵢEquiv ℝ hmp hmp.symm (Eventually.of_forall e.apply_symm_apply)
      let Bprod := (B₀.prod B').mapₗᵢ U
      let eIdx : (Fin (n + 1) → ℕ) ≃ ℕ × (Fin n → ℕ) :=
        { toFun := fun k ↦ (k 0, fun m ↦ k m.succ)
          invFun := fun p ↦ Fin.cases p.1 p.2
          left_inv := fun k ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      let B := HilbertBasis.mk (Bprod.orthonormal.comp eIdx eIdx.injective)
        (by rw [eIdx.surjective.range_comp, Bprod.dense_span])
      refine ⟨B, fun k ↦ ?_⟩
      have hBk : B k = U ((B₀.prod B') (k 0, fun m ↦ k m.succ)) := by
        simp [B, Bprod, eIdx]
      rw [hBk]
      have h1 := (Measure.quasiMeasurePreserving_fst (μ := μ₀) (ν := μ')).tendsto_ae.eventually
        (hB₀ (k 0))
      have h2 := (Measure.quasiMeasurePreserving_snd (μ := μ₀) (ν := μ')).tendsto_ae.eventually
        (hB' (fun m ↦ k m.succ))
      have hprod := (HilbertBasis.coeFn_prod B₀ B' (k 0, fun m ↦ k m.succ)).trans (by
        filter_upwards [h1, h2] with p hp1 hp2; exact congrArg₂ (· * ·) hp1 hp2)
      filter_upwards [Lp.coeFn_compMeasurePreservingₗᵢEquiv ℝ hmp hmp.symm
          (Eventually.of_forall e.apply_symm_apply) ((B₀.prod B') (k 0, fun m ↦ k m.succ)),
        hmp.quasiMeasurePreserving.ae_eq_comp hprod] with x hx1 hx2
      change (U ((B₀.prod B') (k 0, fun m ↦ k m.succ))) x = _
      rw [hx1, hx2, Function.comp_apply, Fin.prod_univ_succ]; rfl

/-- **Completeness of the Dirichlet sine modes on an open coordinate box.** The orthogonal
complement of the span of `TauCeti.PDE.openBoxSineModeLp hab` in $L^2(\prod_i (a_i, b_i))$ is
trivial. -/
theorem orthogonal_span_range_openBoxSineModeLp_eq_bot {a b : ι → ℝ} (hab : ∀ i, a i < b i) :
    (Submodule.span ℝ (Set.range (openBoxSineModeLp hab)))ᗮ = ⊥ := by
  let σ := Fintype.equivFin ι
  let Φ : EuclideanSpace ℝ ι ≃ᵐ (Fin (Fintype.card ι) → ℝ) :=
    (MeasurableEquiv.toLp 2 (ι → ℝ)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card ι) ↦ ℝ) σ)
  have hmp_congr : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card ι) ↦ ℝ) σ)
      (Measure.pi fun i : ι ↦ volume.restrict (Ioo (a i) (b i)))
      (Measure.pi fun m : Fin (Fintype.card ι) ↦
        volume.restrict (Ioo (a (σ.symm m)) (b (σ.symm m)))) := by
    simpa only [Equiv.symm_apply_apply] using measurePreserving_piCongrLeft
      (μ := fun m : Fin (Fintype.card ι) ↦ volume.restrict (Ioo (a (σ.symm m)) (b (σ.symm m)))) σ
  have hmp : MeasurePreserving Φ (volume.restrict (openBox a b : Set (EuclideanSpace ℝ ι)))
      (Measure.pi fun m : Fin (Fintype.card ι) ↦
        volume.restrict (Ioo (a (σ.symm m)) (b (σ.symm m)))) :=
    hmp_congr.comp (mp_toLp_symm_openBox a b)
  obtain ⟨Bfin, hBfin⟩ := sineHilbertBasisFin (a := fun m ↦ a (σ.symm m))
    (b := fun m ↦ b (σ.symm m)) (fun m ↦ hab (σ.symm m))
  let U : Lp ℝ 2 (Measure.pi fun m : Fin (Fintype.card ι) ↦
      volume.restrict (Ioo (a (σ.symm m)) (b (σ.symm m)))) ≃ₗᵢ[ℝ]
      Lp ℝ 2 (volume.restrict (openBox a b : Set (EuclideanSpace ℝ ι))) :=
    Lp.compMeasurePreservingₗᵢEquiv ℝ hmp hmp.symm (Eventually.of_forall Φ.apply_symm_apply)
  let Bbox := Bfin.mapₗᵢ U
  have hBbox_eq : ∀ k : Fin (Fintype.card ι) → ℕ,
      Bbox k = openBoxSineModeLp hab (fun i ↦ k (σ i)) := fun k ↦ by
    apply Lp.ext
    rw [HilbertBasis.mapₗᵢ_apply]
    filter_upwards [Lp.coeFn_compMeasurePreservingₗᵢEquiv ℝ hmp hmp.symm
        (Eventually.of_forall Φ.apply_symm_apply) (Bfin k),
      hmp.quasiMeasurePreserving.ae_eq_comp (hBfin k),
      coeFn_openBoxSineModeLp hab (fun i ↦ k (σ i))] with x hx1 hx2 hx3
    change (U (Bfin k)) x = _
    rw [hx1, hx2, hx3, Function.comp_apply, normalizedBoxSineMode_apply, boxSineMode_apply,
      ← Finset.prod_mul_distrib]
    refine (σ.prod_comp _).symm.trans (Finset.prod_congr rfl fun i _ ↦ ?_)
    have hΦ : Φ x (σ i) = x i := by
      change MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card ι) ↦ ℝ) σ x.ofLp (σ i) = x i
      simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]
    simp [hΦ]
  rw [Submodule.eq_bot_iff]; intro f hf
  apply Bbox.repr.injective; rw [map_zero]; ext k
  rw [lp.coeFn_zero, Pi.zero_apply, Bbox.repr_apply_apply, hBbox_eq k]
  exact (Submodule.mem_orthogonal _ _).1 hf _ (Submodule.subset_span ⟨fun i ↦ k (σ i), rfl⟩)

/-- **Canonical Dirichlet sine Hilbert basis on an open coordinate box.** For $a_i < b_i$, the
normalized product sine modes form a `HilbertBasis` of $L^2(\prod_i (a_i, b_i))$ indexed by
$k : \iota \to \mathbb{N}$ (frequencies $k_i + 1 \ge 1$). -/
def openBoxSineHilbertBasis {a b : ι → ℝ} (hab : ∀ i, a i < b i) :
    HilbertBasis (ι → ℕ) ℝ (Lp ℝ 2 (volume.restrict (openBox a b : Set (EuclideanSpace ℝ ι)))) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_openBoxSineModeLp hab)
    (orthogonal_span_range_openBoxSineModeLp_eq_bot hab)

/-- The $k$-th vector of `TauCeti.PDE.openBoxSineHilbertBasis` is
`TauCeti.PDE.openBoxSineModeLp hab k`. -/
@[simp]
theorem openBoxSineHilbertBasis_apply {a b : ι → ℝ} (hab : ∀ i, a i < b i) (k : ι → ℕ) :
    openBoxSineHilbertBasis hab k = openBoxSineModeLp hab k :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) k

/-- Almost-everywhere representative of the $k$-th basis vector of
`TauCeti.PDE.openBoxSineHilbertBasis`. -/
theorem coeFn_openBoxSineHilbertBasis {a b : ι → ℝ} (hab : ∀ i, a i < b i) (k : ι → ℕ) :
    ⇑(openBoxSineHilbertBasis hab k) =ᵐ[volume.restrict (openBox a b : Set (EuclideanSpace ℝ ι))]
      normalizedBoxSineMode a b (fun i ↦ k i + 1) := by
  rw [openBoxSineHilbertBasis_apply]
  exact coeFn_openBoxSineModeLp hab k

/-- Fourier sine coefficient representation in `TauCeti.PDE.openBoxSineHilbertBasis` as a set
integral over `TauCeti.PDE.openBox a b`. -/
theorem openBoxSineHilbertBasis_repr_eq_setIntegral {a b : ι → ℝ} (hab : ∀ i, a i < b i)
    (f : Lp ℝ 2 (volume.restrict (openBox a b : Set (EuclideanSpace ℝ ι)))) (k : ι → ℕ) :
    (openBoxSineHilbertBasis hab).repr f k =
      ∫ x in (openBox a b : Set (EuclideanSpace ℝ ι)),
        normalizedBoxSineMode a b (fun i ↦ k i + 1) x * f x := by
  rw [HilbertBasis.repr_apply_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_openBoxSineHilbertBasis hab k] with x hx
  rw [RCLike.inner_apply, conj_trivial, hx, mul_comm]

end OpenBoxHilbertBasis

/-! ### Dirichlet eigenvalues, weak $H^1_0$ pairing, and monotone $\mathbb{N}$-enumeration -/

section OpenBoxEigenvalues

variable {ι : Type*} [Fintype ι]

/-- The $k$-th Dirichlet Laplacian eigenvalue
$\lambda_k = \sum_{i \in \iota} ((k_i + 1) \pi / (b_i - a_i))^2$ on `TauCeti.PDE.openBox a b`. -/
def openBoxDirichletEigenvalue (a b : ι → ℝ) (k : ι → ℕ) : ℝ :=
  ∑ i : ι, (((k i + 1 : ℕ) : ℝ) * π / (b i - a i)) ^ 2

/-- Definitional expansion of `TauCeti.PDE.openBoxDirichletEigenvalue`. -/
theorem openBoxDirichletEigenvalue_def (a b : ι → ℝ) (k : ι → ℕ) :
    openBoxDirichletEigenvalue a b k =
      ∑ i : ι, (((k i + 1 : ℕ) : ℝ) * π / (b i - a i)) ^ 2 := (rfl)

/-- Every box Dirichlet eigenvalue is nonnegative. -/
theorem openBoxDirichletEigenvalue_nonneg (a b : ι → ℝ) (k : ι → ℕ) :
    0 ≤ openBoxDirichletEigenvalue a b k :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- On a nonempty-dimensional open coordinate box with $a_i < b_i$, every Dirichlet eigenvalue is
strictly positive. -/
theorem openBoxDirichletEigenvalue_pos [Nonempty ι] {a b : ι → ℝ} (hab : ∀ i, a i < b i)
    (k : ι → ℕ) : 0 < openBoxDirichletEigenvalue a b k := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  exact sq_pos_of_pos (div_pos (mul_pos (Nat.cast_pos.2 (Nat.succ_pos _)) Real.pi_pos)
    (sub_pos.2 (hab i₀)))

/-- Concrete witness: the principal Dirichlet eigenvalue of $-\Delta$ on $(0, \pi)^2$ equals $2$. -/
theorem openBoxDirichletEigenvalue_zero_pi_finTwo :
    openBoxDirichletEigenvalue (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ π) ![0, 0] = 2 := by
  rw [openBoxDirichletEigenvalue_def, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.zero_add, Nat.cast_one, one_mul,
    sub_zero, div_self Real.pi_ne_zero]
  norm_num

/-- **Weak $H^1_0$ Dirichlet eigenfunction pairing for every box sine basis mode.** Every basis
vector `openBoxSineHilbertBasis hab k` is the $L^2$-value of a weak Dirichlet eigenfunction
$u \in H^1_0(\prod_i (a_i, b_i))$ with eigenvalue `openBoxDirichletEigenvalue a b k`. -/
theorem exists_w1p0_openBoxSineHilbertBasis [DecidableEq ι] {a b : ι → ℝ} (hab : ∀ i, a i < b i)
    (k : ι → ℕ) :
    ∃ u : W1p0 volume (openBox a b) 2,
      W1p.value (u : W1p volume (openBox a b) 2) = openBoxSineHilbertBasis hab k ∧
      ∀ v : W1p0 volume (openBox a b) 2,
        energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p volume (openBox a b) 2)
            (v : W1p volume (openBox a b) 2) =
          openBoxDirichletEigenvalue a b k *
            ⟪W1p.value (u : W1p volume (openBox a b) 2),
              W1p.value (v : W1p volume (openBox a b) 2)⟫_ℝ := by
  have hmode :
      ∃ u : W1p0 volume (openBox a b) 2,
        W1p.value (u : W1p volume (openBox a b) 2)
          =ᵐ[volume.restrict (openBox a b : Set (EuclideanSpace ℝ ι))]
            boxSineMode a b (fun i ↦ k i + 1) ∧
        ∀ v : W1p0 volume (openBox a b) 2,
          energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p volume (openBox a b) 2)
              (v : W1p volume (openBox a b) 2) =
            (∑ i : ι, (((k i + 1 : ℕ) : ℝ) * π / (b i - a i)) ^ 2) *
              ⟪W1p.value (u : W1p volume (openBox a b) 2),
                W1p.value (v : W1p volume (openBox a b) 2)⟫_ℝ :=
    exists_value_ae_eq_boxSineMode_and_energyFormH1_eq (mu := volume) hab (fun i ↦ k i + 1)
  obtain ⟨u₀, hu₀, heq₀⟩ := hmode
  let c : ℝ := ∏ i : ι, Real.sqrt (2 / (b i - a i))
  have hval : W1p.value ((c • u₀ : W1p0 volume (openBox a b) 2) : W1p volume (openBox a b) 2) =
      c • W1p.value (u₀ : W1p volume (openBox a b) 2) := by
    rw [← W1p0.valueL_apply, map_smul, W1p0.valueL_apply]
  refine ⟨c • u₀, ?_, fun v ↦ ?_⟩
  · apply Lp.ext
    rw [hval]
    filter_upwards [Lp.coeFn_smul c (W1p.value (u₀ : W1p volume (openBox a b) 2)), hu₀,
      coeFn_openBoxSineHilbertBasis hab k] with x hsmul hx₀ hB
    rw [hsmul, Pi.smul_apply, smul_eq_mul, hx₀, hB, normalizedBoxSineMode_apply]
  · change energyFormH1 (fun _ ↦ 1) 0 0 (c • (u₀ : W1p volume (openBox a b) 2))
        (v : W1p volume (openBox a b) 2) = _
    rw [energyFormH1_smul_left, heq₀ v, ← openBoxDirichletEigenvalue_def, hval,
      real_inner_smul_left]
    ring

/-- Only finitely many multi-indices $k : \iota \to \mathbb{N}$ have box Dirichlet eigenvalue at
most $R$. -/
theorem finite_setOf_openBoxDirichletEigenvalue_le {a b : ι → ℝ} (hab : ∀ i, a i < b i) (R : ℝ) :
    {k : ι → ℕ | openBoxDirichletEigenvalue a b k ≤ R}.Finite := by
  let N : ι → ℕ := fun i ↦ Nat.floor (Real.sqrt (max R 0) * (b i - a i) / π)
  refine (Set.Finite.pi fun i ↦ Set.finite_Iic (N i)).subset fun k hk i _ ↦ ?_
  have hk' : ∑ j : ι, (((k j + 1 : ℕ) : ℝ) * π / (b j - a j)) ^ 2 ≤ R := hk
  have hba : 0 < b i - a i := sub_pos.2 (hab i)
  have hterm : (((k i + 1 : ℕ) : ℝ) * π / (b i - a i)) ^ 2 ≤ max R 0 :=
    (Finset.single_le_sum (f := fun j ↦ (((k j + 1 : ℕ) : ℝ) * π / (b j - a j)) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans (hk'.trans (le_max_left R 0))
  have hle_sqrt : ((k i + 1 : ℕ) : ℝ) * π / (b i - a i) ≤ Real.sqrt (max R 0) :=
    Real.le_sqrt_of_sq_le hterm
  have hki_le : (k i : ℝ) ≤ Real.sqrt (max R 0) * (b i - a i) / π := by
    have hmul : ((k i + 1 : ℕ) : ℝ) * π ≤ Real.sqrt (max R 0) * (b i - a i) :=
      (div_le_iff₀ hba).1 hle_sqrt
    have hdiv : ((k i + 1 : ℕ) : ℝ) ≤ Real.sqrt (max R 0) * (b i - a i) / π :=
      (le_div_iff₀ Real.pi_pos).2 hmul
    exact (le_add_of_nonneg_right zero_le_one).trans (by simpa [Nat.cast_add] using hdiv)
  exact Nat.le_floor hki_le

/-- **Monotone $\mathbb{N}$-enumeration of the Dirichlet sine Hilbert basis on an open box.** For
nonempty $\iota$ and $a_i < b_i$, there exist an enumeration $e : \mathbb{N} \simeq (\iota \to
\mathbb{N})$ and a reindexed `HilbertBasis` $B$ of $L^2(\prod_i (a_i, b_i))$ along which the
Dirichlet eigenvalues are nondecreasing and diverge to $+\infty$, with $B_n = \hat{\varphi}_{e(n)}$.
-/
theorem exists_openBoxSineHilbertBasis_nat_monotone [Nonempty ι] {a b : ι → ℝ}
    (hab : ∀ i, a i < b i) :
    ∃ (e : ℕ ≃ (ι → ℕ))
      (B : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (openBox a b : Set (EuclideanSpace ℝ ι))))),
      Monotone (openBoxDirichletEigenvalue a b ∘ e) ∧
      Tendsto (openBoxDirichletEigenvalue a b ∘ e) atTop atTop ∧
      (∀ n, B n = openBoxSineHilbertBasis hab (e n)) ∧
      (∀ f n, B.repr f n = (openBoxSineHilbertBasis hab).repr f (e n)) := by
  have hfin := finite_setOf_openBoxDirichletEigenvalue_le hab
  obtain ⟨e, hmono⟩ := exists_equiv_monotone_comp_of_finite_setOf_le
    (openBoxDirichletEigenvalue a b) hfin
  let B₀ := openBoxSineHilbertBasis hab
  let B : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (openBox a b : Set (EuclideanSpace ℝ ι)))) :=
    HilbertBasis.mk (B₀.orthonormal.comp e e.injective)
      (by rw [e.surjective.range_comp, B₀.dense_span])
  have hB : ∀ n, B n = B₀ (e n) := fun n ↦ by
    simp only [B, HilbertBasis.coe_mk, Function.comp_apply]
  refine ⟨e, B, hmono, tendsto_comp_atTop_of_finite_setOf_le hfin e.injective, hB, fun f n ↦ ?_⟩
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, hB]

end OpenBoxEigenvalues

end TauCeti.PDE

end
