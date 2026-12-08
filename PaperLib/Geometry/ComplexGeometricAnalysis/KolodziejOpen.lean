/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejPoisson
public import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejSpace
public import PaperLib.Geometry.ComplexGeometricAnalysis.MongeAmpere
public import Mathlib.Analysis.Normed.Operator.Banach

import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejBootstrap
import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejBridge
import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejHolder
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Holder.Bilinear
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

/-!
# Openness of Yau's Continuity Method on Compact Kähler Manifolds

Pure-proof under standard Lean axioms of openness of the continuity set for `(σ + i∂∂̄ φ)^n = exp
(t F + c) σ^n` on a
compact connected Kähler manifold `(M, σ)` given invertibility of the linearized Kähler–Laplacian
on `ManifoldC2AlphaZero × ℝ`, combining the polynomial determinant ratio (`exists_detRatioMap`),
the Banach Inverse Function Theorem, small-norm Kähler positivity, and `KolodziejBootstrap`.
-/
noncomputable section
open Bundle Filter MeasureTheory Metric Module Set TauCeti.YauCalc
open scoped ComplexOrder ContDiff ENNReal Manifold Matrix NNReal Topology
open scoped BoundedContinuousFunction TauCeti.ComplexManifold
namespace TauCeti

/-! ### Part 1: Determinant calculus in `HolderSpace α E ℂ` and smooth matrix inverses -/
section HolderDet
variable {α : ℝ≥0} {E : Type*} [NormedAddCommGroup E]
private def holderListProd : List (HolderSpace α E ℂ) → HolderSpace α E ℂ
  | [] => HolderSpace.const 1
  | a :: as => (ContinuousLinearMap.mul ℝ ℂ).compHolder₂ a (holderListProd as)

private lemma holderListProd_apply (l : List (HolderSpace α E ℂ)) (z : E) :
    holderListProd l z = (l.map (fun f ↦ f z)).prod := by
  induction l with
  | nil => simp [holderListProd, HolderSpace.const_apply]
  | cons a as ih =>
    simp only [holderListProd, ContinuousLinearMap.compHolder₂_apply,
      ContinuousLinearMap.mul_apply', List.map_cons, List.prod_cons, ih]

private lemma holderListProd_eq_one {l : List (HolderSpace α E ℂ)}
    (hl : ∀ f ∈ l, f = HolderSpace.const 1) : holderListProd l = HolderSpace.const 1 := by
  ext z; rw [holderListProd_apply, HolderSpace.const_apply]
  exact List.prod_eq_one fun c hc ↦ by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hc; rw [hl f hf, HolderSpace.const_apply]

private lemma holderListProd_eq_zero_of_mem {l : List (HolderSpace α E ℂ)}
    (h0 : (0 : HolderSpace α E ℂ) ∈ l) : holderListProd l = 0 := by
  ext z; rw [holderListProd_apply, HolderSpace.zero_apply]
  exact List.prod_eq_zero (List.mem_map.mpr ⟨0, h0, rfl⟩)
section ListDeriv
variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
private def holderListProdDeriv (f : ι → X → HolderSpace α E ℂ)
    (f' : ι → X →L[ℝ] HolderSpace α E ℂ) : List ι → (X →L[ℝ] HolderSpace α E ℂ)
  | [] => 0
  | i :: is =>
    let m := (ContinuousLinearMap.mul ℝ ℂ).compHolder₂ (α := α) (X := E)
    (m (f i 0)).comp (holderListProdDeriv f f' is) +
      (m.flip (holderListProd (is.map (f · 0)))).comp (f' i)

private lemma hasStrictFDerivAt_holderListProd (f : ι → X → HolderSpace α E ℂ)
    (f' : ι → X →L[ℝ] HolderSpace α E ℂ)
    (hf : ∀ i, HasStrictFDerivAt (f i) (f' i) 0) (l : List ι) :
    HasStrictFDerivAt (fun x ↦ holderListProd (l.map (f · x))) (holderListProdDeriv f f' l) 0 := by
  induction l with
  | nil => exact hasStrictFDerivAt_const _ _
  | cons i is ih =>
    let m := (ContinuousLinearMap.mul ℝ ℂ).compHolder₂ (α := α) (X := E)
    refine ((m.isBoundedBilinearMap.hasStrictFDerivAt
      (f i 0, holderListProd (is.map (f · 0)))).comp 0 ((hf i).prodMk ih)).congr_fderiv ?_
    ext v z; simp [holderListProdDeriv, m, IsBoundedBilinearMap.deriv_apply, HolderSpace.add_apply]

private lemma holderListProdDeriv_eq_sum {f : ι → X → HolderSpace α E ℂ}
    {f' : ι → X →L[ℝ] HolderSpace α E ℂ} {l : List ι}
    (hl : ∀ i ∈ l, f i 0 = HolderSpace.const 1) :
    holderListProdDeriv f f' l = (l.map f').sum := by
  induction l with
  | nil => rfl
  | cons i is ih =>
    have his : ∀ j ∈ is, f j 0 = HolderSpace.const 1 := fun j hj ↦ hl j (by simp [hj])
    have hprod := holderListProd_eq_one (l := is.map (f · 0)) fun g hg ↦ by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg; exact his j hj
    ext v z; simp [holderListProdDeriv, hl i (by simp), hprod, ih his, HolderSpace.add_apply,
      ContinuousLinearMap.compHolder₂_apply, HolderSpace.const_apply]; ring

private lemma holderListProdDeriv_eq_zero_of_two {f : ι → X → HolderSpace α E ℂ}
    {f' : ι → X →L[ℝ] HolderSpace α E ℂ} {l : List ι} (hnod : l.Nodup) {a b : ι}
    (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) (hfa : f a 0 = 0) (hfb : f b 0 = 0) :
    holderListProdDeriv f f' l = 0 := by
  induction l with
  | nil => cases ha
  | cons i is ih =>
    rw [List.nodup_cons] at hnod
    rcases List.mem_cons.mp ha with rfl | hais
    · have h0 := holderListProd_eq_zero_of_mem (l := is.map (f · 0))
        (List.mem_map.mpr ⟨b, (List.mem_cons.mp hb).resolve_left hab.symm, hfb⟩)
      ext v z; simp [holderListProdDeriv, hfa, h0, HolderSpace.zero_apply]
    · have h0 := holderListProd_eq_zero_of_mem (l := is.map (f · 0))
        (List.mem_map.mpr ⟨a, hais, hfa⟩)
      rcases List.mem_cons.mp hb with rfl | hbis
      · ext v z; simp [holderListProdDeriv, hfb, h0, HolderSpace.zero_apply]
      · ext v z; simp [holderListProdDeriv, h0, ih hnod.2 hais hbis, HolderSpace.zero_apply]

private def holderDetOneAdd {n : ℕ} (L : Fin n → Fin n → (X →L[ℝ] HolderSpace α E ℂ)) (x : X) :
    HolderSpace α E ℂ :=
  ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) •
    holderListProd ((List.finRange n).map fun i ↦
      (if σ i = i then HolderSpace.const 1 else 0) + L (σ i) i x)

private lemma holderDetOneAdd_apply {n : ℕ} (L : Fin n → Fin n → (X →L[ℝ] HolderSpace α E ℂ))
    (x : X) (z : E) : holderDetOneAdd L x z =
      ((1 : Matrix (Fin n) (Fin n) ℂ) + Matrix.of fun i j ↦ L i j x z).det := by
  rw [holderDetOneAdd, HolderSpace.sum_apply, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [HolderSpace.smul_apply, holderListProd_apply, List.map_map, Units.smul_def, zsmul_eq_mul,
    Complex.real_smul, Complex.ofReal_intCast]; congr 1
  rw [show (∏ i : Fin n, ((1 : Matrix (Fin n) (Fin n) ℂ) +
      Matrix.of fun p q ↦ L p q x z) (σ i) i) = ((List.finRange n).map fun i ↦
      ((1 : Matrix (Fin n) (Fin n) ℂ) + Matrix.of fun p q ↦ L p q x z) (σ i) i).prod by
    rw [← List.prod_toFinset _ (List.nodup_finRange n)]; congr 1; ext i; simp]
  congr 1; apply List.map_congr_left; intro i _
  by_cases h : σ i = i <;> simp [h, HolderSpace.add_apply, HolderSpace.const_apply]

private lemma hasStrictFDerivAt_holderDetOneAdd {n : ℕ}
    (L : Fin n → Fin n → (X →L[ℝ] HolderSpace α E ℂ)) :
    HasStrictFDerivAt (holderDetOneAdd L) (∑ i : Fin n, L i i) 0 := by
  have hterm (σ : Equiv.Perm (Fin n)) : HasStrictFDerivAt (fun x ↦ ((Equiv.Perm.sign σ : ℤ) : ℝ) •
          holderListProd ((List.finRange n).map fun i ↦
            (if σ i = i then HolderSpace.const 1 else 0) + L (σ i) i x))
        (if σ = 1 then ∑ i : Fin n, L i i else 0) 0 := by
    let f (i : Fin n) (x : X) := (if σ i = i then HolderSpace.const 1 else 0) + L (σ i) i x
    have hf (i : Fin n) : HasStrictFDerivAt (f i) (L (σ i) i) 0 :=
      ((hasStrictFDerivAt_const _ _).add (L (σ i) i).hasStrictFDerivAt).congr_fderiv (zero_add _)
    refine ((hasStrictFDerivAt_holderListProd f (fun i ↦ L (σ i) i) hf
      (List.finRange n)).const_smul ((Equiv.Perm.sign σ : ℤ) : ℝ)).congr_fderiv ?_
    by_cases hσ : σ = 1
    · subst hσ
      have h1 := holderListProdDeriv_eq_sum (f := f) (f' := fun i ↦ L i i)
        (l := List.finRange n) fun i _ ↦ by simp [f]
      have hsum : ((List.finRange n).map fun i ↦ L i i).sum = ∑ i : Fin n, L i i := by
        rw [← List.sum_toFinset _ (List.nodup_finRange n)]; congr 1; ext i; simp
      simp [h1, hsum]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hσ h).elim]
      obtain ⟨a, ha⟩ : ∃ a : Fin n, σ a ≠ a := by by_contra h; push Not at h; exact hσ (Equiv.ext h)
      simp [holderListProdDeriv_eq_zero_of_two (f := f) (f' := fun i ↦ L (σ i) i)
        (List.nodup_finRange n) (List.mem_finRange a) (List.mem_finRange (σ a)) ha.symm
        (by simp [f, ha]) (by simp [f, show σ (σ a) ≠ σ a from fun heq ↦ ha (σ.injective heq)])]
  have hfun : (∑ σ : Equiv.Perm (Fin n), fun x ↦ ((Equiv.Perm.sign σ : ℤ) : ℝ) •
      holderListProd ((List.finRange n).map fun i ↦
        (if σ i = i then HolderSpace.const 1 else 0) + L (σ i) i x)) = holderDetOneAdd L := by
    funext x; exact Finset.sum_apply x _ _
  simpa only [hfun, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using
    HasStrictFDerivAt.sum (u := Finset.univ) fun σ _ ↦ hterm σ
end ListDeriv

variable [NormedSpace ℝ E]
private def secondDerivEvalCLM (a b : E) : C2HolderSpace α E ℝ →L[ℝ] HolderSpace α E ℝ :=
  let _ : NormedAddCommGroup (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  (HolderSpace.compLeftL (ContinuousLinearMap.apply ℝ ℝ b)).comp
    ((HolderSpace.compLeftL (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) a)).comp
      C2HolderSpace.secondFDerivL)

private lemma secondDerivEvalCLM_apply (a b : E) (g : C2HolderSpace α E ℝ) (z : E) :
    secondDerivEvalCLM (α := α) a b g z = g.secondFDeriv z a b := by
  let _ : NormedAddCommGroup (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  simp only [secondDerivEvalCLM, ContinuousLinearMap.comp_apply, HolderSpace.compLeftL_apply,
    C2HolderSpace.secondFDerivL_apply, ContinuousLinearMap.apply_apply]

private def leviEvalC2CLM (u w Iu Iw : E) : C2HolderSpace α E ℝ →L[ℝ] HolderSpace α E ℂ :=
  (HolderSpace.compLeftL Complex.ofRealCLM).comp
    (((4 : ℝ)⁻¹) • (secondDerivEvalCLM (α := α) u w + secondDerivEvalCLM Iu Iw)) +
  (HolderSpace.compLeftL (Complex.I • Complex.ofRealCLM)).comp
    (((4 : ℝ)⁻¹) • (secondDerivEvalCLM (α := α) Iu w - secondDerivEvalCLM u Iw))
end HolderDet

section MatrixSmooth
private lemma contDiffOn_matrix_det {E : Type*} {n : ℕ} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {M : E → Matrix (Fin n) (Fin n) ℂ}
    (hM : ∀ i j, ContDiffOn ℝ ∞ (fun z ↦ M z i j) s) :
    ContDiffOn ℝ ∞ (fun z ↦ (M z).det) s := by
  simp_rw [Matrix.det_apply]; refine ContDiffOn.sum fun σ _ ↦ ?_
  have hprod : ∀ t : Finset (Fin n), ContDiffOn ℝ ∞ (fun z ↦ ∏ i ∈ t, M z (σ i) i) s := by
    classical intro t; induction t using Finset.induction_on with
    | empty => simpa using contDiffOn_const
    | insert a t ha ih => simp_rw [Finset.prod_insert ha]; exact (hM (σ a) a).mul ih
  have hsmul (z : E) : Equiv.Perm.sign σ • ∏ i : Fin n, M z (σ i) i =
      (((Equiv.Perm.sign σ : ℤ) : ℝ) • ∏ i : Fin n, M z (σ i) i) := by
    rw [Units.smul_def, zsmul_eq_mul, Complex.real_smul, Complex.ofReal_intCast]
  simp_rw [hsmul]; exact (hprod Finset.univ).const_smul _

private lemma contDiffOn_matrix_inv_entry {E : Type*} {n : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {M : E → Matrix (Fin n) (Fin n) ℂ}
    (hM : ∀ i j, ContDiffOn ℝ ∞ (fun z ↦ M z i j) s)
    (hdet : ∀ z ∈ s, (M z).det ≠ 0) (p q : Fin n) :
    ContDiffOn ℝ ∞ (fun z ↦ (M z)⁻¹ p q) s := by
  have heq (z : E) : (M z)⁻¹ p q = (M z).det⁻¹ * (M z).adjugate p q := by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  simp_rw [heq]; refine ((contDiffOn_matrix_det hM).inv hdet).mul ?_
  simp_rw [Matrix.adjugate_apply]; refine contDiffOn_matrix_det fun i j ↦ ?_
  by_cases hi : i = q
  · subst hi; simp_rw [Matrix.updateRow_self]; exact contDiffOn_const
  · simp_rw [Matrix.updateRow_ne hi]; exact hM i j
end MatrixSmooth

/-! ### Part 2: Holomorphic chart transition and coordinate-invariant determinant ratio -/
section DetRatio

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
omit [IsManifold 𝓘(ℂ, E) ∞ M] in
private lemma chart_target_eq (A : HolomorphicAtlas E M) (i : Fin A.nCharts) :
    (A.chart i).target = (extChartAt 𝓘(ℂ, E) (A.center i)).target := by
  rw [extChartAt_target, ModelWithCorners.Boundaryless.range_eq_univ, inter_univ]; rfl

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
private lemma chartEval_of_mem (A : HolomorphicAtlas E M) (i : Fin A.nCharts) (f : M → ℝ)
    {z : E} (hz : z ∈ (A.chart i).target) : chartEval A i f z = f ((A.chart i).symm z) := by
  classical
  change (if z ∈ (A.chart i).target then f ((A.chart i).symm z) else 0) = _
  simp only [hz, ↓reduceIte]

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
private lemma ofComponents_val (A : HolomorphicAtlas E M) {α : ℝ≥0}
    (g : Fin A.nCharts → HolderSpace α E ℝ) (f : M → ℝ)
    (hg : ∀ i z, g i z = A.ρChart i z * chartEval A i f z) (i : Fin A.nCharts) :
    (ManifoldC0Alpha.ofComponents g f hg).1 i = g i := by
  ext z; rw [ManifoldC0Alpha.val_eq, hg i z]; congr 1
  by_cases hz : z ∈ (A.chart i).target
  · rw [chartEval_of_mem A i _ hz, chartEval_of_mem A i _ hz]
    exact ManifoldC0Alpha.ofComponents_apply _ _ _ _
  · classical
    change (if z ∈ (A.chart i).target then _ else 0) = (if z ∈ (A.chart i).target then _ else 0)
    simp only [hz, ↓reduceIte]

private lemma contDiffAt_inChart {v : M → ℝ} (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 v)
    (x₀ : M) {z : E} (hz : z ∈ (extChartAt 𝓘(ℂ, E) x₀).target) :
    ContDiffAt ℝ 2 (v ∘ (extChartAt 𝓘(ℂ, E) x₀).symm) z :=
  (contMDiffOn_iff_contDiffOn.mp (hv.comp_contMDiffOn
    (contMDiffOn_extChartAt_symm x₀))).contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hz)

private lemma localizeCLM_eventuallyEq_chart [FiniteDimensional ℂ E] [T2Space M]
    (A : HolomorphicAtlas E M) {α : ℝ≥0} (hα : α ≤ 1) (i : Fin A.nCharts)
    (v : ManifoldC2Alpha A α) {z : E} (hz : z ∈ A.ball₁ i) :
    ((ManifoldC2Alpha.localizeCLM A hα i (A.bump_spec i).1 (A.bump_spec i).2.1
      ((A.bump_spec i).2.2.1.trans (A.ball₂_subset_target i)) v : C2HolderSpace α E ℝ) :
        E → ℝ) =ᶠ[𝓝 z] ((v : M → ℝ) ∘ (extChartAt 𝓘(ℂ, E) (A.center i)).symm) := by
  have _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  rw [ManifoldC2Alpha.localizeCLM_apply,
    (A.bump_spec i).2.2.2.1 w (ball_subset_closedBall hw), one_mul,
    chartEval_of_mem A i _ (A.ball₁_subset_target i hw)]; rfl

private lemma chartTransition_jacobian_and_leviForm
    (x₀ : M) {z : E} (hz : z ∈ (extChartAt 𝓘(ℂ, E) x₀).target) :
    let x := (extChartAt 𝓘(ℂ, E) x₀).symm z
    let dΦ : E →L[ℂ] E :=
      fderiv ℂ ((extChartAt 𝓘(ℂ, E) x₀) ∘ (extChartAt 𝓘(ℂ, E) x).symm) (extChartAt 𝓘(ℂ, E) x x)
    let dΨ : E →L[ℂ] E := fderiv ℂ ((extChartAt 𝓘(ℂ, E) x) ∘ (extChartAt 𝓘(ℂ, E) x₀).symm) z
    dΨ.comp dΦ = ContinuousLinearMap.id ℂ E ∧
    (∀ w : E, mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm
      (range 𝓘(ℝ, E)) z (dΦ w) = w) ∧
    (∀ {v : M → ℝ}, ContDiffAt ℝ 2 (v ∘ (extChartAt 𝓘(ℂ, E) x₀).symm) z →
      ContDiffAt ℝ 2 (v ∘ (extChartAt 𝓘(ℂ, E) x).symm) (extChartAt 𝓘(ℂ, E) x x) ∧
      ∀ a b : E, leviForm (v ∘ (extChartAt 𝓘(ℂ, E) x).symm) (extChartAt 𝓘(ℂ, E) x x) a b =
        leviForm (v ∘ (extChartAt 𝓘(ℂ, E) x₀).symm) z (dΦ a) (dΦ b)) := by
  intro x dΦ dΨ; set e₀ := extChartAt 𝓘(ℂ, E) x₀; set ex := extChartAt 𝓘(ℂ, E) x
  have hx_s0 : x ∈ e₀.source := e₀.map_target hz
  have hopen_x : IsOpen (ex.target ∩ ex.symm ⁻¹' e₀.source) :=
    (continuousOn_extChartAt_symm (I := 𝓘(ℂ, E)) x).isOpen_inter_preimage
      (isOpen_extChartAt_target (I := 𝓘(ℂ, E)) x) (isOpen_extChartAt_source (I := 𝓘(ℂ, E)) x₀)
  have hΦ_pt : (e₀ ∘ ex.symm) (ex x) = z := by
    simp only [Function.comp_apply, ex.left_inv (mem_extChartAt_source x)]; exact e₀.right_inv hz
  have hΦ_diff : ContDiffAt ℂ 2 (e₀ ∘ ex.symm) (ex x) := by
    have h1 : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ e₀ (ex.symm (ex x)) := by
      rw [ex.left_inv (mem_extChartAt_source x)]
      exact (contMDiffOn_extChartAt (I := 𝓘(ℂ, E)) (x := x₀)).contMDiffAt
        ((chartAt E x₀).open_source.mem_nhds (by simpa [e₀, extChartAt_source] using hx_s0))
    exact (contMDiffAt_iff_contDiffAt.mp (h1.comp (ex x)
      ((contMDiffOn_extChartAt_symm (I := 𝓘(ℂ, E)) x).contMDiffAt
        ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))))).of_le (by simp)
  have hΨ_diff : ContDiffAt ℂ 2 (ex ∘ e₀.symm) z := by
    have hcmd : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (ex ∘ e₀.symm) (e₀.target ∩ e₀.symm ⁻¹' ex.source) :=
      (contMDiffOn_extChartAt (I := 𝓘(ℂ, E)) (x := x)).comp
        ((contMDiffOn_extChartAt_symm (I := 𝓘(ℂ, E)) x₀).mono inter_subset_left)
        fun _ hw ↦ by simpa [ex, extChartAt_source] using hw.2
    exact ((contMDiffOn_iff_contDiffOn.mp hcmd).contDiffAt
      (((continuousOn_extChartAt_symm (I := 𝓘(ℂ, E)) x₀).isOpen_inter_preimage
        (isOpen_extChartAt_target (I := 𝓘(ℂ, E)) x₀)
        (isOpen_extChartAt_source (I := 𝓘(ℂ, E)) x)).mem_nhds
        ⟨hz, mem_extChartAt_source x⟩)).of_le (by simp)
  have hmem_x : ex x ∈ ex.target ∩ ex.symm ⁻¹' e₀.source :=
    ⟨mem_extChartAt_target x, by simpa [mem_preimage, ex, extChartAt_to_inv] using hx_s0⟩
  have hΨΦ_ev : ((ex ∘ e₀.symm) ∘ (e₀ ∘ ex.symm)) =ᶠ[𝓝 (ex x)] id :=
    Filter.eventually_of_mem (hopen_x.mem_nhds hmem_x) fun w hw ↦ by
      simp only [Function.comp_apply, id_eq]; rw [e₀.left_inv hw.2, ex.right_inv hw.1]
  have hdΨdΦ : dΨ.comp dΦ = ContinuousLinearMap.id ℂ E := by
    have hch := fderiv_comp (ex x) (hΦ_pt.symm ▸ hΨ_diff.differentiableAt (by simp))
      (hΦ_diff.differentiableAt (by simp))
    rw [hΨΦ_ev.fderiv_eq, fderiv_id, hΦ_pt] at hch; exact hch.symm
  refine ⟨hdΨdΦ, fun w ↦ ?_, fun {v} hv ↦ ?_⟩
  · have hΨ_fdR : fderiv ℝ (ex ∘ e₀.symm) z = dΨ.restrictScalars ℝ :=
      ((hΨ_diff.differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ).fderiv
    have hmf : mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (range 𝓘(ℝ, E)) z =
        fderiv ℝ (ex ∘ e₀.symm) z := by
      classical
      rw [mfderivWithin, ite_eq_left_iff.mpr fun h ↦
        (h (mdifferentiableWithinAt_extChartAt_symm (I := 𝓘(ℝ, E)) hz)).elim]
      simp only [ModelWithCorners.Boundaryless.range_eq_univ, preimage_univ, univ_inter,
        fderivWithin_univ, writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
        PartialEquiv.refl_symm, Function.comp_id, id_eq]; rfl
    rw [hmf, hΨ_fdR]; exact congrArg (fun L : E →L[ℂ] E ↦ L w) hdΨdΦ
  · have hev : (v ∘ ex.symm) =ᶠ[𝓝 (ex x)] (v ∘ e₀.symm) ∘ (e₀ ∘ ex.symm) :=
      Filter.eventually_of_mem (hopen_x.mem_nhds hmem_x) fun w hw ↦ by
        simp only [Function.comp_apply, e₀.left_inv hw.2]
    refine ⟨((hΦ_pt.symm ▸ hv).comp (ex x) (hΦ_diff.restrict_scalars ℝ)).congr_of_eventuallyEq hev,
      fun a b ↦ ?_⟩
    rw [show leviForm (v ∘ ex.symm) (ex x) a b =
        leviForm ((v ∘ e₀.symm) ∘ (e₀ ∘ ex.symm)) (ex x) a b by
      simp only [leviForm_def, hev.fderiv.fderiv_eq],
      leviForm_comp_apply (hΦ_pt.symm ▸ hv) hΦ_diff a b, hΦ_pt]

private lemma leviForm_eq_dotProduct_leviMat {n : ℕ} (h : (Fin n → ℂ) → ℝ) (y u w : Fin n → ℂ) :
    leviForm h y u w = star u ⬝ᵥ (leviMat h y *ᵥ w) := by
  have hexp (z : Fin n → ℂ) : z = ∑ i : Fin n, z i • eVec i := by
    ext p; simp [Finset.sum_apply, eVec_def, Pi.single_apply]
  conv_lhs => rw [hexp u, hexp w]
  simp only [map_sum, LinearMap.sum_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply,
    RingHom.id_apply, starRingEnd_apply, smul_eq_mul, dotProduct, Matrix.mulVec, Pi.star_apply,
    Finset.mul_sum, leviMat_def]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private def detRatioVal {n : ℕ} (e : (Fin n → ℂ) ≃L[ℂ] E)
    (τ : SmoothTwoForm 𝓘(ℝ, E) M) (v : M → ℝ) (x : M) : ℝ :=
  let y := e.symm (extChartAt 𝓘(ℂ, E) x x)
  ((1 : Matrix (Fin n) (Fin n) ℂ) + (kahlerHermMat e (RoughForm.inChartAt τ.1 x (e y)))⁻¹ *
    leviMat (fun z ↦ v ((extChartAt 𝓘(ℂ, E) x).symm (e z))) y).det.re

private lemma detRatioVal_eq_chart [FiniteDimensional ℂ E] {n : ℕ} (e : (Fin n → ℂ) ≃L[ℂ] E)
    {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E)
    {v : M → ℝ} (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 v)
    (x₀ : M) {y : Fin n → ℂ} (hy : e y ∈ (extChartAt 𝓘(ℂ, E) x₀).target) :
    detRatioVal e τ v ((extChartAt 𝓘(ℂ, E) x₀).symm (e y)) =
      ((1 : Matrix (Fin n) (Fin n) ℂ) + (kahlerHermMat e (RoughForm.inChartAt τ.1 x₀ (e y)))⁻¹ *
        leviMat (fun z ↦ v ((extChartAt 𝓘(ℂ, E) x₀).symm (e z))) y).det.re := by
  set x : M := (extChartAt 𝓘(ℂ, E) x₀).symm (e y); set yx := e.symm (extChartAt 𝓘(ℂ, E) x x)
  have hyx_eq : e yx = extChartAt 𝓘(ℂ, E) x x := e.apply_symm_apply _
  obtain ⟨hdΨdΦ, hd_inv, hlevi_tr⟩ := chartTransition_jacobian_and_leviForm x₀ hy
  set dΦ : E →L[ℂ] E :=
    fderiv ℂ ((extChartAt 𝓘(ℂ, E) x₀) ∘ (extChartAt 𝓘(ℂ, E) x).symm) (extChartAt 𝓘(ℂ, E) x x)
  set dΨ := fderiv ℂ ((extChartAt 𝓘(ℂ, E) x) ∘ (extChartAt 𝓘(ℂ, E) x₀).symm) (e y)
  set J : Matrix (Fin n) (Fin n) ℂ := fun i k ↦ e.symm (dΦ (e (eVec k))) i
  set Jinv : Matrix (Fin n) (Fin n) ℂ := fun i k ↦ e.symm (dΨ (e (eVec k))) i
  have hJe (k : Fin n) : e (J *ᵥ eVec k) = dΦ (e (eVec k)) := by
    rw [show J *ᵥ eVec k = e.symm (dΦ (e (eVec k))) by
      ext p; simp [Matrix.mulVec, dotProduct, J, eVec_def, Pi.single_apply], e.apply_symm_apply]
  have hJinvJ : Jinv * J = 1 := by
    ext p k
    have hsum : ∑ r : Fin n, J r k • e (eVec r) = dΦ (e (eVec k)) := by
      rw [← hJe k]; simp only [← map_smul e, ← map_sum e]
      congr 1; ext q; simp [Matrix.mulVec, dotProduct, eVec_def, Pi.single_apply]
    have h1 : (Jinv * J) p k = e.symm (dΨ (∑ r : Fin n, J r k • e (eVec r))) p := by
      rw [Matrix.mul_apply, map_sum, map_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [map_smul, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    have hpt : dΨ (dΦ (e (eVec k))) = e (eVec k) := congrArg (fun L : E →L[ℂ] E ↦ L _) hdΨdΦ
    rw [h1, hsum, hpt, e.symm_apply_apply, eVec_def, Pi.single_apply, Matrix.one_apply]
  have hJ_ne : J.det ≠ 0 :=
    right_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, hJinvJ, Matrix.det_one])
  have hJu : IsUnit J.det := isUnit_iff_ne_zero.mpr hJ_ne
  have hJHu : IsUnit Jᴴ.det := by
    rw [Matrix.det_conjTranspose]; exact isUnit_iff_ne_zero.mpr (star_ne_zero.mpr hJ_ne)
  set H0 := kahlerHermMat e (RoughForm.inChartAt τ.1 x₀ (e y))
  set Hx := kahlerHermMat e (RoughForm.inChartAt τ.1 x (e yx))
  set M0 := leviMat (fun z ↦ v ((extChartAt 𝓘(ℂ, E) x₀).symm (e z))) y
  set Mx := leviMat (fun z ↦ v ((extChartAt 𝓘(ℂ, E) x).symm (e z))) yx
  have hmul_quad (A : Matrix (Fin n) (Fin n) ℂ) (j k : Fin n) :
      (Jᴴ * A * J) j k = star (J *ᵥ eVec j) ⬝ᵥ (A *ᵥ (J *ᵥ eVec k)) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
      Pi.star_apply, eVec_def, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hpull (a b : E) : RoughForm.inChartAt τ.1 x₀ (e y) ![dΦ a, dΦ b] =
      RoughForm.inChartAt τ.1 x (e yx) ![a, b] := by
    rw [hyx_eq, show extChartAt 𝓘(ℂ, E) x x = extChartAt 𝓘(ℝ, E) x x from rfl,
      RoughForm.inChartAt_extChartAt_self, RoughForm.inChartAt_apply]
    change τ.1 x (fun r ↦ _) = τ.1 x _; congr 1; ext r; fin_cases r <;> exact hd_inv _
  have hH_conj : Jᴴ * H0 * J = Hx := by
    ext j k
    have hev := kahlerHermMat_eval e (inChartAt_kahler_invariant hτ x₀ hy)
      (J *ᵥ eVec j) (J *ᵥ eVec k)
    rw [hJe j, hJe k, ← map_smul dΦ Complex.I (e (eVec k)), hpull, hpull] at hev
    have h2 := congrArg ((2 : ℂ)⁻¹ * ·) hev
    simp only [← mul_assoc, inv_mul_cancel₀ (two_ne_zero (α := ℂ)), one_mul] at h2
    rw [hmul_quad H0 j k, h2]; rfl
  have hM_conj : Jᴴ * M0 * J = Mx := by
    have hv_c2 := contDiffAt_inChart hv x₀ hy; obtain ⟨hv_xc2, hlevi_eq⟩ := hlevi_tr hv_c2
    ext j k; rw [hmul_quad M0 j k, ← leviForm_eq_dotProduct_leviMat]
    have hc0 := leviForm_comp_apply (f := v ∘ (extChartAt 𝓘(ℂ, E) x₀).symm) (g := e) (b := y)
      hv_c2 (e.toContinuousLinearMap.contDiff.contDiffAt) (J *ᵥ eVec j) (J *ᵥ eVec k)
    rw [e.hasFDerivAt.fderiv, ContinuousLinearEquiv.coe_coe, hJe j, hJe k] at hc0
    have hcx := leviForm_comp_apply (f := v ∘ (extChartAt 𝓘(ℂ, E) x).symm) (g := e) (b := yx)
      (hyx_eq.symm ▸ hv_xc2) (e.toContinuousLinearMap.contDiff.contDiffAt) (eVec j) (eVec k)
    rw [e.hasFDerivAt.fderiv, ContinuousLinearEquiv.coe_coe, hyx_eq] at hcx
    rw [show leviForm (fun z ↦ v ((extChartAt 𝓘(ℂ, E) x₀).symm (e z))) y _ _ = _ from hc0,
      ← hlevi_eq, ← hcx]; rfl
  have hconj_prod : Hx⁻¹ * Mx = J⁻¹ * (H0⁻¹ * M0) * J := by
    rw [← hH_conj, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← hM_conj]
    calc J⁻¹ * (H0⁻¹ * (Jᴴ)⁻¹) * (Jᴴ * M0 * J)
        = J⁻¹ * H0⁻¹ * ((Jᴴ)⁻¹ * Jᴴ) * M0 * J := by simp only [Matrix.mul_assoc]
      _ = J⁻¹ * (H0⁻¹ * M0) * J := by
          rw [Matrix.nonsing_inv_mul _ hJHu, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hdet_eq : (1 + Hx⁻¹ * Mx).det = (1 + H0⁻¹ * M0).det := by
    have h1 : (1 : Matrix (Fin n) (Fin n) ℂ) + Hx⁻¹ * Mx =
        J⁻¹ * ((1 : Matrix (Fin n) (Fin n) ℂ) + H0⁻¹ * M0) * J := by
      rw [hconj_prod, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.nonsing_inv_mul _ hJu]
    rw [h1, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
      mul_comm J.det⁻¹, mul_assoc, inv_mul_cancel₀ hJ_ne, mul_one]
  exact congrArg Complex.re hdet_eq

private lemma leviEvalC2CLM_apply {α : ℝ≥0} {n : ℕ} (e : (Fin n → ℂ) ≃L[ℂ] E)
    (p q : Fin n) (g : C2HolderSpace α E ℝ) (z : E) :
    leviEvalC2CLM (e (eVec p)) (e (eVec q)) (Complex.I • e (eVec p)) (Complex.I • e (eVec q)) g z =
      leviForm (g : E → ℝ) z (e (eVec p)) (e (eVec q)) := by
  apply Complex.ext <;>
    simp [leviEvalC2CLM, secondDerivEvalCLM_apply, HolderSpace.compLeftL_apply,
      HolderSpace.add_apply, HolderSpace.smul_apply, HolderSpace.sub_apply,
      re_leviForm_apply, im_leviForm_apply, g.fderiv_eq_fderiv, g.fderiv_fderiv_eq z] <;> ring

private lemma contDiffOn_kahlerHermMat_entry
    {τ : SmoothTwoForm 𝓘(ℝ, E) M} {n : ℕ} (e : (Fin n → ℂ) ≃L[ℂ] E) (x₀ : M) (a b : Fin n) :
    ContDiffOn ℝ ∞ (fun z ↦ kahlerHermMat e (RoughForm.inChartAt τ.1 x₀ z) a b)
      (extChartAt 𝓘(ℂ, E) x₀).target := by
  have _ : IsManifold 𝓘(ℝ, E) ((∞ : WithTop ℕ∞) + 1) M := by
    simpa using (inferInstance : IsManifold 𝓘(ℝ, E) ∞ M)
  have hτ_sm : ContDiffOn ℝ ∞ (RoughForm.inChartAt τ.1 x₀) (extChartAt 𝓘(ℝ, E) x₀).target := by
    have h1 := τ.isSmoothForm.contDiffOn_inChartAt_interior_target x₀
    rwa [(isOpen_extChartAt_target x₀).interior_eq] at h1
  let v1 : Fin 2 → E := ![e (eVec a), Complex.I • e (eVec b)]
  let v2 : Fin 2 → E := ![e (eVec a), e (eVec b)]
  let L : (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] ℂ := LinearMap.mkContinuous
    { toFun := fun α ↦ (2 : ℂ)⁻¹ * ((α v1 : ℂ) + Complex.I * (α v2 : ℂ))
      map_add' := fun _ _ ↦ by simp; ring
      map_smul' := fun _ _ ↦ by simp [Complex.real_smul]; ring }
    ((∏ k : Fin 2, ‖v1 k‖) + ∏ k : Fin 2, ‖v2 k‖) fun α ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, norm_mul, norm_inv, Complex.norm_ofNat]
      have h1 : ‖(α v1 : ℂ)‖ ≤ ‖α‖ * ∏ k : Fin 2, ‖v1 k‖ := by
        rw [Complex.norm_real]; exact α.le_opNorm v1
      have h2 : ‖Complex.I * (α v2 : ℂ)‖ ≤ ‖α‖ * ∏ k : Fin 2, ‖v2 k‖ := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]; exact α.le_opNorm v2
      have h3 := (norm_add_le (α v1 : ℂ) (Complex.I * (α v2 : ℂ))).trans (add_le_add h1 h2)
      have hnn : 0 ≤ ((∏ k : Fin 2, ‖v1 k‖) + ∏ k : Fin 2, ‖v2 k‖) * ‖α‖ := by positivity
      linarith
  exact L.contDiff.comp_contDiffOn hτ_sm

private lemma exists_hermInvHolder [FiniteDimensional ℂ E]
    (A : HolomorphicAtlas E M) {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E)
    {n : ℕ} (e : (Fin n → ℂ) ≃L[ℂ] E) {α : ℝ≥0} (hα : α ≤ 1)
    (i : Fin A.nCharts) (p q : Fin n) :
    ∃ h : HolderSpace α E ℂ, ∀ z ∈ tsupport (A.ρChart i),
      h z = (kahlerHermMat e (RoughForm.inChartAt τ.1 (A.center i) z))⁻¹ p q := by
  have _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
  set x₀ := A.center i; set T := (extChartAt 𝓘(ℂ, E) x₀).target; have hψ := A.ψChart_spec i
  have hinv_sm := contDiffOn_matrix_inv_entry (contDiffOn_kahlerHermMat_entry e x₀)
    (fun z hz ↦ (kahlerHermMat_inChartAt_posDef e hτ x₀ hz).det_pos.ne') p q
  let F : E → ℂ := fun z ↦
    (A.ψChart i z : ℂ) * (kahlerHermMat e (RoughForm.inChartAt τ.1 x₀ z))⁻¹ p q
  have hψ_T : tsupport (A.ψChart i) ⊆ T :=
    hψ.2.2.1.trans ((A.ball₁_subset_target i).trans (chart_target_eq A i).subset)
  have hF_sm : ContDiff ℝ ∞ F := contDiff_iff_contDiffAt.mpr fun z ↦ by
    by_cases hz : z ∈ T
    · exact ((Complex.ofRealCLM.contDiff.comp hψ.1).contDiffAt).mul
        (hinv_sm.contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hz))
    · refine contDiffAt_const (c := (0 : ℂ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds (fun h ↦ hz (hψ_T h))] with w hw
      simp [F, image_eq_zero_of_notMem_tsupport hw]
  have hF_supp : HasCompactSupport F := hψ.2.1.of_isClosed_subset (isClosed_tsupport F)
    (closure_minimal (fun z hz ↦ subset_tsupport _ fun h0 ↦ hz (by simp [F, h0]))
      (isClosed_tsupport _))
  refine ⟨contDiffCompactToHolder hα hF_sm hF_supp, fun z hz ↦ ?_⟩
  rw [contDiffCompactToHolder_apply]; simp only [F, hψ.2.2.2.1 z hz, Complex.ofReal_one, one_mul]

private lemma exists_detRatioMap [FiniteDimensional ℂ E] [T2Space M]
    (A : HolomorphicAtlas E M) {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E)
    {n : ℕ} (e : (Fin n → ℂ) ≃L[ℂ] E) {α : ℝ≥0} (hα : α ≤ 1) :
    ∃ (Φ : ManifoldC2Alpha A α → ManifoldC0Alpha A α)
      (D : ManifoldC2Alpha A α →L[ℝ] ManifoldC0Alpha A α),
      (∀ v x, Φ v x = detRatioVal e τ v x) ∧ (∀ x, Φ 0 x = 1) ∧
      (∀ v x, D v x = (1 / 2 : ℝ) * kahlerLaplacian hτ (v : M → ℝ) x) ∧
      HasStrictFDerivAt Φ D 0 := by
  have _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
  choose Hinv hHinv using fun i p q ↦ exists_hermInvHolder A hτ e hα i p q
  let loc (i : Fin A.nCharts) : ManifoldC2Alpha A α →L[ℝ] C2HolderSpace α E ℝ :=
    ManifoldC2Alpha.localizeCLM A hα i (A.bump_spec i).1 (A.bump_spec i).2.1
      ((A.bump_spec i).2.2.1.trans (A.ball₂_subset_target i))
  let ρH (i : Fin A.nCharts) : HolderSpace α E ℝ :=
    contDiffCompactToHolder hα (A.contDiff_ρChart i) (A.hasCompactSupport_ρChart i)
  let mulC := (ContinuousLinearMap.mul ℝ ℂ).compHolder₂ (α := α) (X := E)
  let mulR := (ContinuousLinearMap.mul ℝ ℝ).compHolder₂ (α := α) (X := E)
  let reH : HolderSpace α E ℂ →L[ℝ] HolderSpace α E ℝ := HolderSpace.compLeftL Complex.reCLM
  let leviCLM (i : Fin A.nCharts) (p q : Fin n) : ManifoldC2Alpha A α →L[ℝ] HolderSpace α E ℂ :=
    (leviEvalC2CLM (e (eVec p)) (e (eVec q)) (Complex.I • e (eVec p))
      (Complex.I • e (eVec q))).comp (loc i)
  let Amat (i : Fin A.nCharts) (p q : Fin n) : ManifoldC2Alpha A α →L[ℝ] HolderSpace α E ℂ :=
    ∑ r : Fin n, (mulC (Hinv i p r)).comp (leviCLM i r q)
  let detComp (i : Fin A.nCharts) (v : ManifoldC2Alpha A α) : HolderSpace α E ℝ :=
    mulR (ρH i) (reH (holderDetOneAdd (Amat i) v))
  let trComp (i : Fin A.nCharts) : ManifoldC2Alpha A α →L[ℝ] HolderSpace α E ℝ :=
    (mulR (ρH i)).comp (reH.comp (∑ p : Fin n, Amat i p p))
  have hlevi_eq (i : Fin A.nCharts) (p q : Fin n) (v : ManifoldC2Alpha A α)
      {z : E} (hz : z ∈ A.ball₁ i) : leviCLM i p q v z =
        leviMat (fun w ↦ v ((extChartAt 𝓘(ℂ, E) (A.center i)).symm (e w))) (e.symm z) p q := by
    simp only [leviCLM, ContinuousLinearMap.comp_apply, leviEvalC2CLM_apply]
    have hev := localizeCLM_eventuallyEq_chart A hα i v hz
    have hvc2 := contDiffAt_inChart (ManifoldC2Alpha.contMDiff_two v) (A.center i)
      (chart_target_eq A i ▸ A.ball₁_subset_target i hz)
    have hcomp := leviForm_comp_apply (f := v ∘ (extChartAt 𝓘(ℂ, E) (A.center i)).symm)
      (g := e) (b := e.symm z) (by rwa [e.apply_symm_apply])
      (e.toContinuousLinearMap.contDiff.contDiffAt) (eVec p) (eVec q)
    rw [e.hasFDerivAt.fderiv, ContinuousLinearEquiv.coe_coe, e.apply_symm_apply] at hcomp
    rw [show leviForm (loc i v : E → ℝ) z (e (eVec p)) (e (eVec q)) =
        leviForm (v ∘ (extChartAt 𝓘(ℂ, E) (A.center i)).symm) z (e (eVec p)) (e (eVec q)) by
      simp only [leviForm_def, loc, hev.fderiv.fderiv_eq], ← hcomp]; rfl
  have hAmat_eq (i : Fin A.nCharts) (p q : Fin n) (v : ManifoldC2Alpha A α)
      {z : E} (hz : z ∈ tsupport (A.ρChart i)) : Amat i p q v z =
        ((kahlerHermMat e (RoughForm.inChartAt τ.1 (A.center i) z))⁻¹ *
          leviMat (fun w ↦ v ((extChartAt 𝓘(ℂ, E) (A.center i)).symm (e w))) (e.symm z)) p q := by
    simp only [Amat, FunLike.coe_sum, Finset.sum_apply, HolderSpace.sum_apply,
      ContinuousLinearMap.comp_apply, mulC, ContinuousLinearMap.compHolder₂_apply,
      ContinuousLinearMap.mul_apply', Matrix.mul_apply]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [hHinv i p r z hz, hlevi_eq i r q v (A.tsupport_ρChart_subset i hz)]
  have hce_eq (i : Fin A.nCharts) (F : M → ℝ) {z : E} (hz : z ∈ tsupport (A.ρChart i)) :
      chartEval A i F z = F ((extChartAt 𝓘(ℂ, E) (A.center i)).symm (e (e.symm z))) ∧
      e (e.symm z) ∈ (extChartAt 𝓘(ℂ, E) (A.center i)).target := by
    have hzt := A.ball₁_subset_target i (A.tsupport_ρChart_subset i hz)
    refine ⟨?_, by rw [e.apply_symm_apply, ← chart_target_eq A i]; exact hzt⟩
    rw [chartEval_of_mem A i F hzt, e.apply_symm_apply]; rfl
  have hdet_eq (v : ManifoldC2Alpha A α) (i : Fin A.nCharts) (z : E) :
      detComp i v z = A.ρChart i z * chartEval A i (detRatioVal e τ v) z := by
    simp only [detComp, mulR, reH, ContinuousLinearMap.compHolder₂_apply,
      ContinuousLinearMap.mul_apply', HolderSpace.compLeftL_apply, Complex.reCLM_apply,
      ρH, contDiffCompactToHolder_apply, holderDetOneAdd_apply]
    by_cases hz : z ∈ tsupport (A.ρChart i)
    · obtain ⟨hce, hzt⟩ := hce_eq i (detRatioVal e τ v) hz
      rw [hce, detRatioVal_eq_chart e hτ (ManifoldC2Alpha.contMDiff_two v) (A.center i) hzt,
        e.apply_symm_apply]
      congr 3; ext p q; simp only [Matrix.add_apply, Matrix.of_apply, hAmat_eq i p q v hz]
    · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul, zero_mul]
  have htr_eq (v : ManifoldC2Alpha A α) (i : Fin A.nCharts) (z : E) : trComp i v z = A.ρChart i z *
        chartEval A i (fun x ↦ (1 / 2 : ℝ) * kahlerLaplacian hτ (v : M → ℝ) x) z := by
    simp only [trComp, mulR, reH, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.compHolder₂_apply, ContinuousLinearMap.mul_apply',
      HolderSpace.compLeftL_apply, Complex.reCLM_apply, FunLike.coe_sum,
      Finset.sum_apply, HolderSpace.sum_apply, ρH, contDiffCompactToHolder_apply]
    by_cases hz : z ∈ tsupport (A.ρChart i)
    · obtain ⟨hce, hzt⟩ := hce_eq i (fun x ↦ (1 / 2 : ℝ) * kahlerLaplacian hτ (v : M → ℝ) x) hz
      rw [hce, kahlerLaplacian_eq_two_mul_trace_leviMat e hτ (ManifoldC2Alpha.contMDiff_two v)
        (A.center i) hzt, e.apply_symm_apply]; congr 1
      rw [show (1 / 2 : ℝ) * (2 * _) = _ by ring, Matrix.trace, Complex.re_sum, Complex.re_sum]
      exact Finset.sum_congr rfl fun p _ ↦ congrArg Complex.re (hAmat_eq i p p v hz)
    · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul, zero_mul]
  let Φ : ManifoldC2Alpha A α → ManifoldC0Alpha A α := fun v ↦
    ManifoldC0Alpha.ofComponents (fun i ↦ detComp i v) (detRatioVal e τ v) (hdet_eq v)
  let Dfun : ManifoldC2Alpha A α → ManifoldC0Alpha A α := fun v ↦
    ManifoldC0Alpha.ofComponents (fun i ↦ trComp i v)
      (fun x ↦ (1 / 2 : ℝ) * kahlerLaplacian hτ (v : M → ℝ) x) (htr_eq v)
  have hΦ_val (v : ManifoldC2Alpha A α) (i) := ofComponents_val A _ _ (hdet_eq v) i
  have hD_val (v : ManifoldC2Alpha A α) (i) := ofComponents_val A _ _ (htr_eq v) i
  let D : ManifoldC2Alpha A α →L[ℝ] ManifoldC0Alpha A α := LinearMap.mkContinuous
    { toFun := Dfun
      map_add' := fun u v ↦ Subtype.ext <| funext fun i ↦ by
        rw [hD_val (u + v) i, map_add, ← hD_val u i, ← hD_val v i]; rfl
      map_smul' := fun c u ↦ Subtype.ext <| funext fun i ↦ by
        rw [hD_val (c • u) i, map_smul, ← hD_val u i]; rfl }
    (∑ i : Fin A.nCharts, ‖trComp i‖) fun v ↦ by
      rw [← Submodule.norm_coe]
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg
        (Finset.sum_nonneg fun j _ ↦ norm_nonneg (trComp j)) (norm_nonneg v))).mpr fun i ↦ ?_
      change ‖(Dfun v).1 i‖ ≤ _; rw [show (Dfun v).1 i = trComp i v from hD_val v i]
      exact ((trComp i).le_opNorm v).trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun j _ ↦ norm_nonneg (trComp j)) (Finset.mem_univ i))
        (norm_nonneg v))
  have hpi := (hasStrictFDerivAt_pi.mpr fun i : Fin A.nCharts ↦ by
      change HasStrictFDerivAt (fun v : ManifoldC2Alpha A α ↦ (Φ v).1 i)
        ((ContinuousLinearMap.proj i).comp ((Submodule.subtypeL _).comp D)) 0
      rw [show (fun v ↦ (Φ v).1 i) = detComp i from funext fun v ↦ hΦ_val v i,
        show ((ContinuousLinearMap.proj i).comp ((Submodule.subtypeL _).comp D)) = trComp i by
          ext v z; exact congrArg (fun f : HolderSpace α E ℝ ↦ f z) (hD_val v i)]
      exact ((mulR (ρH i)).hasStrictFDerivAt.comp _
        (reH.hasStrictFDerivAt.comp _ (hasStrictFDerivAt_holderDetOneAdd (Amat i)))).congr_fderiv
        (by ext v z; rfl)).congr_fderiv (by ext v i z; rfl : _ = (Submodule.subtypeL _).comp D)
  have hstrict : HasStrictFDerivAt Φ D 0 := by
    rw [hasStrictFDerivAt_iff_isLittleO] at hpi ⊢
    simpa only [Submodule.coe_subtypeL, Submodule.coe_subtype, ContinuousLinearMap.comp_apply,
      ← Submodule.coe_sub, Asymptotics.isLittleO_iff, Submodule.norm_coe] using hpi
  refine ⟨Φ, D, fun v x ↦ ManifoldC0Alpha.ofComponents_apply _ _ _ x, fun x ↦ ?_,
    fun v x ↦ ManifoldC0Alpha.ofComponents_apply _ _ _ x, hstrict⟩
  rw [ManifoldC0Alpha.ofComponents_apply]; dsimp only [detRatioVal]
  have hzero_mat : leviMat (fun z ↦ (0 : ManifoldC2Alpha A α) ((extChartAt 𝓘(ℂ, E) x).symm (e z)))
      (e.symm (extChartAt 𝓘(ℂ, E) x x)) = 0 := by
    ext p q
    rw [leviMat_def, show (fun z ↦ (0 : ManifoldC2Alpha A α) ((extChartAt 𝓘(ℂ, E) x).symm (e z))) =
      fun _ ↦ (0 : ℝ) from funext fun _ ↦ ManifoldC2Alpha.zero_apply _]
    apply Complex.ext <;> simp [re_leviForm_apply, im_leviForm_apply]
  rw [hzero_mat, Matrix.mul_zero, add_zero, Matrix.det_one, Complex.one_re]
end DetRatio

/-! ### Part 3: Small-norm positivity, continuous exponential family, and wedge-power match -/
section OpennessHelpers
private lemma hasStrictFDerivAt_exp_neg_smul_sub {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : Submodule ℝ X) {Φ : X → Y} {D : X →L[ℝ] Y} (hΦ : HasStrictFDerivAt Φ D 0) :
    HasStrictFDerivAt (fun p : S × ℝ ↦ Real.exp (-p.2) • Φ (p.1 : X))
      ((D.comp S.subtypeL).comp (ContinuousLinearMap.fst ℝ S ℝ) -
        (ContinuousLinearMap.snd ℝ S ℝ).smulRight (Φ 0)) (0, 0) := by
  have hΦS : HasStrictFDerivAt (fun v : S ↦ Φ (v : X)) (D.comp S.subtypeL) 0 :=
    hΦ.comp 0 S.subtypeL.hasStrictFDerivAt
  have h1 : HasStrictDerivAt (fun b : ℝ ↦ Real.exp (-b)) (-1) 0 := by
    have hcomp := (Real.hasStrictDerivAt_exp (-(0 : ℝ))).comp (0 : ℝ) (hasStrictDerivAt_neg (0 : ℝ))
    simpa only [Function.comp_def, neg_zero, Real.exp_zero, mul_neg_one] using hcomp
  have hexp : HasStrictFDerivAt (fun p : S × ℝ ↦ Real.exp (-p.2))
      (-(ContinuousLinearMap.snd ℝ S ℝ)) (0, 0) := by
    refine (h1.hasStrictFDerivAt.comp (0, 0)
      (hasStrictFDerivAt_snd (𝕜 := ℝ) (E := S) (F := ℝ))).congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨v, b⟩; simp
  have hΦ' : HasStrictFDerivAt (fun p : S × ℝ ↦ Φ (p.1 : X))
      ((D.comp S.subtypeL).comp (ContinuousLinearMap.fst ℝ S ℝ)) (0, 0) :=
    hΦS.comp (0, 0) (hasStrictFDerivAt_fst (𝕜 := ℝ) (E := S) (F := ℝ))
  refine (hexp.smul hΦ').congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨v, b⟩; simp [sub_eq_add_neg, add_comm]

private lemma openPartialHomeomorph_of_strictFDeriv {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Ψ : X → Y) (L : X ≃L[ℝ] Y) (p0 : X) (h : HasStrictFDerivAt Ψ (L : X →L[ℝ] Y) p0) :
    ∃ f : OpenPartialHomeomorph X Y, (∀ x, f x = Ψ x) ∧ p0 ∈ f.source ∧ Ψ p0 ∈ f.target :=
  ⟨h.toOpenPartialHomeomorph Ψ, fun _ ↦ rfl, h.mem_toOpenPartialHomeomorph_source,
    h.image_mem_toOpenPartialHomeomorph_target⟩

private lemma continuousOn_sum_fin {X : Type*} [TopologicalSpace X] {n : ℕ} {s : Set X}
    {f : Fin n → X → ℝ} (hf : ∀ i, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i : Fin n, f i x) s := by
  have h : ∀ t : Finset (Fin n), ContinuousOn (fun x ↦ ∑ i ∈ t, f i x) s := by
    classical intro t; induction t using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | insert a t ha ih => simp_rw [Finset.sum_insert ha]; exact (hf a).add ih
  exact h Finset.univ

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
private lemma exists_small_norm_pos [T2Space M]
    (A : HolomorphicAtlas E M) {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E)
    {n : ℕ} (e : (Fin n → ℂ) ≃L[ℂ] E) (hn0 : 0 < n) {α : ℝ≥0} (hα : α ≤ 1) :
    ∃ r_pos : ℝ, 0 < r_pos ∧ ∀ v : ManifoldC2Alpha A α, ‖v‖ < r_pos →
      ∀ x : M, ∀ w : TangentSpace 𝓘(ℝ, E) x, w ≠ 0 → 0 < (τ.1 x + leviTwoForm E (v : M → ℝ) x)
          ![w, SmoothAlmostComplexStructure.ofComplexManifold E M x w] := by
  have _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let loc (i : Fin A.nCharts) : ManifoldC2Alpha A α →L[ℝ] C2HolderSpace α E ℝ :=
    ManifoldC2Alpha.localizeCLM A hα i (A.bump_spec i).1 (A.bump_spec i).2.1
      ((A.bump_spec i).2.2.1.trans (A.ball₂_subset_target i))
  have hS_ne : (Metric.sphere (0 : E) 1).Nonempty := by
    let w0 : E := e (eVec ⟨0, hn0⟩)
    have hw0 : w0 ≠ 0 := fun h ↦ by
      have h1 := congrArg (fun z : Fin n → ℂ ↦ z ⟨0, hn0⟩) (e.injective (h.trans (map_zero e).symm))
      simp at h1
    exact ⟨‖w0‖⁻¹ • w0, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]⟩
  have hchart_lb (i : Fin A.nCharts) : ∃ c : ℝ, 0 < c ∧ ∀ z ∈ A.closedBall₁ i, ∀ w : E,
        c * ‖w‖ ^ 2 ≤ RoughForm.inChartAt τ.1 (A.center i) z ![w, Complex.I • w] := by
    set x₀ := A.center i; set K := A.closedBall₁ i
    have hK_tgt : K ⊆ (extChartAt 𝓘(ℂ, E) x₀).target :=
      ((closedBall_subset_ball (by linarith [A.r_pos i] : A.r i < 2 * A.r i)).trans
        (A.ball₂_subset_target i)).trans (chart_target_eq A i).subset
    let g : E × E → ℝ := fun p ↦ RoughForm.inChartAt τ.1 x₀ p.1 ![p.2, Complex.I • p.2]
    have hg_eq (p : E × E) (hp : p.1 ∈ K) : g p = 2 * ∑ a : Fin n, ∑ b : Fin n,
        (star (e.symm p.2 a) *
          (kahlerHermMat e (RoughForm.inChartAt τ.1 x₀ p.1) a b * e.symm p.2 b)).re := by
      have hev := kahlerHermMat_eval e (inChartAt_kahler_invariant hτ x₀ (hK_tgt hp))
        (e.symm p.2) (e.symm p.2)
      have halt : RoughForm.inChartAt τ.1 x₀ p.1 ![p.2, p.2] = 0 :=
        (RoughForm.inChartAt τ.1 x₀ p.1).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
      rw [e.apply_symm_apply, halt, Complex.ofReal_zero, mul_zero, add_zero] at hev
      have hre := congrArg Complex.re hev
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl, Complex.re_ofReal_mul, Complex.ofReal_re] at hre
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Complex.re_sum] at hre
      dsimp only [g]; rw [← hre, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    have hg_cont : ContinuousOn g (K ×ˢ Metric.sphere (0 : E) 1) := by
      have hH (a b : Fin n) : ContinuousOn
          (fun p : E × E ↦ kahlerHermMat e (RoughForm.inChartAt τ.1 x₀ p.1) a b)
          (K ×ˢ Metric.sphere (0 : E) 1) :=
        ((contDiffOn_kahlerHermMat_entry e x₀ a b).continuousOn.mono hK_tgt).comp
          continuous_fst.continuousOn fun p hp ↦ hp.1
      refine (continuousOn_const.mul (continuousOn_sum_fin fun a ↦
        continuousOn_sum_fin fun b ↦ Complex.continuous_re.comp_continuousOn
          (((continuous_star.comp ((continuous_apply a).comp
            (e.symm.continuous.comp continuous_snd))).continuousOn).mul
            ((hH a b).mul (((continuous_apply b).comp
              (e.symm.continuous.comp continuous_snd)).continuousOn))))).congr
        fun p hp ↦ hg_eq p hp.1
    have hK_ne : K.Nonempty := ⟨A.chart i (A.center i), mem_closedBall_self (A.r_pos i).le⟩
    obtain ⟨p_min, hp_mem, hp_min⟩ :=
      ((isCompact_closedBall _ _).prod (isCompact_sphere (0 : E) 1)).exists_isMinOn
        (hK_ne.prod hS_ne) hg_cont
    have hc_pos : 0 < g p_min := by
      have hne : e.symm p_min.2 ≠ 0 := fun h0 ↦ by
        have h1 : ‖p_min.2‖ = 1 := mem_sphere_zero_iff_norm.mp hp_mem.2
        rw [e.symm.injective (h0.trans (map_zero e.symm).symm), norm_zero] at h1; norm_num at h1
      have hre := (Complex.pos_iff.mp ((Matrix.posDef_iff_dotProduct_mulVec.mp
        (kahlerHermMat_inChartAt_posDef e hτ x₀ (hK_tgt hp_mem.1))).2 hne)).1
      rw [hg_eq p_min hp_mem.1]
      simpa only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Complex.re_sum]
        using mul_pos two_pos hre
    refine ⟨g p_min, hc_pos, fun z hz w ↦ ?_⟩
    by_cases hw : w = 0
    · subst hw; simp [(RoughForm.inChartAt τ.1 x₀ z).map_eq_zero_of_eq
        (![0, (0 : E)]) (i := 0) (j := 1) rfl (by decide)]
    · set r : ℝ := ‖w‖; have hr : 0 < r := norm_pos_iff.mpr hw; let w1 : E := r⁻¹ • w
      have hw1 : w1 ∈ Metric.sphere (0 : E) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
        exact inv_mul_cancel₀ hr.ne'
      have hhom : g (z, w) = r ^ 2 * g (z, w1) := by
        have hw_eq : w = r • w1 := by simp [w1, smul_smul, mul_inv_cancel₀ hr.ne']
        have harg : ![w, Complex.I • w] = fun k : Fin 2 ↦ r • (![w1, Complex.I • w1] k) := by
          ext k; fin_cases k <;> simp [hw_eq, smul_comm r Complex.I w1]
        dsimp only [g]; rw [harg, (RoughForm.inChartAt τ.1 x₀ z).map_smul_univ]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hle : g p_min ≤ g (z, w1) := hp_min ⟨hz, hw1⟩
      change g p_min * r ^ 2 ≤ g (z, w); rw [hhom]; nlinarith [sq_nonneg r]
  choose ci hci_pos hci_le using hchart_lb; let ri (i : Fin A.nCharts) := ci i / (‖loc i‖ + 1)
  have hfold : ∀ s : Finset (Fin A.nCharts),
      0 < s.fold min 1 ri ∧ ∀ i ∈ s, s.fold min 1 ri ≤ ri i := by
    classical intro s; induction s using Finset.induction_on with
    | empty => exact ⟨one_pos, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
    | insert a s ha ih =>
      rw [Finset.fold_insert ha]
      refine ⟨lt_min (div_pos (hci_pos a) (by linarith [norm_nonneg (loc a)])) ih.1, fun i hi ↦
        (Finset.mem_insert.mp hi).elim (fun h ↦ h ▸ min_le_left _ _)
          fun his ↦ (min_le_right _ _).trans (ih.2 i his)⟩
  refine ⟨Finset.univ.fold min 1 ri, (hfold Finset.univ).1, fun v hv x w hw ↦ ?_⟩
  obtain ⟨i, hx_src, hx_ball⟩ := A.cover x; set x₀ := A.center i; set z : E := A.chart i x
  have hz_tgt := chart_target_eq A i ▸ A.ball₁_subset_target i hx_ball
  have hx_eq : (extChartAt 𝓘(ℂ, E) x₀).symm z = x := (A.chart i).left_inv hx_src
  have hx_eqR : (extChartAt 𝓘(ℝ, E) x₀).symm z = x := (A.chart i).left_inv hx_src
  obtain ⟨_, hd_inv, hlevi_tr⟩ := chartTransition_jacobian_and_leviForm x₀ hz_tgt
  let wE : E :=
    fderiv ℂ ((extChartAt 𝓘(ℂ, E) x₀) ∘ (extChartAt 𝓘(ℂ, E) ((extChartAt 𝓘(ℂ, E) x₀).symm z)).symm)
      (extChartAt 𝓘(ℂ, E) ((extChartAt 𝓘(ℂ, E) x₀).symm z) ((extChartAt 𝓘(ℂ, E) x₀).symm z)) w
  have hwE_ne : wE ≠ 0 := fun h0 ↦ hw (by
    have h1 := hd_inv w; change mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm
      (range 𝓘(ℝ, E)) z wE = w at h1; rw [h0] at h1; exact h1.symm.trans (map_zero _))
  have hpair : (fun k : Fin 2 ↦ mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm
      (range 𝓘(ℝ, E)) z (![wE, Complex.I • wE] k)) =
      ![w, SmoothAlmostComplexStructure.ofComplexManifold E M x w] := by
    ext k; fin_cases k
    · exact hd_inv w
    · have h1 := mfderivWithin_extChartAt_symm_smul (𝕜 := ℝ) (𝕜' := ℂ)
        (hz_tgt : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target) Complex.I wE
      let w0 : E := w
      have h2 : (Complex.I • ContinuousLinearMap.id ℝ E)
          (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm
            (range 𝓘(ℝ, E)) z wE) = Complex.I • w0 := by rw [hd_inv w]; rfl
      exact h1.trans (h2.trans
        (SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) x w0).symm)
  have hτ_val : τ.1 x ![w, SmoothAlmostComplexStructure.ofComplexManifold E M x w] =
      RoughForm.inChartAt τ.1 x₀ z ![wE, Complex.I • wE] := by
    rw [RoughForm.inChartAt_apply]; change τ.1 x _ = τ.1 ((extChartAt 𝓘(ℝ, E) x₀).symm z) _
    rw [hx_eqR]; congr 1; exact hpair.symm
  obtain ⟨hv_xc2, hlevi_eq⟩ :=
    hlevi_tr (contDiffAt_inChart (ManifoldC2Alpha.contMDiff_two v) x₀ hz_tgt)
  have hlevi_val : leviTwoForm E (v : M → ℝ) x ![w,
      SmoothAlmostComplexStructure.ofComplexManifold E M x w] =
      2 * (leviForm ((v : M → ℝ) ∘ (extChartAt 𝓘(ℂ, E) x₀).symm) z wE wE).re := by
    let w0 : E := w; rw [SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) x w,
      leviTwoForm_eval_I (hx_eq ▸ hv_xc2) w0 w0]
    have h1 := hlevi_eq w0 w0; rw [hx_eq] at h1
    rw [h1, show fderiv ℂ ((extChartAt 𝓘(ℂ, E) x₀) ∘ (extChartAt 𝓘(ℂ, E) x).symm)
      (extChartAt 𝓘(ℂ, E) x x) w0 = wE by rw [← hx_eq]]
  have hlevi_bd : |2 * (leviForm ((v : M → ℝ) ∘ (extChartAt 𝓘(ℂ, E) x₀).symm) z wE wE).re| ≤
      ‖loc i‖ * ‖v‖ * ‖wE‖ ^ 2 := by
    set H := (loc i v).secondFDeriv z; have hev := localizeCLM_eventuallyEq_chart A hα i v hx_ball
    have heq : (leviForm ((v : M → ℝ) ∘ (extChartAt 𝓘(ℂ, E) x₀).symm) z wE wE).re =
        (H wE wE + H (Complex.I • wE) (Complex.I • wE)) / 4 := by
      rw [re_leviForm_apply, ← hev.fderiv.fderiv_eq, (loc i v).fderiv_eq_fderiv,
        (loc i v).fderiv_fderiv_eq z]
    have h1 : |H wE wE| ≤ ‖H‖ * ‖wE‖ ^ 2 := by
      rw [← Real.norm_eq_abs, sq, ← mul_assoc]; exact H.le_opNorm₂ wE wE
    have h2 : |H (Complex.I • wE) (Complex.I • wE)| ≤ ‖H‖ * ‖wE‖ ^ 2 := by
      rw [← Real.norm_eq_abs, sq, ← mul_assoc]
      simpa only [norm_smul, Complex.norm_I, one_mul] using
        H.le_opNorm₂ (Complex.I • wE) (Complex.I • wE)
    have h3 : ‖H‖ ≤ ‖loc i‖ * ‖v‖ := (HolderSpace.norm_apply_le _ z).trans
      (((loc i v).norm_secondFDeriv_le).trans ((loc i).le_opNorm v))
    rw [heq, show 2 * ((H wE wE + H (Complex.I • wE) (Complex.I • wE)) / 4) =
        (H wE wE + H (Complex.I • wE) (Complex.I • wE)) / 2 by ring,
      abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h4 : |H wE wE + H (Complex.I • wE) (Complex.I • wE)| / 2 ≤ ‖H‖ * ‖wE‖ ^ 2 := by
      linarith [abs_add_le (H wE wE) (H (Complex.I • wE) (Complex.I • wE))]
    exact h4.trans (mul_le_mul_of_nonneg_right h3 (sq_nonneg _))
  have hτ_ge := hci_le i z (ball_subset_closedBall hx_ball) wE
  have hmul_lt : ‖loc i‖ * ‖v‖ < ci i := by
    have h1 := (lt_div_iff₀ (by linarith [norm_nonneg (loc i)])).mp
      (hv.trans_le ((hfold Finset.univ).2 i (Finset.mem_univ i)))
    nlinarith [norm_nonneg v]
  rw [ContinuousAlternatingMap.add_apply, hτ_val, hlevi_val]
  linarith [(abs_le.mp hlevi_bd).1,
    mul_lt_mul_of_pos_right hmul_lt (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hwE_ne))]

private lemma continuousAt_ofSmooth_exp_sub [T2Space M]
    (A : HolomorphicAtlas E M) {α : ℝ≥0} (hα : α ≤ 1)
    (F : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (t₀ : ℝ) :
    ContinuousAt
      (fun t : ℝ ↦ ManifoldC0Alpha.ofSmooth A hα (expContMDiffMap ((t - t₀) • F))) t₀ := by
  have _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let g (t : ℝ) := ManifoldC0Alpha.ofSmooth A hα (expContMDiffMap ((t - t₀) • F))
  let Fh := ManifoldC0Alpha.ofSmooth A hα F
  let c1 := ManifoldC0Alpha.ofSmooth A hα (ContMDiffMap.const 1)
  have hgt0 : g t₀ = c1 := ManifoldC0Alpha.ext fun x ↦ by
    simp [g, c1, ManifoldC0Alpha.ofSmooth_apply]
  let M_F : ℝ := A.nCharts * ‖Fh‖; have hMF_nn : 0 ≤ M_F := by positivity
  have hMF_le (x : M) : |F x| ≤ M_F := by
    simpa only [Fh, ManifoldC0Alpha.ofSmooth_apply] using ManifoldC0Alpha.abs_apply_le Fh x
  have hchart_lip (i : Fin A.nCharts) :
      ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, |t - t₀| ≤ 1 → ‖(g t - g t₀).1 i‖ ≤ K * |t - t₀| := by
    let ρH := contDiffCompactToHolder hα (A.contDiff_ρChart i) (A.hasCompactSupport_ρChart i)
    let fH := ManifoldC0Alpha.localizeCLM A hα i (A.ψChart_spec i).1 (A.ψChart_spec i).2.1
      ((A.ψChart_spec i).2.2.1.trans (A.ball₁_subset_target i)) Fh
    let E1 : ℝ := Real.exp M_F; let Csup : ℝ := ‖ρH‖ * (E1 * M_F)
    let Chold : ℝ := ‖ρH‖ * (E1 * M_F) + ‖ρH‖ * (E1 * ‖fH‖)
    refine ⟨Csup + Chold, by positivity, fun t ht ↦ ?_⟩; set s : ℝ := t - t₀
    have hexp_lip (a b : ℝ) (ha : |a| ≤ M_F) (hb : |b| ≤ M_F) :
        |Real.exp (s * a) - Real.exp (s * b)| ≤ |s| * E1 * |a - b| := by
      have hderiv : ∀ u ∈ uIcc a b,
          HasDerivAt (fun x ↦ Real.exp (s * x)) (s * Real.exp (s * u)) u := fun u _ ↦ by
        simpa only [Function.comp_def, id_eq, mul_one, mul_comm (Real.exp (s * u)) s] using
          (Real.hasDerivAt_exp (s * u)).comp u ((hasDerivAt_id u).const_mul s)
      have hbd : ∀ u ∈ uIcc a b, ‖s * Real.exp (s * u)‖ ≤ |s| * E1 := fun u hu ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hu_le : |u| ≤ M_F := by
          rcases le_total a b with hab | hba
          · rw [uIcc_of_le hab] at hu
            exact abs_le.mpr ⟨by linarith [(abs_le.mp ha).1, hu.1],
              by linarith [(abs_le.mp hb).2, hu.2]⟩
          · rw [uIcc_of_ge hba] at hu
            exact abs_le.mpr ⟨by linarith [(abs_le.mp hb).1, hu.1],
              by linarith [(abs_le.mp ha).2, hu.2]⟩
        have hsu : s * u ≤ M_F := (abs_le.mp (by
          rw [abs_mul]; exact (mul_le_mul ht hu_le (abs_nonneg _) zero_le_one).trans
            (by rw [one_mul]))).2
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsu) (abs_nonneg s)
      simpa only [Real.norm_eq_abs, mul_assoc] using
        Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun u hu ↦ (hderiv u hu).hasDerivWithinAt) hbd (convex_uIcc a b)
          right_mem_uIcc left_mem_uIcc
    have hval_diff (z : E) : ((g t - g t₀).1 i) z = A.ρChart i z * (Real.exp (s * fH z) - 1) := by
      rw [show (g t - g t₀).1 i = (g t).1 i - (g t₀).1 i from rfl, HolderSpace.sub_apply,
        ManifoldC0Alpha.val_eq (g t) i z, ManifoldC0Alpha.val_eq (g t₀) i z, hgt0]
      by_cases hz : z ∈ tsupport (A.ρChart i)
      · have hzt := A.ball₁_subset_target i (A.tsupport_ρChart_subset i hz)
        have hfH : fH z = F ((A.chart i).symm z) := by
          rw [ManifoldC0Alpha.localizeCLM_apply, (A.ψChart_spec i).2.2.2.1 z hz, one_mul,
            chartEval_of_mem A i _ hzt]; exact ManifoldC0Alpha.ofSmooth_apply A hα F _
        rw [chartEval_of_mem A i _ hzt, chartEval_of_mem A i _ hzt, hfH]
        simp only [g, c1, ManifoldC0Alpha.ofSmooth_apply, expContMDiffMap_apply]
        change A.ρChart i z * Real.exp (s * F _) - A.ρChart i z * 1 = _; ring
      · rw [image_eq_zero_of_notMem_tsupport hz]; ring
    have hfH_bd (z : E) : |fH z| ≤ M_F := by
      rw [ManifoldC0Alpha.localizeCLM_apply]; have hψ01 := (A.ψChart_spec i).2.2.2.2 z
      by_cases hzt : z ∈ (A.chart i).target
      · rw [chartEval_of_mem A i _ hzt, abs_mul, abs_of_nonneg hψ01.1,
          show Fh ((A.chart i).symm z) = F ((A.chart i).symm z) from
            ManifoldC0Alpha.ofSmooth_apply A hα F _]
        exact (mul_le_mul hψ01.2 (hMF_le _) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
      · classical
        change |A.ψChart i z * (if z ∈ (A.chart i).target then Fh ((A.chart i).symm z) else 0)| ≤ _
        simp only [hzt, ↓reduceIte, mul_zero, abs_zero, hMF_nn]
    have hφ0 (z : E) : |Real.exp (s * fH z) - 1| ≤ |s| * E1 * M_F := by
      have h1 := hexp_lip (fH z) 0 (hfH_bd z) (by simpa using hMF_nn)
      simp only [mul_zero, Real.exp_zero, sub_zero] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (hfH_bd z) (by positivity))
    have hsup : ∀ z : E, ‖((g t - g t₀).1 i) z‖ ≤ Csup * |s| := fun z ↦ by
      rw [hval_diff z, Real.norm_eq_abs, abs_mul]
      have hρ : |A.ρChart i z| ≤ ‖ρH‖ := by
        simpa only [ρH, contDiffCompactToHolder_apply, Real.norm_eq_abs] using ρH.norm_apply_le z
      exact (mul_le_mul hρ (hφ0 z) (abs_nonneg _) (norm_nonneg _)).trans_eq (by dsimp [Csup]; ring)
    have hhold : HolderWith (Chold * |s|).toNNReal α ((g t - g t₀).1 i) := fun x y ↦ by
      rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, hval_diff x, hval_diff y,
        show A.ρChart i x * (Real.exp (s * fH x) - 1) - A.ρChart i y * (Real.exp (s * fH y) - 1) =
          (A.ρChart i x - A.ρChart i y) * (Real.exp (s * fH x) - 1) +
          A.ρChart i y * (Real.exp (s * fH x) - Real.exp (s * fH y)) by ring]
      have hρ_h : |A.ρChart i x - A.ρChart i y| ≤ ‖ρH‖ * dist x y ^ (α : ℝ) := by
        simpa only [ρH, contDiffCompactToHolder_apply, Real.dist_eq, coe_nnNorm] using
          ρH.holderWith_nnnorm.dist_le x y
      have hρ_s : |A.ρChart i y| ≤ ‖ρH‖ := by
        simpa only [ρH, contDiffCompactToHolder_apply, Real.norm_eq_abs] using ρH.norm_apply_le y
      have hφxy : |Real.exp (s * fH x) - Real.exp (s * fH y)| ≤
          |s| * E1 * (‖fH‖ * dist x y ^ (α : ℝ)) :=
        (hexp_lip (fH x) (fH y) (hfH_bd x) (hfH_bd y)).trans (mul_le_mul_of_nonneg_left
          (by simpa only [Real.dist_eq, coe_nnNorm] using fH.holderWith_nnnorm.dist_le x y)
          (by positivity))
      have htri := (abs_add_le ((A.ρChart i x - A.ρChart i y) * (Real.exp (s * fH x) - 1))
        (A.ρChart i y * (Real.exp (s * fH x) - Real.exp (s * fH y)))).trans_eq
        (by rw [abs_mul, abs_mul])
      exact htri.trans ((add_le_add (mul_le_mul hρ_h (hφ0 x) (abs_nonneg _) (by positivity))
        (mul_le_mul hρ_s hφxy (abs_nonneg _) (norm_nonneg _))).trans_eq (by dsimp [Chold]; ring))
    have hnorm := HolderSpace.norm_le_of_norm_le_of_holderWith (M := Csup * |s|)
      (K := (Chold * |s|).toNNReal) (by positivity) hsup hhold
    rw [Real.coe_toNNReal _ (by positivity)] at hnorm; exact hnorm.trans_eq (by ring)
  choose Ki hKi_nn hKi_le using hchart_lip
  let Ksum : ℝ := ∑ i : Fin A.nCharts, Ki i
  have hKsum_nn : 0 ≤ Ksum := Finset.sum_nonneg fun j _ ↦ hKi_nn j
  rw [Metric.continuousAt_iff]; intro ε hε
  refine ⟨min 1 (ε / (Ksum + 1)), lt_min one_pos (div_pos hε (by linarith)), fun t ht ↦ ?_⟩
  have ht' : |t - t₀| < min 1 (ε / (Ksum + 1)) := by simpa [Real.dist_eq] using ht
  obtain ⟨ht1, ht2⟩ := lt_min_iff.mp ht'; rw [dist_eq_norm]
  have hnorm_le : ‖g t - g t₀‖ ≤ Ksum * |t - t₀| :=
    (pi_norm_le_iff_of_nonneg (mul_nonneg hKsum_nn (abs_nonneg _))).mpr fun i ↦
      (hKi_le i t ht1.le).trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun j _ ↦ hKi_nn j) (Finset.mem_univ i)) (abs_nonneg _))
  have hmul : |t - t₀| * (Ksum + 1) < ε := (lt_div_iff₀ (by linarith)).mp ht2
  exact hnorm_le.trans_lt (by nlinarith [abs_nonneg (t - t₀)])

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
private lemma leviTwoForm_add {φ ψ : M → ℝ} {x : M}
    (hφ : ContDiffAt ℝ 2 (φ ∘ (extChartAt 𝓘(ℂ, E) x).symm) (extChartAt 𝓘(ℂ, E) x x))
    (hψ : ContDiffAt ℝ 2 (ψ ∘ (extChartAt 𝓘(ℂ, E) x).symm) (extChartAt 𝓘(ℂ, E) x x)) :
    leviTwoForm E (fun y ↦ φ y + ψ y) x = leviTwoForm E φ x + leviTwoForm E ψ x := by
  have hd2 : fderiv ℝ (fderiv ℝ ((fun y ↦ φ y + ψ y) ∘ (extChartAt 𝓘(ℂ, E) x).symm))
      (extChartAt 𝓘(ℂ, E) x x) =
      fderiv ℝ (fderiv ℝ (φ ∘ (extChartAt 𝓘(ℂ, E) x).symm)) (extChartAt 𝓘(ℂ, E) x x) +
      fderiv ℝ (fderiv ℝ (ψ ∘ (extChartAt 𝓘(ℂ, E) x).symm)) (extChartAt 𝓘(ℂ, E) x x) := by
    have hev : fderiv ℝ ((fun y ↦ φ y + ψ y) ∘ (extChartAt 𝓘(ℂ, E) x).symm) =ᶠ[𝓝
        (extChartAt 𝓘(ℂ, E) x x)]
        fun z ↦ fderiv ℝ (φ ∘ (extChartAt 𝓘(ℂ, E) x).symm) z +
          fderiv ℝ (ψ ∘ (extChartAt 𝓘(ℂ, E) x).symm) z := by
      filter_upwards [(hφ.eventually (by norm_num)).and (hψ.eventually (by norm_num))] with z hz
      exact ((hz.1.differentiableAt (by norm_num)).hasFDerivAt.add
        (hz.2.differentiableAt (by norm_num)).hasFDerivAt).fderiv
    rw [hev.fderiv_eq]
    exact (((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.add
      ((hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt).fderiv
  ext v; let v0 : E := v 0; let v1 : E := v 1
  rw [show v = ![v0, v1] by ext k; fin_cases k <;> rfl]
  change leviTwoForm E (fun y ↦ φ y + ψ y) x ![v0, v1] =
    leviTwoForm E φ x ![v0, v1] + leviTwoForm E ψ x ![v0, v1]
  rw [leviTwoForm_eval (hφ.add hψ) v0 v1, leviTwoForm_eval hφ v0 v1, leviTwoForm_eval hψ v0 v1]
  simp only [im_leviForm_apply, hd2, add_apply]; ring

private lemma wedgePow_add_leviTwoForm_eq_detRatioVal
    {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E)
    {n : ℕ} (e : (Fin n → ℂ) ≃L[ℂ] E) {v : M → ℝ}
    (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 v)
    (hpos : ∀ x : M, ∀ w : TangentSpace 𝓘(ℝ, E) x, w ≠ 0 → 0 < (τ.1 x + leviTwoForm E v x)
        ![w, SmoothAlmostComplexStructure.ofComplexManifold E M x w]) (x : M) :
    (τ.1 x + leviTwoForm E v x).wedgePow n = detRatioVal e τ v x • (τ.1 x).wedgePow n := by
  have _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let eC : EuclideanSpace ℂ (Fin n) ≃L[ℂ] E :=
    (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).toContinuousLinearEquiv.trans e
  let eR : EuclideanSpace ℂ (Fin n) ≃L[ℝ] E := { (eC.toLinearEquiv.restrictScalars ℝ) with
      continuous_toFun := eC.continuous_toFun, continuous_invFun := eC.continuous_invFun }
  set y : Fin n → ℂ := e.symm (extChartAt 𝓘(ℂ, E) x x)
  have hey : e y = extChartAt 𝓘(ℂ, E) x x := e.apply_symm_apply _
  set H0 := kahlerHermMat e (RoughForm.inChartAt τ.1 x (e y))
  set Mv := leviMat (fun z ↦ v ((extChartAt 𝓘(ℂ, E) x).symm (e z))) y
  have hv_c2 := contDiffAt_inChart hv x (mem_extChartAt_target x)
  have hv_e_c2 : ContDiffAt ℝ 2 (fun z ↦ v ((extChartAt 𝓘(ℂ, E) x).symm (e z))) y :=
    (hey.symm ▸ hv_c2).comp y
      ((e.toContinuousLinearMap.contDiff (n := 2)).restrict_scalars ℝ).contDiffAt
  have hH0_pd : H0.PosDef := kahlerHermMat_inChartAt_posDef e hτ x (hey ▸ mem_extChartAt_target x)
  have hMv_herm : Mv.IsHermitian := isHermitian_leviMat hv_e_c2
  have hpull_pair (α : TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) (a b : EuclideanSpace ℂ (Fin n)) :
      (α.compContinuousLinearMap eR.toContinuousLinearMap) ![a, Complex.I • b] =
        α ![e (WithLp.ofLp a), Complex.I • e (WithLp.ofLp b)] := by
    change α (fun k : Fin 2 ↦ eR (![a, Complex.I • b] k)) = _
    congr 1; ext k; fin_cases k
    · rfl
    · exact map_smul eC Complex.I b
  have hω₀_rep (a b : EuclideanSpace ℂ (Fin n)) :
      ((τ.1 x).compContinuousLinearMap eR.toContinuousLinearMap) ![a, Complex.I • b] =
        2 * (star (WithLp.ofLp a) ⬝ᵥ (H0 *ᵥ WithLp.ofLp b)).re := by
    have hre := congrArg Complex.re (kahlerHermMat_eval e
      (inChartAt_kahler_invariant hτ x (hey ▸ mem_extChartAt_target x))
      (WithLp.ofLp a) (WithLp.ofLp b))
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
      Complex.add_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, mul_zero,
      Complex.I_im, sub_self, add_zero] at hre
    rw [show ((τ.1 x).compContinuousLinearMap eR.toContinuousLinearMap) ![a, Complex.I • b] =
        RoughForm.inChartAt τ.1 x (e y) ![e (WithLp.ofLp a), Complex.I • e (WithLp.ofLp b)] by
      rw [hey, show extChartAt 𝓘(ℂ, E) x x = extChartAt 𝓘(ℝ, E) x x from rfl,
        RoughForm.inChartAt_extChartAt_self]; exact hpull_pair (τ.1 x) a b, ← hre]
  have hlevi_rep (a b : EuclideanSpace ℂ (Fin n)) :
      ((leviTwoForm E v x).compContinuousLinearMap eR.toContinuousLinearMap) ![a, Complex.I • b] =
        2 * (star (WithLp.ofLp a) ⬝ᵥ (Mv *ᵥ WithLp.ofLp b)).re := by
    rw [hpull_pair, leviTwoForm_eval_I hv_c2]
    have hcomp := leviForm_comp_apply (f := v ∘ (extChartAt 𝓘(ℂ, E) x).symm) (g := e) (b := y)
      (hey.symm ▸ hv_c2) (e.toContinuousLinearMap.contDiff.contDiffAt)
      (WithLp.ofLp a) (WithLp.ofLp b)
    rw [e.hasFDerivAt.fderiv, ContinuousLinearEquiv.coe_coe, hey] at hcomp
    rw [← hcomp, leviForm_eq_dotProduct_leviMat]; rfl
  have hω₁_rep (a b : EuclideanSpace ℂ (Fin n)) :
      ((τ.1 x + leviTwoForm E v x).compContinuousLinearMap eR.toContinuousLinearMap)
        ![a, Complex.I • b] = 2 * (star (WithLp.ofLp a) ⬝ᵥ ((H0 + Mv) *ᵥ WithLp.ofLp b)).re := by
    change ((τ.1 x).compContinuousLinearMap eR.toContinuousLinearMap) ![a, Complex.I • b] +
      ((leviTwoForm E v x).compContinuousLinearMap eR.toContinuousLinearMap) ![a, Complex.I • b] = _
    rw [hω₀_rep, hlevi_rep, Matrix.add_mulVec, dotProduct_add, Complex.add_re]; ring
  have hH1_pd : (H0 + Mv).PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hH0_pd.1.add hMv_herm, fun u hu ↦ ?_⟩
    have hre : 0 < (star u ⬝ᵥ ((H0 + Mv) *ᵥ u)).re := by
      have heq := hω₁_rep (WithLp.toLp 2 u) (WithLp.toLp 2 u)
      have hp := hpos x (e u) (fun h0 ↦ hu (e.injective (h0.trans (map_zero e).symm)))
      rw [SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) x (e u)] at hp
      rw [hpull_pair] at heq; linarith
    have him : 0 = (star u ⬝ᵥ ((H0 + Mv) *ᵥ u)).im := by
      have hH := hH0_pd.1.add hMv_herm
      have hconj : starRingEnd ℂ (star u ⬝ᵥ ((H0 + Mv) *ᵥ u)) = star u ⬝ᵥ ((H0 + Mv) *ᵥ u) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, map_sum, map_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        have hij : starRingEnd ℂ ((H0 + Mv) k j) = (H0 + Mv) j k := by
          simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq j) k
        have huk : starRingEnd ℂ (star (u k)) = u k := starRingEnd_self_apply (u k)
        have huj : starRingEnd ℂ (u j) = star (u j) := rfl; rw [hij, huk, huj]; ring
      exact (Complex.conj_eq_iff_im.mp hconj).symm
    exact Complex.pos_iff.mpr ⟨hre, him⟩
  let bTuple : Fin (2 * n) → EuclideanSpace ℂ (Fin n) := fun r ↦
    let p := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 n) r)
    if p.2 = 0 then EuclideanSpace.single p.1 (1 : ℂ)
    else Complex.I • EuclideanSpace.single p.1 (1 : ℂ)
  have hwp0 := wedgePow_eq_factorial_mul_two_pow_mul_det_re
    ((τ.1 x).compContinuousLinearMap eR.toContinuousLinearMap) hH0_pd.1 hH0_pd hω₀_rep
  have hwp1 := wedgePow_eq_factorial_mul_two_pow_mul_det_re
    ((τ.1 x + leviTwoForm E v x).compContinuousLinearMap eR.toContinuousLinearMap)
    hH1_pd.1 hH1_pd hω₁_rep
  have hdet_mul : (H0 + Mv).det.re = detRatioVal e τ v x * H0.det.re := by
    have hfac : H0 + Mv = H0 * (1 + H0⁻¹ * Mv) := by
      rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hH0_pd.det_pos.ne'), Matrix.one_mul]
    rw [hfac, Matrix.det_mul, Complex.mul_re, (Complex.pos_iff.mp hH0_pd.det_pos).2.symm,
      zero_mul, sub_zero, mul_comm]; rfl
  let toEuc : (Fin n × Fin 2 → ℝ) ≃ₗ[ℝ] EuclideanSpace ℂ (Fin n) :=
    { toFun := fun f ↦ WithLp.toLp 2 (fun j ↦ (f (j, 0) : ℂ) + (f (j, 1) : ℂ) * Complex.I)
      invFun := fun z p ↦ if p.2 = 0 then (WithLp.ofLp z p.1).re else (WithLp.ofLp z p.1).im
      map_add' := fun _ _ ↦ by ext j; simp; ring
      map_smul' := fun _ _ ↦ by ext j; simp [Complex.real_smul]; ring
      left_inv := fun _ ↦ by ext ⟨j, k⟩; fin_cases k <;> simp
      right_inv := fun _ ↦ by ext j; simp [Complex.re_add_im] }
  let bE : Module.Basis (Fin (2 * n)) ℝ (EuclideanSpace ℂ (Fin n)) :=
    ((Pi.basisFun ℝ (Fin n × Fin 2)).map toEuc).reindex
      (finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2)))
  have hbE_eq : (bE : Fin (2 * n) → EuclideanSpace ℂ (Fin n)) = bTuple := by
    funext r
    simp only [bE, bTuple, Module.Basis.reindex_apply, Module.Basis.map_apply, Pi.basisFun_apply,
      Equiv.symm_trans_apply, finCongr_symm, finCongr_apply]
    rcases finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 n) r) with ⟨j, k⟩; fin_cases k
    · ext q; simp only [Fin.zero_eta, ↓reduceIte, toEuc, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, WithLp.ofLp_toLp, Pi.single_apply, Prod.mk.injEq, and_true,
        (by decide : (1 : Fin 2) ≠ 0), and_false, Complex.ofReal_zero, zero_mul, add_zero,
        EuclideanSpace.single]; by_cases h : q = j <;> simp [h]
    · ext q; simp only [Fin.mk_one, (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte, toEuc,
        LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Pi.single_apply,
        Prod.mk.injEq, (by decide : (0 : Fin 2) ≠ 1), and_false, Complex.ofReal_zero, zero_add,
        and_true, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single]
      by_cases h : q = j <;> simp [h]
  have hpull_eq :
      ((τ.1 x + leviTwoForm E v x).compContinuousLinearMap eR.toContinuousLinearMap).wedgePow n =
        detRatioVal e τ v x •
          ((τ.1 x).compContinuousLinearMap eR.toContinuousLinearMap).wedgePow n := by
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    refine Module.Basis.ext_alternating bE fun f hf ↦ ?_
    let σp : Equiv.Perm (Fin (2 * n)) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
    rw [show (fun j ↦ bE (f j)) = (⇑bE ∘ σp) from rfl, AlternatingMap.map_perm,
      AlternatingMap.map_perm]; congr 1
    change (((τ.1 x + leviTwoForm E v x).compContinuousLinearMap
        eR.toContinuousLinearMap).wedgePow n) (⇑bE) = detRatioVal e τ v x *
        (((τ.1 x).compContinuousLinearMap eR.toContinuousLinearMap).wedgePow n) (⇑bE)
    rw [hbE_eq, hwp1, hwp0, hdet_mul]; ring
  have hcancel (α : TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) :
      ((α.compContinuousLinearMap eR.toContinuousLinearMap).wedgePow n).compContinuousLinearMap
        eR.symm.toContinuousLinearMap = α.wedgePow n := by
    rw [ContinuousAlternatingMap.wedgePow_compContinuousLinearMap]; congr 1; ext w
    change α (fun k : Fin 2 ↦ eR (eR.symm (w k))) = α w; simp only [eR.apply_symm_apply]
  rw [← hcancel (τ.1 x + leviTwoForm E v x), ← hcancel (τ.1 x)]; ext w
  exact congrArg (fun η : EuclideanSpace ℂ (Fin n) [⋀^Fin (2 * n)]→L[ℝ] ℝ ↦
    η (fun k ↦ eR.symm (w k))) hpull_eq
end OpennessHelpers

/-! ### Part 4: Main openness theorem for Yau's continuity method -/

@[expose] public section MainTheorem

namespace SmoothTwoForm.IsKahler

/-- **Openness of Yau's continuity set.** On a compact connected Hausdorff Kähler manifold
`(M, σ)` of complex dimension `n > 0`, if the linearized operator `(v, b) ↦ (1/2) Δ_τ v - b`
is a Banach isomorphism `(ManifoldC2AlphaZero A hσ α × ℝ) ≃L[ℝ] ManifoldC0Alpha A α` for every
Kähler form `τ` and every `0 < α < 1`, then the continuity set
`{t : ℝ | ∃ φ ∈ σ.kahlerPotentials, ∫ φ = 0 ∧ maRatio (σ + i∂∂̄ φ) = exp (t F + c)}`
is open in `ℝ`. -/
theorem isOpen_continuitySet_of_linear_equiv
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (hn0 : 0 < n)
    (F : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (hInv : ∀ (A : HolomorphicAtlas E M) {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E)
      {α : ℝ≥0}, 0 < α → α < 1 → ∃ L : (ManifoldC2AlphaZero A hσ α × ℝ) ≃L[ℝ] ManifoldC0Alpha A α,
        ∀ (v : ManifoldC2AlphaZero A hσ α) (b : ℝ) (x : M), L (v, b) x =
            (1 / 2 : ℝ) * kahlerLaplacian hτ ((v : ManifoldC2Alpha A α) : M → ℝ) x - b) :
    IsOpen {t : ℝ | ∃ (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (c : ℝ), φ ∈ σ.kahlerPotentials ∧
        ∫ x, φ x ∂hσ.kahlerVolMeasure = 0 ∧
        ∀ x, hσ.maRatio (σ.perturbedForm φ) hn x = Real.exp (t * F x + c)} := by
  have _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
  rw [Metric.isOpen_iff]; rintro t₀ ⟨φ₀, c₀, hφ₀_pot, hφ₀_mean, hφ₀_ma⟩
  set τ : SmoothTwoForm 𝓘(ℝ, E) M := σ.perturbedForm φ₀
  have hτ : τ.IsKahlerForm E := (hσ.isKahler_perturbedForm_iff φ₀).mpr hφ₀_pot
  obtain ⟨A⟩ := exists_holomorphicAtlas E M; let α : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have hα0 : 0 < α := by change (0 : ℝ) < 1 / 2; norm_num
  have hα1 : α < 1 := by change (1 / 2 : ℝ) < 1; norm_num
  have hαle : α ≤ 1 := hα1.le
  let e : (Fin n → ℂ) ≃L[ℂ] E :=
    ((Module.finBasis ℂ E).reindex (finCongr hn)).equivFun.symm.toContinuousLinearEquiv
  obtain ⟨L, hL⟩ := hInv A hτ hα0 hα1
  obtain ⟨Φ, D, hΦ_eval, hΦ_zero, hD_eval, hΦ_strict⟩ := exists_detRatioMap A hτ e hαle
  obtain ⟨r_pos, hr_pos, hpos_small⟩ := exists_small_norm_pos A hτ e hn0 hαle
  let Ψ : ManifoldC2AlphaZero A hσ α × ℝ → ManifoldC0Alpha A α :=
    fun p ↦ Real.exp (-p.2) • Φ (p.1 : ManifoldC2Alpha A α)
  let p0 : ManifoldC2AlphaZero A hσ α × ℝ := (0, 0); have hΨ_zero : Ψ p0 = Φ 0 := by simp [Ψ, p0]
  have hΨ_strict : HasStrictFDerivAt Ψ (L : (ManifoldC2AlphaZero A hσ α × ℝ) →L[ℝ]
      ManifoldC0Alpha A α) p0 := by
    refine (hasStrictFDerivAt_exp_neg_smul_sub (ManifoldC2AlphaZero A hσ α)
      hΦ_strict).congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨v, b⟩; apply ManifoldC0Alpha.ext; intro x
    simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      Submodule.coe_subtypeL, Submodule.coe_subtype, ManifoldC0Alpha.sub_apply,
      ManifoldC0Alpha.smul_apply, hD_eval, hΦ_zero, ContinuousLinearEquiv.coe_apply, hL, mul_one]
    rfl
  obtain ⟨f, hf_coe, hp0_src, hp0_tgt⟩ := openPartialHomeomorph_of_strictFDeriv Ψ L p0 hΨ_strict
  have h1_tgt : Φ 0 ∈ f.target := hΨ_zero ▸ hp0_tgt
  have hsymm_one : f.symm (Φ 0) = p0 := by rw [← hΨ_zero, ← hf_coe p0]; exact f.left_inv hp0_src
  let U_open := f.target ∩ f.symm ⁻¹' {p | ‖(p.1 : ManifoldC2Alpha A α)‖ < r_pos}
  have hU_nhds : U_open ∈ 𝓝 (Φ 0) := Filter.inter_mem (f.open_target.mem_nhds h1_tgt)
    ((f.continuousOn_symm.continuousAt (f.open_target.mem_nhds h1_tgt)).preimage_mem_nhds
      ((isOpen_lt ((continuous_subtype_val.comp continuous_fst).norm) continuous_const).mem_nhds
        (by rw [hsymm_one]; change ‖((0 : ManifoldC2AlphaZero A hσ α) :
          ManifoldC2Alpha A α)‖ < r_pos; simpa using hr_pos)))
  let g (t : ℝ) := ManifoldC0Alpha.ofSmooth A hαle (expContMDiffMap ((t - t₀) • F))
  have hg_t0 : g t₀ = Φ 0 :=
    ManifoldC0Alpha.ext fun x ↦ by simp [g, ManifoldC0Alpha.ofSmooth_apply, hΦ_zero]; rfl
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp
    ((continuousAt_ofSmooth_exp_sub A hαle F t₀).preimage_mem_nhds (hg_t0.symm ▸ hU_nhds))
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩; have hgt_U : g t ∈ U_open := hδ_sub ht
  set p := f.symm (g t); set v : ManifoldC2AlphaZero A hσ α := p.1; set b : ℝ := p.2
  have hv_small : ‖(v : ManifoldC2Alpha A α)‖ < r_pos := hgt_U.2
  have hΨ_eq : Ψ (v, b) = g t := (hf_coe (v, b)).symm.trans (f.right_inv hgt_U.1)
  have hdet_eq (x : M) : detRatioVal e τ (v : ManifoldC2Alpha A α) x =
      Real.exp ((t - t₀) * F x + b) := by
    have hx := congrArg (fun u : ManifoldC0Alpha A α ↦ u x) hΨ_eq
    simp only [Ψ, g, ManifoldC0Alpha.smul_apply, hΦ_eval, ManifoldC0Alpha.ofSmooth_apply,
      expContMDiffMap_apply] at hx
    have h2 := congrArg (Real.exp b * ·) hx
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul,
      ← Real.exp_add, add_comm b] at h2; exact h2
  let φ_raw : M → ℝ := fun x ↦ φ₀ x + (v : ManifoldC2Alpha A α) x
  have hform_eq (x : M) : σ.1 x + leviTwoForm E φ_raw x =
      τ.1 x + leviTwoForm E ((v : ManifoldC2Alpha A α) : M → ℝ) x := by
    rw [leviTwoForm_add (contDiffAt_inChart (φ₀.contMDiff.of_le (by simp)) x
        (mem_extChartAt_target x)) (contDiffAt_inChart (ManifoldC2Alpha.contMDiff_two _) x
        (mem_extChartAt_target x)), leviTwoForm_eq_realIDelDelBar φ₀ x, ← add_assoc]
    congr 1; simp only [τ, SmoothTwoForm.perturbedForm_def, Submodule.coe_add, Pi.add_apply]
  have hφ_reg (x₀ : M) : IsCkAlphaLoc 2 α (φ_raw ∘ (extChartAt 𝓘(ℂ, E) x₀).symm)
      (extChartAt 𝓘(ℂ, E) x₀).target :=
    (isCkAlphaLoc_of_contDiffOn_infty hαle (isOpen_extChartAt_target x₀)
      (contMDiffOn_iff_contDiffOn.mp (φ₀.contMDiff.comp_contMDiffOn
        (contMDiffOn_extChartAt_symm x₀)))).add (isOpen_extChartAt_target x₀)
      (ManifoldC2Alpha.isCkAlphaLoc_extChartAt A hαle (v : ManifoldC2Alpha A α) x₀)
  have hpos_raw (x : M) (w : TangentSpace 𝓘(ℝ, E) x) (hw : w ≠ 0) : 0 < (σ.1 x +
      leviTwoForm E φ_raw x) ![w, SmoothAlmostComplexStructure.ofComplexManifold E M x w] := by
    rw [hform_eq x]; exact hpos_small (v : ManifoldC2Alpha A α) hv_small x w hw
  let G_sm : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := t • F + ContMDiffMap.const (c₀ + b)
  have hMA_raw (x : M) : (σ.1 x + leviTwoForm E φ_raw x).wedgePow (Module.finrank ℂ E) =
      Real.exp (G_sm x) • (σ.1 x).wedgePow (Module.finrank ℂ E) := by
    rw [hn, hform_eq x, wedgePow_add_leviTwoForm_eq_detRatioVal hτ e
      (ManifoldC2Alpha.contMDiff_two (v : ManifoldC2Alpha A α))
      (hpos_small (v : ManifoldC2Alpha A α) hv_small) x,
      (hσ.wedgePow_apply_eq_iff_maRatio_eq τ hn (fun y ↦ t₀ * F y + c₀)).mpr hφ₀_ma x,
      hdet_eq x, smul_smul, ← Real.exp_add]
    change _ • _ = Real.exp (t * F x + (c₀ + b)) • _; congr 2; ring
  let φ_sm : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨φ_raw, hσ.contMDiff_infty_of_mongeAmpere_c2alpha hα0 hα1 G_sm hφ_reg hpos_raw hMA_raw⟩
  have hpert_eq (x : M) : (σ.perturbedForm φ_sm).1 x = σ.1 x + leviTwoForm E φ_raw x := by
    simp only [SmoothTwoForm.perturbedForm_def, Submodule.coe_add, Pi.add_apply]
    rw [← leviTwoForm_eq_realIDelDelBar φ_sm x]; rfl
  refine ⟨φ_sm, c₀ + b, ?_, ?_, ?_⟩
  · rw [SmoothTwoForm.mem_kahlerPotentials_iff, SmoothTwoForm.tames_iff]
    intro x w hw; rw [SmoothBundleForm.eval₂_apply, hpert_eq x]; exact hpos_raw x w hw
  · have h1 := integral_add (μ := hσ.kahlerVolMeasure)
      (φ₀.contMDiff.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((ManifoldC2Alpha.continuous (v : ManifoldC2Alpha A α)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
    change ∫ x, (φ₀ x + (v : ManifoldC2Alpha A α) x) ∂hσ.kahlerVolMeasure = 0
    rw [h1, hφ₀_mean, (ManifoldC2AlphaZero.mem_iff A hσ α _).mp v.2, add_zero]
  · refine (hσ.wedgePow_apply_eq_iff_maRatio_eq (σ.perturbedForm φ_sm) hn
      (fun x ↦ t * F x + (c₀ + b))).mp fun x ↦ ?_
    rw [hpert_eq x, ← hn, hMA_raw x]; rfl
end SmoothTwoForm.IsKahler
end MainTheorem
end TauCeti
end
