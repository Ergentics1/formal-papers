module

public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Analysis.Matrix.Resolvent.RankBound
public import TauCeti.Analysis.Matrix.SpectralMeasure.RankPerturbation
public import TauCeti.Probability.McDiarmid.Independent
public import TauCeti.Probability.RandomMatrix.Wigner

import TauCeti.Algebra.Order.BigOperators.BoundedDifferences
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Concentration.EfronStein
import TauCeti.Probability.Moments.Azuma

/-!
# Bounded-Differences Concentration of Wigner Spectral Distributions and Stieltjes Transforms

Moment-free exponential concentration and almost-sure fluctuation vanishing for empirical spectral
CDFs and Stieltjes transforms of Wigner random matrices with mutually independent entries.

## Main declarations

* `ProbabilityTheory.iIndepFun.finsets_comp`, `hasSubgaussianMGF_of_bounded_differences_pi`,
  `iIndepFun.variance_le_of_bounded_differences`.
* `Matrix.rank_le_two_of_eq_zero_of_ne`, `TauCeti.wignerSliceFinset`, `TauCeti.wignerOfSlices`,
  `TauCeti.rank_wignerOfSlices_sub_le_two`.
* `hasSubgaussianMGF_spectralMeasure_wignerMatrix_Iic`,
  `measureReal_abs_spectralMeasure_wignerMatrix_Iic_sub_mean_ge_le`,
  `integral_norm_resolventTransform_spectralMeasure_wignerMatrix_sub_mean_sq_le`,
  `measureReal_norm_resolventTransform_spectralMeasure_wignerMatrix_sub_mean_ge_le`,
  `ae_tendsto_resolventTransform_spectralMeasure_wignerMatrix_sub_mean`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Disjoint-block independence and heterogeneous McDiarmid inequality -/

/-- Restricting an almost-everywhere measurable family `Z` to a finite subset `S` of indices gives
an almost-everywhere measurable tuple into `(k : S) → β k.1`. -/
theorem iIndepFun.aemeasurable_finset_comp {Ω κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β : κ → Type*} [∀ k, MeasurableSpace (β k)] {Z : (k : κ) → Ω → β k}
    (hZ : ∀ k, AEMeasurable (Z k) P) (S : Finset κ) :
    AEMeasurable (fun ω (k : S) ↦ Z k.1 ω) P := aemeasurable_pi_iff.2 fun k ↦ hZ k.1

/-- Grouping a mutually independent family `Z` of almost-everywhere measurable random variables into
pairwise-disjoint finite index blocks `S j` preserves mutual independence. -/
theorem iIndepFun.finsets_comp {Ω κ ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {β : κ → Type*} [∀ k, MeasurableSpace (β k)]
    {Z : (k : κ) → Ω → β k} (hZ : ∀ k, AEMeasurable (Z k) P) (hindep : iIndepFun Z P)
    (S : ι → Finset κ) (hdisj : Pairwise (Disjoint on S)) :
    iIndepFun (fun (j : ι) ω (k : S j) ↦ Z k.1 ω) P := by
  classical
  let W' (j : ι) (ω : Ω) (k : S j) : β k.1 := (hZ k.1).mk (Z k.1) ω
  have hWW' (j : ι) : (fun ω (k : S j) ↦ Z k.1 ω) =ᵐ[P] W' j :=
    (Filter.eventually_all.2 fun k : S j ↦ (hZ k.1).ae_eq_mk).mono fun _ hω ↦ funext hω
  have hindep' := hindep.congr fun k ↦ (hZ k).ae_eq_mk
  refine (iIndepFun_iff_measure_inter_preimage_eq_mul.2 fun F sets hsets ↦ ?_).congr
    fun j ↦ (hWW' j).symm
  induction F using Finset.induction with
  | empty => simp
  | insert j₀ F' hj₀ ih =>
    have hdisj_union : Disjoint (S j₀) (F'.biUnion S) := by
      rw [Finset.disjoint_biUnion_right]; exact fun j hj ↦ hdisj fun h ↦ hj₀ (h ▸ hj)
    have hind_two := hindep'.indepFun_finset (S j₀) (F'.biUnion S) hdisj_union
      fun k ↦ (hZ k).measurable_mk
    let Φ : ((k : F'.biUnion S) → β k.1) → ((j : F') → (k : S j.1) → β k.1) :=
      fun u j k ↦ u ⟨k.1, Finset.mem_biUnion.2 ⟨j.1, j.2, k.2⟩⟩
    have hΦ : Measurable Φ :=
      measurable_pi_iff.2 fun _ ↦ measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _
    let E : Set ((j : F') → (k : S j.1) → β k.1) := Set.univ.pi fun j : F' ↦ sets j.1
    have hmul := (hind_two.comp measurable_id hΦ).measure_inter_preimage_eq_mul (sets j₀) E
      (hsets j₀ (Finset.mem_insert_self j₀ F'))
      (.univ_pi fun j ↦ hsets j.1 (Finset.mem_insert_of_mem j.2))
    rw [Function.id_comp, show (Φ ∘ _) ⁻¹' E = ⋂ j ∈ F', W' j ⁻¹' sets j by ext; simp [E, Φ, W']]
      at hmul
    rw [Finset.set_biInter_insert, hmul, Finset.prod_insert hj₀,
      ih (fun j hj ↦ hsets j (Finset.mem_insert_of_mem hj))]

private theorem abs_le_sum_add_abs_of_bounded_differences_pi {ι : Type*} [Fintype ι]
    {α : ι → Type*} (c : ι → ℝ) (f : (∀ i, α i) → ℝ)
    (hbd : ∀ (i : ι) (x x' : ∀ j, α j), (∀ l, l ≠ i → x l = x' l) → |f x - f x'| ≤ c i)
    (x₀ x : ∀ i, α i) : |f x| ≤ (∑ i, c i) + |f x₀| := by
  linarith [TauCeti.abs_sub_le_of_bounded_differences c f hbd x x₀,
    abs_sub_abs_le_abs_sub (f x) (f x₀)]

private theorem integrable_exp_mul_sub_of_bounded_differences_pi {ι : Type*} [Finite ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)] [∀ i, Nonempty (α i)]
    {μ : Measure (∀ i, α i)} [IsFiniteMeasure μ] (c : ι → ℝ) {f : (∀ i, α i) → ℝ}
    (hf : AEMeasurable f μ)
    (hbd : ∀ (i : ι) (x x' : ∀ j, α j), (∀ l, l ≠ i → x l = x' l) → |f x - f x'| ≤ c i)
    (I t : ℝ) : Integrable (fun x ↦ Real.exp (t * (f x - I))) μ := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let x₀ : ∀ i, α i := fun i ↦ Classical.arbitrary (α i)
  let K : ℝ := (∑ i, c i) + |f x₀| + |I|
  refine ProbabilityTheory.integrable_exp_mul_of_mem_Icc (a := -K) (b := K) (hf.sub_const I)
    (ae_of_all _ fun x ↦ abs_le.mp ((abs_sub (f x) I).trans ?_))
  linarith [abs_le_sum_add_abs_of_bounded_differences_pi c f hbd x₀ x]

private theorem two_sided_measureReal_of_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} {σ : ℝ≥0} (hsub : HasSubgaussianMGF Y σ P) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ |Y ω|} ≤ 2 * Real.exp (-ε ^ 2 / (2 * (σ : ℝ))) :=
  TauCeti.measureReal_le_abs_le_add.trans
    ((add_le_add (hsub.measure_ge_le hε) (hsub.neg.measure_ge_le hε)).trans_eq (by ring))

private theorem integral_exp_mul_centered_le_pi_fin_dep :
    ∀ {n : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
      (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
      (f : (∀ i, α i) → ℝ), Measurable f → ∀ (c : Fin n → ℝ),
      (∀ (i : Fin n) (x x' : ∀ j, α j), (∀ l, l ≠ i → x l = x' l) → |f x - f x'| ≤ c i) →
      ∀ (t : ℝ), ∫ x, Real.exp (t * (f x - ∫ x', f x' ∂Measure.pi μ)) ∂Measure.pi μ ≤
        Real.exp ((∑ i, (c i / 2) ^ 2) * t ^ 2 / 2)
  | 0, α, _, μ, _, f, _, _, _, t => by
    have hsub : Subsingleton (∀ i : Fin 0, α i) := ⟨fun a b ↦ funext fun i ↦ i.elim0⟩
    have hInt (x : ∀ i, α i) : (∫ x', f x' ∂Measure.pi μ) = f x := by
      rw [show (fun x' ↦ f x') = fun _ ↦ f x from
        funext fun y ↦ congrArg f (Subsingleton.elim y x)]; simp
    rw [show (fun x : ∀ i, α i ↦ Real.exp (t * (f x - ∫ x', f x' ∂Measure.pi μ))) = fun _ ↦ 1 from
      funext fun x ↦ by rw [hInt x]; simp]; simp
  | n + 1, α, _, μ, _, f, hf, c, hbd, t => by
    have hne : ∀ i, Nonempty (α i) := fun i ↦ nonempty_of_isProbabilityMeasure (μ i)
    let e := MeasurableEquiv.piFinSuccAbove α 0
    let μ' : ∀ j : Fin n, Measure (α (Fin.succAbove 0 j)) := fun j ↦ μ (Fin.succAbove 0 j)
    let I : ℝ := ∫ x', f x' ∂Measure.pi μ
    let M : ℝ := (∑ i, c i) + |f fun i ↦ Classical.arbitrary (α i)|
    have hMf : ∀ x, |f x| ≤ M := abs_le_sum_add_abs_of_bounded_differences_pi c f hbd _
    have hf_int : Integrable f (Measure.pi μ) :=
      (integrable_const M).mono' hf.aestronglyMeasurable (ae_of_all _ fun x ↦ by simpa using hMf x)
    let F : α 0 × (∀ j : Fin n, α (Fin.succAbove 0 j)) → ℝ := fun p ↦ f (e.symm p)
    have hFm : Measurable F := hf.comp e.symm.measurable
    have hslice_meas (w) : Measurable (fun a : α 0 ↦ F (a, w)) :=
      hFm.comp (measurable_id.prodMk measurable_const)
    have hslice_int (w) : Integrable (fun a : α 0 ↦ F (a, w)) (μ 0) :=
      (integrable_const M).mono' (hslice_meas w).aestronglyMeasurable
        (ae_of_all _ fun a ↦ by simpa [F] using hMf (e.symm (a, w)))
    let g : (∀ j : Fin n, α (Fin.succAbove 0 j)) → ℝ := fun w ↦ ∫ a, F (a, w) ∂μ 0
    have hg_meas : Measurable g := hFm.stronglyMeasurable.integral_prod_left.measurable
    have hg_bd (i : Fin n) (w w') (hww' : ∀ l, l ≠ i → w l = w' l) : |g w - g w'| ≤ c i.succ := by
      rw [← integral_sub (hslice_int w) (hslice_int w')]
      refine (norm_integral_le_of_norm_le_const (ae_of_all (μ 0) fun a ↦
        (Real.norm_eq_abs _).trans_le (hbd i.succ _ _ fun j hj ↦ ?_))).trans_eq (by simp)
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨l, rfl⟩
      · change Fin.insertNth 0 a w 0 = Fin.insertNth 0 a w' 0; simp
      change Fin.insertNth 0 a w ((0 : Fin (n + 1)).succAbove l) =
        Fin.insertNth 0 a w' ((0 : Fin (n + 1)).succAbove l)
      rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
      exact hww' l fun h ↦ hj (congrArg Fin.succ h)
    have hgf : I = ∫ w, g w ∂Measure.pi μ' := by
      change (∫ x', f x' ∂Measure.pi μ) = _; rw [TauCeti.integral_pi_succ μ f,
        integral_prod_symm _ (TauCeti.integrable_pi_succ μ hf_int)]
    have hexp_int : Integrable (fun x ↦ Real.exp (t * (f x - I))) (Measure.pi μ) :=
      integrable_exp_mul_sub_of_bounded_differences_pi c hf.aemeasurable hbd I t
    rw [show (∫ x', f x' ∂Measure.pi μ) = I from rfl, TauCeti.integral_pi_succ μ,
      integral_prod_symm _ (TauCeti.integrable_pi_succ μ hexp_int)]
    have hpoint (w) : ∫ a, Real.exp (t * (F (a, w) - I)) ∂μ 0 ≤
        Real.exp ((c 0 / 2) ^ 2 * t ^ 2 / 2) * Real.exp (t * (g w - I)) := by
      have hHoeff := (μ 0).integral_exp_mul_sub_integral_le_of_abs_sub_le
        (hslice_meas w).aemeasurable (C := c 0) (fun a a' ↦ hbd 0 _ _ fun l hl ↦ by
          rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨m, rfl⟩; · exact absurd rfl hl
          change Fin.insertNth 0 a w ((0 : Fin (n + 1)).succAbove m) =
            Fin.insertNth 0 a' w ((0 : Fin (n + 1)).succAbove m)
          rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]) t
      rw [show (fun a ↦ Real.exp (t * (F (a, w) - I))) =
          fun a ↦ Real.exp (t * (F (a, w) - g w)) * Real.exp (t * (g w - I)) from
        funext fun a ↦ by rw [← Real.exp_add]; congr 1; ring, integral_mul_const]
      exact mul_le_mul_of_nonneg_right hHoeff (Real.exp_nonneg _)
    have hR_int : Integrable (fun w ↦ Real.exp ((c 0 / 2) ^ 2 * t ^ 2 / 2) *
        Real.exp (t * (g w - I))) (Measure.pi μ') :=
      (integrable_exp_mul_sub_of_bounded_differences_pi (fun i ↦ c i.succ)
        hg_meas.aemeasurable hg_bd I t).const_mul _
    have hrec : ∫ w, Real.exp (t * (g w - I)) ∂Measure.pi μ' ≤
        Real.exp ((∑ i : Fin n, (c i.succ / 2) ^ 2) * t ^ 2 / 2) :=
      hgf ▸ integral_exp_mul_centered_le_pi_fin_dep μ' g hg_meas (fun i ↦ c i.succ) hg_bd t
    refine (integral_mono (TauCeti.integrable_pi_succ μ hexp_int).swap.integral_prod_left
      hR_int hpoint).trans ?_
    rw [integral_const_mul]; refine (mul_le_mul_of_nonneg_left hrec (Real.exp_nonneg _)).trans_eq ?_
    rw [← Real.exp_add, Fin.sum_univ_succ]; congr 1; ring

/-- **Heterogeneous McDiarmid bounded-differences inequality on a dependent product measure.**
For probability measures `(μ i)_{i ∈ ι}` and measurable `f : (∀ i, α i) → ℝ` with coordinatewise
bounded differences `c i`, `f - ∫ f d(Measure.pi μ)` has sub-Gaussian variance proxy
`∑ i, (c i).toNNReal ^ 2 / 4`. -/
theorem hasSubgaussianMGF_of_bounded_differences_pi {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : (∀ i, α i) → ℝ) (hf : Measurable f) (c : ι → ℝ)
    (hbd : ∀ (i : ι) (x x' : ∀ j, α j), (∀ l, l ≠ i → x l = x' l) → |f x - f x'| ≤ c i) :
    HasSubgaussianMGF (fun x ↦ f x - ∫ y, f y ∂Measure.pi μ)
      (∑ i, (c i).toNNReal ^ 2 / 4) (Measure.pi μ) := by
  have hne : ∀ i, Nonempty (α i) := fun i ↦ nonempty_of_isProbabilityMeasure (μ i)
  let x₀ : ∀ i, α i := fun i ↦ Classical.arbitrary (α i)
  have hc : ∀ i, 0 ≤ c i := fun i ↦ by simpa using hbd i x₀ x₀ (fun _ _ ↦ rfl)
  set I : ℝ := ∫ y, f y ∂Measure.pi μ
  refine ⟨fun t ↦ integrable_exp_mul_sub_of_bounded_differences_pi c hf.aemeasurable hbd I t,
    fun t ↦ ?_⟩
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let Φ := MeasurableEquiv.piCongrLeft α e
  have mp := measurePreserving_piCongrLeft μ e
  have hbdF (i : Fin (Fintype.card ι)) (w w' : ∀ k, α (e k))
      (hww' : ∀ l, l ≠ i → w l = w' l) : |f (Φ w) - f (Φ w')| ≤ c (e i) := by
    refine hbd (e i) _ _ fun l hl ↦ ?_
    simp only [Φ, MeasurableEquiv.piCongrLeft, MeasurableEquiv.coe_mk, Equiv.piCongrLeft_apply]
    rw [hww' (e.symm l) fun h ↦ hl (by rw [← h, e.apply_symm_apply])]
  have key := integral_exp_mul_centered_le_pi_fin_dep (fun k ↦ μ (e k)) (fun w ↦ f (Φ w))
    (hf.comp Φ.measurable) (fun k ↦ c (e k)) hbdF t
  rw [mgf, TauCeti.Probability.coe_sum_toNNReal_sq_div_four hc,
    ← mp.integral_comp' (fun x ↦ Real.exp (t * (f x - I))),
    show I = ∫ w', f (Φ w') ∂Measure.pi (fun k ↦ μ (e k)) from (mp.integral_comp' f).symm]
  rwa [e.sum_comp (fun i ↦ (c i / 2) ^ 2)] at key

/-- On a probability space, coordinatewise bounded differences force `0 ≤ c i` for every `i`. -/
theorem nonneg_of_bounded_differences {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {α : ι → Type*} (X : ∀ i, Ω → α i) (f : (∀ i, α i) → ℝ) (c : ι → ℝ)
    (hbd : ∀ (i : ι) (x x' : ∀ j, α j), (∀ l, l ≠ i → x l = x' l) → |f x - f x'| ≤ c i) (i : ι) :
    0 ≤ c i := by
  have hne : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  let x₀ : ∀ j, α j := fun j ↦ X j (Classical.arbitrary Ω)
  simpa using hbd i x₀ x₀ (fun _ _ ↦ rfl)

/-- A measurable function of finitely many almost-everywhere measurable coordinates with bounded
differences is integrable on any probability space. -/
theorem integrable_comp_of_bounded_differences {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Finite ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    {X : ∀ i, Ω → α i} (hX : ∀ i, AEMeasurable (X i) P) {f : (∀ i, α i) → ℝ} (hf : Measurable f)
    (c : ι → ℝ)
    (hbd : ∀ (i : ι) (x x' : ∀ j, α j), (∀ l, l ≠ i → x l = x' l) → |f x - f x'| ≤ c i) :
    Integrable (fun ω ↦ f (fun i ↦ X i ω)) P := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hne : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  let x₀ : ∀ i, α i := fun i ↦ X i (Classical.arbitrary Ω)
  refine (integrable_const ((∑ i, c i) + |f x₀|)).mono'
    (hf.comp_aemeasurable (aemeasurable_pi_iff.2 hX)).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ (Real.norm_eq_abs _).trans_le
      (abs_le_sum_add_abs_of_bounded_differences_pi c f hbd x₀ (fun i ↦ X i ω)))

private theorem evariance_le_ofReal_sq_of_abs_sub_le {β : Type*} [MeasurableSpace β]
    (ν : Measure β) [IsProbabilityMeasure ν] {g : β → ℝ} (hg : Measurable g)
    {C : ℝ} (hosc : ∀ a a', |g a - g a'| ≤ C) :
    evariance g ν ≤ ENNReal.ofReal ((C / 2) ^ 2) := by
  have : Nonempty β := nonempty_of_isProbabilityMeasure ν
  let b₀ : β := Classical.arbitrary β
  have hbdd : BddBelow (Set.range g) := ⟨g b₀ - C, by
    rintro _ ⟨a, rfl⟩; linarith [(abs_sub_le_iff.1 (hosc b₀ a)).1]⟩
  set A : ℝ := sInf (Set.range g)
  have hmem (a : β) : g a ∈ Set.Icc A (A + C) := ⟨csInf_le hbdd ⟨a, rfl⟩, by
    suffices g a - C ≤ A by linarith
    refine le_csInf (Set.range_nonempty g) ?_; rintro _ ⟨a', rfl⟩
    linarith [(abs_sub_le_iff.1 (hosc a a')).1]⟩
  have hLp : MemLp g 2 ν := memLp_of_bounded (ae_of_all _ hmem) hg.aestronglyMeasurable 2
  have hvar := variance_le_sq_of_bounded (ae_of_all ν hmem) hg.aemeasurable
  rw [add_sub_cancel_left] at hvar
  exact ofReal_variance hLp ▸ ENNReal.ofReal_le_ofReal hvar

/-- **Efron–Stein bounded-differences variance inequality on `Measure.pi μ`.**
If `f : (∀ i, α i) → ℝ` is measurable and changing coordinate `i` alters `f` by at most `c i`, then
`Var[f; Measure.pi μ] ≤ ∑ i, (c i / 2) ^ 2`. -/
theorem variance_le_of_bounded_differences_pi {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : (∀ i, α i) → ℝ) (hf : Measurable f) (c : ι → ℝ)
    (hbd : ∀ (i : ι) (x x' : ∀ j, α j), (∀ l, l ≠ i → x l = x' l) → |f x - f x'| ≤ c i) :
    Var[f; Measure.pi μ] ≤ ∑ i, (c i / 2) ^ 2 := by
  classical
  have hne : ∀ i, Nonempty (α i) := fun i ↦ nonempty_of_isProbabilityMeasure (μ i)
  let x₀ : ∀ i, α i := fun i ↦ Classical.arbitrary (α i)
  have hLp : MemLp f 2 (Measure.pi μ) := MemLp.of_bound hf.aestronglyMeasurable
    ((∑ i, c i) + |f x₀|) (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le
      (abs_le_sum_add_abs_of_bounded_differences_pi c f hbd x₀ x))
  have hterm (i : ι) : ∫⁻ x, evariance (fun y ↦ f (Function.update x i y)) (μ i) ∂Measure.pi μ ≤
      ENNReal.ofReal ((c i / 2) ^ 2) := by
    refine (lintegral_mono fun x ↦ evariance_le_ofReal_sq_of_abs_sub_le (μ i)
      (hf.comp (measurable_update x)) fun a a' ↦ hbd i _ _ fun l hl ↦ ?_).trans (by simp)
    simp [Function.update_of_ne hl]
  have hev : evariance f (Measure.pi μ) ≤ ENNReal.ofReal (∑ i, (c i / 2) ^ 2) :=
    (TauCeti.Probability.efronStein μ hf hLp).trans ((Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq
      (ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sq_nonneg _).symm)
  exact ENNReal.toReal_le_of_le_ofReal (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hev

/-- **Bounded-differences variance inequality for independent random variables.**
Under mutual independence and coordinatewise bounded differences `c i`,
`Var[fun ω ↦ f (X ω); P] ≤ ∑ i, (c i / 2) ^ 2`. -/
theorem iIndepFun.variance_le_of_bounded_differences {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] {X : ∀ i, Ω → α i} (hX : ∀ i, AEMeasurable (X i) P)
    (hindep : iIndepFun X P) {f : (∀ i, α i) → ℝ} (hf : Measurable f) (c : ι → ℝ)
    (hbd : ∀ (i : ι) (x x' : ∀ j, α j), (∀ l, l ≠ i → x l = x' l) → |f x - f x'| ≤ c i) :
    Var[fun ω ↦ f (fun i ↦ X i ω); P] ≤ ∑ i, (c i / 2) ^ 2 := by
  let μ : ∀ i, Measure (α i) := fun i ↦ P.map (X i)
  have hvar : Var[f; Measure.pi μ] = Var[fun ω ↦ f (fun i ↦ X i ω); P] := by
    rw [← hindep.map_fun_eq_pi_map hX]
    exact variance_map hf.aemeasurable (aemeasurable_pi_iff.2 hX)
  exact hvar ▸ variance_le_of_bounded_differences_pi μ f hf c hbd

/-- Non-vacuity witness: on a product of two uniform Bernoulli laws on `Bool`, a weighted sum has
strictly positive variance while satisfying the heterogeneous Efron–Stein and McDiarmid bounds. -/
theorem exists_nontrivial_bounded_differences_concentration :
    ∃ (μ : Fin 2 → Measure Bool) (f : (Fin 2 → Bool) → ℝ) (c : Fin 2 → ℝ),
      (∀ i, IsProbabilityMeasure (μ i)) ∧ Measurable f ∧
      (∀ (i : Fin 2) (x x' : Fin 2 → Bool), (∀ l, l ≠ i → x l = x' l) → |f x - f x'| ≤ c i) ∧
      0 < Var[f; Measure.pi μ] ∧ Var[f; Measure.pi μ] ≤ ∑ i, (c i / 2) ^ 2 ∧
      HasSubgaussianMGF (fun x ↦ f x - ∫ y, f y ∂Measure.pi μ)
        (∑ i, (c i).toNNReal ^ 2 / 4) (Measure.pi μ) := by
  let ν : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.dirac true + (2 : ℝ≥0∞)⁻¹ • Measure.dirac false
  have hν : IsProbabilityMeasure ν := ⟨by simp [ν, ENNReal.inv_two_add_inv_two]⟩
  let μ : Fin 2 → Measure Bool := fun _ ↦ ν
  let f : (Fin 2 → Bool) → ℝ := fun x ↦ (if x 0 then 1 else -1) + if x 1 then 2 else -2
  let c : Fin 2 → ℝ := ![2, 4]
  have hf : Measurable f := by fun_prop
  have hbd (i : Fin 2) (x x' : Fin 2 → Bool) (hxx' : ∀ l, l ≠ i → x l = x' l) :
      |f x - f x'| ≤ c i := by
    fin_cases i <;> dsimp only [f, c]
    · rw [hxx' 1 (by decide)]; cases x 0 <;> cases x' 0 <;> norm_num
    · rw [hxx' 0 (by decide)]; cases x 1 <;> cases x' 1 <;> norm_num
  have hLp : MemLp f 2 (Measure.pi μ) := MemLp.of_bound hf.aestronglyMeasurable 3
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]; dsimp only [f]; cases x 0 <;> cases x 1 <;> norm_num)
  have hvar_pos : 0 < Var[f; Measure.pi μ] := (variance_nonneg f _).lt_of_ne' fun h0 ↦ by
    have hae := ae_eq_integral_of_variance_eq_zero hLp h0
    have hev (b : Bool) : f (fun _ ↦ b) = ∫ y, f y ∂Measure.pi μ := by
      by_contra hne
      have hpos : 0 < Measure.pi μ {fun _ ↦ b} := by
        rw [show ({fun _ : Fin 2 ↦ b} : Set (Fin 2 → Bool)) = Set.univ.pi fun _ ↦ {b} by
          ext; simp [funext_iff, Fin.forall_fin_two], Measure.pi_pi]
        cases b <;> simpa [μ, ν] using ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) 2
      exact hpos.ne' (measure_mono_null
        (fun x hx ↦ by rw [Set.mem_singleton_iff.1 hx]; exact hne) (ae_iff.1 hae))
    linarith [hev true, hev false, show f (fun _ ↦ true) = 3 by norm_num [f],
      show f (fun _ ↦ false) = -3 by norm_num [f]]
  exact ⟨μ, f, c, fun _ ↦ hν, hf, hbd, hvar_pos,
    variance_le_of_bounded_differences_pi μ f hf c hbd,
    hasSubgaussianMGF_of_bounded_differences_pi μ f hf c hbd⟩

end ProbabilityTheory

/-! ### Cross-shaped rank-two perturbations and Wigner row-slice decomposition -/

namespace Matrix

/-- **Rank-two bound for cross-shaped matrices.** Over a field `K`, any square matrix
`D : Matrix ι ι K` whose entries vanish whenever `i ≠ k` and `j ≠ k` has rank at most `2`. -/
theorem rank_le_two_of_eq_zero_of_ne {ι K : Type*} [Fintype ι] [Field K]
    (D : Matrix ι ι K) (k : ι) (hD : ∀ i j, i ≠ k → j ≠ k → D i j = 0) : D.rank ≤ 2 := by
  classical
  let e_k : ι → K := fun i ↦ if i = k then 1 else 0
  let r_k : ι → K := fun j ↦ D k j; let c_k : ι → K := fun i ↦ if i = k then 0 else D i k
  have hdecomp : D = vecMulVec e_k r_k + vecMulVec c_k e_k := by
    ext i j; rw [Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.vecMulVec_apply]
    dsimp only [e_k, r_k, c_k]
    by_cases hi : i = k; · subst hi; simp
    by_cases hj : j = k; · subst hj; simp [hi]
    simp [hi, hj, hD i j hi hj]
  rw [hdecomp]
  exact (rank_add_le _ _).trans
    (Nat.add_le_add (rank_vecMulVec_le e_k r_k) (rank_vecMulVec_le c_k e_k))

/-- Sharpness witness for `Matrix.rank_le_two_of_eq_zero_of_ne`: on `Fin 2`, the off-diagonal
cross-shaped matrix supported on row `0` and column `0` achieves exact rank `2`. -/
theorem exists_rank_eq_two_of_eq_zero_of_ne_fin_two :
    ∃ D : Matrix (Fin 2) (Fin 2) ℚ,
      (∀ i j : Fin 2, i ≠ 0 → j ≠ 0 → D i j = 0) ∧ D.rank = 2 := by
  let D : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦ if i = j then 0 else 1
  refine ⟨D, fun i j hi hj ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [D]
  · have hdet : D.det ≠ 0 := by rw [Matrix.det_fin_two]; simp [D]
    simpa using Matrix.rank_of_det_ne_zero hdet

end Matrix

namespace TauCeti

/-- The finite index slice `S_k ⊆ StrictUpper ⊕ ℕ` corresponding to row/column `k` of a Wigner
array: the diagonal index `Sum.inr k` and the strictly upper indices `Sum.inl ⟨(i, k), _⟩`. -/
def wignerSliceFinset (k : ℕ) : Finset (StrictUpper ⊕ ℕ) :=
  ((Finset.range k ×ˢ {k}).subtype fun ij ↦ ij.1 < ij.2).disjSum {k}

/-- Definitional unfolding of `TauCeti.wignerSliceFinset`. -/
theorem wignerSliceFinset_def (k : ℕ) : wignerSliceFinset k =
    ((Finset.range k ×ˢ {k}).subtype fun ij ↦ ij.1 < ij.2).disjSum {k} := by rfl

/-- Membership of a strictly upper index `Sum.inl ij` in `wignerSliceFinset k` holds iff
`ij.1.2 = k`. -/
@[simp, grind =]
theorem inl_mem_wignerSliceFinset_iff {k : ℕ} {ij : StrictUpper} :
    Sum.inl ij ∈ wignerSliceFinset k ↔ ij.1.2 = k := by
  simp only [wignerSliceFinset, Finset.inl_mem_disjSum, Finset.mem_subtype, Finset.mem_product,
    Finset.mem_range, Finset.mem_singleton]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ ij.2, h⟩⟩

/-- Membership of a diagonal index `Sum.inr i` in `wignerSliceFinset k` holds iff `i = k`. -/
@[simp, grind =]
theorem inr_mem_wignerSliceFinset_iff {k i : ℕ} :
    Sum.inr i ∈ wignerSliceFinset k ↔ i = k := by simp [wignerSliceFinset]

/-- Distinct row-column Wigner index slices `wignerSliceFinset k` are pairwise disjoint. -/
theorem pairwise_disjoint_wignerSliceFinset : Pairwise (Disjoint on wignerSliceFinset) := by
  intro k k' hkk'; rw [Function.onFun, Finset.disjoint_left]; rintro (ij | i) hk hk'
  · rw [inl_mem_wignerSliceFinset_iff] at hk hk'; exact hkk' (hk.symm.trans hk')
  · rw [inr_mem_wignerSliceFinset_iff] at hk hk'; exact hkk' (hk.symm.trans hk')

/-- Reconstructs the normalized `n × n` Hermitian Wigner matrix from a tuple of `n` row-column
slices `s : ∀ k : Fin n, wignerSliceFinset k.val → ℂ`. -/
def wignerOfSlices (n : ℕ) (s : ∀ k : Fin n, wignerSliceFinset k.val → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ (Real.sqrt n : ℂ)⁻¹ *
    if h : i.val < j.val then
      s j ⟨Sum.inl ⟨(i.val, j.val), h⟩, inl_mem_wignerSliceFinset_iff.2 rfl⟩
    else if h' : j.val < i.val then
      star (s i ⟨Sum.inl ⟨(j.val, i.val), h'⟩, inl_mem_wignerSliceFinset_iff.2 rfl⟩)
    else ((s i ⟨Sum.inr i.val, inr_mem_wignerSliceFinset_iff.2 rfl⟩).re : ℂ)

/-- Definitional unfolding of `TauCeti.wignerOfSlices`. -/
theorem wignerOfSlices_def (n : ℕ) (s : ∀ k : Fin n, wignerSliceFinset k.val → ℂ) :
    wignerOfSlices n s = Matrix.of fun i j ↦ (Real.sqrt n : ℂ)⁻¹ *
      if h : i.val < j.val then
        s j ⟨Sum.inl ⟨(i.val, j.val), h⟩, inl_mem_wignerSliceFinset_iff.2 rfl⟩
      else if h' : j.val < i.val then
        star (s i ⟨Sum.inl ⟨(j.val, i.val), h'⟩, inl_mem_wignerSliceFinset_iff.2 rfl⟩)
      else ((s i ⟨Sum.inr i.val, inr_mem_wignerSliceFinset_iff.2 rfl⟩).re : ℂ) := by rfl

/-- Strictly upper-triangular entry formula (`i < j`) for `wignerOfSlices`. -/
@[simp, grind =]
theorem wignerOfSlices_apply_of_lt {n : ℕ} (s : ∀ k : Fin n, wignerSliceFinset k.val → ℂ)
    {i j : Fin n} (h : i.val < j.val) : wignerOfSlices n s i j = (Real.sqrt n : ℂ)⁻¹ *
      s j ⟨Sum.inl ⟨(i.val, j.val), h⟩, inl_mem_wignerSliceFinset_iff.2 rfl⟩ := by
  rw [wignerOfSlices, of_apply, dite_eq_left h]

/-- Strictly lower-triangular entry formula (`j < i`) for `wignerOfSlices`. -/
@[simp, grind =]
theorem wignerOfSlices_apply_of_gt {n : ℕ} (s : ∀ k : Fin n, wignerSliceFinset k.val → ℂ)
    {i j : Fin n} (h : j.val < i.val) : wignerOfSlices n s i j = (Real.sqrt n : ℂ)⁻¹ *
      star (s i ⟨Sum.inl ⟨(j.val, i.val), h⟩, inl_mem_wignerSliceFinset_iff.2 rfl⟩) := by
  rw [wignerOfSlices, of_apply, dite_eq_right h.not_gt, dite_eq_left h]

/-- Diagonal entry formula (`i = j`) for `wignerOfSlices`. -/
@[simp, grind =]
theorem wignerOfSlices_apply_self {n : ℕ} (s : ∀ k : Fin n, wignerSliceFinset k.val → ℂ)
    (i : Fin n) : wignerOfSlices n s i i = (Real.sqrt n : ℂ)⁻¹ *
      ((s i ⟨Sum.inr i.val, inr_mem_wignerSliceFinset_iff.2 rfl⟩).re : ℂ) := by
  simp [wignerOfSlices]

/-- The row-column slice reconstruction map `wignerOfSlices n` is measurable. -/
theorem measurable_wignerOfSlices (n : ℕ) : Measurable (wignerOfSlices n) := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  rcases lt_trichotomy i.val j.val with h | h | h
  · simp only [wignerOfSlices_apply_of_lt _ h]
    exact measurable_const.mul ((measurable_pi_apply _).comp (measurable_pi_apply j))
  · obtain rfl := Fin.ext h; simp only [wignerOfSlices_apply_self]
    exact measurable_const.mul (Complex.measurable_ofReal.comp
      (Complex.continuous_re.measurable.comp
        ((measurable_pi_apply _).comp (measurable_pi_apply i))))
  · simp only [wignerOfSlices_apply_of_gt _ h]
    exact measurable_const.mul (continuous_star.measurable.comp
      ((measurable_pi_apply _).comp (measurable_pi_apply i)))

/-- Every slice reconstruction `wignerOfSlices n s` is a Hermitian matrix. -/
theorem isHermitian_wignerOfSlices (n : ℕ) (s : ∀ k : Fin n, wignerSliceFinset k.val → ℂ) :
    (wignerOfSlices n s).IsHermitian := by
  ext i j; rw [conjTranspose_apply]; rcases lt_trichotomy i.val j.val with h | h | h
  · rw [wignerOfSlices_apply_of_lt s h, wignerOfSlices_apply_of_gt s h]; simp [Complex.conj_ofReal]
  · obtain rfl := Fin.ext h; simp [Complex.conj_ofReal]
  · rw [wignerOfSlices_apply_of_lt s h, wignerOfSlices_apply_of_gt s h]; simp [Complex.conj_ofReal]

/-- Evaluating `wignerOfSlices n` on the slices extracted from `(ξ, η)` recovers `wignerMatrix`. -/
theorem wignerOfSlices_comp_eq_wignerMatrix {Ω : Type*} (ξ : StrictUpper → Ω → ℂ)
    (η : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    wignerOfSlices n (fun (k : Fin n) (u : wignerSliceFinset k.val) ↦
      Sum.elim ξ (fun i ω' ↦ (η i ω' : ℂ)) u.1 ω) = wignerMatrix ξ η n ω := by
  ext i j; rcases lt_trichotomy i.val j.val with h | h | h
  · simp [wignerOfSlices_apply_of_lt _ h, wignerMatrix_apply_of_lt _ _ _ h]
  · obtain rfl := Fin.ext h; simp [wignerOfSlices_apply_self, wignerMatrix_apply_self]
  · simp [wignerOfSlices_apply_of_gt _ h, wignerMatrix_apply_of_gt _ _ _ h]

/-- Modifying a single row-column slice `k` perturbs `wignerOfSlices n` by rank at most `2`. -/
theorem rank_wignerOfSlices_sub_le_two {n : ℕ} (k : Fin n)
    (s s' : ∀ l : Fin n, wignerSliceFinset l.val → ℂ) (hss' : ∀ l, l ≠ k → s l = s' l) :
    (wignerOfSlices n s - wignerOfSlices n s').rank ≤ 2 := by
  refine Matrix.rank_le_two_of_eq_zero_of_ne _ k fun i j hik hjk ↦ ?_
  rw [Matrix.sub_apply, sub_eq_zero]; rcases lt_trichotomy i.val j.val with h | h | h
  · rw [wignerOfSlices_apply_of_lt s h, wignerOfSlices_apply_of_lt s' h, hss' j hjk]
  · obtain rfl := Fin.ext h; rw [wignerOfSlices_apply_self, wignerOfSlices_apply_self, hss' i hik]
  · rw [wignerOfSlices_apply_of_gt s h, wignerOfSlices_apply_of_gt s' h, hss' i hik]

/-- Modifying a single row-column slice `k` of a `(n + 1) × (n + 1)` Wigner matrix changes its
empirical spectral CDF at any threshold `t` by at most `2 / (n + 1)`. -/
theorem abs_spectralMeasure_wignerOfSlices_Iic_sub_le {n : ℕ} (k : Fin (n + 1))
    (s s' : ∀ l : Fin (n + 1), wignerSliceFinset l.val → ℂ)
    (hss' : ∀ l, l ≠ k → s l = s' l) (t : ℝ) :
    |((wignerOfSlices (n + 1) s).spectralMeasure
          (isHermitian_wignerOfSlices (n + 1) s) : Measure ℝ).real (Set.Iic t) -
        ((wignerOfSlices (n + 1) s').spectralMeasure
          (isHermitian_wignerOfSlices (n + 1) s') : Measure ℝ).real (Set.Iic t)| ≤
      2 / (n + 1 : ℝ) := by
  refine ((isHermitian_wignerOfSlices (n + 1) s).abs_spectralMeasure_Iic_sub_le_rank_div_card
    (isHermitian_wignerOfSlices (n + 1) s') t).trans ?_
  rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  gcongr; exact_mod_cast rank_wignerOfSlices_sub_le_two k s s' hss'

/-- Modifying a single row-column slice `k` of a `(n + 1) × (n + 1)` Wigner matrix changes the
Stieltjes transform of its empirical spectral measure at `z` (`z.im ≠ 0`) by at most
`2 / ((n + 1) * |z.im|)`. -/
theorem norm_resolventTransform_spectralMeasure_wignerOfSlices_sub_le {n : ℕ} (k : Fin (n + 1))
    (s s' : ∀ l : Fin (n + 1), wignerSliceFinset l.val → ℂ)
    (hss' : ∀ l, l ≠ k → s l = s' l) {z : ℂ} (hz : z.im ≠ 0) :
    ‖resolventTransform ((wignerOfSlices (n + 1) s).spectralMeasure
          (isHermitian_wignerOfSlices (n + 1) s) : Measure ℝ) z -
        resolventTransform ((wignerOfSlices (n + 1) s').spectralMeasure
          (isHermitian_wignerOfSlices (n + 1) s') : Measure ℝ) z‖ ≤
      2 / ((n + 1 : ℝ) * |z.im|) := by
  refine ((isHermitian_wignerOfSlices (n + 1) s).norm_resolventTransform_spectralMeasure_sub_le_rank
    (isHermitian_wignerOfSlices (n + 1) s') hz).trans ?_
  rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  gcongr; exact_mod_cast rank_wignerOfSlices_sub_le_two k s s' hss'

end TauCeti

/-! ### Moment-free spectral and Stieltjes concentration for Wigner ensembles -/

namespace TauCeti.Probability

private def wignerSliceSample {Ω : Type*} (ξ : StrictUpper → Ω → ℂ) (η : ℕ → Ω → ℝ) (n : ℕ)
    (k : Fin (n + 1)) (ω : Ω) : wignerSliceFinset k.val → ℂ :=
  fun u ↦ Sum.elim ξ (fun i ω' ↦ (η i ω' : ℂ)) u.1 ω

private abbrev wignerStieltjes {Ω : Type*} (ξ : StrictUpper → Ω → ℂ) (η : ℕ → Ω → ℝ) (n : ℕ)
    (z : ℂ) (ω : Ω) : ℂ :=
  resolventTransform ((wignerMatrix ξ η (n + 1) ω).spectralMeasure
    (wignerMatrix_isHermitian ξ η ω (n + 1)) : Measure ℝ) z

private theorem spectralMeasure_wignerOfSlices_sample_eq {Ω : Type*} (ξ : StrictUpper → Ω → ℂ)
    (η : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    (wignerOfSlices (n + 1) (fun k ↦ wignerSliceSample ξ η n k ω)).spectralMeasure
      (isHermitian_wignerOfSlices (n + 1) (fun k ↦ wignerSliceSample ξ η n k ω)) =
    (wignerMatrix ξ η (n + 1) ω).spectralMeasure (wignerMatrix_isHermitian ξ η ω (n + 1)) :=
  spectralMeasure_eq_of_charpoly_eq _ _
    (congrArg Matrix.charpoly (wignerOfSlices_comp_eq_wignerMatrix ξ η (n + 1) ω))

section SpectralConcentration

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : StrictUpper → Ω → ℂ} {η : ℕ → Ω → ℝ}

private theorem aemeasurable_wignerSliceSample (hξ : ∀ ij, AEMeasurable (ξ ij) P)
    (hη : ∀ i, AEMeasurable (η i) P) (n : ℕ) (k : Fin (n + 1)) :
    AEMeasurable (wignerSliceSample ξ η n k) P :=
  iIndepFun.aemeasurable_finset_comp (aemeasurable_sumElim_ofReal hξ hη) (wignerSliceFinset k.val)

private theorem iIndepFun_wignerSliceSample [IsProbabilityMeasure P]
    (hξ : ∀ ij, AEMeasurable (ξ ij) P) (hη : ∀ i, AEMeasurable (η i) P)
    (hindep : iIndepFun (fun k : StrictUpper ⊕ ℕ ↦ Sum.elim ξ (fun i ω ↦ (η i ω : ℂ)) k) P)
    (n : ℕ) : iIndepFun (wignerSliceSample ξ η n) P :=
  hindep.finsets_comp (aemeasurable_sumElim_ofReal hξ hη)
    (fun k : Fin (n + 1) ↦ wignerSliceFinset k.val) fun _ _ hkk' ↦
      pairwise_disjoint_wignerSliceFinset (Fin.val_ne_of_ne hkk')

private theorem measurable_spectralMeasure_wignerOfSlices_Iic (n : ℕ) (t : ℝ) :
    Measurable (fun s : ∀ k : Fin (n + 1), wignerSliceFinset k.val → ℂ ↦
      ((wignerOfSlices (n + 1) s).spectralMeasure
        (isHermitian_wignerOfSlices (n + 1) s) : Measure ℝ).real (Set.Iic t)) := by
  have hm_eval : Measurable (fun μ : Measure ℝ ↦ μ.real (Set.Iic t)) := by
    simp only [Measure.real]; exact (Measure.measurable_coe measurableSet_Iic).ennreal_toReal
  let H : (∀ k : Fin (n + 1), wignerSliceFinset k.val → ℂ) →
      {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ // A.IsHermitian} :=
    fun s ↦ ⟨wignerOfSlices (n + 1) s, isHermitian_wignerOfSlices (n + 1) s⟩
  exact hm_eval.comp (Matrix.measurable_spectralMeasure.subtype_val.comp
    ((measurable_wignerOfSlices (n + 1)).subtype_mk : Measurable H))

private theorem measurable_resolventTransform_wignerOfSlices (n : ℕ) {z : ℂ} (hz : z.im ≠ 0) :
    Measurable (fun s : ∀ k : Fin (n + 1), wignerSliceFinset k.val → ℂ ↦
      resolventTransform ((wignerOfSlices (n + 1) s).spectralMeasure
        (isHermitian_wignerOfSlices (n + 1) s) : Measure ℝ) z) := by
  have hfun : (fun s : ∀ k : Fin (n + 1), wignerSliceFinset k.val → ℂ ↦
      resolventTransform ((wignerOfSlices (n + 1) s).spectralMeasure
        (isHermitian_wignerOfSlices (n + 1) s) : Measure ℝ) z) =
      fun s ↦ (((n + 1 : ℕ) : ℂ)⁻¹ * (wignerOfSlices (n + 1) s - z • 1)⁻¹.trace) := by
    ext1 s; simpa using resolventTransform_spectralMeasure (wignerOfSlices (n + 1) s)
      (isHermitian_wignerOfSlices (n + 1) s)
      ((isHermitian_wignerOfSlices (n + 1) s).notMem_spectrum_of_im_ne_zero hz)
  rw [hfun]
  have hm_sub : Measurable (fun s : ∀ k : Fin (n + 1), wignerSliceFinset k.val → ℂ ↦
      wignerOfSlices (n + 1) s - z • 1) := Measurable.of_eval_matrix _ fun _ _ ↦ by
    simp only [Matrix.sub_apply]
    exact (Matrix.measurable_apply.comp (measurable_wignerOfSlices (n + 1))).sub measurable_const
  have hm_tr : Measurable (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ ↦ M.trace) := by
    simp only [Matrix.trace, Matrix.diag_apply]
    exact Finset.measurable_sum _ fun _ _ ↦ Matrix.measurable_apply
  exact measurable_const.mul (hm_tr.comp (measurable_inv.comp hm_sub))

private theorem sum_wigner_cdf_proxy_eq (n : ℕ) :
    (∑ _ : Fin (n + 1), (2 / (n + 1 : ℝ)).toNNReal ^ 2 / 4) = (n + 1 : ℝ≥0)⁻¹ := by
  ext; rw [TauCeti.Probability.coe_sum_toNNReal_sq_div_four (fun _ ↦ by positivity)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_inv]
  push_cast; have : (n + 1 : ℝ) ≠ 0 := by positivity
  field_simp

private theorem sum_wigner_stieltjes_proxy_eq (n : ℕ) {z : ℂ} (hz : z.im ≠ 0) :
    (∑ _ : Fin (n + 1), (2 / ((n + 1 : ℝ) * |z.im|)).toNNReal ^ 2 / 4) =
      ((n + 1 : ℝ≥0) * (z.im ^ 2).toNNReal)⁻¹ := by
  ext; rw [TauCeti.Probability.coe_sum_toNNReal_sq_div_four (fun _ ↦ by positivity),
    NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one,
    Real.coe_toNNReal _ (sq_nonneg z.im)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one]
  have : (n + 1 : ℝ) ≠ 0 := by positivity
  have : |z.im| ≠ 0 := abs_ne_zero.2 hz; field_simp; rw [sq_abs]

private theorem hasSubgaussianMGF_linear_resolventTransform_wignerMatrix [IsProbabilityMeasure P]
    (hξ : ∀ ij, AEMeasurable (ξ ij) P) (hη : ∀ i, AEMeasurable (η i) P)
    (hindep : iIndepFun (fun k : StrictUpper ⊕ ℕ ↦ Sum.elim ξ (fun i ω ↦ (η i ω : ℂ)) k) P)
    (n : ℕ) {z : ℂ} (hz : z.im ≠ 0) (L : ℂ → ℝ) (hL_meas : Measurable L)
    (hL_lip : ∀ u v : ℂ, |L u - L v| ≤ ‖u - v‖) :
    HasSubgaussianMGF
      (fun ω ↦ L (wignerStieltjes ξ η n z ω) - ∫ ω', L (wignerStieltjes ξ η n z ω') ∂P)
      ((n + 1 : ℝ≥0) * (z.im ^ 2).toNNReal)⁻¹ P ∧
    Var[fun ω ↦ L (wignerStieltjes ξ η n z ω); P] ≤ 1 / ((n + 1 : ℝ) * z.im ^ 2) := by
  let f : (∀ k : Fin (n + 1), wignerSliceFinset k.val → ℂ) → ℝ := fun s ↦
    L (resolventTransform ((wignerOfSlices (n + 1) s).spectralMeasure
      (isHermitian_wignerOfSlices (n + 1) s) : Measure ℝ) z)
  have hf_meas : Measurable f := hL_meas.comp (measurable_resolventTransform_wignerOfSlices n hz)
  have hf_bd (k : Fin (n + 1)) (s s') (hss' : ∀ l, l ≠ k → s l = s' l) :
      |f s - f s'| ≤ 2 / ((n + 1 : ℝ) * |z.im|) :=
    (hL_lip _ _).trans
      (norm_resolventTransform_spectralMeasure_wignerOfSlices_sub_le k s s' hss' hz)
  have hf_eq (ω : Ω) : f (fun k ↦ wignerSliceSample ξ η n k ω) = L (wignerStieltjes ξ η n z ω) := by
    dsimp only [f, wignerStieltjes]; rw [spectralMeasure_wignerOfSlices_sample_eq]
  have hW_indep := iIndepFun_wignerSliceSample hξ hη hindep n
  have hW_meas := aemeasurable_wignerSliceSample hξ hη n
  constructor
  · have hsub := hW_indep.hasSubgaussianMGF_of_bounded_differences hW_meas f hf_meas
      (fun _ ↦ (2 / ((n + 1 : ℝ) * |z.im|)).toNNReal) fun k s s' hss' ↦
        (hf_bd k s s' hss').trans_eq (Real.coe_toNNReal _ (by positivity)).symm
    rw [sum_wigner_stieltjes_proxy_eq n hz] at hsub
    refine hsub.congr (.of_forall fun ω ↦ ?_); dsimp only; simp only [hf_eq]
  · have hvar := hW_indep.variance_le_of_bounded_differences hW_meas hf_meas
      (fun _ ↦ 2 / ((n + 1 : ℝ) * |z.im|)) hf_bd
    rw [show (fun ω ↦ f (fun k ↦ wignerSliceSample ξ η n k ω)) = _ from funext hf_eq] at hvar
    refine hvar.trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one]
    have : (n + 1 : ℝ) ≠ 0 := by positivity
    have : |z.im| ≠ 0 := abs_ne_zero.2 hz; field_simp; rw [sq_abs]

/-- **Sub-Gaussian MGF bound for the empirical spectral CDF of a Wigner matrix.**
Without any moment or centering assumptions on `(ξ, η)`, the centered empirical spectral CDF of
`wignerMatrix ξ η (n + 1)` at `t` has sub-Gaussian variance proxy `(n + 1)⁻¹`. -/
theorem hasSubgaussianMGF_spectralMeasure_wignerMatrix_Iic [IsProbabilityMeasure P]
    (hξ : ∀ ij, AEMeasurable (ξ ij) P) (hη : ∀ i, AEMeasurable (η i) P)
    (hindep : iIndepFun (fun k : StrictUpper ⊕ ℕ ↦ Sum.elim ξ (fun i ω ↦ (η i ω : ℂ)) k) P)
    (n : ℕ) (t : ℝ) :
    HasSubgaussianMGF
      (fun ω ↦ ((wignerMatrix ξ η (n + 1) ω).spectralMeasure
          (wignerMatrix_isHermitian ξ η ω (n + 1)) : Measure ℝ).real (Set.Iic t) -
        ∫ ω', ((wignerMatrix ξ η (n + 1) ω').spectralMeasure
          (wignerMatrix_isHermitian ξ η ω' (n + 1)) : Measure ℝ).real (Set.Iic t) ∂P)
      (n + 1 : ℝ≥0)⁻¹ P := by
  let f : (∀ k : Fin (n + 1), wignerSliceFinset k.val → ℂ) → ℝ := fun s ↦
    ((wignerOfSlices (n + 1) s).spectralMeasure
      (isHermitian_wignerOfSlices (n + 1) s) : Measure ℝ).real (Set.Iic t)
  have hf_eq (ω : Ω) : f (fun k ↦ wignerSliceSample ξ η n k ω) =
      ((wignerMatrix ξ η (n + 1) ω).spectralMeasure
        (wignerMatrix_isHermitian ξ η ω (n + 1)) : Measure ℝ).real (Set.Iic t) := by
    dsimp only [f]; rw [spectralMeasure_wignerOfSlices_sample_eq]
  have hsub := (iIndepFun_wignerSliceSample hξ hη hindep n).hasSubgaussianMGF_of_bounded_differences
    (aemeasurable_wignerSliceSample hξ hη n) f
    (measurable_spectralMeasure_wignerOfSlices_Iic n t) (fun _ ↦ (2 / (n + 1 : ℝ)).toNNReal)
    (fun k s s' hss' ↦ (abs_spectralMeasure_wignerOfSlices_Iic_sub_le k s s' hss' t).trans_eq
      (Real.coe_toNNReal _ (by positivity)).symm)
  rw [sum_wigner_cdf_proxy_eq n] at hsub
  refine hsub.congr (.of_forall fun ω ↦ ?_); dsimp only; simp only [hf_eq]

/-- **Two-sided exponential tail bound for the empirical spectral CDF of a Wigner matrix.**
For `0 ≤ ε`, the empirical CDF at `t` deviates from its mean by at least `ε` with probability at
most `2 * exp (-(n + 1) * ε ^ 2 / 2)`. -/
theorem measureReal_abs_spectralMeasure_wignerMatrix_Iic_sub_mean_ge_le [IsProbabilityMeasure P]
    (hξ : ∀ ij, AEMeasurable (ξ ij) P) (hη : ∀ i, AEMeasurable (η i) P)
    (hindep : iIndepFun (fun k : StrictUpper ⊕ ℕ ↦ Sum.elim ξ (fun i ω ↦ (η i ω : ℂ)) k) P)
    (n : ℕ) (t : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ |((wignerMatrix ξ η (n + 1) ω).spectralMeasure
          (wignerMatrix_isHermitian ξ η ω (n + 1)) : Measure ℝ).real (Set.Iic t) -
        ∫ ω', ((wignerMatrix ξ η (n + 1) ω').spectralMeasure
          (wignerMatrix_isHermitian ξ η ω' (n + 1)) : Measure ℝ).real (Set.Iic t) ∂P|} ≤
      2 * Real.exp (-(n + 1 : ℝ) * ε ^ 2 / 2) := by
  have h := ProbabilityTheory.two_sided_measureReal_of_hasSubgaussianMGF
    (hasSubgaussianMGF_spectralMeasure_wignerMatrix_Iic hξ hη hindep n t) hε
  have : (n + 1 : ℝ) ≠ 0 := by positivity
  rwa [show -ε ^ 2 / (2 * (((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ)) = -(n + 1 : ℝ) * ε ^ 2 / 2 by
    push_cast; field_simp] at h

/-- For `z.im ≠ 0`, the Stieltjes transform of `wignerMatrix ξ η (n + 1)` belongs to `Lᵖ(P)`. -/
theorem memLp_resolventTransform_spectralMeasure_wignerMatrix [IsFiniteMeasure P]
    (hξ : ∀ ij, AEMeasurable (ξ ij) P) (hη : ∀ i, AEMeasurable (η i) P)
    (n : ℕ) {z : ℂ} (hz : z.im ≠ 0) (p : ℝ≥0∞) :
    MemLp (fun ω ↦ resolventTransform ((wignerMatrix ξ η (n + 1) ω).spectralMeasure
      (wignerMatrix_isHermitian ξ η ω (n + 1)) : Measure ℝ) z) p P := by
  have hW_tup := aemeasurable_pi_iff.2 (aemeasurable_wignerSliceSample hξ hη n)
  have hm : AEMeasurable (wignerStieltjes ξ η n z) P := by
    have heq : wignerStieltjes ξ η n z = (fun s ↦ resolventTransform
        ((wignerOfSlices (n + 1) s).spectralMeasure
          (isHermitian_wignerOfSlices (n + 1) s) : Measure ℝ) z) ∘
        fun ω k ↦ wignerSliceSample ξ η n k ω := by
      ext1 ω; dsimp only [Function.comp_apply, wignerStieltjes]
      rw [spectralMeasure_wignerOfSlices_sample_eq]
    exact heq ▸ (measurable_resolventTransform_wignerOfSlices n hz).comp_aemeasurable hW_tup
  refine MemLp.of_bound hm.aestronglyMeasurable |z.im|⁻¹ (ae_of_all _ fun ω ↦ ?_)
  rw [resolventTransform_spectralMeasure (wignerMatrix ξ η (n + 1) ω)
    (wignerMatrix_isHermitian ξ η ω (n + 1))
    ((wignerMatrix_isHermitian ξ η ω (n + 1)).notMem_spectrum_of_im_ne_zero hz)]
  open scoped Matrix.Norms.L2Operator in
  exact (Matrix.norm_normalized_trace_le_l2_opNorm _).trans
    ((wignerMatrix_isHermitian ξ η ω (n + 1)).l2_opNorm_inv_sub_smul_one_le hz)

/-- For `z.im ≠ 0`, the Stieltjes transform of `wignerMatrix ξ η (n + 1)` is Bochner integrable. -/
theorem integrable_resolventTransform_spectralMeasure_wignerMatrix [IsFiniteMeasure P]
    (hξ : ∀ ij, AEMeasurable (ξ ij) P) (hη : ∀ i, AEMeasurable (η i) P)
    (n : ℕ) {z : ℂ} (hz : z.im ≠ 0) :
    Integrable (fun ω ↦ resolventTransform ((wignerMatrix ξ η (n + 1) ω).spectralMeasure
      (wignerMatrix_isHermitian ξ η ω (n + 1)) : Measure ℝ) z) P :=
  memLp_one_iff_integrable.1 (memLp_resolventTransform_spectralMeasure_wignerMatrix hξ hη n hz 1)

/-- Sub-Gaussian MGF bound for `Re m_{n+1}(z)` (`z.im ≠ 0`), proxy `((n + 1) * z.im ^ 2)⁻¹`. -/
theorem hasSubgaussianMGF_re_resolventTransform_spectralMeasure_wignerMatrix
    [IsProbabilityMeasure P] (hξ : ∀ ij, AEMeasurable (ξ ij) P) (hη : ∀ i, AEMeasurable (η i) P)
    (hindep : iIndepFun (fun k : StrictUpper ⊕ ℕ ↦ Sum.elim ξ (fun i ω ↦ (η i ω : ℂ)) k) P)
    (n : ℕ) {z : ℂ} (hz : z.im ≠ 0) :
    HasSubgaussianMGF
      (fun ω ↦ (resolventTransform ((wignerMatrix ξ η (n + 1) ω).spectralMeasure
          (wignerMatrix_isHermitian ξ η ω (n + 1)) : Measure ℝ) z).re -
        ∫ ω', (resolventTransform ((wignerMatrix ξ η (n + 1) ω').spectralMeasure
          (wignerMatrix_isHermitian ξ η ω' (n + 1)) : Measure ℝ) z).re ∂P)
      ((n + 1 : ℝ≥0) * (z.im ^ 2).toNNReal)⁻¹ P :=
  (hasSubgaussianMGF_linear_resolventTransform_wignerMatrix hξ hη hindep n hz Complex.re
    Complex.continuous_re.measurable fun u v ↦ Complex.sub_re u v ▸ Complex.abs_re_le_norm _).1

/-- Sub-Gaussian MGF bound for `Im m_{n+1}(z)` (`z.im ≠ 0`), proxy `((n + 1) * z.im ^ 2)⁻¹`. -/
theorem hasSubgaussianMGF_im_resolventTransform_spectralMeasure_wignerMatrix
    [IsProbabilityMeasure P] (hξ : ∀ ij, AEMeasurable (ξ ij) P) (hη : ∀ i, AEMeasurable (η i) P)
    (hindep : iIndepFun (fun k : StrictUpper ⊕ ℕ ↦ Sum.elim ξ (fun i ω ↦ (η i ω : ℂ)) k) P)
    (n : ℕ) {z : ℂ} (hz : z.im ≠ 0) :
    HasSubgaussianMGF
      (fun ω ↦ (resolventTransform ((wignerMatrix ξ η (n + 1) ω).spectralMeasure
          (wignerMatrix_isHermitian ξ η ω (n + 1)) : Measure ℝ) z).im -
        ∫ ω', (resolventTransform ((wignerMatrix ξ η (n + 1) ω').spectralMeasure
          (wignerMatrix_isHermitian ξ η ω' (n + 1)) : Measure ℝ) z).im ∂P)
      ((n + 1 : ℝ≥0) * (z.im ^ 2).toNNReal)⁻¹ P :=
  (hasSubgaussianMGF_linear_resolventTransform_wignerMatrix hξ hη hindep n hz Complex.im
    Complex.continuous_im.measurable fun u v ↦ Complex.sub_im u v ▸ Complex.abs_im_le_norm _).1

private theorem norm_sub_mean_sq_eq_re_add_im {m : Ω → ℂ} (hm_int : Integrable m P) (ω : Ω) :
    ‖m ω - ∫ ω', m ω' ∂P‖ ^ 2 =
      ((m ω).re - ∫ ω', (m ω').re ∂P) ^ 2 + ((m ω).im - ∫ ω', (m ω').im ∂P) ^ 2 := by
  rw [show (∫ ω', (m ω').re ∂P) = (∫ ω', m ω' ∂P).re by
      simpa using Complex.reCLM.integral_comp_comm hm_int,
    show (∫ ω', (m ω').im ∂P) = (∫ ω', m ω' ∂P).im by
      simpa using Complex.imCLM.integral_comp_comm hm_int,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

/-- **Mean-square Stieltjes-transform fluctuation bound for Wigner matrices.**
For `z.im ≠ 0`, `∫ ‖m_{n+1}(ω) - ∫ m_{n+1} dP‖ ^ 2 dP ≤ 2 / ((n + 1) * z.im ^ 2)`. -/
theorem integral_norm_resolventTransform_spectralMeasure_wignerMatrix_sub_mean_sq_le
    [IsProbabilityMeasure P] (hξ : ∀ ij, AEMeasurable (ξ ij) P) (hη : ∀ i, AEMeasurable (η i) P)
    (hindep : iIndepFun (fun k : StrictUpper ⊕ ℕ ↦ Sum.elim ξ (fun i ω ↦ (η i ω : ℂ)) k) P)
    (n : ℕ) {z : ℂ} (hz : z.im ≠ 0) :
    ∫ ω, ‖resolventTransform ((wignerMatrix ξ η (n + 1) ω).spectralMeasure
          (wignerMatrix_isHermitian ξ η ω (n + 1)) : Measure ℝ) z -
        ∫ ω', resolventTransform ((wignerMatrix ξ η (n + 1) ω').spectralMeasure
          (wignerMatrix_isHermitian ξ η ω' (n + 1)) : Measure ℝ) z ∂P‖ ^ 2 ∂P ≤
      2 / ((n + 1 : ℝ) * z.im ^ 2) := by
  let m : Ω → ℂ := wignerStieltjes ξ η n z
  have hm_int := integrable_resolventTransform_spectralMeasure_wignerMatrix hξ hη n hz
  have hm_lp := memLp_resolventTransform_spectralMeasure_wignerMatrix hξ hη n hz 2
  have hvar_re := (hasSubgaussianMGF_linear_resolventTransform_wignerMatrix hξ hη hindep n hz
    Complex.re Complex.continuous_re.measurable
    fun u v ↦ Complex.sub_re u v ▸ Complex.abs_re_le_norm _).2
  have hvar_im := (hasSubgaussianMGF_linear_resolventTransform_wignerMatrix hξ hη hindep n hz
    Complex.im Complex.continuous_im.measurable
    fun u v ↦ Complex.sub_im u v ▸ Complex.abs_im_le_norm _).2
  have hre_lp : MemLp (fun ω ↦ (m ω).re) 2 P := Complex.reCLM.comp_memLp' hm_lp
  have him_lp : MemLp (fun ω ↦ (m ω).im) 2 P := Complex.imCLM.comp_memLp' hm_lp
  change ∫ ω, ‖m ω - ∫ ω', m ω' ∂P‖ ^ 2 ∂P ≤ 2 / ((n + 1 : ℝ) * z.im ^ 2)
  have hre_sq : Integrable (fun ω ↦ ((m ω).re - ∫ ω', (m ω').re ∂P) ^ 2) P :=
    (hre_lp.sub (memLp_const _)).integrable_sq
  have him_sq : Integrable (fun ω ↦ ((m ω).im - ∫ ω', (m ω').im ∂P) ^ 2) P :=
    (him_lp.sub (memLp_const _)).integrable_sq
  rw [show (fun ω ↦ ‖m ω - ∫ ω', m ω' ∂P‖ ^ 2) = _ from
      funext (norm_sub_mean_sq_eq_re_add_im hm_int),
    integral_add hre_sq him_sq, ← variance_eq_integral hre_lp.aemeasurable,
    ← variance_eq_integral him_lp.aemeasurable]
  exact (add_le_add hvar_re hvar_im).trans_eq (by ring)

/-- **Two-sided exponential tail bound for Wigner Stieltjes transforms.**
For `z.im ≠ 0` and `0 ≤ ε`,
`P.real {ω | ε ≤ ‖m_{n+1}(ω) - ∫ m_{n+1} dP‖} ≤ 4 * exp (-(n + 1) * z.im ^ 2 * ε ^ 2 / 4)`. -/
theorem measureReal_norm_resolventTransform_spectralMeasure_wignerMatrix_sub_mean_ge_le
    [IsProbabilityMeasure P] (hξ : ∀ ij, AEMeasurable (ξ ij) P) (hη : ∀ i, AEMeasurable (η i) P)
    (hindep : iIndepFun (fun k : StrictUpper ⊕ ℕ ↦ Sum.elim ξ (fun i ω ↦ (η i ω : ℂ)) k) P)
    (n : ℕ) {z : ℂ} (hz : z.im ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ ‖resolventTransform ((wignerMatrix ξ η (n + 1) ω).spectralMeasure
          (wignerMatrix_isHermitian ξ η ω (n + 1)) : Measure ℝ) z -
        ∫ ω', resolventTransform ((wignerMatrix ξ η (n + 1) ω').spectralMeasure
          (wignerMatrix_isHermitian ξ η ω' (n + 1)) : Measure ℝ) z ∂P‖} ≤
      4 * Real.exp (-(n + 1 : ℝ) * z.im ^ 2 * ε ^ 2 / 4) := by
  let m : Ω → ℂ := wignerStieltjes ξ η n z
  have hm_int := integrable_resolventTransform_spectralMeasure_wignerMatrix hξ hη n hz
  let δ : ℝ := ε / Real.sqrt 2
  have hδ : 0 ≤ δ := div_nonneg hε (Real.sqrt_nonneg 2)
  have hincl : {ω | ε ≤ ‖m ω - ∫ ω', m ω' ∂P‖} ⊆
      {ω | δ ≤ |(m ω).re - ∫ ω', (m ω').re ∂P|} ∪ {ω | δ ≤ |(m ω).im - ∫ ω', (m ω').im ∂P|} := by
    intro ω hω
    rw [Set.mem_ofPred_eq] at hω; rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    by_contra! hlt
    have hsq (x : ℝ) (hx : |x| < δ) : x ^ 2 < δ ^ 2 := by
      rw [← sq_abs]; exact sq_lt_sq.2 (by rwa [abs_abs, abs_of_nonneg hδ])
    have hδ_sq : δ ^ 2 + δ ^ 2 = ε ^ 2 := by
      dsimp only [δ]; rw [div_pow, Real.sq_sqrt (by positivity)]; ring
    linarith [hsq _ hlt.1, hsq _ hlt.2, norm_sub_mean_sq_eq_re_add_im hm_int ω,
      sq_le_sq' (by linarith) hω]
  let σ : ℝ≥0 := ((n + 1 : ℝ≥0) * (z.im ^ 2).toNNReal)⁻¹
  have hexp : -δ ^ 2 / (2 * (σ : ℝ)) = -(n + 1 : ℝ) * z.im ^ 2 * ε ^ 2 / 4 := by
    rw [show (σ : ℝ) = ((n + 1 : ℝ) * z.im ^ 2)⁻¹ by
      dsimp only [σ]; rw [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast,
        NNReal.coe_one, Real.coe_toNNReal _ (sq_nonneg z.im)]]
    dsimp only [δ]; rw [div_pow, Real.sq_sqrt (by positivity)]
    have : (n + 1 : ℝ) ≠ 0 := by positivity
    have : z.im ^ 2 ≠ 0 := pow_ne_zero 2 hz; field_simp; ring
  have hre := ProbabilityTheory.two_sided_measureReal_of_hasSubgaussianMGF
    (hasSubgaussianMGF_re_resolventTransform_spectralMeasure_wignerMatrix hξ hη hindep n hz) hδ
  have him := ProbabilityTheory.two_sided_measureReal_of_hasSubgaussianMGF
    (hasSubgaussianMGF_im_resolventTransform_spectralMeasure_wignerMatrix hξ hη hindep n hz) hδ
  rw [hexp] at hre him
  exact ((measureReal_mono hincl).trans (measureReal_union_le _ _)).trans (by linarith)

/-- **Almost-sure vanishing of Wigner Stieltjes-transform fluctuations.**
For any infinite Wigner array with mutually independent entries and `z.im ≠ 0`,
`m_{n+1}(ω) - E[m_{n+1}] → 0` as `n → ∞` for `P`-almost every `ω`. -/
theorem ae_tendsto_resolventTransform_spectralMeasure_wignerMatrix_sub_mean
    [IsProbabilityMeasure P] (hξ : ∀ ij, AEMeasurable (ξ ij) P) (hη : ∀ i, AEMeasurable (η i) P)
    (hindep : iIndepFun (fun k : StrictUpper ⊕ ℕ ↦ Sum.elim ξ (fun i ω ↦ (η i ω : ℂ)) k) P)
    {z : ℂ} (hz : z.im ≠ 0) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n ↦ resolventTransform ((wignerMatrix ξ η (n + 1) ω).spectralMeasure
          (wignerMatrix_isHermitian ξ η ω (n + 1)) : Measure ℝ) z -
        ∫ ω', resolventTransform ((wignerMatrix ξ η (n + 1) ω').spectralMeasure
          (wignerMatrix_isHermitian ξ η ω' (n + 1)) : Measure ℝ) z ∂P)
      Filter.atTop (nhds 0) := by
  let Δ (n : ℕ) (ω : Ω) : ℝ := ‖wignerStieltjes ξ η n z ω - ∫ ω', wignerStieltjes ξ η n z ω' ∂P‖
  have hbc (k : ℕ) : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, Δ n ω < (k + 1 : ℝ)⁻¹ := by
    let ε : ℝ := (k + 1 : ℝ)⁻¹
    have hε : 0 < ε := by positivity
    let α : ℝ := z.im ^ 2 * ε ^ 2 / 4
    have hα : 0 < α := by have := sq_pos_of_ne_zero hz; positivity
    have hbound (n : ℕ) : P {ω | ε ≤ Δ n ω} ≤
        ENNReal.ofReal (4 * Real.exp (-α) * (Real.exp (-α)) ^ n) := by
      have hreal := measureReal_norm_resolventTransform_spectralMeasure_wignerMatrix_sub_mean_ge_le
        hξ hη hindep n hz hε.le
      rw [show 4 * Real.exp (-(n + 1 : ℝ) * z.im ^ 2 * ε ^ 2 / 4) =
          4 * Real.exp (-α) * (Real.exp (-α)) ^ n by
        rw [← Real.exp_nat_mul, mul_assoc 4, ← Real.exp_add]; congr 2; dsimp only [α]; ring]
        at hreal
      rw [← ofReal_measureReal (s := {ω | ε ≤ Δ n ω})]
      exact ENNReal.ofReal_le_ofReal hreal
    have hsum := (summable_geometric_of_lt_one (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hα))).mul_left (4 * Real.exp (-α))
    have htsum : (∑' n, P {ω | ε ≤ Δ n ω}) ≠ ∞ := ne_top_of_le_ne_top
      (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum ▸ ENNReal.ofReal_ne_top)
      (tsum_le_tsum hbound)
    filter_upwards [ae_eventually_notMem htsum] with _ hω using hω.mono fun _ hn ↦ lt_of_not_ge hn
  filter_upwards [ae_all_iff.2 hbc] with ω hω
  rw [tendsto_iff_norm_sub_tendsto_zero]; refine Metric.tendsto_nhds.2 fun δ hδ ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_gt δ⁻¹
  have hk_lt : (k + 1 : ℝ)⁻¹ < δ := (inv_lt_comm₀ hδ (by positivity)).1 (hk.trans (by linarith))
  filter_upwards [hω k] with n hn
  simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hn.trans hk_lt

end SpectralConcentration

end TauCeti.Probability

end
