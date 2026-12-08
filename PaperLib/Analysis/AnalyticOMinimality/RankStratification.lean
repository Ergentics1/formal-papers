module

public import PaperLib.Analysis.AnalyticOMinimality.CriticalMeasure
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Submersion Open Mapping and Fiberwise Rank Stratification

This module develops submersion, critical-measure, and fiberwise rank-stratification tools for
pullbacks of Pfaffian 1-forms and Rolle leaves on `D`-definable `C²` cells.

## Main Results
- `Real.mem_interior_image_of_li_submersion`: open-mapping / submersion criterion along a
  transverse intersection of pullback Rolle leaves and `C¹` level sets.
- `Real.volume_image_sub_const_crit_eq_zero`: measure-zero critical image on a `D`-definable
  subset where a `C²` function `ρ` is constant and `β • ∇ρ + ∑ c_i ∇f_i` (`c ≠ 0`) lies in the
  span of the pullback Rolle 1-forms.
- `Real.volume_crit_rho_values_eq_zero`: the set of critical values of `ρ` along the pullback
  Rolle leaves has Lebesgue measure zero in `ℝ`.
- `Real.RankStratifiedCell`: a `C²` cell in `ℝ^{p + N}` equipped with a fiberwise proper `C²`
  exhaustion and a fixed subset `I` of pullback 1-forms forming a fiberwise basis spanning all `k`
  pullback 1-forms.
- `Real.exists_rank_stratified_cells`: every `D`-definable set `S ⊆ ℝ^{p + N}` mapping into the
  domains of `k` definable 1-forms is covered by finitely many `RankStratifiedCell`s.
-/

open Set Filter Topology MeasureTheory
open scoped Matrix

@[expose] public section

namespace Real

/-! ### 1. Submersion Open-Mapping Criterion Along Pullback Rolle Leaves -/

private noncomputable def fmFormCLM {d : ℕ} (v : Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] ℝ :=
  ∑ t : Fin d, v t • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) t

private lemma fmFormCLM_apply {d : ℕ} (v x : Fin d → ℝ) :
    fmFormCLM v x = ∑ t : Fin d, v t * x t := by
  simp [fmFormCLM]

private lemma fm_surjective_of_li {d r : ℕ} {v : Fin r → Fin d → ℝ}
    (hli : LinearIndependent ℝ v) :
    (ContinuousLinearMap.pi fun i : Fin r ↦ fmFormCLM (v i)).range = ⊤ := by
  rw [eq_top_iff]
  intro y _
  let M : Matrix (Fin r) (Fin r) ℝ := gramMatrix v
  have hdet : M.det ≠ 0 := (linearIndependent_iff_gramDet_ne_zero v).mp hli
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  let c : Fin r → ℝ := M⁻¹.mulVec y
  let x : Fin d → ℝ := fun t ↦ ∑ j : Fin r, c j * v j t
  refine ⟨x, funext fun i ↦ ?_⟩
  change fmFormCLM (v i) x = y i
  rw [fmFormCLM_apply]
  have h1 : ∑ t : Fin d, v i t * ∑ j : Fin r, c j * v j t = (M.mulVec c) i := by
    simp only [Matrix.mulVec, dotProduct, M, gramMatrix_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro t _; ring
  rw [h1]
  have hmul : M.mulVec c = y := by
    dsimp only [c]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hu, Matrix.one_mulVec]
  exact congrFun hmul i

private lemma fm_fderiv_eq_formCLM {d : ℕ} {f : (Fin d → ℝ) → ℝ} {p : Fin d → ℝ} (x : Fin d → ℝ) :
    fderiv ℝ f p x = fmFormCLM (fun t ↦ fderiv ℝ f p (Pi.single t 1)) x := by
  rw [fmFormCLM_apply]
  have hx : x = ∑ t : Fin d, x t • Pi.single t (1 : ℝ) := by
    ext s; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  rw [map_sum]
  apply Finset.sum_congr rfl; intro t _
  rw [map_smul, smul_eq_mul, mul_comm]

private lemma fm_hasFDerivAt_comp_rolle {d n : ℕ} {Ψ : (Fin d → ℝ) → Fin n → ℝ}
    {Fj : (Fin n → ℝ) → ℝ} {aj : (Fin n → ℝ) → Fin n → ℝ} {p : Fin d → ℝ} {lam : ℝ}
    (hΨ : DifferentiableAt ℝ Ψ p)
    (hFj : HasFDerivAt Fj
      (lam • (∑ l : Fin n, aj (Ψ p) l •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) l)) (Ψ p)) :
    HasFDerivAt (Fj ∘ Ψ)
      (lam • fmFormCLM (pullbackForm Ψ aj p)) p := by
  have hcomp := hFj.comp p hΨ.hasFDerivAt
  convert hcomp using 1
  ext v
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    fmFormCLM_apply, pullbackForm_apply]
  congr 1
  have hv : v = ∑ t : Fin d, v t • Pi.single t (1 : ℝ) := by
    ext s; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv]
  rw [map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro t _
  apply Finset.sum_congr rfl; intro l _; ring

/-- **Submersion Open-Mapping Criterion**: if on open `V ⊆ Fin m → ℝ`, the `I`-indexed pullback
Rolle 1-forms are a basis of all `k` pullback forms everywhere on `V`, and at `u₀ ∈ V` (with
`∀ j, Ψ u₀ ∈ L j` and `g u₀ = 0`) the combined family `(b_I, ∇g, ∇f)` is linearly independent,
then `f u₀` lies in the interior of `f '' {u ∈ V | (∀ j, Ψ u ∈ L j) ∧ g u = 0}`. -/
theorem mem_interior_image_of_li_submersion {m N k q n : ℕ} {V : Set (Fin m → ℝ)}
    {Ψ : (Fin m → ℝ) → Fin N → ℝ}
    {U : Fin k → Set (Fin N → ℝ)} {a : Fin k → (Fin N → ℝ) → Fin N → ℝ}
    {L : Fin k → Set (Fin N → ℝ)}
    {g : (Fin m → ℝ) → Fin q → ℝ} {f : (Fin m → ℝ) → Fin n → ℝ}
    {I : Finset (Fin k)} (eI : Fin I.card ≃ I)
    (hV : IsOpen V) (hΨ : ContDiffOn ℝ 1 Ψ V)
    (hU_open : ∀ j, IsOpen (U j)) (hmaps : ∀ j, MapsTo Ψ V (U j))
    (ha_cd : ∀ j, ContDiffOn ℝ 1 (a j) (U j)) (ha_nz : ∀ j, ∀ y ∈ U j, a j y ≠ 0)
    (hL : ∀ j, IsRolleLeaf (U j) (a j) (L j))
    (hg : ContDiffOn ℝ 1 g V) (hf : ContDiffOn ℝ 1 f V)
    (hI_li : ∀ u ∈ V, LinearIndependent ℝ (fun r : Fin I.card ↦ pullbackForm Ψ (a (eI r).1) u))
    (hI_span : ∀ u ∈ V, ∀ j : Fin k, pullbackForm Ψ (a j) u ∈
      Submodule.span ℝ (Set.range fun r : Fin I.card ↦ pullbackForm Ψ (a (eI r).1) u))
    {u₀ : Fin m → ℝ} (hu₀V : u₀ ∈ V) (hu₀L : ∀ j : Fin k, Ψ u₀ ∈ L j) (hu₀g : g u₀ = 0)
    (hsub : LinearIndependent ℝ (Fin.append
      (fun r : Fin I.card ↦ pullbackForm Ψ (a (eI r).1) u₀)
      (Fin.append
        (fun s : Fin q ↦ fun t ↦ fderiv ℝ (fun x ↦ g x s) u₀ (Pi.single t 1))
        (fun i : Fin n ↦ fun t ↦ fderiv ℝ (fun x ↦ f x i) u₀ (Pi.single t 1))))) :
    f u₀ ∈ interior (f '' {u ∈ V | (∀ j : Fin k, Ψ u ∈ L j) ∧ g u = 0}) := by
  -- Step 1: Locally near `u₀`, satisfying the `I`-indexed Rolle leaves implies ALL `k` leaves.
  have hcc_sub : connectedComponentIn {u ∈ V | ∀ r : Fin I.card, Ψ u ∈ L (eI r).1} u₀ ⊆
      {u ∈ V | ∀ j : Fin k, Ψ u ∈ L j} := by
    intro u hu
    refine ⟨(connectedComponentIn_subset _ u₀ hu).1, fun j ↦ ?_⟩
    have heq := connectedComponentIn_eq_of_mem_span_pullbackForm
      (U := fun r : Fin I.card ↦ U (eI r).1)
      (a := fun r : Fin I.card ↦ a (eI r).1)
      (L := fun r : Fin I.card ↦ L (eI r).1)
      (Uk := U j) (ak := a j) (Lk := L j)
      hV hΨ (fun r ↦ hL (eI r).1) (hU_open j) (hmaps j) (ha_cd j) (ha_nz j) (hL j)
      hI_li (fun x hx ↦ hI_span x hx j) hu₀V (fun r ↦ hu₀L (eI r).1) (hu₀L j)
    rw [← heq] at hu
    exact (connectedComponentIn_subset _ u₀ hu).2.2
  obtain ⟨W₁, hW₁_open, hu₀W₁, hW₁_cc⟩ := exists_open_inter_subset_connectedComponentIn
    (U := fun r : Fin I.card ↦ U (eI r).1)
    (a := fun r : Fin I.card ↦ a (eI r).1)
    (L := fun r : Fin I.card ↦ L (eI r).1)
    hV hΨ (fun r ↦ hL (eI r).1)
    (mem_connectedComponentIn ⟨hu₀V, fun r ↦ hu₀L (eI r).1⟩) (hI_li u₀ hu₀V)
  -- Step 2: Local `C¹` defining equations `Fj` for the `I`-indexed leaves near `Ψ u₀`.
  have hloc : ∀ r : Fin I.card, ∃ Wr : Set (Fin N → ℝ), IsOpen Wr ∧ Wr ⊆ U (eI r).1 ∧
      Ψ u₀ ∈ Wr ∧ ∃ Fr : (Fin N → ℝ) → ℝ, ContDiffOn ℝ 1 Fr Wr ∧
        L (eI r).1 ∩ Wr = {y ∈ Wr | Fr y = 0} ∧
        ∀ y ∈ L (eI r).1 ∩ Wr, ∃ lam : ℝ, lam ≠ 0 ∧ HasFDerivAt Fr
          (lam • (∑ l : Fin N, a (eI r).1 y l •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) l)) y :=
    fun r ↦ (hL (eI r).1).2.2.2.1 (Ψ u₀) (hu₀L (eI r).1)
  choose Wr hWr_open _ hu₀Wr Fr hFr_cd hLWr hFr_deriv using hloc
  choose lam hlam_ne hFr_p using fun r : Fin I.card ↦
    hFr_deriv r (Ψ u₀) ⟨hu₀L (eI r).1, hu₀Wr r⟩
  let W₂ : Set (Fin m → ℝ) := (V ∩ W₁) ∩ ⋂ r : Fin I.card, Ψ ⁻¹' (Wr r)
  have hW₂_open : IsOpen W₂ := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hΨc := hΨ.continuousOn.continuousAt (hV.mem_nhds hx.1.1)
    exact Filter.inter_mem (Filter.inter_mem (hV.mem_nhds hx.1.1) (hW₁_open.mem_nhds hx.1.2))
      (Filter.iInter_mem.mpr fun r ↦ hΨc ((hWr_open r).mem_nhds (Set.mem_iInter.mp hx.2 r)))
  have hu₀W₂ : u₀ ∈ W₂ := ⟨⟨hu₀V, hu₀W₁⟩, Set.mem_iInter.mpr hu₀Wr⟩
  -- Step 3: Combined submersion `G(x) = (Fr(Ψ x), g(x), f(x))`.
  let G : (Fin m → ℝ) → Fin (I.card + (q + n)) → ℝ :=
    fun x ↦ Fin.append (fun r ↦ Fr r (Ψ x)) (Fin.append (g x) (f x))
  have hG_u₀ : G u₀ = Fin.append (0 : Fin I.card → ℝ) (Fin.append (0 : Fin q → ℝ) (f u₀)) := by
    ext idx
    refine Fin.addCases (fun r ↦ ?_) (fun idx' ↦ ?_) idx
    · simp only [G, Fin.append_left, Pi.zero_apply]
      exact (Set.ext_iff.mp (hLWr r) (Ψ u₀)).mp ⟨hu₀L (eI r).1, hu₀Wr r⟩ |>.2
    · refine Fin.addCases (fun s ↦ ?_) (fun i ↦ ?_) idx'
      · simp [G, Fin.append_right, Fin.append_left, hu₀g]
      · simp [G, Fin.append_right]
  have hG_cd : ContDiffAt ℝ 1 G u₀ := by
    rw [contDiffAt_pi]
    intro idx
    refine Fin.addCases (fun r ↦ ?_) (fun idx' ↦ ?_) idx
    · have h1 := (hFr_cd r).contDiffAt ((hWr_open r).mem_nhds (hu₀Wr r))
      have h2 := hΨ.contDiffAt (hV.mem_nhds hu₀V)
      exact (h1.comp u₀ h2).congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ by simp [G, Fin.append_left])
    · refine Fin.addCases (fun s ↦ ?_) (fun i ↦ ?_) idx'
      · exact ((contDiffOn_pi.mp hg s).contDiffAt (hV.mem_nhds hu₀V)).congr_of_eventuallyEq
          (Eventually.of_forall fun x ↦ by simp [G, Fin.append_right, Fin.append_left])
      · exact ((contDiffOn_pi.mp hf i).contDiffAt (hV.mem_nhds hu₀V)).congr_of_eventuallyEq
          (Eventually.of_forall fun x ↦ by simp [G, Fin.append_right])
  let rowP : Fin (I.card + (q + n)) → Fin m → ℝ :=
    Fin.append
      (fun r ↦ lam r • pullbackForm Ψ (a (eI r).1) u₀)
      (Fin.append
        (fun s ↦ fun t ↦ fderiv ℝ (fun x ↦ g x s) u₀ (Pi.single t 1))
        (fun i ↦ fun t ↦ fderiv ℝ (fun x ↦ f x i) u₀ (Pi.single t 1)))
  let G'_clm : (Fin m → ℝ) →L[ℝ] (Fin (I.card + (q + n)) → ℝ) :=
    ContinuousLinearMap.pi fun idx ↦ fmFormCLM (rowP idx)
  have hG_fd : HasFDerivAt G G'_clm u₀ := by
    rw [hasFDerivAt_pi]
    intro idx
    refine Fin.addCases (fun r ↦ ?_) (fun idx' ↦ ?_) idx
    · have hΨd : DifferentiableAt ℝ Ψ u₀ :=
        (hΨ.contDiffAt (hV.mem_nhds hu₀V)).differentiableAt one_ne_zero
      have hcomp := fm_hasFDerivAt_comp_rolle hΨd (hFr_p r)
      convert hcomp using 1
      · funext x; simp [Fin.append_left]
      · ext v
        simp only [smul_apply, smul_eq_mul,
          rowP, Fin.append_left, fmFormCLM_apply, Pi.smul_apply, pullbackForm_apply]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro t _; ring
    · refine Fin.addCases (fun s ↦ ?_) (fun i ↦ ?_) idx'
      · have hgs : DifferentiableAt ℝ (fun x ↦ g x s) u₀ :=
          ((contDiffOn_pi.mp hg s).contDiffAt (hV.mem_nhds hu₀V)).differentiableAt one_ne_zero
        convert hgs.hasFDerivAt using 1
        · funext x; simp [Fin.append_right, Fin.append_left]
        · ext v; simp only [rowP, Fin.append_right, Fin.append_left]
          exact (fm_fderiv_eq_formCLM v).symm
      · have hfi : DifferentiableAt ℝ (fun x ↦ f x i) u₀ :=
          ((contDiffOn_pi.mp hf i).contDiffAt (hV.mem_nhds hu₀V)).differentiableAt one_ne_zero
        convert hfi.hasFDerivAt using 1
        · funext x; simp [Fin.append_right]
        · ext v; simp only [rowP, Fin.append_right]
          exact (fm_fderiv_eq_formCLM v).symm
  have hrowP_li : LinearIndependent ℝ rowP := by
    rw [Fintype.linearIndependent_iff]
    intro coeff hcoeff
    let coeff' : Fin (I.card + (q + n)) → ℝ := Fin.append
      (fun r ↦ coeff (Fin.castAdd (q + n) r) * lam r)
      (fun idx' ↦ coeff (Fin.natAdd I.card idx'))
    have hsum : ∑ idx : Fin (I.card + (q + n)), coeff' idx • Fin.append
        (fun r : Fin I.card ↦ pullbackForm Ψ (a (eI r).1) u₀)
        (Fin.append
          (fun s : Fin q ↦ fun t ↦ fderiv ℝ (fun x ↦ g x s) u₀ (Pi.single t 1))
          (fun i : Fin n ↦ fun t ↦ fderiv ℝ (fun x ↦ f x i) u₀ (Pi.single t 1))) idx = 0 := by
      rw [← hcoeff]
      apply Finset.sum_congr rfl; intro idx _
      refine Fin.addCases (fun r ↦ ?_) (fun idx' ↦ ?_) idx
      · simp [coeff', rowP, smul_smul]
      · simp [coeff', rowP]
    have h0 := Fintype.linearIndependent_iff.mp hsub coeff' hsum
    intro idx
    refine Fin.addCases (fun r ↦ ?_) (fun idx' ↦ ?_) idx
    · have hr := h0 (Fin.castAdd (q + n) r)
      simp only [coeff', Fin.append_left] at hr
      exact (mul_eq_zero.mp hr).resolve_right (hlam_ne r)
    · simpa [coeff', Fin.append_right] using h0 (Fin.natAdd I.card idx')
  have hG_strict : HasStrictFDerivAt G G'_clm u₀ :=
    hG_cd.hasStrictFDerivAt hG_fd one_ne_zero
  have hsurj : G'_clm.range = ⊤ := fm_surjective_of_li hrowP_li
  have hmap_nhds : Filter.map G (𝓝 u₀) = 𝓝 (G u₀) := hG_strict.map_nhds_eq_of_surj hsurj
  have hmem_img : G '' W₂ ∈ 𝓝 (G u₀) := by
    rw [← hmap_nhds]
    exact Filter.image_mem_map (hW₂_open.mem_nhds hu₀W₂)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hmem_img
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  let v : Fin (I.card + (q + n)) → ℝ :=
    Fin.append (0 : Fin I.card → ℝ) (Fin.append (0 : Fin q → ℝ) y)
  have hv_ball : v ∈ Metric.ball (G u₀) δ := by
    rw [Metric.mem_ball, dist_pi_lt_iff hδ, hG_u₀]
    intro idx
    refine Fin.addCases (fun r ↦ ?_) (fun idx' ↦ ?_) idx
    · simpa [v] using hδ
    · refine Fin.addCases (fun s ↦ ?_) (fun i ↦ ?_) idx'
      · simpa [v] using hδ
      · have hyi : dist (y i) (f u₀ i) < δ := (dist_pi_lt_iff hδ).mp (Metric.mem_ball.mp hy) i
        simpa [v] using hyi
  obtain ⟨u, huW₂, hGu⟩ := hball hv_ball
  have huL_I : ∀ r : Fin I.card, Ψ u ∈ L (eI r).1 := fun r ↦ by
    have hFr0 : Fr r (Ψ u) = 0 := by
      have h := congrFun hGu (Fin.castAdd (q + n) r)
      simpa [G, v, Fin.append_left] using h
    have hmem : Ψ u ∈ {w ∈ Wr r | Fr r w = 0} := ⟨Set.mem_iInter.mp huW₂.2 r, hFr0⟩
    rw [← hLWr r] at hmem
    exact hmem.1
  have huL_all : ∀ j : Fin k, Ψ u ∈ L j :=
    (hcc_sub (hW₁_cc ⟨⟨huW₂.1.1, huL_I⟩, huW₂.1.2⟩)).2
  have hug0 : g u = 0 := funext fun s ↦ by
    have h := congrFun hGu (Fin.natAdd I.card (Fin.castAdd n s))
    simpa [G, v, Fin.append_right, Fin.append_left] using h
  have hfu : f u = y := funext fun i ↦ by
    have h := congrFun hGu (Fin.natAdd I.card (Fin.natAdd q i))
    simpa [G, v, Fin.append_right] using h
  exact ⟨u, ⟨huW₂.1.1, huL_all, hug0⟩, hfu⟩

/-! ### 2. Measure-Zero Critical Images on Level Sets and Critical Values of `ρ` -/

private lemma fm_chain_rule_grad {d' d : ℕ} {ι : (Fin d' → ℝ) → Fin d → ℝ}
    {φ : (Fin d → ℝ) → ℝ} {v : Fin d' → ℝ}
    (hι : DifferentiableAt ℝ ι v) (hφ : DifferentiableAt ℝ φ (ι v)) (t : Fin d') :
    fderiv ℝ (φ ∘ ι) v (Pi.single t 1) =
      ∑ s : Fin d, fderiv ℝ φ (ι v) (Pi.single s 1) * fderiv ℝ ι v (Pi.single t 1) s := by
  have hc := (hφ.hasFDerivAt.comp v hι.hasFDerivAt).fderiv
  have h1 : fderiv ℝ (φ ∘ ι) v (Pi.single t 1) =
      fderiv ℝ φ (ι v) (fderiv ℝ ι v (Pi.single t 1)) := by
    rw [hc]; rfl
  rw [h1]
  have hvec : fderiv ℝ ι v (Pi.single t 1) =
      ∑ s : Fin d, (fderiv ℝ ι v (Pi.single t 1) s) • Pi.single s (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hvec]
  rw [map_sum]
  apply Finset.sum_congr rfl; intro s _
  rw [map_smul, smul_eq_mul, mul_comm]

private lemma fm_chain_rule_pullbackForm {d' d N : ℕ} {ι : (Fin d' → ℝ) → Fin d → ℝ}
    {Ψ : (Fin d → ℝ) → Fin N → ℝ} {a : (Fin N → ℝ) → Fin N → ℝ} {v : Fin d' → ℝ}
    (hι : DifferentiableAt ℝ ι v) (hΨ : DifferentiableAt ℝ Ψ (ι v)) (t : Fin d') :
    pullbackForm (Ψ ∘ ι) a v t =
      ∑ s : Fin d, pullbackForm Ψ a (ι v) s * fderiv ℝ ι v (Pi.single t 1) s := by
  rw [pullbackForm_apply]
  have hc := (hΨ.hasFDerivAt.comp v hι.hasFDerivAt).fderiv
  have hvec : fderiv ℝ ι v (Pi.single t 1) =
      ∑ s : Fin d, (fderiv ℝ ι v (Pi.single t 1) s) • Pi.single s (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hstep : fderiv ℝ (Ψ ∘ ι) v (Pi.single t 1) =
      ∑ s : Fin d, (fderiv ℝ ι v (Pi.single t 1) s) • fderiv ℝ Ψ (ι v) (Pi.single s 1) := by
    conv_lhs => rw [hc, ContinuousLinearMap.comp_apply, hvec, map_sum]
    apply Finset.sum_congr rfl; intro s _; rw [map_smul]
  rw [hstep]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, pullbackForm_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro s _
  apply Finset.sum_congr rfl; intro l _; simp only [Function.comp_apply]; ring

/-- **Critical-Image Measure-Zero on a Level Subset**: if `E ⊆ V` is `D`-definable, `ρ` is
constant `c₀` on `E`, and at every `u ∈ E` there exist `β : ℝ` and `c ≠ 0` such that
`β • ∇ρ(u) + ∑ c_i ∇f_i(u)` lies in the span of the pullback Rolle 1-forms, then
`volume (f '' {u ∈ E | ∀ j, Ψ u ∈ L j}) = 0`. -/
theorem volume_image_sub_const_crit_eq_zero {D : OMinimalStructure} {d N n k : ℕ}
    {V E : Set (Fin d → ℝ)}
    {Ψ : (Fin d → ℝ) → Fin N → ℝ} {f : (Fin d → ℝ) → Fin n → ℝ} {ρ : (Fin d → ℝ) → ℝ}
    {U : Fin k → Set (Fin N → ℝ)} {a : Fin k → (Fin N → ℝ) → Fin N → ℝ}
    {L : Fin k → Set (Fin N → ℝ)} {c₀ : ℝ}
    (hV_open : IsOpen V) (hE_def : D.IsDefinable E) (hEV : E ⊆ V)
    (hΨ_def : D.IsDefinableMap V Ψ) (hΨ_cd : ContDiffOn ℝ 2 Ψ V)
    (hmaps : ∀ j, MapsTo Ψ V (U j))
    (hf_def : D.IsDefinableMap V f) (hf_cd : ContDiffOn ℝ 2 f V)
    (hρ_cd : ContDiffOn ℝ 2 ρ V)
    (hU_def : ∀ j, D.IsDefinable (U j)) (hU_open : ∀ j, IsOpen (U j))
    (ha_def : ∀ j, D.IsDefinableMap (U j) (a j)) (ha_cd : ∀ j, ContDiffOn ℝ 1 (a j) (U j))
    (ha_nz : ∀ j, ∀ y ∈ U j, a j y ≠ 0) (hL : ∀ j, IsRolleLeaf (U j) (a j) (L j))
    (hρ_const : ∀ u ∈ E, ρ u = c₀)
    (hcrit : ∀ u ∈ E, ∃ (β : ℝ) (c : Fin n → ℝ), c ≠ 0 ∧
      β • (fun t : Fin d ↦ fderiv ℝ ρ u (Pi.single t 1)) +
        (∑ i : Fin n, c i • (fun t : Fin d ↦ fderiv ℝ (fun x ↦ f x i) u (Pi.single t 1))) ∈
          Submodule.span ℝ (Set.range fun j : Fin k ↦ pullbackForm Ψ (a j) u)) :
    volume (f '' {u ∈ E | ∀ j : Fin k, Ψ u ∈ L j}) = 0 := by
  obtain ⟨𝒟, ⟨h𝒟_sm, _, h𝒟_univ⟩, h𝒟_compat⟩ :=
    D.exists_cellPartition_smooth (k := 2) (n := d) (by norm_num) {E}
      (fun A hA ↦ (Finset.mem_singleton.mp hA) ▸ hE_def)
  have hcov : f '' {u ∈ E | ∀ j : Fin k, Ψ u ∈ L j} ⊆
      ⋃ C ∈ (𝒟 : Set (Set (Fin d → ℝ))), f '' {u ∈ E ∩ C | ∀ j : Fin k, Ψ u ∈ L j} := by
    rintro _ ⟨u, ⟨huE, huL⟩, rfl⟩
    have huU : u ∈ ⋃ C ∈ 𝒟, C := by rw [h𝒟_univ]; trivial
    obtain ⟨C, hC𝒟, huC⟩ := Set.mem_iUnion₂.mp huU
    exact Set.mem_iUnion₂.mpr ⟨C, hC𝒟, u, ⟨⟨huE, huC⟩, huL⟩, rfl⟩
  refine measure_mono_null hcov
    ((measure_biUnion_null_iff 𝒟.countable_toSet).mpr fun C hC𝒟 ↦ ?_)
  obtain ⟨τ, hC_sm⟩ := h𝒟_sm C hC𝒟
  have hC_compat : C ⊆ E ∨ Disjoint C E := h𝒟_compat C hC𝒟 E (Finset.mem_singleton_self E)
  by_cases hCE : C ⊆ E
  · have hEC : E ∩ C = C := Set.inter_eq_right.mpr hCE
    rw [hEC]
    obtain ⟨hV'_open, ι, hι_def, hι_cd, hι_in, hι_inv⟩ := hC_sm.exists_param
    let V' : Set (Fin τ.dim → ℝ) := τ.openProj '' C
    have hV'_def : D.IsDefinable V' := hι_def.1
    have hι_E : ∀ v ∈ V', ι v ∈ E := fun v hv ↦ hCE (hι_in v hv).1
    have hι_V : ∀ v ∈ V', ι v ∈ V := fun v hv ↦ hEV (hι_E v hv)
    have hΨ'_def : D.IsDefinableMap V' (Ψ ∘ ι) :=
      ⟨hV'_def, fun i ↦ (hΨ_def.2 i).comp_map hι_def hι_V⟩
    have hf'_def : D.IsDefinableMap V' (f ∘ ι) :=
      ⟨hV'_def, fun i ↦ (hf_def.2 i).comp_map hι_def hι_V⟩
    have hΨ'_cd : ContDiffOn ℝ 2 (Ψ ∘ ι) V' := hΨ_cd.comp hι_cd hι_V
    have hf'_cd : ContDiffOn ℝ 2 (f ∘ ι) V' := hf_cd.comp hι_cd hι_V
    -- Because `ρ ∘ ι` is constant `c₀` on open `V'`, its derivative vanishes on `V'`.
    have hρ_deriv0 : ∀ v ∈ V', ∀ t : Fin τ.dim, fderiv ℝ (ρ ∘ ι) v (Pi.single t 1) = 0 := by
      intro v hv t
      have hev : (ρ ∘ ι) =ᶠ[𝓝 v] fun _ ↦ c₀ :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨V', hV'_open.mem_nhds hv,
          fun w hw ↦ hρ_const (ι w) (hι_E w hw)⟩
      rw [hev.fderiv_eq, fderiv_const_apply]
      rfl
    have hcrit' : ∀ v ∈ V', ∃ c : Fin n → ℝ, c ≠ 0 ∧
        (∑ i : Fin n, c i • (fun t : Fin τ.dim ↦
          fderiv ℝ (fun x ↦ (f ∘ ι) x i) v (Pi.single t 1))) ∈
        Submodule.span ℝ (Set.range fun j : Fin k ↦ pullbackForm (Ψ ∘ ι) (a j) v) := by
      intro v hv
      obtain ⟨β, c, hc, hmem⟩ := hcrit (ι v) (hι_E v hv)
      refine ⟨c, hc, ?_⟩
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem ⊢
      obtain ⟨α, hα⟩ := hmem
      refine ⟨α, funext fun t ↦ ?_⟩
      have hι_d : DifferentiableAt ℝ ι v :=
        (hι_cd.contDiffAt (hV'_open.mem_nhds hv)).differentiableAt (by norm_num)
      have hΨ_d : DifferentiableAt ℝ Ψ (ι v) :=
        (hΨ_cd.contDiffAt (hV_open.mem_nhds (hι_V v hv))).differentiableAt (by norm_num)
      have hρ_d : DifferentiableAt ℝ ρ (ι v) :=
        (hρ_cd.contDiffAt (hV_open.mem_nhds (hι_V v hv))).differentiableAt (by norm_num)
      have hf_d : ∀ i, DifferentiableAt ℝ (fun x ↦ f x i) (ι v) := fun i ↦
        ((contDiffOn_pi.mp hf_cd i).contDiffAt
          (hV_open.mem_nhds (hι_V v hv))).differentiableAt (by norm_num)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hlhs : ∑ j : Fin k, α j * pullbackForm (Ψ ∘ ι) (a j) v t =
          ∑ s : Fin d, (∑ j : Fin k, α j * pullbackForm Ψ (a j) (ι v) s) *
            fderiv ℝ ι v (Pi.single t 1) s := by
        simp_rw [fm_chain_rule_pullbackForm hι_d hΨ_d, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro s _
        apply Finset.sum_congr rfl; intro j _; ring
      have h0ρ : β * ∑ s : Fin d, fderiv ℝ ρ (ι v) (Pi.single s 1) *
          fderiv ℝ ι v (Pi.single t 1) s = 0 := by
        rw [← fm_chain_rule_grad hι_d hρ_d t, hρ_deriv0 v hv t, mul_zero]
      have hrhs : ∑ i : Fin n, c i * fderiv ℝ (fun x ↦ (f ∘ ι) x i) v (Pi.single t 1) =
          ∑ s : Fin d, (β * fderiv ℝ ρ (ι v) (Pi.single s 1) +
            ∑ i : Fin n, c i * fderiv ℝ (fun x ↦ f x i) (ι v) (Pi.single s 1)) *
            fderiv ℝ ι v (Pi.single t 1) s := by
        have hcf : ∀ i : Fin n, fderiv ℝ (fun x ↦ (f ∘ ι) x i) v (Pi.single t 1) =
            ∑ s : Fin d, fderiv ℝ (fun x ↦ f x i) (ι v) (Pi.single s 1) *
              fderiv ℝ ι v (Pi.single t 1) s :=
          fun i ↦ fm_chain_rule_grad hι_d (hf_d i) t
        have hsum_f : ∑ i : Fin n, c i * fderiv ℝ (fun x ↦ (f ∘ ι) x i) v (Pi.single t 1) =
            ∑ s : Fin d, (∑ i : Fin n, c i * fderiv ℝ (fun x ↦ f x i) (ι v) (Pi.single s 1)) *
              fderiv ℝ ι v (Pi.single t 1) s := by
          simp_rw [hcf, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro s _
          apply Finset.sum_congr rfl; intro i _; ring
        rw [hsum_f]
        have hsplit : ∑ s : Fin d, (β * fderiv ℝ ρ (ι v) (Pi.single s 1) +
            ∑ i : Fin n, c i * fderiv ℝ (fun x ↦ f x i) (ι v) (Pi.single s 1)) *
            fderiv ℝ ι v (Pi.single t 1) s =
            β * (∑ s : Fin d, fderiv ℝ ρ (ι v) (Pi.single s 1) * fderiv ℝ ι v (Pi.single t 1) s) +
            ∑ s : Fin d, (∑ i : Fin n, c i * fderiv ℝ (fun x ↦ f x i) (ι v) (Pi.single s 1)) *
              fderiv ℝ ι v (Pi.single t 1) s := by
          simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
        rw [hsplit, h0ρ, zero_add]
      rw [hlhs, hrhs]
      apply Finset.sum_congr rfl; intro s _
      have hs := congrFun hα s
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hs
      rw [hs]
    have hsub : f '' {u ∈ C | ∀ j : Fin k, Ψ u ∈ L j} ⊆
        (f ∘ ι) '' {v ∈ V' | ∀ j : Fin k, (Ψ ∘ ι) v ∈ L j} := by
      rintro _ ⟨u, ⟨huC, huL⟩, rfl⟩
      exact ⟨τ.openProj u, ⟨⟨u, huC, rfl⟩, by simpa [hι_inv u huC] using huL⟩,
        by simp [hι_inv u huC]⟩
    exact measure_mono_null hsub
      (volume_image_crit_eq_zero τ.dim hV'_def hV'_open hΨ'_def hΨ'_cd
        (fun j v hv ↦ hmaps j (hι_V v hv)) hf'_def hf'_cd
        hU_def hU_open ha_def ha_cd ha_nz hL hcrit')
  · have hdisj : Disjoint C E := hC_compat.resolve_left hCE
    have hemp : {u ∈ E ∩ C | ∀ j : Fin k, Ψ u ∈ L j} = ∅ := by
      ext u; simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨⟨h1, h2⟩, _⟩; exact Set.disjoint_left.mp hdisj h2 h1
    rw [hemp]; simp

/-- The set of critical values `ρ '' {u ∈ E | ∀ j, Ψ u ∈ L j}` (where `∇ρ` lies in the span of
the pullback Rolle 1-forms on `E`) has Lebesgue measure zero in `ℝ`. -/
theorem volume_crit_rho_values_eq_zero {D : OMinimalStructure} {d N k : ℕ}
    {V E : Set (Fin d → ℝ)}
    {Ψ : (Fin d → ℝ) → Fin N → ℝ} {ρ : (Fin d → ℝ) → ℝ}
    {U : Fin k → Set (Fin N → ℝ)} {a : Fin k → (Fin N → ℝ) → Fin N → ℝ}
    {L : Fin k → Set (Fin N → ℝ)}
    (hV_open : IsOpen V) (hE_def : D.IsDefinable E) (hEV : E ⊆ V)
    (hΨ_def : D.IsDefinableMap V Ψ) (hΨ_cd : ContDiffOn ℝ 2 Ψ V)
    (hmaps : ∀ j, MapsTo Ψ V (U j))
    (hρ_def : D.IsDefinableFun V ρ) (hρ_cd : ContDiffOn ℝ 2 ρ V)
    (hU_def : ∀ j, D.IsDefinable (U j)) (hU_open : ∀ j, IsOpen (U j))
    (ha_def : ∀ j, D.IsDefinableMap (U j) (a j)) (ha_cd : ∀ j, ContDiffOn ℝ 1 (a j) (U j))
    (ha_nz : ∀ j, ∀ y ∈ U j, a j y ≠ 0) (hL : ∀ j, IsRolleLeaf (U j) (a j) (L j))
    (hcrit : ∀ u ∈ E, (fun t : Fin d ↦ fderiv ℝ ρ u (Pi.single t 1)) ∈
      Submodule.span ℝ (Set.range fun j : Fin k ↦ pullbackForm Ψ (a j) u)) :
    volume (ρ '' {u ∈ E | ∀ j : Fin k, Ψ u ∈ L j}) = 0 := by
  let f1 : (Fin d → ℝ) → Fin 1 → ℝ := fun u _ ↦ ρ u
  have hf1_def : D.IsDefinableMap V f1 := ⟨hΨ_def.1, fun _ ↦ hρ_def⟩
  have hf1_cd : ContDiffOn ℝ 2 f1 V := contDiffOn_pi.mpr fun _ ↦ hρ_cd
  have hvol1 : volume (f1 '' {u ∈ E | ∀ j : Fin k, Ψ u ∈ L j}) = 0 :=
    volume_image_sub_const_crit_eq_zero (ρ := fun _ ↦ (0 : ℝ)) (c₀ := 0)
      hV_open hE_def hEV hΨ_def hΨ_cd hmaps hf1_def hf1_cd contDiffOn_const
      hU_def hU_open ha_def ha_cd ha_nz hL (fun _ _ ↦ rfl) fun u hu ↦
        ⟨0, fun _ ↦ 1, fun h0 ↦ one_ne_zero (congrFun h0 0), by simpa [f1] using hcrit u hu⟩
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmp : MeasurePreserving e.symm volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).symm e
  have hpre : e.symm ⁻¹' (f1 '' {u ∈ E | ∀ j : Fin k, Ψ u ∈ L j}) =
      ρ '' {u ∈ E | ∀ j : Fin k, Ψ u ∈ L j} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨u, hu, heq⟩
      exact ⟨u, hu, by simpa [f1, e] using congrFun heq 0⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, hu, funext fun i ↦ by fin_cases i; rfl⟩
  rw [← hpre, hmp.measure_preimage (NullMeasurableSet.of_null hvol1), hvol1]

/-! ### 3. Fiberwise Rank Stratification of `C²` Cells -/

/-- Canonical bijection `Fin I.card ≃ I` for a finset `I ⊆ Fin k`. -/
noncomputable def finsetEquivFin {k : ℕ} (I : Finset (Fin k)) : Fin I.card ≃ I :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm

/-- A `C²` cell in `ℝ^{p + N}` stratified so that a fixed subset `I` of pullback 1-forms forms a
fiberwise basis spanning all `k` pullback 1-forms, equipped with a proper `C²` exhaustion. -/
structure RankStratifiedCell (D : OMinimalStructure) {p N k : ℕ}
    (S : Set (Fin (p + N) → ℝ))
    (U : Fin k → Set (Fin N → ℝ)) (a : Fin k → (Fin N → ℝ) → Fin N → ℝ) where
  /-- Cell type of the stratified cell in `ℝ^{p + N}`. -/
  τ : OMinimalStructure.CellType (p + N)
  /-- Underlying `C²` cell `C ⊆ S`. -/
  C : Set (Fin (p + N) → ℝ)
  hC : D.IsSmoothCell 2 τ C
  hC_sub : C ⊆ S
  /-- Index subset of 1-forms whose pullbacks form a fiberwise basis on `C`. -/
  I : Finset (Fin k)
  /-- Parameterized open base domain of the fiberwise cell charts. -/
  Vfam : Set (Fin (p + (τ.rightSuffix (p := p) (n := N)).dim) → ℝ)
  /-- Fiberwise `C²` chart inverse mapping `Vfam` onto the fibers of `C`. -/
  Ψ : (Fin (p + (τ.rightSuffix (p := p) (n := N)).dim) → ℝ) → Fin N → ℝ
  /-- Fiberwise `C²` proper exhaustion function on `Vfam`. -/
  ρ : (Fin (p + (τ.rightSuffix (p := p) (n := N)).dim) → ℝ) → ℝ
  hVfam_def : D.IsDefinable Vfam
  hΨ_def : D.IsDefinableMap Vfam Ψ
  hρ_def : D.IsDefinableFun Vfam ρ
  hVfam_eq : ∀ w : Fin p → ℝ, {u | Fin.append w u ∈ Vfam} =
    (τ.rightSuffix (p := p) (n := N)).openProj '' {y : Fin N → ℝ | Fin.append w y ∈ C}
  hVfam_open : ∀ w : Fin p → ℝ, IsOpen {u | Fin.append w u ∈ Vfam}
  hΨ_cd : ∀ w : Fin p → ℝ, ContDiffOn ℝ 2 (fun u ↦ Ψ (Fin.append w u))
    {u | Fin.append w u ∈ Vfam}
  hΨ_in : ∀ w : Fin p → ℝ, ∀ u, Fin.append w u ∈ Vfam →
    Fin.append w (Ψ (Fin.append w u)) ∈ C ∧
    (τ.rightSuffix (p := p) (n := N)).openProj (Ψ (Fin.append w u)) = u
  hΨ_inv : ∀ w : Fin p → ℝ, ∀ y : Fin N → ℝ, Fin.append w y ∈ C →
    Ψ (Fin.append w ((τ.rightSuffix (p := p) (n := N)).openProj y)) = y
  hρ_cd : ∀ w : Fin p → ℝ, ContDiffOn ℝ 2 (fun u ↦ ρ (Fin.append w u))
    {u | Fin.append w u ∈ Vfam}
  hρ_proper : ∀ w : Fin p → ℝ,
    ∀ (v : Fin (τ.rightSuffix (p := p) (n := N)).dim → ℝ) (M : ℝ),
      IsCompact {u | Fin.append w u ∈ Vfam ∧ ρ (Fin.append w u) + ∑ i, v i * u i ≤ M}
  hI_li : ∀ w : Fin p → ℝ, ∀ u, Fin.append w u ∈ Vfam →
    LinearIndependent ℝ (fun r : I ↦ pullbackForm (fun v ↦ Ψ (Fin.append w v)) (a r.1) u)
  hI_span : ∀ w : Fin p → ℝ, ∀ u, Fin.append w u ∈ Vfam → ∀ j : Fin k,
    pullbackForm (fun v ↦ Ψ (Fin.append w v)) (a j) u ∈
      Submodule.span ℝ (Set.range fun r : I ↦ pullbackForm (fun v ↦ Ψ (Fin.append w v)) (a r.1) u)

private lemma exists_max_li_subset {m k : ℕ} (b : Fin k → Fin m → ℝ) :
    ∃ I : Finset (Fin k),
      LinearIndependent ℝ (fun r : I ↦ b r.1) ∧
      ∀ j : Fin k, b j ∈ Submodule.span ℝ (Set.range fun r : I ↦ b r.1) := by
  classical
  let good : Finset (Finset (Fin k)) :=
    Finset.univ.filter fun I ↦ LinearIndependent ℝ (fun r : I ↦ b r.1)
  have hgood_ne : good.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, linearIndependent_empty_type⟩⟩
  obtain ⟨I, hI_mem, hI_max⟩ := Finset.exists_max_image good Finset.card hgood_ne
  have hI_li : LinearIndependent ℝ (fun r : I ↦ b r.1) := (Finset.mem_filter.mp hI_mem).2
  refine ⟨I, hI_li, fun j ↦ ?_⟩
  by_cases hjI : j ∈ I
  · exact Submodule.subset_span ⟨⟨j, hjI⟩, rfl⟩
  · by_contra hnot
    have hins_li : LinearIndependent ℝ (fun r : ↥(insert j I) ↦ b r.1) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hsum : c ⟨j, Finset.mem_insert_self j I⟩ • b j +
          ∑ r : I, c ⟨r.1, Finset.mem_insert_of_mem r.2⟩ • b r.1 = 0 := by
        have hcard := Finset.sum_insert (s := I) (a := j) hjI
          (f := fun x ↦ if hx : x ∈ insert j I then c ⟨x, hx⟩ • b x else 0)
        have hlhs : ∑ r : ↥(insert j I), c r • b r.1 =
            ∑ x ∈ insert j I, if hx : x ∈ insert j I then c ⟨x, hx⟩ • b x else 0 := by
          rw [← Finset.sum_attach (insert j I)]
          exact Finset.sum_congr rfl fun r _ ↦ by simp [r.2]
        have hrhs : ∑ r : I, c ⟨r.1, Finset.mem_insert_of_mem r.2⟩ • b r.1 =
            ∑ x ∈ I, if hx : x ∈ insert j I then c ⟨x, hx⟩ • b x else 0 := by
          rw [← Finset.sum_attach I]
          exact Finset.sum_congr rfl fun r _ ↦ by simp [Finset.mem_insert_of_mem r.2]
        rw [hlhs, hcard, ← hrhs] at hc
        simpa using hc
      have hcj0 : c ⟨j, Finset.mem_insert_self j I⟩ = 0 := by
        by_contra hne
        apply hnot
        have h1 : c ⟨j, Finset.mem_insert_self j I⟩ • b j =
            -(∑ r : I, c ⟨r.1, Finset.mem_insert_of_mem r.2⟩ • b r.1) :=
          eq_neg_of_add_eq_zero_left hsum
        have h2 := congrArg ((c ⟨j, Finset.mem_insert_self j I⟩)⁻¹ • ·) h1
        rw [inv_smul_smul₀ hne] at h2
        rw [h2]
        exact Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.sum_mem _ fun r _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)))
      rw [hcj0, zero_smul, zero_add] at hsum
      have hrest := Fintype.linearIndependent_iff.mp hI_li _ hsum
      intro ⟨x, hx⟩
      rcases Finset.mem_insert.mp hx with rfl | hxI
      · exact hcj0
      · exact hrest ⟨x, hxI⟩
    have hle := hI_max (insert j I) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hins_li⟩)
    rw [Finset.card_insert_of_notMem hjI] at hle
    omega

private lemma fderiv_left_inv_injective {m' m : ℕ} {V' : Set (Fin m' → ℝ)}
    {h : (Fin m' → ℝ) → Fin m → ℝ} {g : (Fin m → ℝ) → Fin m' → ℝ} {v₀ : Fin m' → ℝ}
    (hV' : IsOpen V') (hv₀ : v₀ ∈ V')
    (hh_d : DifferentiableAt ℝ h v₀) (hg_d : DifferentiableAt ℝ g (h v₀))
    (hgh : ∀ v ∈ V', g (h v) = v) :
    Function.Injective (fderiv ℝ h v₀) := by
  have hev : (g ∘ h) =ᶠ[𝓝 v₀] id :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨V', hV'.mem_nhds hv₀, hgh⟩
  have hcomp : (fderiv ℝ g (h v₀)).comp (fderiv ℝ h v₀) =
      ContinuousLinearMap.id ℝ (Fin m' → ℝ) := by
    rw [← (hg_d.hasFDerivAt.comp v₀ hh_d.hasFDerivAt).fderiv, hev.fderiv_eq, fderiv_id]
  intro x y hxy
  have h1 := congrArg (fderiv ℝ g (h v₀)) hxy
  have h2 : (fderiv ℝ g (h v₀)) (fderiv ℝ h v₀ x) = x := by
    simpa [ContinuousLinearMap.comp_apply] using congrArg (fun L ↦ L x) hcomp
  have h3 : (fderiv ℝ g (h v₀)) (fderiv ℝ h v₀ y) = y := by
    simpa [ContinuousLinearMap.comp_apply] using congrArg (fun L ↦ L y) hcomp
  exact h2.symm.trans (h1.trans h3)

private lemma dim_le_of_left_inv_deriv {m' m : ℕ} {f : (Fin m' → ℝ) →L[ℝ] (Fin m → ℝ)}
    (hinj : Function.Injective f) : m' ≤ m := by
  have hle := LinearMap.finrank_le_finrank_of_injective (f := f.toLinearMap) hinj
  simpa [Module.finrank_fin_fun] using hle

private lemma surjective_of_injective_fin_eq {m' m : ℕ} (heq : m' = m)
    {f : (Fin m' → ℝ) →L[ℝ] (Fin m → ℝ)} (hinj : Function.Injective f) :
    Function.Surjective f := by
  subst heq
  exact LinearMap.injective_iff_surjective.mp hinj

private lemma contDiffOn_openProj {n : ℕ} (τ : OMinimalStructure.CellType n) (s : Set (Fin n → ℝ)) :
    ContDiffOn ℝ 2 τ.openProj s := by
  refine contDiffOn_pi.mpr fun i ↦ ?_
  exact (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) (τ.coordIdx i)).contDiffOn

private lemma exists_rank_stratified_cells_aux {D : OMinimalStructure} {p N k : ℕ}
    {S : Set (Fin (p + N) → ℝ)}
    {U : Fin k → Set (Fin N → ℝ)} {a : Fin k → (Fin N → ℝ) → Fin N → ℝ}
    (hmapsS : ∀ z ∈ S, ∀ j : Fin k, OMinimalStructure.splitRight (p := p) (n := N) z ∈ U j)
    (ha_def : ∀ j, D.IsDefinableMap (U j) (a j)) :
    ∀ (M_dim : ℕ) {τ : OMinimalStructure.CellType (p + N)} {C : Set (Fin (p + N) → ℝ)},
      D.IsSmoothCell 2 τ C → C ⊆ S → (τ.rightSuffix (p := p) (n := N)).dim ≤ M_dim →
      ∃ cells : List (RankStratifiedCell D S U a), C ⊆ ⋃ c ∈ cells, c.C := by
  intro M_dim
  induction M_dim using Nat.strong_induction_on with
  | ind M_dim ih =>
    intro τ C hC hCS hdim
    let m := (τ.rightSuffix (p := p) (n := N)).dim
    obtain ⟨Vfam, Ψ, ρ, hVfam_def, hΨ_def, hρ_def, hVfam_eq, hVfam_open, hΨ_cd,
      hΨ_in, hΨ_inv, hρ_cd, hρ_proper⟩ := hC.exists_fiber_param_and_proper
    have hΨ_maps : ∀ z ∈ Vfam, ∀ j : Fin k, Ψ z ∈ U j := by
      intro z hz j
      have hz' : Fin.append (OMinimalStructure.splitLeft (p := p) (n := m) z)
          (OMinimalStructure.splitRight (p := p) (n := m) z) ∈ Vfam := by
        simpa [OMinimalStructure.append_splitLeft_splitRight] using hz
      have hCmem := (hΨ_in _ _ hz').1
      have hUmem := hmapsS _ (hCS hCmem) j
      simpa [OMinimalStructure.splitRight_append,
        OMinimalStructure.append_splitLeft_splitRight] using hUmem
    -- Fiberwise pullback 1-forms on `Vfam`.
    let b : Fin k → (Fin (p + m) → ℝ) → Fin m → ℝ := fun j z ↦
      pullbackForm (fun u ↦ Ψ (Fin.append (OMinimalStructure.splitLeft (p := p) (n := m) z) u))
        (a j) (OMinimalStructure.splitRight (p := p) (n := m) z)
    have hb_def : ∀ j t, D.IsDefinableFun Vfam (fun z ↦ b j z t) := fun j t ↦
      isDefinableFun_pullbackForm hVfam_open hΨ_def hΨ_cd (ha_def j)
        (fun z hz ↦ hΨ_maps z hz j) t
    -- Define the `D`-definable rank-`I` locus `V_I ⊆ Vfam` and pull it back to `S_I ⊆ C`.
    let V_I : Finset (Fin k) → Set (Fin (p + m) → ℝ) := fun I ↦
      let eI : Fin I.card ≃ I := finsetEquivFin I
      {z ∈ Vfam | gramDet (fun r : Fin I.card ↦ b (eI r).1 z) ≠ 0 ∧
        ∀ j : Fin k, gramDet (Fin.snoc (fun r : Fin I.card ↦ b (eI r).1 z) (b j z)) = 0}
    have hV_I_def : ∀ I : Finset (Fin k), D.IsDefinable (V_I I) := by
      intro I
      let eI : Fin I.card ≃ I := finsetEquivFin I
      have h1 : D.IsDefinable {z ∈ Vfam | gramDet (fun r : Fin I.card ↦ b (eI r).1 z) ≠ 0} := by
        have hg := isDefinableFun_gramDet hVfam_def (fun r t ↦ hb_def (eI r).1 t)
        have heq := OMinimalStructure.IsDefinable.eq_fun hg
          (OMinimalStructure.IsDefinableFun.const hVfam_def 0)
        exact (hVfam_def.sdiff heq).of_eq (by ext z; simp)
      have h2 : D.IsDefinable {z ∈ Vfam | ∀ j : Fin k,
          gramDet (Fin.snoc (fun r : Fin I.card ↦ b (eI r).1 z) (b j z)) = 0} := by
        have hi : ∀ j : Fin k, D.IsDefinable {z ∈ Vfam |
            gramDet (Fin.snoc (fun r : Fin I.card ↦ b (eI r).1 z) (b j z)) = 0} := fun j ↦ by
          have hg := isDefinableFun_gramDet hVfam_def
            (v := Fin.snoc (α := fun _ ↦ (Fin (p + m) → ℝ) → Fin m → ℝ)
              (fun r : Fin I.card ↦ b (eI r).1) (b j))
            (fun idx t ↦ Fin.lastCases (by simpa using hb_def j t)
              (fun r ↦ by simpa using hb_def (eI r).1 t) idx)
          exact (OMinimalStructure.IsDefinable.eq_fun hg
            (OMinimalStructure.IsDefinableFun.const hVfam_def 0)).of_eq (by
              ext z
              simp only [Set.mem_ofPred_eq, and_congr_right_iff]
              intro _
              have hfun : (fun a ↦ Fin.snoc (α := fun _ ↦ (Fin (p + m) → ℝ) → Fin m → ℝ)
                  (fun r : Fin I.card ↦ b (eI r).1) (b j) a z) =
                  Fin.snoc (fun r : Fin I.card ↦ b (eI r).1 z) (b j z) := by
                funext idx; refine Fin.lastCases (by simp) (fun r ↦ by simp) idx
              rw [hfun])
        exact (hVfam_def.inter (OMinimalStructure.IsDefinable.iInter_fin hi)).of_eq (by
          ext z; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
          exact ⟨fun ⟨h, hall⟩ ↦ ⟨h, fun j ↦ (hall j).2⟩, fun ⟨h, hall⟩ ↦ ⟨h, fun j ↦ ⟨h, hall j⟩⟩⟩)
      exact (h1.inter h2).of_eq (by
        ext z; dsimp only [V_I, eI]; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun ⟨⟨h1, h2⟩, _, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h1, h3⟩⟩)
    have hVfam_cov : Vfam ⊆ ⋃ I : Finset (Fin k), V_I I := by
      intro z hz
      obtain ⟨I, hI_li, hI_span⟩ := exists_max_li_subset (fun j ↦ b j z)
      refine Set.mem_iUnion.mpr ⟨I, hz, ?_, ?_⟩
      · let eI : Fin I.card ≃ I := finsetEquivFin I
        exact (linearIndependent_iff_gramDet_ne_zero _).mp (hI_li.comp eI eI.injective)
      · intro j
        let eI : Fin I.card ≃ I := finsetEquivFin I
        have hli : LinearIndependent ℝ (fun r : Fin I.card ↦ b (eI r).1 z) :=
          hI_li.comp eI eI.injective
        rw [← mem_span_iff_gramDet_snoc_eq_zero hli]
        have hrg : Set.range (fun r : I ↦ b r.1 z) =
            Set.range (fun r : Fin I.card ↦ b (eI r).1 z) := by
          ext v; simp only [Set.mem_range]
          exact ⟨fun ⟨r, hr⟩ ↦ ⟨eI.symm r, by simpa using hr⟩, fun ⟨r, hr⟩ ↦ ⟨eI r, hr⟩⟩
        rw [← hrg]
        exact hI_span j
    -- Pull `V_I` back to `C` via `q(z) = (splitLeft z, τ.rightSuffix.openProj (splitRight z))`.
    let qMap : (Fin (p + N) → ℝ) → Fin (p + m) → ℝ := fun z ↦
      Fin.append (OMinimalStructure.splitLeft (p := p) (n := N) z)
        ((τ.rightSuffix (p := p) (n := N)).openProj
          (OMinimalStructure.splitRight (p := p) (n := N) z))
    have hqMap_def : D.IsDefinableMap C qMap := by
      refine ⟨hC.isDefinable, fun idx ↦ Fin.addCases (fun a ↦ ?_) (fun t ↦ ?_) idx⟩
      · exact (OMinimalStructure.IsDefinableFun.proj hC.isDefinable (Fin.castAdd N a)).congr
          fun z _ ↦ by simp only [qMap, Fin.append_left]; rfl
      · let i0 := (τ.rightSuffix (p := p) (n := N)).coordIdx t
        exact (OMinimalStructure.IsDefinableFun.proj hC.isDefinable (Fin.natAdd p i0)).congr
          fun z _ ↦ by simp only [qMap, Fin.append_right]; rfl
    let S_I : Finset (Fin k) → Set (Fin (p + N) → ℝ) := fun I ↦ {z ∈ C | qMap z ∈ V_I I}
    have hS_I_def : ∀ I : Finset (Fin k), D.IsDefinable (S_I I) := fun I ↦
      OMinimalStructure.IsDefinable.preimage_map hqMap_def (hV_I_def I)
    have hC_cov : C ⊆ ⋃ I : Finset (Fin k), S_I I := by
      intro z hz
      have hqz : qMap z ∈ Vfam := by
        have hmem : (τ.rightSuffix (p := p) (n := N)).openProj
            (OMinimalStructure.splitRight (p := p) (n := N) z) ∈
            {u | Fin.append (OMinimalStructure.splitLeft (p := p) (n := N) z) u ∈ Vfam} := by
          rw [hVfam_eq]
          exact ⟨OMinimalStructure.splitRight (p := p) (n := N) z, by
            simpa [OMinimalStructure.append_splitLeft_splitRight] using hz, rfl⟩
        exact hmem
      obtain ⟨I, hI⟩ := Set.mem_iUnion.mp (hVfam_cov hqz)
      exact Set.mem_iUnion.mpr ⟨I, hz, hI⟩
    -- For each `I`, refine `S_I I` into `C²` cells and handle `m' = m` vs `m' < m`.
    have hperI : ∀ I : Finset (Fin k),
        ∃ cellsI : List (RankStratifiedCell D S U a), S_I I ⊆ ⋃ c ∈ cellsI, c.C := by
      intro I
      obtain ⟨𝒟, ⟨h𝒟_sm, _, h𝒟_univ⟩, h𝒟_compat⟩ :=
        D.exists_cellPartition_smooth (k := 2) (n := p + N) (by norm_num) {S_I I}
          (fun A hA ↦ (Finset.mem_singleton.mp hA) ▸ hS_I_def I)
      have hperCell : ∀ C' ∈ 𝒟,
          ∃ cellsC : List (RankStratifiedCell D S U a), S_I I ∩ C' ⊆ ⋃ c ∈ cellsC, c.C := by
        intro C' hC'𝒟
        obtain ⟨τ', hC'_sm⟩ := h𝒟_sm C' hC'𝒟
        have hcompat := h𝒟_compat C' hC'𝒟 (S_I I) (Finset.mem_singleton_self _)
        by_cases hC'S : C' ⊆ S_I I
        · have hC'C : C' ⊆ C := fun z hz ↦ (hC'S hz).1
          let m' := (τ'.rightSuffix (p := p) (n := N)).dim
          obtain ⟨Vfam', Ψ', ρ', hVfam'_def, hΨ'_def, hρ'_def, hVfam'_eq, hVfam'_open,
            hΨ'_cd, hΨ'_in, hΨ'_inv, hρ'_cd, hρ'_proper⟩ := hC'_sm.exists_fiber_param_and_proper
          -- Prove `m' ≤ m` via a witness point `z₀ ∈ C'` and `g ∘ h = id`.
          have hm'_le : m' ≤ m := by
            obtain ⟨z₀, hz₀⟩ := hC'_sm.nonempty
            let w₀ := OMinimalStructure.splitLeft (p := p) (n := N) z₀
            let y₀ := OMinimalStructure.splitRight (p := p) (n := N) z₀
            let V'_w : Set (Fin m' → ℝ) := {v | Fin.append w₀ v ∈ Vfam'}
            let V_w : Set (Fin m → ℝ) := {u | Fin.append w₀ u ∈ Vfam}
            let hmap : (Fin m' → ℝ) → Fin m → ℝ :=
              fun v ↦ (τ.rightSuffix (p := p) (n := N)).openProj (Ψ' (Fin.append w₀ v))
            let gmap : (Fin m → ℝ) → Fin m' → ℝ :=
              fun u ↦ (τ'.rightSuffix (p := p) (n := N)).openProj (Ψ (Fin.append w₀ u))
            let v₀ := (τ'.rightSuffix (p := p) (n := N)).openProj y₀
            have hv₀ : v₀ ∈ V'_w := by
              change v₀ ∈ {v | Fin.append w₀ v ∈ Vfam'}
              rw [hVfam'_eq]
              exact ⟨y₀, by simpa [w₀, y₀, OMinimalStructure.append_splitLeft_splitRight] using hz₀,
                rfl⟩
            have hhV : ∀ v ∈ V'_w, hmap v ∈ V_w := fun v hv ↦ by
              change hmap v ∈ {u | Fin.append w₀ u ∈ Vfam}
              rw [hVfam_eq]
              exact ⟨Ψ' (Fin.append w₀ v), hC'C (hΨ'_in w₀ v hv).1, rfl⟩
            have hgh : ∀ v ∈ V'_w, gmap (hmap v) = v := fun v hv ↦ by
              have h1 : Ψ (Fin.append w₀ (hmap v)) = Ψ' (Fin.append w₀ v) :=
                hΨ_inv w₀ (Ψ' (Fin.append w₀ v)) (hC'C (hΨ'_in w₀ v hv).1)
              simp only [gmap, h1, (hΨ'_in w₀ v hv).2]
            have hh_cd : ContDiffOn ℝ 2 hmap V'_w :=
              (contDiffOn_openProj _ Set.univ).comp (hΨ'_cd w₀) (fun _ _ ↦ trivial)
            have hg_cd : ContDiffOn ℝ 2 gmap V_w :=
              (contDiffOn_openProj _ Set.univ).comp (hΨ_cd w₀) (fun _ _ ↦ trivial)
            have hh_d : DifferentiableAt ℝ hmap v₀ :=
              (hh_cd.contDiffAt ((hVfam'_open w₀).mem_nhds hv₀)).differentiableAt (by norm_num)
            have hg_d : DifferentiableAt ℝ gmap (hmap v₀) :=
              (hg_cd.contDiffAt ((hVfam_open w₀).mem_nhds (hhV v₀ hv₀))).differentiableAt
                (by norm_num)
            exact dim_le_of_left_inv_deriv
              (fderiv_left_inv_injective (hVfam'_open w₀) hv₀ hh_d hg_d hgh)
          rcases lt_or_eq_of_le hm'_le with hm'_lt | hm'_eq
          · -- Strict drop in fiber dimension: apply induction hypothesis to `C'`.
            obtain ⟨cellsC, hcovC⟩ := ih m' (lt_of_lt_of_le hm'_lt hdim)
              hC'_sm (fun z hz ↦ hCS (hC'C hz)) (le_refl m')
            exact ⟨cellsC, fun z hz ↦ hcovC hz.2⟩
          · -- Same fiber dimension `m' = m`: `dh` is invertible, so rank `I` transfers!
            have hI_li' : ∀ w : Fin p → ℝ, ∀ v, Fin.append w v ∈ Vfam' →
                LinearIndependent ℝ
                  (fun r : I ↦ pullbackForm (fun x ↦ Ψ' (Fin.append w x)) (a r.1) v) := by
              intro w v hv
              let V'_w : Set (Fin m' → ℝ) := {x | Fin.append w x ∈ Vfam'}
              let V_w : Set (Fin m → ℝ) := {u | Fin.append w u ∈ Vfam}
              let hmap : (Fin m' → ℝ) → Fin m → ℝ :=
                fun x ↦ (τ.rightSuffix (p := p) (n := N)).openProj (Ψ' (Fin.append w x))
              let gmap : (Fin m → ℝ) → Fin m' → ℝ :=
                fun u ↦ (τ'.rightSuffix (p := p) (n := N)).openProj (Ψ (Fin.append w u))
              have hhV : ∀ x ∈ V'_w, hmap x ∈ V_w := fun x hx ↦ by
                change hmap x ∈ {u | Fin.append w u ∈ Vfam}
                rw [hVfam_eq]
                exact ⟨Ψ' (Fin.append w x), hC'C (hΨ'_in w x hx).1, rfl⟩
              have hgh : ∀ x ∈ V'_w, gmap (hmap x) = x := fun x hx ↦ by
                have h1 : Ψ (Fin.append w (hmap x)) = Ψ' (Fin.append w x) :=
                  hΨ_inv w (Ψ' (Fin.append w x)) (hC'C (hΨ'_in w x hx).1)
                dsimp only [gmap]
                rw [h1, (hΨ'_in w x hx).2]
              have hΨ_eq : ∀ x ∈ V'_w, Ψ' (Fin.append w x) = Ψ (Fin.append w (hmap x)) :=
                fun x hx ↦ (hΨ_inv w (Ψ' (Fin.append w x)) (hC'C (hΨ'_in w x hx).1)).symm
              have hh_cd : ContDiffOn ℝ 2 hmap V'_w :=
                (contDiffOn_openProj _ Set.univ).comp (hΨ'_cd w) (fun _ _ ↦ trivial)
              have hg_cd : ContDiffOn ℝ 2 gmap V_w :=
                (contDiffOn_openProj _ Set.univ).comp (hΨ_cd w) (fun _ _ ↦ trivial)
              have hh_d : DifferentiableAt ℝ hmap v :=
                (hh_cd.contDiffAt ((hVfam'_open w).mem_nhds hv)).differentiableAt (by norm_num)
              have hg_d : DifferentiableAt ℝ gmap (hmap v) :=
                (hg_cd.contDiffAt ((hVfam_open w).mem_nhds (hhV v hv))).differentiableAt
                  (by norm_num)
              have hΨ_d : DifferentiableAt ℝ (fun u ↦ Ψ (Fin.append w u)) (hmap v) :=
                ((hΨ_cd w).contDiffAt ((hVfam_open w).mem_nhds (hhV v hv))).differentiableAt
                  (by norm_num)
              have hsurj : Function.Surjective (fderiv ℝ hmap v) :=
                surjective_of_injective_fin_eq hm'_eq
                  (fderiv_left_inv_injective (hVfam'_open w) hv hh_d hg_d hgh)
              have hpb_eq : ∀ j : Fin k, ∀ t : Fin m',
                  pullbackForm (fun x ↦ Ψ' (Fin.append w x)) (a j) v t =
                  ∑ s : Fin m, pullbackForm (fun u ↦ Ψ (Fin.append w u)) (a j) (hmap v) s *
                    fderiv ℝ hmap v (Pi.single t 1) s := fun j t ↦ by
                have hev : (fun x ↦ Ψ' (Fin.append w x)) =ᶠ[𝓝 v]
                    ((fun u ↦ Ψ (Fin.append w u)) ∘ hmap) :=
                  Filter.eventuallyEq_iff_exists_mem.mpr ⟨V'_w, (hVfam'_open w).mem_nhds hv, hΨ_eq⟩
                have hfeq : pullbackForm (fun x ↦ Ψ' (Fin.append w x)) (a j) v t =
                    pullbackForm ((fun u ↦ Ψ (Fin.append w u)) ∘ hmap) (a j) v t := by
                  simp only [pullbackForm_apply, hev.fderiv_eq, hΨ_eq v hv, Function.comp_apply]
                rw [hfeq]
                exact fm_chain_rule_pullbackForm hh_d hΨ_d t
              have hmemV_I : Fin.append w (hmap v) ∈ V_I I := by
                have h1 := (hC'S (hΨ'_in w v hv).1).2
                simpa [qMap, hmap, OMinimalStructure.splitLeft_append,
                  OMinimalStructure.splitRight_append] using h1
              let eI : Fin I.card ≃ I := finsetEquivFin I
              have hli_u : LinearIndependent ℝ
                  (fun r : I ↦ pullbackForm (fun u ↦ Ψ (Fin.append w u)) (a r.1) (hmap v)) := by
                have hli0 := (linearIndependent_iff_gramDet_ne_zero _).mpr hmemV_I.2.1
                have hli1 := hli0.comp eI.symm eI.symm.injective
                convert hli1 using 1
                funext r
                simp only [Function.comp_apply, eI, Equiv.apply_symm_apply, b,
                  OMinimalStructure.splitLeft_append, OMinimalStructure.splitRight_append]
                rfl
              rw [Fintype.linearIndependent_iff]
              intro coeff hcoeff
              have hzero_u : ∑ r : I, coeff r •
                  pullbackForm (fun u ↦ Ψ (Fin.append w u)) (a r.1) (hmap v) = 0 := by
                funext s₀
                obtain ⟨η, hη⟩ := hsurj (Pi.single s₀ 1)
                have hη_exp : fderiv ℝ hmap v η =
                    ∑ t : Fin m', η t • fderiv ℝ hmap v (Pi.single t 1) := by
                  have h1 : η = ∑ t : Fin m', η t • Pi.single t (1 : ℝ) := by
                    ext j; simp [Finset.sum_apply, Pi.single_apply]
                  conv_lhs => rw [h1]
                  rw [map_sum]
                  exact Finset.sum_congr rfl fun t _ ↦ map_smul _ _ _
                have hdot : ∑ s : Fin m, (∑ r : I, coeff r *
                    pullbackForm (fun u ↦ Ψ (Fin.append w u)) (a r.1) (hmap v) s) *
                    (fderiv ℝ hmap v η) s = 0 := by
                  rw [hη_exp]
                  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
                  rw [Finset.sum_comm]
                  refine Finset.sum_eq_zero fun t _ ↦ ?_
                  have ht := congrFun hcoeff t
                  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ht
                  have hrew : ∑ s : Fin m, (∑ r : I, coeff r *
                      pullbackForm (fun u ↦ Ψ (Fin.append w u)) (a r.1) (hmap v) s) *
                      (η t * fderiv ℝ hmap v (Pi.single t 1) s) =
                      η t * ∑ r : I, coeff r *
                        pullbackForm (fun x ↦ Ψ' (Fin.append w x)) (a r.1) v t := by
                    simp_rw [hpb_eq, Finset.mul_sum, Finset.sum_mul]
                    rw [Finset.sum_comm]
                    apply Finset.sum_congr rfl; intro r _
                    apply Finset.sum_congr rfl; intro s _; ring
                  rw [hrew, ht, mul_zero]
                rw [hη] at hdot
                simpa [Pi.single_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hdot
              exact Fintype.linearIndependent_iff.mp hli_u coeff hzero_u
            have hI_span' : ∀ w : Fin p → ℝ, ∀ v, Fin.append w v ∈ Vfam' → ∀ j : Fin k,
                pullbackForm (fun x ↦ Ψ' (Fin.append w x)) (a j) v ∈
                  Submodule.span ℝ (Set.range fun r : I ↦
                    pullbackForm (fun x ↦ Ψ' (Fin.append w x)) (a r.1) v) := by
              intro w v hv j
              let V'_w : Set (Fin m' → ℝ) := {x | Fin.append w x ∈ Vfam'}
              let V_w : Set (Fin m → ℝ) := {u | Fin.append w u ∈ Vfam}
              let hmap : (Fin m' → ℝ) → Fin m → ℝ :=
                fun x ↦ (τ.rightSuffix (p := p) (n := N)).openProj (Ψ' (Fin.append w x))
              have hhV : ∀ x ∈ V'_w, hmap x ∈ V_w := fun x hx ↦ by
                change hmap x ∈ {u | Fin.append w u ∈ Vfam}
                rw [hVfam_eq]
                exact ⟨Ψ' (Fin.append w x), hC'C (hΨ'_in w x hx).1, rfl⟩
              have hΨ_eq : ∀ x ∈ V'_w, Ψ' (Fin.append w x) = Ψ (Fin.append w (hmap x)) :=
                fun x hx ↦ (hΨ_inv w (Ψ' (Fin.append w x)) (hC'C (hΨ'_in w x hx).1)).symm
              have hh_cd : ContDiffOn ℝ 2 hmap V'_w :=
                (contDiffOn_openProj _ Set.univ).comp (hΨ'_cd w) (fun _ _ ↦ trivial)
              have hh_d : DifferentiableAt ℝ hmap v :=
                (hh_cd.contDiffAt ((hVfam'_open w).mem_nhds hv)).differentiableAt (by norm_num)
              have hΨ_d : DifferentiableAt ℝ (fun u ↦ Ψ (Fin.append w u)) (hmap v) :=
                ((hΨ_cd w).contDiffAt ((hVfam_open w).mem_nhds (hhV v hv))).differentiableAt
                  (by norm_num)
              have hpb_eq : ∀ j' : Fin k, ∀ t : Fin m',
                  pullbackForm (fun x ↦ Ψ' (Fin.append w x)) (a j') v t =
                  ∑ s : Fin m, pullbackForm (fun u ↦ Ψ (Fin.append w u)) (a j') (hmap v) s *
                    fderiv ℝ hmap v (Pi.single t 1) s := fun j' t ↦ by
                have hev : (fun x ↦ Ψ' (Fin.append w x)) =ᶠ[𝓝 v]
                    ((fun u ↦ Ψ (Fin.append w u)) ∘ hmap) :=
                  Filter.eventuallyEq_iff_exists_mem.mpr ⟨V'_w, (hVfam'_open w).mem_nhds hv, hΨ_eq⟩
                have hfeq : pullbackForm (fun x ↦ Ψ' (Fin.append w x)) (a j') v t =
                    pullbackForm ((fun u ↦ Ψ (Fin.append w u)) ∘ hmap) (a j') v t := by
                  simp only [pullbackForm_apply, hev.fderiv_eq, hΨ_eq v hv, Function.comp_apply]
                rw [hfeq]
                exact fm_chain_rule_pullbackForm hh_d hΨ_d t
              have hmemV_I : Fin.append w (hmap v) ∈ V_I I := by
                have h1 := (hC'S (hΨ'_in w v hv).1).2
                simpa [qMap, hmap, OMinimalStructure.splitLeft_append,
                  OMinimalStructure.splitRight_append] using h1
              let eI : Fin I.card ≃ I := finsetEquivFin I
              have hli0 := (linearIndependent_iff_gramDet_ne_zero _).mpr hmemV_I.2.1
              have hmem_span := (mem_span_iff_gramDet_snoc_eq_zero hli0 _).mpr (hmemV_I.2.2 j)
              rw [Submodule.mem_span_range_iff_exists_fun] at hmem_span ⊢
              obtain ⟨α, hα⟩ := hmem_span
              refine ⟨fun r : I ↦ α (eI.symm r), funext fun t ↦ ?_⟩
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
              rw [hpb_eq j t]
              have hrew : ∑ r : I, α (eI.symm r) *
                  pullbackForm (fun x ↦ Ψ' (Fin.append w x)) (a r.1) v t =
                  ∑ s : Fin m, (∑ r : Fin I.card, α r * b (eI r).1 (Fin.append w (hmap v)) s) *
                    fderiv ℝ hmap v (Pi.single t 1) s := by
                simp_rw [hpb_eq, Finset.mul_sum, Finset.sum_mul]
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl; intro s _
                exact (Fintype.sum_equiv eI _ _ fun r ↦ by
                  simp only [Equiv.symm_apply_apply, b, OMinimalStructure.splitLeft_append,
                    OMinimalStructure.splitRight_append]; ring).symm
              rw [hrew]
              apply Finset.sum_congr rfl; intro s _
              congr 1
              have hs := congrFun hα s
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hs
              simpa [eI, b, OMinimalStructure.splitLeft_append,
                OMinimalStructure.splitRight_append] using hs
            let cell : RankStratifiedCell D S U a :=
              ⟨τ', C', hC'_sm, fun z hz ↦ hCS (hC'C hz), I, Vfam', Ψ', ρ',
                hVfam'_def, hΨ'_def, hρ'_def, hVfam'_eq, hVfam'_open, hΨ'_cd,
                hΨ'_in, hΨ'_inv, hρ'_cd, hρ'_proper, hI_li', hI_span'⟩
            exact ⟨[cell], fun z hz ↦ Set.mem_iUnion₂.mpr ⟨cell, by simp, hz.2⟩⟩
        · have hdisj : Disjoint C' (S_I I) := hcompat.resolve_left hC'S
          refine ⟨[], fun z hz ↦ (Set.disjoint_left.mp hdisj hz.2 hz.1).elim⟩
      choose cellsC hcellsC using hperCell
      refine ⟨(𝒟.attach.toList.map fun C' ↦ cellsC C'.1 C'.2).flatten, fun z hz ↦ ?_⟩
      have hzU : z ∈ ⋃ C' ∈ 𝒟, C' := by rw [h𝒟_univ]; trivial
      obtain ⟨C', hC'𝒟, hzC'⟩ := Set.mem_iUnion₂.mp hzU
      obtain ⟨c, hc_mem, hzc⟩ := Set.mem_iUnion₂.mp (hcellsC C' hC'𝒟 ⟨hz, hzC'⟩)
      refine Set.mem_iUnion₂.mpr ⟨c, ?_, hzc⟩
      exact List.mem_flatten.mpr ⟨cellsC C' hC'𝒟,
        List.mem_map.mpr ⟨⟨C', hC'𝒟⟩, Finset.mem_toList.mpr (Finset.mem_attach 𝒟 _), rfl⟩, hc_mem⟩
    choose cellsI hcellsI using hperI
    refine ⟨((Finset.univ : Finset (Finset (Fin k))).toList.map cellsI).flatten, fun z hz ↦ ?_⟩
    obtain ⟨I, hzI⟩ := Set.mem_iUnion.mp (hC_cov hz)
    obtain ⟨c, hc_mem, hzc⟩ := Set.mem_iUnion₂.mp (hcellsI I hzI)
    refine Set.mem_iUnion₂.mpr ⟨c, ?_, hzc⟩
    exact List.mem_flatten.mpr ⟨cellsI I,
      List.mem_map.mpr ⟨I, Finset.mem_toList.mpr (Finset.mem_univ I), rfl⟩, hc_mem⟩

theorem exists_rank_stratified_cells {D : OMinimalStructure} {p N k : ℕ}
    {S : Set (Fin (p + N) → ℝ)} (hS : D.IsDefinable S)
    {U : Fin k → Set (Fin N → ℝ)} {a : Fin k → (Fin N → ℝ) → Fin N → ℝ}
    (hmapsS : ∀ z ∈ S, ∀ j : Fin k, OMinimalStructure.splitRight (p := p) (n := N) z ∈ U j)
    (ha_def : ∀ j, D.IsDefinableMap (U j) (a j)) :
    ∃ cells : List (RankStratifiedCell D S U a), S ⊆ ⋃ c ∈ cells, c.C := by
  obtain ⟨𝒟, ⟨h𝒟_sm, _, h𝒟_univ⟩, h𝒟_compat⟩ :=
    D.exists_cellPartition_smooth (k := 2) (n := p + N) (by norm_num) {S}
      (fun A hA ↦ (Finset.mem_singleton.mp hA) ▸ hS)
  have hperCell : ∀ C ∈ 𝒟,
      ∃ cellsC : List (RankStratifiedCell D S U a), S ∩ C ⊆ ⋃ c ∈ cellsC, c.C := by
    intro C hC𝒟
    obtain ⟨τ, hC_sm⟩ := h𝒟_sm C hC𝒟
    have hcompat := h𝒟_compat C hC𝒟 S (Finset.mem_singleton_self S)
    by_cases hCS : C ⊆ S
    · obtain ⟨cellsC, hcov⟩ := exists_rank_stratified_cells_aux hmapsS ha_def
        (τ.rightSuffix (p := p) (n := N)).dim hC_sm hCS le_rfl
      exact ⟨cellsC, fun z hz ↦ hcov hz.2⟩
    · have hdisj : Disjoint C S := hcompat.resolve_left hCS
      exact ⟨[], fun z hz ↦ (Set.disjoint_left.mp hdisj hz.2 hz.1).elim⟩
  choose cellsC hcellsC using hperCell
  refine ⟨(𝒟.attach.toList.map fun C ↦ cellsC C.1 C.2).flatten, fun z hz ↦ ?_⟩
  have hzU : z ∈ ⋃ C ∈ 𝒟, C := by rw [h𝒟_univ]; trivial
  obtain ⟨C, hC𝒟, hzC⟩ := Set.mem_iUnion₂.mp hzU
  obtain ⟨c, hc_mem, hzc⟩ := Set.mem_iUnion₂.mp (hcellsC C hC𝒟 ⟨hz, hzC⟩)
  refine Set.mem_iUnion₂.mpr ⟨c, ?_, hzc⟩
  exact List.mem_flatten.mpr ⟨cellsC C hC𝒟,
    List.mem_map.mpr ⟨⟨C, hC𝒟⟩, Finset.mem_toList.mpr (Finset.mem_attach 𝒟 _), rfl⟩, hc_mem⟩

end Real
