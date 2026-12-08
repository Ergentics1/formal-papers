module

public import PaperLib.Geometry.GeometricFlowsMinMax.DeTurckAlgebra
public import PaperLib.Geometry.GeometricFlowsMinMax.DeTurckParametrix
public import PaperLib.Geometry.GeometricFlowsMinMax.DeTurckField

import PaperLib.Analysis.ParabolicEllipticSchauder.CauchyProblem.Forward

/-!
# Ricci–DeTurck Base Metric, Extended Metric, and Uniform Invertibility

On the finite smooth atlas `DeTurckAtlas I M g₀`, this module constructs:
1. Coordinate initial velocity `H1 = -2 Ric(g₀)` and smooth cutoff `H1Cut`, using
   `deTurck_coord_formula g₀ g₀` to prove smoothness of `H1` and exact `t = 0` compatibility.
2. Cutoff background metric `G0Cut`, linear-in-time base metric `Gbase = G0Cut + t • H1Cut`,
   and extended metric `Gext w = Gbase + recX w`.
3. Uniform positive-definiteness and determinant lower bounds `cPd`, `cDet` on `0 < T ≤ tDet`
   for `‖w‖ ≤ 1`, yielding the `HolderSpace` inverse `GextInv`.
-/

public noncomputable section

open Bundle CovariantDerivative Set Filter Topology Module TauCeti ParabolicSpaceTime
open scoped NNReal ENNReal BoundedContinuousFunction ContDiff Manifold Matrix

namespace TauCeti.Manifold

section OperatorSection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M]

/-! ### 3. Coordinate Initial Velocity `H1`, Cutoff `H1Cut`, and `t = 0` Identity -/

section AtlasOperator

variable [FiniteDimensional ℝ E]

namespace DeTurckAtlas

variable {g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
  (A : DeTurckAtlas I M g₀)

omit [FiniteDimensional ℝ E] in
private theorem norm_tensorX_val {T : ℝ} {hT : 0 < T} (w : A.TensorX hT) :
    ‖w.1‖ = ‖w‖ := by
  rw [← dist_zero_right, ← dist_zero_right, Subtype.dist_eq]
  rfl

private theorem ofCompactSupportSmooth_derivs {n : ℕ} {T : ℝ} (hT : 0 < T)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : ContDiff ℝ ∞ w) (hsupp : HasCompactSupport w)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 T) :
    let wC2 := ParabolicC2HolderSpace.ofCompactSupportSmooth (hab := hT) dtAlpha_le_one hw hsupp
    ParabolicC2HolderSpace.timeDerivL wC2 p = 0 ∧
    ParabolicC2HolderSpace.spatialFDerivL wC2 p =
      fderiv ℝ w (p : ParabolicSpaceTime _).space ∧
    ParabolicC2HolderSpace.spatialSecondFDerivL wC2 p =
      fderiv ℝ (fderiv ℝ w) (p : ParabolicSpaceTime _).space := by
  intro wC2
  obtain ⟨z, t, rfl⟩ : ∃ z t, slabMk z t = p := ⟨_, _, slabMk_space_slabTime p⟩
  simp only [space_slabMk]
  have htd : ParabolicC2HolderSpace.timeDerivL wC2 (slabMk z t) = 0 := by
    have hf : ParabolicC2HolderSpace.timeExtension hT.le wC2 z = fun _ ↦ w z := by
      funext τ; simp [ParabolicC2HolderSpace.timeExtension_def, wC2]
    have hd := wC2.hasTimeDerivWithinAt z t
    rw [hf] at hd
    exact (hd.derivWithin (uniqueDiffOn_Icc hT _ t.2)).symm.trans
      ((hasDerivWithinAt_const (t : ℝ) (Icc 0 T) (w z)).derivWithin (uniqueDiffOn_Icc hT _ t.2))
  have hfd_all : ∀ y, ParabolicC2HolderSpace.spatialFDerivL wC2 (slabMk y t) = fderiv ℝ w y := by
    intro y
    have hf : (fun x ↦ wC2 (slabMk x t)) = w := funext fun x ↦ by simp [wC2]
    have hd := wC2.hasSpatialFDerivAt t y
    rw [hf] at hd
    exact hd.fderiv.symm
  have hsd : ParabolicC2HolderSpace.spatialSecondFDerivL wC2 (slabMk z t) =
      fderiv ℝ (fderiv ℝ w) z := by
    have hf : (fun y ↦ ParabolicC2HolderSpace.spatialFDerivL wC2 (slabMk y t)) = fderiv ℝ w :=
      funext hfd_all
    have hd := wC2.hasSpatialSecondFDerivAt t z
    rw [hf] at hd
    exact hd.fderiv.symm
  exact ⟨htd, hfd_all z, hsd⟩

omit [FiniteDimensional ℝ E] in
theorem fderiv_comp_eE_symm {f : E → ℝ} {z : EuclideanSpace ℝ (Fin A.n)}
    (hf : DifferentiableAt ℝ f (A.eE.symm z)) (m : Fin A.n) :
    fderiv ℝ (fun z' ↦ f (A.eE.symm z')) z (EuclideanSpace.single m 1) =
      fderiv ℝ f (A.eE.symm z) (A.b m) := by
  have h := (hf.hasFDerivAt.comp z A.eE.symm.hasFDerivAt).fderiv
  have h' := congrArg (fun L ↦ L (EuclideanSpace.single m 1)) h
  rw [Function.comp_def] at h'
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    A.eE_symm_single] using h'

omit [FiniteDimensional ℝ E] in
theorem fderiv_fderiv_comp_eE_symm {f : E → ℝ} {z : EuclideanSpace ℝ (Fin A.n)}
    (hf : ContDiffAt ℝ 2 f (A.eE.symm z)) (p q : Fin A.n) :
    fderiv ℝ (fderiv ℝ (fun z' ↦ f (A.eE.symm z'))) z
        (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) =
      fderiv ℝ (fun w' ↦ fderiv ℝ f w' (A.b q)) (A.eE.symm z) (A.b p) := by
  let g : EuclideanSpace ℝ (Fin A.n) → ℝ := fun z' ↦ f (A.eE.symm z')
  have hg2 : ContDiffAt ℝ 2 g z := hf.comp z A.eE.symm.contDiff.contDiffAt
  have hswap := fderiv_clm_apply_const_apply
    ((hg2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    (EuclideanSpace.single q 1) (EuclideanSpace.single p 1)
  have hev_f : ∀ᶠ w' in 𝓝 (A.eE.symm z), ContDiffAt ℝ 2 f w' := hf.eventually (by simp)
  have hev_g : (fun z' ↦ fderiv ℝ g z' (EuclideanSpace.single q 1)) =ᶠ[𝓝 z]
      fun z' ↦ fderiv ℝ f (A.eE.symm z') (A.b q) := by
    filter_upwards [A.eE.symm.continuous.continuousAt.preimage_mem_nhds hev_f] with z' hz'
    have hz'' : ContDiffAt ℝ 2 f (A.eE.symm z') := hz'
    exact A.fderiv_comp_eE_symm (hz''.differentiableAt (by norm_num)) q
  have hfd_diff : DifferentiableAt ℝ (fun w' ↦ fderiv ℝ f w' (A.b q)) (A.eE.symm z) :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const (A.b q))
  change fderiv ℝ (fderiv ℝ g) z (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) = _
  rw [← hswap, hev_g.fderiv_eq]
  exact A.fderiv_comp_eE_symm hfd_diff p

omit [FiniteDimensional ℝ E] in
theorem contDiffOn_G₀ (r : Fin A.N) (a c : Fin A.n) :
    ContDiffOn ℝ ∞ (fun z ↦ A.G₀ r z a c) (A.V r) := by
  have hcm : ContDiffOn ℝ ∞
      (fun w : E ↦ g₀.toNondegenerateMetric.chartMetric (A.pts r) w (A.b a) (A.b c))
      (extChartAt I (A.pts r)).target :=
    ((g₀.toNondegenerateMetric.contDiffOn_chartMetric (A.pts r)).clm_apply
      contDiffOn_const).clm_apply contDiffOn_const
  exact (hcm.comp A.eE.symm.contDiff.contDiffOn fun z hz ↦ A.mem_V_iff.1 hz).congr fun z _ ↦
    A.G₀_def r z a c

/-- Initial Ricci velocity `H1 r z j k = -2 Ric(g₀)(e_j, e_k)` in chart `r`. -/
def H1 (r : Fin A.N) (z : EuclideanSpace ℝ (Fin A.n)) (j k : Fin A.n) : ℝ :=
  (-2 : ℝ) * metricRicciCLM g₀ (A.φInv r z) (A.frame r j (A.φInv r z))
    (A.frame r k (A.φInv r z))

theorem H1_symm (r : Fin A.N) (z : EuclideanSpace ℝ (Fin A.n)) (j k : Fin A.n) :
    A.H1 r z j k = A.H1 r z k j := by
  simp only [H1, metricRicciCLM_symm]

theorem H1_transform {r s : Fin A.N} {y : M} (hs : y ∈ A.U s) (hr : y ∈ A.U r)
    (j k : Fin A.n) :
    A.H1 s (A.φ s y) j k =
      ∑ a : Fin A.n, ∑ c : Fin A.n,
        A.J r s (A.φ s y) a j * A.J r s (A.φ s y) c k * A.H1 r (A.φ r y) a c := by
  simp only [H1]
  rw [A.φInv_φ hs, A.φInv_φ hr]
  rw [A.frame_change hs hr j, map_sum]
  simp only [sum_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_smul, smul_apply, A.frame_change hs hr k, map_sum, smul_eq_mul, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [map_smul, smul_eq_mul]
  ring

theorem H1_eq_coord {r : Fin A.N} {z : EuclideanSpace ℝ (Fin A.n)} (hz : z ∈ A.V r)
    (j k : Fin A.n) :
    A.H1 r z j k =
      (∑ p : Fin A.n, ∑ q : Fin A.n, (A.G₀Mat r z)⁻¹ p q *
        fderiv ℝ (fderiv ℝ (fun z' ↦ A.G₀ r z' j k)) z
          (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)) +
      deTurckLowerOrder g₀ A.b (A.pts r) (A.eE.symm z)
        (fun a c ↦ A.G₀ r z a c)
        (fun m a c ↦ fderiv ℝ (fun z' ↦ A.G₀ r z' a c) z (EuclideanSpace.single m 1)) j k := by
  have hz_tgt : A.eE.symm z ∈ (extChartAt I (A.pts r)).target := A.mem_V_iff.1 hz
  have hform := deTurck_coord_formula g₀ g₀ A.b (A.pts r) hz_tgt j k
  dsimp only at hform
  have hW0 : deTurckField g₀ g₀ = fun _ ↦ 0 := funext fun x ↦ deTurckField_self g₀ x
  rw [hW0, metricLieDeriv_zero, add_zero] at hform
  have hlhs : (-2 : ℝ) * metricRicciCLM g₀ ((extChartAt I (A.pts r)).symm (A.eE.symm z))
      ((trivializationAt E (TangentSpace I) (A.pts r)).localFrame A.b j
        ((extChartAt I (A.pts r)).symm (A.eE.symm z)))
      ((trivializationAt E (TangentSpace I) (A.pts r)).localFrame A.b k
        ((extChartAt I (A.pts r)).symm (A.eE.symm z))) = A.H1 r z j k := by
    rw [H1, A.frame_def, A.frame_def, A.φInv_def]
  rw [hlhs] at hform
  have hcm_cd (a c : Fin A.n) : ContDiffAt ℝ 2
      (fun w : E ↦ g₀.toNondegenerateMetric.chartMetric (A.pts r) w (A.b a) (A.b c))
      (A.eE.symm z) :=
    ((((g₀.toNondegenerateMetric.contDiffOn_chartMetric (A.pts r)).contDiffAt
      ((isOpen_extChartAt_target (A.pts r)).mem_nhds hz_tgt)).clm_apply
      contDiffAt_const).clm_apply contDiffAt_const).of_le (by simp)
  have hG_eq : (fun a c ↦ g₀.toNondegenerateMetric.chartMetric (A.pts r) (A.eE.symm z)
      (A.b a) (A.b c)) = fun a c ↦ A.G₀ r z a c := by
    funext a c; exact (A.G₀_def r z a c).symm
  have hdG_eq : (fun m a c ↦ fderiv ℝ
        (fun z' ↦ g₀.toNondegenerateMetric.chartMetric (A.pts r) z' (A.b a) (A.b c))
        (A.eE.symm z) (A.b m)) =
      fun m a c ↦ fderiv ℝ (fun z' ↦ A.G₀ r z' a c) z (EuclideanSpace.single m 1) := by
    funext m a c
    have hfun : (fun z' ↦ A.G₀ r z' a c) =
        fun z' ↦ g₀.toNondegenerateMetric.chartMetric (A.pts r) (A.eE.symm z') (A.b a) (A.b c) :=
      funext fun z' ↦ A.G₀_def r z' a c
    rw [hfun, A.fderiv_comp_eE_symm ((hcm_cd a c).differentiableAt (by norm_num)) m]
  have hddG_eq (p q : Fin A.n) :
      fderiv ℝ (fun z' ↦ fderiv ℝ (fun z'' ↦
          g₀.toNondegenerateMetric.chartMetric (A.pts r) z'' (A.b j) (A.b k)) z' (A.b q))
        (A.eE.symm z) (A.b p) =
      fderiv ℝ (fderiv ℝ (fun z' ↦ A.G₀ r z' j k)) z
        (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) := by
    have hfun : (fun z' ↦ A.G₀ r z' j k) =
        fun z' ↦ g₀.toNondegenerateMetric.chartMetric (A.pts r) (A.eE.symm z') (A.b j) (A.b k) :=
      funext fun z' ↦ A.G₀_def r z' j k
    rw [hfun, A.fderiv_fderiv_comp_eE_symm (hcm_cd j k) p q]
  rw [hform, hG_eq, hdG_eq]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [hddG_eq p q]
  have hmat : Matrix.of (fun a c ↦ A.G₀ r z a c) = A.G₀Mat r z := by
    ext a c; simp
  rw [hmat]

theorem contDiffOn_H1 (r : Fin A.N) (j k : Fin A.n) :
    ContDiffOn ℝ ∞ (fun z ↦ A.H1 r z j k) (A.V r) := by
  have hd1 (m a c : Fin A.n) : ContDiffOn ℝ ∞
      (fun z ↦ fderiv ℝ (fun z' ↦ A.G₀ r z' a c) z (EuclideanSpace.single m 1)) (A.V r) := by
    refine (((A.contDiffOn_G₀ r a c).fderivWithin (A.isOpen_V r).uniqueDiffOn (m := ∞)
      (by simp)).clm_apply (contDiffOn_const (c := EuclideanSpace.single m 1))).congr
      fun z hz ↦ ?_
    rw [fderivWithin_of_isOpen (A.isOpen_V r) hz]
  have hd2 (p q : Fin A.n) : ContDiffOn ℝ ∞
      (fun z ↦ fderiv ℝ (fderiv ℝ (fun z' ↦ A.G₀ r z' j k)) z
        (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)) (A.V r) := by
    have hfd : ContDiffOn ℝ ∞ (fderiv ℝ (fun z' ↦ A.G₀ r z' j k)) (A.V r) :=
      ((A.contDiffOn_G₀ r j k).fderivWithin (A.isOpen_V r).uniqueDiffOn (m := ∞)
        (by simp)).congr fun z hz ↦ (fderivWithin_of_isOpen (A.isOpen_V r) hz).symm
    refine (((hfd.fderivWithin (A.isOpen_V r).uniqueDiffOn (m := ∞) (by simp)).clm_apply
      (contDiffOn_const (c := EuclideanSpace.single p 1))).clm_apply
      (contDiffOn_const (c := EuclideanSpace.single q 1))).congr fun z hz ↦ ?_
    rw [fderivWithin_of_isOpen (A.isOpen_V r) hz]
  have hprinc : ContDiffOn ℝ ∞ (fun z ↦ ∑ p : Fin A.n, ∑ q : Fin A.n, (A.G₀Mat r z)⁻¹ p q *
      fderiv ℝ (fderiv ℝ (fun z' ↦ A.G₀ r z' j k)) z
        (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)) (A.V r) :=
    ContDiffOn.sum fun p _ ↦ ContDiffOn.sum fun q _ ↦ (A.contDiffOn_G₀Inv r p q).mul (hd2 p q)
  have hG_pi : ContDiffOn ℝ ∞ (fun z ↦ fun a c ↦ A.G₀ r z a c) (A.V r) :=
    contDiffOn_pi.2 fun a ↦ contDiffOn_pi.2 fun c ↦ A.contDiffOn_G₀ r a c
  have hdG_pi : ContDiffOn ℝ ∞
      (fun z ↦ fun m a c ↦ fderiv ℝ (fun z' ↦ A.G₀ r z' a c) z (EuclideanSpace.single m 1))
      (A.V r) :=
    contDiffOn_pi.2 fun m ↦ contDiffOn_pi.2 fun a ↦ contDiffOn_pi.2 fun c ↦ hd1 m a c
  have hlow : ContDiffOn ℝ ∞ (fun z ↦ deTurckLowerOrder g₀ A.b (A.pts r) (A.eE.symm z)
      (fun a c ↦ A.G₀ r z a c)
      (fun m a c ↦ fderiv ℝ (fun z' ↦ A.G₀ r z' a c) z (EuclideanSpace.single m 1)) j k)
      (A.V r) :=
    (contDiffOn_deTurckLowerOrder g₀ A.b (A.pts r) j k).comp
      (A.eE.symm.contDiff.contDiffOn.prodMk (hG_pi.prodMk hdG_pi))
      fun z hz ↦ ⟨A.mem_V_iff.1 hz, by
        have hmat : Matrix.of (fun a c ↦ A.G₀ r z a c) = A.G₀Mat r z := by
          ext a c; simp
        change (Matrix.of fun a c ↦ A.G₀ r z a c).det ≠ 0
        rw [hmat]
        exact A.G₀_det_ne_zero hz, mem_univ _⟩
  exact (hprinc.add hlow).congr fun z hz ↦ A.H1_eq_coord hz j k

/-- Smooth compactly supported cutoff of `H1` on chart `r`. -/
def H1Cut (r : Fin A.N) (j k : Fin A.n) (z : EuclideanSpace ℝ (Fin A.n)) : ℝ :=
  (A.V r).indicator (fun z' ↦ A.ζ r z' * A.H1 r z' j k) z

theorem H1Cut_symm (r : Fin A.N) (j k : Fin A.n) (z : EuclideanSpace ℝ (Fin A.n)) :
    A.H1Cut r j k z = A.H1Cut r k j z := by
  by_cases hz : z ∈ A.V r <;> simp [H1Cut, hz, A.H1_symm]

theorem H1Cut_eq_H1_of_ζ_eq_one {r : Fin A.N} {z : EuclideanSpace ℝ (Fin A.n)}
    (hζ : A.ζ r z = 1) (j k : Fin A.n) :
    A.H1Cut r j k z = A.H1 r z j k := by
  have hz : z ∈ A.V r :=
    A.mem_V_of_mem_tsupport_ζ (subset_tsupport _ (by simp [Function.mem_support, hζ]))
  simp [H1Cut, hz, hζ]

theorem contDiff_H1Cut (r : Fin A.N) (j k : Fin A.n) :
    ContDiff ℝ ∞ (A.H1Cut r j k) := by
  have hH' : ContDiffOn ℝ ∞ ((A.V r).indicator (fun z ↦ A.H1 r z j k)) (A.V r) :=
    (A.contDiffOn_H1 r j k).congr fun z hz ↦ Set.indicator_of_mem hz _
  have h1 : ContDiff ℝ ∞
      (fun z ↦ A.ζ r z * (A.V r).indicator (fun z' ↦ A.H1 r z' j k) z) :=
    hH'.contDiff_smul_of_tsupport_subset (A.isOpen_V r) (A.hζ_cd r).contDiffOn
      (fun _ h ↦ A.mem_V_of_mem_tsupport_ζ h)
  have heq : A.H1Cut r j k = fun z ↦ A.ζ r z * (A.V r).indicator (fun z' ↦ A.H1 r z' j k) z := by
    funext z; by_cases h : z ∈ A.V r <;> simp [H1Cut, h]
  rw [heq]; exact h1

theorem hasCompactSupport_H1Cut (r : Fin A.N) (j k : Fin A.n) :
    HasCompactSupport (A.H1Cut r j k) :=
  (A.hζ_supp r).of_isClosed_subset (isClosed_tsupport _) (closure_mono fun z hz ↦ by
    by_cases hV : z ∈ A.V r
    · simp only [H1Cut, Function.mem_support, Set.indicator_of_mem hV] at hz
      exact left_ne_zero_of_mul hz
    · simp only [H1Cut, Function.mem_support, Set.indicator_of_notMem hV, ne_eq,
        not_true_eq_false] at hz)

/-- `H1Cut r j k` viewed in `HolderSpace dtAlpha (EuclideanSpace ℝ (Fin A.n)) ℝ`. -/
def H1CutHolder (r : Fin A.N) (j k : Fin A.n) :
    HolderSpace dtAlpha (EuclideanSpace ℝ (Fin A.n)) ℝ :=
  HolderSpace.ofCompactSupportContDiff dtAlpha_le_one
    ((A.contDiff_H1Cut r j k).of_le (by simp)) (A.hasCompactSupport_H1Cut r j k)

@[simp]
theorem H1CutHolder_apply (r : Fin A.N) (j k : Fin A.n) (z : EuclideanSpace ℝ (Fin A.n)) :
    A.H1CutHolder r j k z = A.H1Cut r j k z := by
  simp [H1CutHolder]

/-- Spatial second derivative `∂_p ∂_q (H1Cut r j k)` in `HolderSpace`. -/
def ddH1CutHolder (r : Fin A.N) (p q j k : Fin A.n) :
    HolderSpace dtAlpha (EuclideanSpace ℝ (Fin A.n)) ℝ :=
  have h1 : ContDiff ℝ ∞ (fderiv ℝ (A.H1Cut r j k)) :=
    (A.contDiff_H1Cut r j k).fderiv_right (by simp)
  have h2 : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ (A.H1Cut r j k))) :=
    h1.fderiv_right (by simp)
  have hcd : ContDiff ℝ 1 (fun z ↦ fderiv ℝ (fderiv ℝ (A.H1Cut r j k)) z
      (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)) :=
    ((h2.clm_apply contDiff_const).clm_apply contDiff_const).of_le (by simp)
  have hsupp : HasCompactSupport (fun z ↦ fderiv ℝ (fderiv ℝ (A.H1Cut r j k)) z
      (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)) :=
    (((A.hasCompactSupport_H1Cut r j k).fderiv ℝ).fderiv ℝ).comp_left
      (g := fun L : EuclideanSpace ℝ (Fin A.n) →L[ℝ] EuclideanSpace ℝ (Fin A.n) →L[ℝ] ℝ ↦
        L (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)) (by simp)
  HolderSpace.ofCompactSupportContDiff dtAlpha_le_one hcd hsupp

@[simp]
theorem ddH1CutHolder_apply (r : Fin A.N) (p q j k : Fin A.n)
    (z : EuclideanSpace ℝ (Fin A.n)) :
    A.ddH1CutHolder r p q j k z =
      fderiv ℝ (fderiv ℝ (A.H1Cut r j k)) z
        (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) := by
  simp [ddH1CutHolder]

/-! ### 4. Cutoff Background Metric `G0Cut`, Base Metric `Gbase`, and Extended Metric `Gext` -/

/-- Globally defined smooth cutoff background metric `ζ • G₀ + (1 - ζ) • I` on chart `r`. -/
def G0Cut (r : Fin A.N) (j k : Fin A.n) (z : EuclideanSpace ℝ (Fin A.n)) : ℝ :=
  (A.V r).indicator (fun z' ↦ A.ζ r z' * A.G₀ r z' j k) z +
    (1 - A.ζ r z) * (if j = k then 1 else 0)

/-- Compactly supported smooth perturbation `G0Cut - δ_{jk}` on chart `r`. -/
def G0Diff (r : Fin A.N) (j k : Fin A.n) (z : EuclideanSpace ℝ (Fin A.n)) : ℝ :=
  (A.V r).indicator (fun z' ↦ A.ζ r z' * A.G₀ r z' j k) z -
    A.ζ r z * (if j = k then 1 else 0)

omit [FiniteDimensional ℝ E] in
theorem G0Cut_eq_const_add_G0Diff (r : Fin A.N) (j k : Fin A.n)
    (z : EuclideanSpace ℝ (Fin A.n)) :
    A.G0Cut r j k z = (if j = k then (1 : ℝ) else 0) + A.G0Diff r j k z := by
  simp only [G0Cut, G0Diff]; ring

omit [FiniteDimensional ℝ E] in
theorem G0Cut_symm (r : Fin A.N) (j k : Fin A.n) (z : EuclideanSpace ℝ (Fin A.n)) :
    A.G0Cut r j k z = A.G0Cut r k j z := by
  by_cases hz : z ∈ A.V r
  · simp only [G0Cut, Set.indicator_of_mem hz, A.G₀_symm hz j k, eq_comm]
  · simp only [G0Cut, Set.indicator_of_notMem hz, eq_comm]

omit [FiniteDimensional ℝ E] in
theorem G0Cut_eq_G₀_of_ζ_eq_one {r : Fin A.N} {z : EuclideanSpace ℝ (Fin A.n)}
    (hζ : A.ζ r z = 1) (j k : Fin A.n) :
    A.G0Cut r j k z = A.G₀ r z j k := by
  have hz : z ∈ A.V r :=
    A.mem_V_of_mem_tsupport_ζ (subset_tsupport _ (by simp [Function.mem_support, hζ]))
  simp [G0Cut, hz, hζ]

omit [FiniteDimensional ℝ E] in
theorem contDiff_G0Diff (r : Fin A.N) (j k : Fin A.n) :
    ContDiff ℝ ∞ (A.G0Diff r j k) := by
  have hG' : ContDiffOn ℝ ∞ ((A.V r).indicator (fun z ↦ A.G₀ r z j k)) (A.V r) :=
    (A.contDiffOn_G₀ r j k).congr fun z hz ↦ Set.indicator_of_mem hz _
  have h1 : ContDiff ℝ ∞
      (fun z ↦ A.ζ r z * (A.V r).indicator (fun z' ↦ A.G₀ r z' j k) z) :=
    hG'.contDiff_smul_of_tsupport_subset (A.isOpen_V r) (A.hζ_cd r).contDiffOn
      (fun _ h ↦ A.mem_V_of_mem_tsupport_ζ h)
  have heq : (A.V r).indicator (fun z' ↦ A.ζ r z' * A.G₀ r z' j k) =
      fun z ↦ A.ζ r z * (A.V r).indicator (fun z' ↦ A.G₀ r z' j k) z := by
    funext z; by_cases h : z ∈ A.V r <;> simp [h]
  rw [show A.G0Diff r j k = fun z ↦
      (A.V r).indicator (fun z' ↦ A.ζ r z' * A.G₀ r z' j k) z -
        A.ζ r z * (if j = k then 1 else 0) from rfl, heq]
  exact h1.sub ((A.hζ_cd r).mul contDiff_const)

omit [FiniteDimensional ℝ E] in
theorem hasCompactSupport_G0Diff (r : Fin A.N) (j k : Fin A.n) :
    HasCompactSupport (A.G0Diff r j k) := by
  have h1 : HasCompactSupport ((A.V r).indicator (fun z' ↦ A.ζ r z' * A.G₀ r z' j k)) :=
    (A.hζ_supp r).of_isClosed_subset (isClosed_tsupport _) (closure_mono fun z hz ↦ by
      by_cases hV : z ∈ A.V r
      · simp only [Function.mem_support, Set.indicator_of_mem hV] at hz
        exact left_ne_zero_of_mul hz
      · simp only [Function.mem_support, Set.indicator_of_notMem hV, ne_eq,
          not_true_eq_false] at hz)
  exact h1.sub ((A.hζ_supp r).mul_right)

omit [FiniteDimensional ℝ E] in
theorem contDiff_G0Cut (r : Fin A.N) (j k : Fin A.n) :
    ContDiff ℝ ∞ (A.G0Cut r j k) := by
  have heq : A.G0Cut r j k = fun z ↦ (if j = k then (1 : ℝ) else 0) + A.G0Diff r j k z :=
    funext fun z ↦ A.G0Cut_eq_const_add_G0Diff r j k z
  rw [heq]; exact contDiff_const.add (A.contDiff_G0Diff r j k)

omit [FiniteDimensional ℝ E] in
theorem exists_G0Cut_posDef_and_det :
    ∃ (cPd₀ cDet₀ : ℝ), 0 < cPd₀ ∧ 0 < cDet₀ ∧ ∀ (r : Fin A.N) (z : EuclideanSpace ℝ (Fin A.n)),
      (∀ ξ : EuclideanSpace ℝ (Fin A.n),
        cPd₀ * ‖ξ‖ ^ 2 ≤ (Matrix.of fun j k ↦ A.G0Cut r j k z).toQuadraticForm' ξ) ∧
      cDet₀ ≤ (Matrix.of fun j k ↦ A.G0Cut r j k z).det := by
  have hchart (r : Fin A.N) : ∃ lam_r > 0, ∀ z ∈ tsupport (A.ζ r),
      ∀ ξ : EuclideanSpace ℝ (Fin A.n),
        lam_r * ‖ξ‖ ^ 2 ≤ (A.G₀Mat r z).toQuadraticForm' ξ := by
    let F : EuclideanSpace ℝ (Fin A.n) × (Unit → ℝ) → Fin A.n → Fin A.n → ℝ :=
      fun w j k ↦ A.G₀ r w.1 j k
    have hF_cont (j k : Fin A.n) : ContinuousOn (fun w ↦ F w j k) (A.V r ×ˢ univ) :=
      (A.contDiffOn_G₀ r j k).continuousOn.comp continuousOn_fst (fun _ h ↦ h.1)
    have hF_ell : ∀ x ∈ A.V r, ∀ y ∈ (univ : Set (Unit → ℝ)),
        ∀ ξ : EuclideanSpace ℝ (Fin A.n), ξ ≠ 0 →
          0 < (Matrix.of fun j k ↦ F (x, y) j k).toQuadraticForm' ξ := by
      intro x hx _ _ ξ hξ
      have hmat : Matrix.of (fun j k ↦ F (x, (0 : Unit → ℝ)) j k) = A.G₀Mat r x := by
        ext j k; simp [F]
      simpa only [F, ← hmat] using A.G₀_posDef hx hξ
    obtain ⟨lam_r, hlam_r, hle⟩ := exists_uniform_ellipticity_on_isCompact F hF_cont hF_ell
      ((A.hζ_supp r).prod isCompact_singleton)
      (fun _ h ↦ ⟨A.mem_V_of_mem_tsupport_ζ h.1, mem_univ _⟩)
    refine ⟨lam_r, hlam_r, fun z hz ξ ↦ ?_⟩
    have hmat : Matrix.of (fun j k ↦ F (z, (0 : Unit → ℝ)) j k) = A.G₀Mat r z := by
      ext j k; simp [F]
    simpa only [hmat] using hle (z, 0) ⟨hz, rfl⟩ ξ
  choose lam_r hlam_r hle_r using hchart
  have hfold_pos : ∀ (s : Finset ℝ), (∀ x ∈ s, 0 < x) → 0 < s.fold min 1 id := by
    intro s
    induction s using Finset.cons_induction with
    | empty => intro _; exact zero_lt_one
    | cons a s ha ih =>
      intro hpos; rw [Finset.fold_cons]
      exact lt_min (hpos a (Finset.mem_cons_self a s))
        (ih fun x hx ↦ hpos x (Finset.mem_cons_of_mem hx))
  have hfold_le_one : ∀ (s : Finset ℝ), s.fold min 1 id ≤ 1 := by
    intro s
    induction s using Finset.cons_induction with
    | empty => exact le_rfl
    | cons a s ha ih => rw [Finset.fold_cons]; exact (min_le_right _ _).trans ih
  have hfold_le_mem : ∀ (s : Finset ℝ) (x : ℝ), x ∈ s → s.fold min 1 id ≤ x := by
    intro s x hx
    induction s using Finset.cons_induction with
    | empty => exact absurd hx (Finset.notMem_empty x)
    | cons a s ha ih =>
      rw [Finset.fold_cons]
      rcases Finset.mem_cons.1 hx with rfl | hxs
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (ih hxs)
  let cPd₀ : ℝ := (Finset.univ.image lam_r).fold min 1 id
  have hcPd₀_pos : 0 < cPd₀ := hfold_pos _ fun x hx ↦ by
    rcases Finset.mem_image.1 hx with ⟨r, _, rfl⟩; exact hlam_r r
  have hcPd₀_le1 : cPd₀ ≤ 1 := hfold_le_one _
  have hpd (r : Fin A.N) (z ξ : EuclideanSpace ℝ (Fin A.n)) :
      cPd₀ * ‖ξ‖ ^ 2 ≤ (Matrix.of fun j k ↦ A.G0Cut r j k z).toQuadraticForm' ξ := by
    have hq_id : (1 : Matrix (Fin A.n) (Fin A.n) ℝ).toQuadraticForm' ξ = ‖ξ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Matrix.toQuadraticForm'_apply, Matrix.one_mulVec, dotProduct,
        Real.norm_eq_abs, sq, abs_mul_abs_self]
    by_cases hζz : z ∈ tsupport (A.ζ r)
    · have hV : z ∈ A.V r := A.mem_V_of_mem_tsupport_ζ hζz
      have hmat : Matrix.of (fun j k ↦ A.G0Cut r j k z) =
          A.ζ r z • A.G₀Mat r z + (1 - A.ζ r z) • (1 : Matrix (Fin A.n) (Fin A.n) ℝ) := by
        ext j k; simp [G0Cut, hV, Matrix.one_apply]
      rw [hmat, Matrix.toQuadraticForm'_apply, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
        smul_eq_mul]
      simp_rw [← Matrix.toQuadraticForm'_apply]
      rw [hq_id]
      have hlam_le : cPd₀ ≤ lam_r r :=
        hfold_le_mem _ _ (Finset.mem_image.2 ⟨r, Finset.mem_univ r, rfl⟩)
      have h1 : cPd₀ * ‖ξ‖ ^ 2 ≤ (A.G₀Mat r z).toQuadraticForm' ξ :=
        (mul_le_mul_of_nonneg_right hlam_le (sq_nonneg _)).trans (hle_r r z hζz ξ)
      have h2 : cPd₀ * ‖ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hcPd₀_le1 (sq_nonneg ‖ξ‖)
      have hζ_mem : A.ζ r z ∈ Icc (0 : ℝ) 1 := A.hζ_rng r ⟨z, rfl⟩
      have hζ0 : 0 ≤ A.ζ r z := hζ_mem.1
      have hζ1 : 0 ≤ 1 - A.ζ r z := sub_nonneg.2 hζ_mem.2
      nlinarith
    · have hζ0 : A.ζ r z = 0 := image_eq_zero_of_notMem_tsupport hζz
      have hmat : Matrix.of (fun j k ↦ A.G0Cut r j k z) = 1 := by
        ext j k; by_cases hV : z ∈ A.V r <;> simp [G0Cut, hV, hζ0, Matrix.one_apply]
      rw [hmat, hq_id]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hcPd₀_le1 (sq_nonneg ‖ξ‖)
  have hdet_r (r : Fin A.N) : ∃ d_r > 0, ∀ z : EuclideanSpace ℝ (Fin A.n),
      d_r ≤ (Matrix.of fun j k ↦ A.G0Cut r j k z).det := by
    let f : EuclideanSpace ℝ (Fin A.n) → ℝ := fun z ↦ (Matrix.of fun j k ↦ A.G0Cut r j k z).det
    have hf_cont : Continuous f :=
      Continuous.matrix_det (continuous_pi fun j ↦ continuous_pi fun k ↦
        (A.contDiff_G0Cut r j k).continuous)
    have hf_pos (z : EuclideanSpace ℝ (Fin A.n)) : 0 < f z :=
      det_pos_of_pos_quadraticForm _ fun ξ hξ ↦
        (mul_pos hcPd₀_pos (sq_pos_of_pos (norm_pos_iff.mpr hξ))).trans_le (hpd r z ξ)
    by_cases hne : (tsupport (A.ζ r)).Nonempty
    · obtain ⟨z₀, hz₀, hmin⟩ := (A.hζ_supp r).exists_isMinOn hne hf_cont.continuousOn
      refine ⟨min 1 (f z₀), lt_min zero_lt_one (hf_pos z₀), fun z ↦ ?_⟩
      by_cases hζz : z ∈ tsupport (A.ζ r)
      · exact (min_le_right _ _).trans (hmin hζz)
      · have hζ0 : A.ζ r z = 0 := image_eq_zero_of_notMem_tsupport hζz
        have hmat : Matrix.of (fun j k ↦ A.G0Cut r j k z) = 1 := by
          ext j k; by_cases hV : z ∈ A.V r <;> simp [G0Cut, hV, hζ0, Matrix.one_apply]
        have h1 : f z = 1 := by simp [f, hmat]
        exact (min_le_left _ _).trans_eq h1.symm
    · refine ⟨1, zero_lt_one, fun z ↦ ?_⟩
      have hζz : z ∉ tsupport (A.ζ r) := fun hz ↦ hne ⟨z, hz⟩
      have hζ0 : A.ζ r z = 0 := image_eq_zero_of_notMem_tsupport hζz
      have hmat : Matrix.of (fun j k ↦ A.G0Cut r j k z) = 1 := by
        ext j k; by_cases hV : z ∈ A.V r <;> simp [G0Cut, hV, hζ0, Matrix.one_apply]
      simp [hmat]
  choose d_r hd_r hd_le using hdet_r
  let cDet₀ : ℝ := (Finset.univ.image d_r).fold min 1 id
  have hcDet₀_pos : 0 < cDet₀ := hfold_pos _ fun x hx ↦ by
    rcases Finset.mem_image.1 hx with ⟨r, _, rfl⟩; exact hd_r r
  refine ⟨cPd₀, cDet₀, hcPd₀_pos, hcDet₀_pos, fun r z ↦ ⟨hpd r z, ?_⟩⟩
  exact (hfold_le_mem _ _ (Finset.mem_image.2 ⟨r, Finset.mem_univ r, rfl⟩)).trans (hd_le r z)

/-- Time-independent lift of `G0Cut` to `ParabolicC2HolderSpace`. -/
def G0CutC2 {T : ℝ} (hT : 0 < T) (r : Fin A.N) (j k : Fin A.n) :
    ParabolicC2HolderSpace dtAlpha (EuclideanSpace ℝ (Fin A.n)) ℝ hT :=
  ParabolicC2HolderSpace.const (if j = k then (1 : ℝ) else 0) +
    ParabolicC2HolderSpace.ofCompactSupportSmooth (hab := hT) dtAlpha_le_one
      (A.contDiff_G0Diff r j k) (A.hasCompactSupport_G0Diff r j k)

omit [FiniteDimensional ℝ E] in
@[simp]
theorem G0CutC2_apply {T : ℝ} (hT : 0 < T) (r : Fin A.N) (j k : Fin A.n)
    (pt : slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) :
    A.G0CutC2 hT r j k pt = A.G0Cut r j k (pt : ParabolicSpaceTime _).space := by
  simp [G0CutC2, A.G0Cut_eq_const_add_G0Diff]

omit [FiniteDimensional ℝ E] in
theorem G0CutC2_symm {T : ℝ} (hT : 0 < T) (r : Fin A.N) (j k : Fin A.n) :
    A.G0CutC2 hT r j k = A.G0CutC2 hT r k j := by
  ext pt; simp [A.G0Cut_symm]

omit [FiniteDimensional ℝ E] in
theorem timeDerivL_G0CutC2 {T : ℝ} (hT : 0 < T) (r : Fin A.N) (j k : Fin A.n) :
    ParabolicC2HolderSpace.timeDerivL (A.G0CutC2 hT r j k) = 0 := by
  ext pt
  have hd := ofCompactSupportSmooth_derivs hT (A.contDiff_G0Diff r j k)
    (A.hasCompactSupport_G0Diff r j k) pt
  simp [G0CutC2, hd.1]

omit [FiniteDimensional ℝ E] in
theorem pd1L_G0CutC2_apply {T : ℝ} (hT : 0 < T) (r : Fin A.N) (m j k : Fin A.n)
    (pt : slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) :
    pd1L hT m (A.G0CutC2 hT r j k) pt =
      fderiv ℝ (A.G0Cut r j k) (pt : ParabolicSpaceTime _).space
        (EuclideanSpace.single m 1) := by
  have hd := ofCompactSupportSmooth_derivs hT (A.contDiff_G0Diff r j k)
    (A.hasCompactSupport_G0Diff r j k) pt
  have hfun : A.G0Cut r j k = fun z ↦ (if j = k then (1 : ℝ) else 0) + A.G0Diff r j k z :=
    funext fun z ↦ A.G0Cut_eq_const_add_G0Diff r j k z
  rw [pd1L_apply, G0CutC2, map_add, ParabolicC2HolderSpace.spatialFDerivL_const, zero_add,
    hd.2.1, hfun, fderiv_const_add]

omit [FiniteDimensional ℝ E] in
theorem pd2L_G0CutC2_apply {T : ℝ} (hT : 0 < T) (r : Fin A.N) (p q j k : Fin A.n)
    (pt : slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) :
    pd2L hT p q (A.G0CutC2 hT r j k) pt =
      fderiv ℝ (fderiv ℝ (A.G0Cut r j k)) (pt : ParabolicSpaceTime _).space
        (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) := by
  have hd := ofCompactSupportSmooth_derivs hT (A.contDiff_G0Diff r j k)
    (A.hasCompactSupport_G0Diff r j k) pt
  have hfun : fderiv ℝ (A.G0Cut r j k) = fderiv ℝ (A.G0Diff r j k) := by
    funext z
    have h1 : A.G0Cut r j k = fun z' ↦ (if j = k then (1 : ℝ) else 0) + A.G0Diff r j k z' :=
      funext fun z' ↦ A.G0Cut_eq_const_add_G0Diff r j k z'
    rw [h1, fderiv_const_add]
  rw [pd2L_apply, G0CutC2, map_add, ParabolicC2HolderSpace.spatialSecondFDerivL_const, zero_add,
    hd.2.2, hfun]

/-- Linear-in-time initial-jet term `t • H1Cut` in `ParabolicC2HolderSpace`. -/
def linH1C2 {T : ℝ} (hT : 0 < T) (r : Fin A.N) (j k : Fin A.n) :
    ParabolicC2HolderSpace dtAlpha (EuclideanSpace ℝ (Fin A.n)) ℝ hT :=
  mulSmoothC2L (hab := hT) dtAlpha_le_one (A.contDiff_H1Cut r j k)
    (A.hasCompactSupport_H1Cut r j k) (ParabolicC2HolderSpace.linearTime hT)

@[simp]
theorem linH1C2_apply {T : ℝ} (hT : 0 < T) (r : Fin A.N) (j k : Fin A.n)
    (pt : slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) :
    A.linH1C2 hT r j k pt =
      (pt : ParabolicSpaceTime (EuclideanSpace ℝ (Fin A.n))).time *
        A.H1Cut r j k (pt : ParabolicSpaceTime (EuclideanSpace ℝ (Fin A.n))).space := by
  simp [linH1C2, mul_comm]

theorem linH1C2_symm {T : ℝ} (hT : 0 < T) (r : Fin A.N) (j k : Fin A.n) :
    A.linH1C2 hT r j k = A.linH1C2 hT r k j := by
  ext pt; simp [A.H1Cut_symm]

theorem spatialTrace_linH1C2_zero {T : ℝ} (hT : 0 < T) (r : Fin A.N) (j k : Fin A.n) :
    (A.linH1C2 hT r j k).spatialTrace ⟨0, left_mem_Icc.2 hT.le⟩ = 0 := by
  ext z; simp [ParabolicC2HolderSpace.spatialTrace_apply]

theorem timeDerivL_linH1C2 {T : ℝ} (hT : 0 < T) (r : Fin A.N) (j k : Fin A.n) :
    ParabolicC2HolderSpace.timeDerivL (A.linH1C2 hT r j k) =
      HolderSpace.compSlabSpaceL (A.H1CutHolder r j k) := by
  ext pt
  obtain ⟨z, t, rfl⟩ : ∃ z t, slabMk z t = pt := ⟨_, _, slabMk_space_slabTime pt⟩
  rw [HolderSpace.compSlabSpaceL_apply, space_slabMk, A.H1CutHolder_apply]
  have hd := (A.linH1C2 hT r j k).hasTimeDerivWithinAt z t
  have heq : EqOn (ParabolicC2HolderSpace.timeExtension hT.le (A.linH1C2 hT r j k) z)
      (fun τ : ℝ ↦ τ * A.H1Cut r j k z) (Icc 0 T) := fun τ hτ ↦ by
    simp [ParabolicC2HolderSpace.timeExtension_def, Set.projIcc_of_mem hT.le hτ]
  have hd' : HasDerivWithinAt (fun τ : ℝ ↦ τ * A.H1Cut r j k z)
      (A.H1Cut r j k z) (Icc 0 T) t := by
    simpa using (hasDerivWithinAt_id (t : ℝ) (Icc 0 T)).mul_const (A.H1Cut r j k z)
  exact ((hd.congr heq.symm (heq t.2).symm).derivWithin
    (uniqueDiffOn_Icc hT _ t.2)).symm.trans (hd'.derivWithin (uniqueDiffOn_Icc hT _ t.2))

theorem pd2L_linH1C2 {T : ℝ} (hT : 0 < T) (r : Fin A.N) (p q j k : Fin A.n) :
    pd2L hT p q (A.linH1C2 hT r j k) =
      ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (ParabolicC2HolderSpace.linearTime hT) *
        HolderSpace.compSlabSpaceL (A.ddH1CutHolder r p q j k) := by
  ext pt
  obtain ⟨z, t, rfl⟩ : ∃ z t, slabMk z t = pt := ⟨_, _, slabMk_space_slabTime pt⟩
  have hfd_all : ∀ y, ParabolicC2HolderSpace.spatialFDerivL (A.linH1C2 hT r j k) (slabMk y t) =
      (t : ℝ) • fderiv ℝ (A.H1Cut r j k) y := by
    intro y
    have hf : (fun x ↦ A.linH1C2 hT r j k (slabMk x t)) =
        fun x ↦ (t : ℝ) * A.H1Cut r j k x := funext fun x ↦ by simp
    have hd := (A.linH1C2 hT r j k).hasSpatialFDerivAt t y
    rw [hf] at hd
    have hd' : HasFDerivAt (fun x ↦ (t : ℝ) * A.H1Cut r j k x)
        ((t : ℝ) • fderiv ℝ (A.H1Cut r j k) y) y :=
      ((A.contDiff_H1Cut r j k).differentiable (by simp) y).hasFDerivAt.const_mul (t : ℝ)
    exact hd.unique hd'
  have hsd : ParabolicC2HolderSpace.spatialSecondFDerivL (A.linH1C2 hT r j k) (slabMk z t) =
      (t : ℝ) • fderiv ℝ (fderiv ℝ (A.H1Cut r j k)) z := by
    have hf : (fun y ↦ ParabolicC2HolderSpace.spatialFDerivL (A.linH1C2 hT r j k) (slabMk y t)) =
        fun y ↦ (t : ℝ) • fderiv ℝ (A.H1Cut r j k) y := funext hfd_all
    have hd := (A.linH1C2 hT r j k).hasSpatialSecondFDerivAt t z
    rw [hf] at hd
    have hd1 : DifferentiableAt ℝ (fderiv ℝ (A.H1Cut r j k)) z :=
      ((A.contDiff_H1Cut r j k).fderiv_right (m := 1) (by simp)).differentiable (by simp) z
    have hd' : HasFDerivAt (fun y ↦ (t : ℝ) • fderiv ℝ (A.H1Cut r j k) y)
        ((t : ℝ) • fderiv ℝ (fderiv ℝ (A.H1Cut r j k)) z) z :=
      hd1.hasFDerivAt.const_smul (t : ℝ)
    exact hd.unique hd'
  rw [pd2L_apply, hsd]
  simp [HolderSpace.mul_apply, ParabolicC2HolderSpace.valueHolderL_apply,
    HolderSpace.compSlabSpaceL_apply, A.ddH1CutHolder_apply]

/-- Affine base metric `Gbase = G0Cut + t • H1Cut` matching the `t = 0` jet of Ricci–DeTurck. -/
def Gbase {T : ℝ} (hT : 0 < T) (r : Fin A.N) (j k : Fin A.n) :
    ParabolicC2HolderSpace dtAlpha (EuclideanSpace ℝ (Fin A.n)) ℝ hT :=
  A.G0CutC2 hT r j k + A.linH1C2 hT r j k

theorem Gbase_def {T : ℝ} (hT : 0 < T) (r : Fin A.N) (j k : Fin A.n) :
    A.Gbase hT r j k = A.G0CutC2 hT r j k + A.linH1C2 hT r j k := by rfl

theorem Gbase_symm {T : ℝ} (hT : 0 < T) (r : Fin A.N) (j k : Fin A.n) :
    A.Gbase hT r j k = A.Gbase hT r k j := by
  simp only [Gbase, A.G0CutC2_symm, A.linH1C2_symm]

/-- Perturbed extended metric `Gext w = Gbase + recX w` on chart `r`. -/
def Gext {T : ℝ} (hT : 0 < T) (w : A.TensorX hT) (r : Fin A.N) (j k : Fin A.n) :
    ParabolicC2HolderSpace dtAlpha (EuclideanSpace ℝ (Fin A.n)) ℝ hT :=
  A.Gbase hT r j k + A.recX hT w.1 r j k

theorem Gext_def {T : ℝ} (hT : 0 < T) (w : A.TensorX hT) (r : Fin A.N) (j k : Fin A.n) :
    A.Gext hT w r j k = A.Gbase hT r j k + A.recX hT w.1 r j k := by rfl

theorem Gext_symm {T : ℝ} (hT : 0 < T) (w : A.TensorX hT) (r : Fin A.N) (j k : Fin A.n) :
    A.Gext hT w r j k = A.Gext hT w r k j := by
  simp only [Gext, Gbase, A.G0CutC2_symm, A.linH1C2_symm,
    A.recX_symm hT (DeTurckAtlas.TensorX.symm A w)]

/-- Matrix of `HolderSpace` values of `Gext hT w r`. -/
def GextMat {T : ℝ} (hT : 0 < T) (w : A.TensorX hT) (r : Fin A.N) :
    Matrix (Fin A.n) (Fin A.n)
      (HolderSpace dtAlpha (slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) ℝ) :=
  Matrix.of fun j k ↦ ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (A.Gext hT w r j k)

theorem GextMat_entry {T : ℝ} (hT : 0 < T) (w : A.TensorX hT) (r : Fin A.N) (j k : Fin A.n) :
    A.GextMat hT w r j k =
      ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (A.Gext hT w r j k) := by rfl

@[simp]
theorem GextMat_apply {T : ℝ} (hT : 0 < T) (w : A.TensorX hT) (r : Fin A.N) (j k : Fin A.n)
    (pt : slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) :
    A.GextMat hT w r j k pt = A.Gext hT w r j k pt := by
  simp [GextMat]

omit [FiniteDimensional ℝ E] in
theorem norm_valueHolderL_recX_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ} (hT : 0 < T) (u : A.AmbX hT) (s : Fin A.N) (j k : Fin A.n),
      ‖ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (A.recX hT u s j k)‖ ≤
        C * ∑ r : Fin A.N, ∑ a : Fin A.n, ∑ c : Fin A.n,
          ‖ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (u r a c)‖ := by
  let wH (s r : Fin A.N) (a c j k : Fin A.n) :=
    HolderSpace.ofCompactSupportContDiff dtAlpha_le_one
      ((A.contDiff_weight s r a c j k).of_le (by simp))
      (A.hasCompactSupport_weight s r a c j k)
  choose Cp hCp0 hCp using fun r s ↦ A.exists_norm_pullbackYL_le r s
  let C : ℝ := ∑ s : Fin A.N, ∑ r : Fin A.N, ∑ a : Fin A.n, ∑ c : Fin A.n,
    ∑ j : Fin A.n, ∑ k : Fin A.n, ‖wH s r a c j k‖ * Cp r s
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (hCp0 _ _)
  refine ⟨C, hC0, fun {T} hT u s j k ↦ ?_⟩
  have heq : ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (A.recX hT u s j k) =
      ∑ r : Fin A.N, ∑ a : Fin A.n, ∑ c : Fin A.n,
        HolderSpace.compSlabSpaceL (a := 0) (b := T) (wH s r a c j k) *
          A.pullbackYL hT r s (ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (u r a c)) := by
    ext pt
    rw [ParabolicC2HolderSpace.valueHolderL_apply, A.recX_apply]
    simp only [HolderSpace.sum_apply, HolderSpace.mul_apply, HolderSpace.compSlabSpaceL_apply,
      A.pullbackYL_apply, ParabolicC2HolderSpace.valueHolderL_apply, wH,
      HolderSpace.ofCompactSupportContDiff_apply]
  rw [heq]
  have hterm_le (r : Fin A.N) (a c : Fin A.n) :
      ‖HolderSpace.compSlabSpaceL (a := 0) (b := T) (wH s r a c j k) *
          A.pullbackYL hT r s (ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (u r a c))‖ ≤
        C * ‖ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (u r a c)‖ := by
    have h1 : ‖HolderSpace.compSlabSpaceL (a := 0) (b := T) (wH s r a c j k)‖ ≤
        ‖wH s r a c j k‖ :=
      HolderSpace.norm_compSlabSpaceL_apply_le_stationary _
    have h2 : ‖A.pullbackYL hT r s
        (ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (u r a c))‖ ≤
        Cp r s * ‖ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (u r a c)‖ :=
      (A.pullbackYL hT r s).le_of_opNorm_le (hCp r s hT) _
    have hC_ge : ‖wH s r a c j k‖ * Cp r s ≤ C := by
      have hnn : ∀ s' r' a' c' j' k', 0 ≤ ‖wH s' r' a' c' j' k'‖ * Cp r' s' := fun _ _ _ _ _ _ ↦
        mul_nonneg (norm_nonneg _) (hCp0 _ _)
      exact (Finset.single_le_sum (fun k' _ ↦ hnn s r a c j k') (Finset.mem_univ k)).trans <|
        (Finset.single_le_sum (fun j' _ ↦ Finset.sum_nonneg fun k' _ ↦ hnn s r a c j' k')
          (Finset.mem_univ j)).trans <|
        (Finset.single_le_sum (fun c' _ ↦ Finset.sum_nonneg fun j' _ ↦
          Finset.sum_nonneg fun k' _ ↦ hnn s r a c' j' k') (Finset.mem_univ c)).trans <|
        (Finset.single_le_sum (fun a' _ ↦ Finset.sum_nonneg fun c' _ ↦
          Finset.sum_nonneg fun j' _ ↦ Finset.sum_nonneg fun k' _ ↦ hnn s r a' c' j' k')
          (Finset.mem_univ a)).trans <|
        (Finset.single_le_sum (fun r' _ ↦ Finset.sum_nonneg fun a' _ ↦
          Finset.sum_nonneg fun c' _ ↦ Finset.sum_nonneg fun j' _ ↦
          Finset.sum_nonneg fun k' _ ↦ hnn s r' a' c' j' k') (Finset.mem_univ r)).trans <|
        Finset.single_le_sum (fun s' _ ↦ Finset.sum_nonneg fun r' _ ↦
          Finset.sum_nonneg fun a' _ ↦ Finset.sum_nonneg fun c' _ ↦
          Finset.sum_nonneg fun j' _ ↦ Finset.sum_nonneg fun k' _ ↦ hnn s' r' a' c' j' k')
          (Finset.mem_univ s)
    calc _ ≤ ‖HolderSpace.compSlabSpaceL (a := 0) (b := T) (wH s r a c j k)‖ *
            ‖A.pullbackYL hT r s
              (ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (u r a c))‖ := norm_mul_le _ _
      _ ≤ ‖wH s r a c j k‖ *
            (Cp r s * ‖ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (u r a c)‖) :=
          mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)
      _ = (‖wH s r a c j k‖ * Cp r s) *
            ‖ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (u r a c)‖ := by ring
      _ ≤ C * ‖ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (u r a c)‖ :=
          mul_le_mul_of_nonneg_right hC_ge (norm_nonneg _)
  calc ‖∑ r : Fin A.N, ∑ a : Fin A.n, ∑ c : Fin A.n,
        HolderSpace.compSlabSpaceL (wH s r a c j k) *
          A.pullbackYL hT r s (ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (u r a c))‖
      ≤ ∑ r : Fin A.N, ∑ a : Fin A.n, ∑ c : Fin A.n,
          ‖HolderSpace.compSlabSpaceL (wH s r a c j k) *
            A.pullbackYL hT r s (ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (u r a c))‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _))
    _ ≤ ∑ r : Fin A.N, ∑ a : Fin A.n, ∑ c : Fin A.n,
          C * ‖ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (u r a c)‖ :=
        Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun a _ ↦
          Finset.sum_le_sum fun c _ ↦ hterm_le r a c
    _ = C * ∑ r : Fin A.N, ∑ a : Fin A.n, ∑ c : Fin A.n,
          ‖ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (u r a c)‖ := by
        simp_rw [Finset.mul_sum]

theorem exists_tDet :
    ∃ (tDet cPd cDet : ℝ), 0 < tDet ∧ tDet ≤ 1 ∧ 0 < cPd ∧ 0 < cDet ∧
      ∀ {T : ℝ} (hT : 0 < T), T ≤ tDet →
        ∀ {w : A.TensorX hT}, ‖w‖ ≤ 1 → ∀ (r : Fin A.N)
          (pt : slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T),
          (∀ ξ : EuclideanSpace ℝ (Fin A.n),
            cPd * ‖ξ‖ ^ 2 ≤ (Matrix.of fun j k ↦ A.Gext hT w r j k pt).toQuadraticForm' ξ) ∧
          cDet ≤ (A.GextMat hT w r).det pt := by
  obtain ⟨cPd₀, cDet₀, hcPd₀, hcDet₀, hG0⟩ := A.exists_G0Cut_posDef_and_det
  obtain ⟨Cval, hCval0, hCval⟩ := A.norm_valueHolderL_recX_le
  let G0H (r : Fin A.N) (j k : Fin A.n) : HolderSpace dtAlpha (EuclideanSpace ℝ (Fin A.n)) ℝ :=
    HolderSpace.const (if j = k then (1 : ℝ) else 0) +
      HolderSpace.ofCompactSupportContDiff dtAlpha_le_one
        ((A.contDiff_G0Diff r j k).of_le (by simp)) (A.hasCompactSupport_G0Diff r j k)
  have hG0H_apply (r : Fin A.N) (j k : Fin A.n) (z : EuclideanSpace ℝ (Fin A.n)) :
      G0H r j k z = A.G0Cut r j k z := by
    simp [G0H, A.G0Cut_eq_const_add_G0Diff]
  let MG : ℝ := 1 + ∑ r : Fin A.N, ∑ j : Fin A.n, ∑ k : Fin A.n, ‖G0H r j k‖
  have hMG1 : 1 ≤ MG := by
    have : 0 ≤ ∑ r : Fin A.N, ∑ j : Fin A.n, ∑ k : Fin A.n, ‖G0H r j k‖ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  have hG0_le (r : Fin A.N) (j k : Fin A.n) (z : EuclideanSpace ℝ (Fin A.n)) :
      |A.G0Cut r j k z| ≤ MG := by
    have h1 : |A.G0Cut r j k z| ≤ ‖G0H r j k‖ := by
      rw [← hG0H_apply r j k z, ← Real.norm_eq_abs]; exact HolderSpace.norm_apply_le _ _
    have h2 : ‖G0H r j k‖ ≤ ∑ r' : Fin A.N, ∑ j' : Fin A.n, ∑ k' : Fin A.n, ‖G0H r' j' k'‖ :=
      (Finset.single_le_sum (fun k' _ ↦ norm_nonneg _) (Finset.mem_univ k)).trans <|
      (Finset.single_le_sum (fun j' _ ↦ Finset.sum_nonneg fun k' _ ↦ norm_nonneg _)
        (Finset.mem_univ j)).trans <|
      Finset.single_le_sum (fun r' _ ↦ Finset.sum_nonneg fun j' _ ↦
        Finset.sum_nonneg fun k' _ ↦ norm_nonneg _) (Finset.mem_univ r)
    linarith
  let MH : ℝ := 1 + ∑ r : Fin A.N, ∑ j : Fin A.n, ∑ k : Fin A.n, ‖A.H1CutHolder r j k‖
  have hMH_pos : 0 < MH := by
    have : 0 ≤ ∑ r : Fin A.N, ∑ j : Fin A.n, ∑ k : Fin A.n, ‖A.H1CutHolder r j k‖ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  have hH1_le (r : Fin A.N) (j k : Fin A.n) (z : EuclideanSpace ℝ (Fin A.n)) :
      |A.H1Cut r j k z| ≤ MH := by
    have h1 : |A.H1Cut r j k z| ≤ ‖A.H1CutHolder r j k‖ := by
      rw [← A.H1CutHolder_apply r j k z, ← Real.norm_eq_abs]; exact HolderSpace.norm_apply_le _ _
    have h2 : ‖A.H1CutHolder r j k‖ ≤
        ∑ r' : Fin A.N, ∑ j' : Fin A.n, ∑ k' : Fin A.n, ‖A.H1CutHolder r' j' k'‖ :=
      (Finset.single_le_sum (fun k' _ ↦ norm_nonneg _) (Finset.mem_univ k)).trans <|
      (Finset.single_le_sum (fun j' _ ↦ Finset.sum_nonneg fun k' _ ↦ norm_nonneg _)
        (Finset.mem_univ j)).trans <|
      Finset.single_le_sum (fun r' _ ↦ Finset.sum_nonneg fun j' _ ↦
        Finset.sum_nonneg fun k' _ ↦ norm_nonneg _) (Finset.mem_univ r)
    linarith
  let Bdet : ℝ := MG + 1
  have hBdet1 : 1 ≤ Bdet := by linarith
  let D₀ : ℝ := min 1 (min (cPd₀ / (2 * ((A.n : ℝ) ^ 2 + 1)))
    (cDet₀ / (2 * ((A.n.factorial : ℝ) * (A.n : ℝ) * Bdet ^ A.n + 1))))
  have hD₀_pos : 0 < D₀ := by
    have h1 : 0 < cPd₀ / (2 * ((A.n : ℝ) ^ 2 + 1)) := by positivity
    have h2 : 0 < cDet₀ / (2 * ((A.n.factorial : ℝ) * (A.n : ℝ) * Bdet ^ A.n + 1)) := by positivity
    exact lt_min zero_lt_one (lt_min h1 h2)
  have hD₀_le1 : D₀ ≤ 1 := min_le_left _ _
  let Krec : ℝ := (Cval + 1) * ((A.N : ℝ) * (A.n : ℝ) * (A.n : ℝ) + 1)
  have hKrec_pos : 0 < Krec := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := ParabolicC2HolderSpace.exists_small_time_lower_order_le
    (E := EuclideanSpace ℝ (Fin A.n)) (F := ℝ) dtAlpha_lt_one
    (η := D₀ / (2 * Krec)) (by positivity)
  let tDet : ℝ := min 1 (min δ (D₀ / (2 * MH)))
  have htDet_pos : 0 < tDet := lt_min zero_lt_one (lt_min hδ_pos (by positivity))
  have htDet_le1 : tDet ≤ 1 := min_le_left _ _
  refine ⟨tDet, cPd₀ / 2, cDet₀ / 2, htDet_pos, htDet_le1, by positivity, by positivity,
    fun {T} hT hTd {w} hw r pt ↦ ?_⟩
  have hTδ : T - 0 ≤ δ := by
    have : T ≤ δ := hTd.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hTMH : T * MH ≤ D₀ / 2 := by
    have h1 : T ≤ D₀ / (2 * MH) := hTd.trans ((min_le_right _ _).trans (min_le_right _ _))
    calc T * MH ≤ (D₀ / (2 * MH)) * MH := mul_le_mul_of_nonneg_right h1 hMH_pos.le
      _ = D₀ / 2 := by field_simp [hMH_pos.ne']
  have hdiff (j k : Fin A.n) :
      |A.Gext hT w r j k pt - A.G0Cut r j k (pt : ParabolicSpaceTime _).space| ≤ D₀ := by
    have hsplit : A.Gext hT w r j k pt -
        A.G0Cut r j k (pt : ParabolicSpaceTime (EuclideanSpace ℝ (Fin A.n))).space =
        (pt : ParabolicSpaceTime (EuclideanSpace ℝ (Fin A.n))).time *
            A.H1Cut r j k (pt : ParabolicSpaceTime (EuclideanSpace ℝ (Fin A.n))).space +
          A.recX hT w.1 r j k pt := by
      simp only [Gext, Gbase, ParabolicC2HolderSpace.add_apply, A.G0CutC2_apply, A.linH1C2_apply]
      ring
    rw [hsplit]
    have ht_mem := mem_slab.mp pt.2
    have hlin : |(pt : ParabolicSpaceTime (EuclideanSpace ℝ (Fin A.n))).time *
        A.H1Cut r j k (pt : ParabolicSpaceTime (EuclideanSpace ℝ (Fin A.n))).space| ≤ D₀ / 2 := by
      rw [abs_mul, abs_of_nonneg ht_mem.1]
      exact (mul_le_mul ht_mem.2 (hH1_le r j k _) (abs_nonneg _) hT.le).trans hTMH
    have hrec_lo (s : Fin A.N) (a c : Fin A.n) :
        ‖ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (w.1 s a c)‖ ≤ D₀ / (2 * Krec) := by
      have hw_le : ‖w.1 s a c‖ ≤ 1 := by
        have h1 : ‖w.1 s a c‖ ≤ ‖w.1‖ :=
          ((norm_le_pi_norm (w.1 s a) c).trans (norm_le_pi_norm (w.1 s) a)).trans
            (norm_le_pi_norm w.1 s)
        rw [A.norm_tensorX_val w] at h1
        exact h1.trans hw
      have hlo := hδ hTδ (w.1 s a c) (DeTurckAtlas.TensorX.spatialTrace_zero A w s a c)
      have hnn : 0 ≤ ‖ParabolicC2HolderSpace.spatialFDerivHolderL dtAlpha_le_one (w.1 s a c)‖ :=
        norm_nonneg _
      have hval_le : ‖ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (w.1 s a c)‖ ≤
          (D₀ / (2 * Krec)) * ‖w.1 s a c‖ := by linarith
      exact hval_le.trans ((mul_le_mul_of_nonneg_left hw_le (by positivity)).trans_eq (mul_one _))
    have hrec_abs : |A.recX hT w.1 r j k pt| ≤ D₀ / 2 := by
      have h1 : |A.recX hT w.1 r j k pt| ≤
          ‖ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (A.recX hT w.1 r j k)‖ := by
        rw [← Real.norm_eq_abs, ← ParabolicC2HolderSpace.valueHolderL_apply dtAlpha_le_one]
        exact HolderSpace.norm_apply_le _ _
      have h2 := hCval hT w.1 r j k
      have hsum : ∑ s : Fin A.N, ∑ a : Fin A.n, ∑ c : Fin A.n,
            ‖ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (w.1 s a c)‖ ≤
          ((A.N : ℝ) * (A.n : ℝ) * (A.n : ℝ)) * (D₀ / (2 * Krec)) := by
        calc _ ≤ ∑ _s : Fin A.N, ∑ _a : Fin A.n, ∑ _c : Fin A.n, D₀ / (2 * Krec) :=
              Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a _ ↦
                Finset.sum_le_sum fun c _ ↦ hrec_lo s a c
          _ = ((A.N : ℝ) * (A.n : ℝ) * (A.n : ℝ)) * (D₀ / (2 * Krec)) := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
      have hCK : Cval * ((A.N : ℝ) * (A.n : ℝ) * (A.n : ℝ)) ≤ Krec := by
        have h1' : Cval ≤ Cval + 1 := le_add_of_nonneg_right zero_le_one
        have h2' : (A.N : ℝ) * (A.n : ℝ) * (A.n : ℝ) ≤ (A.N : ℝ) * (A.n : ℝ) * (A.n : ℝ) + 1 :=
          le_add_of_nonneg_right zero_le_one
        exact mul_le_mul h1' h2' (by positivity) (by positivity)
      calc |A.recX hT w.1 r j k pt|
          ≤ Cval * (((A.N : ℝ) * (A.n : ℝ) * (A.n : ℝ)) * (D₀ / (2 * Krec))) :=
            h1.trans (h2.trans (mul_le_mul_of_nonneg_left hsum hCval0))
        _ = (Cval * ((A.N : ℝ) * (A.n : ℝ) * (A.n : ℝ))) * (D₀ / (2 * Krec)) := by ring
        _ ≤ Krec * (D₀ / (2 * Krec)) := mul_le_mul_of_nonneg_right hCK (by positivity)
        _ = D₀ / 2 := by field_simp [hKrec_pos.ne']
    exact (abs_add_le _ _).trans (by linarith)
  constructor
  · intro ξ
    have hq := abs_quadraticForm'_sub_le (Matrix.of fun j k ↦ A.Gext hT w r j k pt)
      (Matrix.of fun j k ↦ A.G0Cut r j k (pt : ParabolicSpaceTime _).space) hD₀_pos.le
      (fun j k ↦ by simpa using hdiff j k) ξ
    have hD_pd : (A.n : ℝ) ^ 2 * D₀ ≤ cPd₀ / 2 := by
      have h1 : D₀ ≤ cPd₀ / (2 * ((A.n : ℝ) ^ 2 + 1)) :=
        (min_le_right _ _).trans (min_le_left _ _)
      have h2 : (A.n : ℝ) ^ 2 ≤ (A.n : ℝ) ^ 2 + 1 := le_add_of_nonneg_right zero_le_one
      have hpos : (0 : ℝ) < (A.n : ℝ) ^ 2 + 1 := by positivity
      calc (A.n : ℝ) ^ 2 * D₀
          ≤ ((A.n : ℝ) ^ 2 + 1) * (cPd₀ / (2 * ((A.n : ℝ) ^ 2 + 1))) :=
            mul_le_mul h2 h1 hD₀_pos.le hpos.le
        _ = cPd₀ / 2 := by field_simp [hpos.ne']
    have hq0 := (hG0 r (pt : ParabolicSpaceTime _).space).1 ξ
    have habs : (Matrix.of fun j k ↦ A.G0Cut r j k
        (pt : ParabolicSpaceTime _).space).toQuadraticForm' ξ -
        (Matrix.of fun j k ↦ A.Gext hT w r j k pt).toQuadraticForm' ξ ≤
        (A.n : ℝ) ^ 2 * D₀ * ‖ξ‖ ^ 2 := by
      rw [abs_sub_comm] at hq
      exact (le_abs_self _).trans hq
    have hmul : (A.n : ℝ) ^ 2 * D₀ * ‖ξ‖ ^ 2 ≤ (cPd₀ / 2) * ‖ξ‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hD_pd (sq_nonneg _)
    linarith
  · have hdet_eq : (A.GextMat hT w r).det pt =
        (Matrix.of fun j k ↦ A.Gext hT w r j k pt).det := by
      have hm := (HolderSpace.evalA pt).toRingHom.map_det (A.GextMat hT w r)
      rw [← HolderSpace.evalA_apply pt (A.GextMat hT w r).det]
      have hcoe : HolderSpace.evalA pt (A.GextMat hT w r).det =
          (HolderSpace.evalA pt).toRingHom (A.GextMat hT w r).det := rfl
      rw [hcoe, hm]
      refine congrArg Matrix.det ?_
      ext j k; simp [RingHom.mapMatrix_apply, GextMat, HolderSpace.evalA_apply]
    rw [hdet_eq]
    have h1 (j k : Fin A.n) : |A.Gext hT w r j k pt| ≤ Bdet := by
      have hd := hdiff j k
      have hg := hG0_le r j k (pt : ParabolicSpaceTime _).space
      have htri : |A.Gext hT w r j k pt| ≤
          |A.Gext hT w r j k pt - A.G0Cut r j k (pt : ParabolicSpaceTime _).space| +
            |A.G0Cut r j k (pt : ParabolicSpaceTime _).space| := by
        simpa [sub_add_cancel] using abs_add_le
          (A.Gext hT w r j k pt - A.G0Cut r j k (pt : ParabolicSpaceTime _).space)
          (A.G0Cut r j k (pt : ParabolicSpaceTime _).space)
      linarith
    have h2 (j k : Fin A.n) : |A.G0Cut r j k (pt : ParabolicSpaceTime _).space| ≤ Bdet := by
      linarith [hG0_le r j k (pt : ParabolicSpaceTime _).space]
    have hd := abs_det_sub_det_le (Matrix.of fun j k ↦ A.Gext hT w r j k pt)
      (Matrix.of fun j k ↦ A.G0Cut r j k (pt : ParabolicSpaceTime _).space) hBdet1 hD₀_pos.le
      (fun j k ↦ by simpa using h1 j k) (fun j k ↦ by simpa using h2 j k)
      (fun j k ↦ by simpa using hdiff j k)
    have hD_det : (A.n.factorial : ℝ) * (A.n : ℝ) * Bdet ^ A.n * D₀ ≤ cDet₀ / 2 := by
      have h1' : D₀ ≤ cDet₀ / (2 * ((A.n.factorial : ℝ) * (A.n : ℝ) * Bdet ^ A.n + 1)) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have h2' : (A.n.factorial : ℝ) * (A.n : ℝ) * Bdet ^ A.n ≤
          (A.n.factorial : ℝ) * (A.n : ℝ) * Bdet ^ A.n + 1 :=
        le_add_of_nonneg_right zero_le_one
      have hpos : (0 : ℝ) < (A.n.factorial : ℝ) * (A.n : ℝ) * Bdet ^ A.n + 1 := by positivity
      calc (A.n.factorial : ℝ) * (A.n : ℝ) * Bdet ^ A.n * D₀
          ≤ ((A.n.factorial : ℝ) * (A.n : ℝ) * Bdet ^ A.n + 1) *
              (cDet₀ / (2 * ((A.n.factorial : ℝ) * (A.n : ℝ) * Bdet ^ A.n + 1))) :=
            mul_le_mul h2' h1' hD₀_pos.le hpos.le
        _ = cDet₀ / 2 := by field_simp [hpos.ne']
    have hdet0 := (hG0 r (pt : ParabolicSpaceTime _).space).2
    have habs : (Matrix.of fun j k ↦ A.G0Cut r j k (pt : ParabolicSpaceTime _).space).det -
        (Matrix.of fun j k ↦ A.Gext hT w r j k pt).det ≤
        (A.n.factorial : ℝ) * (A.n : ℝ) * Bdet ^ A.n * D₀ := by
      rw [abs_sub_comm] at hd
      exact (le_abs_self _).trans hd
    linarith

/-- Small-time horizon `tDet ∈ (0, 1]` on which `Gext w` stays uniformly positive-definite
with uniformly bounded-below determinant for all `‖w‖ ≤ 1`. -/
def tDet : ℝ := Classical.choose A.exists_tDet

/-- Uniform positive-definiteness constant `cPd > 0` of `Gext w` for `T ≤ tDet`, `‖w‖ ≤ 1`. -/
def cPd : ℝ := Classical.choose (Classical.choose_spec A.exists_tDet)

/-- Uniform determinant lower bound `cDet > 0` of `Gext w` for `T ≤ tDet`, `‖w‖ ≤ 1`. -/
def cDet : ℝ := Classical.choose (Classical.choose_spec (Classical.choose_spec A.exists_tDet))

theorem tDet_pos : 0 < A.tDet :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec A.exists_tDet))).1

theorem tDet_le_one : A.tDet ≤ 1 :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec A.exists_tDet))).2.1

theorem cPd_pos : 0 < A.cPd :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec A.exists_tDet))).2.2.1

theorem cDet_pos : 0 < A.cDet :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec A.exists_tDet))).2.2.2.1

theorem cPd_le_Gext_quadraticForm {T : ℝ} (hT : 0 < T) (hTd : T ≤ A.tDet)
    {w : A.TensorX hT} (hw : ‖w‖ ≤ 1) (r : Fin A.N)
    (pt : slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) (ξ : EuclideanSpace ℝ (Fin A.n)) :
    A.cPd * ‖ξ‖ ^ 2 ≤ (Matrix.of fun j k ↦ A.Gext hT w r j k pt).toQuadraticForm' ξ :=
  ((Classical.choose_spec (Classical.choose_spec (Classical.choose_spec A.exists_tDet))).2.2.2.2
    hT hTd hw r pt).1 ξ

theorem cDet_le_GextMat_det {T : ℝ} (hT : 0 < T) (hTd : T ≤ A.tDet)
    {w : A.TensorX hT} (hw : ‖w‖ ≤ 1) (r : Fin A.N)
    (pt : slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) :
    A.cDet ≤ (A.GextMat hT w r).det pt :=
  ((Classical.choose_spec (Classical.choose_spec (Classical.choose_spec A.exists_tDet))).2.2.2.2
    hT hTd hw r pt).2

/-- Matrix inverse `(Gext hT w r)⁻¹` in `HolderSpace`, well-defined for `T ≤ tDet`, `‖w‖ ≤ 1`. -/
def GextInv {T : ℝ} (hT : 0 < T) (hTd : T ≤ A.tDet) {w : A.TensorX hT} (hw : ‖w‖ ≤ 1)
    (r : Fin A.N) :
    Matrix (Fin A.n) (Fin A.n)
      (HolderSpace dtAlpha (slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) ℝ) :=
  HolderSpace.matrixInv (A.GextMat hT w r) A.cDet_pos (A.cDet_le_GextMat_det hT hTd hw r)

theorem GextInv_def {T : ℝ} (hT : 0 < T) (hTd : T ≤ A.tDet) {w : A.TensorX hT} (hw : ‖w‖ ≤ 1)
    (r : Fin A.N) :
    A.GextInv hT hTd hw r =
      HolderSpace.matrixInv (A.GextMat hT w r) A.cDet_pos (A.cDet_le_GextMat_det hT hTd hw r) := by
  rfl

theorem GextInv_apply {T : ℝ} (hT : 0 < T) (hTd : T ≤ A.tDet) {w : A.TensorX hT} (hw : ‖w‖ ≤ 1)
    (r : Fin A.N) (p q : Fin A.n) (pt : slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) :
    A.GextInv hT hTd hw r p q pt = (Matrix.of fun j k ↦ A.Gext hT w r j k pt)⁻¹ p q := by
  rw [GextInv, HolderSpace.matrixInv_apply]
  refine congrArg (fun M : Matrix (Fin A.n) (Fin A.n) ℝ ↦ M⁻¹ p q) ?_
  ext j k; simp

end DeTurckAtlas

end AtlasOperator

end OperatorSection

end TauCeti.Manifold
