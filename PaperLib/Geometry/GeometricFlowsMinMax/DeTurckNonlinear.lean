module

public import PaperLib.Geometry.GeometricFlowsMinMax.DeTurckOperator

import PaperLib.Analysis.ParabolicEllipticSchauder.CauchyProblem.Forward

/-!
# Nonlinear Ricci–DeTurck Operator

On the finite smooth atlas `DeTurckAtlas I M g₀`, this module builds:
1. Smooth compactly supported background Christoffel cutoffs `Γ0Cut` and `dΓ0Cut` matching the
   background jet in `deTurckLowerOrder` wherever `ζ r = 1`.
2. The chartwise nonlinear remainder `Nraw`, the glued global nonlinear operator
   `Nop : closedBall 0 1 → A.TensorY hT`, and the geometric Ricci–DeTurck residual `Rgeom`
   satisfying `(A.L0 hT w - A.Nop hT hTd w hw).1 = A.glueYRaw hT (A.Rgeom hT hTd w hw)`.
3. Uniform derivative estimates for `recX` (`norm_pd2L_recX_le`, `norm_pd1L_recX_le`),
   `HolderSpace` derivative representations for `G0CutC2` and `linH1C2`, the time-independent
   matrix inverse `G0CutInv`, and `ψSlab` cancellation identities including
   `ψSlab_mul_G0CutInv_sub_a0Slab_eq_zero` and `ψSlab_mul_N0AtZero_eq_zero`.
-/

public noncomputable section

open Bundle CovariantDerivative Set Filter Topology Module TauCeti ParabolicSpaceTime
open scoped NNReal ENNReal BoundedContinuousFunction ContDiff Manifold Matrix

namespace TauCeti.Manifold

section NonlinearSection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M]

namespace DeTurckAtlas

variable {g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
  (A : DeTurckAtlas I M g₀)

/-! ### 1. Polymorphic Helper and Background Christoffel Cutoffs -/

private theorem apply_norm_le_of_opNorm_le {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : X →L[ℝ] Y) {C : ℝ} (hL : ‖L‖ ≤ C) (x : X) :
    ‖L x‖ ≤ C * ‖x‖ :=
  L.le_of_opNorm_le hL x

private theorem euclideanSpace_eq_sum_single {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ α : Fin n, v α • EuclideanSpace.single α (1 : ℝ) := by
  ext β
  have hsum : (∑ α : Fin n, v α • EuclideanSpace.single α (1 : ℝ)) β =
      ∑ α : Fin n, (v α • EuclideanSpace.single α (1 : ℝ)) β := by
    induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, PiLp.add_apply, ih]
  rw [hsum]
  simp [PiLp.single_apply]

/-- First coordinate derivative `∂_m (g₀)_{ac}` in chart `r`. -/
def dG0Fn (r : Fin A.N) (z : EuclideanSpace ℝ (Fin A.n)) (m a c : Fin A.n) : ℝ :=
  fderiv ℝ (fun z' ↦ g₀.toNondegenerateMetric.chartMetric (A.pts r) z' (A.b a) (A.b c))
    (A.eE.symm z) (A.b m)

/-- Second coordinate derivative `∂_m ∂_p (g₀)_{ac}` in chart `r`. -/
def ddG0Fn (r : Fin A.N) (z : EuclideanSpace ℝ (Fin A.n)) (m p a c : Fin A.n) : ℝ :=
  fderiv ℝ (fun z' ↦ fderiv ℝ (fun z'' ↦
    g₀.toNondegenerateMetric.chartMetric (A.pts r) z'' (A.b a) (A.b c)) z' (A.b p))
    (A.eE.symm z) (A.b m)

/-- Background Christoffel symbol `(Γ₀)^l_{pq}` in chart `r`. -/
def Γ0Fn (r : Fin A.N) (z : EuclideanSpace ℝ (Fin A.n)) (p q l : Fin A.n) : ℝ :=
  christoffelOfJet (A.G₀Mat r z) (A.dG0Fn r z) p q l

/-- Coordinate derivative `∂_m (Γ₀)^l_{pq}` of background Christoffel symbols in chart `r`. -/
def dΓ0Fn (r : Fin A.N) (z : EuclideanSpace ℝ (Fin A.n)) (m p q l : Fin A.n) : ℝ :=
  christoffelDerivOfJet (A.G₀Mat r z) (A.dG0Fn r z) (A.ddG0Fn r z) m p q l

theorem contDiffOn_dG0Fn (r : Fin A.N) (m a c : Fin A.n) :
    ContDiffOn ℝ ∞ (fun z ↦ A.dG0Fn r z m a c) (A.V r) := by
  let U := (extChartAt I (A.pts r)).target
  have hU : IsOpen U := isOpen_extChartAt_target (A.pts r)
  have hG : ContDiffOn ℝ ∞
      (fun w : E ↦ g₀.toNondegenerateMetric.chartMetric (A.pts r) w (A.b a) (A.b c)) U :=
    ((g₀.toNondegenerateMetric.contDiffOn_chartMetric (A.pts r)).clm_apply
      contDiffOn_const).clm_apply contDiffOn_const
  have hd : ContDiffOn ℝ ∞
      (fun w : E ↦ fderiv ℝ (fun z' ↦
        g₀.toNondegenerateMetric.chartMetric (A.pts r) z' (A.b a) (A.b c)) w (A.b m)) U := by
    refine ((hG.fderivWithin hU.uniqueDiffOn (m := ∞) (by simp)).clm_apply
      (contDiffOn_const (c := A.b m))).congr fun w hw ↦ ?_
    rw [fderivWithin_of_isOpen hU hw]
  exact hd.comp A.eE.symm.contDiff.contDiffOn fun z hz ↦ A.mem_V_iff.1 hz

theorem contDiffOn_ddG0Fn (r : Fin A.N) (m p a c : Fin A.n) :
    ContDiffOn ℝ ∞ (fun z ↦ A.ddG0Fn r z m p a c) (A.V r) := by
  let U := (extChartAt I (A.pts r)).target
  have hU : IsOpen U := isOpen_extChartAt_target (A.pts r)
  have hG : ContDiffOn ℝ ∞
      (fun w : E ↦ g₀.toNondegenerateMetric.chartMetric (A.pts r) w (A.b a) (A.b c)) U :=
    ((g₀.toNondegenerateMetric.contDiffOn_chartMetric (A.pts r)).clm_apply
      contDiffOn_const).clm_apply contDiffOn_const
  have hd1 : ContDiffOn ℝ ∞
      (fun w : E ↦ fderiv ℝ (fun z' ↦
        g₀.toNondegenerateMetric.chartMetric (A.pts r) z' (A.b a) (A.b c)) w (A.b p)) U := by
    refine ((hG.fderivWithin hU.uniqueDiffOn (m := ∞) (by simp)).clm_apply
      (contDiffOn_const (c := A.b p))).congr fun w hw ↦ ?_
    rw [fderivWithin_of_isOpen hU hw]
  have hd2 : ContDiffOn ℝ ∞
      (fun w : E ↦ fderiv ℝ (fun z' ↦ fderiv ℝ (fun z'' ↦
        g₀.toNondegenerateMetric.chartMetric (A.pts r) z'' (A.b a) (A.b c)) z' (A.b p))
        w (A.b m)) U := by
    refine ((hd1.fderivWithin hU.uniqueDiffOn (m := ∞) (by simp)).clm_apply
      (contDiffOn_const (c := A.b m))).congr fun w hw ↦ ?_
    rw [fderivWithin_of_isOpen hU hw]
  exact hd2.comp A.eE.symm.contDiff.contDiffOn fun z hz ↦ A.mem_V_iff.1 hz

theorem contDiffOn_Γ0Fn (r : Fin A.N) (p q l : Fin A.n) :
    ContDiffOn ℝ ∞ (fun z ↦ A.Γ0Fn r z p q l) (A.V r) := by
  simp only [Γ0Fn, christoffelOfJet_def]
  exact contDiffOn_const.mul (ContDiffOn.sum fun s _ ↦
    (A.contDiffOn_G₀Inv r l s).mul
      (((A.contDiffOn_dG0Fn r p q s).add (A.contDiffOn_dG0Fn r q p s)).sub
        (A.contDiffOn_dG0Fn r s p q)))

theorem contDiffOn_dΓ0Fn (r : Fin A.N) (m p q l : Fin A.n) :
    ContDiffOn ℝ ∞ (fun z ↦ A.dΓ0Fn r z m p q l) (A.V r) := by
  simp only [dΓ0Fn, christoffelDerivOfJet_def, christoffelOfJet_def]
  exact ContDiffOn.sum fun s _ ↦ (A.contDiffOn_G₀Inv r l s).mul
    ((contDiffOn_const.mul (((A.contDiffOn_ddG0Fn r m p q s).add
        (A.contDiffOn_ddG0Fn r m q p s)).sub (A.contDiffOn_ddG0Fn r m s p q))).sub
      (ContDiffOn.sum fun u _ ↦ (A.contDiffOn_dG0Fn r m u s).mul
        (contDiffOn_const.mul (ContDiffOn.sum fun v _ ↦
          (A.contDiffOn_G₀Inv r u v).mul
            (((A.contDiffOn_dG0Fn r p q v).add (A.contDiffOn_dG0Fn r q p v)).sub
              (A.contDiffOn_dG0Fn r v p q))))))

/-- Smooth compactly supported cutoff of background Christoffel symbols `Γ₀` on chart `r`. -/
def Γ0Cut (r : Fin A.N) (p q l : Fin A.n) (z : EuclideanSpace ℝ (Fin A.n)) : ℝ :=
  (A.V r).indicator (fun z' ↦ A.ζ r z' * A.Γ0Fn r z' p q l) z

/-- Smooth compactly supported cutoff of `∂_m Γ₀` on chart `r`. -/
def dΓ0Cut (r : Fin A.N) (m p q l : Fin A.n) (z : EuclideanSpace ℝ (Fin A.n)) : ℝ :=
  (A.V r).indicator (fun z' ↦ A.ζ r z' * A.dΓ0Fn r z' m p q l) z

theorem Γ0Cut_eq_Γ0Fn_of_ζ_eq_one {r : Fin A.N} {z : EuclideanSpace ℝ (Fin A.n)}
    (hζ : A.ζ r z = 1) (p q l : Fin A.n) :
    A.Γ0Cut r p q l z = A.Γ0Fn r z p q l := by
  have hz : z ∈ A.V r :=
    A.mem_V_of_mem_tsupport_ζ (subset_tsupport _ (by simp [Function.mem_support, hζ]))
  simp [Γ0Cut, hz, hζ]

theorem dΓ0Cut_eq_dΓ0Fn_of_ζ_eq_one {r : Fin A.N} {z : EuclideanSpace ℝ (Fin A.n)}
    (hζ : A.ζ r z = 1) (m p q l : Fin A.n) :
    A.dΓ0Cut r m p q l z = A.dΓ0Fn r z m p q l := by
  have hz : z ∈ A.V r :=
    A.mem_V_of_mem_tsupport_ζ (subset_tsupport _ (by simp [Function.mem_support, hζ]))
  simp [dΓ0Cut, hz, hζ]

theorem contDiff_Γ0Cut (r : Fin A.N) (p q l : Fin A.n) :
    ContDiff ℝ ∞ (A.Γ0Cut r p q l) := by
  have h1 : ContDiffOn ℝ ∞ ((A.V r).indicator (fun z ↦ A.Γ0Fn r z p q l)) (A.V r) :=
    (A.contDiffOn_Γ0Fn r p q l).congr fun z hz ↦ Set.indicator_of_mem hz _
  have h2 := h1.contDiff_smul_of_tsupport_subset (A.isOpen_V r) (A.hζ_cd r).contDiffOn
    (fun _ h ↦ A.mem_V_of_mem_tsupport_ζ h)
  have heq : A.Γ0Cut r p q l = fun z ↦
      A.ζ r z * (A.V r).indicator (fun z' ↦ A.Γ0Fn r z' p q l) z := by
    funext z; by_cases h : z ∈ A.V r <;> simp [Γ0Cut, h]
  rw [heq]; exact h2

theorem hasCompactSupport_Γ0Cut (r : Fin A.N) (p q l : Fin A.n) :
    HasCompactSupport (A.Γ0Cut r p q l) :=
  (A.hζ_supp r).of_isClosed_subset (isClosed_tsupport _) (closure_mono fun z hz ↦ by
    by_cases hV : z ∈ A.V r
    · simp only [Γ0Cut, Function.mem_support, Set.indicator_of_mem hV] at hz
      exact left_ne_zero_of_mul hz
    · simp only [Γ0Cut, Function.mem_support, Set.indicator_of_notMem hV, ne_eq,
        not_true_eq_false] at hz)

theorem contDiff_dΓ0Cut (r : Fin A.N) (m p q l : Fin A.n) :
    ContDiff ℝ ∞ (A.dΓ0Cut r m p q l) := by
  have h1 : ContDiffOn ℝ ∞ ((A.V r).indicator (fun z ↦ A.dΓ0Fn r z m p q l)) (A.V r) :=
    (A.contDiffOn_dΓ0Fn r m p q l).congr fun z hz ↦ Set.indicator_of_mem hz _
  have h2 := h1.contDiff_smul_of_tsupport_subset (A.isOpen_V r) (A.hζ_cd r).contDiffOn
    (fun _ h ↦ A.mem_V_of_mem_tsupport_ζ h)
  have heq : A.dΓ0Cut r m p q l = fun z ↦
      A.ζ r z * (A.V r).indicator (fun z' ↦ A.dΓ0Fn r z' m p q l) z := by
    funext z; by_cases h : z ∈ A.V r <;> simp [dΓ0Cut, h]
  rw [heq]; exact h2

theorem hasCompactSupport_dΓ0Cut (r : Fin A.N) (m p q l : Fin A.n) :
    HasCompactSupport (A.dΓ0Cut r m p q l) :=
  (A.hζ_supp r).of_isClosed_subset (isClosed_tsupport _) (closure_mono fun z hz ↦ by
    by_cases hV : z ∈ A.V r
    · simp only [dΓ0Cut, Function.mem_support, Set.indicator_of_mem hV] at hz
      exact left_ne_zero_of_mul hz
    · simp only [dΓ0Cut, Function.mem_support, Set.indicator_of_notMem hV, ne_eq,
        not_true_eq_false] at hz)

/-- Spatial `HolderSpace` lift of `Γ0Cut`. -/
def Γ0CutHolder (r : Fin A.N) (p q l : Fin A.n) :
    HolderSpace dtAlpha (EuclideanSpace ℝ (Fin A.n)) ℝ :=
  HolderSpace.ofCompactSupportContDiff dtAlpha_le_one
    ((A.contDiff_Γ0Cut r p q l).of_le (by simp)) (A.hasCompactSupport_Γ0Cut r p q l)

/-- Spatial `HolderSpace` lift of `dΓ0Cut`. -/
def dΓ0CutHolder (r : Fin A.N) (m p q l : Fin A.n) :
    HolderSpace dtAlpha (EuclideanSpace ℝ (Fin A.n)) ℝ :=
  HolderSpace.ofCompactSupportContDiff dtAlpha_le_one
    ((A.contDiff_dΓ0Cut r m p q l).of_le (by simp)) (A.hasCompactSupport_dΓ0Cut r m p q l)

/-- Slab `HolderSpace` lift of `Γ0Cut`. -/
def Γ0CutSlab {T : ℝ} (_hT : 0 < T) (r : Fin A.N) (p q l : Fin A.n) :
    HolderSpace dtAlpha (slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) ℝ :=
  HolderSpace.compSlabSpaceL (A.Γ0CutHolder r p q l)

theorem Γ0CutSlab_def {T : ℝ} (hT : 0 < T) (r : Fin A.N) (p q l : Fin A.n) :
    A.Γ0CutSlab hT r p q l = HolderSpace.compSlabSpaceL (A.Γ0CutHolder r p q l) := by rfl

/-- Slab `HolderSpace` lift of `dΓ0Cut`. -/
def dΓ0CutSlab {T : ℝ} (_hT : 0 < T) (r : Fin A.N) (m p q l : Fin A.n) :
    HolderSpace dtAlpha (slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) ℝ :=
  HolderSpace.compSlabSpaceL (A.dΓ0CutHolder r m p q l)

theorem dΓ0CutSlab_def {T : ℝ} (hT : 0 < T) (r : Fin A.N) (m p q l : Fin A.n) :
    A.dΓ0CutSlab hT r m p q l = HolderSpace.compSlabSpaceL (A.dΓ0CutHolder r m p q l) := by rfl

@[simp]
theorem Γ0CutSlab_apply {T : ℝ} (hT : 0 < T) (r : Fin A.N) (p q l : Fin A.n)
    (pt : slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) :
    A.Γ0CutSlab hT r p q l pt = A.Γ0Cut r p q l (pt : ParabolicSpaceTime _).space := by
  simp [Γ0CutSlab, Γ0CutHolder]

@[simp]
theorem dΓ0CutSlab_apply {T : ℝ} (hT : 0 < T) (r : Fin A.N) (m p q l : Fin A.n)
    (pt : slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) :
    A.dΓ0CutSlab hT r m p q l pt = A.dΓ0Cut r m p q l (pt : ParabolicSpaceTime _).space := by
  simp [dΓ0CutSlab, dΓ0CutHolder]

theorem deTurckLowAlgRaw_eq_deTurckLowerOrder {r : Fin A.N} {z : EuclideanSpace ℝ (Fin A.n)}
    (hζ : A.ζ r z = 1) (G : Fin A.n → Fin A.n → ℝ) (dG : Fin A.n → Fin A.n → Fin A.n → ℝ)
    (j k : Fin A.n) :
    deTurckLowAlgRaw G (fun p q ↦ (Matrix.of G)⁻¹ p q) dG
        (fun p q l ↦ A.Γ0Cut r p q l z) (fun m p q l ↦ A.dΓ0Cut r m p q l z) j k =
      deTurckLowerOrder g₀ A.b (A.pts r) (A.eE.symm z) G dG j k := by
  have hG0m : LinearMap.toMatrix₂ A.b A.b
      (g₀.toNondegenerateMetric.chartMetric (A.pts r) (A.eE.symm z)).toBilinForm =
      A.G₀Mat r z := by
    ext a c
    simp [LinearMap.toMatrix₂_apply, ContinuousLinearMap.toBilinForm_apply, A.G₀_def]
  have hΓ0 : (fun p q l ↦ A.Γ0Cut r p q l z) =
      christoffelOfJet (A.G₀Mat r z) (A.dG0Fn r z) := by
    funext p q l; exact A.Γ0Cut_eq_Γ0Fn_of_ζ_eq_one hζ p q l
  have hdΓ0 : (fun m p q l ↦ A.dΓ0Cut r m p q l z) =
      christoffelDerivOfJet (A.G₀Mat r z) (A.dG0Fn r z) (A.ddG0Fn r z) := by
    funext m p q l; exact A.dΓ0Cut_eq_dΓ0Fn_of_ζ_eq_one hζ m p q l
  have hΓ_eq (a c l : Fin A.n) :
      (2⁻¹ : ℝ) • ∑ s, (Matrix.of G)⁻¹ l s * (dG a c s + dG c a s - dG s a c) =
        christoffelOfJet (Matrix.of G) dG a c l := by
    rw [christoffelOfJet_def, smul_eq_mul]
  rw [hΓ0, hdΓ0, deTurckLowAlgRaw_def, deTurckLowerOrder_def]
  simp only [hG0m, hΓ_eq, smul_eq_mul]
  rfl

/-! ### 2. Nonlinear Operator `Nraw`, `Nop`, and Geometric Residual `Rgeom` -/

section FiniteDimOps

variable [FiniteDimensional ℝ E]

/-- Lower-order Ricci–DeTurck expression evaluated in `HolderSpace` on `Gext hT w`. -/
def deTurckLowH {T : ℝ} (hT : 0 < T) (hTd : T ≤ A.tDet) {w : A.TensorX hT} (hw : ‖w‖ ≤ 1)
    (r : Fin A.N) (j k : Fin A.n) :
    HolderSpace dtAlpha (slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) ℝ :=
  deTurckLowAlg
    (fun a c ↦ A.GextMat hT w r a c)
    (fun p q ↦ A.GextInv hT hTd hw r p q)
    (fun m a c ↦ pd1L hT m (A.Gext hT w r a c))
    (fun p q l ↦ A.Γ0CutSlab hT r p q l)
    (fun m p q l ↦ A.dΓ0CutSlab hT r m p q l) j k

theorem deTurckLowH_def {T : ℝ} (hT : 0 < T) (hTd : T ≤ A.tDet) {w : A.TensorX hT} (hw : ‖w‖ ≤ 1)
    (r : Fin A.N) (j k : Fin A.n) :
    A.deTurckLowH hT hTd hw r j k =
      deTurckLowAlg
        (fun a c ↦ A.GextMat hT w r a c)
        (fun p q ↦ A.GextInv hT hTd hw r p q)
        (fun m a c ↦ pd1L hT m (A.Gext hT w r a c))
        (fun p q l ↦ A.Γ0CutSlab hT r p q l)
        (fun m p q l ↦ A.dΓ0CutSlab hT r m p q l) j k := by rfl

theorem deTurckLowH_symm {T : ℝ} (hT : 0 < T) (hTd : T ≤ A.tDet) {w : A.TensorX hT}
    (hw : ‖w‖ ≤ 1) (r : Fin A.N) (j k : Fin A.n) :
    A.deTurckLowH hT hTd hw r j k = A.deTurckLowH hT hTd hw r k j :=
  deTurckLowAlg_symm _ _ _ _ _ j k

theorem deTurckLowH_apply {T : ℝ} (hT : 0 < T) (hTd : T ≤ A.tDet) {w : A.TensorX hT}
    (hw : ‖w‖ ≤ 1) (r : Fin A.N) (j k : Fin A.n)
    (pt : slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) :
    A.deTurckLowH hT hTd hw r j k pt =
      deTurckLowAlg
        (fun a c ↦ A.Gext hT w r a c pt)
        (fun p q ↦ (Matrix.of fun a c ↦ A.Gext hT w r a c pt)⁻¹ p q)
        (fun m a c ↦ pd1L hT m (A.Gext hT w r a c) pt)
        (fun p q l ↦ A.Γ0Cut r p q l (pt : ParabolicSpaceTime _).space)
        (fun m p q l ↦ A.dΓ0Cut r m p q l (pt : ParabolicSpaceTime _).space) j k := by
  have hmap (f : HolderSpace dtAlpha (slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) ℝ) :
      (HolderSpace.evalA pt).toAlgHom f = f pt := HolderSpace.evalA_apply pt f
  rw [← hmap, deTurckLowH, deTurckLowAlg_map]
  simp only [hmap, A.GextMat_apply, A.GextInv_apply, A.Γ0CutSlab_apply, A.dΓ0CutSlab_apply]

/-- Chartwise nonlinear remainder `Nraw w r j k = chartOpL r (recX w) - Rgeom w r j k`. -/
def Nraw {T : ℝ} (hT : 0 < T) (hTd : T ≤ A.tDet) (w : A.TensorX hT) (hw : ‖w‖ ≤ 1)
    (r : Fin A.N) (j k : Fin A.n) :
    HolderSpace dtAlpha (slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) ℝ :=
  (∑ p : Fin A.n, ∑ q : Fin A.n,
      (A.GextInv hT hTd hw r p q - A.a0Slab hT r p q) *
        pd2L hT p q (A.recX hT w.1 r j k)) +
    (∑ p : Fin A.n, ∑ q : Fin A.n,
      A.GextInv hT hTd hw r p q * pd2L hT p q (A.Gbase hT r j k)) +
    A.deTurckLowH hT hTd hw r j k -
    HolderSpace.compSlabSpaceL (A.H1CutHolder r j k)

theorem Nraw_def {T : ℝ} (hT : 0 < T) (hTd : T ≤ A.tDet) (w : A.TensorX hT) (hw : ‖w‖ ≤ 1)
    (r : Fin A.N) (j k : Fin A.n) :
    A.Nraw hT hTd w hw r j k =
      (∑ p : Fin A.n, ∑ q : Fin A.n,
          (A.GextInv hT hTd hw r p q - A.a0Slab hT r p q) *
            pd2L hT p q (A.recX hT w.1 r j k)) +
        (∑ p : Fin A.n, ∑ q : Fin A.n,
          A.GextInv hT hTd hw r p q * pd2L hT p q (A.Gbase hT r j k)) +
        A.deTurckLowH hT hTd hw r j k -
        HolderSpace.compSlabSpaceL (A.H1CutHolder r j k) := by rfl

theorem Nraw_symm {T : ℝ} (hT : 0 < T) (hTd : T ≤ A.tDet) (w : A.TensorX hT) (hw : ‖w‖ ≤ 1)
    (r : Fin A.N) (j k : Fin A.n) :
    A.Nraw hT hTd w hw r j k = A.Nraw hT hTd w hw r k j := by
  have hGbase_symm := A.Gbase_symm hT r j k
  have hrec_symm : A.recX hT w.1 r j k = A.recX hT w.1 r k j :=
    A.recX_symm hT (DeTurckAtlas.TensorX.symm A w) r j k
  have hH1_symm : A.H1CutHolder r j k = A.H1CutHolder r k j := by
    ext z; simp [A.H1Cut_symm]
  simp only [Nraw, hrec_symm, hGbase_symm, hH1_symm, A.deTurckLowH_symm hT hTd hw r j k]

/-- Glued global nonlinear Ricci–DeTurck operator `Nop : closedBall 0 1 → TensorY hT`. -/
def Nop {T : ℝ} (hT : 0 < T) (hTd : T ≤ A.tDet) (w : A.TensorX hT) (hw : ‖w‖ ≤ 1) :
    A.TensorY hT :=
  ⟨A.glueYRaw hT (A.Nraw hT hTd w hw),
    A.glueYRaw_mem_tensorYSub hT (A.Nraw_symm hT hTd w hw)⟩

theorem Nop_val {T : ℝ} (hT : 0 < T) (hTd : T ≤ A.tDet) (w : A.TensorX hT) (hw : ‖w‖ ≤ 1) :
    (A.Nop hT hTd w hw).1 = A.glueYRaw hT (A.Nraw hT hTd w hw) := by rfl

/-- Chartwise geometric Ricci–DeTurck PDE residual
`∂_t Gext - ∑ Gext⁻¹ ∂_p ∂_q Gext - deTurckLowH`. -/
def Rgeom {T : ℝ} (hT : 0 < T) (hTd : T ≤ A.tDet) (w : A.TensorX hT) (hw : ‖w‖ ≤ 1)
    (r : Fin A.N) (j k : Fin A.n) :
    HolderSpace dtAlpha (slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) ℝ :=
  ParabolicC2HolderSpace.timeDerivL (A.Gext hT w r j k) -
    (∑ p : Fin A.n, ∑ q : Fin A.n,
      A.GextInv hT hTd hw r p q * pd2L hT p q (A.Gext hT w r j k)) -
    A.deTurckLowH hT hTd hw r j k

theorem Rgeom_def {T : ℝ} (hT : 0 < T) (hTd : T ≤ A.tDet) (w : A.TensorX hT) (hw : ‖w‖ ≤ 1)
    (r : Fin A.N) (j k : Fin A.n) :
    A.Rgeom hT hTd w hw r j k =
      ParabolicC2HolderSpace.timeDerivL (A.Gext hT w r j k) -
        (∑ p : Fin A.n, ∑ q : Fin A.n,
          A.GextInv hT hTd hw r p q * pd2L hT p q (A.Gext hT w r j k)) -
        A.deTurckLowH hT hTd hw r j k := by rfl

theorem Rgeom_symm {T : ℝ} (hT : 0 < T) (hTd : T ≤ A.tDet) (w : A.TensorX hT) (hw : ‖w‖ ≤ 1)
    (r : Fin A.N) (j k : Fin A.n) :
    A.Rgeom hT hTd w hw r j k = A.Rgeom hT hTd w hw r k j := by
  simp only [Rgeom, A.Gext_symm hT w r j k, A.deTurckLowH_symm hT hTd hw r j k]

theorem chartOpL_recX_sub_Nraw {T : ℝ} (hT : 0 < T) (hTd : T ≤ A.tDet)
    (w : A.TensorX hT) (hw : ‖w‖ ≤ 1) (r : Fin A.N) (j k : Fin A.n) :
    A.chartOpL hT r (A.recX hT w.1 r j k) - A.Nraw hT hTd w hw r j k =
      A.Rgeom hT hTd w hw r j k := by
  have hchart : A.chartOpL hT r (A.recX hT w.1 r j k) =
      ParabolicC2HolderSpace.timeDerivL (A.recX hT w.1 r j k) -
        ∑ p : Fin A.n, ∑ q : Fin A.n,
          A.a0Slab hT r p q * pd2L hT p q (A.recX hT w.1 r j k) := by
    ext pt
    rw [A.chartOpL_apply, HolderSpace.sub_apply, HolderSpace.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [HolderSpace.sum_apply]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [HolderSpace.mul_apply, A.a0Slab_apply, pd2L_apply]
  have htd : ParabolicC2HolderSpace.timeDerivL (A.Gext hT w r j k) =
      HolderSpace.compSlabSpaceL (A.H1CutHolder r j k) +
        ParabolicC2HolderSpace.timeDerivL (A.recX hT w.1 r j k) := by
    rw [A.Gext_def, A.Gbase_def, map_add, map_add, A.timeDerivL_G0CutC2, zero_add,
      A.timeDerivL_linH1C2]
  have hprinc : ∑ p : Fin A.n, ∑ q : Fin A.n,
        A.GextInv hT hTd hw r p q * pd2L hT p q (A.Gext hT w r j k) =
      (∑ p : Fin A.n, ∑ q : Fin A.n,
        A.GextInv hT hTd hw r p q * pd2L hT p q (A.Gbase hT r j k)) +
      (∑ p : Fin A.n, ∑ q : Fin A.n,
        (A.GextInv hT hTd hw r p q - A.a0Slab hT r p q) *
          pd2L hT p q (A.recX hT w.1 r j k)) +
      (∑ p : Fin A.n, ∑ q : Fin A.n,
        A.a0Slab hT r p q * pd2L hT p q (A.recX hT w.1 r j k)) := by
    simp only [A.Gext_def, map_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  rw [Rgeom, htd, hprinc, hchart, Nraw]
  ring

theorem L0_sub_Nop_val {T : ℝ} (hT : 0 < T) (hTd : T ≤ A.tDet)
    (w : A.TensorX hT) (hw : ‖w‖ ≤ 1) :
    (A.L0 hT w - A.Nop hT hTd w hw).1 = A.glueYRaw hT (A.Rgeom hT hTd w hw) := by
  have hsub : (A.L0 hT w - A.Nop hT hTd w hw).1 =
      A.glueYRaw hT (A.chartOpAmbL hT (A.recX hT w.1) - A.Nraw hT hTd w hw) := by
    rw [Submodule.coe_sub, A.L0_apply_val hT w, Nop_val, ← map_sub]
  rw [hsub]
  congr 1
  funext r j k
  rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, A.chartOpAmbL_apply]
  exact A.chartOpL_recX_sub_Nraw hT hTd w hw r j k

end FiniteDimOps

/-! ### 3. Derivative Bounds for `recX`, `G0CutC2`, `linH1C2`, and `ψSlab` Identities -/

theorem norm_pd2L_recX_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ} (hT : 0 < T) (u : A.AmbX hT) (s : Fin A.N)
      (p q j k : Fin A.n),
      ‖pd2L hT p q (A.recX hT u s j k)‖ ≤ C * ‖u‖ := by
  obtain ⟨Crec, hCrec0, hCrec⟩ := A.exists_norm_recX_le
  refine ⟨Crec, hCrec0, fun {T} hT u s p q j k ↦ ?_⟩
  have h1 : ‖pd2L hT p q (A.recX hT u s j k)‖ ≤ ‖A.recX hT u s j k‖ := norm_pd2L_le hT p q _
  have h2 : ‖A.recX hT u s j k‖ ≤ ‖A.recX hT u‖ :=
    ((norm_le_pi_norm (A.recX hT u s j) k).trans (norm_le_pi_norm (A.recX hT u s) j)).trans
      (norm_le_pi_norm (A.recX hT u) s)
  have h3 : ‖A.recX hT u‖ ≤ Crec * ‖u‖ := by
    have h := (A.recX hT).le_of_opNorm_le (hCrec hT) u
    rw [← dist_zero_right (A.recX hT u), ← dist_zero_right u] at h ⊢
    exact h
  exact h1.trans (h2.trans h3)

theorem norm_pd1L_recX_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ} (hT : 0 < T) (u : A.AmbX hT) (s : Fin A.N) (m j k : Fin A.n),
      ‖pd1L hT m (A.recX hT u s j k)‖ ≤
        C * ∑ r : Fin A.N, ∑ a : Fin A.n, ∑ c : Fin A.n,
          (‖ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (u r a c)‖ +
            ‖ParabolicC2HolderSpace.spatialFDerivHolderL dtAlpha_le_one (u r a c)‖) := by
  let dWH (s r : Fin A.N) (a c j k m : Fin A.n) :
      HolderSpace dtAlpha (EuclideanSpace ℝ (Fin A.n)) ℝ :=
    HolderSpace.ofCompactSupportContDiff dtAlpha_le_one
      ((((A.contDiff_weight s r a c j k).fderiv_right (m := 1) (by simp)).clm_apply
        (contDiff_const (c := EuclideanSpace.single m (1 : ℝ)))).of_le (by simp))
      (((A.hasCompactSupport_weight s r a c j k).fderiv ℝ).comp_left
        (g := fun L : EuclideanSpace ℝ (Fin A.n) →L[ℝ] ℝ ↦ L (EuclideanSpace.single m 1))
        (by simp))
  let wJΦH (s r : Fin A.N) (a c j k m α : Fin A.n) :
      HolderSpace dtAlpha (EuclideanSpace ℝ (Fin A.n)) ℝ :=
    HolderSpace.ofCompactSupportContDiff dtAlpha_le_one
      (((A.contDiff_weight s r a c j k).mul
        ((EuclideanSpace.proj α).contDiff.comp
          (((A.hΦ_cd r s).fderiv_right (m := ∞) (by simp)).clm_apply
            (contDiff_const (c := EuclideanSpace.single m (1 : ℝ)))))).of_le (by simp))
      ((A.hasCompactSupport_weight s r a c j k).mul_right)
  choose Cp hCp0 hCp using fun r s ↦ A.exists_norm_pullbackYL_le r s
  let C : ℝ := ∑ s : Fin A.N, ∑ r : Fin A.N, ∑ a : Fin A.n, ∑ c : Fin A.n,
    ∑ j : Fin A.n, ∑ k : Fin A.n, ∑ m : Fin A.n,
      (‖dWH s r a c j k m‖ + ∑ α : Fin A.n, ‖wJΦH s r a c j k m α‖) * Cp r s
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
          (hCp0 _ _)
  refine ⟨C, hC0, fun {T} hT u s m j k ↦ ?_⟩
  have heq : pd1L hT m (A.recX hT u s j k) =
      ∑ r : Fin A.N, ∑ a : Fin A.n, ∑ c : Fin A.n,
        (HolderSpace.compSlabSpaceL (a := 0) (b := T) (dWH s r a c j k m) *
            A.pullbackYL hT r s (ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (u r a c)) +
          ∑ α : Fin A.n,
            HolderSpace.compSlabSpaceL (a := 0) (b := T) (wJΦH s r a c j k m α) *
              A.pullbackYL hT r s (pd1L hT α (u r a c))) := by
    ext pt
    obtain ⟨z, t, rfl⟩ : ∃ z t, slabMk z t = pt := ⟨_, _, slabMk_space_slabTime pt⟩
    rw [pd1L_apply]
    have hfd : ParabolicC2HolderSpace.spatialFDerivL (A.recX hT u s j k) (slabMk z t) =
        ∑ r : Fin A.N, ∑ a : Fin A.n, ∑ c : Fin A.n,
          ((u r a c (slabMk (A.ΦExt r s z) t)) • fderiv ℝ (A.weight s r a c j k) z +
            (A.weight s r a c j k z) •
              ((ParabolicC2HolderSpace.spatialFDerivL (u r a c) (slabMk (A.ΦExt r s z) t)).comp
                (fderiv ℝ (A.ΦExt r s) z))) := by
      have hf : (fun x ↦ A.recX hT u s j k (slabMk x t)) = fun x ↦
          ∑ r : Fin A.N, ∑ a : Fin A.n, ∑ c : Fin A.n,
            A.weight s r a c j k x * u r a c (slabMk (A.ΦExt r s x) t) := by
        funext x; rw [A.recX_apply]; simp [space_slabMk, slabSpaceMap_slabMk]
      have hd := (A.recX hT u s j k).hasSpatialFDerivAt t z
      rw [hf] at hd
      have hd_term (r : Fin A.N) (a c : Fin A.n) :
          HasFDerivAt (fun x ↦ A.weight s r a c j k x * u r a c (slabMk (A.ΦExt r s x) t))
            ((u r a c (slabMk (A.ΦExt r s z) t)) • fderiv ℝ (A.weight s r a c j k) z +
              (A.weight s r a c j k z) •
                ((ParabolicC2HolderSpace.spatialFDerivL (u r a c) (slabMk (A.ΦExt r s z) t)).comp
                  (fderiv ℝ (A.ΦExt r s) z))) z := by
        have h1 : HasFDerivAt (A.weight s r a c j k) (fderiv ℝ (A.weight s r a c j k) z) z :=
          ((A.contDiff_weight s r a c j k).differentiable (by simp) z).hasFDerivAt
        have h2 : HasFDerivAt (fun x ↦ u r a c (slabMk (A.ΦExt r s x) t))
            ((ParabolicC2HolderSpace.spatialFDerivL (u r a c) (slabMk (A.ΦExt r s z) t)).comp
              (fderiv ℝ (A.ΦExt r s) z)) z :=
          ((u r a c).hasSpatialFDerivAt t (A.ΦExt r s z)).comp z
            ((A.hΦ_cd r s).differentiable (by simp) z).hasFDerivAt
        rw [add_comm]
        exact h1.mul h2
      have hd' := HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin A.N))) fun r _ ↦
        HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin A.n))) fun a _ ↦
          HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin A.n))) fun c _ ↦ hd_term r a c
      exact hd.unique hd'
    rw [hfd]
    simp only [sum_apply, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul,
      HolderSpace.sum_apply, HolderSpace.add_apply, HolderSpace.mul_apply,
      HolderSpace.compSlabSpaceL_apply, A.pullbackYL_apply,
      ParabolicC2HolderSpace.valueHolderL_apply, space_slabMk, slabSpaceMap_slabMk,
      dWH, wJΦH, HolderSpace.ofCompactSupportContDiff_apply, pd1L_apply]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun c _ ↦ ?_
    rw [mul_comm (u r a c _)]
    congr 1
    have hv := euclideanSpace_eq_sum_single
      (fderiv ℝ (A.ΦExt r s) z (EuclideanSpace.single m 1))
    conv_lhs => rw [hv]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    have hproj : (⇑(EuclideanSpace.proj α) ∘ fun x ↦
        (fderiv ℝ (A.ΦExt r s) x) (EuclideanSpace.single m 1)) z =
        ((fderiv ℝ (A.ΦExt r s) z) (EuclideanSpace.single m 1)).ofLp α := rfl
    rw [hproj]
    ring
  rw [heq]
  have hterm_le (r : Fin A.N) (a c : Fin A.n) :
      ‖HolderSpace.compSlabSpaceL (a := 0) (b := T) (dWH s r a c j k m) *
          A.pullbackYL hT r s (ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (u r a c)) +
        ∑ α : Fin A.n,
          HolderSpace.compSlabSpaceL (a := 0) (b := T) (wJΦH s r a c j k m α) *
            A.pullbackYL hT r s (pd1L hT α (u r a c))‖ ≤
        C * (‖ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (u r a c)‖ +
          ‖ParabolicC2HolderSpace.spatialFDerivHolderL dtAlpha_le_one (u r a c)‖) := by
    have hC_ge : (‖dWH s r a c j k m‖ + ∑ α : Fin A.n, ‖wJΦH s r a c j k m α‖) * Cp r s ≤ C := by
      have hnn : ∀ s' r' a' c' j' k' m',
          0 ≤ (‖dWH s' r' a' c' j' k' m'‖ +
            ∑ α : Fin A.n, ‖wJΦH s' r' a' c' j' k' m' α‖) * Cp r' s' := fun _ _ _ _ _ _ _ ↦
        mul_nonneg (add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
          (hCp0 _ _)
      exact (Finset.single_le_sum (fun m' _ ↦ hnn s r a c j k m') (Finset.mem_univ m)).trans <|
        (Finset.single_le_sum (fun k' _ ↦ Finset.sum_nonneg fun m' _ ↦ hnn s r a c j k' m')
          (Finset.mem_univ k)).trans <|
        (Finset.single_le_sum (fun j' _ ↦ Finset.sum_nonneg fun k' _ ↦
          Finset.sum_nonneg fun m' _ ↦ hnn s r a c j' k' m') (Finset.mem_univ j)).trans <|
        (Finset.single_le_sum (fun c' _ ↦ Finset.sum_nonneg fun j' _ ↦
          Finset.sum_nonneg fun k' _ ↦ Finset.sum_nonneg fun m' _ ↦ hnn s r a c' j' k' m')
          (Finset.mem_univ c)).trans <|
        (Finset.single_le_sum (fun a' _ ↦ Finset.sum_nonneg fun c' _ ↦
          Finset.sum_nonneg fun j' _ ↦ Finset.sum_nonneg fun k' _ ↦
          Finset.sum_nonneg fun m' _ ↦ hnn s r a' c' j' k' m') (Finset.mem_univ a)).trans <|
        (Finset.single_le_sum (fun r' _ ↦ Finset.sum_nonneg fun a' _ ↦
          Finset.sum_nonneg fun c' _ ↦ Finset.sum_nonneg fun j' _ ↦
          Finset.sum_nonneg fun k' _ ↦ Finset.sum_nonneg fun m' _ ↦ hnn s r' a' c' j' k' m')
          (Finset.mem_univ r)).trans <|
        Finset.single_le_sum (fun s' _ ↦ Finset.sum_nonneg fun r' _ ↦
          Finset.sum_nonneg fun a' _ ↦ Finset.sum_nonneg fun c' _ ↦
          Finset.sum_nonneg fun j' _ ↦ Finset.sum_nonneg fun k' _ ↦
          Finset.sum_nonneg fun m' _ ↦ hnn s' r' a' c' j' k' m') (Finset.mem_univ s)
    have ht1 : ‖HolderSpace.compSlabSpaceL (a := 0) (b := T) (dWH s r a c j k m) *
          A.pullbackYL hT r s (ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (u r a c))‖ ≤
        (‖dWH s r a c j k m‖ * Cp r s) *
          ‖ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (u r a c)‖ := by
      have h1 : ‖HolderSpace.compSlabSpaceL (a := 0) (b := T) (dWH s r a c j k m)‖ ≤
          ‖dWH s r a c j k m‖ := HolderSpace.norm_compSlabSpaceL_apply_le_stationary _
      have h2 := (A.pullbackYL hT r s).le_of_opNorm_le (hCp r s hT)
        (ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (u r a c))
      exact (norm_mul_le _ _).trans ((mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)).trans_eq
        (by ring))
    have ht2 : ‖∑ α : Fin A.n,
          HolderSpace.compSlabSpaceL (a := 0) (b := T) (wJΦH s r a c j k m α) *
            A.pullbackYL hT r s (pd1L hT α (u r a c))‖ ≤
        ((∑ α : Fin A.n, ‖wJΦH s r a c j k m α‖) * Cp r s) *
          ‖ParabolicC2HolderSpace.spatialFDerivHolderL dtAlpha_le_one (u r a c)‖ := by
      calc _ ≤ ∑ α : Fin A.n,
            ‖HolderSpace.compSlabSpaceL (a := 0) (b := T) (wJΦH s r a c j k m α) *
              A.pullbackYL hT r s (pd1L hT α (u r a c))‖ := norm_sum_le _ _
        _ ≤ ∑ α : Fin A.n, (‖wJΦH s r a c j k m α‖ * Cp r s) *
            ‖ParabolicC2HolderSpace.spatialFDerivHolderL dtAlpha_le_one (u r a c)‖ :=
          Finset.sum_le_sum fun α _ ↦ by
            have h1 : ‖HolderSpace.compSlabSpaceL (a := 0) (b := T) (wJΦH s r a c j k m α)‖ ≤
                ‖wJΦH s r a c j k m α‖ := HolderSpace.norm_compSlabSpaceL_apply_le_stationary _
            have h2 := (A.pullbackYL hT r s).le_of_opNorm_le (hCp r s hT) (pd1L hT α (u r a c))
            have h3 := norm_pd1L_le hT α (u r a c)
            have h23 := h2.trans (mul_le_mul_of_nonneg_left h3 (hCp0 r s))
            exact (norm_mul_le _ _).trans
              ((mul_le_mul h1 h23 (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring))
        _ = ((∑ α : Fin A.n, ‖wJΦH s r a c j k m α‖) * Cp r s) *
            ‖ParabolicC2HolderSpace.spatialFDerivHolderL dtAlpha_le_one (u r a c)‖ := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
    have hsum_nn : 0 ≤ ∑ α : Fin A.n, ‖wJΦH s r a c j k m α‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hcoef1 : ‖dWH s r a c j k m‖ * Cp r s ≤ C :=
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hsum_nn) (hCp0 r s)).trans hC_ge
    have hcoef2 : (∑ α : Fin A.n, ‖wJΦH s r a c j k m α‖) * Cp r s ≤ C :=
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg _)) (hCp0 r s)).trans hC_ge
    calc _ ≤ ‖HolderSpace.compSlabSpaceL (a := 0) (b := T) (dWH s r a c j k m) *
              A.pullbackYL hT r s
                (ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (u r a c))‖ +
            ‖∑ α : Fin A.n,
              HolderSpace.compSlabSpaceL (a := 0) (b := T) (wJΦH s r a c j k m α) *
                A.pullbackYL hT r s (pd1L hT α (u r a c))‖ := norm_add_le _ _
      _ ≤ (‖dWH s r a c j k m‖ * Cp r s) *
            ‖ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (u r a c)‖ +
          ((∑ α : Fin A.n, ‖wJΦH s r a c j k m α‖) * Cp r s) *
            ‖ParabolicC2HolderSpace.spatialFDerivHolderL dtAlpha_le_one (u r a c)‖ :=
        add_le_add ht1 ht2
      _ ≤ C * ‖ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (u r a c)‖ +
          C * ‖ParabolicC2HolderSpace.spatialFDerivHolderL dtAlpha_le_one (u r a c)‖ :=
        add_le_add (mul_le_mul_of_nonneg_right hcoef1 (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hcoef2 (norm_nonneg _))
      _ = C * (‖ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (u r a c)‖ +
            ‖ParabolicC2HolderSpace.spatialFDerivHolderL dtAlpha_le_one (u r a c)‖) := by ring
  calc _ ≤ ∑ r : Fin A.N, ∑ a : Fin A.n, ∑ c : Fin A.n,
          ‖HolderSpace.compSlabSpaceL (a := 0) (b := T) (dWH s r a c j k m) *
              A.pullbackYL hT r s
                (ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (u r a c)) +
            ∑ α : Fin A.n,
              HolderSpace.compSlabSpaceL (a := 0) (b := T) (wJΦH s r a c j k m α) *
                A.pullbackYL hT r s (pd1L hT α (u r a c))‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _))
    _ ≤ ∑ r : Fin A.N, ∑ a : Fin A.n, ∑ c : Fin A.n,
          C * (‖ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (u r a c)‖ +
            ‖ParabolicC2HolderSpace.spatialFDerivHolderL dtAlpha_le_one (u r a c)‖) :=
        Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun a _ ↦
          Finset.sum_le_sum fun c _ ↦ hterm_le r a c
    _ = C * ∑ r : Fin A.N, ∑ a : Fin A.n, ∑ c : Fin A.n,
          (‖ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (u r a c)‖ +
            ‖ParabolicC2HolderSpace.spatialFDerivHolderL dtAlpha_le_one (u r a c)‖) := by
        simp_rw [Finset.mul_sum]

/-- Spatial `HolderSpace` lift of `A.ψ r`. -/
def ψHolder (r : Fin A.N) : HolderSpace dtAlpha (EuclideanSpace ℝ (Fin A.n)) ℝ :=
  HolderSpace.ofCompactSupportContDiff dtAlpha_le_one
    ((A.hψ_cd r).of_le (by simp)) (A.hψ_supp r)

/-- Slab `HolderSpace` lift of `A.ψ r`. -/
def ψSlab {T : ℝ} (_hT : 0 < T) (r : Fin A.N) :
    HolderSpace dtAlpha (slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) ℝ :=
  HolderSpace.compSlabSpaceL (A.ψHolder r)

theorem ψSlab_def {T : ℝ} (hT : 0 < T) (r : Fin A.N) :
    A.ψSlab hT r = HolderSpace.compSlabSpaceL (A.ψHolder r) := by rfl

@[simp]
theorem ψSlab_apply {T : ℝ} (hT : 0 < T) (r : Fin A.N)
    (pt : slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) :
    A.ψSlab hT r pt = A.ψ r (pt : ParabolicSpaceTime _).space := by
  simp [ψSlab, ψHolder]

theorem glueYRaw_mul_ψSlab {T : ℝ} (hT : 0 < T) (f : A.AmbY hT) :
    A.glueYRaw hT (fun r j k ↦ A.ψSlab hT r * f r j k) = A.glueYRaw hT f := by
  refine A.glueYRaw_congr_on_K₀ hT fun m a c z hz t ↦ ?_
  rw [HolderSpace.mul_apply, A.ψSlab_apply, space_slabMk, A.ψ_eq_one_of_mem_K₀ hz, one_mul]

theorem ζ_eventuallyEq_one_of_mem_tsupport_ψ {r : Fin A.N} {z : EuclideanSpace ℝ (Fin A.n)}
    (hz : z ∈ tsupport (A.ψ r)) :
    A.ζ r =ᶠ[𝓝 z] (fun _ ↦ (1 : ℝ)) := by
  have hχ1 : A.χ r z = 1 := A.χ_eq_one_of_mem_tsupport_ψ hz
  have hopen : IsOpen (Function.support (A.χ r)) :=
    isOpen_ne_fun (A.hχ_cd r).continuous continuous_const
  have hmem : z ∈ Function.support (A.χ r) := by simp [Function.mem_support, hχ1]
  filter_upwards [hopen.mem_nhds hmem] with z' hz'
  exact A.ζ_eq_one_of_mem_tsupport_χ (subset_tsupport _ hz')

/-- Spatial `HolderSpace` lift of `G0Cut`. -/
def G0CutHolder (r : Fin A.N) (j k : Fin A.n) :
    HolderSpace dtAlpha (EuclideanSpace ℝ (Fin A.n)) ℝ :=
  HolderSpace.const (if j = k then (1 : ℝ) else 0) +
    HolderSpace.ofCompactSupportContDiff dtAlpha_le_one
      ((A.contDiff_G0Diff r j k).of_le (by simp)) (A.hasCompactSupport_G0Diff r j k)

/-- Spatial `HolderSpace` lift of `∂_m (G0Cut)`. -/
def dG0CutHolder (r : Fin A.N) (m j k : Fin A.n) :
    HolderSpace dtAlpha (EuclideanSpace ℝ (Fin A.n)) ℝ :=
  HolderSpace.ofCompactSupportContDiff dtAlpha_le_one
    ((((A.contDiff_G0Diff r j k).fderiv_right (m := 1) (by simp)).clm_apply
      (contDiff_const (c := EuclideanSpace.single m (1 : ℝ)))).of_le (by simp))
    (((A.hasCompactSupport_G0Diff r j k).fderiv ℝ).comp_left
      (g := fun L : EuclideanSpace ℝ (Fin A.n) →L[ℝ] ℝ ↦ L (EuclideanSpace.single m 1))
      (by simp))

/-- Spatial `HolderSpace` lift of `∂_p ∂_q (G0Cut)`. -/
def ddG0CutHolder (r : Fin A.N) (p q j k : Fin A.n) :
    HolderSpace dtAlpha (EuclideanSpace ℝ (Fin A.n)) ℝ :=
  HolderSpace.ofCompactSupportContDiff dtAlpha_le_one
    ((((((A.contDiff_G0Diff r j k).fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞)
      (by simp)).clm_apply (contDiff_const (c := EuclideanSpace.single p (1 : ℝ)))).clm_apply
      (contDiff_const (c := EuclideanSpace.single q (1 : ℝ)))).of_le (by simp))
    ((((A.hasCompactSupport_G0Diff r j k).fderiv ℝ).fderiv ℝ).comp_left
      (g := fun L : EuclideanSpace ℝ (Fin A.n) →L[ℝ] EuclideanSpace ℝ (Fin A.n) →L[ℝ] ℝ ↦
        L (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)) (by simp))

theorem valueHolderL_G0CutC2 {T : ℝ} (hT : 0 < T) (r : Fin A.N) (j k : Fin A.n) :
    ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (A.G0CutC2 hT r j k) =
      HolderSpace.compSlabSpaceL (A.G0CutHolder r j k) := by
  ext pt
  simp [G0CutHolder, A.G0Cut_eq_const_add_G0Diff]

theorem pd1L_G0CutC2 {T : ℝ} (hT : 0 < T) (r : Fin A.N) (m j k : Fin A.n) :
    pd1L hT m (A.G0CutC2 hT r j k) = HolderSpace.compSlabSpaceL (A.dG0CutHolder r m j k) := by
  ext pt
  rw [A.pd1L_G0CutC2_apply, HolderSpace.compSlabSpaceL_apply]
  simp only [dG0CutHolder, HolderSpace.ofCompactSupportContDiff_apply]
  have hfun : A.G0Cut r j k = fun z ↦ (if j = k then (1 : ℝ) else 0) + A.G0Diff r j k z :=
    funext fun z ↦ A.G0Cut_eq_const_add_G0Diff r j k z
  rw [hfun, fderiv_const_add]

theorem pd2L_G0CutC2 {T : ℝ} (hT : 0 < T) (r : Fin A.N) (p q j k : Fin A.n) :
    pd2L hT p q (A.G0CutC2 hT r j k) = HolderSpace.compSlabSpaceL (A.ddG0CutHolder r p q j k) := by
  ext pt
  rw [A.pd2L_G0CutC2_apply, HolderSpace.compSlabSpaceL_apply]
  simp only [ddG0CutHolder, HolderSpace.ofCompactSupportContDiff_apply]
  have hfun : fderiv ℝ (A.G0Cut r j k) = fderiv ℝ (A.G0Diff r j k) := by
    funext z
    have h1 : A.G0Cut r j k = fun z' ↦ (if j = k then (1 : ℝ) else 0) + A.G0Diff r j k z' :=
      funext fun z' ↦ A.G0Cut_eq_const_add_G0Diff r j k z'
    rw [h1, fderiv_const_add]
  rw [hfun]

/-- Uniform determinant lower bound `cDet₀ > 0` for `G0Cut`. -/
def cDet0 : ℝ := Classical.choose (Classical.choose_spec A.exists_G0Cut_posDef_and_det)

theorem cDet0_pos : 0 < A.cDet0 :=
  (Classical.choose_spec (Classical.choose_spec A.exists_G0Cut_posDef_and_det)).2.1

theorem cDet0_le_G0Cut_det (r : Fin A.N) (z : EuclideanSpace ℝ (Fin A.n)) :
    A.cDet0 ≤ (Matrix.of fun j k ↦ A.G0Cut r j k z).det :=
  ((Classical.choose_spec (Classical.choose_spec A.exists_G0Cut_posDef_and_det)).2.2 r z).2

/-- Time-independent `HolderSpace` matrix of `G0Cut` on the parabolic slab `[0, T]`. -/
def G0CutMat {T : ℝ} (hT : 0 < T) (r : Fin A.N) :
    Matrix (Fin A.n) (Fin A.n)
      (HolderSpace dtAlpha (slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) ℝ) :=
  Matrix.of fun j k ↦ ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (A.G0CutC2 hT r j k)

theorem G0CutMat_entry {T : ℝ} (hT : 0 < T) (r : Fin A.N) (j k : Fin A.n) :
    A.G0CutMat hT r j k =
      ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (A.G0CutC2 hT r j k) := by rfl

theorem cDet0_le_G0CutMat_det {T : ℝ} (hT : 0 < T) (r : Fin A.N)
    (pt : slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) :
    A.cDet0 ≤ (A.G0CutMat hT r).det pt := by
  have hdet_eq : (A.G0CutMat hT r).det pt =
      (Matrix.of fun j k ↦ A.G0Cut r j k (pt : ParabolicSpaceTime _).space).det := by
    have hm := (HolderSpace.evalA pt).toRingHom.map_det (A.G0CutMat hT r)
    rw [← HolderSpace.evalA_apply pt (A.G0CutMat hT r).det]
    have hcoe : HolderSpace.evalA pt (A.G0CutMat hT r).det =
        (HolderSpace.evalA pt).toRingHom (A.G0CutMat hT r).det := rfl
    rw [hcoe, hm]
    refine congrArg Matrix.det ?_
    ext j k; simp [RingHom.mapMatrix_apply, G0CutMat, HolderSpace.evalA_apply]
  rw [hdet_eq]
  exact A.cDet0_le_G0Cut_det r _

/-- Time-independent `HolderSpace` matrix inverse `(G0Cut)⁻¹` on the parabolic slab `[0, T]`. -/
def G0CutInv {T : ℝ} (hT : 0 < T) (r : Fin A.N) :
    Matrix (Fin A.n) (Fin A.n)
      (HolderSpace dtAlpha (slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) ℝ) :=
  HolderSpace.matrixInv (A.G0CutMat hT r) A.cDet0_pos (A.cDet0_le_G0CutMat_det hT r)

theorem G0CutInv_def {T : ℝ} (hT : 0 < T) (r : Fin A.N) :
    A.G0CutInv hT r =
      HolderSpace.matrixInv (A.G0CutMat hT r) A.cDet0_pos (A.cDet0_le_G0CutMat_det hT r) := by rfl

theorem G0CutInv_apply {T : ℝ} (hT : 0 < T) (r : Fin A.N) (p q : Fin A.n)
    (pt : slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) :
    A.G0CutInv hT r p q pt =
      (Matrix.of fun j k ↦ A.G0Cut r j k (pt : ParabolicSpaceTime _).space)⁻¹ p q := by
  rw [G0CutInv, HolderSpace.matrixInv_apply]
  refine congrArg (fun M : Matrix (Fin A.n) (Fin A.n) ℝ ↦ M⁻¹ p q) ?_
  ext j k; simp [G0CutMat]

theorem ψSlab_mul_G0CutInv_sub_a0Slab_eq_zero {T : ℝ} (hT : 0 < T) (r : Fin A.N) (p q : Fin A.n) :
    A.ψSlab hT r * (A.G0CutInv hT r p q - A.a0Slab hT r p q) = 0 := by
  ext pt
  rw [HolderSpace.mul_apply, HolderSpace.sub_apply, HolderSpace.zero_apply, A.ψSlab_apply]
  let z := (pt : ParabolicSpaceTime (EuclideanSpace ℝ (Fin A.n))).space
  by_cases hz : z ∈ tsupport (A.ψ r)
  · have hζ1 : A.ζ r z = 1 := (A.ζ_eventuallyEq_one_of_mem_tsupport_ψ hz).eq_of_nhds
    have hV : z ∈ A.V r :=
      A.mem_V_of_mem_tsupport_ζ (subset_tsupport _ (by simp [Function.mem_support, hζ1]))
    rw [A.G0CutInv_apply, A.a0Slab_apply, A.a0_eq_G₀Inv_of_ζ_eq_one hV hζ1]
    have hm : Matrix.of (fun j k ↦ A.G0Cut r j k z) = A.G₀Mat r z := by
      ext j k; simp [A.G0Cut_eq_G₀_of_ζ_eq_one hζ1]
    rw [hm, sub_self, mul_zero]
  · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]

section FiniteDimBounds

variable [FiniteDimensional ℝ E]

/-- Spatial first derivative `∂_m (H1Cut r j k)` in `HolderSpace`. -/
def dH1CutHolder (r : Fin A.N) (m j k : Fin A.n) :
    HolderSpace dtAlpha (EuclideanSpace ℝ (Fin A.n)) ℝ :=
  HolderSpace.ofCompactSupportContDiff dtAlpha_le_one
    ((((A.contDiff_H1Cut r j k).fderiv_right (m := 1) (by simp)).clm_apply
      (contDiff_const (c := EuclideanSpace.single m (1 : ℝ)))).of_le (by simp))
    (((A.hasCompactSupport_H1Cut r j k).fderiv ℝ).comp_left
      (g := fun L : EuclideanSpace ℝ (Fin A.n) →L[ℝ] ℝ ↦ L (EuclideanSpace.single m 1))
      (by simp))

@[simp]
theorem dH1CutHolder_apply (r : Fin A.N) (m j k : Fin A.n)
    (z : EuclideanSpace ℝ (Fin A.n)) :
    A.dH1CutHolder r m j k z =
      fderiv ℝ (A.H1Cut r j k) z (EuclideanSpace.single m 1) := by
  simp [dH1CutHolder]

theorem pd1L_linH1C2 {T : ℝ} (hT : 0 < T) (r : Fin A.N) (m j k : Fin A.n) :
    pd1L hT m (A.linH1C2 hT r j k) =
      ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (ParabolicC2HolderSpace.linearTime hT) *
        HolderSpace.compSlabSpaceL (A.dH1CutHolder r m j k) := by
  ext pt
  obtain ⟨z, t, rfl⟩ : ∃ z t, slabMk z t = pt := ⟨_, _, slabMk_space_slabTime pt⟩
  have hfd : ParabolicC2HolderSpace.spatialFDerivL (A.linH1C2 hT r j k) (slabMk z t) =
      (t : ℝ) • fderiv ℝ (A.H1Cut r j k) z := by
    have hf : (fun x ↦ A.linH1C2 hT r j k (slabMk x t)) =
        fun x ↦ (t : ℝ) * A.H1Cut r j k x := funext fun x ↦ by simp
    have hd := (A.linH1C2 hT r j k).hasSpatialFDerivAt t z
    rw [hf] at hd
    have hd' : HasFDerivAt (fun x ↦ (t : ℝ) * A.H1Cut r j k x)
        ((t : ℝ) • fderiv ℝ (A.H1Cut r j k) z) z :=
      ((A.contDiff_H1Cut r j k).differentiable (by simp) z).hasFDerivAt.const_mul (t : ℝ)
    exact hd.unique hd'
  rw [pd1L_apply, hfd]
  simp [HolderSpace.mul_apply, ParabolicC2HolderSpace.valueHolderL_apply,
    HolderSpace.compSlabSpaceL_apply, A.dH1CutHolder_apply]

theorem valueHolderL_linH1C2 {T : ℝ} (hT : 0 < T) (r : Fin A.N) (j k : Fin A.n) :
    ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (A.linH1C2 hT r j k) =
      ParabolicC2HolderSpace.valueHolderL dtAlpha_le_one (ParabolicC2HolderSpace.linearTime hT) *
        HolderSpace.compSlabSpaceL (A.H1CutHolder r j k) := by
  ext pt
  simp [HolderSpace.mul_apply, ParabolicC2HolderSpace.valueHolderL_apply,
    HolderSpace.compSlabSpaceL_apply]

/-- Time-independent nonlinear expression evaluated at `G0CutC2` (vanishes on `tsupport (ψ r)`). -/
def N0AtZero {T : ℝ} (hT : 0 < T) (r : Fin A.N) (j k : Fin A.n) :
    HolderSpace dtAlpha (slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) ℝ :=
  (∑ p : Fin A.n, ∑ q : Fin A.n,
      A.G0CutInv hT r p q * pd2L hT p q (A.G0CutC2 hT r j k)) +
    deTurckLowAlg
      (fun a c ↦ A.G0CutMat hT r a c)
      (fun p q ↦ A.G0CutInv hT r p q)
      (fun m a c ↦ pd1L hT m (A.G0CutC2 hT r a c))
      (fun p q l ↦ A.Γ0CutSlab hT r p q l)
      (fun m p q l ↦ A.dΓ0CutSlab hT r m p q l) j k -
    HolderSpace.compSlabSpaceL (A.H1CutHolder r j k)

theorem N0AtZero_def {T : ℝ} (hT : 0 < T) (r : Fin A.N) (j k : Fin A.n) :
    A.N0AtZero hT r j k =
      (∑ p : Fin A.n, ∑ q : Fin A.n,
          A.G0CutInv hT r p q * pd2L hT p q (A.G0CutC2 hT r j k)) +
        deTurckLowAlg
          (fun a c ↦ A.G0CutMat hT r a c)
          (fun p q ↦ A.G0CutInv hT r p q)
          (fun m a c ↦ pd1L hT m (A.G0CutC2 hT r a c))
          (fun p q l ↦ A.Γ0CutSlab hT r p q l)
          (fun m p q l ↦ A.dΓ0CutSlab hT r m p q l) j k -
        HolderSpace.compSlabSpaceL (A.H1CutHolder r j k) := by rfl

theorem ψSlab_mul_N0AtZero_eq_zero {T : ℝ} (hT : 0 < T) (r : Fin A.N) (j k : Fin A.n) :
    A.ψSlab hT r * A.N0AtZero hT r j k = 0 := by
  ext pt
  rw [HolderSpace.mul_apply, HolderSpace.zero_apply, A.ψSlab_apply]
  let z := (pt : ParabolicSpaceTime (EuclideanSpace ℝ (Fin A.n))).space
  by_cases hz : z ∈ tsupport (A.ψ r)
  · have hζ_ev := A.ζ_eventuallyEq_one_of_mem_tsupport_ψ hz
    have hζ1 : A.ζ r z = 1 := hζ_ev.eq_of_nhds
    have hV : z ∈ A.V r :=
      A.mem_V_of_mem_tsupport_ζ (subset_tsupport _ (by simp [Function.mem_support, hζ1]))
    have hG_ev (a c : Fin A.n) : A.G0Cut r a c =ᶠ[𝓝 z] fun z' ↦ A.G₀ r z' a c := by
      filter_upwards [hζ_ev] with z' hz'
      exact A.G0Cut_eq_G₀_of_ζ_eq_one hz' a c
    have hdG_ev (a c : Fin A.n) : fderiv ℝ (A.G0Cut r a c) =ᶠ[𝓝 z]
        fderiv ℝ (fun z' ↦ A.G₀ r z' a c) := (hG_ev a c).fderiv
    have hddG_eq (p q : Fin A.n) :
        fderiv ℝ (fderiv ℝ (A.G0Cut r j k)) z
            (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) =
          fderiv ℝ (fderiv ℝ (fun z' ↦ A.G₀ r z' j k)) z
            (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) := by
      rw [(hdG_ev j k).fderiv_eq]
    have hdG_eq (m a c : Fin A.n) :
        pd1L hT m (A.G0CutC2 hT r a c) pt =
          fderiv ℝ (fun z' ↦ A.G₀ r z' a c) z (EuclideanSpace.single m 1) := by
      rw [A.pd1L_G0CutC2_apply, (hG_ev a c).fderiv_eq]
    have hmat : Matrix.of (fun a c ↦ A.G0Cut r a c z) = A.G₀Mat r z := by
      ext a c; simp [A.G0Cut_eq_G₀_of_ζ_eq_one hζ1]
    have hGinv_symm : ∀ a c, (Matrix.of fun p q ↦ A.G₀ r z p q)⁻¹ a c =
        (Matrix.of fun p q ↦ A.G₀ r z p q)⁻¹ c a := by
      have hs : (Matrix.of fun p q ↦ A.G₀ r z p q).IsSymm := by
        ext a c; simp [A.G₀_symm hV]
      intro a c
      have hst : ((Matrix.of fun p q ↦ A.G₀ r z p q)⁻¹)ᵀ =
          (Matrix.of fun p q ↦ A.G₀ r z p q)⁻¹ := by
        rw [Matrix.transpose_nonsing_inv, hs.eq]
      exact congrArg (fun M : Matrix (Fin A.n) (Fin A.n) ℝ ↦ M c a) hst
    have hdG_symm : ∀ m a c,
        fderiv ℝ (fun z' ↦ A.G₀ r z' a c) z (EuclideanSpace.single m 1) =
          fderiv ℝ (fun z' ↦ A.G₀ r z' c a) z (EuclideanSpace.single m 1) := by
      intro m a c
      have hev : (fun z' ↦ A.G₀ r z' a c) =ᶠ[𝓝 z] fun z' ↦ A.G₀ r z' c a := by
        filter_upwards [(A.isOpen_V r).mem_nhds hV] with z' hz'
        exact A.G₀_symm hz' a c
      rw [hev.fderiv_eq]
    have hlow_eval : deTurckLowAlg
          (fun a c ↦ A.G0CutMat hT r a c)
          (fun p q ↦ A.G0CutInv hT r p q)
          (fun m a c ↦ pd1L hT m (A.G0CutC2 hT r a c))
          (fun p q l ↦ A.Γ0CutSlab hT r p q l)
          (fun m p q l ↦ A.dΓ0CutSlab hT r m p q l) j k pt =
        deTurckLowerOrder g₀ A.b (A.pts r) (A.eE.symm z)
          (fun a c ↦ A.G₀ r z a c)
          (fun m a c ↦ fderiv ℝ (fun z' ↦ A.G₀ r z' a c) z (EuclideanSpace.single m 1)) j k := by
      have hmap (f : HolderSpace dtAlpha (slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) ℝ) :
          (HolderSpace.evalA pt).toAlgHom f = f pt := HolderSpace.evalA_apply pt f
      rw [← hmap, deTurckLowAlg_map]
      simp only [hmap, G0CutMat, Matrix.of_apply, ParabolicC2HolderSpace.valueHolderL_apply,
        A.G0CutC2_apply, A.G0CutInv_apply, A.Γ0CutSlab_apply, A.dΓ0CutSlab_apply, hdG_eq]
      have hG0_fn : (fun a c ↦ A.G0Cut r a c z) = fun a c ↦ A.G₀ r z a c := by
        funext a c; exact A.G0Cut_eq_G₀_of_ζ_eq_one hζ1 a c
      simp only [z, hG0_fn]
      rw [deTurckLowAlg_eq_raw_of_symm _ _ _ _ _ hGinv_symm hdG_symm j k]
      exact A.deTurckLowAlgRaw_eq_deTurckLowerOrder hζ1 _ _ j k
    have hN0_zero : A.N0AtZero hT r j k pt = 0 := by
      rw [N0AtZero, HolderSpace.sub_apply, HolderSpace.add_apply, HolderSpace.sum_apply,
        HolderSpace.compSlabSpaceL_apply, A.H1CutHolder_apply, A.H1Cut_eq_H1_of_ζ_eq_one hζ1,
        hlow_eval]
      have hprinc : (∑ p : Fin A.n, (∑ q : Fin A.n,
            A.G0CutInv hT r p q * pd2L hT p q (A.G0CutC2 hT r j k)) pt) =
          ∑ p : Fin A.n, ∑ q : Fin A.n, (A.G₀Mat r z)⁻¹ p q *
            fderiv ℝ (fderiv ℝ (fun z' ↦ A.G₀ r z' j k)) z
              (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [HolderSpace.sum_apply]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [HolderSpace.mul_apply, A.G0CutInv_apply, A.pd2L_G0CutC2_apply, hmat, hddG_eq p q]
      rw [hprinc, ← A.H1_eq_coord hV j k, sub_self]
    rw [hN0_zero, mul_zero]
  · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]

end FiniteDimBounds

end DeTurckAtlas

end NonlinearSection

end TauCeti.Manifold
