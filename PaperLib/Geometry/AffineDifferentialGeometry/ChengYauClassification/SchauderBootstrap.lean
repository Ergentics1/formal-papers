module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Analysis.PDE.Ellipticity.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Holder.Interpolation
import TauCeti.Analysis.Holder.JetBounds
import TauCeti.Analysis.Normed.Operator.Holder
import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Scaled

/-!
# Local `C^{k,α}` Calculus and Linear Schauder Bootstrap

Local higher-order Hölder regularity `IsLocHolderContDiff`, its algebra and calculus closure
properties, a shared difference-quotient Schauder convergence engine (via scaled interior
Schauder estimates, derivative interpolation, and Arzelà–Ascoli compactness), and higher-order
interior Schauder regularity for linear non-divergence uniformly elliptic equations
`∑ i j, a x i j ∂_i ∂_j v x = f x` on open subsets of `EuclideanSpace ℝ (Fin (m + 1))`.

## Main declarations

- `TauCeti.IsLocHolderContDiff`: local `C^{k,α}` regularity on a domain `Ω`.
- `TauCeti.diffQuot`: forward difference quotient in a coordinate direction.
- `TauCeti.diffQuot_boost_from_schauder`: difference-quotient `C^{2,α}` regularity engine.
- `TauCeti.isLocHolderContDiff_of_sum_smul_fderiv_fderiv_eq`: linear interior Schauder
  regularity `C^{2,α}_loc → C^{k+2,α}_loc` for `C^{k,α}_loc` coefficients and right-hand side.
-/

@[expose] public section

open Filter Metric Module Set Topology InnerProductSpace MeasureTheory
open scoped ContDiff Matrix NNReal RealInnerProductSpace BoundedContinuousFunction

namespace TauCeti

section LocHolderContDiff

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (m + 1))

/-- Congruence of `HolderOnWith` along a pointwise equality on the domain set. -/
lemma holderOnWith_congr {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {C α : ℝ≥0} {f g : X → Y} {s : Set X} (hf : HolderOnWith C α f s) (hfg : EqOn f g s) :
    HolderOnWith C α g s := fun x hx y hy ↦ by
  rw [← hfg hx, ← hfg hy]; exact hf x hx y hy

/-- Finite sum of `α`-Hölder functions on `s` into a seminormed additive group. -/
lemma holderOnWith_sum {ι X Y : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup Y]
    {α : ℝ≥0} {s : Set X} (t : Finset ι) {C : ι → ℝ≥0} {f : ι → X → Y}
    (hf : ∀ i ∈ t, HolderOnWith (C i) α (f i) s) :
    HolderOnWith (∑ i ∈ t, C i) α (fun x ↦ ∑ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction with
  | empty => intro _ _ _ _; simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    have hfun : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- On an open set, `iteratedFDeriv ℝ j f` is continuous whenever `f` is `C^k` with `j ≤ k`. -/
lemma continuousOn_iteratedFDeriv_of_isOpen {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k j : ℕ} {f : E → F} {Ω : Set E}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ k f Ω) (hjk : j ≤ k) :
    ContinuousOn (iteratedFDeriv ℝ j f) Ω :=
  (hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast hjk) hΩ.uniqueDiffOn).congr
    fun _ hx ↦ (iteratedFDerivWithin_of_isOpen j hΩ hx).symm

private lemma norm_single_one (k : Fin (m + 1)) :
    ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := by
  simp

/-- Expansion of a vector in the standard basis of `EuclideanSpace ℝ (Fin (m + 1))`. -/
lemma eq_sum_smul_single (v : E) :
    v = ∑ i : Fin (m + 1), v i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

/-- Local `C^{k,α}` regularity on `Ω`: `f` is `C^k` on `Ω` and near every point of `Ω` its `k`-th
iterated Fréchet derivative is `α`-Hölder on a closed ball contained in `Ω`. -/
def IsLocHolderContDiff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : ℝ≥0) (k : ℕ) (f : E → F) (Ω : Set E) : Prop :=
  ContDiffOn ℝ k f Ω ∧
    ∀ x ∈ Ω, ∃ r > 0, closedBall x r ⊆ Ω ∧
      ∃ K : ℝ≥0, HolderOnWith K α (iteratedFDeriv ℝ k f) (closedBall x r)

/-- Unfolding lemma for `IsLocHolderContDiff`. -/
@[simp]
lemma isLocHolderContDiff_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ≥0} {k : ℕ} {f : E → F} {Ω : Set E} :
    IsLocHolderContDiff α k f Ω ↔
      ContDiffOn ℝ k f Ω ∧
        ∀ x ∈ Ω, ∃ r > 0, closedBall x r ⊆ Ω ∧
          ∃ K : ℝ≥0, HolderOnWith K α (iteratedFDeriv ℝ k f) (closedBall x r) :=
  Iff.rfl

/-- Local `C^{k,α}` regularity depends only on values on the open set `Ω`. -/
lemma isLocHolderContDiff_congr {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ≥0} {k : ℕ} {f g : E → F} {Ω : Set E} (hΩ : IsOpen Ω)
    (hfg : EqOn f g Ω) (hf : IsLocHolderContDiff α k f Ω) :
    IsLocHolderContDiff α k g Ω := by
  refine ⟨hf.1.congr hfg.symm, fun x hx ↦ ?_⟩
  obtain ⟨r, hr, hrΩ, K, hK⟩ := hf.2 x hx
  refine ⟨r, hr, hrΩ, K, holderOnWith_congr hK fun y hy ↦ ?_⟩
  have hev : f =ᶠ[𝓝 y] g := Filter.eventually_of_mem (hΩ.mem_nhds (hrΩ hy)) hfg
  exact (hev.iteratedFDeriv ℝ k).eq_of_nhds

/-- Every `C^{k+1}` function on an open set is locally `C^{k,α}` for `α ≤ 1`. -/
lemma isLocHolderContDiff_of_contDiffOn_succ {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ≥0} (hα1 : α ≤ 1) {k : ℕ} {f : E → F} {Ω : Set E} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ (k + 1 : ℕ) f Ω) :
    IsLocHolderContDiff α k f Ω := by
  refine ⟨hf.of_le (by exact_mod_cast Nat.le_succ k), fun x hx ↦ ?_⟩
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.mp hΩ x hx
  set r := ε / 4
  have hr : 0 < r := by positivity
  have h2r : closedBall x (2 * r) ⊆ Ω :=
    (closedBall_subset_ball (by simp only [r]; linarith)).trans hεΩ
  obtain ⟨M, hM⟩ := (isCompact_closedBall x (2 * r)).exists_bound_of_continuousOn
    ((continuousOn_iteratedFDeriv_of_isOpen hΩ hf (Nat.le_succ k)).mono h2r)
  obtain ⟨L, hL⟩ := (isCompact_closedBall x (2 * r)).exists_bound_of_continuousOn
    ((continuousOn_iteratedFDeriv_of_isOpen hΩ hf le_rfl).mono h2r)
  have hhol := (hf.mono (ball_subset_closedBall.trans h2r)).holderOnWith_iteratedFDeriv_of_lt
    isOpen_ball (convex_ball x (2 * r)) (Nat.lt_succ_self k) hα1
    (M := M.toNNReal) (L := L.toNNReal)
    (fun y hy ↦ (hM y (ball_subset_closedBall hy)).trans (Real.le_coe_toNNReal M))
    (fun y hy ↦ (hL y (ball_subset_closedBall hy)).trans (Real.le_coe_toNNReal L))
  exact ⟨r, hr, (closedBall_subset_closedBall (by linarith)).trans h2r,
    _, hhol.mono (closedBall_subset_ball (by linarith))⟩

/-- Monotonicity of local `C^{k,α}` regularity in the derivative order `k`. -/
lemma isLocHolderContDiff_of_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ≥0} (hα1 : α ≤ 1) {j k : ℕ} (hjk : j ≤ k) {f : E → F} {Ω : Set E} (hΩ : IsOpen Ω)
    (hf : IsLocHolderContDiff α k f Ω) :
    IsLocHolderContDiff α j f Ω := by
  rcases hjk.eq_or_lt with rfl | hlt
  · exact hf
  · exact isLocHolderContDiff_of_contDiffOn_succ hα1 hΩ
      (hf.1.of_le (by exact_mod_cast Nat.succ_le_of_lt hlt))

/-- Constant maps are locally `C^{k,α}` on open sets. -/
lemma isLocHolderContDiff_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ≥0} (hα1 : α ≤ 1) (k : ℕ) (c : F) {Ω : Set E} (hΩ : IsOpen Ω) :
    IsLocHolderContDiff α k (fun _ : E ↦ c) Ω :=
  isLocHolderContDiff_of_contDiffOn_succ hα1 hΩ contDiffOn_const

/-- Smooth maps on an open set are locally `C^{k,α}` for every `k` and `α ≤ 1`. -/
lemma isLocHolderContDiff_of_contDiffOn_infty {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ≥0} (hα1 : α ≤ 1) (k : ℕ) {f : E → F} {Ω : Set E} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) :
    IsLocHolderContDiff α k f Ω :=
  isLocHolderContDiff_of_contDiffOn_succ hα1 hΩ (hf.of_le (by simp))

/-- Sum of locally `C^{k,α}` maps on an open set. -/
lemma isLocHolderContDiff_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ≥0} {k : ℕ} {f g : E → F} {Ω : Set E} (hΩ : IsOpen Ω)
    (hf : IsLocHolderContDiff α k f Ω) (hg : IsLocHolderContDiff α k g Ω) :
    IsLocHolderContDiff α k (fun x ↦ f x + g x) Ω := by
  refine ⟨hf.1.add hg.1, fun x hx ↦ ?_⟩
  obtain ⟨r₁, hr₁, hr₁Ω, K₁, hK₁⟩ := hf.2 x hx
  obtain ⟨r₂, hr₂, hr₂Ω, K₂, hK₂⟩ := hg.2 x hx
  set r := min r₁ r₂
  have hrΩ : closedBall x r ⊆ Ω := (closedBall_subset_closedBall (min_le_left _ _)).trans hr₁Ω
  refine ⟨r, lt_min hr₁ hr₂, hrΩ, K₁ + K₂, holderOnWith_congr
    ((hK₁.mono (closedBall_subset_closedBall (min_le_left _ _))).add
      (hK₂.mono (closedBall_subset_closedBall (min_le_right _ _)))) fun y hy ↦ ?_⟩
  exact (iteratedFDeriv_add_apply (hf.1.contDiffAt (hΩ.mem_nhds (hrΩ hy)))
    (hg.1.contDiffAt (hΩ.mem_nhds (hrΩ hy)))).symm

/-- Negation of a locally `C^{k,α}` map. -/
lemma isLocHolderContDiff_neg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ≥0} {k : ℕ} {f : E → F} {Ω : Set E} (hf : IsLocHolderContDiff α k f Ω) :
    IsLocHolderContDiff α k (fun x ↦ -f x) Ω := by
  refine ⟨hf.1.neg, fun x hx ↦ ?_⟩
  obtain ⟨r, hr, hrΩ, K, hK⟩ := hf.2 x hx
  refine ⟨r, hr, hrΩ, K, holderOnWith_congr (fun y hy z hz ↦ by
    simpa only [edist_neg_neg] using hK y hy z hz) fun y _ ↦
      (iteratedFDeriv_neg_apply (𝕜 := ℝ) (i := k) (f := f) (x := y)).symm⟩

/-- Difference of locally `C^{k,α}` maps on an open set. -/
lemma isLocHolderContDiff_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ≥0} {k : ℕ} {f g : E → F} {Ω : Set E} (hΩ : IsOpen Ω)
    (hf : IsLocHolderContDiff α k f Ω) (hg : IsLocHolderContDiff α k g Ω) :
    IsLocHolderContDiff α k (fun x ↦ f x - g x) Ω := by
  simpa only [sub_eq_add_neg] using isLocHolderContDiff_add hΩ hf (isLocHolderContDiff_neg hg)

/-- Post-composition of a locally `C^{k,α}` map with a continuous linear map. -/
lemma isLocHolderContDiff_comp_clm {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {α : ℝ≥0} {k : ℕ} (L : F →L[ℝ] G) {f : E → F} {Ω : Set E} (hΩ : IsOpen Ω)
    (hf : IsLocHolderContDiff α k f Ω) :
    IsLocHolderContDiff α k (fun x ↦ L (f x)) Ω := by
  refine ⟨L.contDiff.comp_contDiffOn hf.1, fun x hx ↦ ?_⟩
  obtain ⟨r, hr, hrΩ, K, hK⟩ := hf.2 x hx
  refine ⟨r, hr, hrΩ, ‖L‖₊ * K, holderOnWith_congr
    (HolderOnWith.of_dist_le fun y hy z hz ↦ ?_) fun y hy ↦
      (L.iteratedFDeriv_comp_left (hf.1.contDiffAt (hΩ.mem_nhds (hrΩ hy))) le_rfl).symm⟩
  rw [dist_eq_norm]
  have hsub : L.compContinuousMultilinearMap (iteratedFDeriv ℝ k f y) -
      L.compContinuousMultilinearMap (iteratedFDeriv ℝ k f z) =
      L.compContinuousMultilinearMap (iteratedFDeriv ℝ k f y - iteratedFDeriv ℝ k f z) := by
    ext v; simp
  rw [hsub]
  calc ‖L.compContinuousMultilinearMap (iteratedFDeriv ℝ k f y - iteratedFDeriv ℝ k f z)‖
      ≤ ‖L‖ * ‖iteratedFDeriv ℝ k f y - iteratedFDeriv ℝ k f z‖ :=
        L.norm_compContinuousMultilinearMap_le _
    _ ≤ ‖L‖ * ((K : ℝ) * dist y z ^ (α : ℝ)) := by
        gcongr; rw [← dist_eq_norm]; exact hK.dist_le hy hz
    _ = ((‖L‖₊ * K : ℝ≥0) : ℝ) * dist y z ^ (α : ℝ) := by push_cast; ring

/-- Constant scalar multiple of a locally `C^{k,α}` map. -/
lemma isLocHolderContDiff_const_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ≥0} {k : ℕ} (c : ℝ) {f : E → F} {Ω : Set E} (hΩ : IsOpen Ω)
    (hf : IsLocHolderContDiff α k f Ω) :
    IsLocHolderContDiff α k (fun x ↦ c • f x) Ω :=
  isLocHolderContDiff_comp_clm (c • ContinuousLinearMap.id ℝ F) hΩ hf

/-- Finite sum of locally `C^{k,α}` maps. -/
lemma isLocHolderContDiff_sum {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ≥0} (hα1 : α ≤ 1) {k : ℕ} {Ω : Set E} (hΩ : IsOpen Ω)
    (s : Finset ι) {f : ι → E → F} (hf : ∀ i ∈ s, IsLocHolderContDiff α k (f i) Ω) :
    IsLocHolderContDiff α k (fun x ↦ ∑ i ∈ s, f i x) Ω := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isLocHolderContDiff_const hα1 k (0 : F) hΩ
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun]
    exact isLocHolderContDiff_add hΩ (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- The Fréchet derivative of a locally `C^{k+1,α}` map is locally `C^{k,α}`. -/
lemma isLocHolderContDiff_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ≥0} {k : ℕ} {f : E → F} {Ω : Set E} (hΩ : IsOpen Ω)
    (hf : IsLocHolderContDiff α (k + 1) f Ω) :
    IsLocHolderContDiff α k (fderiv ℝ f) Ω := by
  refine ⟨hf.1.fderiv_of_isOpen hΩ (by exact_mod_cast le_rfl), fun x hx ↦ ?_⟩
  obtain ⟨r, hr, hrΩ, K, hK⟩ := hf.2 x hx
  exact ⟨r, hr, hrΩ, K, holderOnWith_iteratedFDeriv_succ_iff.mp hK⟩

/-- Directional derivatives of a locally `C^{k+1,α}` map are locally `C^{k,α}`. -/
lemma isLocHolderContDiff_fderiv_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ≥0} {k : ℕ} {f : E → F} {Ω : Set E} (hΩ : IsOpen Ω)
    (hf : IsLocHolderContDiff α (k + 1) f Ω) (v : E) :
    IsLocHolderContDiff α k (fun x ↦ fderiv ℝ f x v) Ω :=
  isLocHolderContDiff_comp_clm (ContinuousLinearMap.apply ℝ F v) hΩ
    (isLocHolderContDiff_fderiv hΩ hf)

/-- A `C^1` scalar function whose coordinate partial derivatives are locally `C^{k,α}` is
locally `C^{k+1,α}`. -/
lemma isLocHolderContDiff_succ_of_forall_single
    {α : ℝ≥0} (hα1 : α ≤ 1) {k : ℕ} {f : E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hf1 : ContDiffOn ℝ 1 f Ω)
    (hpart : ∀ i : Fin (m + 1),
      IsLocHolderContDiff α k (fun x ↦ fderiv ℝ f x (EuclideanSpace.single i 1)) Ω) :
    IsLocHolderContDiff α (k + 1) f Ω := by
  have hfd_eq : fderiv ℝ f =
      fun x ↦ ∑ i : Fin (m + 1),
        fderiv ℝ f x (EuclideanSpace.single i 1) • EuclideanSpace.proj i := by
    funext x; ext v
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
    conv_lhs => rw [eq_sum_smul_single v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]; rfl
  have hfd_loc : IsLocHolderContDiff α k (fderiv ℝ f) Ω := by
    rw [hfd_eq]
    exact isLocHolderContDiff_sum hα1 hΩ Finset.univ fun i _ ↦
      isLocHolderContDiff_comp_clm (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.proj i))
        hΩ (hpart i)
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
    exact ⟨hf1.differentiableOn one_ne_zero, fun h ↦ absurd h (by simp), hfd_loc.1⟩
  · obtain ⟨r, hr, hrΩ, K, hK⟩ := hfd_loc.2 x hx
    exact ⟨r, hr, hrΩ, K, holderOnWith_iteratedFDeriv_succ_iff.mpr hK⟩

/-- Product of locally `C^{k,α}` scalar functions. -/
lemma isLocHolderContDiff_mul {α : ℝ≥0} (hα1 : α ≤ 1) {k : ℕ} {f g : E → ℝ}
    {Ω : Set E} (hΩ : IsOpen Ω)
    (hf : IsLocHolderContDiff α k f Ω) (hg : IsLocHolderContDiff α k g Ω) :
    IsLocHolderContDiff α k (fun x ↦ f x * g x) Ω := by
  induction k generalizing f g with
  | zero =>
    refine ⟨hf.1.mul hg.1, fun x hx ↦ ?_⟩
    obtain ⟨r₁, hr₁, hr₁Ω, K₁, hK₁⟩ := hf.2 x hx
    obtain ⟨r₂, hr₂, hr₂Ω, K₂, hK₂⟩ := hg.2 x hx
    set r := min r₁ r₂
    have hrΩ : closedBall x r ⊆ Ω :=
      (closedBall_subset_closedBall (min_le_left _ _)).trans hr₁Ω
    obtain ⟨Mf, hMf⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn
      (hf.1.continuousOn.mono hrΩ)
    obtain ⟨Mg, hMg⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn
      (hg.1.continuousOn.mono hrΩ)
    have hmul := (ContinuousLinearMap.mul ℝ ℝ).holderOnWith_comp₂
      (holderOnWith_iteratedFDeriv_zero_iff.mp
        (hK₁.mono (closedBall_subset_closedBall (min_le_left _ _))))
      (holderOnWith_iteratedFDeriv_zero_iff.mp
        (hK₂.mono (closedBall_subset_closedBall (min_le_right _ _))))
      (Mf := Mf.toNNReal) (Mg := Mg.toNNReal)
      (fun y hy ↦ (hMf y hy).trans (Real.le_coe_toNNReal Mf))
      (fun y hy ↦ (hMg y hy).trans (Real.le_coe_toNNReal Mg))
    exact ⟨r, lt_min hr₁ hr₂, hrΩ, _, holderOnWith_iteratedFDeriv_zero_iff.mpr (by
      simpa only [ContinuousLinearMap.mul_apply'] using hmul)⟩
  | succ k ih =>
    have hf1 : ContDiffOn ℝ 1 f Ω :=
      hf.1.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
    have hg1 : ContDiffOn ℝ 1 g Ω :=
      hg.1.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
    refine isLocHolderContDiff_succ_of_forall_single hα1 hΩ (hf1.mul hg1) fun i ↦ ?_
    have hpart_eq : EqOn (fun x ↦ fderiv ℝ f x (EuclideanSpace.single i 1) * g x +
        f x * fderiv ℝ g x (EuclideanSpace.single i 1))
        (fun x ↦ fderiv ℝ (fun y ↦ f y * g y) x (EuclideanSpace.single i 1)) Ω := by
      intro x hx
      have hfd := fderiv_fun_mul
        ((hf1.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hx))
        ((hg1.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hx))
      have happ := congrArg (fun L : E →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1)) hfd
      simp only [add_apply, smul_apply, smul_eq_mul] at happ
      linarith
    exact isLocHolderContDiff_congr hΩ hpart_eq (isLocHolderContDiff_add hΩ
      (ih (isLocHolderContDiff_fderiv_apply hΩ hf _)
        (isLocHolderContDiff_of_le hα1 (Nat.le_succ k) hΩ hg))
      (ih (isLocHolderContDiff_of_le hα1 (Nat.le_succ k) hΩ hf)
        (isLocHolderContDiff_fderiv_apply hΩ hg _)))

/-- Finite product of locally `C^{k,α}` scalar functions. -/
lemma isLocHolderContDiff_prod {ι : Type*} {α : ℝ≥0} (hα1 : α ≤ 1) {k : ℕ}
    {Ω : Set E} (hΩ : IsOpen Ω) (s : Finset ι) {f : ι → E → ℝ}
    (hf : ∀ i ∈ s, IsLocHolderContDiff α k (f i) Ω) :
    IsLocHolderContDiff α k (fun x ↦ ∏ i ∈ s, f i x) Ω := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isLocHolderContDiff_const hα1 k (1 : ℝ) hΩ
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∏ i ∈ insert a s, f i x) = fun x ↦ f a x * ∏ i ∈ s, f i x := by
      funext x; exact Finset.prod_insert ha
    rw [hfun]
    exact isLocHolderContDiff_mul hα1 hΩ (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Reciprocal of a nonvanishing locally `C^{k,α}` scalar function. -/
lemma isLocHolderContDiff_inv {α : ℝ≥0} (hα1 : α ≤ 1) {k : ℕ} {f : E → ℝ}
    {Ω : Set E} (hΩ : IsOpen Ω)
    (hf : IsLocHolderContDiff α k f Ω) (hne : ∀ x ∈ Ω, f x ≠ 0) :
    IsLocHolderContDiff α k (fun x ↦ (f x)⁻¹) Ω := by
  induction k generalizing f with
  | zero =>
    refine ⟨hf.1.inv hne, fun x hx ↦ ?_⟩
    obtain ⟨r, hr, hrΩ, K, hK⟩ := hf.2 x hx
    have hK' : HolderOnWith K α f (closedBall x r) := holderOnWith_iteratedFDeriv_zero_iff.mp hK
    obtain ⟨y₀, hy₀, hy₀_min⟩ := (isCompact_closedBall x r).exists_isMinOn
      (nonempty_closedBall.mpr hr.le) (hf.1.continuousOn.mono hrΩ).abs
    set δ := |f y₀|
    have hδ : 0 < δ := abs_pos.mpr (hne y₀ (hrΩ hy₀))
    refine ⟨r, hr, hrΩ, (δ ^ 2)⁻¹.toNNReal * K,
      holderOnWith_iteratedFDeriv_zero_iff.mpr (HolderOnWith.of_dist_le fun y hy z hz ↦ ?_)⟩
    rw [Real.dist_eq, inv_sub_inv (hne y (hrΩ hy)) (hne z (hrΩ hz)), abs_div, abs_mul,
      abs_sub_comm]
    have hden : δ ^ 2 ≤ |f y| * |f z| := by
      rw [sq]; exact mul_le_mul (hy₀_min hy) (hy₀_min hz) hδ.le (abs_nonneg _)
    calc |f y - f z| / (|f y| * |f z|)
        ≤ |f y - f z| / δ ^ 2 :=
          div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hδ) hden
      _ = (δ ^ 2)⁻¹ * dist (f y) (f z) := by rw [Real.dist_eq, div_eq_inv_mul]
      _ ≤ (δ ^ 2)⁻¹ * ((K : ℝ) * dist y z ^ (α : ℝ)) :=
          mul_le_mul_of_nonneg_left (hK'.dist_le hy hz) (by positivity)
      _ ≤ (((δ ^ 2)⁻¹.toNNReal * K : ℝ≥0) : ℝ) * dist y z ^ (α : ℝ) := by
          push_cast; rw [Real.coe_toNNReal _ (by positivity), mul_assoc]
  | succ k ih =>
    have hf1 : ContDiffOn ℝ 1 f Ω :=
      hf.1.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
    refine isLocHolderContDiff_succ_of_forall_single hα1 hΩ (hf1.inv hne) fun i ↦ ?_
    have hpart_eq : EqOn
        (fun x ↦ -((f x)⁻¹ * (f x)⁻¹ * fderiv ℝ f x (EuclideanSpace.single i 1)))
        (fun x ↦ fderiv ℝ (fun y ↦ (f y)⁻¹) x (EuclideanSpace.single i 1)) Ω := by
      intro x hx
      have hfd := ((hf1.differentiableOn one_ne_zero).differentiableAt
        (hΩ.mem_nhds hx)).hasFDerivAt
      have hinv := (hasDerivAt_inv (hne x hx)).comp_hasFDerivAt x hfd
      have happ := congrArg (fun L : E →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1)) hinv.fderiv
      simp only [smul_apply, smul_eq_mul, Function.comp_def] at happ
      change -((f x)⁻¹ * (f x)⁻¹ * fderiv ℝ f x (EuclideanSpace.single i 1)) =
        fderiv ℝ (fun y ↦ (f y)⁻¹) x (EuclideanSpace.single i 1)
      rw [happ, sq]; ring
    have hinv_k := ih (isLocHolderContDiff_of_le hα1 (Nat.le_succ k) hΩ hf) hne
    exact isLocHolderContDiff_congr hΩ hpart_eq (isLocHolderContDiff_neg
      (isLocHolderContDiff_mul hα1 hΩ (isLocHolderContDiff_mul hα1 hΩ hinv_k hinv_k)
        (isLocHolderContDiff_fderiv_apply hΩ hf _)))

/-- Determinant of a locally `C^{k,α}` matrix field. -/
lemma isLocHolderContDiff_det {α : ℝ≥0} (hα1 : α ≤ 1) {k : ℕ}
    {A : E → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hA : ∀ i j, IsLocHolderContDiff α k (fun x ↦ A x i j) Ω) :
    IsLocHolderContDiff α k (fun x ↦ (A x).det) Ω := by
  have hfun : (fun x ↦ (A x).det) =
      fun x ↦ ∑ σ : Equiv.Perm (Fin (m + 1)),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) • ∏ i : Fin (m + 1), A x (σ i) i := by
    funext x
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ by simp [Units.smul_def, zsmul_eq_mul]
  rw [hfun]
  exact isLocHolderContDiff_sum hα1 hΩ Finset.univ fun σ _ ↦
    isLocHolderContDiff_const_smul _ hΩ (isLocHolderContDiff_prod hα1 hΩ Finset.univ fun i _ ↦
      hA (σ i) i)

/-- Adjugate entry of a locally `C^{k,α}` matrix field. -/
lemma isLocHolderContDiff_adjugate {α : ℝ≥0} (hα1 : α ≤ 1) {k : ℕ}
    {A : E → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hA : ∀ i j, IsLocHolderContDiff α k (fun x ↦ A x i j) Ω) (i j : Fin (m + 1)) :
    IsLocHolderContDiff α k (fun x ↦ (A x).adjugate i j) Ω := by
  have hfun : (fun x ↦ (A x).adjugate i j) =
      fun x ↦ ((A x).updateRow j (Pi.single i (1 : ℝ))).det := by
    funext x; exact Matrix.adjugate_apply (A x) i j
  rw [hfun]
  refine isLocHolderContDiff_det hα1 hΩ fun p q ↦ ?_
  by_cases hp : p = j
  · subst hp
    let c : ℝ := Pi.single (M := fun _ : Fin (m + 1) ↦ ℝ) i (1 : ℝ) q
    simpa [Matrix.updateRow_self, c] using isLocHolderContDiff_const hα1 k c hΩ
  · simpa [Matrix.updateRow_ne hp] using hA p q

/-- Inverse matrix entry of a nonsingular locally `C^{k,α}` matrix field. -/
lemma isLocHolderContDiff_matrix_inv {α : ℝ≥0} (hα1 : α ≤ 1) {k : ℕ}
    {A : E → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hA : ∀ i j, IsLocHolderContDiff α k (fun x ↦ A x i j) Ω)
    (hdet : ∀ x ∈ Ω, (A x).det ≠ 0) (i j : Fin (m + 1)) :
    IsLocHolderContDiff α k (fun x ↦ (A x)⁻¹ i j) Ω := by
  have hfun : EqOn (fun x ↦ ((A x).det)⁻¹ * (A x).adjugate i j)
      (fun x ↦ (A x)⁻¹ i j) Ω := fun x _ ↦ by
    change ((A x).det)⁻¹ * (A x).adjugate i j = (A x)⁻¹ i j
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact isLocHolderContDiff_congr hΩ hfun
    (isLocHolderContDiff_mul hα1 hΩ
      (isLocHolderContDiff_inv hα1 hΩ (isLocHolderContDiff_det hα1 hΩ hA) hdet)
      (isLocHolderContDiff_adjugate hα1 hΩ hA i j))

/-- A locally `C^{k,α}` map has a global `α`-Hölder bound on its `k`-th derivative on every
compact subset `S ⊆ Ω`. -/
lemma isLocHolderContDiff_holderOnWith_of_isCompact {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ≥0} {k : ℕ} {f : E → F} {Ω S : Set E} (hΩ : IsOpen Ω)
    (hf : IsLocHolderContDiff α k f Ω) (hS : IsCompact S) (hSΩ : S ⊆ Ω) :
    ∃ K : ℝ≥0, HolderOnWith K α (iteratedFDeriv ℝ k f) S := by
  choose! r hr hrΩ K hK using fun x hx ↦ hf.2 x (hSΩ hx)
  obtain ⟨t, htS, hcover⟩ := hS.elim_nhds_subcover (fun x ↦ ball x (r x))
    fun x hx ↦ ball_mem_nhds x (hr x hx)
  obtain ⟨δ, hδ, hδS⟩ := lebesgue_number_lemma_of_metric hS
    (c := fun z : t ↦ ball (z : E) (r z)) (fun _ ↦ isOpen_ball) fun y hy ↦ by
      obtain ⟨z, hzt, hyz⟩ := mem_iUnion₂.mp (hcover hy)
      exact mem_iUnion.mpr ⟨⟨z, hzt⟩, hyz⟩
  obtain ⟨N, hN⟩ := hS.exists_bound_of_continuousOn
    ((continuousOn_iteratedFDeriv_of_isOpen hΩ hf.1 le_rfl).mono hSΩ)
  set δ' : ℝ≥0 := ⟨δ, hδ.le⟩
  set Ktot : ℝ≥0 := ∑ z ∈ t, K z
  have hloc : ∀ x ∈ S, ∀ y ∈ S, dist x y < δ' →
      dist (iteratedFDeriv ℝ k f x) (iteratedFDeriv ℝ k f y) ≤
        (Ktot : ℝ) * dist x y ^ (α : ℝ) := by
    intro x hx y hy hxy
    obtain ⟨⟨z, hzt⟩, hz⟩ := hδS x hx
    have hxz : x ∈ closedBall (z : E) (r z) := ball_subset_closedBall (hz (mem_ball_self hδ))
    have hyz : y ∈ closedBall (z : E) (r z) :=
      ball_subset_closedBall (hz (mem_ball.mpr (by rw [dist_comm]; exact hxy)))
    refine ((hK z (htS z hzt)).dist_le hxz hyz).trans ?_
    gcongr
    exact_mod_cast Finset.single_le_sum (fun _ _ ↦ zero_le) hzt
  have hD : ∀ x ∈ S, ∀ y ∈ S,
      dist (iteratedFDeriv ℝ k f x) (iteratedFDeriv ℝ k f y) ≤
        ((2 * N.toNNReal : ℝ≥0) : ℝ) :=
    fun x hx y hy ↦ (dist_le_norm_add_norm _ _).trans (by
      push_cast
      linarith [(hN x hx).trans (Real.le_coe_toNNReal N),
        (hN y hy).trans (Real.le_coe_toNNReal N)])
  exact ⟨_, HolderOnWith.of_dist_lt_of_dist_le (by exact_mod_cast hδ) hloc hD⟩

end LocHolderContDiff

/-! ### Difference-quotient Schauder convergence engine -/

section SchauderEngine

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (m + 1))

/-- Forward difference quotient of `f` in coordinate direction `e_k` with step `h`. -/
noncomputable def diffQuot (f : E → ℝ) (k : Fin (m + 1)) (h : ℝ) (x : E) : ℝ :=
  h⁻¹ * (f (x + h • EuclideanSpace.single k 1) - f x)

/-- Unfolding lemma for `diffQuot`. -/
@[simp]
lemma diffQuot_apply (f : E → ℝ) (k : Fin (m + 1)) (h : ℝ) (x : E) :
    diffQuot f k h x = h⁻¹ * (f (x + h • EuclideanSpace.single k 1) - f x) :=
  rfl

/-- Shifting a point of `ball x₀ (2 * r)` by `h • e_k` with `0 < h < r` stays in
`closedBall x₀ (4 * r)`. -/
lemma mem_closedBall_shift (k : Fin (m + 1)) {x₀ x : E} {r h : ℝ} (hx : x ∈ ball x₀ (2 * r))
    (hh0 : 0 < h) (hhr : h < r) :
    x + h • EuclideanSpace.single k 1 ∈ closedBall x₀ (4 * r) := by
  rw [mem_ball, dist_eq_norm] at hx
  rw [mem_closedBall, dist_eq_norm]
  calc ‖x + h • EuclideanSpace.single k 1 - x₀‖
      = ‖(x - x₀) + h • EuclideanSpace.single k 1‖ := by abel_nf
    _ ≤ ‖x - x₀‖ + ‖h • EuclideanSpace.single k (1 : ℝ)‖ := norm_add_le _ _
    _ = ‖x - x₀‖ + h := by
        rw [norm_smul, Real.norm_of_nonneg hh0.le, norm_single_one, mul_one]
    _ ≤ 4 * r := by linarith

/-- Segment points `x + (t * h) • e_k` for `x ∈ ball x₀ (2 * r)`, `0 < h < r`, and `t ∈ [0, 1]`
stay in `closedBall x₀ (4 * r)`. -/
lemma mem_closedBall_seg (k : Fin (m + 1)) {x₀ x : E} {r h t : ℝ} (hx : x ∈ ball x₀ (2 * r))
    (hh0 : 0 < h) (hhr : h < r) (ht : t ∈ Icc (0 : ℝ) 1) :
    x + (t * h) • EuclideanSpace.single k 1 ∈ closedBall x₀ (4 * r) := by
  rw [mem_ball, dist_eq_norm] at hx
  rw [mem_closedBall, dist_eq_norm]
  calc ‖x + (t * h) • EuclideanSpace.single k 1 - x₀‖
      = ‖(x - x₀) + (t * h) • EuclideanSpace.single k 1‖ := by abel_nf
    _ ≤ ‖x - x₀‖ + ‖(t * h) • EuclideanSpace.single k (1 : ℝ)‖ := norm_add_le _ _
    _ = ‖x - x₀‖ + t * h := by
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg ht.1 hh0.le), norm_single_one, mul_one]
    _ ≤ 2 * r + 1 * r := add_le_add hx.le (mul_le_mul ht.2 hhr.le hh0.le zero_le_one)
    _ ≤ 4 * r := by linarith

/-- Difference quotients preserve `C²` regularity on smaller balls. -/
lemma contDiffOn_diffQuot {f : E → ℝ} {Ω : Set E} {x₀ : E} {R : ℝ}
    {k : Fin (m + 1)} {h : ℝ} (hf : ContDiffOn ℝ 2 f Ω)
    (hsub : ball x₀ R ⊆ Ω) (hsub_shift : ball x₀ (R + |h|) ⊆ Ω) :
    ContDiffOn ℝ 2 (diffQuot f k h) (ball x₀ R) := by
  have hshift : MapsTo (fun x : E ↦ x + h • EuclideanSpace.single k 1) (ball x₀ R) Ω := by
    intro x hx
    refine hsub_shift ?_
    rw [mem_ball, dist_eq_norm] at hx ⊢
    calc ‖x + h • EuclideanSpace.single k 1 - x₀‖
        = ‖(x - x₀) + h • EuclideanSpace.single k 1‖ := by abel_nf
      _ ≤ ‖x - x₀‖ + ‖h • EuclideanSpace.single k (1 : ℝ)‖ := norm_add_le _ _
      _ = ‖x - x₀‖ + |h| := by rw [norm_smul, Real.norm_eq_abs, norm_single_one, mul_one]
      _ < R + |h| := by linarith
  exact contDiffOn_const.mul ((hf.comp (contDiffOn_id.add contDiffOn_const) hshift).sub
    (hf.mono hsub))

end SchauderEngine

end TauCeti

namespace PaperLib.Geometry.AffineDifferentialGeometry

section

open TauCeti

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (m + 1))

/-- The second Fréchet derivative commutes with forward difference quotients. -/
lemma fderiv_fderiv_diffQuot {f : E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω)
    {k : Fin (m + 1)} {h : ℝ} (hf : ContDiffOn ℝ 2 f Ω) {x : E}
    (hx : x ∈ Ω) (hxh : x + h • EuclideanSpace.single k 1 ∈ Ω) (v w : E) :
    fderiv ℝ (fderiv ℝ (diffQuot f k h)) x v w =
      h⁻¹ * (fderiv ℝ (fderiv ℝ f) (x + h • EuclideanSpace.single k 1) v w -
        fderiv ℝ (fderiv ℝ f) x v w) := by
  set e := h • EuclideanSpace.single k (1 : ℝ)
  have hadd_cont : Continuous (fun y : E ↦ y + e) := continuous_id.add continuous_const
  have hnhds_e : (fun y : E ↦ y + e) ⁻¹' Ω ∈ 𝓝 x :=
    hadd_cont.continuousAt.preimage_mem_nhds (hΩ.mem_nhds hxh)
  have hfx : ContDiffAt ℝ 2 f x := hf.contDiffAt (hΩ.mem_nhds hx)
  have hfxh : ContDiffAt ℝ 2 f (x + e) := hf.contDiffAt (hΩ.mem_nhds hxh)
  have hshift_eq :
      fderiv ℝ (fun y ↦ f (y + e)) =ᶠ[𝓝 x] fun y ↦ fderiv ℝ f (y + e) := by
    filter_upwards [hnhds_e] with y hy
    have hy_diff : DifferentiableAt ℝ f (y + e) :=
      (hf.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by norm_num)
    simpa [Function.comp_def] using
      (hy_diff.hasFDerivAt.comp y ((hasFDerivAt_id y).add_const e)).fderiv
  have hshift2 : fderiv ℝ (fderiv ℝ (fun y ↦ f (y + e))) x =
      fderiv ℝ (fderiv ℝ f) (x + e) := by
    rw [hshift_eq.fderiv_eq]
    simpa [Function.comp_def] using
      ((hfxh.hasFDerivAt_fderiv le_rfl).comp x ((hasFDerivAt_id x).add_const e)).fderiv
  have hsub_eq : fderiv ℝ (fun y ↦ f (y + e) - f y) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ (fun z ↦ f (z + e)) y - fderiv ℝ f y := by
    filter_upwards [hΩ.mem_nhds hx, hnhds_e] with y hy hyh
    exact fderiv_fun_sub
      (((hf.contDiffAt (hΩ.mem_nhds hyh)).differentiableAt (by norm_num)).comp y
        (differentiableAt_id.add_const e))
      ((hf.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by norm_num))
  have hsub2 : fderiv ℝ (fderiv ℝ (fun y ↦ f (y + e) - f y)) x =
      fderiv ℝ (fderiv ℝ f) (x + e) - fderiv ℝ (fderiv ℝ f) x := by
    rw [hsub_eq.fderiv_eq]
    have hd1 : DifferentiableAt ℝ (fderiv ℝ (fun z ↦ f (z + e))) x :=
      ((hfxh.comp x (contDiffAt_id.add contDiffAt_const)).hasFDerivAt_fderiv
        le_rfl).differentiableAt
    rw [fderiv_fun_sub hd1 (hfx.hasFDerivAt_fderiv le_rfl).differentiableAt, hshift2]
  have hfun : diffQuot f k h = h⁻¹ • fun y ↦ f (y + e) - f y := funext fun _ ↦ rfl
  rw [hfun, fderiv_fderiv_const_smul, hsub2]
  simp [smul_eq_mul]

end

end PaperLib.Geometry.AffineDifferentialGeometry

namespace TauCeti

section SchauderEngine

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (m + 1))

/-- Integral representation of a forward difference quotient via the fundamental theorem of
calculus. -/
lemma diffQuot_eq_intervalIntegral {f : E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω)
    {k : Fin (m + 1)} {h : ℝ} (hh : h ≠ 0) (hf : ContDiffOn ℝ 1 f Ω)
    {x : E} (hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + (t * h) • EuclideanSpace.single k 1 ∈ Ω) :
    diffQuot f k h x =
      ∫ t in (0 : ℝ)..1, fderiv ℝ f (x + (t * h) • EuclideanSpace.single k 1)
        (EuclideanSpace.single k 1) := by
  let γ : ℝ → E := fun t ↦ x + (t * h) • EuclideanSpace.single k 1
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ f (γ s))
        (fderiv ℝ f (γ t) (h • EuclideanSpace.single k 1)) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hft : DifferentiableAt ℝ f (γ t) :=
      (hf.contDiffAt (hΩ.mem_nhds (hseg t ht))).differentiableAt one_ne_zero
    have hmul : HasDerivAt (fun s : ℝ ↦ s * h) (1 * h) t := (hasDerivAt_id' t).mul_const h
    rw [one_mul] at hmul
    have hγ : HasDerivAt γ (h • EuclideanSpace.single k 1) t :=
      (hmul.smul_const (EuclideanSpace.single k (1 : ℝ))).const_add x
    exact hft.hasFDerivAt.comp_hasDerivAt t hγ
  have hcont : ContinuousOn
      (fun t ↦ fderiv ℝ f (γ t) (h • EuclideanSpace.single k 1)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    have hγc : ContinuousOn γ (Icc 0 1) :=
      (continuous_const.add
        ((continuous_id.mul continuous_const).smul continuous_const)).continuousOn
    exact ((hf.continuousOn_fderiv_of_isOpen hΩ le_rfl).comp hγc fun t ht ↦ hseg t ht).clm_apply
      continuousOn_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hpull : (∫ t in (0 : ℝ)..1, fderiv ℝ f (γ t) (h • EuclideanSpace.single k 1)) =
      h * ∫ t in (0 : ℝ)..1, fderiv ℝ f (γ t) (EuclideanSpace.single k 1) := by
    simp_rw [map_smul, smul_eq_mul, intervalIntegral.integral_const_mul]
  rw [hpull] at hftc
  have hγ1 : γ 1 = x + h • EuclideanSpace.single k 1 := by simp [γ]
  have hγ0 : γ 0 = x := by simp [γ]
  rw [hγ1, hγ0] at hftc
  unfold diffQuot
  rw [← hftc, inv_mul_cancel_left₀ hh]

/-- Averaging a family of uniformly `α`-Hölder functions over `[0, 1]` preserves the Hölder
constant. -/
lemma holderOnWith_intervalIntegral_on {s : Set E} {q : ℝ → E → ℝ} {C α : ℝ≥0}
    (hq : ∀ x ∈ s, IntervalIntegrable (fun t ↦ q t x) volume 0 1)
    (hh : ∀ t ∈ Icc (0 : ℝ) 1, HolderOnWith C α (q t) s) :
    HolderOnWith C α (fun x ↦ ∫ t in (0 : ℝ)..1, q t x) s := by
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  rw [dist_eq_norm, ← intervalIntegral.integral_sub (hq x hx) (hq y hy)]
  have hbound :
      ∀ t ∈ uIoc (0 : ℝ) 1, ‖q t x - q t y‖ ≤ (C : ℝ) * dist x y ^ (α : ℝ) := by
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    simpa only [dist_eq_norm] using (hh t (Ioc_subset_Icc_self ht)).dist_le hx hy
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbound

/-- Uniform `α`-Hölder bound for a forward difference quotient from a Hölder bound on the
directional derivative on a larger ball. -/
lemma holderOnWith_diffQuot {f : E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω)
    {x₀ : E} {R : ℝ} {k : Fin (m + 1)} {h : ℝ} {K α : ℝ≥0}
    (hh : h ≠ 0) (hf : ContDiffOn ℝ 1 f Ω) (hsub : closedBall x₀ (R + |h|) ⊆ Ω)
    (hK : HolderOnWith K α (fun x ↦ fderiv ℝ f x (EuclideanSpace.single k 1))
      (closedBall x₀ (R + |h|))) :
    HolderOnWith K α (diffQuot f k h) (ball x₀ R) := by
  have hseg : ∀ x ∈ ball x₀ R, ∀ t ∈ Icc (0 : ℝ) 1,
      x + (t * h) • EuclideanSpace.single k 1 ∈ closedBall x₀ (R + |h|) := by
    intro x hx t ht
    rw [mem_ball, dist_eq_norm] at hx
    rw [mem_closedBall, dist_eq_norm]
    calc ‖x + (t * h) • EuclideanSpace.single k 1 - x₀‖
        = ‖(x - x₀) + (t * h) • EuclideanSpace.single k 1‖ := by abel_nf
      _ ≤ ‖x - x₀‖ + ‖(t * h) • EuclideanSpace.single k (1 : ℝ)‖ := norm_add_le _ _
      _ = ‖x - x₀‖ + t * |h| := by
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg ht.1, norm_single_one, mul_one]
      _ ≤ R + 1 * |h| := add_le_add hx.le (mul_le_mul_of_nonneg_right ht.2 (abs_nonneg h))
      _ = R + |h| := by ring
  refine holderOnWith_congr (holderOnWith_intervalIntegral_on (s := ball x₀ R)
    (q := fun t x ↦ fderiv ℝ f (x + (t * h) • EuclideanSpace.single k 1)
      (EuclideanSpace.single k 1)) ?_ ?_) fun x hx ↦
    (diffQuot_eq_intervalIntegral hΩ hh hf fun t ht ↦ hsub (hseg x hx t ht)).symm
  · intro x hx
    have hγc :
        ContinuousOn (fun t : ℝ ↦ x + (t * h) • EuclideanSpace.single k 1) (uIcc 0 1) :=
      (continuous_const.add
        ((continuous_id.mul continuous_const).smul continuous_const)).continuousOn
    exact (((hf.continuousOn_fderiv_of_isOpen hΩ le_rfl).comp hγc fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht
      exact hsub (hseg x hx t ht)).clm_apply continuousOn_const).intervalIntegrable
  · intro t ht
    refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    simpa only [dist_add_right] using hK.dist_le (hseg x hx t ht) (hseg y hy t ht)

/-- Pointwise convergence of forward difference quotients to the directional derivative. -/
lemma tendsto_diffQuot_fderiv {f : E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ 1 f Ω) {k : Fin (m + 1)} {x : E} (hx : x ∈ Ω)
    {hseq : ℕ → ℝ} (h0 : Tendsto hseq atTop (𝓝 0)) (hne : ∀ p, hseq p ≠ 0) :
    Tendsto (fun p ↦ diffQuot f k (hseq p) x) atTop
      (𝓝 (fderiv ℝ f x (EuclideanSpace.single k 1))) := by
  have hfd : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • EuclideanSpace.single k 1) := by
    simpa using ((hf.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hx)).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.single k 1)
      (EuclideanSpace.single k 1) 0 := by
    simpa using
      ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single k (1 : ℝ))).const_add x
  have hd : HasDerivAt (fun t : ℝ ↦ f (x + t • EuclideanSpace.single k 1))
      (fderiv ℝ f x (EuclideanSpace.single k 1)) 0 := hfd.comp_hasDerivAt 0 hline
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hd
  have hnhds : Tendsto hseq atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0 (Filter.Eventually.of_forall hne)
  simpa only [Function.comp_def, diffQuot, smul_eq_mul, zero_smul, add_zero, zero_add] using
    hslope.comp hnhds

private lemma exists_subseq_tendstoUniformlyOn_of_holderOnWith
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {α : ℝ≥0} (hα : 0 < α) {x₀ : E} {ρ : ℝ}
    {F : ℕ → E → Y} {M : ℝ} {H : ℝ≥0}
    (hM : ∀ p, ∀ x ∈ closedBall x₀ ρ, ‖F p x‖ ≤ M)
    (hH : ∀ p, HolderOnWith H α (F p) (closedBall x₀ ρ)) :
    ∃ (φ : ℕ → ℕ) (G : E → Y), StrictMono φ ∧ ContinuousOn G (closedBall x₀ ρ) ∧
      TendstoUniformlyOn (fun p ↦ F (φ p)) G atTop (closedBall x₀ ρ) := by
  let K : Set E := closedBall x₀ ρ
  have instComp : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall x₀ ρ)
  let f : ℕ → (K →ᵇ Y) := fun p ↦
    BoundedContinuousFunction.mkOfBound
      ⟨K.domRestrict (F p), ((hH p).continuousOn hα).domRestrict⟩ (2 * M)
      fun z w ↦ (dist_le_norm_add_norm _ _).trans (by
        have hz := hM p z.1 z.2
        have hw := hM p w.1 w.2
        change ‖F p z.1‖ + ‖F p w.1‖ ≤ 2 * M
        linarith)
  have hf_apply : ∀ p (z : K), f p z = F p z.1 := fun _ _ ↦ rfl
  let A : Set (K →ᵇ Y) := range f
  have hcomp_cl : IsCompact (closure A) := by
    refine BoundedContinuousFunction.arzela_ascoli (closedBall (0 : Y) M)
      (isCompact_closedBall 0 M) A ?_ ?_
    · rintro g z ⟨p, rfl⟩
      rw [mem_closedBall_zero_iff, hf_apply]
      exact hM p z.1 z.2
    · intro z
      rw [Metric.equicontinuousAt_iff_pair]
      intro ε hε
      rcases eq_or_ne H 0 with rfl | hHne
      · refine ⟨univ, univ_mem, ?_⟩
        rintro w₁ _ w₂ _ ⟨_, p, rfl⟩
        rw [hf_apply, hf_apply]
        have hle := (hH p).dist_le w₁.2 w₂.2
        simp only [NNReal.coe_zero, zero_mul] at hle
        exact hle.trans_lt hε
      · have hHpos : (0 : ℝ) < H := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hHne)
        set δ := (ε / (2 * H)) ^ ((α : ℝ)⁻¹)
        have hδ : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
        refine ⟨Metric.ball z (δ / 2), Metric.ball_mem_nhds z (half_pos hδ), ?_⟩
        rintro w₁ hw₁ w₂ hw₂ ⟨_, p, rfl⟩
        rw [hf_apply, hf_apply]
        have hwdist : dist w₁.1 w₂.1 < δ := by
          calc dist w₁.1 w₂.1 ≤ dist w₁.1 z.1 + dist z.1 w₂.1 := dist_triangle _ _ _
            _ = dist w₁ z + dist w₂ z := by rw [dist_comm z.1 w₂.1]; rfl
            _ < δ / 2 + δ / 2 := add_lt_add (mem_ball.mp hw₁) (mem_ball.mp hw₂)
            _ = δ := add_halves δ
        have hδα : δ ^ (α : ℝ) = ε / (2 * H) := by
          rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ (NNReal.coe_pos.mpr hα).ne',
            Real.rpow_one]
        calc dist (F p w₁.1) (F p w₂.1) ≤ (H : ℝ) * dist w₁.1 w₂.1 ^ (α : ℝ) :=
              (hH p).dist_le w₁.2 w₂.2
          _ ≤ (H : ℝ) * (ε / (2 * H)) := by
              rw [← hδα]
              exact mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow dist_nonneg hwdist.le α.coe_nonneg) hHpos.le
          _ = ε / 2 := by field_simp
          _ < ε := half_lt_self hε
  obtain ⟨g, -, φ, hφ_mono, hφ_tend⟩ :=
    hcomp_cl.isSeqCompact (fun p ↦ subset_closure ⟨p, rfl⟩)
  classical
  let G : E → Y := fun x ↦ if hx : x ∈ K then g ⟨x, hx⟩ else 0
  have hG_cont : ContinuousOn G K := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hreq : K.domRestrict G = g := by
      funext z; simp [G, z.2]
    rw [hreq]
    exact g.continuous
  have htu : TendstoUniformlyOn (fun p ↦ F (φ p)) G atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hφ_tend) ε hε
    refine Filter.eventually_atTop.mpr ⟨N, fun p hp x hx ↦ ?_⟩
    have hpt : dist (g ⟨x, hx⟩) (f (φ p) ⟨x, hx⟩) ≤ dist g (f (φ p)) := by
      rw [dist_comm, dist_comm g]
      exact BoundedContinuousFunction.dist_coe_le_dist (⟨x, hx⟩ : K)
    have hGx : G x = g ⟨x, hx⟩ := by simp [G, hx]
    rw [hGx, ← hf_apply (φ p) ⟨x, hx⟩]
    exact hpt.trans_lt (by simpa [dist_comm] using hN p hp)
  exact ⟨φ, G, hφ_mono, hG_cont, htu⟩

/-- Shared difference-quotient Schauder engine: given `u ∈ C^{2,α}_loc(Ω)` and a ball
`closedBall x₀ (4 * r) ⊆ Ω`, if the difference quotients `diffQuot u k (r / (p + 2))` solve
uniformly elliptic equations with uniform `C^{0,α}` coefficients and uniform `C^{0,α}` RHS, then
`∂_k u` is `C^2` on `ball x₀ (r / 2)` with `α`-Hölder Hessian on `closedBall x₀ (r / 4)`. -/
lemma diffQuot_boost_from_schauder
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} {k : Fin (m + 1)} {x₀ : E} {r : ℝ} (hr : 0 < r)
    (hu : IsLocHolderContDiff α 2 u Ω) (h4r_sub : closedBall x₀ (4 * r) ⊆ Ω)
    {a_seq : ℕ → E → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {lam Lam : ℝ} {Ka K_rhs : ℝ≥0}
    (ha_ell : ∀ p, PDE.UniformlyEllipticOn (ball x₀ (2 * r)) (a_seq p) lam Lam)
    (ha_hol : ∀ p i j, HolderOnWith Ka α (fun x ↦ a_seq p x i j) (ball x₀ (2 * r)))
    (hrhs_hol : ∀ p, HolderOnWith K_rhs α (fun x ↦
      ∑ i, ∑ j, a_seq p x i j •
        fderiv ℝ (fderiv ℝ (diffQuot u k (r / ((p : ℝ) + 2)))) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) (ball x₀ (2 * r))) :
    ContDiffOn ℝ 2 (fun x ↦ fderiv ℝ u x (EuclideanSpace.single k 1)) (ball x₀ (r / 2)) ∧
      ∃ H : ℝ≥0, HolderOnWith H α
        (iteratedFDeriv ℝ 2 (fun x ↦ fderiv ℝ u x (EuclideanSpace.single k 1)))
        (closedBall x₀ (r / 4)) := by
  let hseq : ℕ → ℝ := fun p ↦ r / ((p : ℝ) + 2)
  have hh_pos : ∀ p, 0 < hseq p := fun p ↦ by positivity
  have hh_lt : ∀ p, hseq p < r := fun p ↦ div_lt_self hr (by linarith)
  have hh_tend : Tendsto hseq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let w_seq : ℕ → E → ℝ := fun p ↦ diffQuot u k (hseq p)
  have hc4 : IsCompact (closedBall x₀ (4 * r)) := isCompact_closedBall x₀ (4 * r)
  obtain ⟨Mu1, hMu1⟩ := hc4.exists_bound_of_continuousOn
    ((hu.1.continuousOn_fderiv_of_isOpen hΩ (by norm_num)).mono h4r_sub)
  obtain ⟨Ku2, hKu2⟩ := isLocHolderContDiff_holderOnWith_of_isCompact hΩ hu hc4 h4r_sub
  set Mu : ℝ≥0 := Mu1.toNNReal
  have hw_cd : ∀ p, ContDiffOn ℝ 2 (w_seq p) (ball x₀ (2 * r)) := fun p ↦
    contDiffOn_diffQuot hu.1
      (ball_subset_closedBall.trans ((closedBall_subset_closedBall (by linarith)).trans h4r_sub))
      (ball_subset_closedBall.trans ((closedBall_subset_closedBall (by
        rw [abs_of_pos (hh_pos p)]; linarith [hh_lt p])).trans h4r_sub))
  have hw_bdd : ∀ p, ∀ x ∈ ball x₀ (2 * r), |w_seq p x| ≤ Mu := fun p x hx ↦ by
    have heq := diffQuot_eq_intervalIntegral hΩ (hh_pos p).ne' (hu.1.of_le (by norm_num))
      fun t ht ↦ h4r_sub (mem_closedBall_seg k hx (hh_pos p) (hh_lt p) ht)
    rw [show w_seq p x = diffQuot u k (hseq p) x from rfl, heq, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (Mu : ℝ))
      fun t ht ↦ ?_).trans (by simp)
    rw [uIoc_of_le zero_le_one] at ht
    calc ‖fderiv ℝ u (x + (t * hseq p) • EuclideanSpace.single k 1)
            (EuclideanSpace.single k 1)‖
        ≤ ‖fderiv ℝ u (x + (t * hseq p) • EuclideanSpace.single k 1)‖ *
            ‖EuclideanSpace.single k (1 : ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ Mu1 * 1 := by
          rw [norm_single_one]
          exact mul_le_mul_of_nonneg_right
            (hMu1 _ (mem_closedBall_seg k hx (hh_pos p) (hh_lt p) (Ioc_subset_Icc_self ht)))
            zero_le_one
      _ ≤ Mu := by rw [mul_one]; exact Real.le_coe_toNNReal Mu1
  have hw_hol : ∀ p, ∀ ρ < 2 * r,
      ∃ V : ℝ≥0, HolderOnWith V α (iteratedFDeriv ℝ 2 (w_seq p)) (closedBall x₀ ρ) := by
    intro p ρ hρ
    refine ⟨(hseq p)⁻¹.toNNReal * (Ku2 + Ku2),
      (holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two (w_seq p)).mp ?_⟩
    have hu2_f := (holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two u).mpr hKu2
    refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    have hx2 : x ∈ ball x₀ (2 * r) := closedBall_subset_ball hρ hx
    have hy2 : y ∈ ball x₀ (2 * r) := closedBall_subset_ball hρ hy
    have hx4 : x ∈ closedBall x₀ (4 * r) := closedBall_subset_closedBall (by linarith) hx
    have hy4 : y ∈ closedBall x₀ (4 * r) := closedBall_subset_closedBall (by linarith) hy
    have hfd_x : fderiv ℝ (fderiv ℝ (w_seq p)) x =
        (hseq p)⁻¹ • (fderiv ℝ (fderiv ℝ u) (x + hseq p • EuclideanSpace.single k 1) -
          fderiv ℝ (fderiv ℝ u) x) := by
      ext u₁ u₂
      simpa [smul_eq_mul] using
        PaperLib.Geometry.AffineDifferentialGeometry.fderiv_fderiv_diffQuot hΩ hu.1 (h4r_sub hx4)
          (h4r_sub (mem_closedBall_shift k hx2 (hh_pos p) (hh_lt p))) u₁ u₂
    have hfd_y : fderiv ℝ (fderiv ℝ (w_seq p)) y =
        (hseq p)⁻¹ • (fderiv ℝ (fderiv ℝ u) (y + hseq p • EuclideanSpace.single k 1) -
          fderiv ℝ (fderiv ℝ u) y) := by
      ext u₁ u₂
      simpa [smul_eq_mul] using
        PaperLib.Geometry.AffineDifferentialGeometry.fderiv_fderiv_diffQuot hΩ hu.1 (h4r_sub hy4)
          (h4r_sub (mem_closedBall_shift k hy2 (hh_pos p) (hh_lt p))) u₁ u₂
    rw [hfd_x, hfd_y, dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (hh_pos p).le)]
    have htri : ‖(fderiv ℝ (fderiv ℝ u) (x + hseq p • EuclideanSpace.single k 1) -
          fderiv ℝ (fderiv ℝ u) x) -
          (fderiv ℝ (fderiv ℝ u) (y + hseq p • EuclideanSpace.single k 1) -
          fderiv ℝ (fderiv ℝ u) y)‖ ≤
        dist (fderiv ℝ (fderiv ℝ u) (x + hseq p • EuclideanSpace.single k 1))
          (fderiv ℝ (fderiv ℝ u) (y + hseq p • EuclideanSpace.single k 1)) +
        dist (fderiv ℝ (fderiv ℝ u) x) (fderiv ℝ (fderiv ℝ u) y) := by
      rw [dist_eq_norm, dist_eq_norm]
      calc _ = ‖(fderiv ℝ (fderiv ℝ u) (x + hseq p • EuclideanSpace.single k 1) -
              fderiv ℝ (fderiv ℝ u) (y + hseq p • EuclideanSpace.single k 1)) -
            (fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y)‖ := by abel_nf
        _ ≤ _ := norm_sub_le _ _
    have hd1 := hu2_f.dist_le (mem_closedBall_shift k hx2 (hh_pos p) (hh_lt p))
      (mem_closedBall_shift k hy2 (hh_pos p) (hh_lt p))
    rw [dist_add_right] at hd1
    have hsum_d : dist (fderiv ℝ (fderiv ℝ u) (x + hseq p • EuclideanSpace.single k 1))
        (fderiv ℝ (fderiv ℝ u) (y + hseq p • EuclideanSpace.single k 1)) +
        dist (fderiv ℝ (fderiv ℝ u) x) (fderiv ℝ (fderiv ℝ u) y) ≤
        ((Ku2 : ℝ) * dist x y ^ (α : ℝ)) + ((Ku2 : ℝ) * dist x y ^ (α : ℝ)) :=
      add_le_add hd1 (hu2_f.dist_le hx4 hy4)
    calc (hseq p)⁻¹ * _
        ≤ (hseq p)⁻¹ *
            (((Ku2 : ℝ) * dist x y ^ (α : ℝ)) + ((Ku2 : ℝ) * dist x y ^ (α : ℝ))) :=
          mul_le_mul_of_nonneg_left (htri.trans hsum_d) (inv_nonneg.mpr (hh_pos p).le)
      _ = (((hseq p)⁻¹.toNNReal * (Ku2 + Ku2) : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
          push_cast; rw [Real.coe_toNNReal _ (inv_nonneg.mpr (hh_pos p).le)]; ring
  -- Apply scaled interior Schauder estimate to `w_seq p`.
  set M_a : ℝ≥0 := ((Ka : ℝ) * r ^ (α : ℝ)).toNNReal
  obtain ⟨C, -, hSchauder⟩ :=
    PDE.exists_holderOnWith_iteratedFDeriv_two_closedBall_of_sum_smul_fderiv_fderiv_of_mul_rpow_le
      (n := m) hα hα1 lam Lam M_a
  set H : ℝ≥0 := (C * (r ^ (-(2 + (α : ℝ))) * Mu + K_rhs)).toNNReal
  have hH_seq : ∀ p, HolderOnWith H α (iteratedFDeriv ℝ 2 (w_seq p)) (closedBall x₀ r) :=
    fun p ↦ hSchauder hr (ha_ell p) (ha_hol p) (Real.le_coe_toNNReal _)
      (hw_cd p) (hw_bdd p) (hw_hol p) (hrhs_hol p)
  have hcb_sub : closedBall x₀ r ⊆ ball x₀ (2 * r) := closedBall_subset_ball (by linarith)
  have hnorm_seq : ∀ p, ∀ y ∈ closedBall x₀ r, ‖w_seq p y‖ ≤ Mu := fun p y hy ↦ by
    rw [Real.norm_eq_abs]; exact hw_bdd p y (hcb_sub hy)
  set N₁ : ℝ := Mu / (r / 4) + H * (r / 4) ^ (1 + (α : ℝ))
  set N₂ : ℝ := 2 * Mu / (r / 4) ^ 2 + 3 * H * (r / 4) ^ (α : ℝ)
  have hN₁ : ∀ p, ∀ x ∈ closedBall x₀ (r / 2), ‖fderiv ℝ (w_seq p) x‖ ≤ N₁ :=
    fun p x hx ↦ (hH_seq p).norm_fderiv_le_of_contDiffOn isOpen_ball (hw_cd p) hcb_sub
      (hnorm_seq p) (by positivity : 0 < r / 4) fun y hy ↦ by
        rw [mem_closedBall] at hx hy ⊢; linarith [dist_triangle y x x₀]
  have hN₂ :
      ∀ p, ∀ x ∈ closedBall x₀ (r / 2), ‖fderiv ℝ (fderiv ℝ (w_seq p)) x‖ ≤ N₂ :=
    fun p x hx ↦ by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
      exact (hH_seq p).norm_iteratedFDeriv_two_le_of_contDiffOn isOpen_ball (hw_cd p) hcb_sub
        (hnorm_seq p) (by positivity : 0 < r / 4) fun y hy ↦ by
          rw [mem_closedBall] at hx hy ⊢; linarith [dist_triangle y x x₀]
  have hN₂_nn : 0 ≤ N₂ := by positivity
  set H₁ : ℝ≥0 := N₂.toNNReal * (r.toNNReal) ^ (1 - (α : ℝ))
  have hH₁_seq :
      ∀ p, HolderOnWith H₁ α (fderiv ℝ (w_seq p)) (closedBall x₀ (r / 2)) := by
    intro p
    refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    have hdiff : ∀ z ∈ closedBall x₀ (r / 2), DifferentiableAt ℝ (fderiv ℝ (w_seq p)) z :=
      fun z hz ↦ ((hw_cd p).contDiffAt (isOpen_ball.mem_nhds
        ((closedBall_subset_closedBall (by linarith)).trans hcb_sub hz))).hasFDerivAt_fderiv
        le_rfl |>.differentiableAt
    have hlip : dist (fderiv ℝ (w_seq p) x) (fderiv ℝ (w_seq p) y) ≤ N₂ * dist x y := by
      rw [dist_eq_norm, dist_eq_norm]
      exact (convex_closedBall x₀ (r / 2)).norm_image_sub_le_of_norm_fderiv_le hdiff
        (hN₂ p) hy hx
    have hdist_le : dist x y ≤ r := by
      rw [mem_closedBall] at hx hy
      calc dist x y ≤ dist x x₀ + dist x₀ y := dist_triangle _ _ _
        _ = dist x x₀ + dist y x₀ := by rw [dist_comm x₀ y]
        _ ≤ r / 2 + r / 2 := add_le_add hx hy
        _ = r := add_halves r
    have hpow : dist x y ≤ r ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ) := by
      rcases eq_or_ne (dist x y) 0 with hd | hd
      · rw [hd]; positivity
      · have hdpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hd)
        calc dist x y = dist x y ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ) := by
              rw [← Real.rpow_add hdpos, sub_add_cancel, Real.rpow_one]
          _ ≤ r ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ) := by
              gcongr; exact sub_nonneg.mpr (NNReal.coe_le_coe.mpr hα1.le)
    calc dist (fderiv ℝ (w_seq p) x) (fderiv ℝ (w_seq p) y)
        ≤ N₂ * dist x y := hlip
      _ ≤ N₂ * (r ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow hN₂_nn
      _ = (H₁ : ℝ) * dist x y ^ (α : ℝ) := by
          simp only [H₁, NNReal.coe_mul, Real.coe_toNNReal _ hN₂_nn, NNReal.coe_rpow,
            Real.coe_toNNReal _ hr.le]; ring
  have hH₂_seq :
      ∀ p, HolderOnWith H α (fderiv ℝ (fderiv ℝ (w_seq p))) (closedBall x₀ (r / 2)) :=
    fun p ↦ ((holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two (w_seq p)).mpr (hH_seq p)).mono
      (closedBall_subset_closedBall (by linarith))
  -- Arzelà–Ascoli on `(Df_p, D²f_p)`.
  let Pair := (E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] ℝ)
  let F : ℕ → E → Pair :=
    fun p x ↦ (fderiv ℝ (w_seq p) x, fderiv ℝ (fderiv ℝ (w_seq p)) x)
  obtain ⟨φ, G, hφ_mono, hG_cont, hG_tu⟩ :=
    exists_subseq_tendstoUniformlyOn_of_holderOnWith hα (F := F)
      (M := max N₁ N₂) (H := max H₁ H)
      (fun p x hx ↦ by rw [Prod.norm_def]; exact max_le_max (hN₁ p x hx) (hN₂ p x hx))
      (fun p ↦ HolderOnWith.of_dist_le fun x hx y hy ↦ by
        rw [Prod.dist_eq]
        refine max_le ?_ ?_
        · exact ((hH₁_seq p).dist_le hx hy).trans (by gcongr; exact_mod_cast le_max_left H₁ H)
        · exact ((hH₂_seq p).dist_le hx hy).trans
            (by gcongr; exact_mod_cast le_max_right H₁ H))
  let w : E → ℝ := fun x ↦ fderiv ℝ u x (EuclideanSpace.single k 1)
  let g₁ : E → E →L[ℝ] ℝ := fun x ↦ (G x).1
  let g₂ : E → E →L[ℝ] E →L[ℝ] ℝ := fun x ↦ (G x).2
  have hg₁_tu :
      TendstoUniformlyOn (fun p ↦ fderiv ℝ (w_seq (φ p))) g₁ atTop (ball x₀ (r / 2)) := by
    rw [Metric.tendstoUniformlyOn_iff] at hG_tu ⊢
    intro ε hε
    filter_upwards [hG_tu ε hε] with p hp x hx
    exact (le_max_left (dist (G x).1 (F (φ p) x).1) _).trans_lt (hp x (ball_subset_closedBall hx))
  have hg₂_tu :
      TendstoUniformlyOn (fun p ↦ fderiv ℝ (fderiv ℝ (w_seq (φ p)))) g₂ atTop
        (ball x₀ (r / 2)) := by
    rw [Metric.tendstoUniformlyOn_iff] at hG_tu ⊢
    intro ε hε
    filter_upwards [hG_tu ε hε] with p hp x hx
    exact (le_max_right _ (dist (G x).2 (F (φ p) x).2)).trans_lt (hp x (ball_subset_closedBall hx))
  have hball_sub2 : ball x₀ (r / 2) ⊆ ball x₀ (2 * r) := ball_subset_ball (by linarith)
  have hw_fd : ∀ x ∈ ball x₀ (r / 2), HasFDerivAt w (g₁ x) x := fun x hx ↦
    hasFDerivAt_of_tendstoUniformlyOn isOpen_ball hg₁_tu
      (fun p y hy ↦ (((hw_cd (φ p)).differentiableOn (by norm_num)).differentiableAt
        (isOpen_ball.mem_nhds (hball_sub2 hy))).hasFDerivAt)
      (fun y hy ↦ (tendsto_diffQuot_fderiv hΩ (hu.1.of_le (by norm_num))
        (h4r_sub (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hy))) hh_tend
        fun p ↦ (hh_pos p).ne').comp hφ_mono.tendsto_atTop) hx
  have hg₁_fd : ∀ x ∈ ball x₀ (r / 2), HasFDerivAt g₁ (g₂ x) x := fun x hx ↦
    hasFDerivAt_of_tendstoUniformlyOn isOpen_ball hg₂_tu
      (fun p y hy ↦ ((hw_cd (φ p)).contDiffAt
        (isOpen_ball.mem_nhds (hball_sub2 hy))).hasFDerivAt_fderiv le_rfl)
      (fun y hy ↦ hg₁_tu.tendsto_at hy) hx
  have hfd_eq : EqOn (fderiv ℝ w) g₁ (ball x₀ (r / 2)) := fun x hx ↦ (hw_fd x hx).fderiv
  have hfd2_eq : EqOn (fderiv ℝ (fderiv ℝ w)) g₂ (ball x₀ (r / 2)) := fun x hx ↦ by
    have hev : fderiv ℝ w =ᶠ[𝓝 x] g₁ :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) hfd_eq
    rw [hev.fderiv_eq]
    exact (hg₁_fd x hx).fderiv
  have hw_c2 : ContDiffOn ℝ 2 w (ball x₀ (r / 2)) := by
    rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) + 1 : ℕ) by norm_num,
      Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    refine ⟨fun x hx ↦ (hw_fd x hx).differentiableAt.differentiableWithinAt,
      fun h ↦ absurd h (by simp), ?_⟩
    rw [show (1 : WithTop ℕ∞) = ((0 : ℕ) + 1 : ℕ) by norm_num,
      Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    refine ⟨fun x hx ↦ ?_, fun h ↦ absurd h (by simp),
      contDiffOn_zero.mpr (((continuous_snd.comp_continuousOn hG_cont).mono
        ball_subset_closedBall).congr hfd2_eq)⟩
    have hev : fderiv ℝ w =ᶠ[𝓝 x] g₁ :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) hfd_eq
    exact ((hg₁_fd x hx).congr_of_eventuallyEq hev).differentiableAt.differentiableWithinAt
  refine ⟨hw_c2, H, (holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two w).mp ?_⟩
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  have hx' : x ∈ ball x₀ (r / 2) := closedBall_subset_ball (by linarith) hx
  have hy' : y ∈ ball x₀ (r / 2) := closedBall_subset_ball (by linarith) hy
  rw [hfd2_eq hx', hfd2_eq hy']
  exact le_of_tendsto ((hg₂_tu.tendsto_at hx').dist (hg₂_tu.tendsto_at hy'))
    (Filter.Eventually.of_forall fun p ↦
      (hH₂_seq (φ p)).dist_le (ball_subset_closedBall hx') (ball_subset_closedBall hy'))

end SchauderEngine

/-! ### Higher-order linear elliptic Schauder regularity -/

section LinearBootstrap

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (m + 1))

private lemma linear_boost_one_deriv
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {Ω : Set E} (hΩ : IsOpen Ω)
    {a : E → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {f v : E → ℝ}
    (hell : ∀ x ∈ Ω, ∃ lam > 0, ∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ)
    (ha : ∀ i j, IsLocHolderContDiff α 1 (fun x ↦ a x i j) Ω)
    (hf : IsLocHolderContDiff α 1 f Ω) (hv : IsLocHolderContDiff α 2 v Ω)
    (hpde : ∀ x ∈ Ω, ∑ i, ∑ j, a x i j • fderiv ℝ (fderiv ℝ v) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = f x) :
    IsLocHolderContDiff α 3 v Ω := by
  refine isLocHolderContDiff_succ_of_forall_single hα1.le hΩ
    (hv.1.of_le (by norm_num)) fun k ↦ ?_
  have hloc : ∀ x₀ ∈ Ω, ∃ r > 0, ball x₀ (r / 2) ⊆ Ω ∧
      ContDiffOn ℝ 2 (fun x ↦ fderiv ℝ v x (EuclideanSpace.single k 1))
        (ball x₀ (r / 2)) ∧
      ∃ H : ℝ≥0, HolderOnWith H α
        (iteratedFDeriv ℝ 2 (fun x ↦ fderiv ℝ v x (EuclideanSpace.single k 1)))
        (closedBall x₀ (r / 4)) := by
    intro x₀ hx₀
    obtain ⟨lam₀, hlam₀, hlow₀⟩ := hell x₀ hx₀
    have ha_cont : ∀ i j, ContinuousOn (fun x ↦ a x i j) Ω :=
      fun i j ↦ (ha i j).1.continuousOn
    have hquad_near : ∀ᶠ x in 𝓝 x₀, ∀ i j,
        |a x i j - a x₀ i j| ≤ lam₀ / (2 * ((m : ℝ) + 1) ^ 2) :=
      Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦
        (Metric.tendsto_nhds.mp ((ha_cont i j).continuousAt (hΩ.mem_nhds hx₀)).tendsto _
          (by positivity)).mono fun _ hx ↦ hx.le
    obtain ⟨ε₁, hε₁, hε₁_sub⟩ := Metric.eventually_nhds_iff.mp hquad_near
    obtain ⟨ε₂, hε₂, hε₂_sub⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
    set r := min ε₁ ε₂ / 8
    have hr : 0 < r := by positivity
    have h4r_sub : closedBall x₀ (4 * r) ⊆ Ω :=
      (closedBall_subset_ball (by
        simp only [r]; linarith [min_le_right ε₁ ε₂])).trans hε₂_sub
    have hc4 : IsCompact (closedBall x₀ (4 * r)) := isCompact_closedBall x₀ (4 * r)
    have h4r_ell : ∀ x ∈ closedBall x₀ (4 * r), ∀ ξ : E,
        (lam₀ / 2) * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ := by
      intro x hx ξ
      have hx1 : dist x x₀ < ε₁ := by
        rw [mem_closedBall] at hx
        have : 4 * r < ε₁ := by simp only [r]; linarith [min_le_left ε₁ ε₂]
        linarith
      have hdiff_mat :
          |∑ i, ∑ j, (a x i j - a x₀ i j) * ξ i * ξ j| ≤ (lam₀ / 2) * ‖ξ‖ ^ 2 := by
        calc |∑ i, ∑ j, (a x i j - a x₀ i j) * ξ i * ξ j|
            ≤ ∑ i, ∑ j, |(a x i j - a x₀ i j) * ξ i * ξ j| :=
              (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ∑ _i : Fin (m + 1), ∑ _j : Fin (m + 1),
                (lam₀ / (2 * ((m : ℝ) + 1) ^ 2)) * ‖ξ‖ ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
              rw [abs_mul, abs_mul, mul_assoc]
              have hprod : |ξ i| * |ξ j| ≤ ‖ξ‖ ^ 2 := by
                rw [sq]
                exact mul_le_mul (by simpa using PiLp.norm_apply_le ξ i)
                  (by simpa using PiLp.norm_apply_le ξ j) (abs_nonneg _) (norm_nonneg _)
              exact mul_le_mul (hε₁_sub hx1 i j) hprod (by positivity) (by positivity)
          _ = (lam₀ / 2) * ‖ξ‖ ^ 2 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                Nat.cast_add, Nat.cast_one]
              field_simp
      have hsplit : (a x).toQuadraticForm' ξ - (a x₀).toQuadraticForm' ξ =
          ∑ i, ∑ j, (a x i j - a x₀ i j) * ξ i * ξ j := by
        simp only [Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec]
        simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      linarith [hlow₀ ξ, (neg_abs_le _).trans_eq hsplit.symm]
    choose Ma hMa using fun i j ↦ hc4.exists_bound_of_continuousOn ((ha_cont i j).mono h4r_sub)
    set Lam : ℝ := max (lam₀ / 2) (∑ i, ∑ j, max (Ma i j) 0)
    have h4r_upper : ∀ x ∈ closedBall x₀ (4 * r), ∀ η ξ : E,
        |η ⬝ᵥ (a x *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖ := fun x hx η ξ ↦ by
      have heq : η ⬝ᵥ (a x *ᵥ ξ) = ∑ i, ∑ j, a x i j * η i * ξ j := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      calc |η ⬝ᵥ (a x *ᵥ ξ)|
          ≤ ∑ i, ∑ j, |a x i j * η i * ξ j| := by
            rw [heq]
            exact (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ i, ∑ j, max (Ma i j) 0 * (‖η‖ * ‖ξ‖) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
              rw [abs_mul, abs_mul, mul_assoc]
              have haij : |a x i j| ≤ max (Ma i j) 0 := by
                have h := hMa i j x hx
                rw [Real.norm_eq_abs] at h
                exact h.trans (le_max_left _ _)
              exact mul_le_mul haij
                (mul_le_mul (by simpa using PiLp.norm_apply_le η i)
                  (by simpa using PiLp.norm_apply_le ξ j) (abs_nonneg _) (norm_nonneg _))
                (by positivity) (le_max_right _ _)
        _ = (∑ i, ∑ j, max (Ma i j) 0) * (‖η‖ * ‖ξ‖) := by
            simp_rw [← Finset.sum_mul]
        _ ≤ Lam * (‖η‖ * ‖ξ‖) := by gcongr; exact le_max_right _ _
        _ = Lam * ‖η‖ * ‖ξ‖ := by ring
    choose Ka_ij hKa_ij using fun i j ↦
      isLocHolderContDiff_holderOnWith_of_isCompact hΩ
        (isLocHolderContDiff_of_le hα1.le (Nat.zero_le 1) hΩ (ha i j)) hc4 h4r_sub
    set Ka : ℝ≥0 := ∑ i, ∑ j, Ka_ij i j
    have hKa :
        ∀ i j, HolderOnWith Ka α (fun x ↦ a x i j) (closedBall x₀ (4 * r)) := fun i j ↦
      (holderOnWith_iteratedFDeriv_zero_iff.mp (hKa_ij i j)).mono_const <|
        (Finset.single_le_sum (f := fun j ↦ Ka_ij i j) (fun _ _ ↦ zero_le)
          (Finset.mem_univ j)).trans
          (Finset.single_le_sum (f := fun i ↦ ∑ j, Ka_ij i j) (fun _ _ ↦ zero_le)
            (Finset.mem_univ i))
    choose Kda_ij hKda_ij using fun i j ↦
      isLocHolderContDiff_holderOnWith_of_isCompact hΩ
        (isLocHolderContDiff_fderiv_apply hΩ (ha i j) (EuclideanSpace.single k 1)) hc4 h4r_sub
    choose Mda_ij hMda_ij using fun i j ↦ hc4.exists_bound_of_continuousOn
      ((isLocHolderContDiff_fderiv_apply hΩ (ha i j)
        (EuclideanSpace.single k 1)).1.continuousOn.mono h4r_sub)
    obtain ⟨Kdf, hKdf⟩ := isLocHolderContDiff_holderOnWith_of_isCompact hΩ
      (isLocHolderContDiff_fderiv_apply hΩ hf (EuclideanSpace.single k 1)) hc4 h4r_sub
    obtain ⟨Mv2, hMv2⟩ := hc4.exists_bound_of_continuousOn
      ((continuousOn_iteratedFDeriv_of_isOpen hΩ hv.1 le_rfl).mono h4r_sub)
    obtain ⟨Kv2, hKv2⟩ := isLocHolderContDiff_holderOnWith_of_isCompact hΩ hv hc4 h4r_sub
    let hseq : ℕ → ℝ := fun p ↦ r / ((p : ℝ) + 2)
    have hh_pos : ∀ p, 0 < hseq p := fun p ↦ by positivity
    have hh_lt : ∀ p, hseq p < r := fun p ↦ div_lt_self hr (by linarith)
    let a_seq : ℕ → E → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      fun p x ↦ a (x + hseq p • EuclideanSpace.single k 1)
    set Mda_tot : ℝ≥0 := ∑ i, ∑ j, (Mda_ij i j).toNNReal
    set Kda_tot : ℝ≥0 := ∑ i, ∑ j, Kda_ij i j
    set K_rhs : ℝ≥0 := Kdf + ∑ _i : Fin (m + 1), ∑ _j : Fin (m + 1),
      (‖ContinuousLinearMap.mul ℝ ℝ‖₊ * (Mda_tot * Kv2 + Mv2.toNNReal * Kda_tot))
    have ha_ell_seq :
        ∀ p, PDE.UniformlyEllipticOn (ball x₀ (2 * r)) (a_seq p) (lam₀ / 2) Lam := by
      intro p
      rw [PDE.uniformlyEllipticOn_iff]
      exact ⟨half_pos hlam₀, le_max_left _ _, fun {x} hx ↦
        ⟨h4r_ell _ (mem_closedBall_shift k hx (hh_pos p) (hh_lt p)),
         h4r_upper _ (mem_closedBall_shift k hx (hh_pos p) (hh_lt p))⟩⟩
    have ha_hol_seq :
        ∀ p i j, HolderOnWith Ka α (fun x ↦ a_seq p x i j) (ball x₀ (2 * r)) := fun p i j ↦
      HolderOnWith.of_dist_le fun x hx y hy ↦ by
        simpa only [a_seq, dist_add_right] using
          (hKa i j).dist_le (mem_closedBall_shift k hx (hh_pos p) (hh_lt p))
            (mem_closedBall_shift k hy (hh_pos p) (hh_lt p))
    have hrhs_hol : ∀ p, HolderOnWith K_rhs α (fun x ↦
        ∑ i, ∑ j, a_seq p x i j •
          fderiv ℝ (fderiv ℝ (diffQuot v k (r / ((p : ℝ) + 2)))) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) (ball x₀ (2 * r)) := by
      intro p
      have hrhs_eq : EqOn (fun x ↦ diffQuot f k (hseq p) x -
            ∑ i, ∑ j, diffQuot (fun y ↦ a y i j) k (hseq p) x *
              fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
          (fun x ↦ ∑ i, ∑ j, a_seq p x i j •
            fderiv ℝ (fderiv ℝ (diffQuot v k (hseq p))) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) (ball x₀ (2 * r)) := by
        intro x hx
        have hxΩ : x ∈ Ω :=
          h4r_sub (ball_subset_closedBall (ball_subset_ball (by linarith) hx))
        have hxhΩ : x + hseq p • EuclideanSpace.single k 1 ∈ Ω :=
          h4r_sub (mem_closedBall_shift k hx (hh_pos p) (hh_lt p))
        have h1 := hpde x hxΩ
        have h2 := hpde (x + hseq p • EuclideanSpace.single k 1) hxhΩ
        simp_rw [PaperLib.Geometry.AffineDifferentialGeometry.fderiv_fderiv_diffQuot
          hΩ hv.1 hxΩ hxhΩ, smul_eq_mul, a_seq, diffQuot]
        rw [← h1, ← h2]
        simp_rw [smul_eq_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hsub_ball : closedBall x₀ (2 * r + |hseq p|) ⊆ closedBall x₀ (4 * r) :=
        closedBall_subset_closedBall (by rw [abs_of_pos (hh_pos p)]; linarith [hh_lt p])
      have hdf_hol : HolderOnWith Kdf α (diffQuot f k (hseq p)) (ball x₀ (2 * r)) :=
        holderOnWith_diffQuot hΩ (hh_pos p).ne' hf.1 (hsub_ball.trans h4r_sub)
          ((holderOnWith_iteratedFDeriv_zero_iff.mp hKdf).mono hsub_ball)
      have hterm_hol : ∀ i j, HolderOnWith
          (‖ContinuousLinearMap.mul ℝ ℝ‖₊ * (Mda_tot * Kv2 + Mv2.toNNReal * Kda_tot)) α
          (fun x ↦ diffQuot (fun y ↦ a y i j) k (hseq p) x *
            fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
          (ball x₀ (2 * r)) := fun i j ↦ by
        have hda_hol : HolderOnWith Kda_tot α
            (diffQuot (fun y ↦ a y i j) k (hseq p)) (ball x₀ (2 * r)) := by
          have h1 := holderOnWith_diffQuot hΩ (hh_pos p).ne' (ha i j).1
            (hsub_ball.trans h4r_sub)
            ((holderOnWith_iteratedFDeriv_zero_iff.mp (hKda_ij i j)).mono hsub_ball)
          refine h1.mono_const ?_
          exact (Finset.single_le_sum (f := fun j ↦ Kda_ij i j) (fun _ _ ↦ zero_le)
            (Finset.mem_univ j)).trans
            (Finset.single_le_sum (f := fun i ↦ ∑ j, Kda_ij i j) (fun _ _ ↦ zero_le)
              (Finset.mem_univ i))
        have hda_bdd : ∀ x ∈ ball x₀ (2 * r),
            ‖diffQuot (fun y ↦ a y i j) k (hseq p) x‖ ≤ Mda_tot := fun x hx ↦ by
          rw [diffQuot_eq_intervalIntegral hΩ (hh_pos p).ne' (ha i j).1
            fun t ht ↦ h4r_sub (mem_closedBall_seg k hx (hh_pos p) (hh_lt p) ht)]
          refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (Mda_tot : ℝ))
            fun t ht ↦ ?_).trans (by norm_num)
          rw [uIoc_of_le zero_le_one] at ht
          refine ((hMda_ij i j _ (mem_closedBall_seg k hx (hh_pos p) (hh_lt p)
            (Ioc_subset_Icc_self ht))).trans (Real.le_coe_toNNReal _)).trans ?_
          exact_mod_cast (Finset.single_le_sum (f := fun j ↦ (Mda_ij i j).toNNReal)
            (fun _ _ ↦ zero_le) (Finset.mem_univ j)).trans
            (Finset.single_le_sum (f := fun i ↦ ∑ j, (Mda_ij i j).toNNReal)
              (fun _ _ ↦ zero_le) (Finset.mem_univ i))
        have hv2_hol : HolderOnWith Kv2 α
            (fun x ↦ fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1)) (ball x₀ (2 * r)) := by
          have hsub24 : ball x₀ (2 * r) ⊆ closedBall x₀ (4 * r) :=
            ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
          have h1 := ((holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two v).mpr hKv2).mono hsub24
          refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
          rw [dist_eq_norm]
          let ei : E := EuclideanSpace.single i 1
          let ej : E := EuclideanSpace.single j 1
          calc ‖fderiv ℝ (fderiv ℝ v) x ei ej - fderiv ℝ (fderiv ℝ v) y ei ej‖
              = ‖(fderiv ℝ (fderiv ℝ v) x - fderiv ℝ (fderiv ℝ v) y) ei ej‖ := by simp
            _ ≤ ‖fderiv ℝ (fderiv ℝ v) x - fderiv ℝ (fderiv ℝ v) y‖ * ‖ei‖ * ‖ej‖ := by
                exact ContinuousLinearMap.le_opNorm₂ _ _ _
            _ ≤ (Kv2 : ℝ) * dist x y ^ (α : ℝ) := by
                rw [norm_single_one, norm_single_one, mul_one, mul_one, ← dist_eq_norm]
                exact h1.dist_le hx hy
        have hv2_bdd : ∀ x ∈ ball x₀ (2 * r),
            ‖fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1)‖ ≤ Mv2.toNNReal := fun x hx ↦
          (ContinuousLinearMap.le_opNorm₂ _ _ _).trans <| by
            rw [norm_single_one, norm_single_one, mul_one, mul_one, ← norm_iteratedFDeriv_one,
              norm_iteratedFDeriv_fderiv]
            exact (hMv2 x (ball_subset_closedBall (ball_subset_ball (by linarith) hx))).trans
              (Real.le_coe_toNNReal Mv2)
        simpa only [ContinuousLinearMap.mul_apply'] using
          (ContinuousLinearMap.mul ℝ ℝ).holderOnWith_comp₂ hda_hol hv2_hol hda_bdd hv2_bdd
      exact holderOnWith_congr (hdf_hol.sub (holderOnWith_sum Finset.univ fun i _ ↦
        holderOnWith_sum Finset.univ fun j _ ↦ hterm_hol i j)) hrhs_eq
    obtain ⟨hcd2, H_lim, hH_lim⟩ := diffQuot_boost_from_schauder hα hα1 hΩ hr hv h4r_sub
      ha_ell_seq ha_hol_seq hrhs_hol
    have hsub_half : ball x₀ (r / 2) ⊆ Ω :=
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans h4r_sub
    exact ⟨r, hr, hsub_half, hcd2, H_lim, hH_lim⟩
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨r, hr, -, hcd2, -⟩ := hloc x hx
    exact (hcd2.contDiffAt (ball_mem_nhds x (half_pos hr))).contDiffWithinAt
  · obtain ⟨r, hr, hsub, -, H, hH⟩ := hloc x hx
    exact ⟨r / 4, by positivity, (closedBall_subset_ball (by linarith)).trans hsub, H, hH⟩

/-- Linear elliptic higher-order Schauder regularity: if `a` is pointwise elliptic on open `Ω`,
`a` and `f` are locally `C^{k,α}`, and `v` is locally `C^{2,α}` solving
`∑ i j, a x i j ∂_i ∂_j v x = f x`, then `v` is locally `C^{k+2,α}`. -/
lemma isLocHolderContDiff_of_sum_smul_fderiv_fderiv_eq
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {Ω : Set E} (hΩ : IsOpen Ω)
    {a : E → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hell : ∀ x ∈ Ω, ∃ lam > 0, ∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ)
    (k : ℕ) :
    ∀ {f v : E → ℝ},
      (∀ i j, IsLocHolderContDiff α k (fun x ↦ a x i j) Ω) →
      IsLocHolderContDiff α k f Ω → IsLocHolderContDiff α 2 v Ω →
      (∀ x ∈ Ω, ∑ i, ∑ j, a x i j • fderiv ℝ (fderiv ℝ v) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = f x) →
      IsLocHolderContDiff α (k + 2) v Ω := by
  induction k with
  | zero => intro _ _ _ _ hv _; simpa using hv
  | succ k ih =>
    intro f v ha hf hv hpde
    have ha1 : ∀ i j, IsLocHolderContDiff α 1 (fun x ↦ a x i j) Ω :=
      fun i j ↦ isLocHolderContDiff_of_le hα1.le (Nat.succ_le_succ (Nat.zero_le k)) hΩ (ha i j)
    have hf1 : IsLocHolderContDiff α 1 f Ω :=
      isLocHolderContDiff_of_le hα1.le (Nat.succ_le_succ (Nat.zero_le k)) hΩ hf
    have hv3 : IsLocHolderContDiff α 3 v Ω :=
      linear_boost_one_deriv hα hα1 hΩ hell ha1 hf1 hv hpde
    have hvk2 : IsLocHolderContDiff α (k + 2) v Ω :=
      ih (fun i j ↦ isLocHolderContDiff_of_le hα1.le (Nat.le_succ k) hΩ (ha i j))
        (isLocHolderContDiff_of_le hα1.le (Nat.le_succ k) hΩ hf) hv hpde
    refine isLocHolderContDiff_succ_of_forall_single hα1.le hΩ
      (hv.1.of_le (by norm_num)) fun l ↦ ?_
    let w : E → ℝ := fun x ↦ fderiv ℝ v x (EuclideanSpace.single l 1)
    let rhs : E → ℝ := fun x ↦
      fderiv ℝ f x (EuclideanSpace.single l 1) -
        ∑ i, ∑ j, fderiv ℝ (fun y ↦ a y i j) x (EuclideanSpace.single l 1) *
          fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    have hw_pde : ∀ x ∈ Ω, ∑ i, ∑ j, a x i j • fderiv ℝ (fderiv ℝ w) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = rhs x := by
      intro x hx
      have hev : (fun y ↦ ∑ i, ∑ j, a y i j * fderiv ℝ (fderiv ℝ v) y
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =ᶠ[𝓝 x] f :=
        Filter.eventually_of_mem (hΩ.mem_nhds hx) fun y hy ↦ by
          simpa only [smul_eq_mul] using hpde y hy
      have hfd_eq :=
        congrArg (fun L : E →L[ℝ] ℝ ↦ L (EuclideanSpace.single l 1)) hev.fderiv_eq
      have hv3x : ContDiffAt ℝ 3 v x := hv3.1.contDiffAt (hΩ.mem_nhds hx)
      have hD2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ v)) x :=
        ((hv3x.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
          (by norm_num)).differentiableAt one_ne_zero
      have hsum_d : HasFDerivAt (fun y ↦ ∑ i, ∑ j, a y i j * fderiv ℝ (fderiv ℝ v) y
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
          (∑ i, ∑ j, a x i j • fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ v) y
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) x +
            ∑ i, ∑ j, fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1) • fderiv ℝ (fun y ↦ a y i j) x) x := by
        rw [← Finset.sum_add_distrib]
        refine HasFDerivAt.fun_sum fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine HasFDerivAt.fun_sum fun j _ ↦ ?_
        exact (((ha1 i j).1.differentiableOn one_ne_zero).differentiableAt
          (hΩ.mem_nhds hx)).hasFDerivAt.mul
          (((hD2.clm_apply (differentiableAt_const _)).clm_apply
            (differentiableAt_const _)).hasFDerivAt)
      rw [hsum_d.fderiv] at hfd_eq
      simp only [add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul] at hfd_eq
      have hsymm3 : ∀ i j,
          fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ v) y (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1)) x (EuclideanSpace.single l 1) =
          fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
        intro i j
        have hstep1 : fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ v) y (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1)) x (EuclideanSpace.single l 1) =
            fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x (EuclideanSpace.single l 1)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
          rw [fderiv_clm_apply (hD2.clm_apply (differentiableAt_const _))
            (differentiableAt_const _)]
          simp [fderiv_clm_apply_const_apply hD2]
        rw [hstep1, fderiv_fderiv_fderiv_apply hv3x]
        have h12 : fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x (EuclideanSpace.single l 1)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
            fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x (EuclideanSpace.single i 1)
              (EuclideanSpace.single l 1) (EuclideanSpace.single j 1) :=
          congrArg (fun L : E →L[ℝ] ℝ ↦ L (EuclideanSpace.single j 1))
            ((hv3x.fderiv_right (m := 2) (by norm_num)).isSymmSndFDerivAt (by norm_num) _ _)
        rw [h12, fderiv_fderiv_fderiv_apply_comm hv3x (by norm_num)]
      simp only [smul_eq_mul, rhs]
      have hrew : ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ w) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
          ∑ i, ∑ j, a x i j * fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ v) y
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) x
            (EuclideanSpace.single l 1) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hsymm3 i j]
      have hcomm : ∑ i, ∑ j, fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1) *
            fderiv ℝ (fun y ↦ a y i j) x (EuclideanSpace.single l 1) =
          ∑ i, ∑ j, fderiv ℝ (fun y ↦ a y i j) x (EuclideanSpace.single l 1) *
            fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      linarith
    have hrhs_reg : IsLocHolderContDiff α k rhs Ω :=
      isLocHolderContDiff_sub hΩ (isLocHolderContDiff_fderiv_apply hΩ hf _)
        (isLocHolderContDiff_sum hα1.le hΩ Finset.univ fun i _ ↦
          isLocHolderContDiff_sum hα1.le hΩ Finset.univ fun j _ ↦
            isLocHolderContDiff_mul hα1.le hΩ (isLocHolderContDiff_fderiv_apply hΩ (ha i j) _)
              (isLocHolderContDiff_comp_clm
                (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)) hΩ
                (isLocHolderContDiff_fderiv_apply hΩ (isLocHolderContDiff_fderiv hΩ hvk2) _)))
    exact ih (fun i j ↦ isLocHolderContDiff_of_le hα1.le (Nat.le_succ k) hΩ (ha i j))
      hrhs_reg (isLocHolderContDiff_fderiv_apply hΩ hv3 _) hw_pde

end LinearBootstrap

end TauCeti
