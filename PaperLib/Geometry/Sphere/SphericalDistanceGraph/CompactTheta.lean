module

public import PaperLib.Combinatorics.AssociationScheme.LovaszTheta
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Continuous Positive-Semidefinite Kernels and the Compact Lovász Theta Number

Following Bachoc, Nebe, de Oliveira Filho, and Vallentin, this module develops continuous
symmetric positive-semidefinite kernels on topological spaces, the compact Lovász theta functional
`PaperLib.SimpleGraph.compactLovaszTheta` for simple graphs on topological measure spaces, its
structural invariances, the measurable independent-set measure bound on compact metric spaces, and
the exact reduction to Lovász's finite semidefinite `PaperLib.SimpleGraph.lovaszTheta` under
counting measure:

1. **Continuous positive-semidefinite kernels (`PaperLib.ContinuousMap.IsPosSemidefKernel`)**:
   diagonal nonnegativity, pairwise arithmetic-mean and Cauchy–Schwarz bounds, convex-cone and
   Schur–Hadamard product closure, outer-product kernels `PaperLib.ContinuousMap.outerProdKernel`,
   continuous pullbacks, evaluation-matrix characterizations, and double-integral nonnegativity on
   compact spaces.
2. **Compact Lovász theta functional (`PaperLib.SimpleGraph.compactLovaszTheta`)**: the feasible
   kernel set `PaperLib.SimpleGraph.compactLovaszThetaSet`, bounds
   `0 ≤ G.compactLovaszTheta μ ≤ μ.real Set.univ`, subgraph antitonicity, positive measure scaling,
   invariance under measure-preserving homeomorphic graph isomorphisms, and
   `(⊥ : SimpleGraph V).compactLovaszTheta μ = μ.real Set.univ`.
3. **Measurable independent-set bound and finite-graph reduction**:
   `μ.real s ≤ G.compactLovaszTheta μ` for Borel-measurable `G`-independent sets `s` when the edge
   set of `G` is closed in `V × V` on a compact metric space, exact agreement
   `G.compactLovaszTheta Measure.count = lovaszTheta G` on finite discrete spaces, and `Fin 2`
   separation witnesses.

## Main declarations

* `PaperLib.ContinuousMap.IsPosSemidefKernel`, `PaperLib.ContinuousMap.outerProdKernel`,
  `PaperLib.ContinuousMap.IsPosSemidefKernel.diag_nonneg`,
  `PaperLib.ContinuousMap.IsPosSemidefKernel.le_avg_diag`,
  `PaperLib.ContinuousMap.IsPosSemidefKernel.abs_le_avg_diag`,
  `PaperLib.ContinuousMap.IsPosSemidefKernel.sq_le_diag_mul_diag`,
  `PaperLib.ContinuousMap.IsPosSemidefKernel.mul`,
  `PaperLib.ContinuousMap.IsPosSemidefKernel.comp_prodMap`,
  `PaperLib.ContinuousMap.IsPosSemidefKernel.integral_mul_nonneg`,
  `PaperLib.ContinuousMap.IsPosSemidefKernel.double_integral_nonneg`.
* `PaperLib.SimpleGraph.compactLovaszThetaSet`, `PaperLib.SimpleGraph.compactLovaszTheta`,
  `PaperLib.SimpleGraph.compactLovaszTheta_nonneg`,
  `PaperLib.SimpleGraph.compactLovaszTheta_le_measureReal_univ`,
  `PaperLib.SimpleGraph.compactLovaszTheta_bot`, `PaperLib.SimpleGraph.compactLovaszTheta_anti`,
  `PaperLib.SimpleGraph.compactLovaszTheta_smul_measure`,
  `PaperLib.SimpleGraph.compactLovaszTheta_ennreal_smul_measure`,
  `PaperLib.SimpleGraph.compactLovaszTheta_congr`,
  `PaperLib.SimpleGraph.measureReal_le_compactLovaszTheta_of_isIndepSet`,
  `PaperLib.SimpleGraph.compactLovaszTheta_count_eq_lovaszTheta`.

## References

* L. Lovász, *On the Shannon capacity of a graph*, IEEE Trans. Inform. Theory **25** (1979),
  no. 1, 1–7, `doi:10.1109/tit.1979.1055985`.
* C. Bachoc, G. Nebe, F. M. de Oliveira Filho, and F. Vallentin, *Lower bounds for measurable
  chromatic numbers*, Geom. Funct. Anal. **19** (2009), no. 3, 645–661,
  `doi:10.1007/s00039-009-0013-7`.
-/

public section

open Filter Finset Function MeasureTheory Topology
open scoped ENNReal NNReal Matrix

namespace PaperLib

private theorem integrable_of_compact_measure {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (g : C(α, ℝ)) : Integrable g μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn g.continuous.continuousOn
  exact ⟨g.continuous.aestronglyMeasurable,
    .of_bounded (Eventually.of_forall fun x ↦ hC x (Set.mem_univ x))⟩

private noncomputable def integralSndContinuousMap {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [CompactSpace β] [MeasurableSpace β] [OpensMeasurableSpace β]
    (ν : Measure β) [IsFiniteMeasure ν] (H : C(α × β, ℝ)) : C(α, ℝ) where
  toFun a := ∫ y : β, H (a, y) ∂ν
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro a₀
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    let δ : ℝ := ε / (ν.real Set.univ + 1)
    have hdenom_pos : 0 < ν.real Set.univ + 1 := by positivity
    have hδ_pos : 0 < δ := div_pos hε hdenom_pos
    let W : Set (α × β) := {p : α × β | |H p - H (a₀, p.2)| < δ}
    have hW_open : IsOpen W := isOpen_lt
      ((H.continuous.sub (H.continuous.comp (continuous_const.prodMk continuous_snd))).abs)
      continuous_const
    have hW_sub : ({a₀} : Set α) ×ˢ (Set.univ : Set β) ⊆ W := by
      rintro ⟨a, y⟩ ⟨ha, _⟩
      obtain rfl : a = a₀ := Set.mem_singleton_iff.mp ha
      simpa [W] using hδ_pos
    obtain ⟨U, V', hU_open, _, ha₀U, hV'univ, hUV⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_univ hW_open hW_sub
    refine eventually_of_mem (hU_open.mem_nhds (ha₀U rfl)) fun a ha ↦ ?_
    have hint_a : Integrable (fun y : β ↦ H (a, y)) ν :=
      integrable_of_compact_measure ν
        (H.comp ⟨fun y ↦ (a, y), continuous_const.prodMk continuous_id⟩)
    have hint_a₀ : Integrable (fun y : β ↦ H (a₀, y)) ν :=
      integrable_of_compact_measure ν
        (H.comp ⟨fun y ↦ (a₀, y), continuous_const.prodMk continuous_id⟩)
    rw [Real.dist_eq, ← integral_sub hint_a hint_a₀, ← Real.norm_eq_abs]
    calc
      ‖∫ y : β, (H (a, y) - H (a₀, y)) ∂ν‖
        ≤ ∫ y : β, ‖H (a, y) - H (a₀, y)‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : β, δ ∂ν := integral_mono (hint_a.sub hint_a₀).norm (integrable_const δ) fun y ↦ by
          simpa [Real.norm_eq_abs] using le_of_lt (hUV ⟨ha, hV'univ (Set.mem_univ y)⟩)
      _ = ν.real Set.univ * δ := by simp [smul_eq_mul]
      _ < (ν.real Set.univ + 1) * δ := by nlinarith
      _ = ε := mul_div_cancel₀ ε hdenom_pos.ne'

namespace ContinuousMap

/-! ### Continuous positive-semidefinite kernels -/

section PosSemidefKernel

variable {V W : Type*} [TopologicalSpace V] [TopologicalSpace W]

/-- A continuous function `K : C(V × V, ℝ)` is a **positive-semidefinite kernel** if it is
symmetric and every finite real quadratic form `∑ i, ∑ j, c i * c j * K (x i, x j)` is
nonnegative. -/
def IsPosSemidefKernel (K : C(V × V, ℝ)) : Prop :=
  (∀ x y : V, K (x, y) = K (y, x)) ∧
    ∀ (n : ℕ) (x : Fin n → V) (c : Fin n → ℝ),
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, c i * c j * K (x i, x j)

/-- Definitional unfolding of `PaperLib.ContinuousMap.IsPosSemidefKernel`. -/
theorem isPosSemidefKernel_def (K : C(V × V, ℝ)) :
    IsPosSemidefKernel K =
      ((∀ x y : V, K (x, y) = K (y, x)) ∧
        ∀ (n : ℕ) (x : Fin n → V) (c : Fin n → ℝ),
          0 ≤ ∑ i : Fin n, ∑ j : Fin n, c i * c j * K (x i, x j)) := by rfl

/-- Characterization of `PaperLib.ContinuousMap.IsPosSemidefKernel`. -/
@[grind =]
theorem isPosSemidefKernel_iff {K : C(V × V, ℝ)} :
    IsPosSemidefKernel K ↔
      (∀ x y : V, K (x, y) = K (y, x)) ∧
        ∀ (n : ℕ) (x : Fin n → V) (c : Fin n → ℝ),
          0 ≤ ∑ i : Fin n, ∑ j : Fin n, c i * c j * K (x i, x j) := Iff.rfl

/-- A continuous positive-semidefinite kernel is symmetric. -/
theorem IsPosSemidefKernel.symm {K : C(V × V, ℝ)} (hK : IsPosSemidefKernel K) (x y : V) :
    K (x, y) = K (y, x) := hK.1 x y

/-- Every finite real quadratic form of a positive-semidefinite kernel is nonnegative. -/
theorem IsPosSemidefKernel.sum_nonneg {K : C(V × V, ℝ)} (hK : IsPosSemidefKernel K) {n : ℕ}
    (x : Fin n → V) (c : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, c i * c j * K (x i, x j) := hK.2 n x c

/-- Diagonal entries of a positive-semidefinite kernel are nonnegative. -/
theorem IsPosSemidefKernel.diag_nonneg {K : C(V × V, ℝ)} (hK : IsPosSemidefKernel K) (x : V) :
    0 ≤ K (x, x) := by simpa using hK.sum_nonneg (fun _ : Fin 1 ↦ x) (fun _ ↦ 1)

/-- Pairwise arithmetic-mean upper bound for a positive-semidefinite kernel:
`K (x, y) ≤ (K (x, x) + K (y, y)) / 2`. -/
theorem IsPosSemidefKernel.le_avg_diag {K : C(V × V, ℝ)} (hK : IsPosSemidefKernel K) (x y : V) :
    K (x, y) ≤ (K (x, x) + K (y, y)) / 2 := by
  have h := hK.sum_nonneg ![x, y] ![1, -1]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  linarith [hK.symm y x]

/-- Pairwise absolute-value bound for a positive-semidefinite kernel:
`|K (x, y)| ≤ (K (x, x) + K (y, y)) / 2`. -/
theorem IsPosSemidefKernel.abs_le_avg_diag {K : C(V × V, ℝ)} (hK : IsPosSemidefKernel K)
    (x y : V) : |K (x, y)| ≤ (K (x, x) + K (y, y)) / 2 := by
  refine abs_le.mpr ⟨?_, hK.le_avg_diag x y⟩
  have h := hK.sum_nonneg ![x, y] ![1, 1]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  linarith [hK.symm y x]

/-- Pairwise Cauchy–Schwarz inequality for a positive-semidefinite kernel:
`K (x, y) ^ 2 ≤ K (x, x) * K (y, y)`. -/
theorem IsPosSemidefKernel.sq_le_diag_mul_diag {K : C(V × V, ℝ)} (hK : IsPosSemidefKernel K)
    (x y : V) : K (x, y) ^ 2 ≤ K (x, x) * K (y, y) := by
  have hsymm : K (y, x) = K (x, y) := hK.symm y x
  by_cases hx : K (x, x) = 0
  · have h := hK.sum_nonneg ![x, y] ![K (y, y) / 2 + 1, -K (x, y)]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hx, hsymm] at h
    have hring :
        (K (y, y) / 2 + 1) * (K (y, y) / 2 + 1) * 0 + (K (y, y) / 2 + 1) * -K (x, y) * K (x, y) +
            (-K (x, y) * (K (y, y) / 2 + 1) * K (x, y) + -K (x, y) * -K (x, y) * K (y, y)) =
          -2 * K (x, y) ^ 2 := by ring
    rw [hring] at h
    have hsq0 : K (x, y) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    simp [hx, hsq0]
  · have hx_pos : 0 < K (x, x) := lt_of_le_of_ne (hK.diag_nonneg x) (Ne.symm hx)
    have h := hK.sum_nonneg ![x, y] ![K (x, y), -K (x, x)]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hsymm] at h
    have hring :
        K (x, y) * K (x, y) * K (x, x) + K (x, y) * -K (x, x) * K (x, y) +
            (-K (x, x) * K (x, y) * K (x, y) + -K (x, x) * -K (x, x) * K (y, y)) =
          K (x, x) * (K (x, x) * K (y, y) - K (x, y) ^ 2) := by ring
    rw [hring] at h
    linarith [nonneg_of_mul_nonneg_right h hx_pos]

/-- The zero continuous map on `V × V` is a positive-semidefinite kernel. -/
theorem isPosSemidefKernel_zero : IsPosSemidefKernel (0 : C(V × V, ℝ)) :=
  ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ by simp⟩

/-- Every nonnegative constant map on `V × V` is a positive-semidefinite kernel. -/
theorem isPosSemidefKernel_const {c : ℝ} (hc : 0 ≤ c) :
    IsPosSemidefKernel (ContinuousMap.const (V × V) c) := by
  refine ⟨fun _ _ ↦ rfl, fun n x w ↦ ?_⟩
  have hsq : (∑ i : Fin n, ∑ j : Fin n, w i * w j * c) = c * (∑ i : Fin n, w i) ^ 2 := by
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simpa [ContinuousMap.const_apply, hsq] using mul_nonneg hc (sq_nonneg _)

/-- The continuous rank-one outer-product kernel `(x, y) ↦ f x * f y` associated with
`f : C(V, ℝ)`. -/
def outerProdKernel (f : C(V, ℝ)) : C(V × V, ℝ) :=
  (f.comp ContinuousMap.fst) * (f.comp ContinuousMap.snd)

/-- Definitional unfolding of `PaperLib.ContinuousMap.outerProdKernel`. -/
theorem outerProdKernel_def (f : C(V, ℝ)) :
    outerProdKernel f = (f.comp ContinuousMap.fst) * (f.comp ContinuousMap.snd) := by rfl

@[simp, grind =]
theorem outerProdKernel_apply (f : C(V, ℝ)) (p : V × V) :
    outerProdKernel f p = f p.1 * f p.2 := by rfl

/-- For every `f : C(V, ℝ)`, the outer-product kernel `outerProdKernel f` is positive
semidefinite. -/
theorem isPosSemidefKernel_outerProdKernel (f : C(V, ℝ)) :
    IsPosSemidefKernel (outerProdKernel f) := by
  refine ⟨fun x y ↦ mul_comm (f x) (f y), fun n x c ↦ ?_⟩
  have hsq :
      (∑ i : Fin n, ∑ j : Fin n, c i * c j * (f (x i) * f (x j))) =
        (∑ i : Fin n, c i * f (x i)) ^ 2 := by
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simpa [outerProdKernel_apply, hsq] using sq_nonneg (∑ i : Fin n, c i * f (x i))

/-- Unbundled outer-product form `(f.comp fst) * (f.comp snd)` is positive semidefinite. -/
theorem isPosSemidefKernel_fst_mul_snd (f : C(V, ℝ)) :
    IsPosSemidefKernel ((f.comp ContinuousMap.fst) * (f.comp ContinuousMap.snd)) :=
  isPosSemidefKernel_outerProdKernel f

/-- The cone of continuous positive-semidefinite kernels is closed under addition. -/
theorem IsPosSemidefKernel.add {K₁ K₂ : C(V × V, ℝ)} (h₁ : IsPosSemidefKernel K₁)
    (h₂ : IsPosSemidefKernel K₂) : IsPosSemidefKernel (K₁ + K₂) := by
  refine ⟨fun x y ↦ by simp [h₁.symm x y, h₂.symm x y], fun n x c ↦ ?_⟩
  simp only [ContinuousMap.add_apply, mul_add, Finset.sum_add_distrib]
  exact add_nonneg (h₁.sum_nonneg x c) (h₂.sum_nonneg x c)

/-- The cone of continuous positive-semidefinite kernels is closed under nonnegative real
scaling. -/
theorem IsPosSemidefKernel.smul {K : C(V × V, ℝ)} {a : ℝ} (ha : 0 ≤ a)
    (hK : IsPosSemidefKernel K) : IsPosSemidefKernel (a • K) := by
  refine ⟨fun x y ↦ by simp [hK.symm x y], fun n x c ↦ ?_⟩
  have hfactor :
      (∑ i : Fin n, ∑ j : Fin n, c i * c j * (a * K (x i, x j))) =
        a * ∑ i : Fin n, ∑ j : Fin n, c i * c j * K (x i, x j) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simpa [ContinuousMap.smul_apply, smul_eq_mul, hfactor] using
    mul_nonneg ha (hK.sum_nonneg x c)

/-- Pulling back a positive-semidefinite kernel along a continuous map `φ : C(W, V)` preserves
positive semidefiniteness. -/
theorem IsPosSemidefKernel.comp_prodMap {K : C(V × V, ℝ)} (hK : IsPosSemidefKernel K)
    (φ : C(W, V)) : IsPosSemidefKernel (K.comp (φ.prodMap φ)) :=
  ⟨fun w₁ w₂ ↦ hK.symm (φ w₁) (φ w₂), fun _ w c ↦ hK.sum_nonneg (fun i ↦ φ (w i)) c⟩

/-- Every finite evaluation matrix of a positive-semidefinite kernel is `Matrix.PosSemidef`. -/
theorem IsPosSemidefKernel.posSemidef_matrix {K : C(V × V, ℝ)} (hK : IsPosSemidefKernel K)
    {ι : Type*} [Finite ι] (x : ι → V) :
    (Matrix.of fun i j : ι ↦ K (x i, x j)).PosSemidef := by
  cases nonempty_fintype ι
  let M : Matrix ι ι ℝ := Matrix.of fun i j ↦ K (x i, x j)
  have hsymm : M.IsSymm := Matrix.IsSymm.ext fun i j ↦ hK.symm (x j) (x i)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm.isHermitian fun c ↦ ?_
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hsum := hK.sum_nonneg (fun i ↦ x (e i)) (fun i ↦ c (e i))
  have heq :
      (∑ i : Fin (Fintype.card ι), ∑ j : Fin (Fintype.card ι),
          c (e i) * c (e j) * K (x (e i), x (e j))) = star c ⬝ᵥ (M *ᵥ c) := by
    calc
      _ = ∑ i : Fin (Fintype.card ι), ∑ v : ι, c (e i) * c v * K (x (e i), x v) :=
          Finset.sum_congr rfl fun i _ ↦ e.sum_comp fun v ↦ c (e i) * c v * K (x (e i), x v)
      _ = ∑ u : ι, ∑ v : ι, c u * c v * K (x u, x v) :=
          e.sum_comp fun u ↦ ∑ v : ι, c u * c v * K (x u, x v)
      _ = star c ⬝ᵥ (M *ᵥ c) := by
          simp only [M, dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  exact heq ▸ hsum

/-- Evaluation-matrix characterization of `PaperLib.ContinuousMap.IsPosSemidefKernel`. -/
theorem isPosSemidefKernel_iff_forall_posSemidef_matrix {K : C(V × V, ℝ)} :
    IsPosSemidefKernel K ↔
      ∀ (n : ℕ) (x : Fin n → V), (Matrix.of fun i j : Fin n ↦ K (x i, x j)).PosSemidef := by
  refine ⟨fun hK n x ↦ hK.posSemidef_matrix x, fun h ↦ ⟨fun u v ↦ ?_, fun n x c ↦ ?_⟩⟩
  · have := congr_fun (congr_fun (h 2 ![u, v]).isHermitian 1) 0
    simpa [Matrix.conjTranspose_apply] using this
  · have hquad := (h n x).dotProduct_mulVec_nonneg c
    have heq :
        star c ⬝ᵥ ((Matrix.of fun i j : Fin n ↦ K (x i, x j)) *ᵥ c) =
          ∑ i : Fin n, ∑ j : Fin n, c i * c j * K (x i, x j) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    exact heq ▸ hquad

/-- Pointwise (Schur–Hadamard) product closure of continuous positive-semidefinite kernels. -/
theorem IsPosSemidefKernel.mul {K₁ K₂ : C(V × V, ℝ)} (h₁ : IsPosSemidefKernel K₁)
    (h₂ : IsPosSemidefKernel K₂) : IsPosSemidefKernel (K₁ * K₂) := by
  refine ⟨fun x y ↦ by simp [h₁.symm x y, h₂.symm x y], fun n x c ↦ ?_⟩
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ K₂ (x i, x j)
  have hM : M.PosSemidef := h₂.posSemidef_matrix x
  let U : Matrix (Fin n) (Fin n) ℝ :=
    (hM.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hM_eq : M = U * Matrix.diagonal hM.isHermitian.eigenvalues * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hM.isHermitian.spectral_theorem
  have hentry : ∀ i j : Fin n,
      K₂ (x i, x j) = ∑ k : Fin n, U i k * hM.isHermitian.eigenvalues k * U j k := fun i j ↦ by
    simpa [M, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply]
      using congr_fun (congr_fun hM_eq i) j
  have hrewrite :
      (∑ i : Fin n, ∑ j : Fin n, c i * c j * ((K₁ * K₂) (x i, x j))) =
        ∑ k : Fin n, hM.isHermitian.eigenvalues k *
          ∑ i : Fin n, ∑ j : Fin n, (c i * U i k) * (c j * U j k) * K₁ (x i, x j) := by
    calc
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            hM.isHermitian.eigenvalues k * ((c i * U i k) * (c j * U j k) * K₁ (x i, x j)) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [ContinuousMap.mul_apply, hentry, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n,
            hM.isHermitian.eigenvalues k * ((c i * U i k) * (c j * U j k) * K₁ (x i, x j)) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
            hM.isHermitian.eigenvalues k * ((c i * U i k) * (c j * U j k) * K₁ (x i, x j)) :=
          Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ ↦ by simp only [Finset.mul_sum]
  rw [hrewrite]
  exact Finset.sum_nonneg fun k _ ↦
    mul_nonneg (hM.eigenvalues_nonneg k) (h₁.sum_nonneg x fun i ↦ c i * U i k)

/-- Negative witness on `Fin 2`: the constant kernel `-1` is not positive semidefinite. -/
theorem not_isPosSemidefKernel_const_neg_one_fin_two :
    ¬ IsPosSemidefKernel (ContinuousMap.const (Fin 2 × Fin 2) (-1 : ℝ)) := fun h ↦ by
  have h0 := h.diag_nonneg 0
  norm_num [ContinuousMap.const_apply] at h0

end PosSemidefKernel

/-! ### Double-integral nonnegativity on compact spaces -/

section IntegralNonneg

variable {V : Type*} [TopologicalSpace V] [CompactSpace V] [MeasurableSpace V]
  [OpensMeasurableSpace V]

private def snocContinuousMap (n : ℕ) : C((Fin n → V) × V, Fin (n + 1) → V) where
  toFun p := Fin.snoc p.1 p.2
  continuous_toFun := continuous_pi fun k ↦
    Fin.lastCases (by simpa using continuous_snd)
      (fun i ↦ by simpa [Function.comp_def] using (continuous_apply i).comp continuous_fst) k

private noncomputable def reduceLast (ν : Measure V) [IsFiniteMeasure ν] {n : ℕ}
    (g : C(Fin (n + 1) → V, ℝ)) : C(Fin n → V, ℝ) :=
  integralSndContinuousMap ν (g.comp (snocContinuousMap n))

private noncomputable def iterIntegral (ν : Measure V) [IsFiniteMeasure ν] :
    ∀ n : ℕ, C(Fin n → V, ℝ) → ℝ
  | 0, g => g Fin.elim0
  | n + 1, g => iterIntegral ν n (reduceLast ν g)

private lemma iterIntegral_const (ν : Measure V) [IsProbabilityMeasure ν] :
    ∀ (n : ℕ) (c : ℝ), iterIntegral ν n (ContinuousMap.const (Fin n → V) c) = c
  | 0, _ => rfl
  | n + 1, c => by
    have hred : reduceLast ν (ContinuousMap.const (Fin (n + 1) → V) c) =
        ContinuousMap.const (Fin n → V) c := by
      ext init; simp [reduceLast, integralSndContinuousMap]
    simpa [iterIntegral, hred] using iterIntegral_const ν n c

private lemma iterIntegral_add (ν : Measure V) [IsFiniteMeasure ν] :
    ∀ {n : ℕ} (g₁ g₂ : C(Fin n → V, ℝ)),
      iterIntegral ν n (g₁ + g₂) = iterIntegral ν n g₁ + iterIntegral ν n g₂
  | 0, _, _ => rfl
  | n + 1, g₁, g₂ => by
    have hred : reduceLast ν (g₁ + g₂) = reduceLast ν g₁ + reduceLast ν g₂ := by
      ext init
      have hslice (g : C(Fin (n + 1) → V, ℝ)) : Integrable (fun y : V ↦ g (Fin.snoc init y)) ν :=
        integrable_of_compact_measure ν
          (g.comp ((snocContinuousMap n).comp
            ⟨fun y ↦ (init, y), continuous_const.prodMk continuous_id⟩))
      exact integral_add (hslice g₁) (hslice g₂)
    simpa [iterIntegral, hred] using iterIntegral_add ν (reduceLast ν g₁) (reduceLast ν g₂)

private lemma iterIntegral_sum (ν : Measure V) [IsProbabilityMeasure ν] {n : ℕ} {ι : Type*}
    (s : Finset ι) (F : ι → C(Fin n → V, ℝ)) :
    iterIntegral ν n (∑ a ∈ s, F a) = ∑ a ∈ s, iterIntegral ν n (F a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact iterIntegral_const ν n 0
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, iterIntegral_add, ih]

private lemma iterIntegral_nonneg (ν : Measure V) [IsFiniteMeasure ν] :
    ∀ (n : ℕ) (g : C(Fin n → V, ℝ)), (∀ x, 0 ≤ g x) → 0 ≤ iterIntegral ν n g
  | 0, _, hg => hg Fin.elim0
  | n + 1, g, hg =>
    iterIntegral_nonneg ν n (reduceLast ν g) fun init ↦
      integral_nonneg fun y ↦ hg (Fin.snoc init y)

private lemma iterIntegral_coord (ν : Measure V) [IsProbabilityMeasure ν] :
    ∀ {n : ℕ} (φ : C(V, ℝ)) (i : Fin n),
      iterIntegral ν n (φ.comp ⟨fun x ↦ x i, continuous_apply i⟩) = ∫ u : V, φ u ∂ν
  | 0, _, i => Fin.elim0 i
  | n + 1, φ, i => by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have hred :
          reduceLast ν (φ.comp ⟨fun x : Fin (n + 1) → V ↦ x (Fin.last n),
              continuous_apply (Fin.last n)⟩) =
            ContinuousMap.const (Fin n → V) (∫ y : V, φ y ∂ν) := by
        ext init; simp [reduceLast, integralSndContinuousMap, snocContinuousMap]
      simpa [iterIntegral, hred] using iterIntegral_const ν n (∫ y : V, φ y ∂ν)
    · have hred :
          reduceLast ν (φ.comp ⟨fun x : Fin (n + 1) → V ↦ x j.castSucc,
              continuous_apply j.castSucc⟩) =
            φ.comp ⟨fun init : Fin n → V ↦ init j, continuous_apply j⟩ := by
        ext init; simp [reduceLast, integralSndContinuousMap, snocContinuousMap]
      simpa [iterIntegral, hred] using iterIntegral_coord ν φ j

private lemma iterIntegral_pair_of_lt (ν : Measure V) [IsProbabilityMeasure ν] :
    ∀ {n : ℕ} (H : C(V × V, ℝ)) {i j : Fin n}, i < j →
      iterIntegral ν n (H.comp ⟨fun x ↦ (x i, x j),
        (continuous_apply i).prodMk (continuous_apply j)⟩) = ∫ u : V, ∫ y : V, H (u, y) ∂ν ∂ν
  | 0, _, i, _, _ => Fin.elim0 i
  | n + 1, H, i, j, hij => by
    revert hij; refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · refine Fin.lastCases (fun hij ↦ (hij.ne rfl).elim) (fun i' _ ↦ ?_) i
      have hred : reduceLast ν (H.comp ⟨fun x : Fin (n + 1) → V ↦ (x i'.castSucc, x (Fin.last n)),
          (continuous_apply i'.castSucc).prodMk (continuous_apply (Fin.last n))⟩) =
        (integralSndContinuousMap ν H).comp ⟨fun init ↦ init i', continuous_apply i'⟩ := by
        ext init; simp [reduceLast, integralSndContinuousMap, snocContinuousMap]
      simpa [iterIntegral, hred, integralSndContinuousMap] using
        iterIntegral_coord ν (integralSndContinuousMap ν H) i'
    · refine Fin.lastCases (fun hij' ↦ absurd hij' (not_lt_of_ge (Fin.le_last j'.castSucc)))
        (fun i' hij' ↦ ?_) i
      have hi'j' : i' < j' := Fin.castSucc_lt_castSucc_iff.mp hij'
      have hred : reduceLast ν (H.comp ⟨fun x : Fin (n + 1) → V ↦ (x i'.castSucc, x j'.castSucc),
          (continuous_apply i'.castSucc).prodMk (continuous_apply j'.castSucc)⟩) =
        H.comp ⟨fun init : Fin n → V ↦ (init i', init j'),
          (continuous_apply i').prodMk (continuous_apply j')⟩ := by
        ext init; simp [reduceLast, integralSndContinuousMap, snocContinuousMap]
      simpa [iterIntegral, hred] using iterIntegral_pair_of_lt ν H hi'j'

private lemma iterIntegral_pair_of_ne (ν : Measure V) [IsProbabilityMeasure ν] {n : ℕ}
    {H : C(V × V, ℝ)} (hH : ∀ u y, H (u, y) = H (y, u)) {i j : Fin n} (hij : i ≠ j) :
    iterIntegral ν n
        (H.comp ⟨fun x ↦ (x i, x j), (continuous_apply i).prodMk (continuous_apply j)⟩) =
      ∫ u : V, ∫ y : V, H (u, y) ∂ν ∂ν := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact iterIntegral_pair_of_lt ν H hlt
  · exact (hij rfl).elim
  · have hswap :
        H.comp ⟨fun x : Fin n → V ↦ (x i, x j),
            (continuous_apply i).prodMk (continuous_apply j)⟩ =
          H.comp ⟨fun x : Fin n → V ↦ (x j, x i),
              (continuous_apply j).prodMk (continuous_apply i)⟩ := by
      ext x; exact hH (x i) (x j)
    rw [hswap]
    exact iterIntegral_pair_of_lt ν H hgt

/-- **Double-integral nonnegativity**: on a compact topological space `V` equipped with a finite
opens-measurable measure `μ`, every continuous positive-semidefinite kernel `K : C(V × V, ℝ)` and
every `f : C(V, ℝ)` satisfy `0 ≤ ∫ x, ∫ y, K (x, y) * f x * f y ∂μ ∂μ`. -/
theorem IsPosSemidefKernel.integral_mul_nonneg {K : C(V × V, ℝ)} (hK : IsPosSemidefKernel K)
    (μ : Measure V) [IsFiniteMeasure μ] (f : C(V, ℝ)) :
    0 ≤ ∫ x : V, ∫ y : V, K (x, y) * f x * f y ∂μ ∂μ := by
  by_cases hμ0 : μ Set.univ = 0
  · rw [Measure.measure_univ_eq_zero.mp hμ0]; simp
  · let c : ℝ≥0∞ := (μ Set.univ)⁻¹
    let ν : Measure V := c • μ
    have hprob : IsProbabilityMeasure ν :=
      ⟨by simp [ν, c, ENNReal.inv_mul_cancel hμ0 (measure_ne_top μ Set.univ)]⟩
    let H : C(V × V, ℝ) := K * outerProdKernel f
    have hH_psd : IsPosSemidefKernel H := hK.mul (isPosSemidefKernel_outerProdKernel f)
    let D : ℝ := ∫ x : V, H (x, x) ∂ν
    let I : ℝ := ∫ x : V, ∫ y : V, H (x, y) ∂ν ∂ν
    have hI_nonneg : 0 ≤ I := by
      by_contra! hI_neg
      obtain ⟨N, hN⟩ := exists_nat_gt (D / (-I))
      let F : Fin (N + 1) → Fin (N + 1) → C(Fin (N + 1) → V, ℝ) := fun i j ↦
        H.comp ⟨fun x ↦ (x i, x j), (continuous_apply i).prodMk (continuous_apply j)⟩
      have hQ_nonneg :
          0 ≤ iterIntegral ν (N + 1) (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), F i j) := by
        refine iterIntegral_nonneg ν (N + 1) _ fun x ↦ ?_
        simpa [F, ContinuousMap.sum_apply] using hH_psd.sum_nonneg x (fun _ ↦ 1)
      have hQ_eval :
          iterIntegral ν (N + 1) (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), F i j) =
            (N + 1 : ℝ) * (D + (N : ℝ) * I) := by
        rw [iterIntegral_sum ν]
        have hrow : ∀ i : Fin (N + 1),
            iterIntegral ν (N + 1) (∑ j : Fin (N + 1), F i j) = D + (N : ℝ) * I := fun i ↦ by
          rw [iterIntegral_sum ν, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          have hdiag : iterIntegral ν (N + 1) (F i i) = D :=
            iterIntegral_coord ν (H.comp ⟨fun u ↦ (u, u), continuous_id.prodMk continuous_id⟩) i
          have hterm : ∀ j ∈ Finset.univ.erase i, iterIntegral ν (N + 1) (F i j) = I :=
            fun j hj ↦ iterIntegral_pair_of_ne ν hH_psd.symm (Finset.ne_of_mem_erase hj).symm
          rw [hdiag, Finset.sum_congr rfl hterm, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
          simp [nsmul_eq_mul]
        simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_cast
      rw [hQ_eval] at hQ_nonneg
      have hDNI : 0 ≤ D + (N : ℝ) * I :=
        nonneg_of_mul_nonneg_right hQ_nonneg (by positivity : (0 : ℝ) < (N + 1 : ℝ))
      linarith [(div_lt_iff₀ (neg_pos.mpr hI_neg)).mp hN]
    have hc_pos : 0 < c.toReal :=
      ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr (measure_ne_top μ Set.univ))
        (ENNReal.inv_ne_top.mpr hμ0)
    have hI_scale : I = c.toReal ^ 2 * ∫ x : V, ∫ y : V, K (x, y) * f x * f y ∂μ ∂μ := by
      simp only [I, ν, H, ContinuousMap.mul_apply, outerProdKernel_apply, integral_smul_measure,
        smul_eq_mul, integral_const_mul]
      ring_nf
    rw [hI_scale] at hI_nonneg
    exact nonneg_of_mul_nonneg_right hI_nonneg (pow_pos hc_pos 2)

/-- **Unweighted double-integral nonnegativity**: on a compact topological space `V` with a finite
opens-measurable measure `μ`, every continuous positive-semidefinite kernel `K : C(V × V, ℝ)`
satisfies `0 ≤ ∫ x, ∫ y, K (x, y) ∂μ ∂μ`. -/
theorem IsPosSemidefKernel.double_integral_nonneg {K : C(V × V, ℝ)} (hK : IsPosSemidefKernel K)
    (μ : Measure V) [IsFiniteMeasure μ] :
    0 ≤ ∫ x : V, ∫ y : V, K (x, y) ∂μ ∂μ := by
  simpa using hK.integral_mul_nonneg μ (ContinuousMap.const V 1)

end IntegralNonneg

end ContinuousMap

namespace SimpleGraph

/-! ### The compact Lovász theta functional and structural properties -/

private lemma sSup_image_mul_pos {r : ℝ} (hr : 0 < r) (S : Set ℝ) :
    sSup ((fun t : ℝ ↦ r * t) '' S) = r * sSup S := by
  rcases S.eq_empty_or_nonempty with rfl | hne; · simp
  by_cases hbdd : BddAbove S
  · obtain ⟨M, hM⟩ := hbdd
    have hbdd' : BddAbove ((fun t : ℝ ↦ r * t) '' S) :=
      ⟨r * M, by rintro _ ⟨t, ht, rfl⟩; exact mul_le_mul_of_nonneg_left (hM ht) hr.le⟩
    refine le_antisymm (csSup_le (hne.image _) ?_) ?_
    · rintro _ ⟨t, ht, rfl⟩; exact mul_le_mul_of_nonneg_left (le_csSup ⟨M, hM⟩ ht) hr.le
    · rw [← le_div_iff₀' hr]
      exact csSup_le hne fun t ht ↦ (le_div_iff₀' hr).mpr (le_csSup hbdd' ⟨t, ht, rfl⟩)
  · have hnot' : ¬ BddAbove ((fun t : ℝ ↦ r * t) '' S) := fun ⟨M, hM⟩ ↦
      hbdd ⟨M / r, fun t ht ↦ (le_div_iff₀' hr).mpr (hM ⟨t, ht, rfl⟩)⟩
    rw [Real.sSup_of_not_bddAbove hnot', Real.sSup_of_not_bddAbove hbdd, mul_zero]

section CompactLovaszThetaDefs

variable {V : Type*} [TopologicalSpace V] [MeasurableSpace V]

/-- De Oliveira Filho's **feasible kernel set** `𝓚(G, μ)` for a simple graph `G` on a topological
measure space `(V, μ)`: continuous positive-semidefinite kernels `K : C(V × V, ℝ)` with unit
diagonal integral `∫ x, K (x, x) ∂μ = 1` that vanish on all edges of `G`. -/
def compactLovaszThetaSet (G : SimpleGraph V) (μ : Measure V) : Set C(V × V, ℝ) :=
  {K : C(V × V, ℝ) |
    ContinuousMap.IsPosSemidefKernel K ∧ (∫ x : V, K (x, x) ∂μ = 1) ∧
      ∀ x y : V, G.Adj x y → K (x, y) = 0}

/-- Definitional unfolding of `PaperLib.SimpleGraph.compactLovaszThetaSet`. -/
theorem compactLovaszThetaSet_def (G : SimpleGraph V) (μ : Measure V) :
    compactLovaszThetaSet G μ =
      {K : C(V × V, ℝ) |
        ContinuousMap.IsPosSemidefKernel K ∧ (∫ x : V, K (x, x) ∂μ = 1) ∧
          ∀ x y : V, G.Adj x y → K (x, y) = 0} := by rfl

/-- Membership characterization of `PaperLib.SimpleGraph.compactLovaszThetaSet`. -/
@[grind =]
theorem mem_compactLovaszThetaSet_iff {G : SimpleGraph V} {μ : Measure V} {K : C(V × V, ℝ)} :
    K ∈ compactLovaszThetaSet G μ ↔
      ContinuousMap.IsPosSemidefKernel K ∧ (∫ x : V, K (x, x) ∂μ = 1) ∧
        ∀ x y : V, G.Adj x y → K (x, y) = 0 := Iff.rfl

/-- Adding edges shrinks the feasible kernel set `compactLovaszThetaSet`. -/
@[gcongr]
theorem compactLovaszThetaSet_anti {G H : SimpleGraph V} (h : G ≤ H) (μ : Measure V) :
    compactLovaszThetaSet H μ ⊆ compactLovaszThetaSet G μ :=
  fun _ ⟨hpsd, hdiag, hadj⟩ ↦ ⟨hpsd, hdiag, fun x y hxy ↦ hadj x y (h hxy)⟩

/-- On the edgeless graph `⊥`, the edge-vanishing condition in `compactLovaszThetaSet` is
vacuous. -/
theorem mem_compactLovaszThetaSet_bot_iff {μ : Measure V} {K : C(V × V, ℝ)} :
    K ∈ compactLovaszThetaSet (⊥ : SimpleGraph V) μ ↔
      ContinuousMap.IsPosSemidefKernel K ∧ ∫ x : V, K (x, x) ∂μ = 1 := by
  simp [mem_compactLovaszThetaSet_iff]

/-- The **compact Lovász theta number** `ϑ_μ(G)` of a simple graph `G` on `(V, μ)`, defined as the
supremum of `∫ x, ∫ y, K (x, y) ∂μ ∂μ` over `K ∈ compactLovaszThetaSet G μ`. -/
noncomputable def compactLovaszTheta (G : SimpleGraph V) (μ : Measure V) : ℝ :=
  sSup ((fun K : C(V × V, ℝ) ↦ ∫ x : V, ∫ y : V, K (x, y) ∂μ ∂μ) '' compactLovaszThetaSet G μ)

/-- Definitional unfolding of `PaperLib.SimpleGraph.compactLovaszTheta`. -/
theorem compactLovaszTheta_def (G : SimpleGraph V) (μ : Measure V) :
    compactLovaszTheta G μ =
      sSup ((fun K : C(V × V, ℝ) ↦ ∫ x : V, ∫ y : V, K (x, y) ∂μ ∂μ) ''
        compactLovaszThetaSet G μ) := by rfl

/-- Upper-bound criterion for `compactLovaszTheta G μ`: if `0 ≤ B` bounds the double integral of
every feasible kernel in `compactLovaszThetaSet G μ`, then `compactLovaszTheta G μ ≤ B`. -/
theorem compactLovaszTheta_le_of_forall_le {G : SimpleGraph V} {μ : Measure V} {B : ℝ}
    (hB : 0 ≤ B)
    (h : ∀ K ∈ compactLovaszThetaSet G μ, (∫ x : V, ∫ y : V, K (x, y) ∂μ ∂μ) ≤ B) :
    compactLovaszTheta G μ ≤ B := by
  rw [compactLovaszTheta_def]
  exact Real.sSup_le (by rintro _ ⟨K, hK, rfl⟩; exact h K hK) hB

/-- **ENNReal measure scaling**: for every `c : ℝ≥0∞` with `c ≠ 0` and `c ≠ ⊤`,
`compactLovaszTheta G (c • μ) = c.toReal * compactLovaszTheta G μ`. -/
theorem compactLovaszTheta_ennreal_smul_measure (G : SimpleGraph V) (μ : Measure V) {c : ℝ≥0∞}
    (hc₀ : c ≠ 0) (hc_top : c ≠ ⊤) :
    compactLovaszTheta G (c • μ) = c.toReal * compactLovaszTheta G μ := by
  let r : ℝ := c.toReal
  have hr_pos : 0 < r := ENNReal.toReal_pos hc₀ hc_top
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have himg :
      ((fun K : C(V × V, ℝ) ↦ ∫ x : V, ∫ y : V, K (x, y) ∂(c • μ) ∂(c • μ)) ''
          compactLovaszThetaSet G (c • μ)) =
        (fun t : ℝ ↦ r * t) ''
          ((fun K : C(V × V, ℝ) ↦ ∫ x : V, ∫ y : V, K (x, y) ∂μ ∂μ) ''
            compactLovaszThetaSet G μ) := by
    ext z
    simp only [Set.mem_image, mem_compactLovaszThetaSet_iff]
    constructor
    · rintro ⟨K, ⟨hpsd, hdiag, hadj⟩, rfl⟩
      refine ⟨_, ⟨r • K, ⟨hpsd.smul hr_pos.le, ?_, fun x y hxy ↦ by simp [hadj x y hxy]⟩, rfl⟩,
        ?_⟩
      · simp only [ContinuousMap.smul_apply, smul_eq_mul, integral_const_mul]
        simpa [r, integral_smul_measure, smul_eq_mul] using hdiag
      · simp [ContinuousMap.smul_apply, smul_eq_mul, integral_smul_measure, integral_const_mul, r]
    · rintro ⟨_, ⟨K₀, ⟨hpsd, hdiag, hadj⟩, rfl⟩, rfl⟩
      refine ⟨r⁻¹ • K₀, ⟨hpsd.smul (inv_nonneg.mpr hr_pos.le), ?_,
        fun x y hxy ↦ by simp [hadj x y hxy]⟩, ?_⟩
      · simp only [ContinuousMap.smul_apply, smul_eq_mul, integral_smul_measure,
          integral_const_mul, r, hdiag, mul_one]
        exact inv_mul_cancel₀ hr_ne
      · simp only [ContinuousMap.smul_apply, smul_eq_mul, integral_smul_measure,
          integral_const_mul, r]
        field_simp [hr_ne]
  rw [compactLovaszTheta_def, compactLovaszTheta_def, himg, sSup_image_mul_pos hr_pos]

/-- **Positive real measure scaling**: for every `c : ℝ` with `0 < c`,
`compactLovaszTheta G (ENNReal.ofReal c • μ) = c * compactLovaszTheta G μ`. -/
theorem compactLovaszTheta_smul_measure (G : SimpleGraph V) (μ : Measure V) {c : ℝ} (hc : 0 < c) :
    compactLovaszTheta G (ENNReal.ofReal c • μ) = c * compactLovaszTheta G μ := by
  rw [compactLovaszTheta_ennreal_smul_measure G μ
      (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hc.le]

private lemma image_compactLovaszThetaSet_subset_of_homeomorph {A B : Type*}
    [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A] [TopologicalSpace B]
    [MeasurableSpace B] [BorelSpace B] {GA : SimpleGraph A} {HB : SimpleGraph B}
    {μA : Measure A} {νB : Measure B} (f : A ≃ₜ B) (hf_meas : MeasurePreserving f μA νB)
    (hf_adj : ∀ x y : A, GA.Adj x y ↔ HB.Adj (f x) (f y)) :
    ((fun K : C(A × A, ℝ) ↦ ∫ x : A, ∫ y : A, K (x, y) ∂μA ∂μA) ''
        compactLovaszThetaSet GA μA) ⊆
      ((fun K : C(B × B, ℝ) ↦ ∫ x : B, ∫ y : B, K (x, y) ∂νB ∂νB) ''
        compactLovaszThetaSet HB νB) := by
  rintro _ ⟨K, ⟨hpsd, hdiag, hadj⟩, rfl⟩
  let fm : A ≃ᵐ B := f.toMeasurableEquiv
  let K' : C(B × B, ℝ) := K.comp ((f.symm : C(B, A)).prodMap (f.symm : C(B, A)))
  refine ⟨K', ⟨hpsd.comp_prodMap _, ?_, fun b₁ b₂ hb ↦
    hadj _ _ ((hf_adj _ _).mpr (by simpa using hb))⟩, ?_⟩
  · have hcomp := hf_meas.integral_comp fm.measurableEmbedding (fun b : B ↦ K' (b, b))
    have hcomp' : (∫ b : B, K' (b, b) ∂νB) = ∫ a : A, K (a, a) ∂μA := by
      simpa [K', fm] using hcomp.symm
    exact hcomp'.trans hdiag
  · dsimp only
    have hinner (b₁ : B) : (∫ b₂ : B, K' (b₁, b₂) ∂νB) = ∫ y : A, K (f.symm b₁, y) ∂μA := by
      simpa [K', fm] using (hf_meas.integral_comp fm.measurableEmbedding fun b₂ ↦ K' (b₁, b₂)).symm
    simp_rw [hinner]
    simpa [fm] using (hf_meas.integral_comp fm.measurableEmbedding
      fun b₁ : B ↦ ∫ y : A, K (f.symm b₁, y) ∂μA).symm

/-- **Measure-preserving homeomorphic isomorphism invariance**: if `e : V ≃ₜ W` is a homeomorphism
between Borel spaces that is measure-preserving from `(V, μ)` to `(W, ν)` and intertwines adjacency
between `G` and `H`, then `compactLovaszTheta G μ = compactLovaszTheta H ν`. -/
theorem compactLovaszTheta_congr [BorelSpace V] {W : Type*} [TopologicalSpace W]
    [MeasurableSpace W] [BorelSpace W] {G : SimpleGraph V} {H : SimpleGraph W} {μ : Measure V}
    {ν : Measure W} (e : V ≃ₜ W) (he_meas : MeasurePreserving e μ ν)
    (he_adj : ∀ x y : V, G.Adj x y ↔ H.Adj (e x) (e y)) :
    compactLovaszTheta G μ = compactLovaszTheta H ν := by
  have he_symm_meas : MeasurePreserving e.symm ν μ := he_meas.symm e.toMeasurableEquiv
  have he_symm_adj : ∀ w₁ w₂ : W, H.Adj w₁ w₂ ↔ G.Adj (e.symm w₁) (e.symm w₂) := fun w₁ w₂ ↦ by
    rw [he_adj]; simp
  have himg := Set.Subset.antisymm
    (image_compactLovaszThetaSet_subset_of_homeomorph e he_meas he_adj)
    (image_compactLovaszThetaSet_subset_of_homeomorph e.symm he_symm_meas he_symm_adj)
  simp only [compactLovaszTheta_def, himg]

end CompactLovaszThetaDefs

section CompactLovaszThetaBounds

variable {V : Type*} [TopologicalSpace V] [CompactSpace V] [MeasurableSpace V]
  [OpensMeasurableSpace V]

/-- Every feasible kernel `K ∈ compactLovaszThetaSet G μ` has double integral bounded above by
`μ.real Set.univ`. -/
theorem double_integral_le_measureReal_univ_of_mem {G : SimpleGraph V} {μ : Measure V}
    [IsFiniteMeasure μ] {K : C(V × V, ℝ)} (hK : K ∈ compactLovaszThetaSet G μ) :
    (∫ x : V, ∫ y : V, K (x, y) ∂μ ∂μ) ≤ μ.real Set.univ := by
  rcases hK with ⟨hpsd, hdiag, _⟩
  let diagMap : C(V, ℝ) := K.comp ⟨fun x ↦ (x, x), continuous_id.prodMk continuous_id⟩
  have hdiag_int : Integrable diagMap μ := integrable_of_compact_measure μ diagMap
  have hinner_le : ∀ x : V, (∫ y : V, K (x, y) ∂μ) ≤ (μ.real Set.univ * K (x, x) + 1) / 2 := by
    intro x
    have hint_lhs : Integrable (fun y : V ↦ K (x, y)) μ :=
      integrable_of_compact_measure μ
        (K.comp ⟨fun y ↦ (x, y), continuous_const.prodMk continuous_id⟩)
    have hint_rhs : Integrable (fun y : V ↦ (K (x, x) + diagMap y) / 2) μ :=
      ((integrable_const (K (x, x))).add hdiag_int).div_const 2
    refine (integral_mono hint_lhs hint_rhs fun y ↦ hpsd.le_avg_diag x y).trans_eq ?_
    rw [integral_div, integral_add (integrable_const (K (x, x))) hdiag_int, integral_const,
      smul_eq_mul]
    have hd : (∫ y : V, diagMap y ∂μ) = 1 := hdiag
    rw [hd]
  have houter_lhs : Integrable (integralSndContinuousMap μ K) μ :=
    integrable_of_compact_measure μ (integralSndContinuousMap μ K)
  have houter_rhs : Integrable (fun x : V ↦ (μ.real Set.univ * diagMap x + 1) / 2) μ :=
    ((hdiag_int.const_mul (μ.real Set.univ)).add (integrable_const 1)).div_const 2
  calc
    (∫ x : V, ∫ y : V, K (x, y) ∂μ ∂μ)
      ≤ ∫ x : V, (μ.real Set.univ * diagMap x + 1) / 2 ∂μ :=
        integral_mono houter_lhs houter_rhs hinner_le
    _ = (μ.real Set.univ * (∫ x : V, diagMap x ∂μ) + μ.real Set.univ) / 2 := by
        rw [integral_div, integral_add (hdiag_int.const_mul (μ.real Set.univ))
          (integrable_const 1), integral_const_mul, integral_const, smul_eq_mul, mul_one]
    _ = μ.real Set.univ := by
        have hd : (∫ x : V, diagMap x ∂μ) = 1 := hdiag
        rw [hd]; ring

/-- The objective image of `compactLovaszThetaSet G μ` is bounded above. -/
theorem bddAbove_image_compactLovaszThetaSet (G : SimpleGraph V) (μ : Measure V)
    [IsFiniteMeasure μ] :
    BddAbove ((fun K : C(V × V, ℝ) ↦ ∫ x : V, ∫ y : V, K (x, y) ∂μ ∂μ) ''
      compactLovaszThetaSet G μ) :=
  ⟨μ.real Set.univ, by rintro _ ⟨K, hK, rfl⟩; exact double_integral_le_measureReal_univ_of_mem hK⟩

/-- Every feasible kernel `K ∈ compactLovaszThetaSet G μ` achieves objective value at most
`compactLovaszTheta G μ`. -/
theorem le_compactLovaszTheta_of_mem {G : SimpleGraph V} {μ : Measure V} [IsFiniteMeasure μ]
    {K : C(V × V, ℝ)} (hK : K ∈ compactLovaszThetaSet G μ) :
    (∫ x : V, ∫ y : V, K (x, y) ∂μ ∂μ) ≤ compactLovaszTheta G μ :=
  le_csSup (bddAbove_image_compactLovaszThetaSet G μ) ⟨K, hK, rfl⟩

/-- The compact Lovász theta number is nonnegative on any compact topological space with a finite
opens-measurable measure. -/
theorem compactLovaszTheta_nonneg (G : SimpleGraph V) (μ : Measure V) [IsFiniteMeasure μ] :
    0 ≤ compactLovaszTheta G μ := by
  rw [compactLovaszTheta_def]
  exact Real.sSup_nonneg fun _ ⟨K, hK, hEq⟩ ↦ hEq ▸ hK.1.double_integral_nonneg μ

/-- On any compact topological space with a finite opens-measurable measure `μ`,
`compactLovaszTheta G μ ≤ μ.real Set.univ`. -/
theorem compactLovaszTheta_le_measureReal_univ (G : SimpleGraph V) (μ : Measure V)
    [IsFiniteMeasure μ] : compactLovaszTheta G μ ≤ μ.real Set.univ :=
  compactLovaszTheta_le_of_forall_le measureReal_nonneg fun _ ↦
    double_integral_le_measureReal_univ_of_mem

/-- When `μ Set.univ = 0`, the compact Lovász theta number vanishes. -/
theorem compactLovaszTheta_eq_zero_of_measure_univ_eq_zero (G : SimpleGraph V) {μ : Measure V}
    [IsFiniteMeasure μ] (hμ : μ Set.univ = 0) : compactLovaszTheta G μ = 0 :=
  le_antisymm (by simpa [Measure.real, hμ] using compactLovaszTheta_le_measureReal_univ G μ)
    (compactLovaszTheta_nonneg G μ)

/-- On any compact topological space with a finite opens-measurable measure `μ`, the edgeless graph
`⊥` has compact Lovász theta number `μ.real Set.univ`. -/
@[simp]
theorem compactLovaszTheta_bot (μ : Measure V) [IsFiniteMeasure μ] :
    compactLovaszTheta (⊥ : SimpleGraph V) μ = μ.real Set.univ := by
  refine le_antisymm (compactLovaszTheta_le_measureReal_univ (⊥ : SimpleGraph V) μ) ?_
  by_cases hμ0 : μ Set.univ = 0
  · simp [Measure.real, hμ0, compactLovaszTheta_eq_zero_of_measure_univ_eq_zero _ hμ0]
  · have hpos : 0 < μ.real Set.univ := lt_of_le_of_ne measureReal_nonneg
      (Ne.symm ((measureReal_ne_zero_iff (measure_ne_top μ Set.univ)).mpr hμ0))
    let K₀ : C(V × V, ℝ) := ContinuousMap.const (V × V) (μ.real Set.univ)⁻¹
    have hmem : K₀ ∈ compactLovaszThetaSet (⊥ : SimpleGraph V) μ :=
      mem_compactLovaszThetaSet_bot_iff.mpr
        ⟨ContinuousMap.isPosSemidefKernel_const (inv_nonneg.mpr measureReal_nonneg),
          by simp [K₀, smul_eq_mul, mul_inv_cancel₀ hpos.ne']⟩
    have hobj : (∫ x : V, ∫ y : V, K₀ (x, y) ∂μ ∂μ) = μ.real Set.univ := by
      simp [K₀, smul_eq_mul, mul_inv_cancel₀ hpos.ne']
    exact hobj ▸ le_compactLovaszTheta_of_mem hmem

/-- **Subgraph antitonicity**: if `G ≤ H` on a compact topological space with a finite
opens-measurable measure `μ`, then `compactLovaszTheta H μ ≤ compactLovaszTheta G μ`. -/
@[gcongr]
theorem compactLovaszTheta_anti {G H : SimpleGraph V} (h : G ≤ H) (μ : Measure V)
    [IsFiniteMeasure μ] : compactLovaszTheta H μ ≤ compactLovaszTheta G μ :=
  compactLovaszTheta_le_of_forall_le (compactLovaszTheta_nonneg G μ) fun _ hK ↦
    le_compactLovaszTheta_of_mem (compactLovaszThetaSet_anti h μ hK)

end CompactLovaszThetaBounds

/-! ### Measurable independent-set bound on compact metric spaces -/

section IndependenceMeasureBound

variable {V : Type*} [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]

/-- **Compact independent-set measure bound**: if the adjacency relation of `G` is closed in
`V × V` on a compact metric space `V`, then every compact `G`-independent subset `C ⊆ V` satisfies
`μ.real C ≤ compactLovaszTheta G μ`. -/
theorem measureReal_le_compactLovaszTheta_of_isCompact_isIndepSet (G : SimpleGraph V)
    (μ : Measure V) [IsFiniteMeasure μ] (hE_closed : IsClosed {p : V × V | G.Adj p.1 p.2})
    {C : Set V} (hC_compact : IsCompact C) (hC_indep : G.IsIndepSet C) :
    μ.real C ≤ compactLovaszTheta G μ := by
  by_cases hμC : μ C = 0
  · simpa [Measure.real, hμC] using compactLovaszTheta_nonneg G μ
  · have hC_ne : C.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦ hμC (by simp [h])
    have hμC_pos : 0 < μ.real C :=
      lt_of_le_of_ne measureReal_nonneg
        (Ne.symm ((measureReal_ne_zero_iff (measure_ne_top μ C)).mpr hμC))
    let E : Set (V × V) := {p : V × V | G.Adj p.1 p.2}
    rcases E.eq_empty_or_nonempty with hE_emp | hE_ne
    · have hG_bot : G = ⊥ := by
        ext x y
        exact ⟨fun hxy ↦ False.elim (Set.eq_empty_iff_forall_notMem.mp hE_emp (x, y) hxy),
          False.elim⟩
      rw [hG_bot, compactLovaszTheta_bot]
      exact measureReal_mono (Set.subset_univ C)
    · obtain ⟨⟨p₀, q₀⟩, ⟨hp₀, hq₀⟩, hmin⟩ :=
        ((hC_compact.prod hC_compact).prod hE_closed.isCompact).exists_isMinOn
          ((hC_ne.prod hC_ne).prod hE_ne) continuous_dist.continuousOn
      let δ : ℝ := dist p₀ q₀
      have hδ_pos : 0 < δ := dist_pos.mpr fun hpq ↦ by
        subst hpq; exact hC_indep hp₀.1 hp₀.2 (G.ne_of_adj hq₀) hq₀
      have hsep : ∀ a ∈ C, ∀ b ∈ C, ∀ x y : V, G.Adj x y → δ ≤ max (dist x a) (dist y b) := by
        intro a ha b hb x y hxy
        have hle : δ ≤ dist (a, b) (x, y) := isMinOn_iff.mp hmin ((a, b), (x, y)) ⟨⟨ha, hb⟩, hxy⟩
        simpa [Prod.dist_eq, dist_comm] using hle
      let f : C(V, ℝ) :=
        ⟨fun x ↦ max 0 (1 - Metric.infDist x C / δ),
          continuous_const.max
            (continuous_const.sub ((Metric.continuous_infDist_pt C).div_const δ))⟩
      have hf_nonneg : ∀ x : V, 0 ≤ f x := fun _ ↦ le_max_left 0 _
      have hf_le_one : ∀ x : V, f x ≤ 1 := fun x ↦
        max_le zero_le_one (by linarith [div_nonneg Metric.infDist_nonneg hδ_pos.le (a :=
          Metric.infDist x C)])
      have hf_on_C : ∀ x ∈ C, f x = 1 := fun x hx ↦ by simp [f, Metric.infDist_zero_of_mem hx]
      have hlt_δ : ∀ z : V, f z ≠ 0 → Metric.infDist z C < δ := fun z hfz ↦ by
        have hfz_pos : 0 < f z := lt_of_le_of_ne (hf_nonneg z) (Ne.symm hfz)
        have h1 : 0 < 1 - Metric.infDist z C / δ := by
          by_contra! hle
          linarith [show f z = 0 from max_eq_left hle]
        exact (div_lt_one hδ_pos).mp (by linarith)
      have hf_edge : ∀ x y : V, G.Adj x y → f x * f y = 0 := fun x y hxy ↦ by
        by_contra hmul
        obtain ⟨a, haC, hxa⟩ :=
          (Metric.infDist_lt_iff hC_ne).mp (hlt_δ x (left_ne_zero_of_mul hmul))
        obtain ⟨b, hbC, hyb⟩ :=
          (Metric.infDist_lt_iff hC_ne).mp (hlt_δ y (right_ne_zero_of_mul hmul))
        exact not_le_of_gt (max_lt hxa hyb) (hsep a haC b hbC x y hxy)
      have hC_meas : MeasurableSet C := hC_compact.isClosed.measurableSet
      have hint_f : Integrable f μ := integrable_of_compact_measure μ f
      have hint_f2 : Integrable (f * f : C(V, ℝ)) μ := integrable_of_compact_measure μ (f * f)
      let α : ℝ := ∫ x : V, (f * f : C(V, ℝ)) x ∂μ
      have hμC_le_α : μ.real C ≤ α := by
        have hpt : ∀ x : V, C.indicator (fun _ : V ↦ (1 : ℝ)) x ≤ (f * f : C(V, ℝ)) x := fun x ↦ by
          by_cases hx : x ∈ C
          · simp [hx, hf_on_C x hx]
          · simpa [hx] using mul_nonneg (hf_nonneg x) (hf_nonneg x)
        simpa [α, integral_indicator hC_meas, smul_eq_mul] using
          integral_mono ((integrable_const (1 : ℝ)).indicator hC_meas) hint_f2 hpt
      have hα_pos : 0 < α := hμC_pos.trans_le hμC_le_α
      have hα_le_int_f : α ≤ ∫ x : V, f x ∂μ := integral_mono hint_f2 hint_f fun x ↦ by
        change f x * f x ≤ f x
        nlinarith [hf_nonneg x, hf_le_one x]
      let Kf : C(V × V, ℝ) := α⁻¹ • ContinuousMap.outerProdKernel f
      have hKf_mem : Kf ∈ compactLovaszThetaSet G μ := by
        refine ⟨(ContinuousMap.isPosSemidefKernel_outerProdKernel f).smul
            (inv_nonneg.mpr hα_pos.le), ?_, fun x y hxy ↦ ?_⟩
        · have hdiag_eq : (∫ x : V, Kf (x, x) ∂μ) = α⁻¹ * α := by
            simp [Kf, α, ContinuousMap.outerProdKernel_apply, integral_const_mul]
          rw [hdiag_eq, inv_mul_cancel₀ hα_pos.ne']
        · simp [Kf, ContinuousMap.outerProdKernel_apply, hf_edge x y hxy]
      have hKf_obj : (∫ x : V, ∫ y : V, Kf (x, y) ∂μ ∂μ) = α⁻¹ * (∫ x : V, f x ∂μ) ^ 2 := by
        have hinner : ∀ x : V, (∫ y : V, Kf (x, y) ∂μ) = (α⁻¹ * f x) * ∫ y : V, f y ∂μ := fun x ↦ by
          simp only [Kf, ContinuousMap.smul_apply, ContinuousMap.outerProdKernel_apply, smul_eq_mul]
          rw [show (fun y : V ↦ α⁻¹ * (f x * f y)) = fun y : V ↦ (α⁻¹ * f x) * f y by
            ext y; ring, integral_const_mul]
        simp_rw [hinner, integral_mul_const, integral_const_mul, sq]
        ring
      have hbound : μ.real C ≤ α⁻¹ * (∫ x : V, f x ∂μ) ^ 2 := by
        have h1 : α * μ.real C ≤ (∫ x : V, f x ∂μ) ^ 2 := by
          have : α * α ≤ (∫ x : V, f x ∂μ) ^ 2 := by nlinarith [hα_pos, hα_le_int_f]
          nlinarith [hα_pos, hμC_le_α]
        exact (le_inv_mul_iff₀ hα_pos).mpr (by linarith)
      exact hbound.trans (hKf_obj ▸ le_compactLovaszTheta_of_mem hKf_mem)

/-- **Measurable independent-set bound**: on a compact metric space `V` equipped with a finite
Borel measure `μ`, if the edge set `{p : V × V | G.Adj p.1 p.2}` is closed, then every
Borel-measurable `G`-independent set `s ⊆ V` satisfies `μ.real s ≤ compactLovaszTheta G μ`. -/
theorem measureReal_le_compactLovaszTheta_of_isIndepSet (G : SimpleGraph V) (μ : Measure V)
    [IsFiniteMeasure μ] (hE_closed : IsClosed {p : V × V | G.Adj p.1 p.2}) {s : Set V}
    (hs_meas : MeasurableSet s) (hs_indep : G.IsIndepSet s) :
    μ.real s ≤ compactLovaszTheta G μ := by
  have htheta_nonneg : 0 ≤ compactLovaszTheta G μ := compactLovaszTheta_nonneg G μ
  have hle_enn : μ s ≤ ENNReal.ofReal (compactLovaszTheta G μ) := by
    rw [hs_meas.measure_eq_iSup_isCompact_of_ne_top (measure_ne_top μ s)]
    refine iSup₂_le fun C hCs ↦ iSup_le fun hC_compact ↦ ?_
    have hreal := measureReal_le_compactLovaszTheta_of_isCompact_isIndepSet G μ hE_closed
      hC_compact (hs_indep.mono hCs)
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ C)]
    exact ENNReal.ofReal_le_ofReal hreal
  simpa [Measure.real, ENNReal.toReal_ofReal htheta_nonneg] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn

end IndependenceMeasureBound

/-! ### Exact finite-graph reduction under counting measure -/

section FiniteGraphReduction

/-- **Exact finite-graph reduction**: on a finite vertex set `V` equipped with the discrete
topology, the discrete measurable structure, and counting measure `Measure.count`, the compact
Lovász theta number `compactLovaszTheta G Measure.count` equals Lovász's finite semidefinite
`lovaszTheta G`. -/
theorem compactLovaszTheta_count_eq_lovaszTheta {V : Type*} [Fintype V] [TopologicalSpace V]
    [DiscreteTopology V] [MeasurableSpace V] [DiscreteMeasurableSpace V] (G : SimpleGraph V) :
    compactLovaszTheta G Measure.count = lovaszTheta G := by
  have himg :
      ((fun K : C(V × V, ℝ) ↦ ∫ x : V, ∫ y : V, K (x, y) ∂Measure.count ∂Measure.count) ''
          compactLovaszThetaSet G Measure.count) =
        ((fun B : Matrix V V ℝ ↦ ∑ u : V, ∑ v : V, B u v) '' G.lovaszThetaSet) := by
    ext z; simp only [Set.mem_image, mem_compactLovaszThetaSet_iff,
      _root_.SimpleGraph.mem_lovaszThetaSet_iff]
    constructor
    · rintro ⟨K, ⟨hpsd, hdiag, hadj⟩, rfl⟩
      refine ⟨Matrix.of fun u v : V ↦ K (u, v), ⟨hpsd.posSemidef_matrix id, ?_, hadj⟩, by simp⟩
      simpa [Matrix.trace, Matrix.diag_apply] using hdiag
    · rintro ⟨B, ⟨hpsd, htr, hadj⟩, rfl⟩
      let KB : C(V × V, ℝ) := ⟨fun p ↦ B p.1 p.2, continuous_of_discreteTopology⟩
      have hKB_psd : ContinuousMap.IsPosSemidefKernel KB :=
        ContinuousMap.isPosSemidefKernel_iff_forall_posSemidef_matrix.mpr fun _ x ↦ hpsd.submatrix x
      refine ⟨KB, ⟨hKB_psd, ?_, hadj⟩, by simp [KB]⟩
      simpa [KB, Matrix.trace, Matrix.diag_apply] using htr
  rw [compactLovaszTheta_def, G.lovaszTheta_def, himg]

end FiniteGraphReduction

/-! ### Non-vacuity and concrete separation witnesses on `Fin 2` -/

section FinTwoWitnesses

/-- Strict separation witness on `Fin 2`: the constant kernel `1 / 2` belongs to
`compactLovaszThetaSet (⊥ : SimpleGraph (Fin 2)) Measure.count` but does not belong to
`compactLovaszThetaSet (⊤ : SimpleGraph (Fin 2)) Measure.count`. -/
theorem half_const_mem_bot_and_not_mem_top_fin_two :
    let K : C(Fin 2 × Fin 2, ℝ) := ContinuousMap.const (Fin 2 × Fin 2) (2 : ℝ)⁻¹
    K ∈ compactLovaszThetaSet (⊥ : SimpleGraph (Fin 2)) Measure.count ∧
      K ∉ compactLovaszThetaSet (⊤ : SimpleGraph (Fin 2)) Measure.count := by
  intro K; refine ⟨mem_compactLovaszThetaSet_bot_iff.mpr
    ⟨ContinuousMap.isPosSemidefKernel_const (by norm_num), by simp [K]⟩, ?_⟩
  rw [mem_compactLovaszThetaSet_iff]
  rintro ⟨_, _, hadj⟩
  have h01 : K (0, 1) = 0 := hadj 0 1 (by decide)
  simp [K] at h01

/-- On `Fin 2`, `compactLovaszTheta (⊥ : SimpleGraph (Fin 2)) Measure.count = 2`. -/
theorem compactLovaszTheta_bot_fin_two :
    compactLovaszTheta (⊥ : SimpleGraph (Fin 2)) Measure.count = 2 := by
  rw [compactLovaszTheta_count_eq_lovaszTheta, _root_.SimpleGraph.lovaszTheta_bot_fin_two]

/-- On `Fin 2`, `compactLovaszTheta (⊤ : SimpleGraph (Fin 2)) Measure.count = 1`. -/
theorem compactLovaszTheta_top_fin_two :
    compactLovaszTheta (⊤ : SimpleGraph (Fin 2)) Measure.count = 1 := by
  rw [compactLovaszTheta_count_eq_lovaszTheta, _root_.SimpleGraph.lovaszTheta_top_fin_two]

/-- Strict separation on `Fin 2`:
`compactLovaszTheta (⊤ : SimpleGraph (Fin 2)) Measure.count <
  compactLovaszTheta (⊥ : SimpleGraph (Fin 2)) Measure.count`. -/
theorem compactLovaszTheta_top_lt_bot_fin_two :
    compactLovaszTheta (⊤ : SimpleGraph (Fin 2)) Measure.count <
      compactLovaszTheta (⊥ : SimpleGraph (Fin 2)) Measure.count := by
  rw [compactLovaszTheta_top_fin_two, compactLovaszTheta_bot_fin_two]; norm_num

end FinTwoWitnesses
end SimpleGraph

end PaperLib
