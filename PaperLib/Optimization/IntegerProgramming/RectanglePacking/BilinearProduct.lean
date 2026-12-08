module

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.Analysis.Convex.Hull

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Glover–McCormick Linearization of Continuous-Binary Products

Reusable mixed-integer linear programming infrastructure for linearizing bilinear products
`g = s * w` between a bounded continuous scalar `s ∈ [L, U]` (and its nonnegative Glover
specialization `s ∈ [0, M]`) and a binary indicator `w ∈ {0, 1}`, characterizing the continuous
relaxation convex hull in `ℝ × ℝ × ℝ`, quantifying fractional LP-relaxation gaps and big-M
bound inflation, and aggregating linearized mode products across finite `SOS1` binary-simplex
constraints `∑ q ∈ Q, w q = 1`.

## Main declarations

- **Two-sided McCormick and nonnegative Glover predicates**:
  `PaperLib.Optimization.IsMcCormickBinProduct`, `PaperLib.Optimization.IsNonnegBinProduct`,
  `PaperLib.Optimization.isNonnegBinProduct_iff_isMcCormickBinProduct`.
- **Binary exactness, implicit box bounds, uniqueness, and monotonicity**:
  `PaperLib.Optimization.IsMcCormickBinProduct.eq_mul_of_isBinary`,
  `PaperLib.Optimization.IsMcCormickBinProduct.mem_Icc_of_isBinary`,
  `PaperLib.Optimization.isMcCormickBinProduct_mul_iff`,
  `PaperLib.Optimization.isMcCormickBinProduct_iff_of_isBinary`,
  `PaperLib.Optimization.existsUnique_isMcCormickBinProduct`,
  `PaperLib.Optimization.IsNonnegBinProduct.nonneg_left`,
  `PaperLib.Optimization.IsNonnegBinProduct.eq_self_of_eq_one`,
  `PaperLib.Optimization.IsNonnegBinProduct.eq_zero_of_eq_zero`,
  `PaperLib.Optimization.IsNonnegBinProduct.eq_mul_of_isBinary`,
  `PaperLib.Optimization.IsNonnegBinProduct.mem_Icc_of_isBinary`,
  `PaperLib.Optimization.isNonnegBinProduct_mul_iff`,
  `PaperLib.Optimization.isNonnegBinProduct_iff_of_isBinary`,
  `PaperLib.Optimization.IsNonnegBinProduct.eq_of_isBinary`,
  `PaperLib.Optimization.existsUnique_isNonnegBinProduct`,
  `PaperLib.Optimization.IsNonnegBinProduct.mono_M`,
  `PaperLib.Optimization.IsNonnegBinProduct.mono_M_of_isBinary`.
- **Exact convex-hull characterization in `ℝ × ℝ × ℝ`**:
  `PaperLib.Optimization.binProductGraph`, `PaperLib.Optimization.mcCormickBinProductSet`,
  `PaperLib.Optimization.convex_mcCormickBinProductSet`,
  `PaperLib.Optimization.convexHull_binProductGraph_eq`,
  `PaperLib.Optimization.mem_convexHull_binProductGraph_iff`,
  `PaperLib.Optimization.mem_convexHull_nonnegBinProductGraph_iff`,
  `PaperLib.Optimization.convexHull_binProductGraph_eq_vertices`.
- **Fractional LP-relaxation gap and strict big-M enlargement**:
  `PaperLib.Optimization.exists_fractional_isNonnegBinProduct_ne_mul`,
  `PaperLib.Optimization.exists_fractional_isNonnegBinProduct_gap`,
  `PaperLib.Optimization.exists_fractional_isNonnegBinProduct_gap_mem_Icc`.
- **Finite `SOS1` binary-simplex selection and product-sum aggregation**:
  `PaperLib.Optimization.existsUnique_mem_eq_one_of_sum_binary_eq_one`,
  `PaperLib.Optimization.sum_binary_mul_eq_of_eq_one`,
  `PaperLib.Optimization.mem_Icc_of_isNonnegBinProduct_of_sum_eq_one`,
  `PaperLib.Optimization.sum_eq_of_isNonnegBinProduct_of_sum_eq_one`,
  `PaperLib.Optimization.sum_mul_eq_of_isNonnegBinProduct`,
  `PaperLib.Optimization.sum_mul_eq_of_isNonnegBinProduct_of_sum_eq_one`,
  `PaperLib.Optimization.existsUnique_eq_one_of_sum_binary_eq_one`,
  `PaperLib.Optimization.sum_univ_eq_of_isNonnegBinProduct_of_sum_eq_one`,
  `PaperLib.Optimization.sum_univ_mul_eq_of_isNonnegBinProduct`,
  `PaperLib.Optimization.sum_univ_mul_eq_of_isNonnegBinProduct_of_sum_eq_one`.

## References

- M. Conforti, G. Cornuéjols, and G. Zambelli, *Integer Programming*, Graduate Texts in
  Mathematics, vol. 271, Springer, 2014. DOI: `10.1007/978-3-319-11008-0`.
- F. Glover, *Improved Linear Integer Programming Formulations of Nonlinear Integer Problems*,
  Management Science 22(4) (1975), 455–460. DOI: `10.1287/mnsc.22.4.455`.
- G. P. McCormick, *Computability of global solutions to factorable nonconvex programs:
  Part I — Convex underestimating problems*, Mathematical Programming 10 (1976), 147–175.
  DOI: `10.1007/bf01580665`.
- G. L. Nemhauser and L. A. Wolsey, *Integer and Combinatorial Optimization*, Wiley, 1988.
  DOI: `10.1002/9781118627372`.
-/

public section

open Optimization

namespace PaperLib.Optimization

/-! ### Two-sided McCormick and nonnegative Glover binary-product systems -/

section DefinitionsAndExactness

/-- Two-sided McCormick linearization of the continuous-binary product `g = s * w` on `[L, U]`:
`L * w ≤ g ≤ U * w` and `s - U * (1 - w) ≤ g ≤ s - L * (1 - w)`. -/
def IsMcCormickBinProduct (L U s w g : ℝ) : Prop :=
  L * w ≤ g ∧ g ≤ U * w ∧ s - U * (1 - w) ≤ g ∧ g ≤ s - L * (1 - w)

lemma isMcCormickBinProduct_def (L U s w g : ℝ) :
    IsMcCormickBinProduct L U s w g =
      (L * w ≤ g ∧ g ≤ U * w ∧ s - U * (1 - w) ≤ g ∧ g ≤ s - L * (1 - w)) := by rfl

@[grind =]
lemma isMcCormickBinProduct_iff (L U s w g : ℝ) :
    IsMcCormickBinProduct L U s w g ↔
      L * w ≤ g ∧ g ≤ U * w ∧ s - U * (1 - w) ≤ g ∧ g ≤ s - L * (1 - w) := Iff.rfl

/-- Nonnegative Glover linearization of the continuous-binary product `g = s * w` on `[0, M]`:
`s - (1 - w) * M ≤ g`, `g ≤ s`, `g ≤ M * w`, and `0 ≤ g`. -/
def IsNonnegBinProduct (M s w g : ℝ) : Prop :=
  s - (1 - w) * M ≤ g ∧ g ≤ s ∧ g ≤ M * w ∧ 0 ≤ g

lemma isNonnegBinProduct_def (M s w g : ℝ) :
    IsNonnegBinProduct M s w g =
      (s - (1 - w) * M ≤ g ∧ g ≤ s ∧ g ≤ M * w ∧ 0 ≤ g) := by rfl

@[grind =]
lemma isNonnegBinProduct_iff (M s w g : ℝ) :
    IsNonnegBinProduct M s w g ↔
      s - (1 - w) * M ≤ g ∧ g ≤ s ∧ g ≤ M * w ∧ 0 ≤ g := Iff.rfl

/-- The nonnegative Glover binary-product system with bound `M` is equivalent to the two-sided
McCormick binary-product system on `[0, M]`. -/
theorem isNonnegBinProduct_iff_isMcCormickBinProduct (M s w g : ℝ) :
    IsNonnegBinProduct M s w g ↔ IsMcCormickBinProduct 0 M s w g := by
  simp only [isNonnegBinProduct_iff, isMcCormickBinProduct_iff]
  constructor <;> intro ⟨h1, h2, h3, h4⟩ <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- At `w = 1`, the two-sided McCormick system forces `g = s`. -/
theorem IsMcCormickBinProduct.eq_self_of_eq_one {L U s w g : ℝ}
    (h : IsMcCormickBinProduct L U s w g) (hw : w = 1) : g = s := by
  subst hw
  rw [isMcCormickBinProduct_iff] at h
  linarith

/-- At `w = 0`, the two-sided McCormick system forces `g = 0`. -/
theorem IsMcCormickBinProduct.eq_zero_of_eq_zero {L U s w g : ℝ}
    (h : IsMcCormickBinProduct L U s w g) (hw : w = 0) : g = 0 := by
  subst hw
  rw [isMcCormickBinProduct_iff] at h
  linarith

/-- For binary `w ∈ {0, 1}`, `IsMcCormickBinProduct L U s w g` forces `g = s * w`. -/
theorem IsMcCormickBinProduct.eq_mul_of_isBinary {L U s w g : ℝ}
    (h : IsMcCormickBinProduct L U s w g) (hw : IsBinary w) : g = s * w := by
  rw [isBinary_iff] at hw
  rcases hw with rfl | rfl
  · simp [h.eq_zero_of_eq_zero rfl]
  · simp [h.eq_self_of_eq_one rfl]

/-- For binary `w ∈ {0, 1}`, `IsMcCormickBinProduct L U s w g` enforces `s ∈ [L, U]`. -/
theorem IsMcCormickBinProduct.mem_Icc_of_isBinary {L U s w g : ℝ}
    (h : IsMcCormickBinProduct L U s w g) (hw : IsBinary w) : s ∈ Set.Icc L U := by
  rw [isBinary_iff] at hw
  rw [isMcCormickBinProduct_iff] at h
  rcases hw with rfl | rfl <;> exact ⟨by linarith, by linarith⟩

/-- For binary `w ∈ {0, 1}`, `IsMcCormickBinProduct L U s w (s * w)` holds iff `s ∈ [L, U]`. -/
theorem isMcCormickBinProduct_mul_iff {L U s w : ℝ} (hw : IsBinary w) :
    IsMcCormickBinProduct L U s w (s * w) ↔ s ∈ Set.Icc L U := by
  refine ⟨fun h ↦ h.mem_Icc_of_isBinary hw, fun ⟨hL, hU⟩ ↦ ?_⟩
  rw [isBinary_iff] at hw
  rw [isMcCormickBinProduct_iff]
  rcases hw with rfl | rfl <;> exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Exact characterization on binary `w ∈ {0, 1}`: `IsMcCormickBinProduct L U s w g` holds if and
only if `g = s * w` and `s ∈ [L, U]`. -/
theorem isMcCormickBinProduct_iff_of_isBinary {L U s w g : ℝ} (hw : IsBinary w) :
    IsMcCormickBinProduct L U s w g ↔ g = s * w ∧ s ∈ Set.Icc L U := by
  refine ⟨fun h ↦ ⟨h.eq_mul_of_isBinary hw, h.mem_Icc_of_isBinary hw⟩, ?_⟩
  rintro ⟨rfl, hs⟩
  exact (isMcCormickBinProduct_mul_iff hw).mpr hs

/-- Uniqueness of `g` in the two-sided McCormick system when `w` is binary. -/
theorem IsMcCormickBinProduct.eq_of_isBinary {L U s w g₁ g₂ : ℝ}
    (h₁ : IsMcCormickBinProduct L U s w g₁) (h₂ : IsMcCormickBinProduct L U s w g₂)
    (hw : IsBinary w) : g₁ = g₂ :=
  (h₁.eq_mul_of_isBinary hw).trans (h₂.eq_mul_of_isBinary hw).symm

/-- For binary `w ∈ {0, 1}` and `s ∈ [L, U]`, there exists a unique `g` satisfying
`IsMcCormickBinProduct L U s w g`. -/
theorem existsUnique_isMcCormickBinProduct {L U s w : ℝ}
    (hw : IsBinary w) (hs : s ∈ Set.Icc L U) :
    ∃! g : ℝ, IsMcCormickBinProduct L U s w g :=
  ⟨s * w, (isMcCormickBinProduct_mul_iff hw).mpr hs, fun _ hg ↦ hg.eq_mul_of_isBinary hw⟩

/-- Relaxing `[L, U]` to a wider interval `[L', U']` preserves `IsMcCormickBinProduct` whenever
`w ∈ [0, 1]`. -/
theorem IsMcCormickBinProduct.mono_bounds {L U L' U' s w g : ℝ}
    (h : IsMcCormickBinProduct L U s w g) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hL : L' ≤ L) (hU : U ≤ U') :
    IsMcCormickBinProduct L' U' s w g := by
  rw [isMcCormickBinProduct_iff] at h ⊢
  have h1w : 0 ≤ 1 - w := sub_nonneg.mpr hw1
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right hL hw0).trans h.1
  · exact h.2.1.trans (mul_le_mul_of_nonneg_right hU hw0)
  · linarith [mul_le_mul_of_nonneg_right hU h1w]
  · linarith [mul_le_mul_of_nonneg_right hL h1w]

/-- Unconditional nonnegativity of `s`: `IsNonnegBinProduct M s w g` implies `0 ≤ s` directly from
`0 ≤ g` and `g ≤ s`, without any integrality assumption on `w`. -/
theorem IsNonnegBinProduct.nonneg_left {M s w g : ℝ}
    (h : IsNonnegBinProduct M s w g) : 0 ≤ s :=
  h.2.2.2.trans h.2.1

/-- At `w = 1`, `IsNonnegBinProduct M s w g` forces `g = s`. -/
theorem IsNonnegBinProduct.eq_self_of_eq_one {M s w g : ℝ}
    (h : IsNonnegBinProduct M s w g) (hw : w = 1) : g = s :=
  ((isNonnegBinProduct_iff_isMcCormickBinProduct M s w g).mp h).eq_self_of_eq_one hw

/-- At `w = 0`, `IsNonnegBinProduct M s w g` forces `g = 0`. -/
theorem IsNonnegBinProduct.eq_zero_of_eq_zero {M s w g : ℝ}
    (h : IsNonnegBinProduct M s w g) (hw : w = 0) : g = 0 :=
  ((isNonnegBinProduct_iff_isMcCormickBinProduct M s w g).mp h).eq_zero_of_eq_zero hw

/-- For binary `w ∈ {0, 1}`, `IsNonnegBinProduct M s w g` forces `g = s * w`. -/
theorem IsNonnegBinProduct.eq_mul_of_isBinary {M s w g : ℝ}
    (h : IsNonnegBinProduct M s w g) (hw : IsBinary w) : g = s * w :=
  ((isNonnegBinProduct_iff_isMcCormickBinProduct M s w g).mp h).eq_mul_of_isBinary hw

/-- For binary `w ∈ {0, 1}`, `IsNonnegBinProduct M s w g` enforces `s ∈ [0, M]`. -/
theorem IsNonnegBinProduct.mem_Icc_of_isBinary {M s w g : ℝ}
    (h : IsNonnegBinProduct M s w g) (hw : IsBinary w) : s ∈ Set.Icc 0 M :=
  ((isNonnegBinProduct_iff_isMcCormickBinProduct M s w g).mp h).mem_Icc_of_isBinary hw

/-- For binary `w ∈ {0, 1}`, `IsNonnegBinProduct M s w (s * w)` holds iff `s ∈ [0, M]`. -/
theorem isNonnegBinProduct_mul_iff {M s w : ℝ} (hw : IsBinary w) :
    IsNonnegBinProduct M s w (s * w) ↔ s ∈ Set.Icc 0 M := by
  rw [isNonnegBinProduct_iff_isMcCormickBinProduct, isMcCormickBinProduct_mul_iff hw]

/-- Exact characterization on binary `w ∈ {0, 1}`: `IsNonnegBinProduct M s w g` holds if and only
if `g = s * w` and `s ∈ [0, M]`. -/
theorem isNonnegBinProduct_iff_of_isBinary {M s w g : ℝ} (hw : IsBinary w) :
    IsNonnegBinProduct M s w g ↔ g = s * w ∧ s ∈ Set.Icc 0 M := by
  rw [isNonnegBinProduct_iff_isMcCormickBinProduct, isMcCormickBinProduct_iff_of_isBinary hw]

/-- Uniqueness of `g` in `IsNonnegBinProduct M s w g` when `w` is binary. -/
theorem IsNonnegBinProduct.eq_of_isBinary {M s w g₁ g₂ : ℝ}
    (h₁ : IsNonnegBinProduct M s w g₁) (h₂ : IsNonnegBinProduct M s w g₂)
    (hw : IsBinary w) : g₁ = g₂ :=
  (h₁.eq_mul_of_isBinary hw).trans (h₂.eq_mul_of_isBinary hw).symm

/-- For binary `w ∈ {0, 1}` and `s ∈ [0, M]`, there exists a unique `g` satisfying
`IsNonnegBinProduct M s w g`. -/
theorem existsUnique_isNonnegBinProduct {M s w : ℝ}
    (hw : IsBinary w) (hs : s ∈ Set.Icc 0 M) :
    ∃! g : ℝ, IsNonnegBinProduct M s w g :=
  ⟨s * w, (isNonnegBinProduct_mul_iff hw).mpr hs, fun _ hg ↦ hg.eq_mul_of_isBinary hw⟩

/-- Increasing `M` to `M'` preserves `IsNonnegBinProduct` whenever `w ∈ [0, 1]`. -/
theorem IsNonnegBinProduct.mono_M {M M' s w g : ℝ}
    (h : IsNonnegBinProduct M s w g) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hM : M ≤ M') :
    IsNonnegBinProduct M' s w g :=
  (isNonnegBinProduct_iff_isMcCormickBinProduct M' s w g).mpr
    (((isNonnegBinProduct_iff_isMcCormickBinProduct M s w g).mp h).mono_bounds hw0 hw1 le_rfl hM)

/-- Increasing `M` to `M'` preserves `IsNonnegBinProduct` whenever `w` is binary. -/
theorem IsNonnegBinProduct.mono_M_of_isBinary {M M' s w g : ℝ}
    (h : IsNonnegBinProduct M s w g) (hw : IsBinary w) (hM : M ≤ M') :
    IsNonnegBinProduct M' s w g :=
  h.mono_M hw.nonneg hw.le_one hM

end DefinitionsAndExactness

/-! ### Convex-hull characterization of the McCormick binary-product polytope -/

section ConvexHull

/-- The disconnected two-segment graph `{(s, w, s * w) : s ∈ [L, U], w ∈ {0, 1}}` in
`ℝ × ℝ × ℝ` of the continuous-binary product over `[L, U]`. -/
def binProductGraph (L U : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc L U ∧ IsBinary p.2.1 ∧ p.2.2 = p.1 * p.2.1}

lemma binProductGraph_def (L U : ℝ) :
    binProductGraph L U =
      {p | p.1 ∈ Set.Icc L U ∧ IsBinary p.2.1 ∧ p.2.2 = p.1 * p.2.1} := by rfl

@[grind =]
lemma mem_binProductGraph_iff {L U : ℝ} {p : ℝ × ℝ × ℝ} :
    p ∈ binProductGraph L U ↔ p.1 ∈ Set.Icc L U ∧ IsBinary p.2.1 ∧ p.2.2 = p.1 * p.2.1 :=
  Iff.rfl

/-- The continuous McCormick relaxation polytope in `ℝ × ℝ × ℝ` cut out by `w ∈ [0, 1]` and
`IsMcCormickBinProduct L U s w g`. -/
def mcCormickBinProductSet (L U : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | p.2.1 ∈ Set.Icc 0 1 ∧ IsMcCormickBinProduct L U p.1 p.2.1 p.2.2}

lemma mcCormickBinProductSet_def (L U : ℝ) :
    mcCormickBinProductSet L U =
      {p | p.2.1 ∈ Set.Icc 0 1 ∧ IsMcCormickBinProduct L U p.1 p.2.1 p.2.2} := by rfl

@[grind =]
lemma mem_mcCormickBinProductSet_iff {L U : ℝ} {p : ℝ × ℝ × ℝ} :
    p ∈ mcCormickBinProductSet L U ↔
      p.2.1 ∈ Set.Icc 0 1 ∧ IsMcCormickBinProduct L U p.1 p.2.1 p.2.2 := Iff.rfl

/-- The McCormick binary-product relaxation set `mcCormickBinProductSet L U` is convex in
`ℝ × ℝ × ℝ`. -/
theorem convex_mcCormickBinProductSet (L U : ℝ) : Convex ℝ (mcCormickBinProductSet L U) := by
  rintro ⟨s₁, w₁, g₁⟩ h₁ ⟨s₂, w₂, g₂⟩ h₂ a b ha hb hab
  simp only [mem_mcCormickBinProductSet_iff, Set.mem_Icc, isMcCormickBinProduct_iff,
    Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h₁ h₂ ⊢
  rcases h₁ with ⟨⟨hw₁0, hw₁1⟩, hL₁, hU₁, hsU₁, hsL₁⟩
  rcases h₂ with ⟨⟨hw₂0, hw₂1⟩, hL₂, hU₂, hsU₂, hsL₂⟩
  have h1w : 1 - (a * w₁ + b * w₂) = a * (1 - w₁) + b * (1 - w₂) := by linarith
  refine ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith, ?_, ?_⟩
  · rw [h1w]; nlinarith
  · rw [h1w]; nlinarith

lemma binProductGraph_subset_mcCormickBinProductSet (L U : ℝ) :
    binProductGraph L U ⊆ mcCormickBinProductSet L U := by
  rintro ⟨s, w, g⟩ hp
  rw [mem_binProductGraph_iff] at hp
  dsimp only at hp
  rcases hp with ⟨hs, hw, rfl⟩
  exact ⟨hw.mem_Icc, (isMcCormickBinProduct_mul_iff hw).mpr hs⟩

/-- A point `(s, w, g) ∈ ℝ × ℝ × ℝ` belongs to the convex hull of `binProductGraph L U` if and
only if `w ∈ [0, 1]` and `IsMcCormickBinProduct L U s w g`. -/
theorem mem_convexHull_binProductGraph_iff {L U s w g : ℝ} :
    (s, w, g) ∈ convexHull ℝ (binProductGraph L U) ↔
      w ∈ Set.Icc 0 1 ∧ IsMcCormickBinProduct L U s w g := by
  constructor
  · intro hmem
    exact convexHull_min (binProductGraph_subset_mcCormickBinProductSet L U)
      (convex_mcCormickBinProductSet L U) hmem
  · rintro ⟨⟨hw0, hw1⟩, hmc⟩
    rcases eq_or_lt_of_le hw0 with rfl | hw_pos
    · have hw_bin : IsBinary (0 : ℝ) := isBinary_zero
      obtain ⟨hg, hs⟩ := (isMcCormickBinProduct_iff_of_isBinary hw_bin).mp hmc
      exact subset_convexHull ℝ (binProductGraph L U) ⟨hs, hw_bin, hg⟩
    · rcases eq_or_lt_of_le hw1 with rfl | hw_lt
      · have hw_bin : IsBinary (1 : ℝ) := isBinary_one
        obtain ⟨hg, hs⟩ := (isMcCormickBinProduct_iff_of_isBinary hw_bin).mp hmc
        exact subset_convexHull ℝ (binProductGraph L U) ⟨hs, hw_bin, hg⟩
      · have h1w_pos : 0 < 1 - w := sub_pos.mpr hw_lt
        rw [isMcCormickBinProduct_iff] at hmc
        rcases hmc with ⟨hLw, hUw, hsU, hsL⟩
        let p₀ : ℝ × ℝ × ℝ := ((s - g) / (1 - w), 0, 0)
        let p₁ : ℝ × ℝ × ℝ := (g / w, 1, g / w)
        have hp₀ : p₀ ∈ binProductGraph L U := by
          refine ⟨⟨?_, ?_⟩, isBinary_zero, by simp [p₀]⟩
          · rw [le_div_iff₀ h1w_pos]; linarith
          · rw [div_le_iff₀ h1w_pos]; linarith
        have hp₁ : p₁ ∈ binProductGraph L U := by
          refine ⟨⟨?_, ?_⟩, isBinary_one, by simp [p₁]⟩
          · exact (le_div_iff₀ hw_pos).mpr hLw
          · exact (div_le_iff₀ hw_pos).mpr hUw
        have hcomb : (1 - w) • p₀ + w • p₁ = (s, w, g) := by
          have hw_ne : w ≠ 0 := hw_pos.ne'
          have h1w_ne : 1 - w ≠ 0 := h1w_pos.ne'
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · simp only [p₀, p₁, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
            field_simp
            ring
          · simp [p₀, p₁]
          · simp only [p₀, p₁, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
            field_simp
            ring
        rw [← hcomb]
        exact (convex_convexHull ℝ (binProductGraph L U))
          (subset_convexHull ℝ _ hp₀) (subset_convexHull ℝ _ hp₁)
          h1w_pos.le hw_pos.le (sub_add_cancel 1 w)

/-- Set-equality form of the McCormick convex-hull theorem: the convex hull of
`binProductGraph L U` equals `mcCormickBinProductSet L U`. -/
theorem convexHull_binProductGraph_eq (L U : ℝ) :
    convexHull ℝ (binProductGraph L U) = mcCormickBinProductSet L U := by
  ext ⟨s, w, g⟩
  exact mem_convexHull_binProductGraph_iff

/-- Nonnegative Glover convex-hull characterization: `(s, w, g)` belongs to
`convexHull ℝ (binProductGraph 0 M)` if and only if `w ∈ [0, 1]` and
`IsNonnegBinProduct M s w g`. -/
theorem mem_convexHull_nonnegBinProductGraph_iff {M s w g : ℝ} :
    (s, w, g) ∈ convexHull ℝ (binProductGraph 0 M) ↔
      w ∈ Set.Icc 0 1 ∧ IsNonnegBinProduct M s w g := by
  rw [mem_convexHull_binProductGraph_iff, isNonnegBinProduct_iff_isMcCormickBinProduct]

/-- When `L ≤ U`, the convex hull of `binProductGraph L U` coincides with the convex hull of its
four extreme corner points `(L, 0, 0)`, `(U, 0, 0)`, `(L, 1, L)`, and `(U, 1, U)`. -/
theorem convexHull_binProductGraph_eq_vertices {L U : ℝ} (hLU : L ≤ U) :
    convexHull ℝ (binProductGraph L U) =
      convexHull ℝ {(L, 0, 0), (U, 0, 0), (L, 1, L), (U, 1, U)} := by
  let V : Set (ℝ × ℝ × ℝ) := {(L, 0, 0), (U, 0, 0), (L, 1, L), (U, 1, U)}
  apply le_antisymm
  · refine convexHull_min ?_ (convex_convexHull ℝ V)
    rintro ⟨s, w, g⟩ hp
    rw [mem_binProductGraph_iff] at hp
    dsimp only at hp
    rcases hp with ⟨⟨hLs, hsU⟩, hw, rfl⟩
    rw [isBinary_iff] at hw
    rcases eq_or_lt_of_le hLU with rfl | hLU_lt
    · have hs : s = L := le_antisymm hsU hLs
      subst hs
      rcases hw with rfl | rfl
      · exact subset_convexHull ℝ V (by simp [V])
      · exact subset_convexHull ℝ V (by simp [V])
    · have hUL_pos : 0 < U - L := sub_pos.mpr hLU_lt
      have hUL_ne : U - L ≠ 0 := hUL_pos.ne'
      let θ : ℝ := (s - L) / (U - L)
      have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hLs) hUL_pos.le
      have h1θ0 : 0 ≤ 1 - θ := by
        have hθ1 : θ ≤ 1 := (div_le_one hUL_pos).mpr (by linarith)
        exact sub_nonneg.mpr hθ1
      rcases hw with rfl | rfl
      · have hcomb : (1 - θ) • ((L, 0, 0) : ℝ × ℝ × ℝ) + θ • (U, 0, 0) = (s, 0, s * 0) := by
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · simp only [θ, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
            field_simp
            ring
          · simp
          · simp
        rw [← hcomb]
        exact (convex_convexHull ℝ V)
          (subset_convexHull ℝ V (by simp [V]))
          (subset_convexHull ℝ V (by simp [V]))
          h1θ0 hθ0 (sub_add_cancel 1 θ)
      · have hcomb : (1 - θ) • ((L, 1, L) : ℝ × ℝ × ℝ) + θ • (U, 1, U) = (s, 1, s * 1) := by
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · simp only [θ, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
            field_simp
            ring
          · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
            ring
          · simp only [θ, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
            field_simp
            ring
        rw [← hcomb]
        exact (convex_convexHull ℝ V)
          (subset_convexHull ℝ V (by simp [V]))
          (subset_convexHull ℝ V (by simp [V]))
          h1θ0 hθ0 (sub_add_cancel 1 θ)
  · refine convexHull_min ?_ (convex_convexHull ℝ (binProductGraph L U))
    intro p hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact subset_convexHull ℝ _ ⟨⟨le_rfl, hLU⟩, isBinary_zero, by ring⟩
    · exact subset_convexHull ℝ _ ⟨⟨hLU, le_rfl⟩, isBinary_zero, by ring⟩
    · exact subset_convexHull ℝ _ ⟨⟨le_rfl, hLU⟩, isBinary_one, by ring⟩
    · exact subset_convexHull ℝ _ ⟨⟨hLU, le_rfl⟩, isBinary_one, by ring⟩

end ConvexHull

/-! ### Fractional LP-relaxation gap and strict Big-$M$ enlargement -/

section FractionalGap

/-- Whenever `0 < M`, the continuous Glover relaxation admits fractional triples `(s, w, g)` with
`s ∈ [0, M]` and `w ∈ (0, 1)` where `g ≠ s * w` (explicitly `s = M / 2, w = 1 / 2, g = M / 2`). -/
theorem exists_fractional_isNonnegBinProduct_ne_mul {M : ℝ} (hM : 0 < M) :
    ∃ s ∈ Set.Icc 0 M, ∃ w ∈ Set.Ioo (0 : ℝ) 1, ∃ g : ℝ,
      IsNonnegBinProduct M s w g ∧ g ≠ s * w := by
  refine ⟨M / 2, ⟨by linarith, by linarith⟩, 1 / 2, ⟨by norm_num, by norm_num⟩, M / 2, ?_, ?_⟩
  · rw [isNonnegBinProduct_iff]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · linarith

/-- Strict LP-relaxation enlargement in `ℝ³`: whenever `0 ≤ M` and `M < M'`, there exists a
fractional witness `w ∈ (0, 1)` and `(s, g)` satisfying `IsNonnegBinProduct M' s w g` while
violating `IsNonnegBinProduct M s w g`. -/
theorem exists_fractional_isNonnegBinProduct_gap {M M' : ℝ} (hM0 : 0 ≤ M) (hMM' : M < M') :
    ∃ s : ℝ, ∃ w ∈ Set.Ioo (0 : ℝ) 1, ∃ g : ℝ,
      IsNonnegBinProduct M' s w g ∧ ¬ IsNonnegBinProduct M s w g := by
  refine ⟨(M + M') / 2, 1 / 2, ⟨by norm_num, by norm_num⟩, (M + M') / 4, ?_, ?_⟩
  · rw [isNonnegBinProduct_iff]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rw [isNonnegBinProduct_iff]
    intro ⟨h1, _, _, _⟩
    linarith

/-- Strict LP-relaxation enlargement on `[0, M]`: whenever `0 < M` and `M < M'`, even among points
already satisfying `s ∈ [0, M]`, inflating `M` to `M'` admits a fractional witness `w ∈ (0, 1)`
satisfying `IsNonnegBinProduct M' s w g` while violating `IsNonnegBinProduct M s w g` and having
`g ≠ s * w`. -/
theorem exists_fractional_isNonnegBinProduct_gap_mem_Icc {M M' : ℝ}
    (hM0 : 0 < M) (hMM' : M < M') :
    ∃ s ∈ Set.Icc 0 M, ∃ w ∈ Set.Ioo (0 : ℝ) 1, ∃ g : ℝ,
      IsNonnegBinProduct M' s w g ∧ ¬ IsNonnegBinProduct M s w g ∧ g ≠ s * w := by
  have hM'_pos : 0 < M' := hM0.trans hMM'
  have hdiv_pos : 0 < M / M' := div_pos hM0 hM'_pos
  have hdiv_lt : M / M' < 1 := (div_lt_one hM'_pos).mpr hMM'
  refine ⟨M, ⟨hM0.le, le_rfl⟩, 1 - M / M', ⟨by linarith, by linarith⟩, 0, ?_, ?_, ?_⟩
  · rw [isNonnegBinProduct_iff]
    have hcancel : (1 - (1 - M / M')) * M' = M := by
      have hne : M' ≠ 0 := hM'_pos.ne'
      field_simp
      ring
    refine ⟨by linarith, hM0.le, ?_, le_rfl⟩
    exact mul_nonneg hM'_pos.le (by linarith)
  · rw [isNonnegBinProduct_iff]
    intro ⟨h1, _, _, _⟩
    have hlt : (1 - (1 - M / M')) * M < M := by
      rw [sub_sub_cancel]
      simpa using mul_lt_mul_of_pos_right hdiv_lt hM0
    linarith
  · intro hzero
    have hw_pos : 0 < 1 - M / M' := by linarith
    linarith [mul_pos hM0 hw_pos]

end FractionalGap

/-! ### Finite `SOS1` binary-simplex selection and product-sum aggregation -/

section BinarySimplex

variable {ι : Type*}

/-- On a finite set `Q`, if every `w q` (`q ∈ Q`) is binary, `∑ q ∈ Q, w q = 1`, and `q₀ ∈ Q` has
`w q₀ = 1`, then `w q = 0` for every `q ∈ Q` with `q ≠ q₀`. -/
theorem eq_zero_of_mem_of_ne_of_sum_binary_eq_one {Q : Finset ι} {w : ι → ℝ} {q₀ q : ι}
    (hw : ∀ q' ∈ Q, IsBinary (w q')) (hsum : ∑ q' ∈ Q, w q' = 1)
    (hq₀ : q₀ ∈ Q) (hw₀ : w q₀ = 1) (hq : q ∈ Q) (hne : q ≠ q₀) :
    w q = 0 := by
  classical
  have herase_sum : ∑ q' ∈ Q.erase q₀, w q' = 0 := by
    have hsplit := Finset.add_sum_erase Q w hq₀
    linarith
  have hmem_erase : q ∈ Q.erase q₀ := Finset.mem_erase.mpr ⟨hne, hq⟩
  have hle : w q ≤ ∑ q' ∈ Q.erase q₀, w q' :=
    Finset.single_le_sum (fun q' hq' ↦ (hw q' (Finset.mem_of_mem_erase hq')).nonneg) hmem_erase
  have hge : 0 ≤ w q := (hw q hq).nonneg
  linarith

/-- Any family of binary weights `w` on `Q` with `∑ q ∈ Q, w q = 1` activates a unique index
`q* ∈ Q` with `w q* = 1`. -/
theorem existsUnique_mem_eq_one_of_sum_binary_eq_one {Q : Finset ι} {w : ι → ℝ}
    (hw : ∀ q ∈ Q, IsBinary (w q)) (hsum : ∑ q ∈ Q, w q = 1) :
    ∃! q, q ∈ Q ∧ w q = 1 := by
  have hex : ∃ q ∈ Q, w q = 1 := by
    by_contra! hall
    have hzero : ∑ q ∈ Q, w q = 0 :=
      Finset.sum_eq_zero fun q hq ↦ (hw q hq).eq_zero_of_ne_one (hall q hq)
    linarith
  rcases hex with ⟨q₀, hq₀, hw₀⟩
  refine ⟨q₀, ⟨hq₀, hw₀⟩, fun q ⟨hq, hwq⟩ ↦ ?_⟩
  by_contra hne
  have h0 := eq_zero_of_mem_of_ne_of_sum_binary_eq_one hw hsum hq₀ hw₀ hq hne
  linarith

/-- Weighted-rate collapse on a binary simplex: if `w q ∈ {0, 1}` on `Q`, `∑ q ∈ Q, w q = 1`, and
`q₀ ∈ Q` satisfies `w q₀ = 1`, then `∑ q ∈ Q, w q * r q = r q₀`. -/
theorem sum_binary_mul_eq_of_eq_one {Q : Finset ι} {w : ι → ℝ} {q₀ : ι}
    (hw : ∀ q ∈ Q, IsBinary (w q)) (hsum : ∑ q ∈ Q, w q = 1)
    (hq₀ : q₀ ∈ Q) (hw₀ : w q₀ = 1) (r : ι → ℝ) :
    ∑ q ∈ Q, w q * r q = r q₀ := by
  classical
  rw [← Finset.add_sum_erase Q (fun q ↦ w q * r q) hq₀, hw₀, one_mul]
  have herase : ∑ q ∈ Q.erase q₀, w q * r q = 0 := by
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    obtain ⟨hne, hqQ⟩ := Finset.mem_erase.mp hq
    rw [eq_zero_of_mem_of_ne_of_sum_binary_eq_one hw hsum hq₀ hw₀ hqQ hne, zero_mul]
  rw [herase, add_zero]

/-- Box-bound consequence of a binary-simplex Glover family: if `w q ∈ {0, 1}` on `Q`,
`∑ q ∈ Q, w q = 1`, and `IsNonnegBinProduct M val (w q) (g q)` for all `q ∈ Q`, then
`val ∈ [0, M]`. -/
theorem mem_Icc_of_isNonnegBinProduct_of_sum_eq_one {Q : Finset ι} {M val : ℝ} {w g : ι → ℝ}
    (hw : ∀ q ∈ Q, IsBinary (w q)) (hsum : ∑ q ∈ Q, w q = 1)
    (hg : ∀ q ∈ Q, IsNonnegBinProduct M val (w q) (g q)) :
    val ∈ Set.Icc 0 M := by
  obtain ⟨q₀, ⟨hq₀, _⟩, _⟩ := existsUnique_mem_eq_one_of_sum_binary_eq_one hw hsum
  exact (hg q₀ hq₀).mem_Icc_of_isBinary (hw q₀ hq₀)

/-- Sum identity for nonnegative Glover products over a binary simplex: if `w q ∈ {0, 1}` on `Q`,
`∑ q ∈ Q, w q = 1`, and `IsNonnegBinProduct M val (w q) (g q)` for all `q ∈ Q`, then
`∑ q ∈ Q, g q = val`. -/
theorem sum_eq_of_isNonnegBinProduct_of_sum_eq_one {Q : Finset ι} {M val : ℝ} {w g : ι → ℝ}
    (hw : ∀ q ∈ Q, IsBinary (w q)) (hsum : ∑ q ∈ Q, w q = 1)
    (hg : ∀ q ∈ Q, IsNonnegBinProduct M val (w q) (g q)) :
    ∑ q ∈ Q, g q = val := by
  calc
    ∑ q ∈ Q, g q = ∑ q ∈ Q, val * w q :=
      Finset.sum_congr rfl fun q hq ↦ (hg q hq).eq_mul_of_isBinary (hw q hq)
    _ = val * ∑ q ∈ Q, w q := (Finset.mul_sum Q w val).symm
    _ = val := by rw [hsum, mul_one]

/-- Rate-weighted sum identity for nonnegative Glover products over binary weights: if
`w q ∈ {0, 1}` and `IsNonnegBinProduct M val (w q) (g q)` for all `q ∈ Q`, then
`∑ q ∈ Q, g q * r q = val * ∑ q ∈ Q, w q * r q`. -/
theorem sum_mul_eq_of_isNonnegBinProduct {Q : Finset ι} {M val : ℝ} {w g : ι → ℝ}
    (hw : ∀ q ∈ Q, IsBinary (w q))
    (hg : ∀ q ∈ Q, IsNonnegBinProduct M val (w q) (g q)) (r : ι → ℝ) :
    ∑ q ∈ Q, g q * r q = val * ∑ q ∈ Q, w q * r q := by
  calc
    ∑ q ∈ Q, g q * r q = ∑ q ∈ Q, val * (w q * r q) := by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      rw [(hg q hq).eq_mul_of_isBinary (hw q hq), mul_assoc]
    _ = val * ∑ q ∈ Q, w q * r q := (Finset.mul_sum Q (fun q ↦ w q * r q) val).symm

/-- Active-mode evaluation of a rate-weighted Glover product sum over a binary simplex: when
`∑ q ∈ Q, w q = 1` and `q₀ ∈ Q` satisfies `w q₀ = 1`, `∑ q ∈ Q, g q * r q = val * r q₀`. -/
theorem sum_mul_eq_of_isNonnegBinProduct_of_sum_eq_one {Q : Finset ι} {M val : ℝ}
    {w g : ι → ℝ} {q₀ : ι}
    (hw : ∀ q ∈ Q, IsBinary (w q)) (hsum : ∑ q ∈ Q, w q = 1)
    (hg : ∀ q ∈ Q, IsNonnegBinProduct M val (w q) (g q))
    (hq₀ : q₀ ∈ Q) (hw₀ : w q₀ = 1) (r : ι → ℝ) :
    ∑ q ∈ Q, g q * r q = val * r q₀ := by
  rw [sum_mul_eq_of_isNonnegBinProduct hw hg r,
    sum_binary_mul_eq_of_eq_one hw hsum hq₀ hw₀ r]

end BinarySimplex

section FintypeSimplex

variable {ι : Type*} [Fintype ι]

/-- `Fintype` specialization: binary weights `w : ι → ℝ` with `∑ q, w q = 1` select a unique
index `q* : ι` with `w q* = 1`. -/
theorem existsUnique_eq_one_of_sum_binary_eq_one {w : ι → ℝ}
    (hw : ∀ q, IsBinary (w q)) (hsum : ∑ q, w q = 1) :
    ∃! q, w q = 1 := by
  simpa using existsUnique_mem_eq_one_of_sum_binary_eq_one (Q := Finset.univ)
    (fun q _ ↦ hw q) hsum

/-- `Fintype` specialization: if `w : ι → ℝ` is binary with `∑ q, w q = 1` and
`IsNonnegBinProduct M val (w q) (g q)` holds for all `q`, then `∑ q, g q = val`. -/
theorem sum_univ_eq_of_isNonnegBinProduct_of_sum_eq_one {M val : ℝ} {w g : ι → ℝ}
    (hw : ∀ q, IsBinary (w q)) (hsum : ∑ q, w q = 1)
    (hg : ∀ q, IsNonnegBinProduct M val (w q) (g q)) :
    ∑ q, g q = val :=
  sum_eq_of_isNonnegBinProduct_of_sum_eq_one (Q := Finset.univ)
    (fun q _ ↦ hw q) hsum (fun q _ ↦ hg q)

/-- `Fintype` specialization: if `w : ι → ℝ` is binary and `IsNonnegBinProduct M val (w q) (g q)`
holds for all `q`, then `∑ q, g q * r q = val * ∑ q, w q * r q`. -/
theorem sum_univ_mul_eq_of_isNonnegBinProduct {M val : ℝ} {w g : ι → ℝ}
    (hw : ∀ q, IsBinary (w q))
    (hg : ∀ q, IsNonnegBinProduct M val (w q) (g q)) (r : ι → ℝ) :
    ∑ q, g q * r q = val * ∑ q, w q * r q :=
  sum_mul_eq_of_isNonnegBinProduct (Q := Finset.univ)
    (fun q _ ↦ hw q) (fun q _ ↦ hg q) r

/-- `Fintype` specialization over a binary simplex with active index `w q₀ = 1`:
`∑ q, g q * r q = val * r q₀`. -/
theorem sum_univ_mul_eq_of_isNonnegBinProduct_of_sum_eq_one {M val : ℝ} {w g : ι → ℝ} {q₀ : ι}
    (hw : ∀ q, IsBinary (w q)) (hsum : ∑ q, w q = 1)
    (hg : ∀ q, IsNonnegBinProduct M val (w q) (g q)) (hw₀ : w q₀ = 1) (r : ι → ℝ) :
    ∑ q, g q * r q = val * r q₀ :=
  sum_mul_eq_of_isNonnegBinProduct_of_sum_eq_one (Q := Finset.univ)
    (fun q _ ↦ hw q) hsum (fun q _ ↦ hg q) (Finset.mem_univ q₀) hw₀ r

end FintypeSimplex

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete positive, negative, and convex-hull midpoint witnesses on `[L, U] = [1, 5]`:
`(3, 1, 3)` and `(3, 0, 0)` lie in `binProductGraph 1 5`, their midpoint `(3, 1 / 2, 3 / 2)` lies
in `convexHull ℝ (binProductGraph 1 5)`, while `(6, 0, 0)` fails `IsMcCormickBinProduct 1 5 6 0 0`
because `6 ∉ [1, 5]`. -/
private theorem mcCormick_and_convexHull_witnesses :
    ((3, 1, 3) : ℝ × ℝ × ℝ) ∈ binProductGraph 1 5 ∧
    ((3, 0, 0) : ℝ × ℝ × ℝ) ∈ binProductGraph 1 5 ∧
    ((3, 1 / 2, 3 / 2) : ℝ × ℝ × ℝ) ∈ convexHull ℝ (binProductGraph 1 5) ∧
    ¬ IsMcCormickBinProduct 1 5 6 0 0 := by
  simp only [mem_binProductGraph_iff, mem_convexHull_binProductGraph_iff, Set.mem_Icc,
    isBinary_iff, isMcCormickBinProduct_iff]
  norm_num

/-- Concrete `Fin 2` binary-simplex Glover witness with `M = 8`, `val = 5`, `w = ![1, 0]`,
`g = ![5, 0]`, and `r = ![3, 7]`. -/
private theorem binary_simplex_product_witness_fin2 :
    ∃ w g r : Fin 2 → ℝ,
      (∀ q, IsBinary (w q)) ∧
      ∑ q, w q = 1 ∧
      (∀ q, IsNonnegBinProduct 8 5 (w q) (g q)) ∧
      ∑ q, g q = 5 ∧
      ∑ q, g q * r q = 15 := by
  let w : Fin 2 → ℝ := ![1, 0]
  let g : Fin 2 → ℝ := ![5, 0]
  let r : Fin 2 → ℝ := ![3, 7]
  have hw : ∀ q, IsBinary (w q) := fun q ↦ by fin_cases q <;> simp [w, isBinary_iff]
  have hsum : ∑ q, w q = 1 := by simp [Fin.sum_univ_two, w]
  have hg : ∀ q, IsNonnegBinProduct 8 5 (w q) (g q) := fun q ↦ by
    fin_cases q <;> norm_num [w, g, isNonnegBinProduct_iff]
  refine ⟨w, g, r, hw, hsum, hg, sum_univ_eq_of_isNonnegBinProduct_of_sum_eq_one hw hsum hg, ?_⟩
  have hmul :=
    sum_univ_mul_eq_of_isNonnegBinProduct_of_sum_eq_one hw hsum hg (q₀ := 0) (by simp [w]) r
  norm_num [r] at hmul ⊢
  exact hmul

/-- Concrete `Fin 3` three-mode `SOS1` rate-aggregation witness with `M = 10`, `val = 6`,
`w = ![0, 1, 0]`, `g = ![0, 6, 0]`, and `r = ![2, 5 / 2, 4]`, having unique active mode `q* = 1`,
`∑ q, g q = 6`, and `∑ q, g q * r q = 15`. -/
private theorem binary_simplex_product_witness_fin3 :
    ∃ w g r : Fin 3 → ℝ,
      (∀ q, IsBinary (w q)) ∧
      ∑ q, w q = 1 ∧
      (∀ q, IsNonnegBinProduct 10 6 (w q) (g q)) ∧
      (∃! q, w q = 1) ∧
      ∑ q, g q = 6 ∧
      ∑ q, g q * r q = 15 := by
  let w : Fin 3 → ℝ := ![0, 1, 0]
  let g : Fin 3 → ℝ := ![0, 6, 0]
  let r : Fin 3 → ℝ := ![2, 5 / 2, 4]
  have hw : ∀ q, IsBinary (w q) := fun q ↦ by fin_cases q <;> simp [w, isBinary_iff]
  have hsum : ∑ q, w q = 1 := by simp [Fin.sum_univ_three, w]
  have hg : ∀ q, IsNonnegBinProduct 10 6 (w q) (g q) := fun q ↦ by
    fin_cases q <;> norm_num [w, g, isNonnegBinProduct_iff]
  refine ⟨w, g, r, hw, hsum, hg,
    existsUnique_eq_one_of_sum_binary_eq_one hw hsum,
    sum_univ_eq_of_isNonnegBinProduct_of_sum_eq_one hw hsum hg, ?_⟩
  have hmul :=
    sum_univ_mul_eq_of_isNonnegBinProduct_of_sum_eq_one hw hsum hg (q₀ := 1) (by simp [w]) r
  norm_num [r] at hmul ⊢
  exact hmul

end Witnesses

end PaperLib.Optimization
