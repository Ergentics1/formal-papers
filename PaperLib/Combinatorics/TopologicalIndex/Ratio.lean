/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.DegreeComplexity
public import PaperLib.Combinatorics.TopologicalIndex.Degree
public import PaperLib.Combinatorics.WeightedSpectrum.Weights
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Degree-Ratio Topological Indices and Semiregular Bipartite Graphs

Reusable (under standard Lean axioms) theory of symmetric degree-ratio weights, degree-ratio
topological indices ($GA$, $SDD$, $ISDD$), semiregular bipartite graphs, and classical
degree-ratio bounds on finite simple graphs `G : SimpleGraph V`:

1. **Symmetric degree-ratio weights**: `SimpleGraph.isddWeight` ($\phi_{ISDD}(x, y) =
   xy / (x^2 + y^2)$) and `SimpleGraph.sddWeight` ($\phi_{SDD}(x, y) = (x^2 + y^2) / (xy)$),
   complementing `SimpleGraph.gaWeight`, together with symmetry, diagonal evaluations, positivity,
   AM–GM bounds ($\phi_{ISDD} \le 1/2$, $2 \le \phi_{SDD}$), reciprocal identity,
   Cauchy–Schwarz comparison ($\phi_{GA}^2 \le 4\,\phi_{ISDD}$), and bivariate monotonicity on
   `[δ, Δ]`.
2. **Degree-ratio topological indices**: `SimpleGraph.geometricArithmeticIndex` ($GA$),
   `SimpleGraph.symmetricDivisionDegIndex` ($SDD$), and
   `SimpleGraph.inverseSymmetricDivisionDegIndex` ($ISDD$), with bridges to
   `SimpleGraph.degreeTopologicalIndex`, `⊥`/`⊤`/regular evaluations, `Iso` invariance, edge-count
   bounds ($GA \le |E|$, $2|E| \le SDD$, $ISDD \le |E|/2$, $4\,ISDD \le SDD$), equality
   characterizations (`∀ u v, G.Adj u v → G.degree u = G.degree v`), and connected regularity via
   walk induction (`SimpleGraph.isRegular_of_forall_adj_degree_eq`).
3. **Semiregular bipartite graphs**: `SimpleGraph.IsSemiregularBipartite` and
   `SimpleGraph.IsSemiregularBipartiteGraph`, with symmetry, `Iso` invariance, bipartiteness,
   regular-bipartite and `completeBipartiteGraph` constructions, edge degree-pair classification,
   and exact evaluations on `(r, s)`-semiregular bipartite graphs for $ISDD$, $SDD$, $GA$, $M_1$,
   $M_2$, and $F$.
4. **Classical literature bounds (Das 2010 & Ghorbani et al. 2021)**:
   `SimpleGraph.isddWeight_minDegree_maxDegree_le`,
   `SimpleGraph.isddWeight_minDegree_maxDegree_eq_iff`,
   `SimpleGraph.card_mul_isddWeight_minDegree_maxDegree_le_inverseSymmetricDivisionDegIndex`
   (with full connected rigidity characterization), and
   `SimpleGraph.ga_sq_div_four_mul_card_le_inverseSymmetricDivisionDegIndex`.
5. **Concrete `[Nontrivial]` witnesses**: exact evaluations on `⊥ : SimpleGraph (Fin 3)`,
   `⊤ : SimpleGraph (Fin 3)`, `pathGraph 3`, and `completeBipartiteGraph (Fin 2) (Fin 3)`.

## Main declarations

- `SimpleGraph.isddWeight`, `SimpleGraph.isddWeight_def`, `SimpleGraph.isddWeight_comm`,
  `SimpleGraph.isddWeight_self`, `SimpleGraph.isddWeight_nonneg`, `SimpleGraph.isddWeight_pos`,
  `SimpleGraph.isddWeight_le_half`, `SimpleGraph.isddWeight_eq_half_iff`.
- `SimpleGraph.sddWeight`, `SimpleGraph.sddWeight_def`, `SimpleGraph.sddWeight_comm`,
  `SimpleGraph.sddWeight_self`, `SimpleGraph.sddWeight_pos`, `SimpleGraph.two_le_sddWeight`,
  `SimpleGraph.sddWeight_mul_isddWeight`.
- `SimpleGraph.isRegular_of_forall_adj_degree_eq`.
- `SimpleGraph.geometricArithmeticIndex`, `SimpleGraph.symmetricDivisionDegIndex`,
  `SimpleGraph.inverseSymmetricDivisionDegIndex`,
  `SimpleGraph.geometricArithmeticIndex_eq_degreeTopologicalIndex`,
  `SimpleGraph.geometricArithmeticIndex_le_card_edgeFinset`,
  `SimpleGraph.geometricArithmeticIndex_eq_card_edgeFinset_iff`,
  `SimpleGraph.two_mul_card_edgeFinset_le_symmetricDivisionDegIndex`,
  `SimpleGraph.inverseSymmetricDivisionDegIndex_le_half_card_edgeFinset`,
  `SimpleGraph.inverseSymmetricDivisionDegIndex_eq_half_card_edgeFinset_iff`.
- `SimpleGraph.IsSemiregularBipartite`, `SimpleGraph.IsSemiregularBipartiteGraph`,
  `SimpleGraph.isSemiregularBipartite_comm`, `SimpleGraph.Iso.isSemiregularBipartite_iff`,
  `SimpleGraph.Iso.isSemiregularBipartiteGraph_iff`,
  `SimpleGraph.IsSemiregularBipartite.isBipartite`,
  `SimpleGraph.IsRegularOfDegree.isSemiregularBipartite_of_isBipartite`,
  `SimpleGraph.completeBipartiteGraph_isSemiregularBipartite`,
  `SimpleGraph.IsSemiregularBipartite.edge_degree_pair`,
  `SimpleGraph.IsSemiregularBipartite.inverseSymmetricDivisionDegIndex_eq`,
  `SimpleGraph.IsSemiregularBipartite.symmetricDivisionDegIndex_eq`,
  `SimpleGraph.IsSemiregularBipartite.geometricArithmeticIndex_eq`,
  `SimpleGraph.IsSemiregularBipartite.firstZagrebIndex_eq`,
  `SimpleGraph.IsSemiregularBipartite.secondZagrebIndex_eq`,
  `SimpleGraph.IsSemiregularBipartite.forgottenIndex_eq`.
- `SimpleGraph.isddWeight_minDegree_maxDegree_le`,
  `SimpleGraph.isddWeight_minDegree_maxDegree_eq_iff`,
  `SimpleGraph.card_mul_isddWeight_minDegree_maxDegree_le_inverseSymmetricDivisionDegIndex`,
  `SimpleGraph.ga_sq_div_four_mul_card_le_inverseSymmetricDivisionDegIndex`.
- `SimpleGraph.indices_ratio_bot_fin_three`, `SimpleGraph.geometricArithmeticIndex_top_fin_three`,
  `SimpleGraph.symmetricDivisionDegIndex_top_fin_three`,
  `SimpleGraph.inverseSymmetricDivisionDegIndex_top_fin_three`,
  `SimpleGraph.isSemiregularBipartite_pathGraph_three`,
  `SimpleGraph.inverseSymmetricDivisionDegIndex_pathGraph_three`,
  `SimpleGraph.isSemiregularBipartite_completeBipartiteGraph_two_three`,
  `SimpleGraph.inverseSymmetricDivisionDegIndex_completeBipartiteGraph_two_three`.
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Symmetric Degree-Ratio Weights (`isddWeight`, `sddWeight`) -/

section RatioWeights

/-- The inverse symmetric division deg ($ISDD$) degree weight
$\phi_{ISDD}(x, y) = \frac{xy}{x^2 + y^2}$. -/
noncomputable def isddWeight (x y : ℝ) : ℝ := x * y / (x ^ 2 + y ^ 2)

/-- Definitional expansion of `SimpleGraph.isddWeight`. -/
theorem isddWeight_def (x y : ℝ) : isddWeight x y = x * y / (x ^ 2 + y ^ 2) := rfl

/-- Symmetry of `SimpleGraph.isddWeight`. -/
theorem isddWeight_comm (x y : ℝ) : isddWeight x y = isddWeight y x := by
  rw [isddWeight_def, isddWeight_def, mul_comm, add_comm]

@[simp]
theorem isddWeight_zero_left (y : ℝ) : isddWeight 0 y = 0 := by
  simp [isddWeight_def]

@[simp]
theorem isddWeight_zero_right (x : ℝ) : isddWeight x 0 = 0 := by
  simp [isddWeight_def]

/-- Diagonal evaluation of `SimpleGraph.isddWeight` for `d ≠ 0`: $\phi_{ISDD}(d, d) = 1 / 2$. -/
@[simp]
theorem isddWeight_self {d : ℝ} (hd : d ≠ 0) : isddWeight d d = 1 / 2 := by
  rw [isddWeight_def, show d ^ 2 + d ^ 2 = 2 * (d * d) by ring]
  have hd2 : d * d ≠ 0 := mul_ne_zero hd hd
  field_simp [hd2]

/-- Nonnegativity of `SimpleGraph.isddWeight` on nonnegative reals. -/
theorem isddWeight_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ isddWeight x y := by
  rw [isddWeight_def]
  positivity

/-- Strict positivity of `SimpleGraph.isddWeight` on positive reals. -/
theorem isddWeight_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < isddWeight x y := by
  rw [isddWeight_def]
  positivity

/-- Unconditional AM–GM upper bound $\phi_{ISDD}(x, y) \le 1 / 2$ for all `x, y : ℝ`. -/
theorem isddWeight_le_half (x y : ℝ) : isddWeight x y ≤ 1 / 2 := by
  rw [isddWeight_def]
  by_cases h0 : x ^ 2 + y ^ 2 = 0
  · rw [h0, div_zero]; norm_num
  · have hpos : 0 < x ^ 2 + y ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    rw [div_le_div_iff₀ hpos zero_lt_two]
    nlinarith [sq_nonneg (x - y)]

/-- Equality $\phi_{ISDD}(x, y) = 1 / 2$ holds on positive reals if and only if $x = y$. -/
theorem isddWeight_eq_half_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    isddWeight x y = 1 / 2 ↔ x = y := by
  rw [isddWeight_def]
  have hpos : 0 < x ^ 2 + y ^ 2 := by positivity
  rw [div_eq_div_iff hpos.ne' two_ne_zero]
  constructor
  · intro h
    have hsq : (x - y) ^ 2 = 0 := by nlinarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · rintro rfl; ring

/-- The symmetric division deg ($SDD$) degree weight
$\phi_{SDD}(x, y) = \frac{x^2 + y^2}{xy} = \frac{x}{y} + \frac{y}{x}$. -/
noncomputable def sddWeight (x y : ℝ) : ℝ := (x ^ 2 + y ^ 2) / (x * y)

/-- Definitional expansion of `SimpleGraph.sddWeight`. -/
theorem sddWeight_def (x y : ℝ) : sddWeight x y = (x ^ 2 + y ^ 2) / (x * y) := rfl

/-- Symmetry of `SimpleGraph.sddWeight`. -/
theorem sddWeight_comm (x y : ℝ) : sddWeight x y = sddWeight y x := by
  rw [sddWeight_def, sddWeight_def, add_comm, mul_comm]

@[simp]
theorem sddWeight_zero_left (y : ℝ) : sddWeight 0 y = 0 := by
  simp [sddWeight_def]

@[simp]
theorem sddWeight_zero_right (x : ℝ) : sddWeight x 0 = 0 := by
  simp [sddWeight_def]

/-- Diagonal evaluation of `SimpleGraph.sddWeight` for `d ≠ 0`: $\phi_{SDD}(d, d) = 2$. -/
@[simp]
theorem sddWeight_self {d : ℝ} (hd : d ≠ 0) : sddWeight d d = 2 := by
  rw [sddWeight_def, show d ^ 2 + d ^ 2 = 2 * (d * d) by ring]
  exact mul_div_cancel_right₀ 2 (mul_ne_zero hd hd)

/-- Nonnegativity of `SimpleGraph.sddWeight` on nonnegative reals. -/
theorem sddWeight_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ sddWeight x y := by
  rw [sddWeight_def]
  positivity

/-- Strict positivity of `SimpleGraph.sddWeight` on positive reals. -/
theorem sddWeight_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < sddWeight x y := by
  rw [sddWeight_def]
  positivity

/-- AM–GM lower bound $\phi_{SDD}(x, y) \ge 2$ on positive reals. -/
theorem two_le_sddWeight {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 2 ≤ sddWeight x y := by
  rw [sddWeight_def, le_div_iff₀ (mul_pos hx hy)]
  nlinarith [sq_nonneg (x - y)]

/-- Equality $\phi_{SDD}(x, y) = 2$ holds on positive reals if and only if $x = y$. -/
theorem sddWeight_eq_two_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    sddWeight x y = 2 ↔ x = y := by
  rw [sddWeight_def, div_eq_iff (mul_pos hx hy).ne']
  constructor
  · intro h
    have hsq : (x - y) ^ 2 = 0 := by nlinarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · rintro rfl; ring

/-- On nonzero reals, `sddWeight` and `isddWeight` are multiplicative inverses. -/
theorem sddWeight_mul_isddWeight {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    sddWeight x y * isddWeight x y = 1 := by
  rw [sddWeight_def, isddWeight_def]
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  have hsq : x ^ 2 + y ^ 2 ≠ 0 := by positivity
  field_simp [hxy, hsq]

/-- On nonzero reals, $\phi_{SDD}(x, y) = x / y + y / x$. -/
theorem sddWeight_eq_div_add_div {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    sddWeight x y = x / y + y / x := by
  rw [sddWeight_def]
  field_simp [hx, hy]

/-- Unconditional reciprocal relation $\phi_{ISDD}(x, y) = \phi_{SDD}(x, y)^{-1}$. -/
theorem isddWeight_eq_inv_sddWeight (x y : ℝ) : isddWeight x y = (sddWeight x y)⁻¹ := by
  rw [isddWeight_def, sddWeight_def, inv_div]

/-- Pointwise comparison $4\,\phi_{ISDD}(x, y) \le \phi_{SDD}(x, y)$ on positive reals. -/
theorem four_mul_isddWeight_le_sddWeight {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    4 * isddWeight x y ≤ sddWeight x y := by
  linarith [isddWeight_le_half x y, two_le_sddWeight hx hy]

/-- Pointwise comparison $\phi_{GA}(x, y)^2 \le 4\,\phi_{ISDD}(x, y)$ on positive reals. -/
theorem sq_gaWeight_le_four_mul_isddWeight {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    gaWeight x y ^ 2 ≤ 4 * isddWeight x y := by
  rw [gaWeight_def, isddWeight_def, div_pow, mul_pow,
    Real.sq_sqrt (mul_pos hx hy).le, mul_div_assoc']
  have hden1 : 0 < x ^ 2 + y ^ 2 := by positivity
  have hden2 : 0 < (x + y) ^ 2 := by positivity
  rw [div_le_div_iff₀ hden2 hden1]
  have hnum : 0 ≤ 4 * (x * y) := by positivity
  nlinarith [mul_nonneg hnum (show 0 ≤ 2 * (x * y) by positivity)]

/-- Bivariate monotonicity of `isddWeight` on ordered quadruples `0 < m ≤ b ≤ a ≤ M`. -/
theorem isddWeight_le_isddWeight_of_le {m b a M : ℝ} (hm : 0 < m) (hmb : m ≤ b) (hba : b ≤ a)
    (haM : a ≤ M) : isddWeight M m ≤ isddWeight a b := by
  rw [isddWeight_def, isddWeight_def]
  have ha : 0 < a := hm.trans_le (hmb.trans hba)
  have hb : 0 < b := hm.trans_le hmb
  have hden1 : 0 < M ^ 2 + m ^ 2 := by positivity
  have hden2 : 0 < a ^ 2 + b ^ 2 := by positivity
  rw [div_le_div_iff₀ hden1 hden2]
  have hf1 : 0 ≤ a * M - b * m := by nlinarith
  have hf2 : 0 ≤ b * M - a * m := by nlinarith
  have hid : a * b * (M ^ 2 + m ^ 2) - M * m * (a ^ 2 + b ^ 2) =
      (a * M - b * m) * (b * M - a * m) := by ring
  linarith [mul_nonneg hf1 hf2]

/-- Equality characterization in `isddWeight_le_isddWeight_of_le`: for `0 < m ≤ b ≤ a ≤ M`,
$\phi_{ISDD}(M, m) = \phi_{ISDD}(a, b)$ if and only if `a = M ∧ b = m`. -/
theorem isddWeight_eq_isddWeight_iff_of_le {m b a M : ℝ} (hm : 0 < m) (hmb : m ≤ b)
    (hba : b ≤ a) (haM : a ≤ M) : isddWeight M m = isddWeight a b ↔ a = M ∧ b = m := by
  refine ⟨fun heq ↦ ?_, fun ⟨ha, hb⟩ ↦ by rw [ha, hb]⟩
  rw [isddWeight_def, isddWeight_def] at heq
  have ha : 0 < a := hm.trans_le (hmb.trans hba)
  have hb : 0 < b := hm.trans_le hmb
  have hM : 0 < M := ha.trans_le haM
  have hden1 : 0 < M ^ 2 + m ^ 2 := by positivity
  have hden2 : 0 < a ^ 2 + b ^ 2 := by positivity
  rw [div_eq_div_iff hden1.ne' hden2.ne'] at heq
  have hprod : (a * M - b * m) * (b * M - a * m) = 0 := by
    have hid : a * b * (M ^ 2 + m ^ 2) - M * m * (a ^ 2 + b ^ 2) =
        (a * M - b * m) * (b * M - a * m) := by ring
    linarith
  rcases mul_eq_zero.mp hprod with h1 | h2
  · have hdecom : a * (M - m) + (a - b) * m = 0 := by linarith
    have hterm1 : 0 ≤ a * (M - m) := mul_nonneg ha.le (by linarith)
    have hterm2 : 0 ≤ (a - b) * m := mul_nonneg (by linarith) hm.le
    have ht1 : a * (M - m) = 0 := by linarith
    have ht2 : (a - b) * m = 0 := by linarith
    have hMm : M = m := by linarith [(mul_eq_zero.mp ht1).resolve_left ha.ne']
    have hab : a = b := by linarith [(mul_eq_zero.mp ht2).resolve_right hm.ne']
    exact ⟨by linarith, by linarith⟩
  · have hdecom : (b - m) * M + m * (M - a) = 0 := by linarith
    have hterm1 : 0 ≤ (b - m) * M := mul_nonneg (by linarith) hM.le
    have hterm2 : 0 ≤ m * (M - a) := mul_nonneg hm.le (by linarith)
    have ht1 : (b - m) * M = 0 := by linarith
    have ht2 : m * (M - a) = 0 := by linarith
    have hbm : b = m := by linarith [(mul_eq_zero.mp ht1).resolve_right hM.ne']
    have haM' : a = M := by linarith [(mul_eq_zero.mp ht2).resolve_left hm.ne']
    exact ⟨haM', hbm⟩

end RatioWeights

/-! ### 2. Degree-Ratio Topological Indices ($GA, SDD, ISDD$) -/

section ConnectedRegularity

/-- A connected locally finite simple graph whose vertex degrees are invariant along edges is
regular (via walk induction from `Preconnected`). -/
theorem isRegular_of_forall_adj_degree_eq {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hc : G.Connected) (hadj : ∀ u v, G.Adj u v → G.degree u = G.degree v) : G.IsRegular := by
  have hwalk : ∀ u v, ∀ w : G.Walk u v, G.degree u = G.degree v := fun u v w ↦ by
    induction w with
    | nil => rfl
    | cons h _ ih => exact (hadj _ _ h).trans ih
  obtain ⟨v₀⟩ := hc.nonempty
  refine ⟨G.degree v₀, fun v ↦ ?_⟩
  obtain ⟨w⟩ := hc v v₀
  exact hwalk v v₀ w

end ConnectedRegularity

section DegreeRatioHelpers

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma adj_degree_pos {u v : V} (h : G.Adj u v) :
    (0 : ℝ) < (G.degree u : ℝ) ∧ (0 : ℝ) < (G.degree v : ℝ) := by
  have hu : 0 < G.degree u := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr h⟩
  have hv : 0 < G.degree v := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr h.symm⟩
  exact ⟨Nat.cast_pos.mpr hu, Nat.cast_pos.mpr hv⟩

private lemma edgeDegreeSum_eq_card_mul_iff_of_le {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x)
    {c : ℝ} (hle : ∀ u v, G.Adj u v → w (G.degree u) (G.degree v) ≤ c)
    (heq_iff : ∀ u v, G.Adj u v → (w (G.degree u) (G.degree v) = c ↔ G.degree u = G.degree v)) :
    G.edgeDegreeSum w hw = (#G.edgeFinset : ℝ) * c ↔
      ∀ u v, G.Adj u v → G.degree u = G.degree v := by
  rw [edgeDegreeSum_def, edgeWeightSum_def, ← G.edgeDegreeSum_const c,
    edgeDegreeSum_def, edgeWeightSum_def]
  rw [Finset.sum_eq_sum_iff_of_le fun e he ↦ by
    induction e using Sym2.ind with | _ u v => exact hle u v (G.mem_edgeFinset.mp he)]
  constructor
  · intro h u v huv
    exact (heq_iff u v huv).mp (h s(u, v) (G.mem_edgeFinset.mpr huv))
  · intro h e he
    induction e using Sym2.ind with | _ u v =>
      exact (heq_iff u v (G.mem_edgeFinset.mp he)).mpr (h u v (G.mem_edgeFinset.mp he))

private lemma card_mul_eq_edgeDegreeSum_iff_of_le {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x)
    {c : ℝ} (hle : ∀ u v, G.Adj u v → c ≤ w (G.degree u) (G.degree v))
    (heq_iff : ∀ u v, G.Adj u v → (w (G.degree u) (G.degree v) = c ↔ G.degree u = G.degree v)) :
    G.edgeDegreeSum w hw = (#G.edgeFinset : ℝ) * c ↔
      ∀ u v, G.Adj u v → G.degree u = G.degree v := by
  rw [eq_comm, edgeDegreeSum_def, edgeWeightSum_def, ← G.edgeDegreeSum_const c,
    edgeDegreeSum_def, edgeWeightSum_def]
  rw [Finset.sum_eq_sum_iff_of_le fun e he ↦ by
    induction e using Sym2.ind with | _ u v => exact hle u v (G.mem_edgeFinset.mp he)]
  constructor
  · intro h u v huv
    exact (heq_iff u v huv).mp (h s(u, v) (G.mem_edgeFinset.mpr huv)).symm
  · intro h e he
    induction e using Sym2.ind with | _ u v =>
      exact ((heq_iff u v (G.mem_edgeFinset.mp he)).mpr (h u v (G.mem_edgeFinset.mp he))).symm

private lemma isRegularOfDegree_edgeDegreeSum_eq_of_pos {d : ℕ} (h : G.IsRegularOfDegree d)
    {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x) {c : ℝ}
    (hc : 0 < d → w d d = c) : G.edgeDegreeSum w hw = (#G.edgeFinset : ℝ) * c := by
  rw [h.edgeDegreeSum_eq w hw]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hbot : G = ⊥ := G.eq_bot_iff_forall_not_adj.mpr fun u v huv ↦ by
      have := (G.adj_degree_pos huv).1
      rw [h u, Nat.cast_zero] at this
      exact lt_irrefl 0 this
    subst hbot
    simp
  · rw [hc hd]

end DegreeRatioHelpers

section RatioIndexDefs
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The **geometric-arithmetic index**
$GA(G) = \sum_{uv \in E(G)} \frac{2\sqrt{d_u d_v}}{d_u + d_v}$. -/
noncomputable def geometricArithmeticIndex : ℝ :=
  G.edgeDegreeSum (fun x y ↦ gaWeight (x : ℝ) (y : ℝ)) (fun _ _ ↦ gaWeight_comm _ _)

/-- Definitional expansion of `SimpleGraph.geometricArithmeticIndex`. -/
theorem geometricArithmeticIndex_def : G.geometricArithmeticIndex =
    G.edgeDegreeSum (fun x y ↦ gaWeight (x : ℝ) (y : ℝ)) (fun _ _ ↦ gaWeight_comm _ _) := rfl

/-- The **symmetric division deg index**
$SDD(G) = \sum_{uv \in E(G)} \frac{d_u^2 + d_v^2}{d_u d_v}$. -/
noncomputable def symmetricDivisionDegIndex : ℝ :=
  G.edgeDegreeSum (fun x y ↦ sddWeight (x : ℝ) (y : ℝ)) (fun _ _ ↦ sddWeight_comm _ _)

/-- Definitional expansion of `SimpleGraph.symmetricDivisionDegIndex`. -/
theorem symmetricDivisionDegIndex_def : G.symmetricDivisionDegIndex =
    G.edgeDegreeSum (fun x y ↦ sddWeight (x : ℝ) (y : ℝ)) (fun _ _ ↦ sddWeight_comm _ _) := rfl

/-- The **inverse symmetric division deg index**
$ISDD(G) = \sum_{uv \in E(G)} \frac{d_u d_v}{d_u^2 + d_v^2}$. -/
noncomputable def inverseSymmetricDivisionDegIndex : ℝ :=
  G.edgeDegreeSum (fun x y ↦ isddWeight (x : ℝ) (y : ℝ)) (fun _ _ ↦ isddWeight_comm _ _)

/-- Definitional expansion of `SimpleGraph.inverseSymmetricDivisionDegIndex`. -/
theorem inverseSymmetricDivisionDegIndex_def : G.inverseSymmetricDivisionDegIndex =
    G.edgeDegreeSum (fun x y ↦ isddWeight (x : ℝ) (y : ℝ))
      (fun _ _ ↦ isddWeight_comm _ _) := rfl

/-- Bridge between `SimpleGraph.geometricArithmeticIndex` and
`SimpleGraph.degreeTopologicalIndex`. -/
theorem geometricArithmeticIndex_eq_degreeTopologicalIndex :
    G.geometricArithmeticIndex = G.degreeTopologicalIndex gaWeight := by
  rw [geometricArithmeticIndex_def,
    G.degreeTopologicalIndex_eq_edgeDegreeSum gaWeight gaWeight_comm]

/-- Bridge between `SimpleGraph.symmetricDivisionDegIndex` and
`SimpleGraph.degreeTopologicalIndex`. -/
theorem symmetricDivisionDegIndex_eq_degreeTopologicalIndex :
    G.symmetricDivisionDegIndex = G.degreeTopologicalIndex sddWeight := by
  rw [symmetricDivisionDegIndex_def,
    G.degreeTopologicalIndex_eq_edgeDegreeSum sddWeight sddWeight_comm]

/-- Bridge between `SimpleGraph.inverseSymmetricDivisionDegIndex` and
`SimpleGraph.degreeTopologicalIndex`. -/
theorem inverseSymmetricDivisionDegIndex_eq_degreeTopologicalIndex :
    G.inverseSymmetricDivisionDegIndex = G.degreeTopologicalIndex isddWeight := by
  rw [inverseSymmetricDivisionDegIndex_def,
    G.degreeTopologicalIndex_eq_edgeDegreeSum isddWeight isddWeight_comm]

@[simp, grind =]
theorem geometricArithmeticIndex_bot : (⊥ : SimpleGraph V).geometricArithmeticIndex = 0 :=
  edgeDegreeSum_bot _ _

@[simp, grind =]
theorem symmetricDivisionDegIndex_bot : (⊥ : SimpleGraph V).symmetricDivisionDegIndex = 0 :=
  edgeDegreeSum_bot _ _

@[simp, grind =]
theorem inverseSymmetricDivisionDegIndex_bot :
    (⊥ : SimpleGraph V).inverseSymmetricDivisionDegIndex = 0 :=
  edgeDegreeSum_bot _ _

/-- Nonnegativity of `SimpleGraph.geometricArithmeticIndex`. -/
theorem geometricArithmeticIndex_nonneg : 0 ≤ G.geometricArithmeticIndex :=
  G.edgeDegreeSum_nonneg _ fun _ _ h ↦
    let ⟨hu, hv⟩ := G.adj_degree_pos h; (gaWeight_pos hu hv).le

/-- Strict positivity of `SimpleGraph.geometricArithmeticIndex` on graphs with at least one edge.
-/
theorem geometricArithmeticIndex_pos (hne : G.edgeFinset.Nonempty) :
    0 < G.geometricArithmeticIndex :=
  G.edgeDegreeSum_pos _ hne fun _ _ h ↦
    let ⟨hu, hv⟩ := G.adj_degree_pos h; gaWeight_pos hu hv

/-- Nonnegativity of `SimpleGraph.symmetricDivisionDegIndex`. -/
theorem symmetricDivisionDegIndex_nonneg : 0 ≤ G.symmetricDivisionDegIndex :=
  G.edgeDegreeSum_nonneg _ fun _ _ h ↦
    let ⟨hu, hv⟩ := G.adj_degree_pos h; (sddWeight_pos hu hv).le

/-- Strict positivity of `SimpleGraph.symmetricDivisionDegIndex` on graphs with at least one
edge. -/
theorem symmetricDivisionDegIndex_pos (hne : G.edgeFinset.Nonempty) :
    0 < G.symmetricDivisionDegIndex :=
  G.edgeDegreeSum_pos _ hne fun _ _ h ↦
    let ⟨hu, hv⟩ := G.adj_degree_pos h; sddWeight_pos hu hv

/-- Nonnegativity of `SimpleGraph.inverseSymmetricDivisionDegIndex`. -/
theorem inverseSymmetricDivisionDegIndex_nonneg : 0 ≤ G.inverseSymmetricDivisionDegIndex :=
  G.edgeDegreeSum_nonneg _ fun _ _ h ↦
    let ⟨hu, hv⟩ := G.adj_degree_pos h; (isddWeight_pos hu hv).le

/-- Strict positivity of `SimpleGraph.inverseSymmetricDivisionDegIndex` on graphs with at least
one edge. -/
theorem inverseSymmetricDivisionDegIndex_pos (hne : G.edgeFinset.Nonempty) :
    0 < G.inverseSymmetricDivisionDegIndex :=
  G.edgeDegreeSum_pos _ hne fun _ _ h ↦
    let ⟨hu, hv⟩ := G.adj_degree_pos h; isddWeight_pos hu hv

/-- Edge-count upper bound $GA(G) \le |E(G)|$. -/
theorem geometricArithmeticIndex_le_card_edgeFinset :
    G.geometricArithmeticIndex ≤ (#G.edgeFinset : ℝ) := by
  rw [geometricArithmeticIndex_def]
  simpa only [mul_one] using G.edgeDegreeSum_le_card_mul _ (c := 1) fun _ _ h ↦
    let ⟨hu, hv⟩ := G.adj_degree_pos h; gaWeight_le_one hu hv

/-- Equality $GA(G) = |E(G)|$ holds if and only if every edge joins vertices of equal degree. -/
theorem geometricArithmeticIndex_eq_card_edgeFinset_iff :
    G.geometricArithmeticIndex = (#G.edgeFinset : ℝ) ↔
      ∀ u v, G.Adj u v → G.degree u = G.degree v := by
  rw [← mul_one (#G.edgeFinset : ℝ), geometricArithmeticIndex_def]
  exact G.edgeDegreeSum_eq_card_mul_iff_of_le _ (c := 1)
    (fun _ _ h ↦ let ⟨hu, hv⟩ := G.adj_degree_pos h; gaWeight_le_one hu hv)
    fun u v h ↦ let ⟨hu, hv⟩ := G.adj_degree_pos h
      (gaWeight_eq_one_iff hu hv).trans Nat.cast_inj

/-- Edge-count lower bound $2|E(G)| \le SDD(G)$. -/
theorem two_mul_card_edgeFinset_le_symmetricDivisionDegIndex :
    2 * (#G.edgeFinset : ℝ) ≤ G.symmetricDivisionDegIndex := by
  rw [mul_comm]
  exact G.card_mul_le_edgeDegreeSum _ (c := 2) fun _ _ h ↦
    let ⟨hu, hv⟩ := G.adj_degree_pos h; two_le_sddWeight hu hv

/-- Equality $SDD(G) = 2|E(G)|$ holds if and only if every edge joins vertices of equal degree. -/
theorem symmetricDivisionDegIndex_eq_two_mul_card_edgeFinset_iff :
    G.symmetricDivisionDegIndex = 2 * (#G.edgeFinset : ℝ) ↔
      ∀ u v, G.Adj u v → G.degree u = G.degree v := by
  rw [mul_comm 2 (#G.edgeFinset : ℝ), symmetricDivisionDegIndex_def]
  exact G.card_mul_eq_edgeDegreeSum_iff_of_le _ (c := 2)
    (fun _ _ h ↦ let ⟨hu, hv⟩ := G.adj_degree_pos h; two_le_sddWeight hu hv)
    fun u v h ↦ let ⟨hu, hv⟩ := G.adj_degree_pos h
      (sddWeight_eq_two_iff hu hv).trans Nat.cast_inj

/-- Edge-count upper bound $ISDD(G) \le |E(G)| / 2$. -/
theorem inverseSymmetricDivisionDegIndex_le_half_card_edgeFinset :
    G.inverseSymmetricDivisionDegIndex ≤ (#G.edgeFinset : ℝ) / 2 := by
  rw [inverseSymmetricDivisionDegIndex_def]
  simpa only [mul_one_div] using
    G.edgeDegreeSum_le_card_mul _ (c := 1 / 2) fun u v _ ↦ isddWeight_le_half _ _

/-- Equality $ISDD(G) = |E(G)| / 2$ holds if and only if every edge joins vertices of equal
degree. -/
theorem inverseSymmetricDivisionDegIndex_eq_half_card_edgeFinset_iff :
    G.inverseSymmetricDivisionDegIndex = (#G.edgeFinset : ℝ) / 2 ↔
      ∀ u v, G.Adj u v → G.degree u = G.degree v := by
  rw [← mul_one_div (#G.edgeFinset : ℝ), inverseSymmetricDivisionDegIndex_def]
  exact G.edgeDegreeSum_eq_card_mul_iff_of_le _ (c := 1 / 2)
    (fun _ _ _ ↦ isddWeight_le_half _ _)
    fun u v h ↦ let ⟨hu, hv⟩ := G.adj_degree_pos h
      (isddWeight_eq_half_iff hu hv).trans Nat.cast_inj

/-- Global index comparison $4\,ISDD(G) \le SDD(G)$. -/
theorem four_mul_inverseSymmetricDivisionDegIndex_le_symmetricDivisionDegIndex :
    4 * G.inverseSymmetricDivisionDegIndex ≤ G.symmetricDivisionDegIndex := by
  rw [inverseSymmetricDivisionDegIndex_def, symmetricDivisionDegIndex_def,
    ← G.edgeDegreeSum_mul_left 4]
  exact G.edgeDegreeSum_le_edgeDegreeSum _ _ fun _ _ h ↦
    let ⟨hu, hv⟩ := G.adj_degree_pos h; four_mul_isddWeight_le_sddWeight hu hv

end RatioIndexDefs

section RatioIndexSpecial
variable {V W : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- On a connected finite simple graph, $GA(G) = |E(G)|$ if and only if `G` is regular. -/
theorem Connected.geometricArithmeticIndex_eq_card_edgeFinset_iff (hc : G.Connected) :
    G.geometricArithmeticIndex = (#G.edgeFinset : ℝ) ↔ G.IsRegular := by
  rw [G.geometricArithmeticIndex_eq_card_edgeFinset_iff]
  exact ⟨fun h ↦ isRegular_of_forall_adj_degree_eq hc h, fun ⟨d, hd⟩ u v _ ↦ by rw [hd u, hd v]⟩

/-- On a connected finite simple graph, $SDD(G) = 2|E(G)|$ if and only if `G` is regular. -/
theorem Connected.symmetricDivisionDegIndex_eq_two_mul_card_edgeFinset_iff (hc : G.Connected) :
    G.symmetricDivisionDegIndex = 2 * (#G.edgeFinset : ℝ) ↔ G.IsRegular := by
  rw [G.symmetricDivisionDegIndex_eq_two_mul_card_edgeFinset_iff]
  exact ⟨fun h ↦ isRegular_of_forall_adj_degree_eq hc h, fun ⟨d, hd⟩ u v _ ↦ by rw [hd u, hd v]⟩

/-- On a connected finite simple graph, $ISDD(G) = |E(G)| / 2$ if and only if `G` is regular. -/
theorem Connected.inverseSymmetricDivisionDegIndex_eq_half_card_edgeFinset_iff (hc : G.Connected) :
    G.inverseSymmetricDivisionDegIndex = (#G.edgeFinset : ℝ) / 2 ↔ G.IsRegular := by
  rw [G.inverseSymmetricDivisionDegIndex_eq_half_card_edgeFinset_iff]
  exact ⟨fun h ↦ isRegular_of_forall_adj_degree_eq hc h, fun ⟨d, hd⟩ u v _ ↦ by rw [hd u, hd v]⟩

/-- On any `d`-regular finite simple graph, $GA(G) = |E(G)|$. -/
theorem IsRegularOfDegree.geometricArithmeticIndex_eq {d : ℕ} (h : G.IsRegularOfDegree d) :
    G.geometricArithmeticIndex = (#G.edgeFinset : ℝ) := by
  rw [geometricArithmeticIndex_def]
  simpa only [mul_one] using G.isRegularOfDegree_edgeDegreeSum_eq_of_pos h _ (c := 1) fun hd ↦
    gaWeight_self (Nat.cast_pos.mpr hd)

/-- On any regular finite simple graph, $GA(G) = |E(G)|$. -/
theorem IsRegular.geometricArithmeticIndex_eq (h : G.IsRegular) :
    G.geometricArithmeticIndex = (#G.edgeFinset : ℝ) :=
  let ⟨_, hd⟩ := h; hd.geometricArithmeticIndex_eq

/-- On any `d`-regular finite simple graph, $SDD(G) = 2|E(G)|$. -/
theorem IsRegularOfDegree.symmetricDivisionDegIndex_eq {d : ℕ} (h : G.IsRegularOfDegree d) :
    G.symmetricDivisionDegIndex = 2 * (#G.edgeFinset : ℝ) := by
  rw [symmetricDivisionDegIndex_def, mul_comm]
  exact G.isRegularOfDegree_edgeDegreeSum_eq_of_pos h _ (c := 2) fun hd ↦
    sddWeight_self (Nat.cast_ne_zero.mpr hd.ne')

/-- On any regular finite simple graph, $SDD(G) = 2|E(G)|$. -/
theorem IsRegular.symmetricDivisionDegIndex_eq (h : G.IsRegular) :
    G.symmetricDivisionDegIndex = 2 * (#G.edgeFinset : ℝ) :=
  let ⟨_, hd⟩ := h; hd.symmetricDivisionDegIndex_eq

/-- On any `d`-regular finite simple graph, $ISDD(G) = |E(G)| / 2$. -/
theorem IsRegularOfDegree.inverseSymmetricDivisionDegIndex_eq {d : ℕ} (h : G.IsRegularOfDegree d) :
    G.inverseSymmetricDivisionDegIndex = (#G.edgeFinset : ℝ) / 2 := by
  rw [inverseSymmetricDivisionDegIndex_def]
  simpa only [mul_one_div] using G.isRegularOfDegree_edgeDegreeSum_eq_of_pos h _ (c := 1 / 2)
    fun hd ↦ isddWeight_self (Nat.cast_ne_zero.mpr hd.ne')

/-- On any regular finite simple graph, $ISDD(G) = |E(G)| / 2$. -/
theorem IsRegular.inverseSymmetricDivisionDegIndex_eq (h : G.IsRegular) :
    G.inverseSymmetricDivisionDegIndex = (#G.edgeFinset : ℝ) / 2 :=
  let ⟨_, hd⟩ := h; hd.inverseSymmetricDivisionDegIndex_eq

/-- Exact evaluation on complete graphs: $GA(K_n) = \binom{n}{2}$. -/
theorem geometricArithmeticIndex_top [DecidableEq V] :
    (⊤ : SimpleGraph V).geometricArithmeticIndex = (((Fintype.card V).choose 2 : ℕ) : ℝ) := by
  rw [IsRegularOfDegree.top.geometricArithmeticIndex_eq, card_edgeFinset_top_eq_card_choose_two]

/-- Exact evaluation on complete graphs: $SDD(K_n) = 2\binom{n}{2}$. -/
theorem symmetricDivisionDegIndex_top [DecidableEq V] :
    (⊤ : SimpleGraph V).symmetricDivisionDegIndex =
      2 * (((Fintype.card V).choose 2 : ℕ) : ℝ) := by
  rw [IsRegularOfDegree.top.symmetricDivisionDegIndex_eq, card_edgeFinset_top_eq_card_choose_two]

/-- Exact evaluation on complete graphs: $ISDD(K_n) = \binom{n}{2} / 2$. -/
theorem inverseSymmetricDivisionDegIndex_top [DecidableEq V] :
    (⊤ : SimpleGraph V).inverseSymmetricDivisionDegIndex =
      (((Fintype.card V).choose 2 : ℕ) : ℝ) / 2 := by
  rw [IsRegularOfDegree.top.inverseSymmetricDivisionDegIndex_eq,
    card_edgeFinset_top_eq_card_choose_two]

/-- Graph isomorphisms preserve `SimpleGraph.geometricArithmeticIndex`. -/
theorem Iso.geometricArithmeticIndex_eq [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (e : G ≃g H) : G.geometricArithmeticIndex = H.geometricArithmeticIndex :=
  e.edgeDegreeSum_eq _ _

/-- Graph isomorphisms preserve `SimpleGraph.symmetricDivisionDegIndex`. -/
theorem Iso.symmetricDivisionDegIndex_eq [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (e : G ≃g H) : G.symmetricDivisionDegIndex = H.symmetricDivisionDegIndex :=
  e.edgeDegreeSum_eq _ _

/-- Graph isomorphisms preserve `SimpleGraph.inverseSymmetricDivisionDegIndex`. -/
theorem Iso.inverseSymmetricDivisionDegIndex_eq [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (e : G ≃g H) :
    G.inverseSymmetricDivisionDegIndex = H.inverseSymmetricDivisionDegIndex :=
  e.edgeDegreeSum_eq _ _

end RatioIndexSpecial

/-! ### 3. Semiregular Bipartite Graphs -/

section SemiregularBipartite

variable {V W : Type*}

/-- A locally finite simple graph `G` is **$(r, s)$-semiregular bipartite** if `V` is covered by a
bipartition `(U, W)` (`U ∪ W = Set.univ`, `G.IsBipartiteWith U W`) such that every vertex in `U`
has degree `r` and every vertex in `W` has degree `s`. -/
def IsSemiregularBipartite (G : SimpleGraph V) [G.LocallyFinite] (r s : ℕ) : Prop :=
  ∃ U W : Set V, U ∪ W = Set.univ ∧ G.IsBipartiteWith U W ∧
    (∀ u ∈ U, G.degree u = r) ∧ (∀ w ∈ W, G.degree w = s)

/-- Definitional expansion of `SimpleGraph.IsSemiregularBipartite`. -/
theorem isSemiregularBipartite_def (G : SimpleGraph V) [G.LocallyFinite] (r s : ℕ) :
    G.IsSemiregularBipartite r s ↔
      ∃ U W : Set V, U ∪ W = Set.univ ∧ G.IsBipartiteWith U W ∧
        (∀ u ∈ U, G.degree u = r) ∧ (∀ w ∈ W, G.degree w = s) := Iff.rfl

@[simp, grind =]
theorem isSemiregularBipartite_iff (G : SimpleGraph V) [G.LocallyFinite] (r s : ℕ) :
    G.IsSemiregularBipartite r s ↔
      ∃ U W : Set V, U ∪ W = Set.univ ∧ G.IsBipartiteWith U W ∧
        (∀ u ∈ U, G.degree u = r) ∧ (∀ w ∈ W, G.degree w = s) := Iff.rfl

/-- A locally finite simple graph `G` is a **semiregular bipartite graph** if it is
`(r, s)`-semiregular bipartite for some `r, s : ℕ`. -/
def IsSemiregularBipartiteGraph (G : SimpleGraph V) [G.LocallyFinite] : Prop :=
  ∃ r s : ℕ, G.IsSemiregularBipartite r s

/-- Definitional expansion of `SimpleGraph.IsSemiregularBipartiteGraph`. -/
theorem isSemiregularBipartiteGraph_def (G : SimpleGraph V) [G.LocallyFinite] :
    G.IsSemiregularBipartiteGraph ↔ ∃ r s : ℕ, G.IsSemiregularBipartite r s := Iff.rfl

@[simp, grind =]
theorem isSemiregularBipartiteGraph_iff (G : SimpleGraph V) [G.LocallyFinite] :
    G.IsSemiregularBipartiteGraph ↔ ∃ r s : ℕ, G.IsSemiregularBipartite r s := Iff.rfl

/-- Every `(r, s)`-semiregular bipartite graph is a semiregular bipartite graph. -/
theorem IsSemiregularBipartite.isSemiregularBipartiteGraph {G : SimpleGraph V} [G.LocallyFinite]
    {r s : ℕ} (h : G.IsSemiregularBipartite r s) : G.IsSemiregularBipartiteGraph :=
  ⟨r, s, h⟩

/-- Swapping part degrees preserves `SimpleGraph.IsSemiregularBipartite`. -/
theorem IsSemiregularBipartite.symm {G : SimpleGraph V} [G.LocallyFinite] {r s : ℕ}
    (h : G.IsSemiregularBipartite r s) : G.IsSemiregularBipartite s r :=
  let ⟨U, W, huniv, hbip, hu, hw⟩ := h
  ⟨W, U, Set.union_comm U W ▸ huniv, hbip.symm, hw, hu⟩

/-- Symmetry of part degrees in `SimpleGraph.IsSemiregularBipartite`. -/
theorem isSemiregularBipartite_comm {G : SimpleGraph V} [G.LocallyFinite] (r s : ℕ) :
    G.IsSemiregularBipartite r s ↔ G.IsSemiregularBipartite s r :=
  ⟨IsSemiregularBipartite.symm, IsSemiregularBipartite.symm⟩

private lemma iso_isSemiregularBipartite_imp {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] (e : G ≃g H) {r s : ℕ}
    (h : G.IsSemiregularBipartite r s) : H.IsSemiregularBipartite r s := by
  rcases h with ⟨U, W', huniv, hbip, hu, hw⟩
  refine ⟨e.symm ⁻¹' U, e.symm ⁻¹' W', ?_, ⟨hbip.disjoint.preimage e.symm, fun x y hxy ↦ ?_⟩,
    fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · rw [← Set.preimage_union, huniv, Set.preimage_univ]
  · exact hbip.mem_of_adj (e.symm.map_adj_iff.mpr hxy)
  · simpa [e.apply_symm_apply] using (e.degree_eq (e.symm x)).trans (hu (e.symm x) hx)
  · simpa [e.apply_symm_apply] using (e.degree_eq (e.symm y)).trans (hw (e.symm y) hy)

/-- Graph isomorphisms preserve `SimpleGraph.IsSemiregularBipartite`. -/
theorem Iso.isSemiregularBipartite_iff {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] (e : G ≃g H) (r s : ℕ) :
    G.IsSemiregularBipartite r s ↔ H.IsSemiregularBipartite r s :=
  ⟨iso_isSemiregularBipartite_imp e, iso_isSemiregularBipartite_imp e.symm⟩

/-- Graph isomorphisms preserve `SimpleGraph.IsSemiregularBipartiteGraph`. -/
theorem Iso.isSemiregularBipartiteGraph_iff {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] (e : G ≃g H) :
    G.IsSemiregularBipartiteGraph ↔ H.IsSemiregularBipartiteGraph :=
  ⟨fun ⟨r, s, h⟩ ↦ ⟨r, s, (e.isSemiregularBipartite_iff r s).mp h⟩,
   fun ⟨r, s, h⟩ ↦ ⟨r, s, (e.isSemiregularBipartite_iff r s).mpr h⟩⟩

/-- Every `(r, s)`-semiregular bipartite graph is bipartite. -/
theorem IsSemiregularBipartite.isBipartite {G : SimpleGraph V} [G.LocallyFinite] {r s : ℕ}
    (h : G.IsSemiregularBipartite r s) : G.IsBipartite :=
  let ⟨_, _, _, hbip, _⟩ := h; hbip.isBipartite

/-- Every semiregular bipartite graph is bipartite. -/
theorem IsSemiregularBipartiteGraph.isBipartite {G : SimpleGraph V} [G.LocallyFinite]
    (h : G.IsSemiregularBipartiteGraph) : G.IsBipartite :=
  let ⟨_, _, hsr⟩ := h; hsr.isBipartite

/-- Every `d`-regular bipartite graph is `(d, d)`-semiregular bipartite. -/
theorem IsRegularOfDegree.isSemiregularBipartite_of_isBipartite {G : SimpleGraph V}
    [G.LocallyFinite] {d : ℕ} (hreg : G.IsRegularOfDegree d) (hbip : G.IsBipartite) :
    G.IsSemiregularBipartite d d := by
  obtain ⟨c, hc⟩ := hbip
  refine ⟨{v | c v = 0}, {v | c v = 1}, Set.ext fun v ↦ ?_,
    ⟨Set.disjoint_left.mpr fun v hv0 hv1 ↦ by simp_all, fun u v huv ↦ ?_⟩,
    fun u _ ↦ hreg u, fun w _ ↦ hreg w⟩
  · have hv : c v = 0 ∨ c v = 1 := by omega
    simpa [Set.mem_union] using hv
  · have hne : c u ≠ c v := hc huv
    have hu : c u = 0 ∨ c u = 1 := by omega
    have hv : c v = 0 ∨ c v = 1 := by omega
    rcases hu with hu0 | hu1 <;> rcases hv with hv0 | hv1 <;> simp_all

/-- Every regular bipartite graph is a semiregular bipartite graph. -/
theorem IsRegular.isSemiregularBipartiteGraph_of_isBipartite {G : SimpleGraph V} [G.LocallyFinite]
    (hreg : G.IsRegular) (hbip : G.IsBipartite) : G.IsSemiregularBipartiteGraph :=
  let ⟨d, hd⟩ := hreg; ⟨d, d, hd.isSemiregularBipartite_of_isBipartite hbip⟩

/-- Every edgeless finite graph is `(0, 0)`-semiregular bipartite. -/
theorem isSemiregularBipartite_bot [Fintype V] : (⊥ : SimpleGraph V).IsSemiregularBipartite 0 0 :=
  IsRegularOfDegree.bot.isSemiregularBipartite_of_isBipartite (IsBipartite.bot V)

private lemma card_edgeFinset_completeBipartiteGraph [Fintype V] [Fintype W]
    [DecidableRel (completeBipartiteGraph V W).Adj] :
    #(completeBipartiteGraph V W).edgeFinset = Fintype.card V * Fintype.card W := by
  have h2 := (completeBipartiteGraph V W).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at h2
  simp only [degree_completeBipartiteGraph_inl, degree_completeBipartiteGraph_inr,
    Finset.sum_const, Finset.card_univ, smul_eq_mul] at h2
  rw [mul_comm (Fintype.card W), ← two_mul] at h2
  omega

/-- Every finite complete bipartite graph `completeBipartiteGraph V W` is
`(|W|, |V|)`-semiregular bipartite. -/
theorem completeBipartiteGraph_isSemiregularBipartite [Fintype V] [Fintype W]
    [(completeBipartiteGraph V W).LocallyFinite] :
    (completeBipartiteGraph V W).IsSemiregularBipartite (Fintype.card W) (Fintype.card V) := by
  refine ⟨Set.range Sum.inl, Set.range Sum.inr, Set.ext fun x ↦ by cases x <;> simp,
    IsBipartiteWith.completeBipartiteGraph V W, ?_, ?_⟩
  · rintro _ ⟨u, rfl⟩; exact degree_completeBipartiteGraph_inl u
  · rintro _ ⟨w, rfl⟩; exact degree_completeBipartiteGraph_inr w

/-- Every finite complete bipartite graph is a semiregular bipartite graph. -/
theorem completeBipartiteGraph_isSemiregularBipartiteGraph [Finite V] [Finite W]
    [(completeBipartiteGraph V W).LocallyFinite] :
    (completeBipartiteGraph V W).IsSemiregularBipartiteGraph := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  exact completeBipartiteGraph_isSemiregularBipartite.isSemiregularBipartiteGraph

/-- On every edge `{u, v}` of an `(r, s)`-semiregular bipartite graph, the endpoint degrees are
either `(r, s)` or `(s, r)`. -/
theorem IsSemiregularBipartite.edge_degree_pair {G : SimpleGraph V} [G.LocallyFinite] {r s : ℕ}
    (h : G.IsSemiregularBipartite r s) {u v : V} (hadj : G.Adj u v) :
    (G.degree u = r ∧ G.degree v = s) ∨ (G.degree u = s ∧ G.degree v = r) := by
  rcases h with ⟨U, W', _, hbip, hu, hw⟩
  rcases hbip.mem_of_adj hadj with ⟨huU, hvW⟩ | ⟨huW, hvU⟩
  · exact Or.inl ⟨hu u huU, hw v hvW⟩
  · exact Or.inr ⟨hw u huW, hu v hvU⟩

section SemiregularEvaluations
variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {r s : ℕ}

/-- On an `(r, s)`-semiregular bipartite graph, any symmetric degree-based sum evaluates to
`|E(G)| * w r s`. -/
theorem IsSemiregularBipartite.edgeDegreeSum_eq (h : G.IsSemiregularBipartite r s)
    (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    G.edgeDegreeSum w hw = (#G.edgeFinset : ℝ) * w r s := by
  refine (G.edgeDegreeSum_congr hw (fun _ _ ↦ rfl) fun u v huv ↦ ?_).trans
    (G.edgeDegreeSum_const (w r s))
  rcases h.edge_degree_pair huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · rw [hu, hv]
  · rw [hu, hv, hw]

/-- Exact evaluation of `inverseSymmetricDivisionDegIndex` on `(r, s)`-semiregular bipartite
graphs. -/
theorem IsSemiregularBipartite.inverseSymmetricDivisionDegIndex_eq
    (h : G.IsSemiregularBipartite r s) :
    G.inverseSymmetricDivisionDegIndex =
      (#G.edgeFinset : ℝ) * (((r : ℝ) * (s : ℝ)) / ((r : ℝ) ^ 2 + (s : ℝ) ^ 2)) := by
  rw [inverseSymmetricDivisionDegIndex_def, h.edgeDegreeSum_eq, isddWeight_def]

/-- Exact evaluation of `symmetricDivisionDegIndex` on `(r, s)`-semiregular bipartite graphs. -/
theorem IsSemiregularBipartite.symmetricDivisionDegIndex_eq
    (h : G.IsSemiregularBipartite r s) :
    G.symmetricDivisionDegIndex =
      (#G.edgeFinset : ℝ) * (((r : ℝ) ^ 2 + (s : ℝ) ^ 2) / ((r : ℝ) * (s : ℝ))) := by
  rw [symmetricDivisionDegIndex_def, h.edgeDegreeSum_eq, sddWeight_def]

/-- Exact evaluation of `geometricArithmeticIndex` on `(r, s)`-semiregular bipartite graphs. -/
theorem IsSemiregularBipartite.geometricArithmeticIndex_eq
    (h : G.IsSemiregularBipartite r s) :
    G.geometricArithmeticIndex =
      (#G.edgeFinset : ℝ) * (2 * Real.sqrt ((r : ℝ) * (s : ℝ)) / ((r : ℝ) + (s : ℝ))) := by
  rw [geometricArithmeticIndex_def, h.edgeDegreeSum_eq, gaWeight_def]

/-- Exact evaluation of `firstZagrebIndex` on `(r, s)`-semiregular bipartite graphs. -/
theorem IsSemiregularBipartite.firstZagrebIndex_eq (h : G.IsSemiregularBipartite r s) :
    G.firstZagrebIndex = (#G.edgeFinset : ℝ) * ((r : ℝ) + (s : ℝ)) := by
  rw [firstZagrebIndex_def, h.edgeDegreeSum_eq]

/-- Exact evaluation of `secondZagrebIndex` on `(r, s)`-semiregular bipartite graphs. -/
theorem IsSemiregularBipartite.secondZagrebIndex_eq (h : G.IsSemiregularBipartite r s) :
    G.secondZagrebIndex = (#G.edgeFinset : ℝ) * ((r : ℝ) * (s : ℝ)) := by
  rw [secondZagrebIndex_def, h.edgeDegreeSum_eq]

/-- Exact evaluation of `forgottenIndex` on `(r, s)`-semiregular bipartite graphs. -/
theorem IsSemiregularBipartite.forgottenIndex_eq (h : G.IsSemiregularBipartite r s) :
    G.forgottenIndex = (#G.edgeFinset : ℝ) * ((r : ℝ) ^ 2 + (s : ℝ) ^ 2) := by
  rw [forgottenIndex_def, h.edgeDegreeSum_eq]

/-- Every `(r, s)`-semiregular bipartite graph attains equality in Das's lower bound
`|E(G)| * \phi_{ISDD}(\Delta, \delta) = ISDD(G)`. -/
theorem IsSemiregularBipartite.card_mul_isddWeight_minDegree_maxDegree_eq
    (h : G.IsSemiregularBipartite r s) :
    (#G.edgeFinset : ℝ) * isddWeight (G.maxDegree : ℝ) (G.minDegree : ℝ) =
      G.inverseSymmetricDivisionDegIndex := by
  rw [inverseSymmetricDivisionDegIndex_def, h.edgeDegreeSum_eq]
  rcases G.edgeFinset.eq_empty_or_nonempty with hempty | ⟨e, he⟩
  · simp [hempty]
  · induction e using Sym2.ind with | _ u v =>
      have hadj : G.Adj u v := G.mem_edgeFinset.mp he
      have hmin_le_all : ∀ x : V, min r s ≤ G.degree x := fun x ↦ by
        rcases h with ⟨U, W', huniv, _, hu, hw⟩
        have hx : x ∈ U ∪ W' := huniv.symm ▸ Set.mem_univ x
        rcases hx with hxU | hxW
        · rw [hu x hxU]; exact min_le_left r s
        · rw [hw x hxW]; exact min_le_right r s
      have hall_le_max : ∀ x : V, G.degree x ≤ max r s := fun x ↦ by
        rcases h with ⟨U, W', huniv, _, hu, hw⟩
        have hx : x ∈ U ∪ W' := huniv.symm ▸ Set.mem_univ x
        rcases hx with hxU | hxW
        · rw [hu x hxU]; exact le_max_left r s
        · rw [hw x hxW]; exact le_max_right r s
      have hdeg_uv : (G.degree u = r ∧ G.degree v = s) ∨ (G.degree u = s ∧ G.degree v = r) :=
        h.edge_degree_pair hadj
      have hmin : G.minDegree = min r s := by
        have : Nonempty V := ⟨u⟩
        refine le_antisymm ?_ (G.le_minDegree_of_forall_le_degree (min r s) hmin_le_all)
        rcases hdeg_uv with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact le_min (hu ▸ G.minDegree_le_degree u) (hv ▸ G.minDegree_le_degree v)
        · exact le_min (hv ▸ G.minDegree_le_degree v) (hu ▸ G.minDegree_le_degree u)
      have hmax : G.maxDegree = max r s := by
        refine le_antisymm (G.maxDegree_le_of_forall_degree_le (max r s) hall_le_max) ?_
        rcases hdeg_uv with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact max_le (hu ▸ G.degree_le_maxDegree u) (hv ▸ G.degree_le_maxDegree v)
        · exact max_le (hv ▸ G.degree_le_maxDegree v) (hu ▸ G.degree_le_maxDegree u)
      rw [hmax, hmin]
      rcases le_total r s with hrs | hsr
      · rw [max_eq_right hrs, min_eq_left hrs, isddWeight_comm]
      · rw [max_eq_left hsr, min_eq_right hsr]

end SemiregularEvaluations
end SemiregularBipartite

/-! ### 4. Classical Literature Bounds (Das 2010 & Ghorbani et al. 2021) -/

section RatioBounds

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Edgewise extremality of `(Δ(G), δ(G))` for `isddWeight` (Das 2010): on any edge `G.Adj u v`
with `G.degree v ≤ G.degree u`, $\phi_{ISDD}(\Delta(G), \delta(G)) \le \phi_{ISDD}(d_u, d_v)$. -/
theorem isddWeight_minDegree_maxDegree_le {u v : V} (hadj : G.Adj u v)
    (huv : G.degree v ≤ G.degree u) :
    isddWeight (G.maxDegree : ℝ) (G.minDegree : ℝ) ≤
      isddWeight (G.degree u : ℝ) (G.degree v : ℝ) := by
  rcases Nat.eq_zero_or_pos G.minDegree with h0 | hm
  · rw [h0, Nat.cast_zero, isddWeight_zero_right]
    obtain ⟨hu, hv⟩ := G.adj_degree_pos hadj
    exact (isddWeight_pos hu hv).le
  · exact isddWeight_le_isddWeight_of_le (Nat.cast_pos.mpr hm)
      (Nat.cast_le.mpr (G.minDegree_le_degree v)) (Nat.cast_le.mpr huv)
      (Nat.cast_le.mpr (G.degree_le_maxDegree u))

/-- Equality characterization in `isddWeight_minDegree_maxDegree_le`: for `G.Adj u v` with
`G.degree v ≤ G.degree u`, equality holds iff `G.degree u = G.maxDegree ∧ G.degree v = G.minDegree`.
-/
theorem isddWeight_minDegree_maxDegree_eq_iff {u v : V} (hadj : G.Adj u v)
    (huv : G.degree v ≤ G.degree u) :
    isddWeight (G.maxDegree : ℝ) (G.minDegree : ℝ) =
        isddWeight (G.degree u : ℝ) (G.degree v : ℝ) ↔
      G.degree u = G.maxDegree ∧ G.degree v = G.minDegree := by
  rcases Nat.eq_zero_or_pos G.minDegree with h0 | hm
  · obtain ⟨hu, hv⟩ := G.adj_degree_pos hadj
    have hpos : 0 < isddWeight (G.degree u : ℝ) (G.degree v : ℝ) := isddWeight_pos hu hv
    have hv0 : G.degree v ≠ 0 := by exact_mod_cast hv.ne'
    constructor
    · intro heq
      rw [h0, Nat.cast_zero, isddWeight_zero_right] at heq
      exact absurd heq.symm hpos.ne'
    · rintro ⟨-, hv_eq⟩
      exact absurd (hv_eq.trans h0) hv0
  · rw [isddWeight_eq_isddWeight_iff_of_le (Nat.cast_pos.mpr hm)
      (Nat.cast_le.mpr (G.minDegree_le_degree v)) (Nat.cast_le.mpr huv)
      (Nat.cast_le.mpr (G.degree_le_maxDegree u))]
    simp only [Nat.cast_inj]

variable (G) in
/-- **Das's lower bound on $ISDD$** (Das 2010):
$|E(G)| \, \phi_{ISDD}(\Delta(G), \delta(G)) \le ISDD(G)$. -/
theorem card_mul_isddWeight_minDegree_maxDegree_le_inverseSymmetricDivisionDegIndex :
    (#G.edgeFinset : ℝ) * isddWeight (G.maxDegree : ℝ) (G.minDegree : ℝ) ≤
      G.inverseSymmetricDivisionDegIndex := by
  rw [inverseSymmetricDivisionDegIndex_def]
  refine G.card_mul_le_edgeDegreeSum _ fun u v hadj ↦ ?_
  rcases le_total (G.degree v) (G.degree u) with huv | hvu
  · exact isddWeight_minDegree_maxDegree_le hadj huv
  · rw [isddWeight_comm (G.degree u : ℝ) (G.degree v : ℝ)]
    exact isddWeight_minDegree_maxDegree_le hadj.symm hvu

/-- **Connected rigidity of Das's $ISDD$ bound**: on a connected finite simple graph,
$|E(G)| \, \phi_{ISDD}(\Delta(G), \delta(G)) = ISDD(G)$ if and only if `G` is regular or
$(\Delta(G), \delta(G))$-semiregular bipartite. -/
theorem Connected.card_mul_isddWeight_minDegree_maxDegree_eq_iff (hc : G.Connected) :
    (#G.edgeFinset : ℝ) * isddWeight (G.maxDegree : ℝ) (G.minDegree : ℝ) =
        G.inverseSymmetricDivisionDegIndex ↔
      G.IsRegular ∨ G.IsSemiregularBipartite G.maxDegree G.minDegree := by
  constructor
  · intro heq
    rcases eq_or_lt_of_le G.minDegree_le_maxDegree with hreg | hlt
    · exact Or.inl ((G.isRegular_iff_minDegree_eq_maxDegree).mpr hreg)
    · right
      have hnt : Nontrivial V := by
        by_contra hsub
        rw [not_nontrivial_iff_subsingleton] at hsub
        simp at hlt
      rw [inverseSymmetricDivisionDegIndex_def, ← G.edgeDegreeSum_const
        (isddWeight (G.maxDegree : ℝ) (G.minDegree : ℝ)), edgeDegreeSum_def, edgeWeightSum_def,
        edgeDegreeSum_def, edgeWeightSum_def, Finset.sum_eq_sum_iff_of_le] at heq
      · have hedge_pair : ∀ u v, G.Adj u v →
            (G.degree u = G.maxDegree ∧ G.degree v = G.minDegree) ∨
              (G.degree u = G.minDegree ∧ G.degree v = G.maxDegree) := fun u v hadj ↦ by
          have hwt : isddWeight (G.maxDegree : ℝ) (G.minDegree : ℝ) =
              isddWeight (G.degree u : ℝ) (G.degree v : ℝ) :=
            heq s(u, v) (G.mem_edgeFinset.mpr hadj)
          rcases le_total (G.degree v) (G.degree u) with huv | hvu
          · exact Or.inl ((isddWeight_minDegree_maxDegree_eq_iff hadj huv).mp hwt)
          · rw [isddWeight_comm (G.degree u : ℝ) (G.degree v : ℝ)] at hwt
            have hsw := (isddWeight_minDegree_maxDegree_eq_iff hadj.symm hvu).mp hwt
            exact Or.inr ⟨hsw.2, hsw.1⟩
        have hdeg_mem : ∀ x : V, G.degree x = G.maxDegree ∨ G.degree x = G.minDegree := fun x ↦ by
          obtain ⟨y, hy⟩ := exists_ne x
          obtain ⟨w⟩ := hc x y
          cases w with
          | nil => exact absurd rfl hy
          | @cons _ z _ hadj _ =>
            rcases hedge_pair x z hadj with ⟨hx, _⟩ | ⟨hx, _⟩
            · exact Or.inl hx
            · exact Or.inr hx
        refine ⟨{x | G.degree x = G.maxDegree}, {x | G.degree x = G.minDegree}, Set.ext fun x ↦ ?_,
          ⟨Set.disjoint_left.mpr fun x hxM hxm ↦ ?_, fun u v huv ↦ hedge_pair u v huv⟩,
          fun _ hx ↦ hx, fun _ hx ↦ hx⟩
        · simpa [Set.mem_union] using hdeg_mem x
        · exact hlt.ne (hxm.symm.trans hxM)
      · intro e he
        induction e using Sym2.ind with | _ u v =>
          have hadj : G.Adj u v := G.mem_edgeFinset.mp he
          change isddWeight (G.maxDegree : ℝ) (G.minDegree : ℝ) ≤
            isddWeight (G.degree u : ℝ) (G.degree v : ℝ)
          rcases le_total (G.degree v) (G.degree u) with huv | hvu
          · exact isddWeight_minDegree_maxDegree_le hadj huv
          · rw [isddWeight_comm (G.degree u : ℝ) (G.degree v : ℝ)]
            exact isddWeight_minDegree_maxDegree_le hadj.symm hvu
  · rintro (hreg | hsr)
    · have hd := hreg.isRegularOfDegree_minDegree
      rw [hreg.inverseSymmetricDivisionDegIndex_eq]
      rcases G.edgeFinset.eq_empty_or_nonempty with hempty | ⟨e, he⟩
      · simp [hempty]
      · induction e using Sym2.ind with | _ u v =>
          have hadj := G.mem_edgeFinset.mp he
          have : Nonempty V := ⟨u⟩
          have hpos : 0 < G.minDegree := by
            rw [← hd u]
            exact_mod_cast (G.adj_degree_pos hadj).1
          rw [hd.maxDegree_eq, hd.minDegree_eq,
            isddWeight_self (Nat.cast_ne_zero.mpr hpos.ne'), mul_one_div]
    · exact hsr.card_mul_isddWeight_minDegree_maxDegree_eq

variable (G) in
/-- Unguarded Cauchy–Schwarz product bound $GA(G)^2 \le 4\,|E(G)|\,ISDD(G)$. -/
theorem sq_geometricArithmeticIndex_le_four_mul_card_mul_inverseSymmetricDivisionDegIndex :
    G.geometricArithmeticIndex ^ 2 ≤
      4 * (#G.edgeFinset : ℝ) * G.inverseSymmetricDivisionDegIndex := by
  let f : Sym2 V → ℝ :=
    Sym2.lift ⟨fun u v ↦ gaWeight (G.degree u : ℝ) (G.degree v : ℝ), fun _ _ ↦ gaWeight_comm _ _⟩
  let g : Sym2 V → ℝ :=
    Sym2.lift ⟨fun u v ↦ isddWeight (G.degree u : ℝ) (G.degree v : ℝ),
      fun _ _ ↦ isddWeight_comm _ _⟩
  have hcs : (∑ e ∈ G.edgeFinset, (1 : ℝ) * f e) ^ 2 ≤
      (∑ e ∈ G.edgeFinset, (1 : ℝ) ^ 2) * (∑ e ∈ G.edgeFinset, f e ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq G.edgeFinset (fun _ ↦ (1 : ℝ)) f
  have hga : G.geometricArithmeticIndex = ∑ e ∈ G.edgeFinset, (1 : ℝ) * f e := by
    rw [geometricArithmeticIndex_def, edgeDegreeSum_def, edgeWeightSum_def]
    simp only [one_mul, f]
  have hones : (∑ _e ∈ G.edgeFinset, (1 : ℝ) ^ 2) = (#G.edgeFinset : ℝ) := by
    simp [nsmul_eq_mul]
  have hsq : ∑ e ∈ G.edgeFinset, f e ^ 2 ≤ ∑ e ∈ G.edgeFinset, 4 * g e := by
    refine Finset.sum_le_sum fun e he ↦ ?_
    induction e using Sym2.ind with | _ u v =>
      obtain ⟨hu, hv⟩ := G.adj_degree_pos (G.mem_edgeFinset.mp he)
      exact sq_gaWeight_le_four_mul_isddWeight hu hv
  have hisdd : ∑ e ∈ G.edgeFinset, 4 * g e = 4 * G.inverseSymmetricDivisionDegIndex := by
    rw [← Finset.mul_sum, inverseSymmetricDivisionDegIndex_def, edgeDegreeSum_def,
      edgeWeightSum_def]
  rw [hga]
  calc (∑ e ∈ G.edgeFinset, (1 : ℝ) * f e) ^ 2
      ≤ (#G.edgeFinset : ℝ) * (∑ e ∈ G.edgeFinset, f e ^ 2) := by rwa [← hones]
    _ ≤ (#G.edgeFinset : ℝ) * (4 * G.inverseSymmetricDivisionDegIndex) := by
        rw [← hisdd]; exact mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)
    _ = 4 * (#G.edgeFinset : ℝ) * G.inverseSymmetricDivisionDegIndex := by ring

variable (G) in
/-- **Ghorbani et al. (2021) bound**: for any graph with at least one edge,
$GA(G)^2 / (4\,|E(G)|) \le ISDD(G)$. -/
theorem ga_sq_div_four_mul_card_le_inverseSymmetricDivisionDegIndex
    (hne : G.edgeFinset.Nonempty) :
    G.geometricArithmeticIndex ^ 2 / (4 * (#G.edgeFinset : ℝ)) ≤
      G.inverseSymmetricDivisionDegIndex := by
  have hm : (0 : ℝ) < 4 * (#G.edgeFinset : ℝ) :=
    mul_pos (by norm_num) (Nat.cast_pos.mpr (Finset.card_pos.mpr hne))
  rw [div_le_iff₀ hm]
  linarith [G.sq_geometricArithmeticIndex_le_four_mul_card_mul_inverseSymmetricDivisionDegIndex]

end RatioBounds

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Edgeless `Fin 3` witness: $GA(\overline{K}_3) = SDD(\overline{K}_3) = ISDD(\overline{K}_3) =
0$. -/
theorem indices_ratio_bot_fin_three :
    (⊥ : SimpleGraph (Fin 3)).geometricArithmeticIndex = 0 ∧
      (⊥ : SimpleGraph (Fin 3)).symmetricDivisionDegIndex = 0 ∧
      (⊥ : SimpleGraph (Fin 3)).inverseSymmetricDivisionDegIndex = 0 := by simp

/-- Complete `Fin 3` witness: $GA(K_3) = 3$. -/
theorem geometricArithmeticIndex_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).geometricArithmeticIndex = 3 := by
  rw [geometricArithmeticIndex_top]; norm_num

/-- Complete `Fin 3` witness: $SDD(K_3) = 6$. -/
theorem symmetricDivisionDegIndex_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).symmetricDivisionDegIndex = 6 := by
  rw [symmetricDivisionDegIndex_top]; norm_num

/-- Complete `Fin 3` witness: $ISDD(K_3) = 3 / 2$. -/
theorem inverseSymmetricDivisionDegIndex_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).inverseSymmetricDivisionDegIndex = 3 / 2 := by
  rw [inverseSymmetricDivisionDegIndex_top]; norm_num

private lemma pathGraph_three_degrees :
    (pathGraph 3).degree 0 = 1 ∧ (pathGraph 3).degree 1 = 2 ∧ (pathGraph 3).degree 2 = 1 ∧
      #(pathGraph 3).edgeFinset = 2 := by decide

/-- Path `P_3` (`pathGraph 3`) is `(2, 1)`-semiregular bipartite. -/
theorem isSemiregularBipartite_pathGraph_three : (pathGraph 3).IsSemiregularBipartite 2 1 := by
  obtain ⟨hd0, hd1, hd2, _⟩ := pathGraph_three_degrees
  refine ⟨{1}, {0, 2}, Set.ext fun v ↦ by fin_cases v <;> simp,
    ⟨Set.disjoint_left.mpr fun v hv1 hv2 ↦ by simp_all, fun u v huv ↦ ?_⟩,
    fun u hu ↦ by rw [Set.mem_singleton_iff.mp hu]; exact hd1,
    fun w hw ↦ by rcases (by simpa using hw : w = 0 ∨ w = 2) with rfl | rfl <;> assumption⟩
  fin_cases u <;> fin_cases v <;> simp_all [pathGraph_adj]

/-- Path `P_3` (`pathGraph 3`) is not regular. -/
theorem not_isRegular_pathGraph_three : ¬ (pathGraph 3).IsRegular := by
  rintro ⟨d, hd⟩
  obtain ⟨hd0, hd1, _, _⟩ := pathGraph_three_degrees
  have h0 := hd 0
  have h1 := hd 1
  omega

/-- Exact evaluation on `P_3`: $GA(P_3) = 4\sqrt{2} / 3$. -/
theorem geometricArithmeticIndex_pathGraph_three :
    (pathGraph 3).geometricArithmeticIndex = 4 * Real.sqrt 2 / 3 := by
  obtain ⟨_, _, _, hm⟩ := pathGraph_three_degrees
  rw [isSemiregularBipartite_pathGraph_three.geometricArithmeticIndex_eq, hm]
  norm_num; ring

/-- Exact evaluation on `P_3`: $SDD(P_3) = 5$. -/
theorem symmetricDivisionDegIndex_pathGraph_three :
    (pathGraph 3).symmetricDivisionDegIndex = 5 := by
  obtain ⟨_, _, _, hm⟩ := pathGraph_three_degrees
  rw [isSemiregularBipartite_pathGraph_three.symmetricDivisionDegIndex_eq, hm]
  norm_num

/-- Exact evaluation on `P_3`: $ISDD(P_3) = 4 / 5$. -/
theorem inverseSymmetricDivisionDegIndex_pathGraph_three :
    (pathGraph 3).inverseSymmetricDivisionDegIndex = 4 / 5 := by
  obtain ⟨_, _, _, hm⟩ := pathGraph_three_degrees
  rw [isSemiregularBipartite_pathGraph_three.inverseSymmetricDivisionDegIndex_eq, hm]
  norm_num

/-- Complete bipartite graph $K_{2, 3}$ is `(3, 2)`-semiregular bipartite. -/
theorem isSemiregularBipartite_completeBipartiteGraph_two_three
    [DecidableRel (completeBipartiteGraph (Fin 2) (Fin 3)).Adj] :
    (completeBipartiteGraph (Fin 2) (Fin 3)).IsSemiregularBipartite 3 2 := by
  simpa using completeBipartiteGraph_isSemiregularBipartite (V := Fin 2) (W := Fin 3)

/-- Complete bipartite graph $K_{2, 3}$ is not regular. -/
theorem not_isRegular_completeBipartiteGraph_two_three
    [DecidableRel (completeBipartiteGraph (Fin 2) (Fin 3)).Adj] :
    ¬ (completeBipartiteGraph (Fin 2) (Fin 3)).IsRegular := by
  rintro ⟨d, hd⟩
  have h0 : (completeBipartiteGraph (Fin 2) (Fin 3)).degree (Sum.inl 0) = 3 := by
    simpa using degree_completeBipartiteGraph_inl (α := Fin 2) (β := Fin 3) 0
  have h1 : (completeBipartiteGraph (Fin 2) (Fin 3)).degree (Sum.inr 0) = 2 := by
    simpa using degree_completeBipartiteGraph_inr (α := Fin 2) (β := Fin 3) 0
  have e0 := hd (Sum.inl 0)
  have e1 := hd (Sum.inr 0)
  omega

/-- Exact evaluation on $K_{2, 3}$: $GA(K_{2, 3}) = 12\sqrt{6} / 5$. -/
theorem geometricArithmeticIndex_completeBipartiteGraph_two_three
    [DecidableRel (completeBipartiteGraph (Fin 2) (Fin 3)).Adj] :
    (completeBipartiteGraph (Fin 2) (Fin 3)).geometricArithmeticIndex = 12 * Real.sqrt 6 / 5 := by
  rw [isSemiregularBipartite_completeBipartiteGraph_two_three.geometricArithmeticIndex_eq,
    card_edgeFinset_completeBipartiteGraph]
  norm_num; ring

/-- Exact evaluation on $K_{2, 3}$: $SDD(K_{2, 3}) = 13$. -/
theorem symmetricDivisionDegIndex_completeBipartiteGraph_two_three
    [DecidableRel (completeBipartiteGraph (Fin 2) (Fin 3)).Adj] :
    (completeBipartiteGraph (Fin 2) (Fin 3)).symmetricDivisionDegIndex = 13 := by
  rw [isSemiregularBipartite_completeBipartiteGraph_two_three.symmetricDivisionDegIndex_eq,
    card_edgeFinset_completeBipartiteGraph]
  norm_num

/-- Exact evaluation on $K_{2, 3}$: $ISDD(K_{2, 3}) = 36 / 13$. -/
theorem inverseSymmetricDivisionDegIndex_completeBipartiteGraph_two_three
    [DecidableRel (completeBipartiteGraph (Fin 2) (Fin 3)).Adj] :
    (completeBipartiteGraph (Fin 2) (Fin 3)).inverseSymmetricDivisionDegIndex = 36 / 13 := by
  rw [isSemiregularBipartite_completeBipartiteGraph_two_three.inverseSymmetricDivisionDegIndex_eq,
    card_edgeFinset_completeBipartiteGraph]
  norm_num

end Witnesses

end SimpleGraph
