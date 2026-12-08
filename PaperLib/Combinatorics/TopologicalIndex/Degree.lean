/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree
public import PaperLib.Combinatorics.WeightedSpectrum.DegreeWeighted

import Mathlib.Algebra.Order.Chebyshev

/-!
# Degree-Based Additive and Multiplicative Topological Indices

Unified (under standard Lean axioms) theory of edge-weighted additive and multiplicative topological
indices on finite
simple graphs `G : SimpleGraph V` (`[Fintype V] [DecidableRel G.Adj]`):

1. **Regularity**: `SimpleGraph.IsRegular`, equivalence with `G.minDegree = G.maxDegree`, and
   `IsRegular.isRegularOfDegree_minDegree`.
2. **General edge-weighted sums and products**: `SimpleGraph.symEdgeWeightSum`,
   `SimpleGraph.edgeDegreeSum`, `SimpleGraph.edgeWeightProd`, `SimpleGraph.edgeDegreeProd`, with
   complete algebraic/order APIs, dart-fiber vertex-sum and vertex-product identities (with no sign
   restriction), guarded logarithmic and exponential bridges, bridge to
   `SimpleGraph.degreeTopologicalIndex`, regular/`⊤` formulas, `Iso` invariance, `[δ, Δ]` bounds,
   and spanning-subgraph monotonicity.
3. **Classical additive indices**: `SimpleGraph.firstZagrebIndex` ($M_1$),
   `SimpleGraph.secondZagrebIndex` ($M_2$), `SimpleGraph.forgottenIndex` ($F$), and
   `SimpleGraph.somborIndex` ($SO$), with bridges to `degreeTopologicalIndex`, vertex-moment
   identities ($M_1 = \sum d_u^2$, $F = \sum d_u^3$), Cauchy–Schwarz lower bound via
   `SimpleGraph.averageDegree` ($|V|\,\bar{d}^2 \le M_1$), Sombor–Zagreb comparisons
   ($SO \le M_1 \le \sqrt{2}\,SO$), polynomial bounds ($M_1, SO \le n^3$; $M_2, F \le n^4$),
   `[δ, Δ]` bounds, regular/`⊤` formulas, `Iso` invariance, and monotonicity.
4. **Multiplicative indices**: `SimpleGraph.mulFirstZagrebIndex` ($\Pi_1^*$),
   `SimpleGraph.mulSecondZagrebIndex` ($\Pi_2$), `SimpleGraph.mulForgottenIndex` ($F_\Pi$), and
   `SimpleGraph.mulSomborIndex` ($SO_\Pi$), with unconditional positivity ($1 \le X_\Pi$),
   $\Pi_2 = \prod d_u^{d_u}$, $SO_\Pi = \sqrt{F_\Pi}$, $SO_\Pi^2 = F_\Pi$, unconditional
   logarithmic bridges ($\ln \Pi_2 = \sum d_u \ln d_u$, $\ln SO_\Pi = \tfrac{1}{2}\ln F_\Pi$),
   monotonicity of $X_\Pi$ and $\ln X_\Pi$, `Iso` invariance, regular/`⊤` formulas, and `[δ, Δ]`
   power and guarded logarithmic bounds.
5. **Concrete `[Nontrivial]` witnesses**: regularity witnesses and explicit evaluations of all
   eight indices on `⊤ : SimpleGraph (Fin 3)` ($K_3$) and `⊥ : SimpleGraph (Fin 3)`.

## Main declarations

- `SimpleGraph.IsRegular`, `SimpleGraph.isRegular_iff`,
  `SimpleGraph.isRegular_iff_minDegree_eq_maxDegree`, `SimpleGraph.Iso.isRegular_iff`.
- `SimpleGraph.symEdgeWeightSum`, `SimpleGraph.edgeDegreeSum`, `SimpleGraph.edgeWeightProd`,
  `SimpleGraph.edgeDegreeProd`, `SimpleGraph.edgeWeightSum_add_eq_sum_degree_mul`,
  `SimpleGraph.edgeWeightProd_mul_eq_prod_pow`, `SimpleGraph.log_edgeWeightProd`,
  `SimpleGraph.log_edgeDegreeProd`, `SimpleGraph.degreeTopologicalIndex_eq_edgeDegreeSum`,
  `SimpleGraph.Iso.edgeDegreeSum_eq`, `SimpleGraph.Iso.edgeDegreeProd_eq`,
  `SimpleGraph.edgeDegreeSum_mono`, `SimpleGraph.edgeDegreeProd_mono`.
- `SimpleGraph.firstZagrebIndex`, `SimpleGraph.secondZagrebIndex`, `SimpleGraph.forgottenIndex`,
  `SimpleGraph.somborIndex`, `SimpleGraph.firstZagrebIndex_eq_sum_degree_sq`,
  `SimpleGraph.forgottenIndex_eq_sum_degree_cube`,
  `SimpleGraph.card_mul_averageDegree_sq_le_firstZagrebIndex`,
  `SimpleGraph.somborIndex_le_firstZagrebIndex`,
  `SimpleGraph.firstZagrebIndex_le_sqrt_two_mul_somborIndex`.
- `SimpleGraph.mulFirstZagrebIndex`, `SimpleGraph.mulSecondZagrebIndex`,
  `SimpleGraph.mulForgottenIndex`, `SimpleGraph.mulSomborIndex`,
  `SimpleGraph.mulSecondZagrebIndex_eq_prod_degree_pow_degree`,
  `SimpleGraph.mulSomborIndex_eq_sqrt_mulForgottenIndex`, `SimpleGraph.sq_mulSomborIndex`,
  `SimpleGraph.log_mulFirstZagrebIndex`, `SimpleGraph.log_mulSecondZagrebIndex`,
  `SimpleGraph.log_mulSecondZagrebIndex_eq_sum_degree_mul_log`,
  `SimpleGraph.log_mulForgottenIndex`, `SimpleGraph.log_mulSomborIndex`,
  `SimpleGraph.log_mulSomborIndex_eq_half_log_mulForgottenIndex`.
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 0. Regularity Predicate -/

section Regularity
variable {V W : Type*}

/-- A locally finite simple graph is **regular** if some `d : ℕ` equals every vertex degree. -/
def IsRegular (G : SimpleGraph V) [G.LocallyFinite] : Prop := ∃ d : ℕ, G.IsRegularOfDegree d

theorem isRegular_def (G : SimpleGraph V) [G.LocallyFinite] :
    G.IsRegular ↔ ∃ d : ℕ, G.IsRegularOfDegree d := Iff.rfl

@[simp, grind =] theorem isRegular_iff (G : SimpleGraph V) [G.LocallyFinite] :
    G.IsRegular ↔ ∃ d : ℕ, G.IsRegularOfDegree d := Iff.rfl

theorem IsRegularOfDegree.isRegular {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ}
    (h : G.IsRegularOfDegree d) : G.IsRegular := ⟨d, h⟩

theorem isRegular_bot [Fintype V] : (⊥ : SimpleGraph V).IsRegular :=
  ⟨0, IsRegularOfDegree.bot⟩

theorem isRegular_top [Fintype V] [DecidableEq V] : (⊤ : SimpleGraph V).IsRegular :=
  ⟨Fintype.card V - 1, IsRegularOfDegree.top⟩

/-- Every regular finite simple graph is regular of degree `G.minDegree`. -/
theorem IsRegular.isRegularOfDegree_minDegree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : G.IsRegular) : G.IsRegularOfDegree G.minDegree := by
  obtain ⟨d, hd⟩ := h; cases isEmpty_or_nonempty V
  · exact IsRegularOfDegree.of_isEmpty
  · simpa [hd.minDegree_eq] using hd

/-- A finite simple graph is regular if and only if `G.minDegree = G.maxDegree`. -/
theorem isRegular_iff_minDegree_eq_maxDegree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsRegular ↔ G.minDegree = G.maxDegree := by
  refine ⟨fun ⟨d, hd⟩ ↦ ?_, fun h ↦ ⟨G.minDegree, fun v ↦
    le_antisymm ((G.degree_le_maxDegree v).trans_eq h.symm) (G.minDegree_le_degree v)⟩⟩
  cases isEmpty_or_nonempty V; · simp
  rw [hd.minDegree_eq, hd.maxDegree_eq]

/-- Graph isomorphisms preserve `SimpleGraph.IsRegular`. -/
theorem Iso.isRegular_iff {G : SimpleGraph V} {H : SimpleGraph W} [G.LocallyFinite]
    [H.LocallyFinite] (e : G ≃g H) : G.IsRegular ↔ H.IsRegular := by
  refine ⟨fun ⟨d, hd⟩ ↦ ⟨d, fun w ↦ ?_⟩, fun ⟨d, hd⟩ ↦ ⟨d, fun v ↦ ?_⟩⟩
  · simpa [e.apply_symm_apply] using (e.degree_eq (e.symm w)).trans (hd (e.symm w))
  · exact (e.degree_eq v).symm.trans (hd (e v))

end Regularity

/-! ### 1. General Edge-Weighted Sums and Products -/

section EdgeWeightHelpers

private lemma monotone_symm_pair {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x)
    (hmono : ∀ x, Monotone (w x)) {a₁ a₂ b₁ b₂ : ℕ}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) : w a₁ b₁ ≤ w a₂ b₂ := by
  calc w a₁ b₁ ≤ w a₁ b₂ := hmono a₁ hb
    _ = w b₂ a₁ := hw a₁ b₂
    _ ≤ w b₂ a₂ := hmono b₂ ha
    _ = w a₂ b₂ := hw b₂ a₂

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfgs : ∀ i ∈ s, f i ≤ g i := fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s)) (ih hfs hfgs)
      (Finset.prod_nonneg hfs) (hfa.trans (hfg a (Finset.mem_insert_self a s)))

private lemma one_le_prod_real {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  simpa using prod_le_prod_nonneg s (f := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one) hf

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (α : ℝ) : ∏ i ∈ s, f i ^ α = (∏ i ∈ s, f i) ^ α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ih hs0,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s)) (Finset.prod_nonneg hs0)]

private lemma log_pow_le_helper {a b : ℝ} {n : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a ≤ b ^ n) :
    Real.log a ≤ (n : ℝ) * Real.log b := by
  simpa [Real.log_pow] using (Real.log_le_log_iff ha (pow_pos hb n)).mpr h

private lemma le_log_pow_helper {a b : ℝ} {n : ℕ} (ha : 0 < a) (h : a ^ n ≤ b) :
    (n : ℝ) * Real.log a ≤ Real.log b := by
  simpa [Real.log_pow] using Real.log_le_log (pow_pos ha n) h

end EdgeWeightHelpers

section EdgeWeightDefs
variable {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]

private lemma one_le_degree_of_adj {u v : V} (h : G.Adj u v) : 1 ≤ G.degree u := by
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.one_le_card.mpr ⟨v, (G.mem_neighborFinset u v).mpr h⟩

private lemma card_edgeFinset_le_sq : (#G.edgeFinset : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
  have h2 : (Fintype.card V).choose 2 ≤ Fintype.card V * Fintype.card V := by
    rw [Nat.choose_two_right]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  exact_mod_cast (G.card_edgeFinset_le_card_choose_two.trans h2).trans_eq (sq _).symm

/-- The **edge-weighted sum** $\sum_{uv \in E(G)} w(u, v)$ for symmetric `w : V → V → ℝ`. -/
def symEdgeWeightSum (w : V → V → ℝ) (hw : ∀ u v, w u v = w v u) : ℝ :=
  ∑ e ∈ G.edgeFinset, Sym2.lift ⟨w, hw⟩ e

theorem edgeWeightSum_def (w : V → V → ℝ) (hw : ∀ u v, w u v = w v u) :
    G.symEdgeWeightSum w hw = ∑ e ∈ G.edgeFinset, Sym2.lift ⟨w, hw⟩ e := rfl

/-- The **degree-based additive topological index** $\sum_{uv \in E(G)} w(d_u, d_v)$. -/
def edgeDegreeSum (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) : ℝ :=
  G.symEdgeWeightSum (fun u v ↦ w (G.degree u) (G.degree v)) (fun _ _ ↦ hw _ _)

theorem edgeDegreeSum_def (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    G.edgeDegreeSum w hw =
      G.symEdgeWeightSum (fun u v ↦ w (G.degree u) (G.degree v)) (fun _ _ ↦ hw _ _) := rfl

/-- The **edge-weighted product** $\prod_{uv \in E(G)} w(u, v)$ for symmetric `w`. -/
def edgeWeightProd (w : V → V → ℝ) (hw : ∀ u v, w u v = w v u) : ℝ :=
  ∏ e ∈ G.edgeFinset, Sym2.lift ⟨w, hw⟩ e

theorem edgeWeightProd_def (w : V → V → ℝ) (hw : ∀ u v, w u v = w v u) :
    G.edgeWeightProd w hw = ∏ e ∈ G.edgeFinset, Sym2.lift ⟨w, hw⟩ e := rfl

/-- The **degree-based multiplicative topological index** $\prod_{uv \in E(G)} w(d_u, d_v)$. -/
def edgeDegreeProd (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) : ℝ :=
  G.edgeWeightProd (fun u v ↦ w (G.degree u) (G.degree v)) (fun _ _ ↦ hw _ _)

theorem edgeDegreeProd_def (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    G.edgeDegreeProd w hw =
      G.edgeWeightProd (fun u v ↦ w (G.degree u) (G.degree v)) (fun _ _ ↦ hw _ _) := rfl

private lemma edge_lift_prop {w : V → V → ℝ} {hw : ∀ u v, w u v = w v u}
    {P : ℝ → Prop} (h : ∀ u v, G.Adj u v → P (w u v)) :
    ∀ e ∈ G.edgeFinset, P (Sym2.lift ⟨w, hw⟩ e) := fun e he ↦ by
  induction e using Sym2.ind with | _ u v => exact h u v (G.mem_edgeFinset.mp he)

theorem edgeWeightSum_congr {w₁ w₂ : V → V → ℝ} (hw₁ : ∀ u v, w₁ u v = w₁ v u)
    (hw₂ : ∀ u v, w₂ u v = w₂ v u) (h : ∀ u v, G.Adj u v → w₁ u v = w₂ u v) :
    G.symEdgeWeightSum w₁ hw₁ = G.symEdgeWeightSum w₂ hw₂ :=
  Finset.sum_congr rfl fun e he ↦ by
    induction e using Sym2.ind with | _ u v => exact h u v (G.mem_edgeFinset.mp he)

theorem edgeDegreeSum_congr {w₁ w₂ : ℕ → ℕ → ℝ} (hw₁ : ∀ x y, w₁ x y = w₁ y x)
    (hw₂ : ∀ x y, w₂ x y = w₂ y x)
    (h : ∀ u v, G.Adj u v → w₁ (G.degree u) (G.degree v) = w₂ (G.degree u) (G.degree v)) :
    G.edgeDegreeSum w₁ hw₁ = G.edgeDegreeSum w₂ hw₂ := G.edgeWeightSum_congr _ _ h

theorem edgeWeightProd_congr {w₁ w₂ : V → V → ℝ} (hw₁ : ∀ u v, w₁ u v = w₁ v u)
    (hw₂ : ∀ u v, w₂ u v = w₂ v u) (h : ∀ u v, G.Adj u v → w₁ u v = w₂ u v) :
    G.edgeWeightProd w₁ hw₁ = G.edgeWeightProd w₂ hw₂ :=
  Finset.prod_congr rfl fun e he ↦ by
    induction e using Sym2.ind with | _ u v => exact h u v (G.mem_edgeFinset.mp he)

theorem edgeDegreeProd_congr {w₁ w₂ : ℕ → ℕ → ℝ}
    (hw₁ : ∀ x y, w₁ x y = w₁ y x) (hw₂ : ∀ x y, w₂ x y = w₂ y x)
    (h : ∀ u v, G.Adj u v → w₁ (G.degree u) (G.degree v) = w₂ (G.degree u) (G.degree v)) :
    G.edgeDegreeProd w₁ hw₁ = G.edgeDegreeProd w₂ hw₂ := G.edgeWeightProd_congr _ _ h

@[simp] theorem edgeWeightSum_const (c : ℝ) :
    G.symEdgeWeightSum (fun _ _ ↦ c) (fun _ _ ↦ rfl) = (#G.edgeFinset : ℝ) * c := by
  rw [edgeWeightSum_def, Finset.sum_congr rfl (g := fun _ ↦ c) fun e _ ↦ by
    induction e using Sym2.ind with | _ u v => rfl]
  simp [nsmul_eq_mul]

@[simp] theorem edgeDegreeSum_const (c : ℝ) :
    G.edgeDegreeSum (fun _ _ ↦ c) (fun _ _ ↦ rfl) = (#G.edgeFinset : ℝ) * c :=
  G.edgeWeightSum_const c

@[simp] theorem edgeWeightProd_const (c : ℝ) :
    G.edgeWeightProd (fun _ _ ↦ c) (fun _ _ ↦ rfl) = c ^ #G.edgeFinset := by
  rw [edgeWeightProd_def, Finset.prod_congr rfl (g := fun _ ↦ c) fun e _ ↦ by
    induction e using Sym2.ind with | _ u v => rfl]
  simp

@[simp] theorem edgeDegreeProd_const (c : ℝ) :
    G.edgeDegreeProd (fun _ _ ↦ c) (fun _ _ ↦ rfl) = c ^ #G.edgeFinset :=
  G.edgeWeightProd_const c

theorem edgeWeightSum_add {w₁ w₂ : V → V → ℝ} (hw₁ : ∀ u v, w₁ u v = w₁ v u)
    (hw₂ : ∀ u v, w₂ u v = w₂ v u) :
    G.symEdgeWeightSum (fun u v ↦ w₁ u v + w₂ u v) (fun u v ↦ by rw [hw₁, hw₂]) =
      G.symEdgeWeightSum w₁ hw₁ + G.symEdgeWeightSum w₂ hw₂ := by
  rw [edgeWeightSum_def, edgeWeightSum_def, edgeWeightSum_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ ↦ by induction e using Sym2.ind with | _ u v => rfl

theorem edgeDegreeSum_add {w₁ w₂ : ℕ → ℕ → ℝ} (hw₁ : ∀ x y, w₁ x y = w₁ y x)
    (hw₂ : ∀ x y, w₂ x y = w₂ y x) :
    G.edgeDegreeSum (fun x y ↦ w₁ x y + w₂ x y) (fun x y ↦ by rw [hw₁, hw₂]) =
      G.edgeDegreeSum w₁ hw₁ + G.edgeDegreeSum w₂ hw₂ := G.edgeWeightSum_add _ _

theorem edgeWeightSum_mul_left (c : ℝ) {w : V → V → ℝ} (hw : ∀ u v, w u v = w v u) :
    G.symEdgeWeightSum (fun u v ↦ c * w u v) (fun u v ↦ by rw [hw]) =
      c * G.symEdgeWeightSum w hw := by
  rw [edgeWeightSum_def, edgeWeightSum_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ ↦ by induction e using Sym2.ind with | _ u v => rfl

theorem edgeDegreeSum_mul_left (c : ℝ) {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x) :
    G.edgeDegreeSum (fun x y ↦ c * w x y) (fun x y ↦ by rw [hw]) = c * G.edgeDegreeSum w hw :=
  G.edgeWeightSum_mul_left c _

theorem edgeWeightSum_smul (c : ℝ) {w : V → V → ℝ} (hw : ∀ u v, w u v = w v u) :
    G.symEdgeWeightSum (fun u v ↦ c • w u v) (fun u v ↦ by rw [hw]) =
      c • G.symEdgeWeightSum w hw := G.edgeWeightSum_mul_left c hw

theorem edgeDegreeSum_smul (c : ℝ) {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x) :
    G.edgeDegreeSum (fun x y ↦ c • w x y) (fun x y ↦ by rw [hw]) =
      c • G.edgeDegreeSum w hw := G.edgeDegreeSum_mul_left c hw

theorem edgeWeightProd_mul {w₁ w₂ : V → V → ℝ} (hw₁ : ∀ u v, w₁ u v = w₁ v u)
    (hw₂ : ∀ u v, w₂ u v = w₂ v u) :
    G.edgeWeightProd (fun u v ↦ w₁ u v * w₂ u v) (fun u v ↦ by rw [hw₁, hw₂]) =
      G.edgeWeightProd w₁ hw₁ * G.edgeWeightProd w₂ hw₂ := by
  rw [edgeWeightProd_def, edgeWeightProd_def, edgeWeightProd_def, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun e _ ↦ by induction e using Sym2.ind with | _ u v => rfl

theorem edgeDegreeProd_mul {w₁ w₂ : ℕ → ℕ → ℝ} (hw₁ : ∀ x y, w₁ x y = w₁ y x)
    (hw₂ : ∀ x y, w₂ x y = w₂ y x) :
    G.edgeDegreeProd (fun x y ↦ w₁ x y * w₂ x y) (fun x y ↦ by rw [hw₁, hw₂]) =
      G.edgeDegreeProd w₁ hw₁ * G.edgeDegreeProd w₂ hw₂ := G.edgeWeightProd_mul _ _

theorem edgeWeightProd_mul_left (c : ℝ) {w : V → V → ℝ} (hw : ∀ u v, w u v = w v u) :
    G.edgeWeightProd (fun u v ↦ c * w u v) (fun u v ↦ by rw [hw]) =
      c ^ #G.edgeFinset * G.edgeWeightProd w hw := by
  rw [G.edgeWeightProd_mul (fun _ _ ↦ rfl) hw, G.edgeWeightProd_const c]

theorem edgeDegreeProd_mul_left (c : ℝ) {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x) :
    G.edgeDegreeProd (fun x y ↦ c * w x y) (fun x y ↦ by rw [hw]) =
      c ^ #G.edgeFinset * G.edgeDegreeProd w hw := G.edgeWeightProd_mul_left c _

theorem edgeWeightProd_smul (c : ℝ) {w : V → V → ℝ} (hw : ∀ u v, w u v = w v u) :
    G.edgeWeightProd (fun u v ↦ c • w u v) (fun u v ↦ by rw [hw]) =
      c ^ #G.edgeFinset • G.edgeWeightProd w hw := G.edgeWeightProd_mul_left c hw

theorem edgeDegreeProd_smul (c : ℝ) {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x) :
    G.edgeDegreeProd (fun x y ↦ c • w x y) (fun x y ↦ by rw [hw]) =
      c ^ #G.edgeFinset • G.edgeDegreeProd w hw := G.edgeDegreeProd_mul_left c hw

theorem edgeWeightProd_pow {w : V → V → ℝ} (hw : ∀ u v, w u v = w v u) (k : ℕ) :
    G.edgeWeightProd (fun u v ↦ w u v ^ k) (fun u v ↦ by rw [hw]) =
      G.edgeWeightProd w hw ^ k := by
  rw [edgeWeightProd_def, edgeWeightProd_def, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun e _ ↦ by induction e using Sym2.ind with | _ u v => rfl

theorem edgeDegreeProd_pow {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x) (k : ℕ) :
    G.edgeDegreeProd (fun x y ↦ w x y ^ k) (fun x y ↦ by rw [hw]) =
      G.edgeDegreeProd w hw ^ k := G.edgeWeightProd_pow _ k

/-- Real powers commute with `SimpleGraph.edgeWeightProd` for edgewise nonnegative weights. -/
theorem edgeWeightProd_rpow {w : V → V → ℝ} (hw : ∀ u v, w u v = w v u)
    (hnn : ∀ u v, G.Adj u v → 0 ≤ w u v) (α : ℝ) :
    G.edgeWeightProd (fun u v ↦ w u v ^ α) (fun u v ↦ by rw [hw]) =
      G.edgeWeightProd w hw ^ α := by
  rw [edgeWeightProd_def, edgeWeightProd_def,
    ← finset_prod_rpow G.edgeFinset (G.edge_lift_prop hnn) α]
  exact Finset.prod_congr rfl fun e _ ↦ by induction e using Sym2.ind with | _ u v => rfl

theorem edgeDegreeProd_rpow {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x)
    (hnn : ∀ u v, G.Adj u v → 0 ≤ w (G.degree u) (G.degree v)) (α : ℝ) :
    G.edgeDegreeProd (fun x y ↦ w x y ^ α) (fun x y ↦ by rw [hw]) =
      G.edgeDegreeProd w hw ^ α := G.edgeWeightProd_rpow _ hnn α

/-- Square roots commute with `SimpleGraph.edgeWeightProd` for edgewise nonnegative weights. -/
theorem edgeWeightProd_sqrt {w : V → V → ℝ} (hw : ∀ u v, w u v = w v u)
    (hnn : ∀ u v, G.Adj u v → 0 ≤ w u v) :
    G.edgeWeightProd (fun u v ↦ Real.sqrt (w u v)) (fun u v ↦ by rw [hw]) =
      Real.sqrt (G.edgeWeightProd w hw) := by
  rw [edgeWeightProd_def, edgeWeightProd_def, Real.sqrt_prod G.edgeFinset (G.edge_lift_prop hnn)]
  exact Finset.prod_congr rfl fun e _ ↦ by induction e using Sym2.ind with | _ u v => rfl

theorem edgeDegreeProd_sqrt {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x)
    (hnn : ∀ u v, G.Adj u v → 0 ≤ w (G.degree u) (G.degree v)) :
    G.edgeDegreeProd (fun x y ↦ Real.sqrt (w x y)) (fun x y ↦ by rw [hw]) =
      Real.sqrt (G.edgeDegreeProd w hw) := G.edgeWeightProd_sqrt _ hnn

/-- Exponential bridge: `edgeWeightProd (exp ∘ w) = exp (symEdgeWeightSum w)`. -/
theorem edgeWeightProd_exp (w : V → V → ℝ) (hw : ∀ u v, w u v = w v u) :
    G.edgeWeightProd (fun u v ↦ Real.exp (w u v)) (fun u v ↦ by rw [hw]) =
      Real.exp (G.symEdgeWeightSum w hw) := by
  rw [edgeWeightProd_def, edgeWeightSum_def, Real.exp_sum]
  exact Finset.prod_congr rfl fun e _ ↦ by induction e using Sym2.ind with | _ u v => rfl

theorem edgeDegreeProd_exp (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    G.edgeDegreeProd (fun x y ↦ Real.exp (w x y)) (fun x y ↦ by rw [hw]) =
      Real.exp (G.edgeDegreeSum w hw) := G.edgeWeightProd_exp _ _

theorem edgeWeightSum_nonneg {w : V → V → ℝ} (hw : ∀ u v, w u v = w v u)
    (h : ∀ u v, G.Adj u v → 0 ≤ w u v) : 0 ≤ G.symEdgeWeightSum w hw :=
  Finset.sum_nonneg (G.edge_lift_prop h)

theorem edgeDegreeSum_nonneg {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x)
    (h : ∀ u v, G.Adj u v → 0 ≤ w (G.degree u) (G.degree v)) : 0 ≤ G.edgeDegreeSum w hw :=
  G.edgeWeightSum_nonneg _ h

theorem edgeWeightSum_pos {w : V → V → ℝ} (hw : ∀ u v, w u v = w v u)
    (hne : G.edgeFinset.Nonempty) (h : ∀ u v, G.Adj u v → 0 < w u v) :
    0 < G.symEdgeWeightSum w hw := Finset.sum_pos (G.edge_lift_prop h) hne

theorem edgeDegreeSum_pos {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x)
    (hne : G.edgeFinset.Nonempty) (h : ∀ u v, G.Adj u v → 0 < w (G.degree u) (G.degree v)) :
    0 < G.edgeDegreeSum w hw := G.edgeWeightSum_pos _ hne h

theorem edgeWeightProd_nonneg {w : V → V → ℝ} (hw : ∀ u v, w u v = w v u)
    (h : ∀ u v, G.Adj u v → 0 ≤ w u v) : 0 ≤ G.edgeWeightProd w hw :=
  Finset.prod_nonneg (G.edge_lift_prop h)

theorem edgeDegreeProd_nonneg {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x)
    (h : ∀ u v, G.Adj u v → 0 ≤ w (G.degree u) (G.degree v)) : 0 ≤ G.edgeDegreeProd w hw :=
  G.edgeWeightProd_nonneg _ h

theorem edgeWeightProd_pos {w : V → V → ℝ} (hw : ∀ u v, w u v = w v u)
    (h : ∀ u v, G.Adj u v → 0 < w u v) : 0 < G.edgeWeightProd w hw :=
  Finset.prod_pos (G.edge_lift_prop h)

theorem edgeDegreeProd_pos {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x)
    (h : ∀ u v, G.Adj u v → 0 < w (G.degree u) (G.degree v)) : 0 < G.edgeDegreeProd w hw :=
  G.edgeWeightProd_pos _ h

theorem one_le_edgeWeightProd {w : V → V → ℝ} (hw : ∀ u v, w u v = w v u)
    (h : ∀ u v, G.Adj u v → 1 ≤ w u v) : 1 ≤ G.edgeWeightProd w hw :=
  one_le_prod_real G.edgeFinset (G.edge_lift_prop h)

theorem one_le_edgeDegreeProd {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x)
    (h : ∀ u v, G.Adj u v → 1 ≤ w (G.degree u) (G.degree v)) : 1 ≤ G.edgeDegreeProd w hw :=
  G.one_le_edgeWeightProd _ h

theorem edgeWeightSum_le_edgeWeightSum {w₁ w₂ : V → V → ℝ}
    (hw₁ : ∀ u v, w₁ u v = w₁ v u) (hw₂ : ∀ u v, w₂ u v = w₂ v u)
    (hle : ∀ u v, G.Adj u v → w₁ u v ≤ w₂ u v) :
    G.symEdgeWeightSum w₁ hw₁ ≤ G.symEdgeWeightSum w₂ hw₂ :=
  Finset.sum_le_sum fun e he ↦ by
    induction e using Sym2.ind with | _ u v => exact hle u v (G.mem_edgeFinset.mp he)

theorem edgeDegreeSum_le_edgeDegreeSum {w₁ w₂ : ℕ → ℕ → ℝ}
    (hw₁ : ∀ x y, w₁ x y = w₁ y x) (hw₂ : ∀ x y, w₂ x y = w₂ y x)
    (hle : ∀ u v, G.Adj u v →
      w₁ (G.degree u) (G.degree v) ≤ w₂ (G.degree u) (G.degree v)) :
    G.edgeDegreeSum w₁ hw₁ ≤ G.edgeDegreeSum w₂ hw₂ := G.edgeWeightSum_le_edgeWeightSum _ _ hle

theorem card_mul_le_edgeDegreeSum {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x) {c : ℝ}
    (hle : ∀ u v, G.Adj u v → c ≤ w (G.degree u) (G.degree v)) :
    (#G.edgeFinset : ℝ) * c ≤ G.edgeDegreeSum w hw := by
  simpa using G.edgeDegreeSum_le_edgeDegreeSum (w₁ := fun _ _ ↦ c) (fun _ _ ↦ rfl) hw hle

theorem edgeDegreeSum_le_card_mul {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x) {c : ℝ}
    (hle : ∀ u v, G.Adj u v → w (G.degree u) (G.degree v) ≤ c) :
    G.edgeDegreeSum w hw ≤ (#G.edgeFinset : ℝ) * c := by
  simpa using G.edgeDegreeSum_le_edgeDegreeSum (w₂ := fun _ _ ↦ c) hw (fun _ _ ↦ rfl) hle

theorem edgeWeightProd_le_edgeWeightProd {w₁ w₂ : V → V → ℝ}
    (hw₁ : ∀ u v, w₁ u v = w₁ v u) (hw₂ : ∀ u v, w₂ u v = w₂ v u)
    (hnn : ∀ u v, G.Adj u v → 0 ≤ w₁ u v)
    (hle : ∀ u v, G.Adj u v → w₁ u v ≤ w₂ u v) :
    G.edgeWeightProd w₁ hw₁ ≤ G.edgeWeightProd w₂ hw₂ :=
  prod_le_prod_nonneg G.edgeFinset (G.edge_lift_prop hnn) fun e he ↦ by
    induction e using Sym2.ind with | _ u v => exact hle u v (G.mem_edgeFinset.mp he)

theorem edgeDegreeProd_le_edgeDegreeProd {w₁ w₂ : ℕ → ℕ → ℝ}
    (hw₁ : ∀ x y, w₁ x y = w₁ y x) (hw₂ : ∀ x y, w₂ x y = w₂ y x)
    (hnn : ∀ u v, G.Adj u v → 0 ≤ w₁ (G.degree u) (G.degree v))
    (hle : ∀ u v, G.Adj u v →
      w₁ (G.degree u) (G.degree v) ≤ w₂ (G.degree u) (G.degree v)) :
    G.edgeDegreeProd w₁ hw₁ ≤ G.edgeDegreeProd w₂ hw₂ :=
  G.edgeWeightProd_le_edgeWeightProd _ _ hnn hle

theorem pow_le_edgeDegreeProd {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x) {c : ℝ}
    (hc : 0 ≤ c) (hle : ∀ u v, G.Adj u v → c ≤ w (G.degree u) (G.degree v)) :
    c ^ #G.edgeFinset ≤ G.edgeDegreeProd w hw := by
  simpa using
    G.edgeDegreeProd_le_edgeDegreeProd (w₁ := fun _ _ ↦ c) (fun _ _ ↦ rfl) hw (fun _ _ _ ↦ hc) hle

theorem edgeDegreeProd_le_pow {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x) {c : ℝ}
    (hnn : ∀ u v, G.Adj u v → 0 ≤ w (G.degree u) (G.degree v))
    (hle : ∀ u v, G.Adj u v → w (G.degree u) (G.degree v) ≤ c) :
    G.edgeDegreeProd w hw ≤ c ^ #G.edgeFinset := by
  simpa using G.edgeDegreeProd_le_edgeDegreeProd (w₂ := fun _ _ ↦ c) hw (fun _ _ ↦ rfl) hnn hle

private lemma edgeFinset_eq_empty_of_subsingleton [Subsingleton V] : G.edgeFinset = ∅ := by
  ext e; induction e using Sym2.ind with | _ u v => simp [Subsingleton.elim u v]

theorem edgeWeightSum_eq_zero_of_subsingleton [Subsingleton V] (w : V → V → ℝ)
    (hw : ∀ u v, w u v = w v u) : G.symEdgeWeightSum w hw = 0 := by
  simp [edgeWeightSum_def, G.edgeFinset_eq_empty_of_subsingleton]

theorem edgeDegreeSum_eq_zero_of_subsingleton [Subsingleton V] (w : ℕ → ℕ → ℝ)
    (hw : ∀ x y, w x y = w y x) : G.edgeDegreeSum w hw = 0 :=
  G.edgeWeightSum_eq_zero_of_subsingleton _ _

theorem edgeWeightProd_eq_one_of_subsingleton [Subsingleton V] (w : V → V → ℝ)
    (hw : ∀ u v, w u v = w v u) : G.edgeWeightProd w hw = 1 := by
  simp [edgeWeightProd_def, G.edgeFinset_eq_empty_of_subsingleton]

theorem edgeDegreeProd_eq_one_of_subsingleton [Subsingleton V] (w : ℕ → ℕ → ℝ)
    (hw : ∀ x y, w x y = w y x) : G.edgeDegreeProd w hw = 1 :=
  G.edgeWeightProd_eq_one_of_subsingleton _ _

private lemma dart_edge_fiber_eq_pair [DecidableEq V] {u v : V} (huv : G.Adj u v) :
    (Finset.univ.filter fun d : G.Dart ↦ d.edge = s(u, v)) =
      {⟨(u, v), huv⟩, ⟨(v, u), huv.symm⟩} := by
  ext ⟨⟨a, b⟩, hab⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · intro h
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (h | h)
    · cases h; rfl
    · cases h; exact Sym2.eq_swap

private lemma dart_fst_fiber_card [DecidableEq V] (u : V) :
    #(Finset.univ.filter fun d : G.Dart ↦ d.fst = u) = G.degree u := by
  rw [← G.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun d _ ↦ d.snd)
    (fun d hd ↦ (G.mem_neighborFinset u d.snd).mpr <| by
      have hf : d.fst = u := (Finset.mem_filter.mp hd).2; simpa [hf] using d.adj)
    (fun d₁ hd₁ d₂ hd₂ hsnd ↦ by
      have hf₁ : d₁.fst = u := (Finset.mem_filter.mp hd₁).2
      have hf₂ : d₂.fst = u := (Finset.mem_filter.mp hd₂).2
      rcases d₁ with ⟨⟨a₁, b₁⟩, _⟩; rcases d₂ with ⟨⟨a₂, b₂⟩, _⟩
      change a₁ = u at hf₁; change a₂ = u at hf₂; change b₁ = b₂ at hsnd
      subst hf₁ hf₂ hsnd; rfl)
    (fun v hv ↦ ⟨⟨(u, v), (G.mem_neighborFinset u v).mp hv⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)

/-- **Dart-sum identity**: for any vertex function `f : V → ℝ`,
`∑_{uv ∈ E(G)} (f u + f v) = ∑_{u ∈ V} d_u * f u`. -/
theorem edgeWeightSum_add_eq_sum_degree_mul (f : V → ℝ) :
    G.symEdgeWeightSum (fun u v ↦ f u + f v) (fun _ _ ↦ add_comm _ _) =
      ∑ u : V, (G.degree u : ℝ) * f u := by
  classical
  have h1 : ∑ d : G.Dart, f d.fst =
      G.symEdgeWeightSum (fun u v ↦ f u + f v) (fun _ _ ↦ add_comm _ _) := by
    rw [edgeWeightSum_def, ← Finset.sum_fiberwise_of_maps_to (g := Dart.edge)
      (t := G.edgeFinset) (fun d _ ↦ G.mem_edgeFinset.mpr d.edge_mem)]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with | _ u v =>
      have huv : G.Adj u v := G.mem_edgeFinset.mp he
      have hne : (⟨(u, v), huv⟩ : G.Dart) ≠ ⟨(v, u), huv.symm⟩ := fun h ↦
        G.ne_of_adj huv (congrArg (fun d : G.Dart ↦ d.fst) h)
      rw [G.dart_edge_fiber_eq_pair huv, Finset.sum_pair hne]; rfl
  have h2 : ∑ d : G.Dart, f d.fst = ∑ u : V, (G.degree u : ℝ) * f u := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun d : G.Dart ↦ d.fst)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_congr rfl (fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2]),
      Finset.sum_const, G.dart_fst_fiber_card u, nsmul_eq_mul]
  exact h1.symm.trans h2

theorem edgeDegreeSum_add_eq_sum_degree_mul (f : ℕ → ℝ) :
    G.edgeDegreeSum (fun x y ↦ f x + f y) (fun _ _ ↦ add_comm _ _) =
      ∑ u : V, (G.degree u : ℝ) * f (G.degree u) :=
  G.edgeWeightSum_add_eq_sum_degree_mul (fun u ↦ f (G.degree u))

/-- **Dart-product identity**: for any vertex function `f : V → ℝ` (no sign restriction),
`∏_{uv ∈ E(G)} (f u * f v) = ∏_{u ∈ V} (f u) ^ d_u`. -/
theorem edgeWeightProd_mul_eq_prod_pow (f : V → ℝ) :
    G.edgeWeightProd (fun u v ↦ f u * f v) (fun _ _ ↦ mul_comm _ _) =
      ∏ u : V, f u ^ G.degree u := by
  classical
  have h1 : ∏ d : G.Dart, f d.fst =
      G.edgeWeightProd (fun u v ↦ f u * f v) (fun _ _ ↦ mul_comm _ _) := by
    rw [edgeWeightProd_def, ← Finset.prod_fiberwise_of_maps_to (g := Dart.edge)
      (t := G.edgeFinset) (fun d _ ↦ G.mem_edgeFinset.mpr d.edge_mem)]
    refine Finset.prod_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with | _ u v =>
      have huv : G.Adj u v := G.mem_edgeFinset.mp he
      have hne : (⟨(u, v), huv⟩ : G.Dart) ≠ ⟨(v, u), huv.symm⟩ := fun h ↦
        G.ne_of_adj huv (congrArg (fun d : G.Dart ↦ d.fst) h)
      rw [G.dart_edge_fiber_eq_pair huv, Finset.prod_pair hne]; rfl
  have h2 : ∏ d : G.Dart, f d.fst = ∏ u : V, f u ^ G.degree u := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := fun d : G.Dart ↦ d.fst)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    rw [Finset.prod_congr rfl (fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2]),
      Finset.prod_const, G.dart_fst_fiber_card u]
  exact h1.symm.trans h2

theorem edgeDegreeProd_mul_eq_prod_pow (f : ℕ → ℝ) :
    G.edgeDegreeProd (fun x y ↦ f x * f y) (fun _ _ ↦ mul_comm _ _) =
      ∏ u : V, f (G.degree u) ^ G.degree u :=
  G.edgeWeightProd_mul_eq_prod_pow (fun u ↦ f (G.degree u))

/-- Guarded logarithmic bridge for `SimpleGraph.edgeWeightProd` under edgewise positivity. -/
theorem log_edgeWeightProd {w : V → V → ℝ} (hw : ∀ u v, w u v = w v u)
    (hpos : ∀ u v, G.Adj u v → 0 < w u v) :
    Real.log (G.edgeWeightProd w hw) =
      G.symEdgeWeightSum (fun u v ↦ Real.log (w u v)) (fun u v ↦ by rw [hw]) := by
  rw [edgeWeightProd_def, edgeWeightSum_def, Real.log_prod fun e he ↦ by
    induction e using Sym2.ind with | _ u v => exact (hpos u v (G.mem_edgeFinset.mp he)).ne']
  exact Finset.sum_congr rfl fun e _ ↦ by induction e using Sym2.ind with | _ u v => rfl

/-- Guarded logarithmic bridge for `SimpleGraph.edgeDegreeProd` under edgewise positivity. -/
theorem log_edgeDegreeProd {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x)
    (hpos : ∀ u v, G.Adj u v → 0 < w (G.degree u) (G.degree v)) :
    Real.log (G.edgeDegreeProd w hw) =
      G.edgeDegreeSum (fun x y ↦ Real.log (w x y)) (fun x y ↦ by rw [hw]) :=
  G.log_edgeWeightProd _ hpos

/-- Bridge between `SimpleGraph.degreeTopologicalIndex` and `SimpleGraph.edgeDegreeSum`. -/
theorem degreeTopologicalIndex_eq_edgeDegreeSum (φ : ℝ → ℝ → ℝ) (hφ : ∀ x y, φ x y = φ y x) :
    G.degreeTopologicalIndex φ =
      G.edgeDegreeSum (fun x y ↦ φ (x : ℝ) (y : ℝ)) (fun _ _ ↦ hφ _ _) :=
  G.degreeTopologicalIndex_eq_sum_edgeFinset φ hφ

/-- `[δ, Δ]` lower/upper bounds on `edgeDegreeSum` and `edgeDegreeProd` for monotone kernels. -/
theorem card_mul_minDegree_le_edgeDegreeSum_of_monotone {w : ℕ → ℕ → ℝ}
    (hw : ∀ x y, w x y = w y x) (hmono : ∀ x, Monotone (w x)) :
    (#G.edgeFinset : ℝ) * w G.minDegree G.minDegree ≤ G.edgeDegreeSum w hw :=
  G.card_mul_le_edgeDegreeSum hw fun u v _ ↦
    monotone_symm_pair hw hmono (G.minDegree_le_degree u) (G.minDegree_le_degree v)

theorem edgeDegreeSum_le_card_mul_maxDegree_of_monotone {w : ℕ → ℕ → ℝ}
    (hw : ∀ x y, w x y = w y x) (hmono : ∀ x, Monotone (w x)) :
    G.edgeDegreeSum w hw ≤ (#G.edgeFinset : ℝ) * w G.maxDegree G.maxDegree :=
  G.edgeDegreeSum_le_card_mul hw fun u v _ ↦
    monotone_symm_pair hw hmono (G.degree_le_maxDegree u) (G.degree_le_maxDegree v)

theorem pow_minDegree_le_edgeDegreeProd_of_monotone {w : ℕ → ℕ → ℝ}
    (hw : ∀ x y, w x y = w y x) (h0 : 0 ≤ w G.minDegree G.minDegree)
    (hmono : ∀ x, Monotone (w x)) :
    w G.minDegree G.minDegree ^ #G.edgeFinset ≤ G.edgeDegreeProd w hw :=
  G.pow_le_edgeDegreeProd hw h0 fun u v _ ↦
    monotone_symm_pair hw hmono (G.minDegree_le_degree u) (G.minDegree_le_degree v)

theorem edgeDegreeProd_le_pow_maxDegree_of_monotone {w : ℕ → ℕ → ℝ}
    (hw : ∀ x y, w x y = w y x) (h0 : 0 ≤ w G.minDegree G.minDegree)
    (hmono : ∀ x, Monotone (w x)) :
    G.edgeDegreeProd w hw ≤ w G.maxDegree G.maxDegree ^ #G.edgeFinset :=
  G.edgeDegreeProd_le_pow hw
    (fun u v _ ↦ h0.trans (monotone_symm_pair hw hmono (G.minDegree_le_degree u)
      (G.minDegree_le_degree v)))
    (fun u v _ ↦ monotone_symm_pair hw hmono (G.degree_le_maxDegree u) (G.degree_le_maxDegree v))

end EdgeWeightDefs

section EdgeWeightSpecial
variable {V W : Type*} [Fintype V]

@[simp, grind =] theorem edgeWeightSum_bot (w : V → V → ℝ) (hw : ∀ u v, w u v = w v u) :
    (⊥ : SimpleGraph V).symEdgeWeightSum w hw = 0 :=
  Finset.sum_eq_zero fun e he ↦ by simp [edgeFinset] at he

@[simp, grind =] theorem edgeDegreeSum_bot (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    (⊥ : SimpleGraph V).edgeDegreeSum w hw = 0 := edgeWeightSum_bot _ _

@[simp, grind =] theorem edgeWeightProd_bot (w : V → V → ℝ) (hw : ∀ u v, w u v = w v u) :
    (⊥ : SimpleGraph V).edgeWeightProd w hw = 1 :=
  Finset.prod_eq_one fun e he ↦ by simp [edgeFinset] at he

@[simp, grind =] theorem edgeDegreeProd_bot (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    (⊥ : SimpleGraph V).edgeDegreeProd w hw = 1 := edgeWeightProd_bot _ _

theorem IsRegularOfDegree.edgeDegreeSum_eq {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (h : G.IsRegularOfDegree d) (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    G.edgeDegreeSum w hw = (#G.edgeFinset : ℝ) * w d d :=
  (G.edgeDegreeSum_congr hw (fun _ _ ↦ rfl) fun u v _ ↦ by rw [h u, h v]).trans
    (G.edgeDegreeSum_const _)

theorem IsRegular.edgeDegreeSum_eq_minDegree {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : G.IsRegular) (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    G.edgeDegreeSum w hw = (#G.edgeFinset : ℝ) * w G.minDegree G.minDegree :=
  h.isRegularOfDegree_minDegree.edgeDegreeSum_eq w hw

theorem IsRegularOfDegree.edgeDegreeProd_eq {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (h : G.IsRegularOfDegree d) (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    G.edgeDegreeProd w hw = w d d ^ #G.edgeFinset :=
  (G.edgeDegreeProd_congr hw (fun _ _ ↦ rfl) fun u v _ ↦ by rw [h u, h v]).trans
    (G.edgeDegreeProd_const _)

theorem IsRegular.edgeDegreeProd_eq_minDegree {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : G.IsRegular) (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    G.edgeDegreeProd w hw = w G.minDegree G.minDegree ^ #G.edgeFinset :=
  h.isRegularOfDegree_minDegree.edgeDegreeProd_eq w hw

theorem edgeDegreeSum_top [DecidableEq V] (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    (⊤ : SimpleGraph V).edgeDegreeSum w hw =
      (((Fintype.card V).choose 2 : ℕ) : ℝ) * w (Fintype.card V - 1) (Fintype.card V - 1) := by
  rw [IsRegularOfDegree.top.edgeDegreeSum_eq, card_edgeFinset_top_eq_card_choose_two]

theorem edgeDegreeProd_top [DecidableEq V] (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    (⊤ : SimpleGraph V).edgeDegreeProd w hw =
      w (Fintype.card V - 1) (Fintype.card V - 1) ^ (Fintype.card V).choose 2 := by
  rw [IsRegularOfDegree.top.edgeDegreeProd_eq, card_edgeFinset_top_eq_card_choose_two]

/-- Graph isomorphisms preserve `SimpleGraph.edgeDegreeSum`. -/
theorem Iso.edgeDegreeSum_eq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (w : ℕ → ℕ → ℝ)
    (hw : ∀ x y, w x y = w y x) : G.edgeDegreeSum w hw = H.edgeDegreeSum w hw := by
  refine Finset.sum_bij (fun a _ ↦ Sym2.map e a)
    (fun a ha ↦ H.mem_edgeFinset.mpr <| by
      induction a using Sym2.ind with | _ u v => exact e.map_adj_iff.mpr (G.mem_edgeFinset.mp ha))
    (fun _ _ _ _ h ↦ (Sym2.map.injective e.injective) h)
    (fun b hb ↦ ⟨Sym2.map e.symm b, G.mem_edgeFinset.mpr <| by
      induction b using Sym2.ind with
      | _ u v => exact e.symm.map_adj_iff.mpr (H.mem_edgeFinset.mp hb), by
      induction b using Sym2.ind with | _ u v => simp⟩)
    (fun a _ ↦ by induction a using Sym2.ind with | _ u v => simp [e.degree_eq])

/-- Graph isomorphisms preserve `SimpleGraph.edgeDegreeProd`. -/
theorem Iso.edgeDegreeProd_eq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (w : ℕ → ℕ → ℝ)
    (hw : ∀ x y, w x y = w y x) : G.edgeDegreeProd w hw = H.edgeDegreeProd w hw := by
  refine Finset.prod_bij (fun a _ ↦ Sym2.map e a)
    (fun a ha ↦ H.mem_edgeFinset.mpr <| by
      induction a using Sym2.ind with | _ u v => exact e.map_adj_iff.mpr (G.mem_edgeFinset.mp ha))
    (fun _ _ _ _ h ↦ (Sym2.map.injective e.injective) h)
    (fun b hb ↦ ⟨Sym2.map e.symm b, G.mem_edgeFinset.mpr <| by
      induction b using Sym2.ind with
      | _ u v => exact e.symm.map_adj_iff.mpr (H.mem_edgeFinset.mp hb), by
      induction b using Sym2.ind with | _ u v => simp⟩)
    (fun a _ ↦ by induction a using Sym2.ind with | _ u v => simp [e.degree_eq])

/-- Spanning-subgraph monotonicity of `SimpleGraph.edgeDegreeSum`. -/
theorem edgeDegreeSum_mono {H G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj]
    (hHG : H ≤ G) {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x) (hmono : ∀ x, Monotone (w x))
    (hnn : ∀ u v, G.Adj u v → 0 ≤ w (G.degree u) (G.degree v)) :
    H.edgeDegreeSum w hw ≤ G.edgeDegreeSum w hw := by
  let g : Sym2 V → ℝ := Sym2.lift ⟨fun u v ↦ w (G.degree u) (G.degree v), fun _ _ ↦ hw _ _⟩
  calc H.edgeDegreeSum w hw
      ≤ ∑ e ∈ H.edgeFinset, g e := Finset.sum_le_sum fun e _ ↦ by
        induction e using Sym2.ind with | _ u v =>
          exact monotone_symm_pair hw hmono (H.degree_le_of_le hHG) (H.degree_le_of_le hHG)
    _ ≤ G.edgeDegreeSum w hw := Finset.sum_le_sum_of_subset_of_nonneg (edgeFinset_mono hHG)
        fun e he _ ↦ by
          induction e using Sym2.ind with | _ u v => exact hnn u v (G.mem_edgeFinset.mp he)

/-- Spanning-subgraph monotonicity of `SimpleGraph.edgeDegreeProd`. -/
theorem edgeDegreeProd_mono {H G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj]
    (hHG : H ≤ G) {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x) (hmono : ∀ x, Monotone (w x))
    (hnn : ∀ u v, H.Adj u v → 0 ≤ w (H.degree u) (H.degree v))
    (h1 : ∀ u v, G.Adj u v → 1 ≤ w (G.degree u) (G.degree v)) :
    H.edgeDegreeProd w hw ≤ G.edgeDegreeProd w hw := by
  classical
  let g : Sym2 V → ℝ := Sym2.lift ⟨fun u v ↦ w (G.degree u) (G.degree v), fun _ _ ↦ hw _ _⟩
  calc H.edgeDegreeProd w hw
      ≤ ∏ e ∈ H.edgeFinset, g e := prod_le_prod_nonneg H.edgeFinset (H.edge_lift_prop hnn)
        fun e _ ↦ by
          induction e using Sym2.ind with | _ u v =>
            exact monotone_symm_pair hw hmono (H.degree_le_of_le hHG) (H.degree_le_of_le hHG)
    _ ≤ G.edgeDegreeProd w hw := by
        rw [edgeDegreeProd_def, edgeWeightProd_def, ← Finset.prod_sdiff (edgeFinset_mono hHG)]
        have hH0 : 0 ≤ ∏ e ∈ H.edgeFinset, g e := Finset.prod_nonneg fun e he ↦ by
          induction e using Sym2.ind with
          | _ u v => exact zero_le_one.trans (h1 u v (G.mem_edgeFinset.mp (edgeFinset_mono hHG he)))
        have hS1 : 1 ≤ ∏ e ∈ G.edgeFinset \ H.edgeFinset, g e :=
          one_le_prod_real _ fun e he ↦ by
            induction e using Sym2.ind with
            | _ u v => exact h1 u v (G.mem_edgeFinset.mp (Finset.mem_sdiff.mp he).1)
        exact le_mul_of_one_le_left hH0 hS1

end EdgeWeightSpecial

/-! ### 2. Classical Additive Topological Indices ($M_1, M_2, F, SO$) -/

section AdditiveIndices

private lemma mono_add (x : ℕ) : Monotone fun y : ℕ ↦ (x : ℝ) + (y : ℝ) :=
  fun _ _ hab ↦ add_le_add_right (Nat.cast_le.mpr hab) _

private lemma mono_mul (x : ℕ) : Monotone fun y : ℕ ↦ (x : ℝ) * (y : ℝ) :=
  fun _ _ hab ↦ mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hab) (Nat.cast_nonneg x)

private lemma mono_sq_add_sq (x : ℕ) : Monotone fun y : ℕ ↦ (x : ℝ) ^ 2 + (y : ℝ) ^ 2 :=
  fun a _ hab ↦ add_le_add_right
    (pow_le_pow_left₀ (Nat.cast_nonneg a) (Nat.cast_le.mpr hab) 2) _

private lemma mono_sqrt_sq_add_sq (x : ℕ) :
    Monotone fun y : ℕ ↦ Real.sqrt ((x : ℝ) ^ 2 + (y : ℝ) ^ 2) :=
  fun _ _ hab ↦ Real.sqrt_le_sqrt (mono_sq_add_sq x hab)

private lemma sqrt_sq_add_sq_self (d : ℕ) :
    Real.sqrt ((d : ℝ) ^ 2 + (d : ℝ) ^ 2) = Real.sqrt 2 * (d : ℝ) := by
  rw [← two_mul, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq (Nat.cast_nonneg d)]

section Defs
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The **first Zagreb index** $M_1(G) = \sum_{uv \in E(G)} (d_u + d_v)$. -/
def firstZagrebIndex : ℝ :=
  G.edgeDegreeSum (fun x y ↦ (x : ℝ) + (y : ℝ)) (fun _ _ ↦ add_comm _ _)

theorem firstZagrebIndex_def : G.firstZagrebIndex =
    G.edgeDegreeSum (fun x y ↦ (x : ℝ) + (y : ℝ)) (fun _ _ ↦ add_comm _ _) := rfl

/-- The **second Zagreb index** $M_2(G) = \sum_{uv \in E(G)} d_u d_v$. -/
def secondZagrebIndex : ℝ :=
  G.edgeDegreeSum (fun x y ↦ (x : ℝ) * (y : ℝ)) (fun _ _ ↦ mul_comm _ _)

theorem secondZagrebIndex_def : G.secondZagrebIndex =
    G.edgeDegreeSum (fun x y ↦ (x : ℝ) * (y : ℝ)) (fun _ _ ↦ mul_comm _ _) := rfl

/-- The **forgotten topological index** $F(G) = \sum_{uv \in E(G)} (d_u^2 + d_v^2)$. -/
def forgottenIndex : ℝ :=
  G.edgeDegreeSum (fun x y ↦ (x : ℝ) ^ 2 + (y : ℝ) ^ 2) (fun _ _ ↦ add_comm _ _)

theorem forgottenIndex_def : G.forgottenIndex =
    G.edgeDegreeSum (fun x y ↦ (x : ℝ) ^ 2 + (y : ℝ) ^ 2) (fun _ _ ↦ add_comm _ _) := rfl

/-- The **Sombor index** $SO(G) = \sum_{uv \in E(G)} \sqrt{d_u^2 + d_v^2}$. -/
noncomputable def somborIndex : ℝ :=
  G.edgeDegreeSum (fun x y ↦ Real.sqrt ((x : ℝ) ^ 2 + (y : ℝ) ^ 2))
    (fun _ _ ↦ by rw [add_comm ((_ : ℝ) ^ 2)])

theorem somborIndex_def : G.somborIndex =
    G.edgeDegreeSum (fun x y ↦ Real.sqrt ((x : ℝ) ^ 2 + (y : ℝ) ^ 2))
      (fun _ _ ↦ by rw [add_comm ((_ : ℝ) ^ 2)]) := rfl

@[simp, grind =] theorem firstZagrebIndex_bot : (⊥ : SimpleGraph V).firstZagrebIndex = 0 :=
  edgeDegreeSum_bot _ _

@[simp, grind =] theorem secondZagrebIndex_bot : (⊥ : SimpleGraph V).secondZagrebIndex = 0 :=
  edgeDegreeSum_bot _ _

@[simp, grind =] theorem forgottenIndex_bot : (⊥ : SimpleGraph V).forgottenIndex = 0 :=
  edgeDegreeSum_bot _ _

@[simp, grind =] theorem somborIndex_bot : (⊥ : SimpleGraph V).somborIndex = 0 :=
  edgeDegreeSum_bot _ _

theorem firstZagrebIndex_nonneg : 0 ≤ G.firstZagrebIndex :=
  G.edgeDegreeSum_nonneg _ fun _ _ _ ↦ by positivity

theorem secondZagrebIndex_nonneg : 0 ≤ G.secondZagrebIndex :=
  G.edgeDegreeSum_nonneg _ fun _ _ _ ↦ by positivity

theorem forgottenIndex_nonneg : 0 ≤ G.forgottenIndex :=
  G.edgeDegreeSum_nonneg _ fun _ _ _ ↦ by positivity

theorem somborIndex_nonneg : 0 ≤ G.somborIndex :=
  G.edgeDegreeSum_nonneg _ fun _ _ _ ↦ Real.sqrt_nonneg _

theorem firstZagrebIndex_eq_degreeTopologicalIndex :
    G.firstZagrebIndex = G.degreeTopologicalIndex firstZagrebWeight := by
  rw [G.degreeTopologicalIndex_eq_edgeDegreeSum firstZagrebWeight firstZagrebWeight_comm]
  exact G.edgeDegreeSum_congr _ _ fun _ _ _ ↦ (firstZagrebWeight_def _ _).symm

theorem secondZagrebIndex_eq_degreeTopologicalIndex :
    G.secondZagrebIndex = G.degreeTopologicalIndex secondZagrebWeight := by
  rw [G.degreeTopologicalIndex_eq_edgeDegreeSum secondZagrebWeight secondZagrebWeight_comm]
  exact G.edgeDegreeSum_congr _ _ fun _ _ _ ↦ (secondZagrebWeight_def _ _).symm

theorem somborIndex_eq_degreeTopologicalIndex :
    G.somborIndex = G.degreeTopologicalIndex somborWeight := by
  rw [G.degreeTopologicalIndex_eq_edgeDegreeSum somborWeight somborWeight_comm]
  exact G.edgeDegreeSum_congr _ _ fun _ _ _ ↦ (somborWeight_def _ _).symm

/-- Classical vertex-moment identity $M_1(G) = \sum_{u \in V} d_u^2$. -/
theorem firstZagrebIndex_eq_sum_degree_sq :
    G.firstZagrebIndex = ∑ u : V, (G.degree u : ℝ) ^ 2 := by
  rw [firstZagrebIndex_def, G.edgeDegreeSum_add_eq_sum_degree_mul (fun d ↦ (d : ℝ))]
  exact Finset.sum_congr rfl fun u _ ↦ (sq _).symm

/-- Classical vertex-moment identity $F(G) = \sum_{u \in V} d_u^3$. -/
theorem forgottenIndex_eq_sum_degree_cube :
    G.forgottenIndex = ∑ u : V, (G.degree u : ℝ) ^ 3 := by
  rw [forgottenIndex_def, G.edgeDegreeSum_add_eq_sum_degree_mul (fun d ↦ (d : ℝ) ^ 2)]
  exact Finset.sum_congr rfl fun u _ ↦ by ring

/-- Cauchy–Schwarz lower bound via `SimpleGraph.averageDegree`: $|V|\,\bar{d}(G)^2 \le M_1(G)$. -/
theorem card_mul_averageDegree_sq_le_firstZagrebIndex :
    (Fintype.card V : ℝ) * G.averageDegree ^ 2 ≤ G.firstZagrebIndex := by
  cases isEmpty_or_nonempty V
  · simp [firstZagrebIndex_eq_sum_degree_sq]
  · have hcs : (∑ u : V, (G.degree u : ℝ)) ^ 2 ≤
        (Fintype.card V : ℝ) * ∑ u : V, (G.degree u : ℝ) ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset V))
        (f := fun u ↦ (G.degree u : ℝ))
    rw [← G.averageDegree_mul_card_eq_sum_degrees, ← G.firstZagrebIndex_eq_sum_degree_sq] at hcs
    have hpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    nlinarith

/-- Comparison inequality $SO(G) \le M_1(G)$. -/
theorem somborIndex_le_firstZagrebIndex : G.somborIndex ≤ G.firstZagrebIndex :=
  G.edgeDegreeSum_le_edgeDegreeSum _ _ fun u v _ ↦ Real.sqrt_le_iff.mpr ⟨by positivity, by
    have hu : (0 : ℝ) ≤ G.degree u := Nat.cast_nonneg _
    have hv : (0 : ℝ) ≤ G.degree v := Nat.cast_nonneg _
    nlinarith⟩

/-- Cauchy–Schwarz comparison inequality $M_1(G) \le \sqrt{2}\,SO(G)$. -/
theorem firstZagrebIndex_le_sqrt_two_mul_somborIndex :
    G.firstZagrebIndex ≤ Real.sqrt 2 * G.somborIndex := by
  rw [firstZagrebIndex_def, somborIndex_def, ← G.edgeDegreeSum_mul_left (Real.sqrt 2)]
  refine G.edgeDegreeSum_le_edgeDegreeSum _ _ fun u v _ ↦ ?_
  simpa [firstZagrebWeight_def, somborWeight_def] using
    firstZagrebWeight_le_sqrt_two_mul_somborWeight (Nat.cast_nonneg (G.degree u))
      (Nat.cast_nonneg (G.degree v))

/-- Global polynomial upper bounds: $M_1, SO \le n^3$ and $M_2, F \le n^4$. -/
theorem firstZagrebIndex_le_card_cube : G.firstZagrebIndex ≤ (Fintype.card V : ℝ) ^ 3 := by
  rw [firstZagrebIndex_eq_sum_degree_sq]
  calc ∑ u : V, (G.degree u : ℝ) ^ 2 ≤ ∑ _u : V, (Fintype.card V : ℝ) ^ 2 :=
        Finset.sum_le_sum fun u _ ↦ pow_le_pow_left₀ (Nat.cast_nonneg _)
          (Nat.cast_le.mpr (G.degree_lt_card_verts u).le) 2
    _ = (Fintype.card V : ℝ) ^ 3 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem secondZagrebIndex_le_card_pow_four : G.secondZagrebIndex ≤ (Fintype.card V : ℝ) ^ 4 := by
  calc G.secondZagrebIndex
      ≤ (#G.edgeFinset : ℝ) * ((Fintype.card V : ℝ) * (Fintype.card V : ℝ)) :=
        G.edgeDegreeSum_le_card_mul _ fun u v _ ↦
          mul_le_mul (Nat.cast_le.mpr (G.degree_lt_card_verts u).le)
            (Nat.cast_le.mpr (G.degree_lt_card_verts v).le) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    _ ≤ (Fintype.card V : ℝ) ^ 2 * ((Fintype.card V : ℝ) * (Fintype.card V : ℝ)) :=
        mul_le_mul_of_nonneg_right G.card_edgeFinset_le_sq (by positivity)
    _ = (Fintype.card V : ℝ) ^ 4 := by ring

theorem forgottenIndex_le_card_pow_four : G.forgottenIndex ≤ (Fintype.card V : ℝ) ^ 4 := by
  rw [forgottenIndex_eq_sum_degree_cube]
  calc ∑ u : V, (G.degree u : ℝ) ^ 3 ≤ ∑ _u : V, (Fintype.card V : ℝ) ^ 3 :=
        Finset.sum_le_sum fun u _ ↦ pow_le_pow_left₀ (Nat.cast_nonneg _)
          (Nat.cast_le.mpr (G.degree_lt_card_verts u).le) 3
    _ = (Fintype.card V : ℝ) ^ 4 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem somborIndex_le_card_cube : G.somborIndex ≤ (Fintype.card V : ℝ) ^ 3 :=
  G.somborIndex_le_firstZagrebIndex.trans G.firstZagrebIndex_le_card_cube

theorem card_mul_two_mul_minDegree_le_firstZagrebIndex :
    (#G.edgeFinset : ℝ) * (2 * (G.minDegree : ℝ)) ≤ G.firstZagrebIndex := by
  simpa only [two_mul, firstZagrebIndex_def] using
    G.card_mul_minDegree_le_edgeDegreeSum_of_monotone _ mono_add

theorem firstZagrebIndex_le_card_mul_two_mul_maxDegree :
    G.firstZagrebIndex ≤ (#G.edgeFinset : ℝ) * (2 * (G.maxDegree : ℝ)) := by
  simpa only [two_mul, firstZagrebIndex_def] using
    G.edgeDegreeSum_le_card_mul_maxDegree_of_monotone _ mono_add

theorem card_mul_minDegree_sq_le_secondZagrebIndex :
    (#G.edgeFinset : ℝ) * (G.minDegree : ℝ) ^ 2 ≤ G.secondZagrebIndex := by
  simpa only [sq, secondZagrebIndex_def] using
    G.card_mul_minDegree_le_edgeDegreeSum_of_monotone _ mono_mul

theorem secondZagrebIndex_le_card_mul_maxDegree_sq :
    G.secondZagrebIndex ≤ (#G.edgeFinset : ℝ) * (G.maxDegree : ℝ) ^ 2 := by
  simpa only [sq, secondZagrebIndex_def] using
    G.edgeDegreeSum_le_card_mul_maxDegree_of_monotone _ mono_mul

theorem card_mul_two_mul_minDegree_sq_le_forgottenIndex :
    (#G.edgeFinset : ℝ) * (2 * (G.minDegree : ℝ) ^ 2) ≤ G.forgottenIndex := by
  simpa only [two_mul, forgottenIndex_def] using
    G.card_mul_minDegree_le_edgeDegreeSum_of_monotone _ mono_sq_add_sq

theorem forgottenIndex_le_card_mul_two_mul_maxDegree_sq :
    G.forgottenIndex ≤ (#G.edgeFinset : ℝ) * (2 * (G.maxDegree : ℝ) ^ 2) := by
  simpa only [two_mul, forgottenIndex_def] using
    G.edgeDegreeSum_le_card_mul_maxDegree_of_monotone _ mono_sq_add_sq

theorem card_mul_sqrt_two_mul_minDegree_le_somborIndex :
    (#G.edgeFinset : ℝ) * (Real.sqrt 2 * (G.minDegree : ℝ)) ≤ G.somborIndex := by
  simpa only [sqrt_sq_add_sq_self, somborIndex_def] using
    G.card_mul_minDegree_le_edgeDegreeSum_of_monotone _ mono_sqrt_sq_add_sq

theorem somborIndex_le_card_mul_sqrt_two_mul_maxDegree :
    G.somborIndex ≤ (#G.edgeFinset : ℝ) * (Real.sqrt 2 * (G.maxDegree : ℝ)) := by
  simpa only [sqrt_sq_add_sq_self, somborIndex_def] using
    G.edgeDegreeSum_le_card_mul_maxDegree_of_monotone _ mono_sqrt_sq_add_sq

end Defs

section RegularMonoIso
variable {V W : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem IsRegularOfDegree.firstZagrebIndex_eq {d : ℕ} (h : G.IsRegularOfDegree d) :
    G.firstZagrebIndex = (#G.edgeFinset : ℝ) * (2 * (d : ℝ)) := by
  rw [firstZagrebIndex_def, h.edgeDegreeSum_eq, two_mul]

theorem IsRegularOfDegree.secondZagrebIndex_eq {d : ℕ} (h : G.IsRegularOfDegree d) :
    G.secondZagrebIndex = (#G.edgeFinset : ℝ) * (d : ℝ) ^ 2 := by
  rw [secondZagrebIndex_def, h.edgeDegreeSum_eq, sq]

theorem IsRegularOfDegree.forgottenIndex_eq {d : ℕ} (h : G.IsRegularOfDegree d) :
    G.forgottenIndex = (#G.edgeFinset : ℝ) * (2 * (d : ℝ) ^ 2) := by
  rw [forgottenIndex_def, h.edgeDegreeSum_eq, two_mul]

theorem IsRegularOfDegree.somborIndex_eq {d : ℕ} (h : G.IsRegularOfDegree d) :
    G.somborIndex = (#G.edgeFinset : ℝ) * (Real.sqrt 2 * (d : ℝ)) := by
  rw [somborIndex_def, h.edgeDegreeSum_eq, sqrt_sq_add_sq_self]

theorem IsRegular.firstZagrebIndex_eq_minDegree (h : G.IsRegular) :
    G.firstZagrebIndex = (#G.edgeFinset : ℝ) * (2 * (G.minDegree : ℝ)) :=
  h.isRegularOfDegree_minDegree.firstZagrebIndex_eq

theorem IsRegular.secondZagrebIndex_eq_minDegree (h : G.IsRegular) :
    G.secondZagrebIndex = (#G.edgeFinset : ℝ) * (G.minDegree : ℝ) ^ 2 :=
  h.isRegularOfDegree_minDegree.secondZagrebIndex_eq

theorem IsRegular.forgottenIndex_eq_minDegree (h : G.IsRegular) :
    G.forgottenIndex = (#G.edgeFinset : ℝ) * (2 * (G.minDegree : ℝ) ^ 2) :=
  h.isRegularOfDegree_minDegree.forgottenIndex_eq

theorem IsRegular.somborIndex_eq_minDegree (h : G.IsRegular) :
    G.somborIndex = (#G.edgeFinset : ℝ) * (Real.sqrt 2 * (G.minDegree : ℝ)) :=
  h.isRegularOfDegree_minDegree.somborIndex_eq

theorem firstZagrebIndex_mono {H : SimpleGraph V} [DecidableRel H.Adj] (hHG : H ≤ G) :
    H.firstZagrebIndex ≤ G.firstZagrebIndex :=
  edgeDegreeSum_mono hHG _ mono_add fun _ _ _ ↦ by positivity

theorem secondZagrebIndex_mono {H : SimpleGraph V} [DecidableRel H.Adj] (hHG : H ≤ G) :
    H.secondZagrebIndex ≤ G.secondZagrebIndex :=
  edgeDegreeSum_mono hHG _ mono_mul fun _ _ _ ↦ by positivity

theorem forgottenIndex_mono {H : SimpleGraph V} [DecidableRel H.Adj] (hHG : H ≤ G) :
    H.forgottenIndex ≤ G.forgottenIndex :=
  edgeDegreeSum_mono hHG _ mono_sq_add_sq fun _ _ _ ↦ by positivity

theorem somborIndex_mono {H : SimpleGraph V} [DecidableRel H.Adj] (hHG : H ≤ G) :
    H.somborIndex ≤ G.somborIndex :=
  edgeDegreeSum_mono hHG _ mono_sqrt_sq_add_sq fun _ _ _ ↦ Real.sqrt_nonneg _

theorem firstZagrebIndex_top [DecidableEq V] : (⊤ : SimpleGraph V).firstZagrebIndex =
    (((Fintype.card V).choose 2 : ℕ) : ℝ) * (2 * ((Fintype.card V - 1 : ℕ) : ℝ)) := by
  rw [IsRegularOfDegree.top.firstZagrebIndex_eq, card_edgeFinset_top_eq_card_choose_two]

theorem secondZagrebIndex_top [DecidableEq V] : (⊤ : SimpleGraph V).secondZagrebIndex =
    (((Fintype.card V).choose 2 : ℕ) : ℝ) * ((Fintype.card V - 1 : ℕ) : ℝ) ^ 2 := by
  rw [IsRegularOfDegree.top.secondZagrebIndex_eq, card_edgeFinset_top_eq_card_choose_two]

theorem forgottenIndex_top [DecidableEq V] : (⊤ : SimpleGraph V).forgottenIndex =
    (((Fintype.card V).choose 2 : ℕ) : ℝ) * (2 * ((Fintype.card V - 1 : ℕ) : ℝ) ^ 2) := by
  rw [IsRegularOfDegree.top.forgottenIndex_eq, card_edgeFinset_top_eq_card_choose_two]

theorem somborIndex_top [DecidableEq V] : (⊤ : SimpleGraph V).somborIndex =
    (((Fintype.card V).choose 2 : ℕ) : ℝ) * (Real.sqrt 2 * ((Fintype.card V - 1 : ℕ) : ℝ)) := by
  rw [IsRegularOfDegree.top.somborIndex_eq, card_edgeFinset_top_eq_card_choose_two]

theorem Iso.firstZagrebIndex_eq [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (e : G ≃g H) : G.firstZagrebIndex = H.firstZagrebIndex := e.edgeDegreeSum_eq _ _

theorem Iso.secondZagrebIndex_eq [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (e : G ≃g H) : G.secondZagrebIndex = H.secondZagrebIndex := e.edgeDegreeSum_eq _ _

theorem Iso.forgottenIndex_eq [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (e : G ≃g H) : G.forgottenIndex = H.forgottenIndex := e.edgeDegreeSum_eq _ _

theorem Iso.somborIndex_eq [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (e : G ≃g H) : G.somborIndex = H.somborIndex := e.edgeDegreeSum_eq _ _

end RegularMonoIso
end AdditiveIndices

/-! ### 3. Multiplicative Degree-Based Indices ($\Pi_1^*, \Pi_2, F_\Pi, SO_\Pi$) -/

section MultiplicativeIndices
section Defs
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma adj_deg_ge_one {u v : V} (h : G.Adj u v) :
    (1 : ℝ) ≤ (G.degree u : ℝ) ∧ (1 : ℝ) ≤ (G.degree v : ℝ) :=
  ⟨by exact_mod_cast G.one_le_degree_of_adj h, by exact_mod_cast G.one_le_degree_of_adj h.symm⟩

/-- The **multiplicative first Zagreb index** $\Pi_1^*(G) = \prod_{uv \in E(G)} (d_u + d_v)$. -/
def mulFirstZagrebIndex : ℝ :=
  G.edgeDegreeProd (fun x y ↦ (x : ℝ) + (y : ℝ)) (fun _ _ ↦ add_comm _ _)

theorem mulFirstZagrebIndex_def : G.mulFirstZagrebIndex =
    G.edgeDegreeProd (fun x y ↦ (x : ℝ) + (y : ℝ)) (fun _ _ ↦ add_comm _ _) := rfl

/-- The **multiplicative second Zagreb index** $\Pi_2(G) = \prod_{uv \in E(G)} d_u d_v$. -/
def mulSecondZagrebIndex : ℝ :=
  G.edgeDegreeProd (fun x y ↦ (x : ℝ) * (y : ℝ)) (fun _ _ ↦ mul_comm _ _)

theorem mulSecondZagrebIndex_def : G.mulSecondZagrebIndex =
    G.edgeDegreeProd (fun x y ↦ (x : ℝ) * (y : ℝ)) (fun _ _ ↦ mul_comm _ _) := rfl

/-- The **multiplicative forgotten index** $F_\Pi(G) = \prod_{uv \in E(G)} (d_u^2 + d_v^2)$. -/
def mulForgottenIndex : ℝ :=
  G.edgeDegreeProd (fun x y ↦ (x : ℝ) ^ 2 + (y : ℝ) ^ 2) (fun _ _ ↦ add_comm _ _)

theorem mulForgottenIndex_def : G.mulForgottenIndex =
    G.edgeDegreeProd (fun x y ↦ (x : ℝ) ^ 2 + (y : ℝ) ^ 2) (fun _ _ ↦ add_comm _ _) := rfl

/-- The **multiplicative Sombor index** $SO_\Pi(G) = \prod_{uv \in E(G)} \sqrt{d_u^2 + d_v^2}$. -/
noncomputable def mulSomborIndex : ℝ :=
  G.edgeDegreeProd (fun x y ↦ Real.sqrt ((x : ℝ) ^ 2 + (y : ℝ) ^ 2))
    (fun _ _ ↦ by rw [add_comm ((_ : ℝ) ^ 2)])

theorem mulSomborIndex_def : G.mulSomborIndex =
    G.edgeDegreeProd (fun x y ↦ Real.sqrt ((x : ℝ) ^ 2 + (y : ℝ) ^ 2))
      (fun _ _ ↦ by rw [add_comm ((_ : ℝ) ^ 2)]) := rfl

@[simp, grind =] theorem mulFirstZagrebIndex_bot : (⊥ : SimpleGraph V).mulFirstZagrebIndex = 1 :=
  edgeDegreeProd_bot _ _

@[simp, grind =] theorem mulSecondZagrebIndex_bot : (⊥ : SimpleGraph V).mulSecondZagrebIndex = 1 :=
  edgeDegreeProd_bot _ _

@[simp, grind =] theorem mulForgottenIndex_bot : (⊥ : SimpleGraph V).mulForgottenIndex = 1 :=
  edgeDegreeProd_bot _ _

@[simp, grind =] theorem mulSomborIndex_bot : (⊥ : SimpleGraph V).mulSomborIndex = 1 :=
  edgeDegreeProd_bot _ _

theorem two_pow_le_mulFirstZagrebIndex : (2 : ℝ) ^ #G.edgeFinset ≤ G.mulFirstZagrebIndex :=
  G.pow_le_edgeDegreeProd _ zero_le_two fun _ _ h ↦ by linarith [G.adj_deg_ge_one h]

theorem one_le_mulFirstZagrebIndex : 1 ≤ G.mulFirstZagrebIndex :=
  (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans G.two_pow_le_mulFirstZagrebIndex

theorem mulFirstZagrebIndex_pos : 0 < G.mulFirstZagrebIndex :=
  zero_lt_one.trans_le G.one_le_mulFirstZagrebIndex

theorem mulFirstZagrebIndex_nonneg : 0 ≤ G.mulFirstZagrebIndex := G.mulFirstZagrebIndex_pos.le

theorem one_le_mulSecondZagrebIndex : 1 ≤ G.mulSecondZagrebIndex :=
  G.one_le_edgeDegreeProd _ fun _ _ h ↦
    let ⟨hu, hv⟩ := G.adj_deg_ge_one h; one_le_mul_of_one_le_of_one_le hu hv

theorem mulSecondZagrebIndex_pos : 0 < G.mulSecondZagrebIndex :=
  zero_lt_one.trans_le G.one_le_mulSecondZagrebIndex

theorem mulSecondZagrebIndex_nonneg : 0 ≤ G.mulSecondZagrebIndex := G.mulSecondZagrebIndex_pos.le

theorem two_pow_le_mulForgottenIndex : (2 : ℝ) ^ #G.edgeFinset ≤ G.mulForgottenIndex :=
  G.pow_le_edgeDegreeProd _ zero_le_two fun _ _ h ↦ by
    obtain ⟨hu, hv⟩ := G.adj_deg_ge_one h; nlinarith

theorem one_le_mulForgottenIndex : 1 ≤ G.mulForgottenIndex :=
  (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans G.two_pow_le_mulForgottenIndex

theorem mulForgottenIndex_pos : 0 < G.mulForgottenIndex :=
  zero_lt_one.trans_le G.one_le_mulForgottenIndex

theorem mulForgottenIndex_nonneg : 0 ≤ G.mulForgottenIndex := G.mulForgottenIndex_pos.le

/-- Exact square-root identity $SO_\Pi(G) = \sqrt{F_\Pi(G)}$. -/
theorem mulSomborIndex_eq_sqrt_mulForgottenIndex :
    G.mulSomborIndex = Real.sqrt G.mulForgottenIndex :=
  G.edgeDegreeProd_sqrt _ fun _ _ _ ↦ by positivity

/-- Exact squaring identity $SO_\Pi(G)^2 = F_\Pi(G)$. -/
@[simp, grind =] theorem sq_mulSomborIndex : G.mulSomborIndex ^ 2 = G.mulForgottenIndex := by
  rw [G.mulSomborIndex_eq_sqrt_mulForgottenIndex, Real.sq_sqrt G.mulForgottenIndex_nonneg]

theorem one_le_mulSomborIndex : 1 ≤ G.mulSomborIndex := by
  rw [G.mulSomborIndex_eq_sqrt_mulForgottenIndex]
  exact Real.one_le_sqrt.mpr G.one_le_mulForgottenIndex

theorem mulSomborIndex_pos : 0 < G.mulSomborIndex := zero_lt_one.trans_le G.one_le_mulSomborIndex

theorem mulSomborIndex_nonneg : 0 ≤ G.mulSomborIndex := G.mulSomborIndex_pos.le

/-- Exact vertex-power identity $\Pi_2(G) = \prod_{u \in V} d_u^{d_u}$. -/
theorem mulSecondZagrebIndex_eq_prod_degree_pow_degree :
    G.mulSecondZagrebIndex = ∏ u : V, (G.degree u : ℝ) ^ G.degree u :=
  G.edgeDegreeProd_mul_eq_prod_pow (fun d ↦ (d : ℝ))

/-- Logarithmic bridge $\ln \Pi_1^*(G) = \sum_{uv \in E(G)} \ln(d_u + d_v)$. -/
theorem log_mulFirstZagrebIndex : Real.log G.mulFirstZagrebIndex =
    G.edgeDegreeSum (fun x y ↦ Real.log ((x : ℝ) + (y : ℝ))) (fun _ _ ↦ by rw [add_comm]) :=
  G.log_edgeDegreeProd _ fun _ _ h ↦ by linarith [G.adj_deg_ge_one h]

/-- Logarithmic bridge $\ln \Pi_2(G) = \sum_{uv \in E(G)} \ln(d_u d_v)$. -/
theorem log_mulSecondZagrebIndex : Real.log G.mulSecondZagrebIndex =
    G.edgeDegreeSum (fun x y ↦ Real.log ((x : ℝ) * (y : ℝ))) (fun _ _ ↦ by rw [mul_comm]) :=
  G.log_edgeDegreeProd _ fun _ _ h ↦ by obtain ⟨hu, hv⟩ := G.adj_deg_ge_one h; positivity

/-- Vertex-logarithm identity $\ln \Pi_2(G) = \sum_{u \in V} d_u \ln d_u$. -/
theorem log_mulSecondZagrebIndex_eq_sum_degree_mul_log :
    Real.log G.mulSecondZagrebIndex =
      ∑ u : V, (G.degree u : ℝ) * Real.log (G.degree u : ℝ) := by
  rw [G.mulSecondZagrebIndex_eq_prod_degree_pow_degree, Real.log_prod]
  · exact Finset.sum_congr rfl fun u _ ↦ Real.log_pow _ _
  · intro u _
    rcases Nat.eq_zero_or_pos (G.degree u) with hd | hd
    · simp [hd]
    · exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hd.ne')

/-- Logarithmic bridge $\ln F_\Pi(G) = \sum_{uv \in E(G)} \ln(d_u^2 + d_v^2)$. -/
theorem log_mulForgottenIndex : Real.log G.mulForgottenIndex =
    G.edgeDegreeSum (fun x y ↦ Real.log ((x : ℝ) ^ 2 + (y : ℝ) ^ 2))
      (fun _ _ ↦ by rw [add_comm ((_ : ℝ) ^ 2)]) :=
  G.log_edgeDegreeProd _ fun _ _ h ↦ by obtain ⟨hu, hv⟩ := G.adj_deg_ge_one h; positivity

/-- Logarithmic bridge $\ln SO_\Pi(G) = \sum_{uv \in E(G)} \ln\sqrt{d_u^2 + d_v^2}$. -/
theorem log_mulSomborIndex : Real.log G.mulSomborIndex =
    G.edgeDegreeSum (fun x y ↦ Real.log (Real.sqrt ((x : ℝ) ^ 2 + (y : ℝ) ^ 2)))
      (fun _ _ ↦ by rw [add_comm ((_ : ℝ) ^ 2)]) :=
  G.log_edgeDegreeProd _ fun _ _ h ↦ by obtain ⟨hu, hv⟩ := G.adj_deg_ge_one h; positivity

/-- Half-logarithm identity $\ln SO_\Pi(G) = \tfrac{1}{2} \ln F_\Pi(G)$. -/
theorem log_mulSomborIndex_eq_half_log_mulForgottenIndex :
    Real.log G.mulSomborIndex = Real.log G.mulForgottenIndex / 2 := by
  rw [G.mulSomborIndex_eq_sqrt_mulForgottenIndex, Real.log_sqrt G.mulForgottenIndex_nonneg]

theorem two_mul_minDegree_pow_le_mulFirstZagrebIndex :
    (2 * (G.minDegree : ℝ)) ^ #G.edgeFinset ≤ G.mulFirstZagrebIndex := by
  simpa only [two_mul, mulFirstZagrebIndex_def] using
    G.pow_minDegree_le_edgeDegreeProd_of_monotone _ (by positivity) mono_add

theorem mulFirstZagrebIndex_le_two_mul_maxDegree_pow :
    G.mulFirstZagrebIndex ≤ (2 * (G.maxDegree : ℝ)) ^ #G.edgeFinset := by
  simpa only [two_mul, mulFirstZagrebIndex_def] using
    G.edgeDegreeProd_le_pow_maxDegree_of_monotone _ (by positivity) mono_add

theorem minDegree_pow_two_mul_le_mulSecondZagrebIndex :
    (G.minDegree : ℝ) ^ (2 * #G.edgeFinset) ≤ G.mulSecondZagrebIndex := by
  have h := G.pow_minDegree_le_edgeDegreeProd_of_monotone
    (w := fun x y ↦ (x : ℝ) * (y : ℝ)) (fun _ _ ↦ mul_comm _ _) (by positivity) mono_mul
  rwa [← sq, ← pow_mul] at h

theorem mulSecondZagrebIndex_le_maxDegree_pow_two_mul :
    G.mulSecondZagrebIndex ≤ (G.maxDegree : ℝ) ^ (2 * #G.edgeFinset) := by
  have h := G.edgeDegreeProd_le_pow_maxDegree_of_monotone
    (w := fun x y ↦ (x : ℝ) * (y : ℝ)) (fun _ _ ↦ mul_comm _ _) (by positivity) mono_mul
  rwa [← sq, ← pow_mul] at h

theorem two_mul_minDegree_sq_pow_le_mulForgottenIndex :
    (2 * (G.minDegree : ℝ) ^ 2) ^ #G.edgeFinset ≤ G.mulForgottenIndex := by
  simpa only [two_mul, mulForgottenIndex_def] using
    G.pow_minDegree_le_edgeDegreeProd_of_monotone _ (by positivity) mono_sq_add_sq

theorem mulForgottenIndex_le_two_mul_maxDegree_sq_pow :
    G.mulForgottenIndex ≤ (2 * (G.maxDegree : ℝ) ^ 2) ^ #G.edgeFinset := by
  simpa only [two_mul, mulForgottenIndex_def] using
    G.edgeDegreeProd_le_pow_maxDegree_of_monotone _ (by positivity) mono_sq_add_sq

theorem sqrt_two_mul_minDegree_pow_le_mulSomborIndex :
    (Real.sqrt 2 * (G.minDegree : ℝ)) ^ #G.edgeFinset ≤ G.mulSomborIndex := by
  simpa only [sqrt_sq_add_sq_self, mulSomborIndex_def] using
    G.pow_minDegree_le_edgeDegreeProd_of_monotone _ (by positivity) mono_sqrt_sq_add_sq

theorem mulSomborIndex_le_sqrt_two_mul_maxDegree_pow :
    G.mulSomborIndex ≤ (Real.sqrt 2 * (G.maxDegree : ℝ)) ^ #G.edgeFinset := by
  simpa only [sqrt_sq_add_sq_self, mulSomborIndex_def] using
    G.edgeDegreeProd_le_pow_maxDegree_of_monotone _ (by positivity) mono_sqrt_sq_add_sq

theorem card_mul_log_two_mul_minDegree_le_log_mulFirstZagrebIndex (hδ : 0 < G.minDegree) :
    (#G.edgeFinset : ℝ) * Real.log (2 * (G.minDegree : ℝ)) ≤ Real.log G.mulFirstZagrebIndex :=
  le_log_pow_helper (mul_pos zero_lt_two (Nat.cast_pos.mpr hδ))
    G.two_mul_minDegree_pow_le_mulFirstZagrebIndex

theorem log_mulFirstZagrebIndex_le_card_mul_log_two_mul_maxDegree (hΔ : 0 < G.maxDegree) :
    Real.log G.mulFirstZagrebIndex ≤ (#G.edgeFinset : ℝ) * Real.log (2 * (G.maxDegree : ℝ)) :=
  log_pow_le_helper G.mulFirstZagrebIndex_pos (mul_pos zero_lt_two (Nat.cast_pos.mpr hΔ))
    G.mulFirstZagrebIndex_le_two_mul_maxDegree_pow

theorem two_mul_card_mul_log_minDegree_le_log_mulSecondZagrebIndex (hδ : 0 < G.minDegree) :
    2 * (#G.edgeFinset : ℝ) * Real.log (G.minDegree : ℝ) ≤ Real.log G.mulSecondZagrebIndex := by
  simpa [Nat.cast_mul, Nat.cast_ofNat] using
    le_log_pow_helper (Nat.cast_pos.mpr hδ) G.minDegree_pow_two_mul_le_mulSecondZagrebIndex

theorem log_mulSecondZagrebIndex_le_two_mul_card_mul_log_maxDegree (hΔ : 0 < G.maxDegree) :
    Real.log G.mulSecondZagrebIndex ≤ 2 * (#G.edgeFinset : ℝ) * Real.log (G.maxDegree : ℝ) := by
  simpa [Nat.cast_mul, Nat.cast_ofNat] using
    log_pow_le_helper G.mulSecondZagrebIndex_pos (Nat.cast_pos.mpr hΔ)
      G.mulSecondZagrebIndex_le_maxDegree_pow_two_mul

theorem card_mul_log_two_mul_minDegree_sq_le_log_mulForgottenIndex (hδ : 0 < G.minDegree) :
    (#G.edgeFinset : ℝ) * Real.log (2 * (G.minDegree : ℝ) ^ 2) ≤
      Real.log G.mulForgottenIndex :=
  le_log_pow_helper (mul_pos zero_lt_two (sq_pos_of_pos (Nat.cast_pos.mpr hδ)))
    G.two_mul_minDegree_sq_pow_le_mulForgottenIndex

theorem log_mulForgottenIndex_le_card_mul_log_two_mul_maxDegree_sq (hΔ : 0 < G.maxDegree) :
    Real.log G.mulForgottenIndex ≤
      (#G.edgeFinset : ℝ) * Real.log (2 * (G.maxDegree : ℝ) ^ 2) :=
  log_pow_le_helper G.mulForgottenIndex_pos
    (mul_pos zero_lt_two (sq_pos_of_pos (Nat.cast_pos.mpr hΔ)))
    G.mulForgottenIndex_le_two_mul_maxDegree_sq_pow

theorem card_mul_log_sqrt_two_mul_minDegree_le_log_mulSomborIndex (hδ : 0 < G.minDegree) :
    (#G.edgeFinset : ℝ) * Real.log (Real.sqrt 2 * (G.minDegree : ℝ)) ≤
      Real.log G.mulSomborIndex :=
  le_log_pow_helper (mul_pos (Real.sqrt_pos.mpr zero_lt_two) (Nat.cast_pos.mpr hδ))
    G.sqrt_two_mul_minDegree_pow_le_mulSomborIndex

theorem log_mulSomborIndex_le_card_mul_log_sqrt_two_mul_maxDegree (hΔ : 0 < G.maxDegree) :
    Real.log G.mulSomborIndex ≤
      (#G.edgeFinset : ℝ) * Real.log (Real.sqrt 2 * (G.maxDegree : ℝ)) :=
  log_pow_le_helper G.mulSomborIndex_pos
    (mul_pos (Real.sqrt_pos.mpr zero_lt_two) (Nat.cast_pos.mpr hΔ))
    G.mulSomborIndex_le_sqrt_two_mul_maxDegree_pow

end Defs

section RegularMonoIso
variable {V W : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem mulFirstZagrebIndex_mono {H : SimpleGraph V} [DecidableRel H.Adj] (hHG : H ≤ G) :
    H.mulFirstZagrebIndex ≤ G.mulFirstZagrebIndex :=
  edgeDegreeProd_mono hHG _ mono_add (fun _ _ _ ↦ by positivity)
    (fun _ _ h ↦ by linarith [G.adj_deg_ge_one h])

theorem log_mulFirstZagrebIndex_mono {H : SimpleGraph V} [DecidableRel H.Adj] (hHG : H ≤ G) :
    Real.log H.mulFirstZagrebIndex ≤ Real.log G.mulFirstZagrebIndex :=
  Real.log_le_log H.mulFirstZagrebIndex_pos (mulFirstZagrebIndex_mono hHG)

theorem mulSecondZagrebIndex_mono {H : SimpleGraph V} [DecidableRel H.Adj] (hHG : H ≤ G) :
    H.mulSecondZagrebIndex ≤ G.mulSecondZagrebIndex :=
  edgeDegreeProd_mono hHG _ mono_mul (fun _ _ _ ↦ by positivity)
    (fun _ _ h ↦ let ⟨hu, hv⟩ := G.adj_deg_ge_one h; one_le_mul_of_one_le_of_one_le hu hv)

theorem log_mulSecondZagrebIndex_mono {H : SimpleGraph V} [DecidableRel H.Adj] (hHG : H ≤ G) :
    Real.log H.mulSecondZagrebIndex ≤ Real.log G.mulSecondZagrebIndex :=
  Real.log_le_log H.mulSecondZagrebIndex_pos (mulSecondZagrebIndex_mono hHG)

theorem mulForgottenIndex_mono {H : SimpleGraph V} [DecidableRel H.Adj] (hHG : H ≤ G) :
    H.mulForgottenIndex ≤ G.mulForgottenIndex :=
  edgeDegreeProd_mono hHG _ mono_sq_add_sq (fun _ _ _ ↦ by positivity)
    (fun _ _ h ↦ by obtain ⟨hu, hv⟩ := G.adj_deg_ge_one h; nlinarith)

theorem log_mulForgottenIndex_mono {H : SimpleGraph V} [DecidableRel H.Adj] (hHG : H ≤ G) :
    Real.log H.mulForgottenIndex ≤ Real.log G.mulForgottenIndex :=
  Real.log_le_log H.mulForgottenIndex_pos (mulForgottenIndex_mono hHG)

theorem mulSomborIndex_mono {H : SimpleGraph V} [DecidableRel H.Adj] (hHG : H ≤ G) :
    H.mulSomborIndex ≤ G.mulSomborIndex := by
  rw [H.mulSomborIndex_eq_sqrt_mulForgottenIndex, G.mulSomborIndex_eq_sqrt_mulForgottenIndex]
  exact Real.sqrt_le_sqrt (mulForgottenIndex_mono hHG)

theorem log_mulSomborIndex_mono {H : SimpleGraph V} [DecidableRel H.Adj] (hHG : H ≤ G) :
    Real.log H.mulSomborIndex ≤ Real.log G.mulSomborIndex :=
  Real.log_le_log H.mulSomborIndex_pos (mulSomborIndex_mono hHG)

theorem Iso.mulFirstZagrebIndex_eq [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (e : G ≃g H) : G.mulFirstZagrebIndex = H.mulFirstZagrebIndex := e.edgeDegreeProd_eq _ _

theorem Iso.mulSecondZagrebIndex_eq [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (e : G ≃g H) : G.mulSecondZagrebIndex = H.mulSecondZagrebIndex := e.edgeDegreeProd_eq _ _

theorem Iso.mulForgottenIndex_eq [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (e : G ≃g H) : G.mulForgottenIndex = H.mulForgottenIndex := e.edgeDegreeProd_eq _ _

theorem Iso.mulSomborIndex_eq [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (e : G ≃g H) : G.mulSomborIndex = H.mulSomborIndex := e.edgeDegreeProd_eq _ _

theorem IsRegularOfDegree.mulFirstZagrebIndex_eq {d : ℕ} (h : G.IsRegularOfDegree d) :
    G.mulFirstZagrebIndex = (2 * (d : ℝ)) ^ #G.edgeFinset := by
  rw [mulFirstZagrebIndex_def, h.edgeDegreeProd_eq, two_mul]

theorem IsRegularOfDegree.mulSecondZagrebIndex_eq {d : ℕ} (h : G.IsRegularOfDegree d) :
    G.mulSecondZagrebIndex = (d : ℝ) ^ (2 * #G.edgeFinset) := by
  rw [mulSecondZagrebIndex_def, h.edgeDegreeProd_eq, ← sq, ← pow_mul]

theorem IsRegularOfDegree.mulForgottenIndex_eq {d : ℕ} (h : G.IsRegularOfDegree d) :
    G.mulForgottenIndex = (2 * (d : ℝ) ^ 2) ^ #G.edgeFinset := by
  rw [mulForgottenIndex_def, h.edgeDegreeProd_eq, two_mul]

theorem IsRegularOfDegree.mulSomborIndex_eq {d : ℕ} (h : G.IsRegularOfDegree d) :
    G.mulSomborIndex = (Real.sqrt 2 * (d : ℝ)) ^ #G.edgeFinset := by
  rw [mulSomborIndex_def, h.edgeDegreeProd_eq, sqrt_sq_add_sq_self]

theorem IsRegular.mulFirstZagrebIndex_eq_minDegree (h : G.IsRegular) :
    G.mulFirstZagrebIndex = (2 * (G.minDegree : ℝ)) ^ #G.edgeFinset :=
  h.isRegularOfDegree_minDegree.mulFirstZagrebIndex_eq

theorem IsRegular.mulSecondZagrebIndex_eq_minDegree (h : G.IsRegular) :
    G.mulSecondZagrebIndex = (G.minDegree : ℝ) ^ (2 * #G.edgeFinset) :=
  h.isRegularOfDegree_minDegree.mulSecondZagrebIndex_eq

theorem IsRegular.mulForgottenIndex_eq_minDegree (h : G.IsRegular) :
    G.mulForgottenIndex = (2 * (G.minDegree : ℝ) ^ 2) ^ #G.edgeFinset :=
  h.isRegularOfDegree_minDegree.mulForgottenIndex_eq

theorem IsRegular.mulSomborIndex_eq_minDegree (h : G.IsRegular) :
    G.mulSomborIndex = (Real.sqrt 2 * (G.minDegree : ℝ)) ^ #G.edgeFinset :=
  h.isRegularOfDegree_minDegree.mulSomborIndex_eq

theorem mulFirstZagrebIndex_top [DecidableEq V] : (⊤ : SimpleGraph V).mulFirstZagrebIndex =
    (2 * ((Fintype.card V - 1 : ℕ) : ℝ)) ^ (Fintype.card V).choose 2 := by
  rw [IsRegularOfDegree.top.mulFirstZagrebIndex_eq, card_edgeFinset_top_eq_card_choose_two]

theorem mulSecondZagrebIndex_top [DecidableEq V] : (⊤ : SimpleGraph V).mulSecondZagrebIndex =
    ((Fintype.card V - 1 : ℕ) : ℝ) ^ (2 * (Fintype.card V).choose 2) := by
  rw [IsRegularOfDegree.top.mulSecondZagrebIndex_eq, card_edgeFinset_top_eq_card_choose_two]

theorem mulForgottenIndex_top [DecidableEq V] : (⊤ : SimpleGraph V).mulForgottenIndex =
    (2 * ((Fintype.card V - 1 : ℕ) : ℝ) ^ 2) ^ (Fintype.card V).choose 2 := by
  rw [IsRegularOfDegree.top.mulForgottenIndex_eq, card_edgeFinset_top_eq_card_choose_two]

theorem mulSomborIndex_top [DecidableEq V] : (⊤ : SimpleGraph V).mulSomborIndex =
    (Real.sqrt 2 * ((Fintype.card V - 1 : ℕ) : ℝ)) ^ (Fintype.card V).choose 2 := by
  rw [IsRegularOfDegree.top.mulSomborIndex_eq, card_edgeFinset_top_eq_card_choose_two]

end RegularMonoIso
end MultiplicativeIndices

/-! ### 4. Concrete `[Nontrivial]` Witnesses on `Fin 3` -/

section Witnesses

/-- Positive non-vacuity witness: the complete graph $K_3$ on `Fin 3` is regular. -/
theorem isRegular_top_fin_three : (⊤ : SimpleGraph (Fin 3)).IsRegular := isRegular_top

/-- Negative witness: the single-edge graph on `Fin 3` with edge `{0, 1}` is not regular. -/
theorem not_isRegular_single_edge_fin_three :
    ¬ (SimpleGraph.fromEdgeSet ({s((0 : Fin 3), 1)} : Set (Sym2 (Fin 3)))).IsRegular := by
  classical
  rintro ⟨d, hd⟩
  have h0 : (SimpleGraph.fromEdgeSet ({s((0 : Fin 3), 1)} : Set (Sym2 (Fin 3)))).degree 0 = 1 := by
    decide
  have h2 : (SimpleGraph.fromEdgeSet ({s((0 : Fin 3), 1)} : Set (Sym2 (Fin 3)))).degree 2 = 0 := by
    decide
  have e0 := hd 0; have e2 := hd 2; omega

theorem firstZagrebIndex_top_fin_three : (⊤ : SimpleGraph (Fin 3)).firstZagrebIndex = 12 := by
  rw [firstZagrebIndex_top]; norm_num

theorem secondZagrebIndex_top_fin_three : (⊤ : SimpleGraph (Fin 3)).secondZagrebIndex = 12 := by
  rw [secondZagrebIndex_top]; norm_num

theorem forgottenIndex_top_fin_three : (⊤ : SimpleGraph (Fin 3)).forgottenIndex = 24 := by
  rw [forgottenIndex_top]; norm_num

theorem somborIndex_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).somborIndex = 6 * Real.sqrt 2 := by
  rw [somborIndex_top]; norm_num; ring

theorem mulFirstZagrebIndex_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).mulFirstZagrebIndex = 64 := by
  rw [mulFirstZagrebIndex_top]; norm_num

theorem mulSecondZagrebIndex_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).mulSecondZagrebIndex = 64 := by
  rw [mulSecondZagrebIndex_top]; norm_num

theorem mulForgottenIndex_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).mulForgottenIndex = 512 := by
  rw [mulForgottenIndex_top]; norm_num

theorem mulSomborIndex_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).mulSomborIndex = 16 * Real.sqrt 2 := by
  rw [mulSomborIndex_top]
  have hch : (Fintype.card (Fin 3)).choose 2 = 3 := by decide
  have hc : Fintype.card (Fin 3) - 1 = 2 := by decide
  rw [hch, hc, Nat.cast_ofNat, mul_pow, pow_succ, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- Edgeless `Fin 3` witnesses for all eight additive and multiplicative indices. -/
theorem indices_bot_fin_three :
    (⊥ : SimpleGraph (Fin 3)).firstZagrebIndex = 0 ∧
      (⊥ : SimpleGraph (Fin 3)).secondZagrebIndex = 0 ∧
      (⊥ : SimpleGraph (Fin 3)).forgottenIndex = 0 ∧
      (⊥ : SimpleGraph (Fin 3)).somborIndex = 0 ∧
      (⊥ : SimpleGraph (Fin 3)).mulFirstZagrebIndex = 1 ∧
      (⊥ : SimpleGraph (Fin 3)).mulSecondZagrebIndex = 1 ∧
      (⊥ : SimpleGraph (Fin 3)).mulForgottenIndex = 1 ∧
      (⊥ : SimpleGraph (Fin 3)).mulSomborIndex = 1 := by simp

end Witnesses

end SimpleGraph
