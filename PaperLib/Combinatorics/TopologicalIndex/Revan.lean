/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.TopologicalIndex.Degree
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Revan Vertex Degrees and Revan Topological Indices

Theory (under standard Lean axioms) of Revan vertex degrees, average Revan degree, general
edge-weighted additive and
multiplicative Revan functionals, and the classical Revan topological indices on finite simple
graphs `G : SimpleGraph V` (`[Fintype V] [DecidableRel G.Adj]`):

1. **Revan vertex degree and average Revan degree**: `SimpleGraph.revanDegree`
   ($r_u = \Delta + \delta - d_u$) with non-truncation guards (`revanDegree_add_degree`,
   `revanDegree_cast`), `[δ, Δ]` bounds, `⊥`/`⊤`/regular/`starGraph` evaluations, `Iso` invariance,
   handshaking sums, complement duality (`maxDegree_compl_add_minDegree`,
   `minDegree_compl_add_maxDegree`, `revanDegree_compl_add_revanDegree`), and
   `SimpleGraph.averageRevanDegree` ($\bar{r}(G)$).
2. **General edge Revan sums and products**: `SimpleGraph.edgeRevanSum` and
   `SimpleGraph.edgeRevanProd`, with algebraic/order APIs, dart-fiber vertex-sum and vertex-product
   identities, guarded logarithmic and exponential bridges, `[δ, Δ]` bounds for monotone kernels,
   `⊥`/`⊤`/regular/`starGraph` formulas, and `Iso` invariance.
3. **Additive Revan indices**: `SimpleGraph.firstRevanIndex` ($R_1$),
   `SimpleGraph.secondRevanIndex` ($R_2$), `SimpleGraph.forgottenRevanIndex` ($FR$), and
   `SimpleGraph.revanSomborIndex` ($RSO$), with vertex-sum identities, Zagreb–Revan conservation
   $R_1 + M_1 = 2|E|(\Delta + \delta)$, comparisons ($RSO \le R_1 \le \sqrt{2}\,RSO$), `[δ, Δ]`
   bounds, polynomial bounds ($R_1, RSO \le n^3$; $R_2, FR \le n^4$), regular/`⊤`/`starGraph`
   formulas, and `Iso` invariance.
4. **Multiplicative Revan indices**: `SimpleGraph.mulFirstRevanIndex` ($R_{1\Pi}$),
   `SimpleGraph.mulSecondRevanIndex` ($R_{2\Pi}$), `SimpleGraph.mulForgottenRevanIndex` ($FR_\Pi$),
   and `SimpleGraph.mulRevanSomborIndex` ($RSO_\Pi$), with $RSO_\Pi = \sqrt{FR_\Pi}$,
   $RSO_\Pi^2 = FR_\Pi$, $\ln RSO_\Pi = \tfrac{1}{2}\ln FR_\Pi$, $R_{2\Pi} = \prod r_u^{d_u}$,
   AM–GM $4^{|E|} R_{2\Pi} \le R_{1\Pi}^2$, zero-Revan-degree vanishing criteria, positivity under
   $1 \le \delta(G)$ and on finite connected graphs, guarded logarithmic bridges and `[δ, Δ]`
   bounds, unconditional nonnegativity of $\ln RX_\Pi(G)$ and global cubic bounds on
   $|\ln RX_\Pi(G)|$, regular/`⊤`/`starGraph` formulas, and `Iso` invariance.
5. **Concrete `[Nontrivial]` witnesses**: disconnected single-edge vanishing on `Fin 3`, $P_3$
   (`pathGraph 3`) vertex-moment separations, and $2$-regular ratio separation comparing $K_3$ and
   $C_4$ (`cycleGraph 4`).

## Main declarations

- `SimpleGraph.revanDegree`, `SimpleGraph.revanDegree_add_degree`, `SimpleGraph.revanDegree_cast`,
  `SimpleGraph.Iso.revanDegree_eq`, `SimpleGraph.sum_revanDegree_eq`,
  `SimpleGraph.maxDegree_compl_add_minDegree`, `SimpleGraph.minDegree_compl_add_maxDegree`,
  `SimpleGraph.revanDegree_compl_add_revanDegree`, `SimpleGraph.averageRevanDegree`,
  `SimpleGraph.averageRevanDegree_eq_maxDegree_add_minDegree_sub_averageDegree`,
  `SimpleGraph.averageRevanDegree_compl_add_averageRevanDegree`.
- `SimpleGraph.edgeRevanSum`, `SimpleGraph.edgeRevanProd`,
  `SimpleGraph.edgeRevanSum_add_eq_sum_degree_mul`, `SimpleGraph.edgeRevanProd_mul_eq_prod_pow`,
  `SimpleGraph.log_edgeRevanProd`, `SimpleGraph.edgeRevanSum_starGraph`,
  `SimpleGraph.edgeRevanProd_starGraph`, `SimpleGraph.Iso.edgeRevanSum_eq`,
  `SimpleGraph.Iso.edgeRevanProd_eq`.
- `SimpleGraph.firstRevanIndex`, `SimpleGraph.secondRevanIndex`,
  `SimpleGraph.forgottenRevanIndex`, `SimpleGraph.revanSomborIndex`,
  `SimpleGraph.firstRevanIndex_eq_sum_degree_mul_revanDegree`,
  `SimpleGraph.forgottenRevanIndex_eq_sum_degree_mul_revanDegree_sq`,
  `SimpleGraph.firstRevanIndex_add_firstZagrebIndex`,
  `SimpleGraph.revanSomborIndex_le_firstRevanIndex`,
  `SimpleGraph.firstRevanIndex_le_sqrt_two_mul_revanSomborIndex`.
- `SimpleGraph.mulFirstRevanIndex`, `SimpleGraph.mulSecondRevanIndex`,
  `SimpleGraph.mulForgottenRevanIndex`, `SimpleGraph.mulRevanSomborIndex`,
  `SimpleGraph.mulRevanSomborIndex_eq_sqrt_mulForgottenRevanIndex`,
  `SimpleGraph.sq_mulRevanSomborIndex`,
  `SimpleGraph.mulSecondRevanIndex_eq_prod_revanDegree_pow_degree`,
  `SimpleGraph.four_pow_mul_mulSecondRevanIndex_le_sq_mulFirstRevanIndex`,
  `SimpleGraph.Connected.one_le_mulFirstRevanIndex`,
  `SimpleGraph.Connected.one_le_mulSecondRevanIndex`,
  `SimpleGraph.Connected.one_le_mulForgottenRevanIndex`,
  `SimpleGraph.Connected.one_le_mulRevanSomborIndex`,
  `SimpleGraph.log_mulFirstRevanIndex_of_one_le_minDegree`,
  `SimpleGraph.log_mulSecondRevanIndex_eq_sum_degree_mul_log_of_one_le_minDegree`,
  `SimpleGraph.abs_log_mulFirstRevanIndex_le_card_cube`,
  `SimpleGraph.abs_log_mulSecondRevanIndex_le_card_cube`,
  `SimpleGraph.abs_log_mulForgottenRevanIndex_le_two_mul_card_cube`,
  `SimpleGraph.abs_log_mulRevanSomborIndex_le_card_cube`.
- `SimpleGraph.exists_nonempty_edgeFinset_mulRevanIndices_eq_zero_fin3`,
  `SimpleGraph.firstRevanIndex_pathGraph_three_ne_sum_revanDegree_sq`,
  `SimpleGraph.forgottenRevanIndex_pathGraph_three_ne_sum_revanDegree_cube`,
  `SimpleGraph.mulSecondRevanIndex_pathGraph_three_ne_prod_revanDegree_pow_revanDegree`,
  `SimpleGraph.mulFirstRevanIndex_div_card_ne_of_two_regular`.
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 0. Shared Private Helpers -/

section RevanHelpers
private lemma revan_mono_symm {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x)
    (hmono : ∀ x, Monotone (w x)) {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    w a₁ b₁ ≤ w a₂ b₂ := by
  calc w a₁ b₁ ≤ w a₁ b₂ := hmono a₁ hb
    _ = w b₂ a₁ := hw a₁ b₂
    _ ≤ w b₂ a₂ := hmono b₂ ha
    _ = w a₂ b₂ := hw b₂ a₂
private lemma revan_mono_add (x : ℕ) : Monotone fun y : ℕ ↦ (x : ℝ) + (y : ℝ) :=
  fun _ _ hab ↦ add_le_add_right (Nat.cast_le.mpr hab) _
private lemma revan_mono_mul (x : ℕ) : Monotone fun y : ℕ ↦ (x : ℝ) * (y : ℝ) :=
  fun _ _ hab ↦ mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hab) (Nat.cast_nonneg x)
private lemma revan_mono_sq_add_sq (x : ℕ) : Monotone fun y : ℕ ↦ (x : ℝ) ^ 2 + (y : ℝ) ^ 2 :=
  fun a _ hab ↦ add_le_add_right
    (pow_le_pow_left₀ (Nat.cast_nonneg a) (Nat.cast_le.mpr hab) 2) _
private lemma revan_mono_sqrt_sq_add_sq (x : ℕ) :
    Monotone fun y : ℕ ↦ Real.sqrt ((x : ℝ) ^ 2 + (y : ℝ) ^ 2) :=
  fun _ _ hab ↦ Real.sqrt_le_sqrt (revan_mono_sq_add_sq x hab)
private lemma revan_sqrt_sq_add_sq_self (d : ℕ) :
    Real.sqrt ((d : ℝ) ^ 2 + (d : ℝ) ^ 2) = Real.sqrt 2 * (d : ℝ) := by
  rw [← two_mul, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq (Nat.cast_nonneg d)]
private lemma revan_log_pow_le {a b : ℝ} {n : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a ≤ b ^ n) :
    Real.log a ≤ (n : ℝ) * Real.log b := by
  simpa [Real.log_pow] using (Real.log_le_log_iff ha (pow_pos hb n)).mpr h
private lemma revan_le_log_pow {a b : ℝ} {n : ℕ} (ha : 0 < a) (h : a ^ n ≤ b) :
    (n : ℝ) * Real.log a ≤ Real.log b := by
  simpa [Real.log_pow] using Real.log_le_log (pow_pos ha n) h
private lemma revan_card_edgeFinset_le_half_sq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : (#G.edgeFinset : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 2 := by
  have h2 : 2 * #G.edgeFinset ≤ Fintype.card V * Fintype.card V := by
    have hch := G.card_edgeFinset_le_card_choose_two
    rw [Nat.choose_two_right] at hch
    exact (Nat.mul_le_mul_left 2 hch).trans <|
      (Nat.mul_div_le _ 2).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
  have h2r : (2 : ℝ) * (#G.edgeFinset : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
    rw [sq]; exact_mod_cast h2
  linarith
end RevanHelpers

/-! ### 1. Revan Vertex Degree and Average Revan Degree -/

section RevanDegree
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The **Revan vertex degree** $r_u = \Delta(G) + \delta(G) - d_u$ of `u` in `G`. -/
def revanDegree (u : V) : ℕ := G.maxDegree + G.minDegree - G.degree u
theorem revanDegree_def (u : V) : G.revanDegree u = G.maxDegree + G.minDegree - G.degree u := rfl
theorem degree_le_maxDegree_add_minDegree (u : V) : G.degree u ≤ G.maxDegree + G.minDegree :=
  (G.degree_le_maxDegree u).trans (Nat.le_add_right _ _)
/-- Non-truncation guard: $r_u + d_u = \Delta(G) + \delta(G)$ in `ℕ`. -/
theorem revanDegree_add_degree (u : V) :
    G.revanDegree u + G.degree u = G.maxDegree + G.minDegree :=
  Nat.sub_add_cancel (G.degree_le_maxDegree_add_minDegree u)
/-- Exact real-cast formula guarding `ℕ` subtraction. -/
theorem revanDegree_cast (u : V) :
    (G.revanDegree u : ℝ) = (G.maxDegree : ℝ) + (G.minDegree : ℝ) - (G.degree u : ℝ) := by
  rw [revanDegree_def, Nat.cast_sub (G.degree_le_maxDegree_add_minDegree u), Nat.cast_add]
theorem minDegree_le_revanDegree (u : V) : G.minDegree ≤ G.revanDegree u := by
  have := G.revanDegree_add_degree u; have := G.degree_le_maxDegree u; omega
theorem revanDegree_le_maxDegree (u : V) : G.revanDegree u ≤ G.maxDegree := by
  have := G.revanDegree_add_degree u; have := G.minDegree_le_degree u; omega
theorem revanDegree_lt_card_verts (u : V) : G.revanDegree u < Fintype.card V :=
  have : Nonempty V := ⟨u⟩; (G.revanDegree_le_maxDegree u).trans_lt G.maxDegree_lt_card_verts
theorem one_le_revanDegree_of_one_le_minDegree (hδ : 1 ≤ G.minDegree) (u : V) :
    1 ≤ G.revanDegree u := hδ.trans (G.minDegree_le_revanDegree u)
variable {G} in
/-- Every connected finite graph on at least two vertices has minimum degree at least `1`. -/
theorem Connected.one_le_minDegree [Nontrivial V] (h : G.Connected) : 1 ≤ G.minDegree :=
  h.preconnected.minDegree_pos_of_nontrivial
@[simp, grind =] theorem revanDegree_bot (u : V) : (⊥ : SimpleGraph V).revanDegree u = 0 := by
  simp [revanDegree_def]
@[simp, grind =] theorem revanDegree_top [DecidableEq V] (u : V) :
    (⊤ : SimpleGraph V).revanDegree u = Fintype.card V - 1 := by
  simp [revanDegree_def, maxDegree_top, minDegree_top]
variable {G} in
theorem IsRegularOfDegree.revanDegree_eq {d : ℕ} (h : G.IsRegularOfDegree d) (u : V) :
    G.revanDegree u = d := by
  have : Nonempty V := ⟨u⟩
  rw [revanDegree_def, h.maxDegree_eq, h.minDegree_eq, h u, Nat.add_sub_cancel]
variable {G} in
theorem IsRegular.revanDegree_eq_degree (h : G.IsRegular) (u : V) :
    G.revanDegree u = G.degree u := by obtain ⟨d, hd⟩ := h; rw [hd.revanDegree_eq u, hd u]

/-- Natural-number handshaking identity: `∑ u, r_u + 2 * |E(G)| = |V| * (Δ(G) + δ(G))`. -/
theorem sum_revanDegree_add_two_mul_card_edgeFinset :
    (∑ u : V, G.revanDegree u) + 2 * #G.edgeFinset =
      Fintype.card V * (G.maxDegree + G.minDegree) := by
  rw [← G.sum_degrees_eq_twice_card_edges, ← Finset.sum_add_distrib]
  calc ∑ u : V, (G.revanDegree u + G.degree u)
      = ∑ _u : V, (G.maxDegree + G.minDegree) :=
        Finset.sum_congr rfl fun u _ ↦ G.revanDegree_add_degree u
    _ = Fintype.card V * (G.maxDegree + G.minDegree) := by simp
theorem sum_revanDegree_nat : ∑ u : V, G.revanDegree u =
    Fintype.card V * (G.maxDegree + G.minDegree) - 2 * #G.edgeFinset := by
  have := G.sum_revanDegree_add_two_mul_card_edgeFinset; omega
/-- Real handshaking sum identity: `∑ u, (r_u : ℝ) = |V| * (Δ(G) + δ(G)) - 2 * |E(G)|`. -/
theorem sum_revanDegree_eq : ∑ u : V, (G.revanDegree u : ℝ) =
    (Fintype.card V : ℝ) * ((G.maxDegree : ℝ) + (G.minDegree : ℝ)) - 2 * (#G.edgeFinset : ℝ) := by
  have h : (∑ u : V, (G.revanDegree u : ℝ)) + 2 * (#G.edgeFinset : ℝ) =
      (Fintype.card V : ℝ) * ((G.maxDegree : ℝ) + (G.minDegree : ℝ)) := by
    exact_mod_cast G.sum_revanDegree_add_two_mul_card_edgeFinset
  linarith

/-! #### Star graph Revan degrees -/
theorem maxDegree_starGraph [DecidableEq V] (r : V) :
    (starGraph r).maxDegree = Fintype.card V - 1 :=
  le_antisymm (maxDegree_le_of_forall_degree_le _ _ fun v ↦ by
      have : Nonempty V := ⟨v⟩; exact Nat.le_sub_one_of_lt ((starGraph r).degree_lt_card_verts v))
    (by simpa [degree_starGraph_center] using (starGraph r).degree_le_maxDegree r)
theorem minDegree_starGraph [DecidableEq V] [Nontrivial V] (r : V) :
    (starGraph r).minDegree = 1 :=
  le_antisymm (let ⟨v, hv⟩ := exists_ne r; by
      simpa [degree_starGraph_of_ne_center hv] using (starGraph r).minDegree_le_degree v)
    (connected_starGraph r).one_le_minDegree
theorem revanDegree_starGraph_center [DecidableEq V] [Nontrivial V] (r : V) :
    (starGraph r).revanDegree r = 1 := by
  rw [revanDegree_def, maxDegree_starGraph, minDegree_starGraph, degree_starGraph_center]; omega
theorem revanDegree_starGraph_of_ne [DecidableEq V] {r u : V} (hu : u ≠ r) :
    (starGraph r).revanDegree u = Fintype.card V - 1 := by
  have : Nontrivial V := ⟨⟨u, r, hu⟩⟩
  rw [revanDegree_def, maxDegree_starGraph, minDegree_starGraph, degree_starGraph_of_ne_center hu]
  omega

/-! #### Complement-graph duality -/
/-- Complement-graph duality: $\Delta(G^c) + \delta(G) = |V| - 1$. -/
theorem maxDegree_compl_add_minDegree [DecidableEq V] :
    Gᶜ.maxDegree + G.minDegree = Fintype.card V - 1 := by
  cases isEmpty_or_nonempty V
  · simp
  · have hδle : G.minDegree ≤ Fintype.card V - 1 := Nat.le_sub_one_of_lt G.minDegree_lt_card
    have hle : Gᶜ.maxDegree ≤ Fintype.card V - 1 - G.minDegree :=
      maxDegree_le_of_forall_degree_le _ _ fun v ↦ by
        rw [G.degree_compl]; exact Nat.sub_le_sub_left (G.minDegree_le_degree v) _
    obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    have hge : Fintype.card V - 1 - G.minDegree ≤ Gᶜ.maxDegree := by
      rw [hv, ← G.degree_compl]; exact Gᶜ.degree_le_maxDegree v
    omega
/-- Complement-graph duality: $\delta(G^c) + \Delta(G) = |V| - 1$. -/
theorem minDegree_compl_add_maxDegree [DecidableEq V] :
    Gᶜ.minDegree + G.maxDegree = Fintype.card V - 1 := by
  cases isEmpty_or_nonempty V
  · simp
  · have hΔle : G.maxDegree ≤ Fintype.card V - 1 := Nat.le_sub_one_of_lt G.maxDegree_lt_card_verts
    have hge : Fintype.card V - 1 - G.maxDegree ≤ Gᶜ.minDegree :=
      le_minDegree_of_forall_le_degree _ _ fun v ↦ by
        rw [G.degree_compl]; exact Nat.sub_le_sub_left (G.degree_le_maxDegree v) _
    obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    have hle : Gᶜ.minDegree ≤ Fintype.card V - 1 - G.maxDegree := by
      rw [hv, ← G.degree_compl]; exact Gᶜ.minDegree_le_degree v
    omega
theorem maxDegree_compl [DecidableEq V] : Gᶜ.maxDegree = Fintype.card V - 1 - G.minDegree := by
  have := G.maxDegree_compl_add_minDegree; omega
theorem minDegree_compl [DecidableEq V] : Gᶜ.minDegree = Fintype.card V - 1 - G.maxDegree := by
  have := G.minDegree_compl_add_maxDegree; omega
/-- Complement-graph duality for Revan degrees: $r_{G^c}(u) + r_G(u) = |V| - 1$. -/
theorem revanDegree_compl_add_revanDegree [DecidableEq V] (u : V) :
    Gᶜ.revanDegree u + G.revanDegree u = Fintype.card V - 1 := by
  have : Nonempty V := ⟨u⟩
  have := Gᶜ.revanDegree_add_degree u; have := G.revanDegree_add_degree u
  have := G.maxDegree_compl_add_minDegree; have := G.minDegree_compl_add_maxDegree
  have h5 : Gᶜ.degree u + G.degree u = Fintype.card V - 1 := by
    rw [G.degree_compl]; exact Nat.sub_add_cancel (Nat.le_sub_one_of_lt (G.degree_lt_card_verts u))
  omega
theorem revanDegree_compl [DecidableEq V] (u : V) :
    Gᶜ.revanDegree u = Fintype.card V - 1 - G.revanDegree u := by
  have := G.revanDegree_compl_add_revanDegree u; omega

/-! #### Average Revan degree -/
/-- The **average Revan degree** $\bar{r}(G) = \frac{1}{|V|} \sum_{u \in V} r_u$
(with the convention $\bar{r}(G) = 0$ when $V = \emptyset$). -/
noncomputable def averageRevanDegree : ℝ :=
  (∑ u : V, (G.revanDegree u : ℝ)) / (Fintype.card V : ℝ)
theorem averageRevanDegree_def :
    G.averageRevanDegree = (∑ u : V, (G.revanDegree u : ℝ)) / (Fintype.card V : ℝ) := rfl
theorem averageRevanDegree_nonneg : 0 ≤ G.averageRevanDegree :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg _)
@[simp] theorem averageRevanDegree_eq_zero_of_isEmpty [IsEmpty V] : G.averageRevanDegree = 0 := by
  simp [averageRevanDegree_def]
theorem averageRevanDegree_mul_card_eq_sum_revanDegree [Nonempty V] :
    G.averageRevanDegree * (Fintype.card V : ℝ) = ∑ u : V, (G.revanDegree u : ℝ) := by
  rw [averageRevanDegree_def, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
/-- Exact relation on nonempty vertex sets: $\bar{r}(G) = \Delta(G) + \delta(G) - \bar{d}(G)$. -/
theorem averageRevanDegree_eq_maxDegree_add_minDegree_sub_averageDegree [Nonempty V] :
    G.averageRevanDegree = (G.maxDegree : ℝ) + (G.minDegree : ℝ) - G.averageDegree := by
  have hne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [averageRevanDegree_def, G.averageDegree_eq_sum_degrees_div,
    Finset.sum_congr rfl fun u _ ↦ G.revanDegree_cast u, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hne]
theorem minDegree_le_averageRevanDegree [Nonempty V] :
    (G.minDegree : ℝ) ≤ G.averageRevanDegree := by
  rw [averageRevanDegree_def, le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  calc (G.minDegree : ℝ) * (Fintype.card V : ℝ)
      = ∑ _u : V, (G.minDegree : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    _ ≤ ∑ u : V, (G.revanDegree u : ℝ) :=
        Finset.sum_le_sum fun u _ ↦ Nat.cast_le.mpr (G.minDegree_le_revanDegree u)
theorem averageRevanDegree_le_maxDegree [Nonempty V] :
    G.averageRevanDegree ≤ (G.maxDegree : ℝ) := by
  rw [averageRevanDegree_def, div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  calc ∑ u : V, (G.revanDegree u : ℝ)
      ≤ ∑ _u : V, (G.maxDegree : ℝ) :=
        Finset.sum_le_sum fun u _ ↦ Nat.cast_le.mpr (G.revanDegree_le_maxDegree u)
    _ = (G.maxDegree : ℝ) * (Fintype.card V : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
@[simp, grind =] theorem averageRevanDegree_bot : (⊥ : SimpleGraph V).averageRevanDegree = 0 := by
  simp [averageRevanDegree_def]
variable {G} in
theorem IsRegularOfDegree.averageRevanDegree_eq [Nonempty V] {d : ℕ}
    (h : G.IsRegularOfDegree d) : G.averageRevanDegree = (d : ℝ) := by
  have hne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [averageRevanDegree_def, Finset.sum_congr rfl fun u _ ↦ congrArg Nat.cast (h.revanDegree_eq u),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hne]
variable {G} in
theorem IsRegular.averageRevanDegree_eq_averageDegree (h : G.IsRegular) :
    G.averageRevanDegree = G.averageDegree := by
  rw [averageRevanDegree_def, G.averageDegree_eq_sum_degrees_div]
  congr 1; exact Finset.sum_congr rfl fun u _ ↦ congrArg Nat.cast (h.revanDegree_eq_degree u)
theorem averageRevanDegree_top [Nonempty V] [DecidableEq V] :
    (⊤ : SimpleGraph V).averageRevanDegree = (Fintype.card V : ℝ) - 1 := by
  rw [(IsRegularOfDegree.top (V := V)).averageRevanDegree_eq,
    Nat.cast_sub (Fintype.card_pos_iff.mpr ‹Nonempty V›), Nat.cast_one]
/-- Complement duality for average Revan degree: $\bar{r}(G^c) + \bar{r}(G) = |V| - 1$. -/
theorem averageRevanDegree_compl_add_averageRevanDegree [DecidableEq V] [Nonempty V] :
    Gᶜ.averageRevanDegree + G.averageRevanDegree = (Fintype.card V : ℝ) - 1 := by
  have hne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [averageRevanDegree_def, averageRevanDegree_def, ← add_div, ← Finset.sum_add_distrib]
  have hsum : ∀ u : V, (Gᶜ.revanDegree u : ℝ) + (G.revanDegree u : ℝ) =
      (Fintype.card V : ℝ) - 1 := fun u ↦ by
    have hnat : (Gᶜ.revanDegree u : ℝ) + (G.revanDegree u : ℝ) =
        ((Fintype.card V - 1 : ℕ) : ℝ) := by exact_mod_cast G.revanDegree_compl_add_revanDegree u
    rw [hnat, Nat.cast_sub (Fintype.card_pos_iff.mpr ‹Nonempty V›), Nat.cast_one]
  rw [Finset.sum_congr rfl fun u _ ↦ hsum u, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hne]
end RevanDegree

section RevanDegreeIso
variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  [DecidableRel G.Adj] [DecidableRel H.Adj]
/-- Graph isomorphisms preserve `SimpleGraph.revanDegree`. -/
theorem Iso.revanDegree_eq (e : G ≃g H) (u : V) : H.revanDegree (e u) = G.revanDegree u := by
  rw [revanDegree_def, revanDegree_def, e.maxDegree_eq, e.minDegree_eq, e.degree_eq]
/-- Graph isomorphisms preserve `SimpleGraph.averageRevanDegree`. -/
theorem Iso.averageRevanDegree_eq (e : G ≃g H) : G.averageRevanDegree = H.averageRevanDegree := by
  rw [averageRevanDegree_def, averageRevanDegree_def, Fintype.card_congr e.toEquiv]
  congr 1; exact Fintype.sum_equiv e.toEquiv _ _ fun u ↦ by simp [e.revanDegree_eq]
end RevanDegreeIso

/-! ### 2. General Edge Revan Sums and Products -/

section EdgeRevanDefs
variable {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]

/-- The **Revan additive topological index** $\sum_{uv \in E(G)} w(r_u, r_v)$. -/
def edgeRevanSum (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) : ℝ :=
  G.symEdgeWeightSum (fun u v ↦ w (G.revanDegree u) (G.revanDegree v)) (fun _ _ ↦ hw _ _)
theorem edgeRevanSum_def (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    G.edgeRevanSum w hw =
      G.symEdgeWeightSum (fun u v ↦ w (G.revanDegree u) (G.revanDegree v)) (fun _ _ ↦ hw _ _) := rfl
/-- The **Revan multiplicative topological index** $\prod_{uv \in E(G)} w(r_u, r_v)$. -/
def edgeRevanProd (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) : ℝ :=
  G.edgeWeightProd (fun u v ↦ w (G.revanDegree u) (G.revanDegree v)) (fun _ _ ↦ hw _ _)
theorem edgeRevanProd_def (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    G.edgeRevanProd w hw =
      G.edgeWeightProd (fun u v ↦ w (G.revanDegree u) (G.revanDegree v)) (fun _ _ ↦ hw _ _) := rfl
theorem edgeRevanSum_eq_edgeDegreeSum_sub (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    G.edgeRevanSum w hw = G.edgeDegreeSum
      (fun x y ↦ w (G.maxDegree + G.minDegree - x) (G.maxDegree + G.minDegree - y))
      (fun _ _ ↦ hw _ _) := by
  rw [edgeRevanSum_def, edgeDegreeSum_def]
  exact G.edgeWeightSum_congr _ _ fun _ _ _ ↦ by simp only [revanDegree_def]
theorem edgeRevanProd_eq_edgeDegreeProd_sub (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    G.edgeRevanProd w hw = G.edgeDegreeProd
      (fun x y ↦ w (G.maxDegree + G.minDegree - x) (G.maxDegree + G.minDegree - y))
      (fun _ _ ↦ hw _ _) := by
  rw [edgeRevanProd_def, edgeDegreeProd_def]
  exact G.edgeWeightProd_congr _ _ fun _ _ _ ↦ by simp only [revanDegree_def]
theorem edgeRevanSum_congr {w₁ w₂ : ℕ → ℕ → ℝ} (hw₁ : ∀ x y, w₁ x y = w₁ y x)
    (hw₂ : ∀ x y, w₂ x y = w₂ y x) (h : ∀ u v, G.Adj u v →
      w₁ (G.revanDegree u) (G.revanDegree v) = w₂ (G.revanDegree u) (G.revanDegree v)) :
    G.edgeRevanSum w₁ hw₁ = G.edgeRevanSum w₂ hw₂ := G.edgeWeightSum_congr _ _ h
theorem edgeRevanProd_congr {w₁ w₂ : ℕ → ℕ → ℝ} (hw₁ : ∀ x y, w₁ x y = w₁ y x)
    (hw₂ : ∀ x y, w₂ x y = w₂ y x) (h : ∀ u v, G.Adj u v →
      w₁ (G.revanDegree u) (G.revanDegree v) = w₂ (G.revanDegree u) (G.revanDegree v)) :
    G.edgeRevanProd w₁ hw₁ = G.edgeRevanProd w₂ hw₂ := G.edgeWeightProd_congr _ _ h
@[simp] theorem edgeRevanSum_const (c : ℝ) :
    G.edgeRevanSum (fun _ _ ↦ c) (fun _ _ ↦ rfl) = (#G.edgeFinset : ℝ) * c :=
  G.edgeWeightSum_const c
@[simp] theorem edgeRevanProd_const (c : ℝ) :
    G.edgeRevanProd (fun _ _ ↦ c) (fun _ _ ↦ rfl) = c ^ #G.edgeFinset := G.edgeWeightProd_const c
theorem edgeRevanSum_add {w₁ w₂ : ℕ → ℕ → ℝ} (hw₁ : ∀ x y, w₁ x y = w₁ y x)
    (hw₂ : ∀ x y, w₂ x y = w₂ y x) :
    G.edgeRevanSum (fun x y ↦ w₁ x y + w₂ x y) (fun x y ↦ by rw [hw₁, hw₂]) =
      G.edgeRevanSum w₁ hw₁ + G.edgeRevanSum w₂ hw₂ := G.edgeWeightSum_add _ _
theorem edgeRevanSum_mul_left (c : ℝ) {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x) :
    G.edgeRevanSum (fun x y ↦ c * w x y) (fun x y ↦ by rw [hw]) = c * G.edgeRevanSum w hw :=
  G.edgeWeightSum_mul_left c _
theorem edgeRevanProd_mul {w₁ w₂ : ℕ → ℕ → ℝ} (hw₁ : ∀ x y, w₁ x y = w₁ y x)
    (hw₂ : ∀ x y, w₂ x y = w₂ y x) :
    G.edgeRevanProd (fun x y ↦ w₁ x y * w₂ x y) (fun x y ↦ by rw [hw₁, hw₂]) =
      G.edgeRevanProd w₁ hw₁ * G.edgeRevanProd w₂ hw₂ := G.edgeWeightProd_mul _ _
theorem edgeRevanProd_mul_left (c : ℝ) {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x) :
    G.edgeRevanProd (fun x y ↦ c * w x y) (fun x y ↦ by rw [hw]) =
      c ^ #G.edgeFinset * G.edgeRevanProd w hw := G.edgeWeightProd_mul_left c _
theorem edgeRevanProd_pow {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x) (k : ℕ) :
    G.edgeRevanProd (fun x y ↦ w x y ^ k) (fun x y ↦ by rw [hw]) = G.edgeRevanProd w hw ^ k :=
  G.edgeWeightProd_pow _ k
theorem edgeRevanProd_rpow {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x)
    (hnn : ∀ u v, G.Adj u v → 0 ≤ w (G.revanDegree u) (G.revanDegree v)) (α : ℝ) :
    G.edgeRevanProd (fun x y ↦ w x y ^ α) (fun x y ↦ by rw [hw]) = G.edgeRevanProd w hw ^ α :=
  G.edgeWeightProd_rpow _ hnn α
theorem edgeRevanProd_sqrt {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x)
    (hnn : ∀ u v, G.Adj u v → 0 ≤ w (G.revanDegree u) (G.revanDegree v)) :
    G.edgeRevanProd (fun x y ↦ Real.sqrt (w x y)) (fun x y ↦ by rw [hw]) =
      Real.sqrt (G.edgeRevanProd w hw) := G.edgeWeightProd_sqrt _ hnn
theorem edgeRevanProd_exp (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    G.edgeRevanProd (fun x y ↦ Real.exp (w x y)) (fun x y ↦ by rw [hw]) =
      Real.exp (G.edgeRevanSum w hw) := G.edgeWeightProd_exp _ _
theorem edgeRevanSum_nonneg {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x)
    (h : ∀ u v, G.Adj u v → 0 ≤ w (G.revanDegree u) (G.revanDegree v)) :
    0 ≤ G.edgeRevanSum w hw := G.edgeWeightSum_nonneg _ h
theorem edgeRevanSum_pos {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x)
    (hne : G.edgeFinset.Nonempty)
    (h : ∀ u v, G.Adj u v → 0 < w (G.revanDegree u) (G.revanDegree v)) :
    0 < G.edgeRevanSum w hw := G.edgeWeightSum_pos _ hne h
theorem edgeRevanProd_nonneg {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x)
    (h : ∀ u v, G.Adj u v → 0 ≤ w (G.revanDegree u) (G.revanDegree v)) :
    0 ≤ G.edgeRevanProd w hw := G.edgeWeightProd_nonneg _ h
theorem edgeRevanProd_pos {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x)
    (h : ∀ u v, G.Adj u v → 0 < w (G.revanDegree u) (G.revanDegree v)) :
    0 < G.edgeRevanProd w hw := G.edgeWeightProd_pos _ h
theorem one_le_edgeRevanProd {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x)
    (h : ∀ u v, G.Adj u v → 1 ≤ w (G.revanDegree u) (G.revanDegree v)) :
    1 ≤ G.edgeRevanProd w hw := G.one_le_edgeWeightProd _ h
theorem edgeRevanSum_le_edgeRevanSum {w₁ w₂ : ℕ → ℕ → ℝ} (hw₁ : ∀ x y, w₁ x y = w₁ y x)
    (hw₂ : ∀ x y, w₂ x y = w₂ y x) (hle : ∀ u v, G.Adj u v →
      w₁ (G.revanDegree u) (G.revanDegree v) ≤ w₂ (G.revanDegree u) (G.revanDegree v)) :
    G.edgeRevanSum w₁ hw₁ ≤ G.edgeRevanSum w₂ hw₂ := G.edgeWeightSum_le_edgeWeightSum _ _ hle
theorem card_mul_le_edgeRevanSum {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x) {c : ℝ}
    (hle : ∀ u v, G.Adj u v → c ≤ w (G.revanDegree u) (G.revanDegree v)) :
    (#G.edgeFinset : ℝ) * c ≤ G.edgeRevanSum w hw := by
  simpa using G.edgeRevanSum_le_edgeRevanSum (w₁ := fun _ _ ↦ c) (fun _ _ ↦ rfl) hw hle
theorem edgeRevanSum_le_card_mul {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x) {c : ℝ}
    (hle : ∀ u v, G.Adj u v → w (G.revanDegree u) (G.revanDegree v) ≤ c) :
    G.edgeRevanSum w hw ≤ (#G.edgeFinset : ℝ) * c := by
  simpa using G.edgeRevanSum_le_edgeRevanSum (w₂ := fun _ _ ↦ c) hw (fun _ _ ↦ rfl) hle
theorem edgeRevanProd_le_edgeRevanProd {w₁ w₂ : ℕ → ℕ → ℝ} (hw₁ : ∀ x y, w₁ x y = w₁ y x)
    (hw₂ : ∀ x y, w₂ x y = w₂ y x)
    (hnn : ∀ u v, G.Adj u v → 0 ≤ w₁ (G.revanDegree u) (G.revanDegree v))
    (hle : ∀ u v, G.Adj u v →
      w₁ (G.revanDegree u) (G.revanDegree v) ≤ w₂ (G.revanDegree u) (G.revanDegree v)) :
    G.edgeRevanProd w₁ hw₁ ≤ G.edgeRevanProd w₂ hw₂ :=
  G.edgeWeightProd_le_edgeWeightProd _ _ hnn hle
theorem pow_le_edgeRevanProd {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x) {c : ℝ}
    (hc : 0 ≤ c) (hle : ∀ u v, G.Adj u v → c ≤ w (G.revanDegree u) (G.revanDegree v)) :
    c ^ #G.edgeFinset ≤ G.edgeRevanProd w hw := by
  simpa using
    G.edgeRevanProd_le_edgeRevanProd (w₁ := fun _ _ ↦ c) (fun _ _ ↦ rfl) hw (fun _ _ _ ↦ hc) hle
theorem edgeRevanProd_le_pow {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x) {c : ℝ}
    (hnn : ∀ u v, G.Adj u v → 0 ≤ w (G.revanDegree u) (G.revanDegree v))
    (hle : ∀ u v, G.Adj u v → w (G.revanDegree u) (G.revanDegree v) ≤ c) :
    G.edgeRevanProd w hw ≤ c ^ #G.edgeFinset := by
  simpa using G.edgeRevanProd_le_edgeRevanProd (w₂ := fun _ _ ↦ c) hw (fun _ _ ↦ rfl) hnn hle
theorem edgeRevanSum_eq_zero_of_subsingleton [Subsingleton V] (w : ℕ → ℕ → ℝ)
    (hw : ∀ x y, w x y = w y x) : G.edgeRevanSum w hw = 0 :=
  G.edgeWeightSum_eq_zero_of_subsingleton _ _
theorem edgeRevanProd_eq_one_of_subsingleton [Subsingleton V] (w : ℕ → ℕ → ℝ)
    (hw : ∀ x y, w x y = w y x) : G.edgeRevanProd w hw = 1 :=
  G.edgeWeightProd_eq_one_of_subsingleton _ _

/-- **Dart-sum identity for Revan degrees**:
`∑_{uv ∈ E(G)} (f r_u + f r_v) = ∑_{u ∈ V} d_u * f r_u`. -/
theorem edgeRevanSum_add_eq_sum_degree_mul (f : ℕ → ℝ) :
    G.edgeRevanSum (fun x y ↦ f x + f y) (fun _ _ ↦ add_comm _ _) =
      ∑ u : V, (G.degree u : ℝ) * f (G.revanDegree u) :=
  G.edgeWeightSum_add_eq_sum_degree_mul (fun u ↦ f (G.revanDegree u))
/-- **Dart-product identity for Revan degrees** (no sign restriction):
`∏_{uv ∈ E(G)} (f r_u * f r_v) = ∏_{u ∈ V} (f r_u) ^ d_u`. -/
theorem edgeRevanProd_mul_eq_prod_pow (f : ℕ → ℝ) :
    G.edgeRevanProd (fun x y ↦ f x * f y) (fun _ _ ↦ mul_comm _ _) =
      ∏ u : V, f (G.revanDegree u) ^ G.degree u :=
  G.edgeWeightProd_mul_eq_prod_pow (fun u ↦ f (G.revanDegree u))
/-- Guarded logarithmic bridge for `SimpleGraph.edgeRevanProd` under edgewise positivity. -/
theorem log_edgeRevanProd {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x)
    (hpos : ∀ u v, G.Adj u v → 0 < w (G.revanDegree u) (G.revanDegree v)) :
    Real.log (G.edgeRevanProd w hw) =
      G.edgeRevanSum (fun x y ↦ Real.log (w x y)) (fun x y ↦ by rw [hw]) :=
  G.log_edgeWeightProd _ hpos
theorem edgeRevanProd_eq_zero_of_adj {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x) {u v : V}
    (huv : G.Adj u v) (hzero : w (G.revanDegree u) (G.revanDegree v) = 0) :
    G.edgeRevanProd w hw = 0 := by
  rw [edgeRevanProd_def, edgeWeightProd_def]
  exact Finset.prod_eq_zero (i := s(u, v)) (G.mem_edgeFinset.mpr huv) (by simpa using hzero)

/-- `[δ, Δ]` lower/upper bounds on `edgeRevanSum` and `edgeRevanProd` for monotone kernels. -/
theorem card_mul_minDegree_le_edgeRevanSum_of_monotone {w : ℕ → ℕ → ℝ}
    (hw : ∀ x y, w x y = w y x) (hmono : ∀ x, Monotone (w x)) :
    (#G.edgeFinset : ℝ) * w G.minDegree G.minDegree ≤ G.edgeRevanSum w hw :=
  G.card_mul_le_edgeRevanSum hw fun u v _ ↦
    revan_mono_symm hw hmono (G.minDegree_le_revanDegree u) (G.minDegree_le_revanDegree v)
theorem edgeRevanSum_le_card_mul_maxDegree_of_monotone {w : ℕ → ℕ → ℝ}
    (hw : ∀ x y, w x y = w y x) (hmono : ∀ x, Monotone (w x)) :
    G.edgeRevanSum w hw ≤ (#G.edgeFinset : ℝ) * w G.maxDegree G.maxDegree :=
  G.edgeRevanSum_le_card_mul hw fun u v _ ↦
    revan_mono_symm hw hmono (G.revanDegree_le_maxDegree u) (G.revanDegree_le_maxDegree v)
theorem pow_minDegree_le_edgeRevanProd_of_monotone {w : ℕ → ℕ → ℝ}
    (hw : ∀ x y, w x y = w y x) (h0 : 0 ≤ w G.minDegree G.minDegree)
    (hmono : ∀ x, Monotone (w x)) :
    w G.minDegree G.minDegree ^ #G.edgeFinset ≤ G.edgeRevanProd w hw :=
  G.pow_le_edgeRevanProd hw h0 fun u v _ ↦
    revan_mono_symm hw hmono (G.minDegree_le_revanDegree u) (G.minDegree_le_revanDegree v)
theorem edgeRevanProd_le_pow_maxDegree_of_monotone {w : ℕ → ℕ → ℝ}
    (hw : ∀ x y, w x y = w y x) (h0 : 0 ≤ w G.minDegree G.minDegree)
    (hmono : ∀ x, Monotone (w x)) :
    G.edgeRevanProd w hw ≤ w G.maxDegree G.maxDegree ^ #G.edgeFinset :=
  G.edgeRevanProd_le_pow hw
    (fun u v _ ↦ h0.trans (revan_mono_symm hw hmono (G.minDegree_le_revanDegree u)
      (G.minDegree_le_revanDegree v)))
    (fun u v _ ↦ revan_mono_symm hw hmono (G.revanDegree_le_maxDegree u)
      (G.revanDegree_le_maxDegree v))
end EdgeRevanDefs

section EdgeRevanSpecial
variable {V W : Type*} [Fintype V]

@[simp, grind =] theorem edgeRevanSum_bot (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    (⊥ : SimpleGraph V).edgeRevanSum w hw = 0 := edgeWeightSum_bot _ _
@[simp, grind =] theorem edgeRevanProd_bot (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    (⊥ : SimpleGraph V).edgeRevanProd w hw = 1 := edgeWeightProd_bot _ _
theorem IsRegularOfDegree.edgeRevanSum_eq {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (h : G.IsRegularOfDegree d) (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    G.edgeRevanSum w hw = (#G.edgeFinset : ℝ) * w d d :=
  (G.edgeRevanSum_congr hw (fun _ _ ↦ rfl) fun u v _ ↦ by
    rw [h.revanDegree_eq u, h.revanDegree_eq v]).trans (G.edgeRevanSum_const _)
theorem IsRegular.edgeRevanSum_eq_edgeDegreeSum {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : G.IsRegular) (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    G.edgeRevanSum w hw = G.edgeDegreeSum w hw := by
  obtain ⟨d, hd⟩ := h; rw [hd.edgeRevanSum_eq w hw, hd.edgeDegreeSum_eq w hw]
theorem IsRegularOfDegree.edgeRevanProd_eq {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (h : G.IsRegularOfDegree d) (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    G.edgeRevanProd w hw = w d d ^ #G.edgeFinset :=
  (G.edgeRevanProd_congr hw (fun _ _ ↦ rfl) fun u v _ ↦ by
    rw [h.revanDegree_eq u, h.revanDegree_eq v]).trans (G.edgeRevanProd_const _)
theorem IsRegular.edgeRevanProd_eq_edgeDegreeProd {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : G.IsRegular) (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    G.edgeRevanProd w hw = G.edgeDegreeProd w hw := by
  obtain ⟨d, hd⟩ := h; rw [hd.edgeRevanProd_eq w hw, hd.edgeDegreeProd_eq w hw]
theorem edgeRevanSum_top [DecidableEq V] (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    (⊤ : SimpleGraph V).edgeRevanSum w hw =
      (((Fintype.card V).choose 2 : ℕ) : ℝ) * w (Fintype.card V - 1) (Fintype.card V - 1) := by
  rw [IsRegularOfDegree.top.edgeRevanSum_eq, card_edgeFinset_top_eq_card_choose_two]
theorem edgeRevanProd_top [DecidableEq V] (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    (⊤ : SimpleGraph V).edgeRevanProd w hw =
      w (Fintype.card V - 1) (Fintype.card V - 1) ^ (Fintype.card V).choose 2 := by
  rw [IsRegularOfDegree.top.edgeRevanProd_eq, card_edgeFinset_top_eq_card_choose_two]

private lemma starGraph_revan_eq_degree_symm [DecidableEq V] (r : V)
    {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x) {u v : V} (huv : (starGraph r).Adj u v) :
    w ((starGraph r).revanDegree u) ((starGraph r).revanDegree v) =
      w ((starGraph r).degree u) ((starGraph r).degree v) := by
  rw [starGraph_adj] at huv
  rcases huv with ⟨hne, rfl | rfl⟩
  · have : Nontrivial V := ⟨⟨u, v, hne⟩⟩
    rw [revanDegree_starGraph_center, revanDegree_starGraph_of_ne hne.symm,
      degree_starGraph_center, degree_starGraph_of_ne_center hne.symm, hw]
  · have : Nontrivial V := ⟨⟨u, v, hne⟩⟩
    rw [revanDegree_starGraph_center, revanDegree_starGraph_of_ne hne,
      degree_starGraph_center, degree_starGraph_of_ne_center hne, hw]
/-- On `SimpleGraph.starGraph`, `edgeRevanSum` coincides with `edgeDegreeSum`. -/
theorem edgeRevanSum_starGraph [DecidableEq V] (r : V) (w : ℕ → ℕ → ℝ)
    (hw : ∀ x y, w x y = w y x) :
    (starGraph r).edgeRevanSum w hw = (starGraph r).edgeDegreeSum w hw := by
  rw [edgeRevanSum_def, edgeDegreeSum_def]
  exact (starGraph r).edgeWeightSum_congr _ _ fun _ _ h ↦ starGraph_revan_eq_degree_symm r hw h
/-- On `SimpleGraph.starGraph`, `edgeRevanProd` coincides with `edgeDegreeProd`. -/
theorem edgeRevanProd_starGraph [DecidableEq V] (r : V) (w : ℕ → ℕ → ℝ)
    (hw : ∀ x y, w x y = w y x) :
    (starGraph r).edgeRevanProd w hw = (starGraph r).edgeDegreeProd w hw := by
  rw [edgeRevanProd_def, edgeDegreeProd_def]
  exact (starGraph r).edgeWeightProd_congr _ _ fun _ _ h ↦ starGraph_revan_eq_degree_symm r hw h

/-- Graph isomorphisms preserve `SimpleGraph.edgeRevanSum`. -/
theorem Iso.edgeRevanSum_eq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (w : ℕ → ℕ → ℝ)
    (hw : ∀ x y, w x y = w y x) : G.edgeRevanSum w hw = H.edgeRevanSum w hw := by
  rw [G.edgeRevanSum_eq_edgeDegreeSum_sub, H.edgeRevanSum_eq_edgeDegreeSum_sub,
    e.maxDegree_eq, e.minDegree_eq]
  exact e.edgeDegreeSum_eq _ _
/-- Graph isomorphisms preserve `SimpleGraph.edgeRevanProd`. -/
theorem Iso.edgeRevanProd_eq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (w : ℕ → ℕ → ℝ)
    (hw : ∀ x y, w x y = w y x) : G.edgeRevanProd w hw = H.edgeRevanProd w hw := by
  rw [G.edgeRevanProd_eq_edgeDegreeProd_sub, H.edgeRevanProd_eq_edgeDegreeProd_sub,
    e.maxDegree_eq, e.minDegree_eq]
  exact e.edgeDegreeProd_eq _ _
end EdgeRevanSpecial

/-! ### 3. Additive Revan Indices ($R_1, R_2, FR, RSO$) -/

section AdditiveRevanIndices
section Defs
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The **first Revan index** $R_1(G) = \sum_{uv \in E(G)} (r_u + r_v)$. -/
def firstRevanIndex : ℝ :=
  G.edgeRevanSum (fun x y ↦ (x : ℝ) + (y : ℝ)) (fun _ _ ↦ add_comm _ _)
theorem firstRevanIndex_def : G.firstRevanIndex =
    G.edgeRevanSum (fun x y ↦ (x : ℝ) + (y : ℝ)) (fun _ _ ↦ add_comm _ _) := rfl
/-- The **second Revan index** $R_2(G) = \sum_{uv \in E(G)} r_u r_v$. -/
def secondRevanIndex : ℝ :=
  G.edgeRevanSum (fun x y ↦ (x : ℝ) * (y : ℝ)) (fun _ _ ↦ mul_comm _ _)
theorem secondRevanIndex_def : G.secondRevanIndex =
    G.edgeRevanSum (fun x y ↦ (x : ℝ) * (y : ℝ)) (fun _ _ ↦ mul_comm _ _) := rfl
/-- The **forgotten Revan index** $FR(G) = \sum_{uv \in E(G)} (r_u^2 + r_v^2)$. -/
def forgottenRevanIndex : ℝ :=
  G.edgeRevanSum (fun x y ↦ (x : ℝ) ^ 2 + (y : ℝ) ^ 2) (fun _ _ ↦ add_comm _ _)
theorem forgottenRevanIndex_def : G.forgottenRevanIndex =
    G.edgeRevanSum (fun x y ↦ (x : ℝ) ^ 2 + (y : ℝ) ^ 2) (fun _ _ ↦ add_comm _ _) := rfl
/-- The **Revan Sombor index** $RSO(G) = \sum_{uv \in E(G)} \sqrt{r_u^2 + r_v^2}$. -/
noncomputable def revanSomborIndex : ℝ :=
  G.edgeRevanSum (fun x y ↦ Real.sqrt ((x : ℝ) ^ 2 + (y : ℝ) ^ 2))
    (fun _ _ ↦ by rw [add_comm ((_ : ℝ) ^ 2)])
theorem revanSomborIndex_def : G.revanSomborIndex =
    G.edgeRevanSum (fun x y ↦ Real.sqrt ((x : ℝ) ^ 2 + (y : ℝ) ^ 2))
      (fun _ _ ↦ by rw [add_comm ((_ : ℝ) ^ 2)]) := rfl
@[simp, grind =] theorem firstRevanIndex_bot : (⊥ : SimpleGraph V).firstRevanIndex = 0 :=
  edgeRevanSum_bot _ _
@[simp, grind =] theorem secondRevanIndex_bot : (⊥ : SimpleGraph V).secondRevanIndex = 0 :=
  edgeRevanSum_bot _ _
@[simp, grind =] theorem forgottenRevanIndex_bot : (⊥ : SimpleGraph V).forgottenRevanIndex = 0 :=
  edgeRevanSum_bot _ _
@[simp, grind =] theorem revanSomborIndex_bot : (⊥ : SimpleGraph V).revanSomborIndex = 0 :=
  edgeRevanSum_bot _ _
theorem firstRevanIndex_nonneg : 0 ≤ G.firstRevanIndex :=
  G.edgeRevanSum_nonneg _ fun _ _ _ ↦ by positivity
theorem secondRevanIndex_nonneg : 0 ≤ G.secondRevanIndex :=
  G.edgeRevanSum_nonneg _ fun _ _ _ ↦ by positivity
theorem forgottenRevanIndex_nonneg : 0 ≤ G.forgottenRevanIndex :=
  G.edgeRevanSum_nonneg _ fun _ _ _ ↦ by positivity
theorem revanSomborIndex_nonneg : 0 ≤ G.revanSomborIndex :=
  G.edgeRevanSum_nonneg _ fun _ _ _ ↦ Real.sqrt_nonneg _

/-- Exact vertex-sum identity $R_1(G) = \sum_{u \in V} d_u r_u$. -/
theorem firstRevanIndex_eq_sum_degree_mul_revanDegree :
    G.firstRevanIndex = ∑ u : V, (G.degree u : ℝ) * (G.revanDegree u : ℝ) :=
  G.edgeRevanSum_add_eq_sum_degree_mul (fun r ↦ (r : ℝ))
/-- Exact vertex-sum identity $FR(G) = \sum_{u \in V} d_u r_u^2$. -/
theorem forgottenRevanIndex_eq_sum_degree_mul_revanDegree_sq :
    G.forgottenRevanIndex = ∑ u : V, (G.degree u : ℝ) * (G.revanDegree u : ℝ) ^ 2 :=
  G.edgeRevanSum_add_eq_sum_degree_mul (fun r ↦ (r : ℝ) ^ 2)
/-- **Zagreb–Revan conservation law**: $R_1(G) + M_1(G) = 2 |E(G)| (\Delta(G) + \delta(G))$. -/
theorem firstRevanIndex_add_firstZagrebIndex :
    G.firstRevanIndex + G.firstZagrebIndex =
      2 * (#G.edgeFinset : ℝ) * ((G.maxDegree : ℝ) + (G.minDegree : ℝ)) := by
  rw [G.firstRevanIndex_eq_sum_degree_mul_revanDegree, G.firstZagrebIndex_eq_sum_degree_sq,
    ← Finset.sum_add_distrib]
  have h1 : ∀ u : V, (G.degree u : ℝ) * (G.revanDegree u : ℝ) + (G.degree u : ℝ) ^ 2 =
      (G.degree u : ℝ) * ((G.maxDegree : ℝ) + (G.minDegree : ℝ)) := fun u ↦ by
    rw [G.revanDegree_cast u]; ring
  rw [Finset.sum_congr rfl fun u _ ↦ h1 u, ← Finset.sum_mul]
  have hsum : (∑ u : V, (G.degree u : ℝ)) = 2 * (#G.edgeFinset : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [hsum]
theorem firstRevanIndex_eq_two_mul_edgeFinset_sub :
    G.firstRevanIndex = 2 * (#G.edgeFinset : ℝ) * ((G.maxDegree : ℝ) + (G.minDegree : ℝ)) -
      G.firstZagrebIndex := by linarith [G.firstRevanIndex_add_firstZagrebIndex]
/-- Comparison inequality $RSO(G) \le R_1(G)$. -/
theorem revanSomborIndex_le_firstRevanIndex : G.revanSomborIndex ≤ G.firstRevanIndex :=
  G.edgeRevanSum_le_edgeRevanSum _ _ fun u v _ ↦ Real.sqrt_le_iff.mpr ⟨by positivity, by
    have hu : (0 : ℝ) ≤ G.revanDegree u := Nat.cast_nonneg _
    have hv : (0 : ℝ) ≤ G.revanDegree v := Nat.cast_nonneg _
    nlinarith⟩
/-- Cauchy–Schwarz comparison inequality $R_1(G) \le \sqrt{2}\,RSO(G)$. -/
theorem firstRevanIndex_le_sqrt_two_mul_revanSomborIndex :
    G.firstRevanIndex ≤ Real.sqrt 2 * G.revanSomborIndex := by
  rw [firstRevanIndex_def, revanSomborIndex_def, ← G.edgeRevanSum_mul_left (Real.sqrt 2)]
  refine G.edgeRevanSum_le_edgeRevanSum _ _ fun u v _ ↦ ?_
  simpa [firstZagrebWeight_def, somborWeight_def] using
    firstZagrebWeight_le_sqrt_two_mul_somborWeight (Nat.cast_nonneg (G.revanDegree u))
      (Nat.cast_nonneg (G.revanDegree v))
/-- Global polynomial upper bounds: $R_1, RSO \le n^3$ and $R_2, FR \le n^4$. -/
theorem firstRevanIndex_le_card_cube : G.firstRevanIndex ≤ (Fintype.card V : ℝ) ^ 3 := by
  rw [firstRevanIndex_eq_sum_degree_mul_revanDegree]
  calc ∑ u : V, (G.degree u : ℝ) * (G.revanDegree u : ℝ)
      ≤ ∑ _u : V, (Fintype.card V : ℝ) * (Fintype.card V : ℝ) :=
        Finset.sum_le_sum fun u _ ↦ mul_le_mul (Nat.cast_le.mpr (G.degree_lt_card_verts u).le)
          (Nat.cast_le.mpr (G.revanDegree_lt_card_verts u).le) (Nat.cast_nonneg _)
          (Nat.cast_nonneg _)
    _ = (Fintype.card V : ℝ) ^ 3 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
theorem secondRevanIndex_le_card_pow_four : G.secondRevanIndex ≤ (Fintype.card V : ℝ) ^ 4 := by
  have hm : (#G.edgeFinset : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
    nlinarith [revan_card_edgeFinset_le_half_sq G, sq_nonneg (Fintype.card V : ℝ)]
  calc G.secondRevanIndex
      ≤ (#G.edgeFinset : ℝ) * ((Fintype.card V : ℝ) * (Fintype.card V : ℝ)) :=
        G.edgeRevanSum_le_card_mul _ fun u v _ ↦
          mul_le_mul (Nat.cast_le.mpr (G.revanDegree_lt_card_verts u).le)
            (Nat.cast_le.mpr (G.revanDegree_lt_card_verts v).le)
            (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    _ ≤ (Fintype.card V : ℝ) ^ 2 * ((Fintype.card V : ℝ) * (Fintype.card V : ℝ)) :=
        mul_le_mul_of_nonneg_right hm (by positivity)
    _ = (Fintype.card V : ℝ) ^ 4 := by ring
theorem forgottenRevanIndex_le_card_pow_four :
    G.forgottenRevanIndex ≤ (Fintype.card V : ℝ) ^ 4 := by
  rw [forgottenRevanIndex_eq_sum_degree_mul_revanDegree_sq]
  calc ∑ u : V, (G.degree u : ℝ) * (G.revanDegree u : ℝ) ^ 2
      ≤ ∑ _u : V, (Fintype.card V : ℝ) * (Fintype.card V : ℝ) ^ 2 :=
        Finset.sum_le_sum fun u _ ↦ mul_le_mul (Nat.cast_le.mpr (G.degree_lt_card_verts u).le)
          (pow_le_pow_left₀ (Nat.cast_nonneg _)
            (Nat.cast_le.mpr (G.revanDegree_lt_card_verts u).le) 2)
          (by positivity) (Nat.cast_nonneg _)
    _ = (Fintype.card V : ℝ) ^ 4 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
theorem revanSomborIndex_le_card_cube : G.revanSomborIndex ≤ (Fintype.card V : ℝ) ^ 3 :=
  G.revanSomborIndex_le_firstRevanIndex.trans G.firstRevanIndex_le_card_cube

theorem card_mul_two_mul_minDegree_le_firstRevanIndex :
    (#G.edgeFinset : ℝ) * (2 * (G.minDegree : ℝ)) ≤ G.firstRevanIndex := by
  simpa only [two_mul, firstRevanIndex_def] using
    G.card_mul_minDegree_le_edgeRevanSum_of_monotone _ revan_mono_add
theorem firstRevanIndex_le_card_mul_two_mul_maxDegree :
    G.firstRevanIndex ≤ (#G.edgeFinset : ℝ) * (2 * (G.maxDegree : ℝ)) := by
  simpa only [two_mul, firstRevanIndex_def] using
    G.edgeRevanSum_le_card_mul_maxDegree_of_monotone _ revan_mono_add
theorem card_mul_minDegree_sq_le_secondRevanIndex :
    (#G.edgeFinset : ℝ) * (G.minDegree : ℝ) ^ 2 ≤ G.secondRevanIndex := by
  simpa only [sq, secondRevanIndex_def] using
    G.card_mul_minDegree_le_edgeRevanSum_of_monotone _ revan_mono_mul
theorem secondRevanIndex_le_card_mul_maxDegree_sq :
    G.secondRevanIndex ≤ (#G.edgeFinset : ℝ) * (G.maxDegree : ℝ) ^ 2 := by
  simpa only [sq, secondRevanIndex_def] using
    G.edgeRevanSum_le_card_mul_maxDegree_of_monotone _ revan_mono_mul
theorem card_mul_two_mul_minDegree_sq_le_forgottenRevanIndex :
    (#G.edgeFinset : ℝ) * (2 * (G.minDegree : ℝ) ^ 2) ≤ G.forgottenRevanIndex := by
  simpa only [two_mul, forgottenRevanIndex_def] using
    G.card_mul_minDegree_le_edgeRevanSum_of_monotone _ revan_mono_sq_add_sq
theorem forgottenRevanIndex_le_card_mul_two_mul_maxDegree_sq :
    G.forgottenRevanIndex ≤ (#G.edgeFinset : ℝ) * (2 * (G.maxDegree : ℝ) ^ 2) := by
  simpa only [two_mul, forgottenRevanIndex_def] using
    G.edgeRevanSum_le_card_mul_maxDegree_of_monotone _ revan_mono_sq_add_sq
theorem card_mul_sqrt_two_mul_minDegree_le_revanSomborIndex :
    (#G.edgeFinset : ℝ) * (Real.sqrt 2 * (G.minDegree : ℝ)) ≤ G.revanSomborIndex := by
  simpa only [revan_sqrt_sq_add_sq_self, revanSomborIndex_def] using
    G.card_mul_minDegree_le_edgeRevanSum_of_monotone _ revan_mono_sqrt_sq_add_sq
theorem revanSomborIndex_le_card_mul_sqrt_two_mul_maxDegree :
    G.revanSomborIndex ≤ (#G.edgeFinset : ℝ) * (Real.sqrt 2 * (G.maxDegree : ℝ)) := by
  simpa only [revan_sqrt_sq_add_sq_self, revanSomborIndex_def] using
    G.edgeRevanSum_le_card_mul_maxDegree_of_monotone _ revan_mono_sqrt_sq_add_sq
end Defs

section RegularIsoStar
variable {V W : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem IsRegularOfDegree.firstRevanIndex_eq {d : ℕ} (h : G.IsRegularOfDegree d) :
    G.firstRevanIndex = (#G.edgeFinset : ℝ) * (2 * (d : ℝ)) := by
  rw [firstRevanIndex_def, h.edgeRevanSum_eq, two_mul]
theorem IsRegularOfDegree.secondRevanIndex_eq {d : ℕ} (h : G.IsRegularOfDegree d) :
    G.secondRevanIndex = (#G.edgeFinset : ℝ) * (d : ℝ) ^ 2 := by
  rw [secondRevanIndex_def, h.edgeRevanSum_eq, sq]
theorem IsRegularOfDegree.forgottenRevanIndex_eq {d : ℕ} (h : G.IsRegularOfDegree d) :
    G.forgottenRevanIndex = (#G.edgeFinset : ℝ) * (2 * (d : ℝ) ^ 2) := by
  rw [forgottenRevanIndex_def, h.edgeRevanSum_eq, two_mul]
theorem IsRegularOfDegree.revanSomborIndex_eq {d : ℕ} (h : G.IsRegularOfDegree d) :
    G.revanSomborIndex = (#G.edgeFinset : ℝ) * (Real.sqrt 2 * (d : ℝ)) := by
  rw [revanSomborIndex_def, h.edgeRevanSum_eq, revan_sqrt_sq_add_sq_self]
theorem IsRegular.firstRevanIndex_eq_firstZagrebIndex (h : G.IsRegular) :
    G.firstRevanIndex = G.firstZagrebIndex := h.edgeRevanSum_eq_edgeDegreeSum _ _
theorem IsRegular.secondRevanIndex_eq_secondZagrebIndex (h : G.IsRegular) :
    G.secondRevanIndex = G.secondZagrebIndex := h.edgeRevanSum_eq_edgeDegreeSum _ _
theorem IsRegular.forgottenRevanIndex_eq_forgottenIndex (h : G.IsRegular) :
    G.forgottenRevanIndex = G.forgottenIndex := h.edgeRevanSum_eq_edgeDegreeSum _ _
theorem IsRegular.revanSomborIndex_eq_somborIndex (h : G.IsRegular) :
    G.revanSomborIndex = G.somborIndex := h.edgeRevanSum_eq_edgeDegreeSum _ _
theorem IsRegular.firstRevanIndex_eq_sum_revanDegree_sq (h : G.IsRegular) :
    G.firstRevanIndex = ∑ u : V, (G.revanDegree u : ℝ) ^ 2 := by
  rw [G.firstRevanIndex_eq_sum_degree_mul_revanDegree]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [← h.revanDegree_eq_degree u, sq]
theorem IsRegular.forgottenRevanIndex_eq_sum_revanDegree_cube (h : G.IsRegular) :
    G.forgottenRevanIndex = ∑ u : V, (G.revanDegree u : ℝ) ^ 3 := by
  rw [G.forgottenRevanIndex_eq_sum_degree_mul_revanDegree_sq]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [← h.revanDegree_eq_degree u]; ring
theorem firstRevanIndex_top [DecidableEq V] : (⊤ : SimpleGraph V).firstRevanIndex =
    (((Fintype.card V).choose 2 : ℕ) : ℝ) * (2 * ((Fintype.card V - 1 : ℕ) : ℝ)) := by
  rw [IsRegularOfDegree.top.firstRevanIndex_eq, card_edgeFinset_top_eq_card_choose_two]
theorem secondRevanIndex_top [DecidableEq V] : (⊤ : SimpleGraph V).secondRevanIndex =
    (((Fintype.card V).choose 2 : ℕ) : ℝ) * ((Fintype.card V - 1 : ℕ) : ℝ) ^ 2 := by
  rw [IsRegularOfDegree.top.secondRevanIndex_eq, card_edgeFinset_top_eq_card_choose_two]
theorem forgottenRevanIndex_top [DecidableEq V] : (⊤ : SimpleGraph V).forgottenRevanIndex =
    (((Fintype.card V).choose 2 : ℕ) : ℝ) * (2 * ((Fintype.card V - 1 : ℕ) : ℝ) ^ 2) := by
  rw [IsRegularOfDegree.top.forgottenRevanIndex_eq, card_edgeFinset_top_eq_card_choose_two]
theorem revanSomborIndex_top [DecidableEq V] : (⊤ : SimpleGraph V).revanSomborIndex =
    (((Fintype.card V).choose 2 : ℕ) : ℝ) * (Real.sqrt 2 * ((Fintype.card V - 1 : ℕ) : ℝ)) := by
  rw [IsRegularOfDegree.top.revanSomborIndex_eq, card_edgeFinset_top_eq_card_choose_two]
theorem firstRevanIndex_starGraph [DecidableEq V] (r : V) :
    (starGraph r).firstRevanIndex = (starGraph r).firstZagrebIndex := edgeRevanSum_starGraph r _ _
theorem secondRevanIndex_starGraph [DecidableEq V] (r : V) :
    (starGraph r).secondRevanIndex = (starGraph r).secondZagrebIndex := edgeRevanSum_starGraph r _ _
theorem forgottenRevanIndex_starGraph [DecidableEq V] (r : V) :
    (starGraph r).forgottenRevanIndex = (starGraph r).forgottenIndex := edgeRevanSum_starGraph r _ _
theorem revanSomborIndex_starGraph [DecidableEq V] (r : V) :
    (starGraph r).revanSomborIndex = (starGraph r).somborIndex := edgeRevanSum_starGraph r _ _
theorem Iso.firstRevanIndex_eq [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (e : G ≃g H) : G.firstRevanIndex = H.firstRevanIndex := e.edgeRevanSum_eq _ _
theorem Iso.secondRevanIndex_eq [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (e : G ≃g H) : G.secondRevanIndex = H.secondRevanIndex := e.edgeRevanSum_eq _ _
theorem Iso.forgottenRevanIndex_eq [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (e : G ≃g H) : G.forgottenRevanIndex = H.forgottenRevanIndex := e.edgeRevanSum_eq _ _
theorem Iso.revanSomborIndex_eq [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (e : G ≃g H) : G.revanSomborIndex = H.revanSomborIndex := e.edgeRevanSum_eq _ _
end RegularIsoStar
end AdditiveRevanIndices

/-! ### 4. Multiplicative Revan Indices ($R_{1\Pi}, R_{2\Pi}, FR_\Pi, RSO_\Pi$) -/

section MultiplicativeRevanIndices
section Defs
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The **multiplicative first Revan index** $R_{1\Pi}(G) = \prod_{uv \in E(G)} (r_u + r_v)$. -/
def mulFirstRevanIndex : ℝ :=
  G.edgeRevanProd (fun x y ↦ (x : ℝ) + (y : ℝ)) (fun _ _ ↦ add_comm _ _)
theorem mulFirstRevanIndex_def : G.mulFirstRevanIndex =
    G.edgeRevanProd (fun x y ↦ (x : ℝ) + (y : ℝ)) (fun _ _ ↦ add_comm _ _) := rfl
/-- The **multiplicative second Revan index** $R_{2\Pi}(G) = \prod_{uv \in E(G)} r_u r_v$. -/
def mulSecondRevanIndex : ℝ :=
  G.edgeRevanProd (fun x y ↦ (x : ℝ) * (y : ℝ)) (fun _ _ ↦ mul_comm _ _)
theorem mulSecondRevanIndex_def : G.mulSecondRevanIndex =
    G.edgeRevanProd (fun x y ↦ (x : ℝ) * (y : ℝ)) (fun _ _ ↦ mul_comm _ _) := rfl
/-- The **multiplicative forgotten Revan index**
$FR_\Pi(G) = \prod_{uv \in E(G)} (r_u^2 + r_v^2)$. -/
def mulForgottenRevanIndex : ℝ :=
  G.edgeRevanProd (fun x y ↦ (x : ℝ) ^ 2 + (y : ℝ) ^ 2) (fun _ _ ↦ add_comm _ _)
theorem mulForgottenRevanIndex_def : G.mulForgottenRevanIndex =
    G.edgeRevanProd (fun x y ↦ (x : ℝ) ^ 2 + (y : ℝ) ^ 2) (fun _ _ ↦ add_comm _ _) := rfl
/-- The **multiplicative Revan Sombor index**
$RSO_\Pi(G) = \prod_{uv \in E(G)} \sqrt{r_u^2 + r_v^2}$. -/
noncomputable def mulRevanSomborIndex : ℝ :=
  G.edgeRevanProd (fun x y ↦ Real.sqrt ((x : ℝ) ^ 2 + (y : ℝ) ^ 2))
    (fun _ _ ↦ by rw [add_comm ((_ : ℝ) ^ 2)])
theorem mulRevanSomborIndex_def : G.mulRevanSomborIndex =
    G.edgeRevanProd (fun x y ↦ Real.sqrt ((x : ℝ) ^ 2 + (y : ℝ) ^ 2))
      (fun _ _ ↦ by rw [add_comm ((_ : ℝ) ^ 2)]) := rfl
@[simp, grind =] theorem mulFirstRevanIndex_bot : (⊥ : SimpleGraph V).mulFirstRevanIndex = 1 :=
  edgeRevanProd_bot _ _
@[simp, grind =] theorem mulSecondRevanIndex_bot : (⊥ : SimpleGraph V).mulSecondRevanIndex = 1 :=
  edgeRevanProd_bot _ _
@[simp, grind =] theorem mulForgottenRevanIndex_bot :
    (⊥ : SimpleGraph V).mulForgottenRevanIndex = 1 := edgeRevanProd_bot _ _
@[simp, grind =] theorem mulRevanSomborIndex_bot : (⊥ : SimpleGraph V).mulRevanSomborIndex = 1 :=
  edgeRevanProd_bot _ _
theorem mulFirstRevanIndex_nonneg : 0 ≤ G.mulFirstRevanIndex :=
  G.edgeRevanProd_nonneg _ fun _ _ _ ↦ by positivity
theorem mulSecondRevanIndex_nonneg : 0 ≤ G.mulSecondRevanIndex :=
  G.edgeRevanProd_nonneg _ fun _ _ _ ↦ by positivity
theorem mulForgottenRevanIndex_nonneg : 0 ≤ G.mulForgottenRevanIndex :=
  G.edgeRevanProd_nonneg _ fun _ _ _ ↦ by positivity
theorem mulRevanSomborIndex_nonneg : 0 ≤ G.mulRevanSomborIndex :=
  G.edgeRevanProd_nonneg _ fun _ _ _ ↦ Real.sqrt_nonneg _

/-- Exact square-root identity $RSO_\Pi(G) = \sqrt{FR_\Pi(G)}$. -/
theorem mulRevanSomborIndex_eq_sqrt_mulForgottenRevanIndex :
    G.mulRevanSomborIndex = Real.sqrt G.mulForgottenRevanIndex :=
  G.edgeRevanProd_sqrt _ fun _ _ _ ↦ by positivity
/-- Exact squaring identity $RSO_\Pi(G)^2 = FR_\Pi(G)$. -/
@[simp, grind =] theorem sq_mulRevanSomborIndex :
    G.mulRevanSomborIndex ^ 2 = G.mulForgottenRevanIndex := by
  rw [G.mulRevanSomborIndex_eq_sqrt_mulForgottenRevanIndex,
    Real.sq_sqrt G.mulForgottenRevanIndex_nonneg]
/-- Unconditional half-logarithm identity $\ln RSO_\Pi(G) = \tfrac{1}{2} \ln FR_\Pi(G)$. -/
theorem log_mulRevanSomborIndex_eq_half_log_mulForgottenRevanIndex :
    Real.log G.mulRevanSomborIndex = Real.log G.mulForgottenRevanIndex / 2 := by
  rw [G.mulRevanSomborIndex_eq_sqrt_mulForgottenRevanIndex,
    Real.log_sqrt G.mulForgottenRevanIndex_nonneg]
/-- Exact vertex-power identity $R_{2\Pi}(G) = \prod_{u \in V} r_u^{d_u}$. -/
theorem mulSecondRevanIndex_eq_prod_revanDegree_pow_degree :
    G.mulSecondRevanIndex = ∏ u : V, (G.revanDegree u : ℝ) ^ G.degree u :=
  G.edgeRevanProd_mul_eq_prod_pow (fun r ↦ (r : ℝ))

/-- Zero-Revan-degree vanishing criteria across all four multiplicative Revan indices. -/
theorem mulFirstRevanIndex_eq_zero_of_adj_revanDegree_eq_zero {u v : V} (huv : G.Adj u v)
    (hu : G.revanDegree u = 0) (hv : G.revanDegree v = 0) : G.mulFirstRevanIndex = 0 :=
  G.edgeRevanProd_eq_zero_of_adj _ huv (by simp [hu, hv])
theorem mulSecondRevanIndex_eq_zero_of_adj_revanDegree_eq_zero {u v : V} (huv : G.Adj u v)
    (hu : G.revanDegree u = 0) : G.mulSecondRevanIndex = 0 :=
  G.edgeRevanProd_eq_zero_of_adj _ huv (by simp [hu])
theorem mulForgottenRevanIndex_eq_zero_of_adj_revanDegree_eq_zero {u v : V} (huv : G.Adj u v)
    (hu : G.revanDegree u = 0) (hv : G.revanDegree v = 0) : G.mulForgottenRevanIndex = 0 :=
  G.edgeRevanProd_eq_zero_of_adj _ huv (by simp [hu, hv])
theorem mulRevanSomborIndex_eq_zero_of_adj_revanDegree_eq_zero {u v : V} (huv : G.Adj u v)
    (hu : G.revanDegree u = 0) (hv : G.revanDegree v = 0) : G.mulRevanSomborIndex = 0 := by
  rw [G.mulRevanSomborIndex_eq_sqrt_mulForgottenRevanIndex,
    G.mulForgottenRevanIndex_eq_zero_of_adj_revanDegree_eq_zero huv hu hv, Real.sqrt_zero]

/-- AM–GM comparison inequality: $4^{|E(G)|}\, R_{2\Pi}(G) \le R_{1\Pi}(G)^2$. -/
theorem four_pow_mul_mulSecondRevanIndex_le_sq_mulFirstRevanIndex :
    (4 : ℝ) ^ #G.edgeFinset * G.mulSecondRevanIndex ≤ G.mulFirstRevanIndex ^ 2 := by
  rw [mulSecondRevanIndex_def, ← G.edgeRevanProd_mul_left (4 : ℝ), mulFirstRevanIndex_def,
    ← G.edgeRevanProd_pow _ 2]
  exact G.edgeRevanProd_le_edgeRevanProd _ _ (fun _ _ _ ↦ by positivity) fun u v _ ↦ by
    nlinarith [sq_nonneg ((G.revanDegree u : ℝ) - (G.revanDegree v : ℝ))]

theorem two_mul_minDegree_pow_le_mulFirstRevanIndex :
    (2 * (G.minDegree : ℝ)) ^ #G.edgeFinset ≤ G.mulFirstRevanIndex := by
  simpa only [two_mul, mulFirstRevanIndex_def] using
    G.pow_minDegree_le_edgeRevanProd_of_monotone _ (by positivity) revan_mono_add
theorem mulFirstRevanIndex_le_two_mul_maxDegree_pow :
    G.mulFirstRevanIndex ≤ (2 * (G.maxDegree : ℝ)) ^ #G.edgeFinset := by
  simpa only [two_mul, mulFirstRevanIndex_def] using
    G.edgeRevanProd_le_pow_maxDegree_of_monotone _ (by positivity) revan_mono_add
theorem minDegree_pow_two_mul_le_mulSecondRevanIndex :
    (G.minDegree : ℝ) ^ (2 * #G.edgeFinset) ≤ G.mulSecondRevanIndex := by
  have h := G.pow_minDegree_le_edgeRevanProd_of_monotone
    (w := fun x y ↦ (x : ℝ) * (y : ℝ)) (fun _ _ ↦ mul_comm _ _) (by positivity) revan_mono_mul
  rwa [← sq, ← pow_mul] at h
theorem mulSecondRevanIndex_le_maxDegree_pow_two_mul :
    G.mulSecondRevanIndex ≤ (G.maxDegree : ℝ) ^ (2 * #G.edgeFinset) := by
  have h := G.edgeRevanProd_le_pow_maxDegree_of_monotone
    (w := fun x y ↦ (x : ℝ) * (y : ℝ)) (fun _ _ ↦ mul_comm _ _) (by positivity) revan_mono_mul
  rwa [← sq, ← pow_mul] at h
theorem two_mul_minDegree_sq_pow_le_mulForgottenRevanIndex :
    (2 * (G.minDegree : ℝ) ^ 2) ^ #G.edgeFinset ≤ G.mulForgottenRevanIndex := by
  simpa only [two_mul, mulForgottenRevanIndex_def] using
    G.pow_minDegree_le_edgeRevanProd_of_monotone _ (by positivity) revan_mono_sq_add_sq
theorem mulForgottenRevanIndex_le_two_mul_maxDegree_sq_pow :
    G.mulForgottenRevanIndex ≤ (2 * (G.maxDegree : ℝ) ^ 2) ^ #G.edgeFinset := by
  simpa only [two_mul, mulForgottenRevanIndex_def] using
    G.edgeRevanProd_le_pow_maxDegree_of_monotone _ (by positivity) revan_mono_sq_add_sq
theorem sqrt_two_mul_minDegree_pow_le_mulRevanSomborIndex :
    (Real.sqrt 2 * (G.minDegree : ℝ)) ^ #G.edgeFinset ≤ G.mulRevanSomborIndex := by
  simpa only [revan_sqrt_sq_add_sq_self, mulRevanSomborIndex_def] using
    G.pow_minDegree_le_edgeRevanProd_of_monotone _ (by positivity) revan_mono_sqrt_sq_add_sq
theorem mulRevanSomborIndex_le_sqrt_two_mul_maxDegree_pow :
    G.mulRevanSomborIndex ≤ (Real.sqrt 2 * (G.maxDegree : ℝ)) ^ #G.edgeFinset := by
  simpa only [revan_sqrt_sq_add_sq_self, mulRevanSomborIndex_def] using
    G.edgeRevanProd_le_pow_maxDegree_of_monotone _ (by positivity) revan_mono_sqrt_sq_add_sq

/-! #### Positivity under `1 ≤ G.minDegree` and on connected graphs -/
private lemma revan_ge_one (hδ : 1 ≤ G.minDegree) (u : V) : (1 : ℝ) ≤ (G.revanDegree u : ℝ) := by
  exact_mod_cast G.one_le_revanDegree_of_one_le_minDegree hδ u
private lemma connected_one_le_edgeRevanProd (h : G.Connected) {w : ℕ → ℕ → ℝ}
    (hw : ∀ x y, w x y = w y x) (h1 : 1 ≤ G.minDegree → 1 ≤ G.edgeRevanProd w hw) :
    1 ≤ G.edgeRevanProd w hw := by
  cases subsingleton_or_nontrivial V
  · rw [G.edgeRevanProd_eq_one_of_subsingleton]
  · exact h1 h.one_le_minDegree

theorem one_le_mulFirstRevanIndex_of_one_le_minDegree (hδ : 1 ≤ G.minDegree) :
    1 ≤ G.mulFirstRevanIndex :=
  G.one_le_edgeRevanProd _ fun u v _ ↦ by linarith [G.revan_ge_one hδ u, G.revan_ge_one hδ v]
theorem mulFirstRevanIndex_pos_of_one_le_minDegree (hδ : 1 ≤ G.minDegree) :
    0 < G.mulFirstRevanIndex :=
  zero_lt_one.trans_le (G.one_le_mulFirstRevanIndex_of_one_le_minDegree hδ)
theorem one_le_mulSecondRevanIndex_of_one_le_minDegree (hδ : 1 ≤ G.minDegree) :
    1 ≤ G.mulSecondRevanIndex :=
  G.one_le_edgeRevanProd _ fun u v _ ↦
    one_le_mul_of_one_le_of_one_le (G.revan_ge_one hδ u) (G.revan_ge_one hδ v)
theorem mulSecondRevanIndex_pos_of_one_le_minDegree (hδ : 1 ≤ G.minDegree) :
    0 < G.mulSecondRevanIndex :=
  zero_lt_one.trans_le (G.one_le_mulSecondRevanIndex_of_one_le_minDegree hδ)
theorem one_le_mulForgottenRevanIndex_of_one_le_minDegree (hδ : 1 ≤ G.minDegree) :
    1 ≤ G.mulForgottenRevanIndex :=
  G.one_le_edgeRevanProd _ fun u v _ ↦ by
    have hu := G.revan_ge_one hδ u; have hv := G.revan_ge_one hδ v; nlinarith
theorem mulForgottenRevanIndex_pos_of_one_le_minDegree (hδ : 1 ≤ G.minDegree) :
    0 < G.mulForgottenRevanIndex :=
  zero_lt_one.trans_le (G.one_le_mulForgottenRevanIndex_of_one_le_minDegree hδ)
theorem one_le_mulRevanSomborIndex_of_one_le_minDegree (hδ : 1 ≤ G.minDegree) :
    1 ≤ G.mulRevanSomborIndex := by
  rw [G.mulRevanSomborIndex_eq_sqrt_mulForgottenRevanIndex]
  exact Real.one_le_sqrt.mpr (G.one_le_mulForgottenRevanIndex_of_one_le_minDegree hδ)
theorem mulRevanSomborIndex_pos_of_one_le_minDegree (hδ : 1 ≤ G.minDegree) :
    0 < G.mulRevanSomborIndex :=
  zero_lt_one.trans_le (G.one_le_mulRevanSomborIndex_of_one_le_minDegree hδ)

variable {G} in
/-- On every finite connected simple graph (including `Subsingleton V`), $1 \le R_{1\Pi}(G)$. -/
theorem Connected.one_le_mulFirstRevanIndex (h : G.Connected) : 1 ≤ G.mulFirstRevanIndex :=
  G.connected_one_le_edgeRevanProd h _ G.one_le_mulFirstRevanIndex_of_one_le_minDegree
variable {G} in
/-- On every finite connected simple graph (including `Subsingleton V`), $1 \le R_{2\Pi}(G)$. -/
theorem Connected.one_le_mulSecondRevanIndex (h : G.Connected) : 1 ≤ G.mulSecondRevanIndex :=
  G.connected_one_le_edgeRevanProd h _ G.one_le_mulSecondRevanIndex_of_one_le_minDegree
variable {G} in
/-- On every finite connected simple graph (including `Subsingleton V`), $1 \le FR_\Pi(G)$. -/
theorem Connected.one_le_mulForgottenRevanIndex (h : G.Connected) :
    1 ≤ G.mulForgottenRevanIndex :=
  G.connected_one_le_edgeRevanProd h _ G.one_le_mulForgottenRevanIndex_of_one_le_minDegree
variable {G} in
/-- On every finite connected simple graph (including `Subsingleton V`), $1 \le RSO_\Pi(G)$. -/
theorem Connected.one_le_mulRevanSomborIndex (h : G.Connected) : 1 ≤ G.mulRevanSomborIndex :=
  G.connected_one_le_edgeRevanProd h _ G.one_le_mulRevanSomborIndex_of_one_le_minDegree

/-! #### Guarded logarithmic bridges & `[δ, Δ]` log bounds under `1 ≤ G.minDegree` -/
/-- Guarded logarithmic bridge $\ln R_{1\Pi}(G) = \sum_{uv \in E(G)} \ln(r_u + r_v)$. -/
theorem log_mulFirstRevanIndex_of_one_le_minDegree (hδ : 1 ≤ G.minDegree) :
    Real.log G.mulFirstRevanIndex =
      G.edgeRevanSum (fun x y ↦ Real.log ((x : ℝ) + (y : ℝ))) (fun _ _ ↦ by rw [add_comm]) :=
  G.log_edgeRevanProd _ fun u v _ ↦ by linarith [G.revan_ge_one hδ u, G.revan_ge_one hδ v]
/-- Guarded logarithmic bridge $\ln R_{2\Pi}(G) = \sum_{uv \in E(G)} \ln(r_u r_v)$. -/
theorem log_mulSecondRevanIndex_of_one_le_minDegree (hδ : 1 ≤ G.minDegree) :
    Real.log G.mulSecondRevanIndex =
      G.edgeRevanSum (fun x y ↦ Real.log ((x : ℝ) * (y : ℝ))) (fun _ _ ↦ by rw [mul_comm]) :=
  G.log_edgeRevanProd _ fun u v _ ↦ by
    have hu := G.revan_ge_one hδ u; have hv := G.revan_ge_one hδ v; positivity
/-- Guarded vertex-logarithm identity $\ln R_{2\Pi}(G) = \sum_{u \in V} d_u \ln r_u$. -/
theorem log_mulSecondRevanIndex_eq_sum_degree_mul_log_of_one_le_minDegree
    (hδ : 1 ≤ G.minDegree) : Real.log G.mulSecondRevanIndex =
      ∑ u : V, (G.degree u : ℝ) * Real.log (G.revanDegree u : ℝ) := by
  rw [G.mulSecondRevanIndex_eq_prod_revanDegree_pow_degree, Real.log_prod]
  · exact Finset.sum_congr rfl fun u _ ↦ Real.log_pow _ _
  · exact fun u _ ↦ pow_ne_zero _ (lt_of_lt_of_le zero_lt_one (G.revan_ge_one hδ u)).ne'
/-- Guarded logarithmic bridge $\ln FR_\Pi(G) = \sum_{uv \in E(G)} \ln(r_u^2 + r_v^2)$. -/
theorem log_mulForgottenRevanIndex_of_one_le_minDegree (hδ : 1 ≤ G.minDegree) :
    Real.log G.mulForgottenRevanIndex =
      G.edgeRevanSum (fun x y ↦ Real.log ((x : ℝ) ^ 2 + (y : ℝ) ^ 2))
        (fun _ _ ↦ by rw [add_comm ((_ : ℝ) ^ 2)]) :=
  G.log_edgeRevanProd _ fun u v _ ↦ by
    have hu := G.revan_ge_one hδ u; have hv := G.revan_ge_one hδ v; positivity
/-- Guarded logarithmic bridge $\ln RSO_\Pi(G) = \sum_{uv \in E(G)} \ln\sqrt{r_u^2 + r_v^2}$. -/
theorem log_mulRevanSomborIndex_of_one_le_minDegree (hδ : 1 ≤ G.minDegree) :
    Real.log G.mulRevanSomborIndex =
      G.edgeRevanSum (fun x y ↦ Real.log (Real.sqrt ((x : ℝ) ^ 2 + (y : ℝ) ^ 2)))
        (fun _ _ ↦ by rw [add_comm ((_ : ℝ) ^ 2)]) :=
  G.log_edgeRevanProd _ fun u v _ ↦ by
    have hu := G.revan_ge_one hδ u; have hv := G.revan_ge_one hδ v; positivity
theorem card_mul_log_two_mul_minDegree_le_log_mulFirstRevanIndex (hδ : 1 ≤ G.minDegree) :
    (#G.edgeFinset : ℝ) * Real.log (2 * (G.minDegree : ℝ)) ≤ Real.log G.mulFirstRevanIndex :=
  revan_le_log_pow (mul_pos zero_lt_two (Nat.cast_pos.mpr hδ))
    G.two_mul_minDegree_pow_le_mulFirstRevanIndex
theorem log_mulFirstRevanIndex_le_card_mul_log_two_mul_maxDegree (hδ : 1 ≤ G.minDegree) :
    Real.log G.mulFirstRevanIndex ≤ (#G.edgeFinset : ℝ) * Real.log (2 * (G.maxDegree : ℝ)) :=
  revan_log_pow_le (G.mulFirstRevanIndex_pos_of_one_le_minDegree hδ)
    (mul_pos zero_lt_two (Nat.cast_pos.mpr (hδ.trans G.minDegree_le_maxDegree)))
    G.mulFirstRevanIndex_le_two_mul_maxDegree_pow
theorem two_mul_card_mul_log_minDegree_le_log_mulSecondRevanIndex (hδ : 1 ≤ G.minDegree) :
    2 * (#G.edgeFinset : ℝ) * Real.log (G.minDegree : ℝ) ≤ Real.log G.mulSecondRevanIndex := by
  simpa [Nat.cast_mul, Nat.cast_ofNat] using
    revan_le_log_pow (Nat.cast_pos.mpr hδ) G.minDegree_pow_two_mul_le_mulSecondRevanIndex
theorem log_mulSecondRevanIndex_le_two_mul_card_mul_log_maxDegree (hδ : 1 ≤ G.minDegree) :
    Real.log G.mulSecondRevanIndex ≤ 2 * (#G.edgeFinset : ℝ) * Real.log (G.maxDegree : ℝ) := by
  simpa [Nat.cast_mul, Nat.cast_ofNat] using
    revan_log_pow_le (G.mulSecondRevanIndex_pos_of_one_le_minDegree hδ)
      (Nat.cast_pos.mpr (hδ.trans G.minDegree_le_maxDegree))
      G.mulSecondRevanIndex_le_maxDegree_pow_two_mul
theorem card_mul_log_two_mul_minDegree_sq_le_log_mulForgottenRevanIndex (hδ : 1 ≤ G.minDegree) :
    (#G.edgeFinset : ℝ) * Real.log (2 * (G.minDegree : ℝ) ^ 2) ≤
      Real.log G.mulForgottenRevanIndex :=
  revan_le_log_pow (mul_pos zero_lt_two (sq_pos_of_pos (Nat.cast_pos.mpr hδ)))
    G.two_mul_minDegree_sq_pow_le_mulForgottenRevanIndex
theorem log_mulForgottenRevanIndex_le_card_mul_log_two_mul_maxDegree_sq (hδ : 1 ≤ G.minDegree) :
    Real.log G.mulForgottenRevanIndex ≤
      (#G.edgeFinset : ℝ) * Real.log (2 * (G.maxDegree : ℝ) ^ 2) :=
  revan_log_pow_le (G.mulForgottenRevanIndex_pos_of_one_le_minDegree hδ)
    (mul_pos zero_lt_two (sq_pos_of_pos (Nat.cast_pos.mpr (hδ.trans G.minDegree_le_maxDegree))))
    G.mulForgottenRevanIndex_le_two_mul_maxDegree_sq_pow
theorem card_mul_log_sqrt_two_mul_minDegree_le_log_mulRevanSomborIndex (hδ : 1 ≤ G.minDegree) :
    (#G.edgeFinset : ℝ) * Real.log (Real.sqrt 2 * (G.minDegree : ℝ)) ≤
      Real.log G.mulRevanSomborIndex :=
  revan_le_log_pow (mul_pos (Real.sqrt_pos.mpr zero_lt_two) (Nat.cast_pos.mpr hδ))
    G.sqrt_two_mul_minDegree_pow_le_mulRevanSomborIndex
theorem log_mulRevanSomborIndex_le_card_mul_log_sqrt_two_mul_maxDegree (hδ : 1 ≤ G.minDegree) :
    Real.log G.mulRevanSomborIndex ≤
      (#G.edgeFinset : ℝ) * Real.log (Real.sqrt 2 * (G.maxDegree : ℝ)) :=
  revan_log_pow_le (G.mulRevanSomborIndex_pos_of_one_le_minDegree hδ)
    (mul_pos (Real.sqrt_pos.mpr zero_lt_two)
      (Nat.cast_pos.mpr (hδ.trans G.minDegree_le_maxDegree)))
    G.mulRevanSomborIndex_le_sqrt_two_mul_maxDegree_pow

/-! #### Unconditional nonnegativity and global cubic bounds on `|Real.log (RX_Π G)|` -/
private lemma log_edgeRevanProd_nonneg_of_nat {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x)
    (f : ℕ → ℕ → ℕ) (hf : ∀ x y, f x y = f y x) (hcast : ∀ x y, (f x y : ℝ) = w x y) :
    0 ≤ Real.log (G.edgeRevanProd w hw) := by
  let N := ∏ e ∈ G.edgeFinset,
    Sym2.lift ⟨fun u v ↦ f (G.revanDegree u) (G.revanDegree v), fun _ _ ↦ hf _ _⟩ e
  have heq : G.edgeRevanProd w hw = (N : ℝ) := by
    rw [edgeRevanProd_def, edgeWeightProd_def, Nat.cast_prod]
    exact Finset.prod_congr rfl fun e _ ↦ by
      induction e using Sym2.ind with | _ u v => exact (hcast _ _).symm
  rw [heq]; rcases Nat.eq_zero_or_pos N with hN | hN
  · simp [hN]
  · exact Real.log_nonneg (by exact_mod_cast hN)
/-- Unconditional nonnegativity $0 \le \ln R_{1\Pi}(G)$ (via `Real.log 0 = 0`). -/
theorem log_mulFirstRevanIndex_nonneg : 0 ≤ Real.log G.mulFirstRevanIndex :=
  G.log_edgeRevanProd_nonneg_of_nat _ (fun x y ↦ x + y) Nat.add_comm (fun _ _ ↦ Nat.cast_add _ _)
/-- Unconditional nonnegativity $0 \le \ln R_{2\Pi}(G)$. -/
theorem log_mulSecondRevanIndex_nonneg : 0 ≤ Real.log G.mulSecondRevanIndex :=
  G.log_edgeRevanProd_nonneg_of_nat _ (fun x y ↦ x * y) Nat.mul_comm (fun _ _ ↦ Nat.cast_mul _ _)
/-- Unconditional nonnegativity $0 \le \ln FR_\Pi(G)$. -/
theorem log_mulForgottenRevanIndex_nonneg : 0 ≤ Real.log G.mulForgottenRevanIndex :=
  G.log_edgeRevanProd_nonneg_of_nat _ (fun x y ↦ x ^ 2 + y ^ 2) (fun _ _ ↦ Nat.add_comm _ _)
    (fun _ _ ↦ by push_cast; rfl)
/-- Unconditional nonnegativity $0 \le \ln RSO_\Pi(G)$. -/
theorem log_mulRevanSomborIndex_nonneg : 0 ≤ Real.log G.mulRevanSomborIndex := by
  rw [G.log_mulRevanSomborIndex_eq_half_log_mulForgottenRevanIndex]
  exact div_nonneg G.log_mulForgottenRevanIndex_nonneg zero_le_two

private lemma log_le_of_pow_maxDegree {Y c : ℝ} {k : ℕ} (hc : 0 < c) (hY0 : 0 ≤ Y)
    (hYu : Y ≤ (c * (G.maxDegree : ℝ)) ^ (k * #G.edgeFinset)) :
    Real.log Y ≤ (k : ℝ) * (c / 2) * (Fintype.card V : ℝ) ^ 3 := by
  have h0 : 0 ≤ (k : ℝ) * (c / 2) * (Fintype.card V : ℝ) ^ 3 := by positivity
  by_cases hY1 : Y ≤ 1
  · rcases eq_or_lt_of_le hY0 with rfl | hYp
    · simpa only [Real.log_zero] using h0
    · exact (Real.log_nonpos hYp.le hY1).trans h0
  · push Not at hY1
    have hpow1 : 1 < (c * (G.maxDegree : ℝ)) ^ (k * #G.edgeFinset) := hY1.trans_le hYu
    have hΔpos : 0 < c * (G.maxDegree : ℝ) := by
      rcases Nat.eq_zero_or_pos G.maxDegree with hΔ0 | hΔp
      · rw [hΔ0, Nat.cast_zero, mul_zero] at hpow1
        rcases Nat.eq_zero_or_pos (k * #G.edgeFinset) with hk0 | hkp
        · simp [hk0] at hpow1
        · rw [zero_pow hkp.ne'] at hpow1; linarith
      · exact mul_pos hc (Nat.cast_pos.mpr hΔp)
    have hlog1 : Real.log Y ≤ (k : ℝ) * (#G.edgeFinset : ℝ) * Real.log (c * (G.maxDegree : ℝ)) := by
      have h := Real.log_le_log (zero_lt_one.trans hY1) hYu; rwa [Real.log_pow, Nat.cast_mul] at h
    have hΔle : G.maxDegree ≤ Fintype.card V := by
      rcases isEmpty_or_nonempty V with hE | hN
      · simp
      · exact G.maxDegree_lt_card_verts.le
    have hlog_le : Real.log (c * (G.maxDegree : ℝ)) ≤ c * (Fintype.card V : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hΔpos,
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hΔle) hc.le]
    rcases le_or_gt (Real.log (c * (G.maxDegree : ℝ))) 0 with hlog0 | hlogp
    · exact (hlog1.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hlog0)).trans h0
    · calc Real.log Y
          ≤ (k : ℝ) * (#G.edgeFinset : ℝ) * Real.log (c * (G.maxDegree : ℝ)) := hlog1
        _ ≤ (k : ℝ) * ((Fintype.card V : ℝ) ^ 2 / 2) * (c * (Fintype.card V : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (revan_card_edgeFinset_le_half_sq G)
              (Nat.cast_nonneg k)) hlog_le hlogp.le (by positivity)
        _ = (k : ℝ) * (c / 2) * (Fintype.card V : ℝ) ^ 3 := by ring

/-- Unconditional global cubic bound $|\ln R_{1\Pi}(G)| \le |V|^3$. -/
theorem abs_log_mulFirstRevanIndex_le_card_cube :
    |Real.log G.mulFirstRevanIndex| ≤ (Fintype.card V : ℝ) ^ 3 := by
  rw [abs_of_nonneg G.log_mulFirstRevanIndex_nonneg]
  have := G.log_le_of_pow_maxDegree (k := 1) two_pos G.mulFirstRevanIndex_nonneg
    (by simpa only [one_mul] using G.mulFirstRevanIndex_le_two_mul_maxDegree_pow); linarith
/-- Unconditional global cubic bound $|\ln R_{2\Pi}(G)| \le |V|^3$. -/
theorem abs_log_mulSecondRevanIndex_le_card_cube :
    |Real.log G.mulSecondRevanIndex| ≤ (Fintype.card V : ℝ) ^ 3 := by
  rw [abs_of_nonneg G.log_mulSecondRevanIndex_nonneg]
  have := G.log_le_of_pow_maxDegree (k := 2) one_pos G.mulSecondRevanIndex_nonneg
    (by simpa only [one_mul] using G.mulSecondRevanIndex_le_maxDegree_pow_two_mul); linarith
/-- Unconditional global cubic bound $|\ln RSO_\Pi(G)| \le |V|^3$. -/
theorem abs_log_mulRevanSomborIndex_le_card_cube :
    |Real.log G.mulRevanSomborIndex| ≤ (Fintype.card V : ℝ) ^ 3 := by
  rw [abs_of_nonneg G.log_mulRevanSomborIndex_nonneg]
  have h := G.log_le_of_pow_maxDegree (k := 1) (Real.sqrt_pos.mpr two_pos)
    G.mulRevanSomborIndex_nonneg
    (by simpa only [one_mul] using G.mulRevanSomborIndex_le_sqrt_two_mul_maxDegree_pow)
  have hs2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
  nlinarith [pow_nonneg (Nat.cast_nonneg (Fintype.card V) : (0 : ℝ) ≤ _) 3]
/-- Unconditional global cubic bound $|\ln FR_\Pi(G)| \le 2|V|^3$. -/
theorem abs_log_mulForgottenRevanIndex_le_two_mul_card_cube :
    |Real.log G.mulForgottenRevanIndex| ≤ 2 * (Fintype.card V : ℝ) ^ 3 := by
  rw [abs_of_nonneg G.log_mulForgottenRevanIndex_nonneg]
  have h := G.abs_log_mulRevanSomborIndex_le_card_cube
  rw [abs_of_nonneg G.log_mulRevanSomborIndex_nonneg,
    G.log_mulRevanSomborIndex_eq_half_log_mulForgottenRevanIndex] at h; linarith
end Defs

section RegularIsoStar
variable {V W : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem IsRegularOfDegree.mulFirstRevanIndex_eq {d : ℕ} (h : G.IsRegularOfDegree d) :
    G.mulFirstRevanIndex = (2 * (d : ℝ)) ^ #G.edgeFinset := by
  rw [mulFirstRevanIndex_def, h.edgeRevanProd_eq, two_mul]
theorem IsRegularOfDegree.mulSecondRevanIndex_eq {d : ℕ} (h : G.IsRegularOfDegree d) :
    G.mulSecondRevanIndex = (d : ℝ) ^ (2 * #G.edgeFinset) := by
  rw [mulSecondRevanIndex_def, h.edgeRevanProd_eq, ← sq, ← pow_mul]
theorem IsRegularOfDegree.mulForgottenRevanIndex_eq {d : ℕ} (h : G.IsRegularOfDegree d) :
    G.mulForgottenRevanIndex = (2 * (d : ℝ) ^ 2) ^ #G.edgeFinset := by
  rw [mulForgottenRevanIndex_def, h.edgeRevanProd_eq, two_mul]
theorem IsRegularOfDegree.mulRevanSomborIndex_eq {d : ℕ} (h : G.IsRegularOfDegree d) :
    G.mulRevanSomborIndex = (Real.sqrt 2 * (d : ℝ)) ^ #G.edgeFinset := by
  rw [mulRevanSomborIndex_def, h.edgeRevanProd_eq, revan_sqrt_sq_add_sq_self]
theorem IsRegular.mulFirstRevanIndex_eq_mulFirstZagrebIndex (h : G.IsRegular) :
    G.mulFirstRevanIndex = G.mulFirstZagrebIndex := h.edgeRevanProd_eq_edgeDegreeProd _ _
theorem IsRegular.mulSecondRevanIndex_eq_mulSecondZagrebIndex (h : G.IsRegular) :
    G.mulSecondRevanIndex = G.mulSecondZagrebIndex := h.edgeRevanProd_eq_edgeDegreeProd _ _
theorem IsRegular.mulForgottenRevanIndex_eq_mulForgottenIndex (h : G.IsRegular) :
    G.mulForgottenRevanIndex = G.mulForgottenIndex := h.edgeRevanProd_eq_edgeDegreeProd _ _
theorem IsRegular.mulRevanSomborIndex_eq_mulSomborIndex (h : G.IsRegular) :
    G.mulRevanSomborIndex = G.mulSomborIndex := h.edgeRevanProd_eq_edgeDegreeProd _ _
theorem IsRegular.mulSecondRevanIndex_eq_prod_revanDegree_pow_revanDegree (h : G.IsRegular) :
    G.mulSecondRevanIndex = ∏ u : V, (G.revanDegree u : ℝ) ^ G.revanDegree u := by
  rw [G.mulSecondRevanIndex_eq_prod_revanDegree_pow_degree]
  exact Finset.prod_congr rfl fun u _ ↦ by rw [h.revanDegree_eq_degree u]
theorem mulFirstRevanIndex_top [DecidableEq V] : (⊤ : SimpleGraph V).mulFirstRevanIndex =
    (2 * ((Fintype.card V - 1 : ℕ) : ℝ)) ^ (Fintype.card V).choose 2 := by
  rw [IsRegularOfDegree.top.mulFirstRevanIndex_eq, card_edgeFinset_top_eq_card_choose_two]
theorem mulSecondRevanIndex_top [DecidableEq V] : (⊤ : SimpleGraph V).mulSecondRevanIndex =
    ((Fintype.card V - 1 : ℕ) : ℝ) ^ (2 * (Fintype.card V).choose 2) := by
  rw [IsRegularOfDegree.top.mulSecondRevanIndex_eq, card_edgeFinset_top_eq_card_choose_two]
theorem mulForgottenRevanIndex_top [DecidableEq V] : (⊤ : SimpleGraph V).mulForgottenRevanIndex =
    (2 * ((Fintype.card V - 1 : ℕ) : ℝ) ^ 2) ^ (Fintype.card V).choose 2 := by
  rw [IsRegularOfDegree.top.mulForgottenRevanIndex_eq, card_edgeFinset_top_eq_card_choose_two]
theorem mulRevanSomborIndex_top [DecidableEq V] : (⊤ : SimpleGraph V).mulRevanSomborIndex =
    (Real.sqrt 2 * ((Fintype.card V - 1 : ℕ) : ℝ)) ^ (Fintype.card V).choose 2 := by
  rw [IsRegularOfDegree.top.mulRevanSomborIndex_eq, card_edgeFinset_top_eq_card_choose_two]
theorem mulFirstRevanIndex_starGraph [DecidableEq V] (r : V) :
    (starGraph r).mulFirstRevanIndex = (starGraph r).mulFirstZagrebIndex :=
  edgeRevanProd_starGraph r _ _
theorem mulSecondRevanIndex_starGraph [DecidableEq V] (r : V) :
    (starGraph r).mulSecondRevanIndex = (starGraph r).mulSecondZagrebIndex :=
  edgeRevanProd_starGraph r _ _
theorem mulForgottenRevanIndex_starGraph [DecidableEq V] (r : V) :
    (starGraph r).mulForgottenRevanIndex = (starGraph r).mulForgottenIndex :=
  edgeRevanProd_starGraph r _ _
theorem mulRevanSomborIndex_starGraph [DecidableEq V] (r : V) :
    (starGraph r).mulRevanSomborIndex = (starGraph r).mulSomborIndex :=
  edgeRevanProd_starGraph r _ _
theorem Iso.mulFirstRevanIndex_eq [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (e : G ≃g H) : G.mulFirstRevanIndex = H.mulFirstRevanIndex := e.edgeRevanProd_eq _ _
theorem Iso.mulSecondRevanIndex_eq [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (e : G ≃g H) : G.mulSecondRevanIndex = H.mulSecondRevanIndex := e.edgeRevanProd_eq _ _
theorem Iso.mulForgottenRevanIndex_eq [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (e : G ≃g H) : G.mulForgottenRevanIndex = H.mulForgottenRevanIndex := e.edgeRevanProd_eq _ _
theorem Iso.mulRevanSomborIndex_eq [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (e : G ≃g H) : G.mulRevanSomborIndex = H.mulRevanSomborIndex := e.edgeRevanProd_eq _ _
end RegularIsoStar
end MultiplicativeRevanIndices

/-! ### 5. Concrete `[Nontrivial]` Witnesses and Separation Theorems -/

section Witnesses

private def singleEdgeFin3 : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)
  symm := ⟨fun _ _ h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩
private instance instDecidableRelSingleEdgeFin3 : DecidableRel singleEdgeFin3.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)))

/-- Disconnected non-empty zero-Revan-degree witness on `Fin 3`: the single-edge graph `{0, 1}`
with isolated vertex `2` has `edgeFinset.Nonempty`, is disconnected, and satisfies
$R_{1\Pi} = R_{2\Pi} = FR_\Pi = RSO_\Pi = 0$. -/
theorem exists_nonempty_edgeFinset_mulRevanIndices_eq_zero_fin3 :
    ∃ G : SimpleGraph (Fin 3), ∀ [DecidableRel G.Adj],
      ¬ G.Connected ∧ G.edgeFinset.Nonempty ∧
        G.mulFirstRevanIndex = 0 ∧ G.mulSecondRevanIndex = 0 ∧
          G.mulForgottenRevanIndex = 0 ∧ G.mulRevanSomborIndex = 0 := by
  refine ⟨singleEdgeFin3, ?_⟩
  intro hDec; obtain rfl : hDec = instDecidableRelSingleEdgeFin3 := Subsingleton.elim _ _
  have hadj : singleEdgeFin3.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
  have hne : singleEdgeFin3.edgeFinset.Nonempty := ⟨s(0, 1), singleEdgeFin3.mem_edgeFinset.mpr hadj⟩
  have hmin : singleEdgeFin3.minDegree = 0 := by decide
  have hmax : singleEdgeFin3.maxDegree = 1 := by decide
  have hd0 : singleEdgeFin3.degree 0 = 1 := by decide
  have hd1 : singleEdgeFin3.degree 1 = 1 := by decide
  have hr0 : singleEdgeFin3.revanDegree 0 = 0 := by rw [revanDegree_def, hmax, hmin, hd0]
  have hr1 : singleEdgeFin3.revanDegree 1 = 0 := by rw [revanDegree_def, hmax, hmin, hd1]
  have hnc : ¬ singleEdgeFin3.Connected := fun hc ↦ by have := hc.one_le_minDegree; omega
  exact ⟨hnc, hne,
    singleEdgeFin3.mulFirstRevanIndex_eq_zero_of_adj_revanDegree_eq_zero hadj hr0 hr1,
    singleEdgeFin3.mulSecondRevanIndex_eq_zero_of_adj_revanDegree_eq_zero hadj hr0,
    singleEdgeFin3.mulForgottenRevanIndex_eq_zero_of_adj_revanDegree_eq_zero hadj hr0 hr1,
    singleEdgeFin3.mulRevanSomborIndex_eq_zero_of_adj_revanDegree_eq_zero hadj hr0 hr1⟩

private lemma pathGraph_three_degrees :
    (pathGraph 3).degree 0 = 1 ∧ (pathGraph 3).degree 1 = 2 ∧ (pathGraph 3).degree 2 = 1 ∧
      (pathGraph 3).maxDegree = 2 ∧ (pathGraph 3).minDegree = 1 := by decide
private lemma pathGraph_three_revanDegrees :
    (pathGraph 3).revanDegree 0 = 2 ∧ (pathGraph 3).revanDegree 1 = 1 ∧
      (pathGraph 3).revanDegree 2 = 2 := by
  obtain ⟨d0, d1, d2, hmax, hmin⟩ := pathGraph_three_degrees
  simp [revanDegree_def, d0, d1, d2, hmax, hmin]

/-- Separation on $P_3$ (`pathGraph 3`): $R_1(P_3) = 6 \ne 9 = \sum_{u} r_u^2$. -/
theorem firstRevanIndex_pathGraph_three_ne_sum_revanDegree_sq :
    (pathGraph 3).firstRevanIndex ≠ ∑ u : Fin 3, ((pathGraph 3).revanDegree u : ℝ) ^ 2 := by
  obtain ⟨d0, d1, d2, _, _⟩ := pathGraph_three_degrees
  obtain ⟨r0, r1, r2⟩ := pathGraph_three_revanDegrees
  rw [firstRevanIndex_eq_sum_degree_mul_revanDegree, Fin.sum_univ_three, Fin.sum_univ_three,
    d0, d1, d2, r0, r1, r2]; norm_num
/-- Separation on $P_3$ (`pathGraph 3`): $FR(P_3) = 10 \ne 17 = \sum_{u} r_u^3$. -/
theorem forgottenRevanIndex_pathGraph_three_ne_sum_revanDegree_cube :
    (pathGraph 3).forgottenRevanIndex ≠ ∑ u : Fin 3, ((pathGraph 3).revanDegree u : ℝ) ^ 3 := by
  obtain ⟨d0, d1, d2, _, _⟩ := pathGraph_three_degrees
  obtain ⟨r0, r1, r2⟩ := pathGraph_three_revanDegrees
  rw [forgottenRevanIndex_eq_sum_degree_mul_revanDegree_sq, Fin.sum_univ_three, Fin.sum_univ_three,
    d0, d1, d2, r0, r1, r2]; norm_num
/-- Separation on $P_3$ (`pathGraph 3`): $R_{2\Pi}(P_3) = 4 \ne 16 = \prod_{u} r_u^{r_u}$. -/
theorem mulSecondRevanIndex_pathGraph_three_ne_prod_revanDegree_pow_revanDegree :
    (pathGraph 3).mulSecondRevanIndex ≠
      ∏ u : Fin 3, ((pathGraph 3).revanDegree u : ℝ) ^ (pathGraph 3).revanDegree u := by
  obtain ⟨d0, d1, d2, _, _⟩ := pathGraph_three_degrees
  obtain ⟨r0, r1, r2⟩ := pathGraph_three_revanDegrees
  rw [mulSecondRevanIndex_eq_prod_revanDegree_pow_degree, Fin.prod_univ_three, Fin.prod_univ_three,
    d0, d1, d2, r0, r1, r2]; norm_num

/-- Explicit evaluation on $K_3$: $R_{1\Pi}(K_3) = 64$. -/
theorem mulFirstRevanIndex_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).mulFirstRevanIndex = 64 := by
  rw [mulFirstRevanIndex_top]; norm_num
/-- Explicit evaluation on $C_4$ (`cycleGraph 4`): $R_{1\Pi}(C_4) = 256$. -/
theorem mulFirstRevanIndex_cycleGraph_four : (cycleGraph 4).mulFirstRevanIndex = 256 := by
  have hreg : (cycleGraph 4).IsRegularOfDegree 2 := fun _ ↦ cycleGraph_degree_three_le (n := 1)
  have hm : #(cycleGraph 4).edgeFinset = 4 := by decide
  rw [hreg.mulFirstRevanIndex_eq, hm]; norm_num
/-- Sharp $2$-regular ratio separation: both $K_3$ and $C_4$ are $2$-regular ($\bar{r} = 2$), yet
$R_{1\Pi}(K_3) / 3 = 64 / 3 \ne 64 = R_{1\Pi}(C_4) / 4$. -/
theorem mulFirstRevanIndex_div_card_top_three_ne_cycleGraph_four :
    (⊤ : SimpleGraph (Fin 3)).averageRevanDegree = (cycleGraph 4).averageRevanDegree ∧
      (⊤ : SimpleGraph (Fin 3)).mulFirstRevanIndex / (Fintype.card (Fin 3) : ℝ) ≠
        (cycleGraph 4).mulFirstRevanIndex / (Fintype.card (Fin 4) : ℝ) := by
  have hK3 : (⊤ : SimpleGraph (Fin 3)).IsRegularOfDegree 2 := IsRegularOfDegree.top
  have hC4 : (cycleGraph 4).IsRegularOfDegree 2 := fun _ ↦ cycleGraph_degree_three_le (n := 1)
  refine ⟨by rw [hK3.averageRevanDegree_eq, hC4.averageRevanDegree_eq], ?_⟩
  rw [mulFirstRevanIndex_top_fin_three, mulFirstRevanIndex_cycleGraph_four]; norm_num
/-- Existential witness that the unlogged ratio $R_{1\Pi}(G) / |V|$ is not determined by
$\bar{r}(G)$ even among $2$-regular graphs. -/
theorem mulFirstRevanIndex_div_card_ne_of_two_regular :
    ∃ (G₁ : SimpleGraph (Fin 3)) (G₂ : SimpleGraph (Fin 4)),
      ∀ [DecidableRel G₁.Adj] [DecidableRel G₂.Adj],
        G₁.IsRegularOfDegree 2 ∧ G₂.IsRegularOfDegree 2 ∧
          G₁.averageRevanDegree = G₂.averageRevanDegree ∧
            G₁.mulFirstRevanIndex / (Fintype.card (Fin 3) : ℝ) ≠
              G₂.mulFirstRevanIndex / (Fintype.card (Fin 4) : ℝ) := by
  let d₁ : DecidableRel (⊤ : SimpleGraph (Fin 3)).Adj := inferInstance
  let d₂ : DecidableRel (cycleGraph 4).Adj := inferInstance
  refine ⟨⊤, cycleGraph 4, ?_⟩
  intro h₁ h₂
  obtain rfl : h₁ = d₁ := Subsingleton.elim _ _
  obtain rfl : h₂ = d₂ := Subsingleton.elim _ _
  exact ⟨IsRegularOfDegree.top, fun _ ↦ cycleGraph_degree_three_le (n := 1),
    mulFirstRevanIndex_div_card_top_three_ne_cycleGraph_four.1,
    mulFirstRevanIndex_div_card_top_three_ne_cycleGraph_four.2⟩

end Witnesses

end SimpleGraph
