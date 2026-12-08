/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.TopologicalIndex.Degree
public import Mathlib.Combinatorics.SimpleGraph.Star
public import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Graph Irregularity Measures and Degree Variance

Unified theory of local (edgewise) and global (vertex-pair and variance) degree-dispersion
invariants on finite simple graphs `G : SimpleGraph V` (`[Fintype V] [DecidableRel G.Adj]`):

1. **Albertson irregularity** (`SimpleGraph.albertsonIrregularity`,
   $\mathrm{irr}(G) = \sum_{uv \in E(G)} |d_u - d_v|$): nonnegativity, `⊥`/`⊤`/subsingleton/regular
   vanishing, `Iso` invariance, `DecidableRel` congruence, edgewise zero criterion, and walk-based
   connected regularity characterization (`Connected.albertsonIrregularity_eq_zero_iff_isRegular`).
2. **$\sigma$-irregularity** (`SimpleGraph.sigmaIrregularity`,
   $\sigma(G) = \sum_{uv \in E(G)} (d_u - d_v)^2$): nonnegativity, `⊥`/`⊤`/subsingleton/regular
   vanishing, `Iso` invariance, `DecidableRel` congruence, connected regularity characterization,
   comparison $\mathrm{irr}(G) \le \sigma(G)$, and strict gap bound
   $\mathrm{irr}(G) + 2 \le \sigma(G)$ when an edge has $|d_u - d_v| \ge 2$.
3. **Degree variance** (`SimpleGraph.degreeVariance`,
   $\mathrm{Var}(G) = \frac{1}{|V|} \sum_{u \in V} (d_u - \bar{d}(G))^2$): unconditional regularity
   characterization $\mathrm{Var}(G) = 0 \iff G.\mathrm{IsRegular}$, mean-square-error shift
   identity, strict minimization at $c = \bar{d}(G)$ on nonempty graphs, and first-Zagreb variance
   formula $|V|\,\mathrm{Var}(G) = M_1(G) - |V|\,\bar{d}(G)^2$.
4. **Total $\sigma$-irregularity** (`SimpleGraph.sigmaTotalIrregularity`,
   $\sigma_t(G) = \sum_{\{u, v\} \in E(\top)} (d_u - d_v)^2$): ordered-pair identity
   $2\,\sigma_t(G) = \sum_{u, v} (d_u - d_v)^2$, exact unconditional variance bridge
   $\sigma_t(G) = |V|^2\,\mathrm{Var}(G)$, unconditional regularity characterization, comparison
   $\sigma(G) \le \sigma_t(G)$, nonadjacent equal-degree equality criterion, and global spread bound
   $\sigma_t(G) \le \binom{|V|}{2}(\Delta(G) - \delta(G))^2$.
5. **Path graphs, star graphs, trees, and nontrivial separation witnesses**: exact evaluations on
   `pathGraph n` ($\mathrm{irr}(P_n) = \sigma(P_n) = 2$ and $\sigma_t(P_n) = 2(n - 2)$ for
   $n \ge 3$; $0$ for $n \le 2$; unconditional $\sigma_t(P_n) = (n - 2)\,\sigma(P_n)$), coincidence
   $\sigma(\mathrm{star}(c)) = \sigma_t(\mathrm{star}(c))$, the finite tree equality theorem
   ($\sigma(T) = \sigma_t(T) \iff \exists c,\, T = \mathrm{star}(c)$), and `Fin 4` witnesses ($P_4$
   and disconnected $(\mathrm{star}(0))^c \cong K_1 \sqcup K_3$).

## Main declarations

- `SimpleGraph.albertsonIrregularity`, `SimpleGraph.albertsonIrregularity_eq_zero_iff`,
  `SimpleGraph.Connected.albertsonIrregularity_eq_zero_iff_isRegular`,
  `SimpleGraph.Iso.albertsonIrregularity_eq`.
- `SimpleGraph.sigmaIrregularity`, `SimpleGraph.sigmaIrregularity_eq_zero_iff`,
  `SimpleGraph.Connected.sigmaIrregularity_eq_zero_iff_isRegular`,
  `SimpleGraph.albertsonIrregularity_le_sigmaIrregularity`,
  `SimpleGraph.albertsonIrregularity_add_two_le_sigmaIrregularity_of_adj`,
  `SimpleGraph.Iso.sigmaIrregularity_eq`.
- `SimpleGraph.degreeVariance`, `SimpleGraph.card_mul_degreeVariance`,
  `SimpleGraph.degreeVariance_eq_zero_iff_isRegular`, `SimpleGraph.sum_degree_sub_sq_eq_add_sq`,
  `SimpleGraph.sum_degree_sub_averageDegree_sq_lt`,
  `SimpleGraph.card_mul_degreeVariance_eq_firstZagrebIndex_sub`,
  `SimpleGraph.Iso.degreeVariance_eq`.
- `SimpleGraph.sigmaTotalIrregularity`, `SimpleGraph.two_mul_sigmaTotalIrregularity_eq_sum_pairs`,
  `SimpleGraph.sigmaTotalIrregularity_eq_card_sq_mul_degreeVariance`,
  `SimpleGraph.sigmaTotalIrregularity_eq_zero_iff_isRegular`,
  `SimpleGraph.sigmaIrregularity_le_sigmaTotalIrregularity`,
  `SimpleGraph.sigmaIrregularity_eq_sigmaTotalIrregularity_iff`,
  `SimpleGraph.sigmaTotalIrregularity_le_choose_two_mul_sq`,
  `SimpleGraph.Iso.sigmaTotalIrregularity_eq`.
- `SimpleGraph.albertsonIrregularity_pathGraph_of_three_le`,
  `SimpleGraph.sigmaIrregularity_pathGraph_of_three_le`,
  `SimpleGraph.sigmaTotalIrregularity_pathGraph_of_three_le`,
  `SimpleGraph.sigmaTotalIrregularity_pathGraph`,
  `SimpleGraph.sigmaIrregularity_starGraph_eq_sigmaTotalIrregularity`,
  `SimpleGraph.IsTree.sigmaIrregularity_eq_sigmaTotalIrregularity_iff_exists_starGraph`,
  `SimpleGraph.sigmaIrregularity_lt_sigmaTotalIrregularity_pathGraph_four`,
  `SimpleGraph.exists_disconnected_sigmaIrregularity_eq_zero_not_isRegular_fin_four`.
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 0. Shared Private Helpers -/

section IrregularityHelpers

private lemma isRegularOfDegree_zero_of_subsingleton {V : Type*} [Fintype V] [Subsingleton V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : G.IsRegularOfDegree 0 := fun u ↦ by
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦
    G.ne_of_adj ((G.mem_neighborFinset u v).mp hv) (Subsingleton.elim u v))

private lemma Connected.isRegular_of_forall_adj_degree_eq {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hG : G.Connected) (h : ∀ u v, G.Adj u v → G.degree u = G.degree v) :
    G.IsRegular := by
  obtain ⟨u₀⟩ := hG.nonempty
  refine (G.isRegular_iff).mpr ⟨G.degree u₀, fun v ↦ ?_⟩
  obtain ⟨p⟩ := hG.preconnected v u₀
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (h _ _ hadj).trans ih

private lemma edgeDegreeSum_eq_zero_iff_forall_adj {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x)
    (hnn : ∀ x y, 0 ≤ w x y) (hzero : ∀ x y, w x y = 0 ↔ x = y) :
    G.edgeDegreeSum w hw = 0 ↔ ∀ u v, G.Adj u v → G.degree u = G.degree v := by
  rw [edgeDegreeSum_def, edgeWeightSum_def,
    Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦ by
      induction e using Sym2.ind with | _ u v => exact hnn _ _]
  refine ⟨fun h u v huv ↦ ?_, fun h e he ↦ ?_⟩
  · exact (hzero _ _).mp (h s(u, v) (G.mem_edgeFinset.mpr huv))
  · induction e using Sym2.ind with
    | _ u v => exact (hzero _ _).mpr (h u v (G.mem_edgeFinset.mp he))

private lemma nat_abs_sub_le_sq (a b : ℕ) :
    |(a : ℝ) - (b : ℝ)| ≤ ((a : ℝ) - (b : ℝ)) ^ 2 := by
  rw [← sq_abs]
  rcases le_total a b with hab | hba
  · have hcast : |(a : ℝ) - (b : ℝ)| = ((b - a : ℕ) : ℝ) := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hab)), Nat.cast_sub hab]
    rw [hcast]
    rcases Nat.eq_zero_or_pos (b - a) with h0 | hpos
    · simp [h0]
    · have h1 : (1 : ℝ) ≤ ((b - a : ℕ) : ℝ) := Nat.one_le_cast.mpr hpos; nlinarith
  · have hcast : |(a : ℝ) - (b : ℝ)| = ((a - b : ℕ) : ℝ) := by
      rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hba)), Nat.cast_sub hba]
    rw [hcast]
    rcases Nat.eq_zero_or_pos (a - b) with h0 | hpos
    · simp [h0]
    · have h1 : (1 : ℝ) ≤ ((a - b : ℕ) : ℝ) := Nat.one_le_cast.mpr hpos; nlinarith

end IrregularityHelpers

/-! ### 1. Albertson Irregularity -/

section AlbertsonIrregularity
variable {V W : Type*}

/-- The **Albertson irregularity** $\mathrm{irr}(G) = \sum_{uv \in E(G)} |d_u - d_v|$ of a finite
simple graph `G`. -/
noncomputable def albertsonIrregularity [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  G.edgeDegreeSum (fun x y ↦ |(x : ℝ) - (y : ℝ)|) (fun _ _ ↦ abs_sub_comm _ _)

theorem albertsonIrregularity_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.albertsonIrregularity =
      G.edgeDegreeSum (fun x y ↦ |(x : ℝ) - (y : ℝ)|) (fun _ _ ↦ abs_sub_comm _ _) := rfl

theorem albertsonIrregularity_eq_sum_edgeFinset [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.albertsonIrregularity =
      ∑ e ∈ G.edgeFinset, Sym2.lift
        ⟨fun u v ↦ |(G.degree u : ℝ) - (G.degree v : ℝ)|, fun _ _ ↦ abs_sub_comm _ _⟩ e := by
  rw [albertsonIrregularity_def, edgeDegreeSum_def, edgeWeightSum_def]

theorem albertsonIrregularity_congr_decidable [Fintype V] (G : SimpleGraph V)
    (inst₁ inst₂ : DecidableRel G.Adj) :
    @albertsonIrregularity V _ G inst₁ = @albertsonIrregularity V _ G inst₂ := by
  obtain rfl : inst₁ = inst₂ := Subsingleton.elim _ _; rfl

theorem albertsonIrregularity_nonneg [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 ≤ G.albertsonIrregularity := G.edgeDegreeSum_nonneg _ fun _ _ _ ↦ abs_nonneg _

@[simp, grind =] theorem albertsonIrregularity_bot [Fintype V] :
    (⊥ : SimpleGraph V).albertsonIrregularity = 0 := edgeDegreeSum_bot _ _

theorem IsRegularOfDegree.albertsonIrregularity_eq_zero [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (h : G.IsRegularOfDegree d) :
    G.albertsonIrregularity = 0 := by
  rw [albertsonIrregularity_def, h.edgeDegreeSum_eq, sub_self, abs_zero, mul_zero]

theorem IsRegular.albertsonIrregularity_eq_zero [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : G.IsRegular) : G.albertsonIrregularity = 0 :=
  let ⟨_, hd⟩ := (G.isRegular_iff).mp h; hd.albertsonIrregularity_eq_zero

@[simp] theorem albertsonIrregularity_top [Fintype V] [DecidableEq V] :
    (⊤ : SimpleGraph V).albertsonIrregularity = 0 :=
  IsRegularOfDegree.top.albertsonIrregularity_eq_zero

theorem albertsonIrregularity_eq_zero_of_subsingleton [Fintype V] [Subsingleton V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : G.albertsonIrregularity = 0 :=
  G.edgeDegreeSum_eq_zero_of_subsingleton _ _

theorem Iso.albertsonIrregularity_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    G.albertsonIrregularity = H.albertsonIrregularity := e.edgeDegreeSum_eq _ _

/-- `G.albertsonIrregularity = 0` holds iff every adjacent pair of vertices has equal degree. -/
theorem albertsonIrregularity_eq_zero_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.albertsonIrregularity = 0 ↔ ∀ u v, G.Adj u v → G.degree u = G.degree v := by
  rw [albertsonIrregularity_def]
  exact G.edgeDegreeSum_eq_zero_iff_forall_adj _ (fun _ _ ↦ abs_nonneg _) fun _ _ ↦ by
    rw [abs_eq_zero, sub_eq_zero, Nat.cast_inj]

/-- On a connected finite simple graph, `G.albertsonIrregularity = 0` iff `G` is regular. -/
theorem Connected.albertsonIrregularity_eq_zero_iff_isRegular [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    G.albertsonIrregularity = 0 ↔ G.IsRegular :=
  ⟨fun h ↦ hG.isRegular_of_forall_adj_degree_eq (G.albertsonIrregularity_eq_zero_iff.mp h),
    fun h ↦ h.albertsonIrregularity_eq_zero⟩

end AlbertsonIrregularity

/-! ### 2. $\sigma$-Irregularity -/

section SigmaIrregularity
variable {V W : Type*}

/-- The **$\sigma$-irregularity** $\sigma(G) = \sum_{uv \in E(G)} (d_u - d_v)^2$ of a finite
simple graph `G`. -/
def sigmaIrregularity [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  G.edgeDegreeSum (fun x y ↦ ((x : ℝ) - (y : ℝ)) ^ 2) (fun _ _ ↦ by ring)

theorem sigmaIrregularity_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.sigmaIrregularity =
      G.edgeDegreeSum (fun x y ↦ ((x : ℝ) - (y : ℝ)) ^ 2) (fun _ _ ↦ by ring) := rfl

theorem sigmaIrregularity_eq_sum_edgeFinset [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.sigmaIrregularity =
      ∑ e ∈ G.edgeFinset, Sym2.lift
        ⟨fun u v ↦ ((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2, fun _ _ ↦ by ring⟩ e := by
  rw [sigmaIrregularity_def, edgeDegreeSum_def, edgeWeightSum_def]

theorem sigmaIrregularity_congr_decidable [Fintype V] (G : SimpleGraph V)
    (inst₁ inst₂ : DecidableRel G.Adj) :
    @sigmaIrregularity V _ G inst₁ = @sigmaIrregularity V _ G inst₂ := by
  obtain rfl : inst₁ = inst₂ := Subsingleton.elim _ _; rfl

theorem sigmaIrregularity_nonneg [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 ≤ G.sigmaIrregularity := G.edgeDegreeSum_nonneg _ fun _ _ _ ↦ sq_nonneg _

@[simp, grind =] theorem sigmaIrregularity_bot [Fintype V] :
    (⊥ : SimpleGraph V).sigmaIrregularity = 0 := edgeDegreeSum_bot _ _

theorem IsRegularOfDegree.sigmaIrregularity_eq_zero [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (h : G.IsRegularOfDegree d) : G.sigmaIrregularity = 0 := by
  rw [sigmaIrregularity_def, h.edgeDegreeSum_eq, sub_self, sq, mul_zero, mul_zero]

theorem IsRegular.sigmaIrregularity_eq_zero [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : G.IsRegular) : G.sigmaIrregularity = 0 :=
  let ⟨_, hd⟩ := (G.isRegular_iff).mp h; hd.sigmaIrregularity_eq_zero

@[simp] theorem sigmaIrregularity_top [Fintype V] [DecidableEq V] :
    (⊤ : SimpleGraph V).sigmaIrregularity = 0 :=
  IsRegularOfDegree.top.sigmaIrregularity_eq_zero

theorem sigmaIrregularity_eq_zero_of_subsingleton [Fintype V] [Subsingleton V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : G.sigmaIrregularity = 0 :=
  G.edgeDegreeSum_eq_zero_of_subsingleton _ _

theorem Iso.sigmaIrregularity_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    G.sigmaIrregularity = H.sigmaIrregularity := e.edgeDegreeSum_eq _ _

/-- `G.sigmaIrregularity = 0` holds iff every adjacent pair of vertices has equal degree. -/
theorem sigmaIrregularity_eq_zero_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.sigmaIrregularity = 0 ↔ ∀ u v, G.Adj u v → G.degree u = G.degree v := by
  rw [sigmaIrregularity_def]
  exact G.edgeDegreeSum_eq_zero_iff_forall_adj _ (fun _ _ ↦ sq_nonneg _) fun _ _ ↦ by
    rw [sq_eq_zero_iff, sub_eq_zero, Nat.cast_inj]

/-- On a connected finite simple graph, `G.sigmaIrregularity = 0` iff `G` is regular. -/
theorem Connected.sigmaIrregularity_eq_zero_iff_isRegular [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    G.sigmaIrregularity = 0 ↔ G.IsRegular :=
  ⟨fun h ↦ hG.isRegular_of_forall_adj_degree_eq (G.sigmaIrregularity_eq_zero_iff.mp h),
    fun h ↦ h.sigmaIrregularity_eq_zero⟩

/-- Comparison inequality $\mathrm{irr}(G) \le \sigma(G)$ (since $|d_u - d_v| \in \mathbb{N}$). -/
theorem albertsonIrregularity_le_sigmaIrregularity [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.albertsonIrregularity ≤ G.sigmaIrregularity :=
  G.edgeDegreeSum_le_edgeDegreeSum _ _ fun u v _ ↦ nat_abs_sub_le_sq (G.degree u) (G.degree v)

/-- Strict gap bound: if some edge `uv` satisfies `2 ≤ |d_u - d_v|`, then
`G.albertsonIrregularity + 2 ≤ G.sigmaIrregularity`. -/
theorem albertsonIrregularity_add_two_le_sigmaIrregularity_of_adj [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v)
    (hdiff : 2 ≤ |(G.degree u : ℝ) - (G.degree v : ℝ)|) :
    G.albertsonIrregularity + 2 ≤ G.sigmaIrregularity := by
  classical
  let f : Sym2 V → ℝ :=
    Sym2.lift ⟨fun a b ↦ |(G.degree a : ℝ) - (G.degree b : ℝ)|, fun _ _ ↦ abs_sub_comm _ _⟩
  let g : Sym2 V → ℝ :=
    Sym2.lift ⟨fun a b ↦ ((G.degree a : ℝ) - (G.degree b : ℝ)) ^ 2, fun _ _ ↦ by ring⟩
  have he : s(u, v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr huv
  rw [albertsonIrregularity_eq_sum_edgeFinset, sigmaIrregularity_eq_sum_edgeFinset,
    ← Finset.add_sum_erase G.edgeFinset f he, ← Finset.add_sum_erase G.edgeFinset g he]
  have hhead : f s(u, v) + 2 ≤ g s(u, v) := by
    change |(G.degree u : ℝ) - (G.degree v : ℝ)| + 2 ≤
      ((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2
    rw [← sq_abs]; nlinarith
  have htail : ∑ e ∈ G.edgeFinset.erase s(u, v), f e ≤ ∑ e ∈ G.edgeFinset.erase s(u, v), g e :=
    Finset.sum_le_sum fun e _ ↦ by
      induction e using Sym2.ind with | _ a b => exact nat_abs_sub_le_sq (G.degree a) (G.degree b)
  linarith

end SigmaIrregularity

/-! ### 3. Degree Variance -/

section DegreeVariance
variable {V W : Type*}

/-- The **degree variance** $\mathrm{Var}(G) = \frac{1}{|V|} \sum_{u \in V} (d_u - \bar{d}(G))^2$
of a finite simple graph `G` (defaulting to `0` when `V` is empty via division by `0`). -/
noncomputable def degreeVariance [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  (∑ u : V, ((G.degree u : ℝ) - G.averageDegree) ^ 2) / (Fintype.card V : ℝ)

theorem degreeVariance_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.degreeVariance =
      (∑ u : V, ((G.degree u : ℝ) - G.averageDegree) ^ 2) / (Fintype.card V : ℝ) := rfl

theorem degreeVariance_congr_decidable [Fintype V] (G : SimpleGraph V)
    (inst₁ inst₂ : DecidableRel G.Adj) :
    @degreeVariance V _ G inst₁ = @degreeVariance V _ G inst₂ := by
  obtain rfl : inst₁ = inst₂ := Subsingleton.elim _ _; rfl

theorem card_mul_degreeVariance [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (Fintype.card V : ℝ) * G.degreeVariance =
      ∑ u : V, ((G.degree u : ℝ) - G.averageDegree) ^ 2 := by
  rw [degreeVariance_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

theorem degreeVariance_nonneg [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 ≤ G.degreeVariance := by
  rw [degreeVariance_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

theorem IsRegularOfDegree.degreeVariance_eq_zero [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (h : G.IsRegularOfDegree d) : G.degreeVariance = 0 := by
  cases isEmpty_or_nonempty V
  · simp [degreeVariance_def]
  · rw [degreeVariance_def, h.averageDegree_eq]; simp [h.degree_eq]

theorem IsRegular.degreeVariance_eq_zero [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : G.IsRegular) : G.degreeVariance = 0 :=
  let ⟨_, hd⟩ := (G.isRegular_iff).mp h; hd.degreeVariance_eq_zero

@[simp, grind =] theorem degreeVariance_bot [Fintype V] :
    (⊥ : SimpleGraph V).degreeVariance = 0 := IsRegularOfDegree.bot.degreeVariance_eq_zero

@[simp] theorem degreeVariance_top [Fintype V] [DecidableEq V] :
    (⊤ : SimpleGraph V).degreeVariance = 0 := IsRegularOfDegree.top.degreeVariance_eq_zero

theorem degreeVariance_eq_zero_of_subsingleton [Fintype V] [Subsingleton V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : G.degreeVariance = 0 :=
  (isRegularOfDegree_zero_of_subsingleton G).degreeVariance_eq_zero

theorem Iso.degreeVariance_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    G.degreeVariance = H.degreeVariance := by
  rw [degreeVariance_def, degreeVariance_def, e.averageDegree_eq, Fintype.card_congr e.toEquiv]
  congr 1
  rw [← e.toEquiv.sum_comp (fun w ↦ ((H.degree w : ℝ) - H.averageDegree) ^ 2)]
  exact Finset.sum_congr rfl fun u _ ↦ by simp [e.degree_eq]

/-- Unconditional regularity characterization: `G.degreeVariance = 0 ↔ G.IsRegular`. -/
@[simp] theorem degreeVariance_eq_zero_iff_isRegular [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.degreeVariance = 0 ↔ G.IsRegular := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.degreeVariance_eq_zero⟩
  cases isEmpty_or_nonempty V
  · exact (G.isRegular_iff).mpr ⟨0, IsRegularOfDegree.of_isEmpty⟩
  · obtain ⟨u₀⟩ := ‹Nonempty V›
    have hsum : ∑ u : V, ((G.degree u : ℝ) - G.averageDegree) ^ 2 = 0 := by
      rw [← G.card_mul_degreeVariance, h, mul_zero]
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hsum
    have hdeg : ∀ u : V, (G.degree u : ℝ) = G.averageDegree := fun u ↦
      sub_eq_zero.mp (sq_eq_zero_iff.mp (hsum u (Finset.mem_univ u)))
    exact (G.isRegular_iff).mpr ⟨G.degree u₀, fun u ↦
      Nat.cast_injective (R := ℝ) ((hdeg u).trans (hdeg u₀).symm)⟩

/-- Mean-square-error shift identity around `SimpleGraph.averageDegree`: for any `c : ℝ`,
`∑ u, (d_u - c)^2 = ∑ u, (d_u - G.averageDegree)^2 + |V| * (G.averageDegree - c)^2`. -/
theorem sum_degree_sub_sq_eq_add_sq [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : ℝ) :
    ∑ u : V, ((G.degree u : ℝ) - c) ^ 2 =
      ∑ u : V, ((G.degree u : ℝ) - G.averageDegree) ^ 2 +
        (Fintype.card V : ℝ) * (G.averageDegree - c) ^ 2 := by
  cases isEmpty_or_nonempty V
  · simp
  · have hzero : ∑ u : V, ((G.degree u : ℝ) - G.averageDegree) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← G.averageDegree_mul_card_eq_sum_degrees]; ring
    have hexp : ∀ u : V, ((G.degree u : ℝ) - c) ^ 2 =
        ((G.degree u : ℝ) - G.averageDegree) ^ 2 +
          2 * (G.averageDegree - c) * ((G.degree u : ℝ) - G.averageDegree) +
          (G.averageDegree - c) ^ 2 := fun _ ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hzero, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Strict minimization of squared degree deviations at `SimpleGraph.averageDegree` on nonempty
graphs. -/
theorem sum_degree_sub_averageDegree_sq_lt [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {c : ℝ} (hc : c ≠ G.averageDegree) :
    ∑ u : V, ((G.degree u : ℝ) - G.averageDegree) ^ 2 <
      ∑ u : V, ((G.degree u : ℝ) - c) ^ 2 := by
  rw [G.sum_degree_sub_sq_eq_add_sq c]
  have hpos : 0 < (Fintype.card V : ℝ) * (G.averageDegree - c) ^ 2 :=
    mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (sq_pos_of_ne_zero (sub_ne_zero.mpr hc.symm))
  linarith

/-- First-Zagreb variance formula on nonempty graphs:
`|V| * G.degreeVariance = G.firstZagrebIndex - |V| * G.averageDegree ^ 2`. -/
theorem card_mul_degreeVariance_eq_firstZagrebIndex_sub [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Fintype.card V : ℝ) * G.degreeVariance =
      G.firstZagrebIndex - (Fintype.card V : ℝ) * G.averageDegree ^ 2 := by
  have h0 := G.sum_degree_sub_sq_eq_add_sq 0
  simp only [sub_zero] at h0
  rw [← G.firstZagrebIndex_eq_sum_degree_sq, ← G.card_mul_degreeVariance] at h0
  linarith

end DegreeVariance

/-! ### 4. Total $\sigma$-Irregularity -/

section SigmaTotalIrregularity
variable {V W : Type*}

/-- The **total $\sigma$-irregularity**
$\sigma_t(G) = \sum_{\{u, v\} \subseteq V,\, u \ne v} (d_u - d_v)^2$ of a finite simple graph `G`,
defined without `[DecidableEq V]` via `(⊤ : SimpleGraph V).symEdgeWeightSum`. -/
noncomputable def sigmaTotalIrregularity [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℝ :=
  let _ := Classical.decEq V
  (⊤ : SimpleGraph V).symEdgeWeightSum
    (fun u v ↦ ((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2) (fun _ _ ↦ by ring)

theorem sigmaTotalIrregularity_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.sigmaTotalIrregularity =
      let _ := Classical.decEq V
      (⊤ : SimpleGraph V).symEdgeWeightSum
        (fun u v ↦ ((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2) (fun _ _ ↦ by ring) := rfl

theorem sigmaTotalIrregularity_congr_decidable [Fintype V] (G : SimpleGraph V)
    (inst₁ inst₂ : DecidableRel G.Adj) :
    @sigmaTotalIrregularity V _ G inst₁ = @sigmaTotalIrregularity V _ G inst₂ := by
  obtain rfl : inst₁ = inst₂ := Subsingleton.elim _ _; rfl

theorem sigmaTotalIrregularity_eq_sum_top_edgeFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.sigmaTotalIrregularity =
      ∑ e ∈ (⊤ : SimpleGraph V).edgeFinset, Sym2.lift
        ⟨fun u v ↦ ((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2, fun _ _ ↦ by ring⟩ e := by
  rw [sigmaTotalIrregularity_def]
  have hdec : Classical.decEq V = ‹DecidableEq V› := Subsingleton.elim _ _
  dsimp only; rw [hdec, edgeWeightSum_def]

/-- Ordered-pair identity: `2 * G.sigmaTotalIrregularity = ∑ u, ∑ v, (d_u - d_v)^2`. -/
theorem two_mul_sigmaTotalIrregularity_eq_sum_pairs [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    2 * G.sigmaTotalIrregularity =
      ∑ u : V, ∑ v : V, ((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2 := by
  classical
  let f : Sym2 V → ℝ :=
    Sym2.lift ⟨fun u v ↦ ((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2, fun _ _ ↦ by ring⟩
  have hite : ∑ u : V, ∑ v : V, ((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2 =
      ∑ u : V, ∑ v : V,
        if (⊤ : SimpleGraph V).Adj u v then ((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2 else 0 :=
    Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
      rcases eq_or_ne u v with rfl | huv
      · simp
      · simp [huv]
  have hdart : ∑ u : V, ∑ v : V,
        (if (⊤ : SimpleGraph V).Adj u v then ((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2 else 0) =
      ∑ d : (⊤ : SimpleGraph V).Dart, f d.edge := by
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
    refine Finset.sum_bij (fun p hp ↦ (⟨p, (Finset.mem_filter.mp hp).2⟩ : (⊤ : SimpleGraph V).Dart))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Dart.toProd h)
      (fun d _ ↦ ⟨d.toProd, Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.adj⟩, rfl⟩)
      fun _ _ ↦ rfl
  have hfiber : ∑ d : (⊤ : SimpleGraph V).Dart, f d.edge =
      2 * ∑ e ∈ (⊤ : SimpleGraph V).edgeFinset, f e := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Dart.edge) (t := (⊤ : SimpleGraph V).edgeFinset)
      (fun d _ ↦ (⊤ : SimpleGraph V).mem_edgeFinset.mpr d.edge_mem), Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [Finset.sum_congr rfl (fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2]), Finset.sum_const,
      (⊤ : SimpleGraph V).dart_edge_fiber_card e ((⊤ : SimpleGraph V).mem_edgeFinset.mp he),
      nsmul_eq_mul, Nat.cast_ofNat]
  rw [hite, hdart, hfiber, ← sigmaTotalIrregularity_eq_sum_top_edgeFinset]

/-- Exact unconditional variance identity (valid for both empty and nonempty `V`):
`G.sigmaTotalIrregularity = |V|^2 * G.degreeVariance`. -/
theorem sigmaTotalIrregularity_eq_card_sq_mul_degreeVariance [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.sigmaTotalIrregularity = (Fintype.card V : ℝ) ^ 2 * G.degreeVariance := by
  cases isEmpty_or_nonempty V
  · classical
    rw [sigmaTotalIrregularity_eq_sum_top_edgeFinset, Fintype.card_eq_zero, Nat.cast_zero,
      zero_pow two_ne_zero, zero_mul]
    exact Finset.sum_eq_zero fun e _ ↦ by
      induction e using Sym2.ind with | _ u _ => exact isEmptyElim u
  · have hpairs := G.two_mul_sigmaTotalIrregularity_eq_sum_pairs
    have hinner : ∀ u : V, ∑ v : V, ((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2 =
        (Fintype.card V : ℝ) * G.degreeVariance +
          (Fintype.card V : ℝ) * ((G.degree u : ℝ) - G.averageDegree) ^ 2 := fun u ↦ by
      have hswap : ∑ v : V, ((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2 =
          ∑ v : V, ((G.degree v : ℝ) - (G.degree u : ℝ)) ^ 2 :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hswap, G.sum_degree_sub_sq_eq_add_sq (G.degree u : ℝ), ← G.card_mul_degreeVariance]
      ring
    simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum, ← G.card_mul_degreeVariance] at hpairs
    linarith

theorem sigmaTotalIrregularity_nonneg [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 ≤ G.sigmaTotalIrregularity := by
  rw [sigmaTotalIrregularity_eq_card_sq_mul_degreeVariance]
  exact mul_nonneg (sq_nonneg _) G.degreeVariance_nonneg

@[simp, grind =] theorem sigmaTotalIrregularity_bot [Fintype V] :
    (⊥ : SimpleGraph V).sigmaTotalIrregularity = 0 := by
  rw [sigmaTotalIrregularity_eq_card_sq_mul_degreeVariance, degreeVariance_bot, mul_zero]

@[simp] theorem sigmaTotalIrregularity_top [Fintype V] [DecidableEq V] :
    (⊤ : SimpleGraph V).sigmaTotalIrregularity = 0 := by
  rw [sigmaTotalIrregularity_eq_card_sq_mul_degreeVariance, degreeVariance_top, mul_zero]

theorem sigmaTotalIrregularity_eq_zero_of_subsingleton [Fintype V] [Subsingleton V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : G.sigmaTotalIrregularity = 0 := by
  rw [sigmaTotalIrregularity_eq_card_sq_mul_degreeVariance,
    G.degreeVariance_eq_zero_of_subsingleton, mul_zero]

theorem Iso.sigmaTotalIrregularity_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    G.sigmaTotalIrregularity = H.sigmaTotalIrregularity := by
  rw [sigmaTotalIrregularity_eq_card_sq_mul_degreeVariance,
    sigmaTotalIrregularity_eq_card_sq_mul_degreeVariance,
    e.degreeVariance_eq, Fintype.card_congr e.toEquiv]

theorem IsRegularOfDegree.sigmaTotalIrregularity_eq_zero [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (h : G.IsRegularOfDegree d) :
    G.sigmaTotalIrregularity = 0 := by
  rw [sigmaTotalIrregularity_eq_card_sq_mul_degreeVariance, h.degreeVariance_eq_zero, mul_zero]

theorem IsRegular.sigmaTotalIrregularity_eq_zero [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : G.IsRegular) : G.sigmaTotalIrregularity = 0 := by
  rw [sigmaTotalIrregularity_eq_card_sq_mul_degreeVariance, h.degreeVariance_eq_zero, mul_zero]

/-- Unconditional regularity characterization: `G.sigmaTotalIrregularity = 0 ↔ G.IsRegular`. -/
@[simp] theorem sigmaTotalIrregularity_eq_zero_iff_isRegular [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.sigmaTotalIrregularity = 0 ↔ G.IsRegular := by
  cases isEmpty_or_nonempty V
  · exact ⟨fun _ ↦ (G.isRegular_iff).mpr ⟨0, IsRegularOfDegree.of_isEmpty⟩,
      fun h ↦ h.sigmaTotalIrregularity_eq_zero⟩
  · rw [sigmaTotalIrregularity_eq_card_sq_mul_degreeVariance, mul_eq_zero,
      or_iff_right (pow_ne_zero 2 (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)),
      degreeVariance_eq_zero_iff_isRegular]

/-- Global domination inequality $\sigma(G) \le \sigma_t(G)$. -/
theorem sigmaIrregularity_le_sigmaTotalIrregularity [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.sigmaIrregularity ≤ G.sigmaTotalIrregularity := by
  classical
  rw [sigmaIrregularity_eq_sum_edgeFinset, sigmaTotalIrregularity_eq_sum_top_edgeFinset]
  exact Finset.sum_le_sum_of_subset_of_nonneg (edgeFinset_mono le_top) fun e _ _ ↦ by
    induction e using Sym2.ind with | _ u v => exact sq_nonneg _

/-- Equality characterization $\sigma(G) = \sigma_t(G)$: holds iff every pair of distinct
nonadjacent vertices has equal degree. -/
theorem sigmaIrregularity_eq_sigmaTotalIrregularity_iff [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.sigmaIrregularity = G.sigmaTotalIrregularity ↔
      ∀ u v, u ≠ v → ¬G.Adj u v → G.degree u = G.degree v := by
  classical
  let f : Sym2 V → ℝ :=
    Sym2.lift ⟨fun u v ↦ ((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2, fun _ _ ↦ by ring⟩
  have hsdiff : (∑ e ∈ (⊤ : SimpleGraph V).edgeFinset \ G.edgeFinset, f e) + G.sigmaIrregularity =
      G.sigmaTotalIrregularity := by
    rw [sigmaIrregularity_eq_sum_edgeFinset, sigmaTotalIrregularity_eq_sum_top_edgeFinset]
    exact Finset.sum_sdiff (edgeFinset_mono (le_top : G ≤ ⊤))
  have hzero_iff : G.sigmaIrregularity = G.sigmaTotalIrregularity ↔
      ∑ e ∈ (⊤ : SimpleGraph V).edgeFinset \ G.edgeFinset, f e = 0 :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hzero_iff, Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦ by
    induction e using Sym2.ind with | _ u v => exact sq_nonneg _]
  refine ⟨fun h u v huv hnotadj ↦ ?_, fun h e he ↦ ?_⟩
  · have hmem : s(u, v) ∈ (⊤ : SimpleGraph V).edgeFinset \ G.edgeFinset :=
      Finset.mem_sdiff.mpr ⟨(⊤ : SimpleGraph V).mem_edgeFinset.mpr huv,
        fun hadj ↦ hnotadj (G.mem_edgeFinset.mp hadj)⟩
    exact Nat.cast_injective (R := ℝ) (sub_eq_zero.mp (sq_eq_zero_iff.mp (h s(u, v) hmem)))
  · induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨htop, hnotG⟩ := Finset.mem_sdiff.mp he
      have huv : u ≠ v := (⊤ : SimpleGraph V).mem_edgeFinset.mp htop
      have hnotadj : ¬G.Adj u v := fun hadj ↦ hnotG (G.mem_edgeFinset.mpr hadj)
      change ((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2 = 0
      rw [h u v huv hnotadj, sub_self, sq, mul_zero]

/-- Global degree-spread upper bound:
$\sigma_t(G) \le \binom{|V|}{2} (\Delta(G) - \delta(G))^2$. -/
theorem sigmaTotalIrregularity_le_choose_two_mul_sq [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.sigmaTotalIrregularity ≤
      (((Fintype.card V).choose 2 : ℕ) : ℝ) * ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) ^ 2 := by
  classical
  rw [sigmaTotalIrregularity_eq_sum_top_edgeFinset]
  calc ∑ e ∈ (⊤ : SimpleGraph V).edgeFinset,
        Sym2.lift ⟨fun u v ↦ ((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2, fun _ _ ↦ by ring⟩ e
      ≤ ∑ _e ∈ (⊤ : SimpleGraph V).edgeFinset,
          ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) ^ 2 := by
        refine Finset.sum_le_sum fun e _ ↦ ?_
        induction e using Sym2.ind with
        | _ u v =>
          change ((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2 ≤
            ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) ^ 2
          have hu₁ : (G.minDegree : ℝ) ≤ G.degree u := Nat.cast_le.mpr (G.minDegree_le_degree u)
          have hu₂ : (G.degree u : ℝ) ≤ G.maxDegree := Nat.cast_le.mpr (G.degree_le_maxDegree u)
          have hv₁ : (G.minDegree : ℝ) ≤ G.degree v := Nat.cast_le.mpr (G.minDegree_le_degree v)
          have hv₂ : (G.degree v : ℝ) ≤ G.maxDegree := Nat.cast_le.mpr (G.degree_le_maxDegree v)
          have habs : |(G.degree u : ℝ) - (G.degree v : ℝ)| ≤
              (G.maxDegree : ℝ) - (G.minDegree : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ = (((Fintype.card V).choose 2 : ℕ) : ℝ) *
          ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) ^ 2 := by
        rw [Finset.sum_const, card_edgeFinset_top_eq_card_choose_two, nsmul_eq_mul]

end SigmaTotalIrregularity

/-! ### 5. Path Graphs, Star Graphs, Trees, and Nontrivial Separation Witnesses -/

section PathStarTree

private lemma isRegular_pathGraph_of_le_two {n : ℕ} (hn : n ≤ 2) : (pathGraph n).IsRegular := by
  interval_cases n
  · exact ((pathGraph 0).isRegular_iff).mpr ⟨0, IsRegularOfDegree.of_isEmpty⟩
  · exact (isRegularOfDegree_zero_of_subsingleton (pathGraph 1)).isRegular
  · exact ((pathGraph 2).isRegular_iff).mpr ⟨1, fun u ↦ by fin_cases u <;> decide⟩

private lemma degree_pathGraph_zero {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).degree ⟨0, by omega⟩ = 1 := by
  rw [← (pathGraph n).card_neighborFinset_eq_degree]
  have hnb : (pathGraph n).neighborFinset ⟨0, by omega⟩ = {⟨1, by omega⟩} := by
    ext v; simp [mem_neighborFinset, pathGraph_adj, Fin.ext_iff]; omega
  rw [hnb, Finset.card_singleton]

private lemma degree_pathGraph_last {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).degree ⟨n - 1, by omega⟩ = 1 := by
  rw [← (pathGraph n).card_neighborFinset_eq_degree]
  have hnb : (pathGraph n).neighborFinset ⟨n - 1, by omega⟩ = {⟨n - 2, by omega⟩} := by
    ext v; simp [mem_neighborFinset, pathGraph_adj, Fin.ext_iff]; omega
  rw [hnb, Finset.card_singleton]

private lemma degree_pathGraph_interior {n : ℕ} {u : Fin n} (hu₀ : 0 < u.val)
    (hu₁ : u.val < n - 1) : (pathGraph n).degree u = 2 := by
  rw [← (pathGraph n).card_neighborFinset_eq_degree]
  have hnb : (pathGraph n).neighborFinset u =
      {⟨u.val - 1, by omega⟩, ⟨u.val + 1, by omega⟩} := by
    ext v; simp [mem_neighborFinset, pathGraph_adj, Fin.ext_iff]; omega
  have hne : (⟨u.val - 1, by omega⟩ : Fin n) ≠ ⟨u.val + 1, by omega⟩ := fun h ↦ by
    have hval := congrArg Fin.val h; dsimp at hval; omega
  rw [hnb, Finset.card_pair hne]

private lemma edgeDegreeSum_pathGraph_of_three_le {n : ℕ} (hn : 3 ≤ n) {w : ℕ → ℕ → ℝ}
    (hw : ∀ x y, w x y = w y x) (hw22 : w 2 2 = 0) :
    (pathGraph n).edgeDegreeSum w hw = w 1 2 + w 2 1 := by
  rw [edgeDegreeSum_def, edgeWeightSum_def]
  have hbij : ∑ e ∈ (pathGraph n).edgeFinset,
        Sym2.lift ⟨fun u v ↦ w ((pathGraph n).degree u) ((pathGraph n).degree v),
          fun _ _ ↦ hw _ _⟩ e =
      ∑ i : Fin (n - 1), w ((pathGraph n).degree ⟨i.val, by omega⟩)
        ((pathGraph n).degree ⟨i.val + 1, by omega⟩) := by
    symm
    refine Finset.sum_bij (fun i _ ↦ s((⟨i.val, by omega⟩ : Fin n), ⟨i.val + 1, by omega⟩))
      (fun i _ ↦ (pathGraph n).mem_edgeFinset.mpr (pathGraph_adj.mpr (Or.inl rfl)))
      (fun i _ j _ hij ↦ by
        rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact Fin.ext (by simpa [Fin.ext_iff] using h1)
        · simp [Fin.ext_iff] at h1 h2; omega)
      (fun e he ↦ ?_) (fun _ _ ↦ rfl)
    induction e using Sym2.ind with
    | _ u v =>
      have hu_lt : u.val < n := u.isLt
      have hv_lt : v.val < n := v.isLt
      have hadj : (pathGraph n).Adj u v := (pathGraph n).mem_edgeFinset.mp he
      rw [pathGraph_adj] at hadj
      rcases hadj with huv | hvu
      · exact ⟨⟨u.val, by omega⟩, Finset.mem_univ _, by
          have hv : (⟨u.val + 1, by omega⟩ : Fin n) = v := Fin.ext huv
          rw [hv]⟩
      · exact ⟨⟨v.val, by omega⟩, Finset.mem_univ _, by
          have hu : (⟨v.val + 1, by omega⟩ : Fin n) = u := Fin.ext hvu
          rw [hu, Sym2.eq_swap]⟩
  rw [hbij]
  let i₀ : Fin (n - 1) := ⟨0, by omega⟩
  let i₁ : Fin (n - 1) := ⟨n - 2, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]; omega
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
    ← Finset.add_sum_erase (Finset.univ.erase i₀) _
      (Finset.mem_erase.mpr ⟨hi₀₁.symm, Finset.mem_univ i₁⟩)]
  have hterm₀ : w ((pathGraph n).degree ⟨i₀.val, by omega⟩)
      ((pathGraph n).degree ⟨i₀.val + 1, by omega⟩) = w 1 2 := by
    rw [degree_pathGraph_zero (by omega),
      degree_pathGraph_interior (n := n) (u := ⟨1, by omega⟩) (by simp) (by simp; omega)]
  have hterm₁ : w ((pathGraph n).degree ⟨i₁.val, by omega⟩)
      ((pathGraph n).degree ⟨i₁.val + 1, by omega⟩) = w 2 1 := by
    have hlast : (⟨i₁.val + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := by
      ext; dsimp [i₁]; omega
    rw [degree_pathGraph_interior (n := n) (u := ⟨i₁.val, by omega⟩) (by dsimp [i₁]; omega)
      (by dsimp [i₁]; omega), hlast, degree_pathGraph_last (by omega)]
  have hrest : ∑ i ∈ (Finset.univ.erase i₀).erase i₁,
      w ((pathGraph n).degree ⟨i.val, by omega⟩)
        ((pathGraph n).degree ⟨i.val + 1, by omega⟩) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi₁ : i ≠ i₁ := (Finset.mem_erase.mp hi).1
    have hi₀ : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have hval₀ : 0 < i.val := by simp [i₀, Fin.ext_iff] at hi₀; omega
    have hval₁ : i.val < n - 2 := by simp [i₁, Fin.ext_iff] at hi₁; omega
    rw [degree_pathGraph_interior (n := n) (u := ⟨i.val, by omega⟩) (by dsimp; omega)
      (by dsimp; omega),
      degree_pathGraph_interior (n := n) (u := ⟨i.val + 1, by omega⟩) (by dsimp; omega)
        (by dsimp; omega), hw22]
  rw [hterm₀, hterm₁, hrest, add_zero]

private lemma sum_degree_fn_pathGraph {n : ℕ} (hn : 3 ≤ n) (g : ℕ → ℝ) :
    ∑ u : Fin n, g ((pathGraph n).degree u) = g 1 + g 1 + ((n : ℝ) - 2) * g 2 := by
  let v₀ : Fin n := ⟨0, by omega⟩
  let v₁ : Fin n := ⟨n - 1, by omega⟩
  have hv₀₁ : v₀ ≠ v₁ := by simp [v₀, v₁, Fin.ext_iff]; omega
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₀),
    ← Finset.add_sum_erase (Finset.univ.erase v₀) _
      (Finset.mem_erase.mpr ⟨hv₀₁.symm, Finset.mem_univ v₁⟩)]
  have hd₀ : (pathGraph n).degree v₀ = 1 := degree_pathGraph_zero (by omega)
  have hd₁ : (pathGraph n).degree v₁ = 1 := degree_pathGraph_last (by omega)
  have hrest : ∑ u ∈ (Finset.univ.erase v₀).erase v₁, g ((pathGraph n).degree u) =
      ∑ _u ∈ (Finset.univ.erase v₀).erase v₁, g 2 := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hu₁ : u ≠ v₁ := (Finset.mem_erase.mp hu).1
    have hu₀ : u ≠ v₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
    have hval₀ : 0 < u.val := by simp [v₀, Fin.ext_iff] at hu₀; omega
    have hval₁ : u.val < n - 1 := by simp [v₁, Fin.ext_iff] at hu₁; omega
    rw [degree_pathGraph_interior hval₀ hval₁]
  have hcard : #((Finset.univ : Finset (Fin n)).erase v₀ |>.erase v₁) = n - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hv₀₁.symm, Finset.mem_univ v₁⟩),
      Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, Fintype.card_fin]
    omega
  rw [hd₀, hd₁, hrest, Finset.sum_const, hcard, nsmul_eq_mul,
    Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
  ring

/-- Exact evaluation on $P_n$ for $n \ge 3$: `(pathGraph n).albertsonIrregularity = 2`. -/
theorem albertsonIrregularity_pathGraph_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    (pathGraph n).albertsonIrregularity = 2 := by
  rw [albertsonIrregularity_def, edgeDegreeSum_pathGraph_of_three_le hn _ (by norm_num)]; norm_num

theorem albertsonIrregularity_pathGraph_of_le_two {n : ℕ} (hn : n ≤ 2) :
    (pathGraph n).albertsonIrregularity = 0 :=
  (isRegular_pathGraph_of_le_two hn).albertsonIrregularity_eq_zero

/-- Exact evaluation on $P_n$ for $n \ge 3$: `(pathGraph n).sigmaIrregularity = 2`. -/
theorem sigmaIrregularity_pathGraph_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    (pathGraph n).sigmaIrregularity = 2 := by
  rw [sigmaIrregularity_def, edgeDegreeSum_pathGraph_of_three_le hn _ (by norm_num)]; norm_num

theorem sigmaIrregularity_pathGraph_of_le_two {n : ℕ} (hn : n ≤ 2) :
    (pathGraph n).sigmaIrregularity = 0 :=
  (isRegular_pathGraph_of_le_two hn).sigmaIrregularity_eq_zero

/-- Exact evaluation on $P_n$ for $n \ge 3$:
`(pathGraph n).sigmaTotalIrregularity = 2 * ((n : ℝ) - 2)`. -/
theorem sigmaTotalIrregularity_pathGraph_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    (pathGraph n).sigmaTotalIrregularity = 2 * ((n : ℝ) - 2) := by
  have hpairs := (pathGraph n).two_mul_sigmaTotalIrregularity_eq_sum_pairs
  have hinner : ∀ u : Fin n,
      ∑ v : Fin n, (((pathGraph n).degree u : ℝ) - ((pathGraph n).degree v : ℝ)) ^ 2 =
        (((pathGraph n).degree u : ℝ) - (1 : ℕ)) ^ 2 +
          (((pathGraph n).degree u : ℝ) - (1 : ℕ)) ^ 2 +
          ((n : ℝ) - 2) * (((pathGraph n).degree u : ℝ) - (2 : ℕ)) ^ 2 := fun u ↦
    sum_degree_fn_pathGraph hn fun d ↦ (((pathGraph n).degree u : ℝ) - (d : ℝ)) ^ 2
  simp_rw [hinner] at hpairs
  rw [sum_degree_fn_pathGraph hn fun d ↦
    ((d : ℝ) - (1 : ℕ)) ^ 2 + ((d : ℝ) - (1 : ℕ)) ^ 2 + ((n : ℝ) - 2) * ((d : ℝ) - (2 : ℕ)) ^ 2]
    at hpairs
  norm_num at hpairs; linarith

theorem sigmaTotalIrregularity_pathGraph_of_le_two {n : ℕ} (hn : n ≤ 2) :
    (pathGraph n).sigmaTotalIrregularity = 0 :=
  (isRegular_pathGraph_of_le_two hn).sigmaTotalIrregularity_eq_zero

/-- Unconditional path-graph relation (valid for every `n : ℕ`, including `0, 1, 2`):
`(pathGraph n).sigmaTotalIrregularity = ((n : ℝ) - 2) * (pathGraph n).sigmaIrregularity`. -/
theorem sigmaTotalIrregularity_pathGraph (n : ℕ) :
    (pathGraph n).sigmaTotalIrregularity =
      ((n : ℝ) - 2) * (pathGraph n).sigmaIrregularity := by
  by_cases hn : 3 ≤ n
  · rw [sigmaTotalIrregularity_pathGraph_of_three_le hn, sigmaIrregularity_pathGraph_of_three_le hn]
    ring
  · have hn2 : n ≤ 2 := by omega
    rw [sigmaTotalIrregularity_pathGraph_of_le_two hn2, sigmaIrregularity_pathGraph_of_le_two hn2,
      mul_zero]

/-- On every star graph `starGraph c`, $\sigma$ and $\sigma_t$ coincide. -/
theorem sigmaIrregularity_starGraph_eq_sigmaTotalIrregularity {V : Type*} [Fintype V]
    [DecidableEq V] (c : V) :
    (starGraph c).sigmaIrregularity = (starGraph c).sigmaTotalIrregularity := by
  rw [sigmaIrregularity_eq_sigmaTotalIrregularity_iff]
  intro u v huv hnotadj
  have huc : u ≠ c := fun h ↦ hnotadj (h ▸ starGraph_center_adj (h ▸ huv))
  have hvc : v ≠ c := fun h ↦ hnotadj (h ▸ starGraph_center_adj' (h ▸ huv.symm))
  rw [degree_starGraph_of_ne_center huc, degree_starGraph_of_ne_center hvc]

private lemma IsTree.exists_degree_eq_one_of_nontrivial {V : Type*} [Fintype V] [Nontrivial V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) :
    ∃ ℓ : V, T.degree ℓ = 1 := by
  classical
  have hcard := hT.card_edgeFinset
  have hsum := T.sum_degrees_eq_twice_card_edges
  have hmin : 1 ≤ T.minDegree := hT.connected.preconnected.minDegree_pos_of_nontrivial
  by_contra! hno
  have hge2 : ∀ u : V, 2 ≤ T.degree u := fun u ↦ by
    have h1 : 1 ≤ T.degree u := hmin.trans (T.minDegree_le_degree u)
    have hne : T.degree u ≠ 1 := hno u
    omega
  have hsum_ge : 2 * Fintype.card V ≤ ∑ u : V, T.degree u := by
    simpa [mul_comm] using Finset.sum_le_sum (s := (Finset.univ : Finset V)) fun u _ ↦ hge2 u
  omega

/-- **Tree equality characterization**: a finite tree `T` satisfies
`T.sigmaIrregularity = T.sigmaTotalIrregularity` if and only if `T` is a star graph
(`T = starGraph c` for some center `c : V`). -/
theorem IsTree.sigmaIrregularity_eq_sigmaTotalIrregularity_iff_exists_starGraph {V : Type*}
    [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) :
    T.sigmaIrregularity = T.sigmaTotalIrregularity ↔ ∃ c : V, T = starGraph c := by
  classical
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have hcf : T.CliqueFree 3 := hT.isAcyclic.cliqueFree_three
    have hnonadj := T.sigmaIrregularity_eq_sigmaTotalIrregularity_iff.mp heq
    by_cases hdeg2 : ∀ u : V, T.degree u ≤ 2
    · obtain ⟨e⟩ := hT.nonempty_iso_pathGraph_of_degree_le_two hdeg2
      have : Nonempty V := hT.connected.nonempty
      generalize hn : Fintype.card V = n at e
      have hn_pos : 1 ≤ n := hn ▸ Fintype.card_pos
      have hp_eq : (pathGraph n).sigmaIrregularity = (pathGraph n).sigmaTotalIrregularity := by
        rw [← e.sigmaIrregularity_eq, ← e.sigmaTotalIrregularity_eq, heq]
      have hn_le : n ≤ 3 := by
        by_contra! hgt
        have hn3 : 3 ≤ n := by omega
        rw [sigmaIrregularity_pathGraph_of_three_le hn3,
          sigmaTotalIrregularity_pathGraph_of_three_le hn3] at hp_eq
        have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hgt
        linarith
      interval_cases n
      · refine ⟨e.symm 0, eq_starGraph_of_isUniversal_of_cliqueFree_three (fun v hv ↦ ?_) hcf⟩
        exact False.elim (hv (by simpa using congrArg e.symm (Subsingleton.elim (0 : Fin 1) (e v))))
      · refine ⟨e.symm 0, eq_starGraph_of_isUniversal_of_cliqueFree_three (fun v hv ↦ ?_) hcf⟩
        have hev : e v ≠ 0 := fun h0 ↦ hv (by simpa using (congrArg e.symm h0).symm)
        rw [← e.map_adj_iff, e.apply_symm_apply]
        rcases Fin.exists_fin_two.mp ⟨e v, rfl⟩ with h0 | h1
        · exact absurd h0 hev
        · rw [h1]; decide
      · refine ⟨e.symm 1, eq_starGraph_of_isUniversal_of_cliqueFree_three (fun v hv ↦ ?_) hcf⟩
        have hev : e v ≠ 1 := fun h1 ↦ hv (by simpa using (congrArg e.symm h1).symm)
        rw [← e.map_adj_iff, e.apply_symm_apply]
        generalize hx : e v = x at hev ⊢
        fin_cases x
        · decide
        · exact absurd rfl hev
        · decide
    · push Not at hdeg2
      obtain ⟨c, hc⟩ := hdeg2
      have hcard_gt : 3 < Fintype.card V := by
        have : Nonempty V := ⟨c⟩; exact lt_of_le_of_lt hc (T.degree_lt_card_verts c)
      have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨ℓ, hℓ⟩ := hT.exists_degree_eq_one_of_nontrivial
      refine ⟨c, eq_starGraph_of_isUniversal_of_cliqueFree_three (fun w hcw ↦ ?_) hcf⟩
      by_contra hnotadj_cw
      have hdw : T.degree w = T.degree c := hnonadj w c hcw.symm (fun h ↦ hnotadj_cw h.symm)
      have hℓc : ℓ ≠ c := fun h ↦ by rw [h] at hℓ; omega
      have hℓw : ℓ ≠ w := fun h ↦ by rw [h, hdw] at hℓ; omega
      have hadj_c : T.Adj ℓ c := by by_contra hna; have := hnonadj ℓ c hℓc hna; omega
      have hadj_w : T.Adj ℓ w := by by_contra hna; have := hnonadj ℓ w hℓw hna; omega
      obtain ⟨_, _, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hℓ
      exact hcw ((huniq c hadj_c).trans (huniq w hadj_w).symm)
  · rintro ⟨c, hTc⟩
    let dStar : DecidableRel (starGraph c).Adj := inferInstance
    subst hTc
    rw [sigmaIrregularity_congr_decidable (starGraph c) _ dStar,
      sigmaTotalIrregularity_congr_decidable (starGraph c) _ dStar]
    exact sigmaIrregularity_starGraph_eq_sigmaTotalIrregularity c

end PathStarTree

/-! ### 6. Concrete `[Nontrivial]` Separation Witnesses on `Fin 4` -/

section Witnesses

theorem albertsonIrregularity_pathGraph_four : (pathGraph 4).albertsonIrregularity = 2 :=
  albertsonIrregularity_pathGraph_of_three_le (by decide)

theorem sigmaIrregularity_pathGraph_four : (pathGraph 4).sigmaIrregularity = 2 :=
  sigmaIrregularity_pathGraph_of_three_le (by decide)

theorem sigmaTotalIrregularity_pathGraph_four : (pathGraph 4).sigmaTotalIrregularity = 4 := by
  rw [sigmaTotalIrregularity_pathGraph_of_three_le (by decide)]; norm_num

/-- Strict separation $\sigma(P_4) < \sigma_t(P_4)$ (`2 < 4`) on the non-star tree $P_4$. -/
theorem sigmaIrregularity_lt_sigmaTotalIrregularity_pathGraph_four :
    (pathGraph 4).sigmaIrregularity < (pathGraph 4).sigmaTotalIrregularity := by
  rw [sigmaIrregularity_pathGraph_four, sigmaTotalIrregularity_pathGraph_four]; norm_num

private lemma compl_starGraph_fin_four_degrees :
    (starGraph (0 : Fin 4))ᶜ.degree 0 = 0 ∧ (starGraph (0 : Fin 4))ᶜ.degree 1 = 2 ∧
      (starGraph (0 : Fin 4))ᶜ.degree 2 = 2 ∧ (starGraph (0 : Fin 4))ᶜ.degree 3 = 2 := by decide

theorem albertsonIrregularity_compl_starGraph_fin_four :
    (starGraph (0 : Fin 4))ᶜ.albertsonIrregularity = 0 := by
  rw [albertsonIrregularity_eq_zero_iff]
  intro u v huv; fin_cases u <;> fin_cases v <;> revert huv <;> decide

theorem sigmaIrregularity_compl_starGraph_fin_four :
    (starGraph (0 : Fin 4))ᶜ.sigmaIrregularity = 0 := by
  rw [sigmaIrregularity_eq_zero_iff]
  intro u v huv; fin_cases u <;> fin_cases v <;> revert huv <;> decide

theorem sigmaTotalIrregularity_compl_starGraph_fin_four :
    (starGraph (0 : Fin 4))ᶜ.sigmaTotalIrregularity = 12 := by
  obtain ⟨d0, d1, d2, d3⟩ := compl_starGraph_fin_four_degrees
  have hpairs := (starGraph (0 : Fin 4))ᶜ.two_mul_sigmaTotalIrregularity_eq_sum_pairs
  simp only [Fin.sum_univ_four, d0, d1, d2, d3] at hpairs
  norm_num at hpairs; linarith

theorem not_isRegular_compl_starGraph_fin_four : ¬(starGraph (0 : Fin 4))ᶜ.IsRegular := by
  rw [← sigmaTotalIrregularity_eq_zero_iff_isRegular,
    sigmaTotalIrregularity_compl_starGraph_fin_four]; norm_num

theorem not_connected_compl_starGraph_fin_four : ¬(starGraph (0 : Fin 4))ᶜ.Connected := fun h ↦
  not_isRegular_compl_starGraph_fin_four
    ((h.sigmaIrregularity_eq_zero_iff_isRegular).mp sigmaIrregularity_compl_starGraph_fin_four)

/-- Existential separation witness on `Fin 4`: connectedness is essential in
`Connected.albertsonIrregularity_eq_zero_iff_isRegular` and
`Connected.sigmaIrregularity_eq_zero_iff_isRegular`. -/
theorem exists_disconnected_sigmaIrregularity_eq_zero_not_isRegular_fin_four :
    ∃ G : SimpleGraph (Fin 4), ∀ [DecidableRel G.Adj],
      ¬G.Connected ∧ ¬G.IsRegular ∧
        G.albertsonIrregularity = 0 ∧ G.sigmaIrregularity = 0 ∧
        G.sigmaTotalIrregularity = 12 := by
  let d₀ : DecidableRel (starGraph (0 : Fin 4))ᶜ.Adj := inferInstance
  refine ⟨(starGraph (0 : Fin 4))ᶜ, ?_⟩
  intro hDec
  obtain rfl : hDec = d₀ := Subsingleton.elim _ _
  exact ⟨not_connected_compl_starGraph_fin_four, not_isRegular_compl_starGraph_fin_four,
    albertsonIrregularity_compl_starGraph_fin_four, sigmaIrregularity_compl_starGraph_fin_four,
    sigmaTotalIrregularity_compl_starGraph_fin_four⟩

end Witnesses

end SimpleGraph
