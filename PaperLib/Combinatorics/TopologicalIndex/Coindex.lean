/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.TopologicalIndex.Complement
public import PaperLib.Combinatorics.TopologicalIndex.VertexFunction
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Degree-Based Topological Coindices and General First Zagreb Index

Theory (Lean with standard axioms) of complement-graph degree/regularity identities, the general
first Zagreb index, general degree-based additive topological coindices, and the four classical
additive coindices on finite simple graphs `G : SimpleGraph V`, building on
`PaperLib.Combinatorics.TopologicalIndex.Complement` and
`PaperLib.Combinatorics.TopologicalIndex.VertexFunction`:

1. **Complement edge-count, degree, and regularity identities**:
   `SimpleGraph.two_mul_card_edgeFinset_compl_real` ($2|E(\overline{G})| = |V|(|V| - 1) - 2|E(G)|$,
   valid for all finite vertex types including empty), `SimpleGraph.degree_compl_real`
   ($d_{\overline{G}}(v) = |V| - 1 - d_G(v)$ in `ℝ`),
   `SimpleGraph.minDegree_compl_eq_card_sub_one_sub_maxDegree`,
   `SimpleGraph.maxDegree_compl_eq_card_sub_one_sub_minDegree`, and
   `SimpleGraph.isRegular_compl_iff` (building on `SimpleGraph.IsRegular.compl` and
   `SimpleGraph.card_edgeFinset_add_card_edgeFinset_compl`).
2. **General first Zagreb index** $M_1^p(G) = \sum_{u \in V} d_u^p$:
   `SimpleGraph.generalFirstZagrebIndex`, specializations at $p = 0, 1, 2, 3$ ($|V|$, $2|E(G)|$,
   $M_1(G)$, $F(G)$), bridge `SimpleGraph.generalFirstZagrebIndex_eq_genZerothOrderRandicIndex`,
   `Iso` invariance, and regular-graph evaluation.
3. **General degree-based additive coindex**
   $\overline{X}_w(G) = \sum_{uv \in E(\overline{G})} w(d_u, d_v)$:
   `SimpleGraph.edgeDegreeCoindexSum`, with complete algebraic/order APIs, complement dart-fiber
   vertex-sum identity (`SimpleGraph.edgeDegreeCoindexSum_add_eq_sum_compl_degree_mul`),
   `[δ, Δ]` bounds for monotone kernels, `⊤`/`⊥`/subsingleton/regular evaluations, and `Iso`
   invariance.
4. **Classical additive coindices**: `SimpleGraph.firstZagrebCoindex` ($\overline{M}_1$),
   `SimpleGraph.secondZagrebCoindex` ($\overline{M}_2$),
   `SimpleGraph.somborCoindex` ($\overline{SO}$), and edge-coindex bridge
   `SimpleGraph.forgottenCoindex_eq_edgeDegreeCoindexSum` for
   `SimpleGraph.forgottenCoindex` ($\overline{F}$), with Ashrafi–Došlić–Hamzeh identities
   ($\overline{M}_1(G) = 2|E(G)|(|V| - 1) - M_1(G)$ and
   $\overline{M}_1(\overline{G}) = \overline{M}_1(G)$), De–Nayeem–Pal forgotten coindex identity
   ($\overline{F}(G) = (|V| - 1) M_1(G) - F(G)$), Sombor–Zagreb coindex comparisons
   ($\overline{SO}(G) \le \overline{M}_1(G) \le \sqrt{2}\,\overline{SO}(G)$), `[δ, Δ]` bounds,
   `⊥`/`⊤`/regular evaluations, and `Iso` invariance.
5. **Concrete `[Nontrivial]` witnesses**: vanishing on $K_3$ and $\overline{K}_3$ (`Fin 3`), and
   the $C_4$ separation $\overline{SO}(C_4) = 4\sqrt{2} \neq 2\sqrt{2} = SO(\overline{C_4})$.

## Main declarations

- `SimpleGraph.two_mul_card_edgeFinset_compl_real`, `SimpleGraph.degree_compl_real`,
  `SimpleGraph.minDegree_compl_eq_card_sub_one_sub_maxDegree`,
  `SimpleGraph.maxDegree_compl_eq_card_sub_one_sub_minDegree`, `SimpleGraph.isRegular_compl_iff`.
- `SimpleGraph.generalFirstZagrebIndex`, `SimpleGraph.generalFirstZagrebIndex_one`,
  `SimpleGraph.generalFirstZagrebIndex_two`, `SimpleGraph.generalFirstZagrebIndex_three`,
  `SimpleGraph.generalFirstZagrebIndex_eq_genZerothOrderRandicIndex`,
  `SimpleGraph.Iso.generalFirstZagrebIndex_eq`,
  `SimpleGraph.IsRegularOfDegree.generalFirstZagrebIndex_eq`.
- `SimpleGraph.edgeDegreeCoindexSum`,
  `SimpleGraph.edgeDegreeCoindexSum_add_eq_sum_compl_degree_mul`,
  `SimpleGraph.card_compl_mul_minDegree_le_edgeDegreeCoindexSum_of_monotone`,
  `SimpleGraph.edgeDegreeCoindexSum_le_card_compl_mul_maxDegree_of_monotone`,
  `SimpleGraph.Iso.edgeDegreeCoindexSum_eq`.
- `SimpleGraph.firstZagrebCoindex`, `SimpleGraph.secondZagrebCoindex`,
  `SimpleGraph.forgottenCoindex_eq_edgeDegreeCoindexSum`, `SimpleGraph.somborCoindex`,
  `SimpleGraph.firstZagrebCoindex_eq_sum_compl_degree_mul_degree`,
  `SimpleGraph.firstZagrebCoindex_eq_two_mul_edges_mul_sub_firstZagrebIndex`,
  `SimpleGraph.firstZagrebCoindex_compl`,
  `SimpleGraph.forgottenCoindex_eq_sum_compl_degree_mul_degree_sq`,
  `SimpleGraph.forgottenCoindex_eq_card_sub_one_mul_firstZagrebIndex_sub_forgottenIndex`,
  `SimpleGraph.somborCoindex_le_firstZagrebCoindex`,
  `SimpleGraph.firstZagrebCoindex_le_sqrt_two_mul_somborCoindex`.
- `SimpleGraph.coindices_top_fin_three`, `SimpleGraph.coindices_bot_fin_three`,
  `SimpleGraph.somborCoindex_cycleGraph_four`, `SimpleGraph.somborIndex_compl_cycleGraph_four`,
  `SimpleGraph.somborCoindex_cycleGraph_four_ne_somborIndex_compl`.
-/

public section

open scoped Finset

namespace SimpleGraph

/-! ### 0. Shared Private Helpers -/

section CoindexHelpers

private lemma coindex_mono_symm {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x)
    (hmono : ∀ x, Monotone (w x)) {a₁ a₂ b₁ b₂ : ℕ}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) : w a₁ b₁ ≤ w a₂ b₂ := by
  calc w a₁ b₁ ≤ w a₁ b₂ := hmono a₁ hb
    _ = w b₂ a₁ := hw a₁ b₂
    _ ≤ w b₂ a₂ := hmono b₂ ha
    _ = w a₂ b₂ := hw b₂ a₂

private lemma coindex_mono_add (x : ℕ) : Monotone fun y : ℕ ↦ (x : ℝ) + (y : ℝ) :=
  fun _ _ hab ↦ add_le_add_right (Nat.cast_le.mpr hab) _

private lemma coindex_mono_mul (x : ℕ) : Monotone fun y : ℕ ↦ (x : ℝ) * (y : ℝ) :=
  fun _ _ hab ↦ mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hab) (Nat.cast_nonneg x)

private lemma coindex_mono_sq_add_sq (x : ℕ) : Monotone fun y : ℕ ↦ (x : ℝ) ^ 2 + (y : ℝ) ^ 2 :=
  fun a _ hab ↦ add_le_add_right
    (pow_le_pow_left₀ (Nat.cast_nonneg a) (Nat.cast_le.mpr hab) 2) _

private lemma coindex_mono_sqrt_sq_add_sq (x : ℕ) :
    Monotone fun y : ℕ ↦ Real.sqrt ((x : ℝ) ^ 2 + (y : ℝ) ^ 2) :=
  fun _ _ hab ↦ Real.sqrt_le_sqrt (coindex_mono_sq_add_sq x hab)

private lemma coindex_sqrt_sq_add_sq_self (d : ℕ) :
    Real.sqrt ((d : ℝ) ^ 2 + (d : ℝ) ^ 2) = Real.sqrt 2 * (d : ℝ) := by
  rw [← two_mul, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq (Nat.cast_nonneg d)]

end CoindexHelpers

/-! ### 1. Complement Edge-Count, Degree, and Regularity Lemmas -/

section ComplementBasics
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Real complement edge count: $2|E(\overline{G})| = |V|(|V| - 1) - 2|E(G)|$, valid for all
finite vertex types (including empty). -/
theorem two_mul_card_edgeFinset_compl_real [DecidableEq V] :
    (2 : ℝ) * (#Gᶜ.edgeFinset : ℝ) =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) - 2 * (#G.edgeFinset : ℝ) := by
  have hnat : 2 * #G.edgeFinset + 2 * #Gᶜ.edgeFinset = Fintype.card V * (Fintype.card V - 1) := by
    rw [← Nat.mul_add, G.card_edgeFinset_add_card_edgeFinset_compl, Nat.choose_two_right,
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self _))]
  cases isEmpty_or_nonempty V
  · have hG : G.edgeFinset = ∅ := by
      ext e; induction e using Sym2.ind with | _ u _ => exact isEmptyElim u
    have hGc : Gᶜ.edgeFinset = ∅ := by
      ext e; induction e using Sym2.ind with | _ u _ => exact isEmptyElim u
    simp [hG, hGc]
  · have h1 : 1 ≤ Fintype.card V := Fintype.card_pos
    have hr : (2 : ℝ) * (#G.edgeFinset : ℝ) + 2 * (#Gᶜ.edgeFinset : ℝ) =
        (Fintype.card V : ℝ) * ((Fintype.card V - 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [Nat.cast_sub h1, Nat.cast_one] at hr
    linarith

/-- Real complement vertex degree: $\deg_{\overline{G}}(v) = |V| - 1 - \deg_G(v)$. -/
theorem degree_compl_real [DecidableEq V] (v : V) :
    (Gᶜ.degree v : ℝ) = (Fintype.card V : ℝ) - 1 - (G.degree v : ℝ) := by
  have h1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have hle : G.degree v ≤ Fintype.card V - 1 := Nat.le_sub_one_of_lt (G.degree_lt_card_verts v)
  rw [G.degree_compl, Nat.cast_sub hle, Nat.cast_sub h1, Nat.cast_one]

/-- Minimum degree of the complement graph on a nonempty finite vertex set:
$\delta(\overline{G}) = |V| - 1 - \Delta(G)$. -/
theorem minDegree_compl_eq_card_sub_one_sub_maxDegree [DecidableEq V] [Nonempty V] :
    Gᶜ.minDegree = Fintype.card V - 1 - G.maxDegree := by
  have hge : Fintype.card V - 1 - G.maxDegree ≤ Gᶜ.minDegree :=
    le_minDegree_of_forall_le_degree _ _ fun v ↦ by
      rw [G.degree_compl]
      exact Nat.sub_le_sub_left (G.degree_le_maxDegree v) _
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  have hle : Gᶜ.minDegree ≤ Fintype.card V - 1 - G.maxDegree := by
    rw [hv, ← G.degree_compl]
    exact Gᶜ.minDegree_le_degree v
  exact le_antisymm hle hge

/-- Maximum degree of the complement graph on a nonempty finite vertex set:
$\Delta(\overline{G}) = |V| - 1 - \delta(G)$. -/
theorem maxDegree_compl_eq_card_sub_one_sub_minDegree [DecidableEq V] [Nonempty V] :
    Gᶜ.maxDegree = Fintype.card V - 1 - G.minDegree := by
  have hle : Gᶜ.maxDegree ≤ Fintype.card V - 1 - G.minDegree :=
    maxDegree_le_of_forall_degree_le _ _ fun v ↦ by
      rw [G.degree_compl]
      exact Nat.sub_le_sub_left (G.minDegree_le_degree v) _
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  have hge : Fintype.card V - 1 - G.minDegree ≤ Gᶜ.maxDegree := by
    rw [hv, ← G.degree_compl]
    exact Gᶜ.degree_le_maxDegree v
  exact le_antisymm hle hge

/-- The complement of a finite simple graph is regular if and only if the graph is regular. -/
theorem isRegular_compl_iff [DecidableEq V] : Gᶜ.IsRegular ↔ G.IsRegular := by
  refine ⟨fun ⟨d, hd⟩ ↦ ⟨Fintype.card V - 1 - d, fun v ↦ ?_⟩, IsRegular.compl⟩
  have hle : G.degree v ≤ Fintype.card V - 1 := Nat.le_sub_one_of_lt (G.degree_lt_card_verts v)
  have hdv := G.degree_compl v
  have hcv := hd v
  omega

end ComplementBasics

/-! ### 2. General First Zagreb Index ($M_1^p$) -/

section GeneralFirstZagreb
variable {V W : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The **general first Zagreb index** (zeroth-order general Randić / degree-moment index)
$M_1^p(G) = \sum_{u \in V} d_u^p$ for $p \in \mathbb{N}$. -/
def generalFirstZagrebIndex (p : ℕ) : ℝ := ∑ u : V, (G.degree u : ℝ) ^ p

/-- Definitional unfolding of `SimpleGraph.generalFirstZagrebIndex`. -/
theorem generalFirstZagrebIndex_def (p : ℕ) :
    G.generalFirstZagrebIndex p = ∑ u : V, (G.degree u : ℝ) ^ p := by rfl

/-- Unconditional nonnegativity of `SimpleGraph.generalFirstZagrebIndex`. -/
theorem generalFirstZagrebIndex_nonneg (p : ℕ) : 0 ≤ G.generalFirstZagrebIndex p :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Zero-exponent evaluation: $M_1^0(G) = |V|$. -/
@[simp, grind =]
theorem generalFirstZagrebIndex_zero : G.generalFirstZagrebIndex 0 = (Fintype.card V : ℝ) := by
  simp [generalFirstZagrebIndex_def]

/-- Handshaking specialization: $M_1^1(G) = 2|E(G)|$. -/
theorem generalFirstZagrebIndex_one : G.generalFirstZagrebIndex 1 = 2 * (#G.edgeFinset : ℝ) := by
  rw [generalFirstZagrebIndex_def]
  have h : (∑ u : V, (G.degree u : ℝ) ^ 1) = ∑ u : V, (G.degree u : ℝ) :=
    Finset.sum_congr rfl fun _ _ ↦ pow_one _
  rw [h]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

/-- Second-moment specialization: $M_1^2(G) = M_1(G)$. -/
theorem generalFirstZagrebIndex_two : G.generalFirstZagrebIndex 2 = G.firstZagrebIndex :=
  G.firstZagrebIndex_eq_sum_degree_sq.symm

/-- Third-moment specialization: $M_1^3(G) = F(G)$. -/
theorem generalFirstZagrebIndex_three : G.generalFirstZagrebIndex 3 = G.forgottenIndex :=
  G.forgottenIndex_eq_sum_degree_cube.symm

/-- Bridge to the general zeroth-order Randić index at integer exponent `p`:
$M_1^p(G) = {}^0\!R_p(G)$. -/
theorem generalFirstZagrebIndex_eq_genZerothOrderRandicIndex (p : ℕ) :
    G.generalFirstZagrebIndex p = G.genZerothOrderRandicIndex (p : ℝ) := by
  rw [generalFirstZagrebIndex_def, genZerothOrderRandicIndex_eq_sum]
  exact Finset.sum_congr rfl fun u _ ↦ (Real.rpow_natCast _ p).symm

variable {G} in
/-- Graph isomorphisms preserve `SimpleGraph.generalFirstZagrebIndex`. -/
theorem Iso.generalFirstZagrebIndex_eq [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (e : G ≃g H) (p : ℕ) : G.generalFirstZagrebIndex p = H.generalFirstZagrebIndex p := by
  rw [generalFirstZagrebIndex_def, generalFirstZagrebIndex_def]
  exact Fintype.sum_equiv e.toEquiv _ _ fun u ↦ by simp [e.degree_eq]

variable {G} in
/-- Regular-graph evaluation: for a $d$-regular graph, $M_1^p(G) = |V|\, d^p$. -/
theorem IsRegularOfDegree.generalFirstZagrebIndex_eq {d : ℕ} (h : G.IsRegularOfDegree d) (p : ℕ) :
    G.generalFirstZagrebIndex p = (Fintype.card V : ℝ) * (d : ℝ) ^ p := by
  rw [generalFirstZagrebIndex_def,
    Finset.sum_congr rfl fun u _ ↦ by rw [h u], Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

variable {G} in
/-- Regular-graph evaluation of `generalFirstZagrebIndex` in terms of `minDegree`. -/
theorem IsRegular.generalFirstZagrebIndex_eq_minDegree (h : G.IsRegular) (p : ℕ) :
    G.generalFirstZagrebIndex p = (Fintype.card V : ℝ) * (G.minDegree : ℝ) ^ p :=
  h.isRegularOfDegree_minDegree.generalFirstZagrebIndex_eq p

end GeneralFirstZagreb

/-! ### 3. General Degree-Based Additive Topological Coindex -/

section EdgeDegreeCoindexDefs
variable {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- The **degree-based additive topological coindex**
$\overline{X}_w(G) = \sum_{uv \in E(\overline{G})} w(d_u, d_v)$ for symmetric
`w : ℕ → ℕ → ℝ`. -/
def edgeDegreeCoindexSum (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) : ℝ :=
  Gᶜ.symEdgeWeightSum (fun u v ↦ w (G.degree u) (G.degree v)) (fun _ _ ↦ hw _ _)

/-- Definitional unfolding of `SimpleGraph.edgeDegreeCoindexSum` via `symEdgeWeightSum`. -/
theorem edgeDegreeCoindexSum_def (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    G.edgeDegreeCoindexSum w hw =
      Gᶜ.symEdgeWeightSum (fun u v ↦ w (G.degree u) (G.degree v)) (fun _ _ ↦ hw _ _) := by rfl

/-- Summation form of `edgeDegreeCoindexSum` over `Gᶜ.edgeFinset`. -/
theorem edgeDegreeCoindexSum_eq_sum_compl_edgeFinset (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    G.edgeDegreeCoindexSum w hw =
      ∑ e ∈ Gᶜ.edgeFinset,
        Sym2.lift ⟨fun u v ↦ w (G.degree u) (G.degree v), fun _ _ ↦ hw _ _⟩ e :=
  Gᶜ.edgeWeightSum_def _ _

/-- Edgewise congruence of `edgeDegreeCoindexSum` on `E(Gᶜ)`. -/
theorem edgeDegreeCoindexSum_congr {w₁ w₂ : ℕ → ℕ → ℝ} (hw₁ : ∀ x y, w₁ x y = w₁ y x)
    (hw₂ : ∀ x y, w₂ x y = w₂ y x)
    (h : ∀ u v, Gᶜ.Adj u v → w₁ (G.degree u) (G.degree v) = w₂ (G.degree u) (G.degree v)) :
    G.edgeDegreeCoindexSum w₁ hw₁ = G.edgeDegreeCoindexSum w₂ hw₂ :=
  Gᶜ.edgeWeightSum_congr _ _ h

/-- Constant-kernel evaluation of `edgeDegreeCoindexSum`. -/
@[simp]
theorem edgeDegreeCoindexSum_const (c : ℝ) :
    G.edgeDegreeCoindexSum (fun _ _ ↦ c) (fun _ _ ↦ rfl) = (#Gᶜ.edgeFinset : ℝ) * c :=
  Gᶜ.edgeWeightSum_const c

/-- Additivity of `edgeDegreeCoindexSum` in the symmetric kernel. -/
theorem edgeDegreeCoindexSum_add {w₁ w₂ : ℕ → ℕ → ℝ} (hw₁ : ∀ x y, w₁ x y = w₁ y x)
    (hw₂ : ∀ x y, w₂ x y = w₂ y x) :
    G.edgeDegreeCoindexSum (fun x y ↦ w₁ x y + w₂ x y) (fun x y ↦ by rw [hw₁, hw₂]) =
      G.edgeDegreeCoindexSum w₁ hw₁ + G.edgeDegreeCoindexSum w₂ hw₂ :=
  Gᶜ.edgeWeightSum_add _ _

/-- Left scalar multiplication commutes with `edgeDegreeCoindexSum`. -/
theorem edgeDegreeCoindexSum_mul_left (c : ℝ) {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x) :
    G.edgeDegreeCoindexSum (fun x y ↦ c * w x y) (fun x y ↦ by rw [hw]) =
      c * G.edgeDegreeCoindexSum w hw :=
  Gᶜ.edgeWeightSum_mul_left c _

/-- Scalar action commutes with `edgeDegreeCoindexSum`. -/
theorem edgeDegreeCoindexSum_smul (c : ℝ) {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x) :
    G.edgeDegreeCoindexSum (fun x y ↦ c • w x y) (fun x y ↦ by rw [hw]) =
      c • G.edgeDegreeCoindexSum w hw :=
  Gᶜ.edgeWeightSum_smul c _

/-- Nonnegativity of `edgeDegreeCoindexSum` for kernels nonnegative on `E(Gᶜ)`. -/
theorem edgeDegreeCoindexSum_nonneg {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x)
    (h : ∀ u v, Gᶜ.Adj u v → 0 ≤ w (G.degree u) (G.degree v)) :
    0 ≤ G.edgeDegreeCoindexSum w hw :=
  Gᶜ.edgeWeightSum_nonneg _ h

/-- Strict positivity of `edgeDegreeCoindexSum` when `E(Gᶜ)` is nonempty and weights are
strictly positive. -/
theorem edgeDegreeCoindexSum_pos {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x)
    (hne : Gᶜ.edgeFinset.Nonempty) (h : ∀ u v, Gᶜ.Adj u v → 0 < w (G.degree u) (G.degree v)) :
    0 < G.edgeDegreeCoindexSum w hw :=
  Gᶜ.edgeWeightSum_pos _ hne h

/-- Monotonicity of `edgeDegreeCoindexSum` under edgewise kernel inequality on `E(Gᶜ)`. -/
theorem edgeDegreeCoindexSum_le_edgeDegreeCoindexSum {w₁ w₂ : ℕ → ℕ → ℝ}
    (hw₁ : ∀ x y, w₁ x y = w₁ y x) (hw₂ : ∀ x y, w₂ x y = w₂ y x)
    (hle : ∀ u v, Gᶜ.Adj u v → w₁ (G.degree u) (G.degree v) ≤ w₂ (G.degree u) (G.degree v)) :
    G.edgeDegreeCoindexSum w₁ hw₁ ≤ G.edgeDegreeCoindexSum w₂ hw₂ :=
  Gᶜ.edgeWeightSum_le_edgeWeightSum _ _ hle

/-- Uniform lower bound on `edgeDegreeCoindexSum` over `E(Gᶜ)`. -/
theorem card_compl_mul_le_edgeDegreeCoindexSum {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x)
    {c : ℝ} (hle : ∀ u v, Gᶜ.Adj u v → c ≤ w (G.degree u) (G.degree v)) :
    (#Gᶜ.edgeFinset : ℝ) * c ≤ G.edgeDegreeCoindexSum w hw := by
  simpa using
    G.edgeDegreeCoindexSum_le_edgeDegreeCoindexSum (w₁ := fun _ _ ↦ c) (fun _ _ ↦ rfl) hw hle

/-- Uniform upper bound on `edgeDegreeCoindexSum` over `E(Gᶜ)`. -/
theorem edgeDegreeCoindexSum_le_card_compl_mul {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x)
    {c : ℝ} (hle : ∀ u v, Gᶜ.Adj u v → w (G.degree u) (G.degree v) ≤ c) :
    G.edgeDegreeCoindexSum w hw ≤ (#Gᶜ.edgeFinset : ℝ) * c := by
  simpa using
    G.edgeDegreeCoindexSum_le_edgeDegreeCoindexSum (w₂ := fun _ _ ↦ c) hw (fun _ _ ↦ rfl) hle

/-- `[δ, Δ]` lower bound on `edgeDegreeCoindexSum` for coordinatewise monotone symmetric kernels. -/
theorem card_compl_mul_minDegree_le_edgeDegreeCoindexSum_of_monotone {w : ℕ → ℕ → ℝ}
    (hw : ∀ x y, w x y = w y x) (hmono : ∀ x, Monotone (w x)) :
    (#Gᶜ.edgeFinset : ℝ) * w G.minDegree G.minDegree ≤ G.edgeDegreeCoindexSum w hw :=
  G.card_compl_mul_le_edgeDegreeCoindexSum hw fun u v _ ↦
    coindex_mono_symm hw hmono (G.minDegree_le_degree u) (G.minDegree_le_degree v)

/-- `[δ, Δ]` upper bound on `edgeDegreeCoindexSum` for coordinatewise monotone symmetric kernels. -/
theorem edgeDegreeCoindexSum_le_card_compl_mul_maxDegree_of_monotone {w : ℕ → ℕ → ℝ}
    (hw : ∀ x y, w x y = w y x) (hmono : ∀ x, Monotone (w x)) :
    G.edgeDegreeCoindexSum w hw ≤ (#Gᶜ.edgeFinset : ℝ) * w G.maxDegree G.maxDegree :=
  G.edgeDegreeCoindexSum_le_card_compl_mul hw fun u v _ ↦
    coindex_mono_symm hw hmono (G.degree_le_maxDegree u) (G.degree_le_maxDegree v)

/-- `edgeDegreeCoindexSum` vanishes on subsingleton vertex types. -/
theorem edgeDegreeCoindexSum_eq_zero_of_subsingleton [Subsingleton V] (w : ℕ → ℕ → ℝ)
    (hw : ∀ x y, w x y = w y x) : G.edgeDegreeCoindexSum w hw = 0 :=
  Gᶜ.edgeWeightSum_eq_zero_of_subsingleton _ _

/-- **Complement dart-fiber vertex-sum identity**: for any function `f : ℕ → ℝ`,
$\sum_{uv \in E(\overline{G})} (f(d_u) + f(d_v)) = \sum_{u \in V} d_{\overline{G}}(u)\, f(d_u)$. -/
theorem edgeDegreeCoindexSum_add_eq_sum_compl_degree_mul (f : ℕ → ℝ) :
    G.edgeDegreeCoindexSum (fun x y ↦ f x + f y) (fun _ _ ↦ add_comm _ _) =
      ∑ u : V, (Gᶜ.degree u : ℝ) * f (G.degree u) :=
  Gᶜ.edgeWeightSum_add_eq_sum_degree_mul (fun u ↦ f (G.degree u))

end EdgeDegreeCoindexDefs

section EdgeDegreeCoindexSpecial
variable {V W : Type*} [Fintype V] [DecidableEq V]

/-- Regular-graph evaluation of `edgeDegreeCoindexSum` for a given degree `d`. -/
theorem IsRegularOfDegree.edgeDegreeCoindexSum_eq {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (h : G.IsRegularOfDegree d) (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    G.edgeDegreeCoindexSum w hw = (#Gᶜ.edgeFinset : ℝ) * w d d :=
  (G.edgeDegreeCoindexSum_congr hw (fun _ _ ↦ rfl) fun u v _ ↦ by rw [h u, h v]).trans
    (G.edgeDegreeCoindexSum_const _)

/-- Regular-graph evaluation of `edgeDegreeCoindexSum` in terms of `minDegree`. -/
theorem IsRegular.edgeDegreeCoindexSum_eq_minDegree {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : G.IsRegular) (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    G.edgeDegreeCoindexSum w hw = (#Gᶜ.edgeFinset : ℝ) * w G.minDegree G.minDegree :=
  h.isRegularOfDegree_minDegree.edgeDegreeCoindexSum_eq w hw

/-- Complete-graph evaluation: `edgeDegreeCoindexSum` vanishes on `⊤`. -/
@[simp, grind =]
theorem edgeDegreeCoindexSum_top (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    (⊤ : SimpleGraph V).edgeDegreeCoindexSum w hw = 0 := by
  rw [edgeDegreeCoindexSum_eq_sum_compl_edgeFinset]
  exact Finset.sum_eq_zero fun e he ↦ by
    induction e using Sym2.ind with
    | _ u v =>
      have h := ((⊤ : SimpleGraph V).compl_adj u v).mp ((⊤ : SimpleGraph V)ᶜ.mem_edgeFinset.mp he)
      exact False.elim (h.2 h.1)

/-- Edgeless-graph evaluation: `(⊥ : SimpleGraph V).edgeDegreeCoindexSum w hw` equals
`choose(|V|, 2) * w 0 0`. -/
theorem edgeDegreeCoindexSum_bot (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    (⊥ : SimpleGraph V).edgeDegreeCoindexSum w hw =
      (((Fintype.card V).choose 2 : ℕ) : ℝ) * w 0 0 := by
  rw [IsRegularOfDegree.bot.edgeDegreeCoindexSum_eq]
  have hcard : #(⊥ : SimpleGraph V)ᶜ.edgeFinset = (Fintype.card V).choose 2 := by
    have heq : (⊥ : SimpleGraph V)ᶜ.edgeFinset = (⊤ : SimpleGraph V).edgeFinset := by
      ext e; induction e using Sym2.ind with | _ u v => simp
    rw [heq, card_edgeFinset_top_eq_card_choose_two]
  rw [hcard]

/-- Graph isomorphisms preserve `SimpleGraph.edgeDegreeCoindexSum`. -/
theorem Iso.edgeDegreeCoindexSum_eq [Fintype W] [DecidableEq W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (w : ℕ → ℕ → ℝ)
    (hw : ∀ x y, w x y = w y x) :
    G.edgeDegreeCoindexSum w hw = H.edgeDegreeCoindexSum w hw := by
  rw [edgeDegreeCoindexSum_eq_sum_compl_edgeFinset, edgeDegreeCoindexSum_eq_sum_compl_edgeFinset]
  refine Finset.sum_bij (fun a _ ↦ Sym2.map e a)
    (fun a ha ↦ Hᶜ.mem_edgeFinset.mpr <| by
      induction a using Sym2.ind with
      | _ u v =>
        have huv := (G.compl_adj u v).mp (Gᶜ.mem_edgeFinset.mp ha)
        change Hᶜ.Adj (e u) (e v)
        exact (H.compl_adj _ _).mpr ⟨e.injective.ne huv.1, by rw [e.map_adj_iff]; exact huv.2⟩)
    (fun _ _ _ _ h ↦ (Sym2.map.injective e.injective) h)
    (fun b hb ↦ ⟨Sym2.map e.symm b, Gᶜ.mem_edgeFinset.mpr <| by
      induction b using Sym2.ind with
      | _ u v =>
        have huv := (H.compl_adj u v).mp (Hᶜ.mem_edgeFinset.mp hb)
        change Gᶜ.Adj (e.symm u) (e.symm v)
        exact (G.compl_adj _ _).mpr
          ⟨e.symm.injective.ne huv.1, by rw [e.symm.map_adj_iff]; exact huv.2⟩,
      by induction b using Sym2.ind with | _ u v => simp⟩)
    (fun a _ ↦ by induction a using Sym2.ind with | _ u v => simp [e.degree_eq])

end EdgeDegreeCoindexSpecial

/-! ### 4. Classical Additive Topological Coindices ($\overline{M}_1, \overline{M}_2, \overline{F},
    \overline{SO}$) -/

section ClassicalCoindices
section Defs
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The **first Zagreb coindex** $\overline{M}_1(G) = \sum_{uv \in E(\overline{G})} (d_u + d_v)$. -/
def firstZagrebCoindex : ℝ :=
  G.edgeDegreeCoindexSum (fun x y ↦ (x : ℝ) + (y : ℝ)) (fun _ _ ↦ add_comm _ _)

/-- Definitional unfolding of `SimpleGraph.firstZagrebCoindex`. -/
theorem firstZagrebCoindex_def : G.firstZagrebCoindex =
    G.edgeDegreeCoindexSum (fun x y ↦ (x : ℝ) + (y : ℝ)) (fun _ _ ↦ add_comm _ _) := by rfl

/-- The **second Zagreb coindex** $\overline{M}_2(G) = \sum_{uv \in E(\overline{G})} d_u d_v$. -/
def secondZagrebCoindex : ℝ :=
  G.edgeDegreeCoindexSum (fun x y ↦ (x : ℝ) * (y : ℝ)) (fun _ _ ↦ mul_comm _ _)

/-- Definitional unfolding of `SimpleGraph.secondZagrebCoindex`. -/
theorem secondZagrebCoindex_def : G.secondZagrebCoindex =
    G.edgeDegreeCoindexSum (fun x y ↦ (x : ℝ) * (y : ℝ)) (fun _ _ ↦ mul_comm _ _) := by rfl

/-- Edge-coindex bridge for `SimpleGraph.forgottenCoindex`:
$\overline{F}(G) = \sum_{uv \in E(\overline{G})} (d_u^2 + d_v^2)$. -/
theorem forgottenCoindex_eq_edgeDegreeCoindexSum :
    G.forgottenCoindex =
      G.edgeDegreeCoindexSum (fun x y ↦ (x : ℝ) ^ 2 + (y : ℝ) ^ 2) (fun _ _ ↦ add_comm _ _) := by
  rw [G.forgottenCoindex_eq_vertexDegreeCoindex_sq,
    G.vertexDegreeCoindex_eq_sum_edgeFinset_compl,
    G.edgeDegreeCoindexSum_eq_sum_compl_edgeFinset]

/-- The **Sombor coindex**
$\overline{SO}(G) = \sum_{uv \in E(\overline{G})} \sqrt{d_u^2 + d_v^2}$. -/
noncomputable def somborCoindex : ℝ :=
  G.edgeDegreeCoindexSum (fun x y ↦ Real.sqrt ((x : ℝ) ^ 2 + (y : ℝ) ^ 2))
    (fun _ _ ↦ by rw [add_comm ((_ : ℝ) ^ 2)])

/-- Definitional unfolding of `SimpleGraph.somborCoindex`. -/
theorem somborCoindex_def : G.somborCoindex =
    G.edgeDegreeCoindexSum (fun x y ↦ Real.sqrt ((x : ℝ) ^ 2 + (y : ℝ) ^ 2))
      (fun _ _ ↦ by rw [add_comm ((_ : ℝ) ^ 2)]) := by rfl

@[simp, grind =] theorem firstZagrebCoindex_top : (⊤ : SimpleGraph V).firstZagrebCoindex = 0 :=
  edgeDegreeCoindexSum_top _ _

@[simp, grind =] theorem secondZagrebCoindex_top : (⊤ : SimpleGraph V).secondZagrebCoindex = 0 :=
  edgeDegreeCoindexSum_top _ _

@[simp, grind =] theorem forgottenCoindex_top : (⊤ : SimpleGraph V).forgottenCoindex = 0 := by
  rw [forgottenCoindex_eq_edgeDegreeCoindexSum, edgeDegreeCoindexSum_top]

@[simp, grind =] theorem somborCoindex_top : (⊤ : SimpleGraph V).somborCoindex = 0 :=
  edgeDegreeCoindexSum_top _ _

@[simp, grind =] theorem firstZagrebCoindex_bot : (⊥ : SimpleGraph V).firstZagrebCoindex = 0 := by
  rw [firstZagrebCoindex_def, edgeDegreeCoindexSum_bot]; simp

@[simp, grind =] theorem secondZagrebCoindex_bot :
    (⊥ : SimpleGraph V).secondZagrebCoindex = 0 := by
  rw [secondZagrebCoindex_def, edgeDegreeCoindexSum_bot]; simp

@[simp, grind =] theorem somborCoindex_bot : (⊥ : SimpleGraph V).somborCoindex = 0 := by
  rw [somborCoindex_def, edgeDegreeCoindexSum_bot]; simp

/-- Unconditional nonnegativity of `firstZagrebCoindex`. -/
theorem firstZagrebCoindex_nonneg : 0 ≤ G.firstZagrebCoindex :=
  G.edgeDegreeCoindexSum_nonneg _ fun _ _ _ ↦ by positivity

/-- Unconditional nonnegativity of `secondZagrebCoindex`. -/
theorem secondZagrebCoindex_nonneg : 0 ≤ G.secondZagrebCoindex :=
  G.edgeDegreeCoindexSum_nonneg _ fun _ _ _ ↦ by positivity

/-- Unconditional nonnegativity of `somborCoindex`. -/
theorem somborCoindex_nonneg : 0 ≤ G.somborCoindex :=
  G.edgeDegreeCoindexSum_nonneg _ fun _ _ _ ↦ Real.sqrt_nonneg _

/-- Vertex-sum identity for the first Zagreb coindex:
$\overline{M}_1(G) = \sum_{u \in V} d_{\overline{G}}(u)\, d_u$. -/
theorem firstZagrebCoindex_eq_sum_compl_degree_mul_degree :
    G.firstZagrebCoindex = ∑ u : V, (Gᶜ.degree u : ℝ) * (G.degree u : ℝ) :=
  G.edgeDegreeCoindexSum_add_eq_sum_compl_degree_mul (fun d ↦ (d : ℝ))

/-- **Ashrafi–Došlić–Hamzeh identity**:
$\overline{M}_1(G) = 2|E(G)|(|V| - 1) - M_1(G)$. -/
theorem firstZagrebCoindex_eq_two_mul_edges_mul_sub_firstZagrebIndex :
    G.firstZagrebCoindex =
      2 * (#G.edgeFinset : ℝ) * ((Fintype.card V : ℝ) - 1) - G.firstZagrebIndex := by
  rw [G.firstZagrebCoindex_eq_sum_compl_degree_mul_degree, G.firstZagrebIndex_eq_sum_degree_sq]
  have hterm : ∀ u : V, (Gᶜ.degree u : ℝ) * (G.degree u : ℝ) =
      (G.degree u : ℝ) * ((Fintype.card V : ℝ) - 1) - (G.degree u : ℝ) ^ 2 := fun u ↦ by
    rw [G.degree_compl_real u]; ring
  rw [Finset.sum_congr rfl fun u _ ↦ hterm u, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hsum : (∑ u : V, (G.degree u : ℝ)) = 2 * (#G.edgeFinset : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [hsum]

/-- **Complement invariance of the first Zagreb coindex**:
$\overline{M}_1(\overline{G}) = \overline{M}_1(G)$. -/
theorem firstZagrebCoindex_compl : Gᶜ.firstZagrebCoindex = G.firstZagrebCoindex := by
  rw [Gᶜ.firstZagrebCoindex_eq_sum_compl_degree_mul_degree,
    G.firstZagrebCoindex_eq_sum_compl_degree_mul_degree]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Gᶜ.degree_compl_real u, G.degree_compl_real u]
  ring

/-- Vertex-sum identity for the forgotten coindex:
$\overline{F}(G) = \sum_{u \in V} d_{\overline{G}}(u)\, d_u^2$. -/
theorem forgottenCoindex_eq_sum_compl_degree_mul_degree_sq :
    G.forgottenCoindex = ∑ u : V, (Gᶜ.degree u : ℝ) * (G.degree u : ℝ) ^ 2 := by
  rw [G.forgottenCoindex_eq_edgeDegreeCoindexSum]
  exact G.edgeDegreeCoindexSum_add_eq_sum_compl_degree_mul (fun d ↦ (d : ℝ) ^ 2)

/-- Comparison inequality $\overline{SO}(G) \le \overline{M}_1(G)$. -/
theorem somborCoindex_le_firstZagrebCoindex : G.somborCoindex ≤ G.firstZagrebCoindex :=
  G.edgeDegreeCoindexSum_le_edgeDegreeCoindexSum _ _ fun u v _ ↦
    Real.sqrt_le_iff.mpr ⟨by positivity, by
      have hu : (0 : ℝ) ≤ G.degree u := Nat.cast_nonneg _
      have hv : (0 : ℝ) ≤ G.degree v := Nat.cast_nonneg _
      nlinarith⟩

/-- Cauchy–Schwarz comparison inequality $\overline{M}_1(G) \le \sqrt{2}\,\overline{SO}(G)$. -/
theorem firstZagrebCoindex_le_sqrt_two_mul_somborCoindex :
    G.firstZagrebCoindex ≤ Real.sqrt 2 * G.somborCoindex := by
  rw [firstZagrebCoindex_def, somborCoindex_def, ← G.edgeDegreeCoindexSum_mul_left (Real.sqrt 2)]
  refine G.edgeDegreeCoindexSum_le_edgeDegreeCoindexSum _ _ fun u v _ ↦ ?_
  simpa [firstZagrebWeight_def, somborWeight_def] using
    firstZagrebWeight_le_sqrt_two_mul_somborWeight (Nat.cast_nonneg (G.degree u))
      (Nat.cast_nonneg (G.degree v))

/-- `[δ]` lower bound on `firstZagrebCoindex`: $2\overline{m}\,\delta \le \overline{M}_1(G)$. -/
theorem card_compl_mul_two_mul_minDegree_le_firstZagrebCoindex :
    (#Gᶜ.edgeFinset : ℝ) * (2 * (G.minDegree : ℝ)) ≤ G.firstZagrebCoindex := by
  simpa only [two_mul, firstZagrebCoindex_def] using
    G.card_compl_mul_minDegree_le_edgeDegreeCoindexSum_of_monotone _ coindex_mono_add

/-- `[Δ]` upper bound on `firstZagrebCoindex`: $\overline{M}_1(G) \le 2\overline{m}\,\Delta$. -/
theorem firstZagrebCoindex_le_card_compl_mul_two_mul_maxDegree :
    G.firstZagrebCoindex ≤ (#Gᶜ.edgeFinset : ℝ) * (2 * (G.maxDegree : ℝ)) := by
  simpa only [two_mul, firstZagrebCoindex_def] using
    G.edgeDegreeCoindexSum_le_card_compl_mul_maxDegree_of_monotone _ coindex_mono_add

/-- `[δ]` lower bound on `secondZagrebCoindex`: $\overline{m}\,\delta^2 \le \overline{M}_2(G)$. -/
theorem card_compl_mul_minDegree_sq_le_secondZagrebCoindex :
    (#Gᶜ.edgeFinset : ℝ) * (G.minDegree : ℝ) ^ 2 ≤ G.secondZagrebCoindex := by
  simpa only [sq, secondZagrebCoindex_def] using
    G.card_compl_mul_minDegree_le_edgeDegreeCoindexSum_of_monotone _ coindex_mono_mul

/-- `[Δ]` upper bound on `secondZagrebCoindex`: $\overline{M}_2(G) \le \overline{m}\,\Delta^2$. -/
theorem secondZagrebCoindex_le_card_compl_mul_maxDegree_sq :
    G.secondZagrebCoindex ≤ (#Gᶜ.edgeFinset : ℝ) * (G.maxDegree : ℝ) ^ 2 := by
  simpa only [sq, secondZagrebCoindex_def] using
    G.edgeDegreeCoindexSum_le_card_compl_mul_maxDegree_of_monotone _ coindex_mono_mul

/-- `[δ]` lower bound on `forgottenCoindex`: $2\overline{m}\,\delta^2 \le \overline{F}(G)$. -/
theorem card_compl_mul_two_mul_minDegree_sq_le_forgottenCoindex :
    (#Gᶜ.edgeFinset : ℝ) * (2 * (G.minDegree : ℝ) ^ 2) ≤ G.forgottenCoindex := by
  simpa only [two_mul, forgottenCoindex_eq_edgeDegreeCoindexSum] using
    G.card_compl_mul_minDegree_le_edgeDegreeCoindexSum_of_monotone _ coindex_mono_sq_add_sq

/-- `[Δ]` upper bound on `forgottenCoindex`: $\overline{F}(G) \le 2\overline{m}\,\Delta^2$. -/
theorem forgottenCoindex_le_card_compl_mul_two_mul_maxDegree_sq :
    G.forgottenCoindex ≤ (#Gᶜ.edgeFinset : ℝ) * (2 * (G.maxDegree : ℝ) ^ 2) := by
  simpa only [two_mul, forgottenCoindex_eq_edgeDegreeCoindexSum] using
    G.edgeDegreeCoindexSum_le_card_compl_mul_maxDegree_of_monotone _ coindex_mono_sq_add_sq

/-- `[δ]` lower bound on `somborCoindex`: $\sqrt{2}\,\overline{m}\,\delta \le \overline{SO}(G)$. -/
theorem card_compl_mul_sqrt_two_mul_minDegree_le_somborCoindex :
    (#Gᶜ.edgeFinset : ℝ) * (Real.sqrt 2 * (G.minDegree : ℝ)) ≤ G.somborCoindex := by
  simpa only [coindex_sqrt_sq_add_sq_self, somborCoindex_def] using
    G.card_compl_mul_minDegree_le_edgeDegreeCoindexSum_of_monotone _ coindex_mono_sqrt_sq_add_sq

/-- `[Δ]` upper bound on `somborCoindex`: $\overline{SO}(G) \le \sqrt{2}\,\overline{m}\,\Delta$. -/
theorem somborCoindex_le_card_compl_mul_sqrt_two_mul_maxDegree :
    G.somborCoindex ≤ (#Gᶜ.edgeFinset : ℝ) * (Real.sqrt 2 * (G.maxDegree : ℝ)) := by
  simpa only [coindex_sqrt_sq_add_sq_self, somborCoindex_def] using
    G.edgeDegreeCoindexSum_le_card_compl_mul_maxDegree_of_monotone _ coindex_mono_sqrt_sq_add_sq

end Defs

section ForgottenNoDecEq
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Edgeless-graph evaluation of `forgottenCoindex`: `(⊥ : SimpleGraph V).forgottenCoindex = 0`. -/
@[simp, grind =] theorem forgottenCoindex_bot : (⊥ : SimpleGraph V).forgottenCoindex = 0 := by
  classical
  rw [forgottenCoindex_eq_edgeDegreeCoindexSum, edgeDegreeCoindexSum_bot]
  simp

/-- Unconditional nonnegativity of `forgottenCoindex`. -/
theorem forgottenCoindex_nonneg : 0 ≤ G.forgottenCoindex := by
  classical
  rw [G.forgottenCoindex_eq_edgeDegreeCoindexSum]
  exact G.edgeDegreeCoindexSum_nonneg _ fun _ _ _ ↦ by positivity

/-- **De–Nayeem–Pal forgotten coindex identity**:
$\overline{F}(G) = (|V| - 1) M_1(G) - F(G)$. -/
theorem forgottenCoindex_eq_card_sub_one_mul_firstZagrebIndex_sub_forgottenIndex :
    G.forgottenCoindex = ((Fintype.card V : ℝ) - 1) * G.firstZagrebIndex - G.forgottenIndex := by
  classical
  rw [G.forgottenCoindex_eq_sum_compl_degree_mul_degree_sq, G.firstZagrebIndex_eq_sum_degree_sq,
    G.forgottenIndex_eq_sum_degree_cube]
  have hterm : ∀ u : V, (Gᶜ.degree u : ℝ) * (G.degree u : ℝ) ^ 2 =
      ((Fintype.card V : ℝ) - 1) * (G.degree u : ℝ) ^ 2 - (G.degree u : ℝ) ^ 3 := fun u ↦ by
    rw [G.degree_compl_real u]; ring
  rw [Finset.sum_congr rfl fun u _ ↦ hterm u, Finset.sum_sub_distrib, ← Finset.mul_sum]

end ForgottenNoDecEq

section RegularIso
variable {V W : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Regular-graph evaluation of `firstZagrebCoindex`: $\overline{M}_1(G) = 2\overline{m}\,d$. -/
theorem IsRegularOfDegree.firstZagrebCoindex_eq {d : ℕ} (h : G.IsRegularOfDegree d) :
    G.firstZagrebCoindex = (#Gᶜ.edgeFinset : ℝ) * (2 * (d : ℝ)) := by
  rw [firstZagrebCoindex_def, h.edgeDegreeCoindexSum_eq, two_mul]

/-- Regular-graph evaluation of `secondZagrebCoindex`: $\overline{M}_2(G) = \overline{m}\,d^2$. -/
theorem IsRegularOfDegree.secondZagrebCoindex_eq {d : ℕ} (h : G.IsRegularOfDegree d) :
    G.secondZagrebCoindex = (#Gᶜ.edgeFinset : ℝ) * (d : ℝ) ^ 2 := by
  rw [secondZagrebCoindex_def, h.edgeDegreeCoindexSum_eq, sq]

/-- Regular-graph evaluation of `forgottenCoindex`: $\overline{F}(G) = 2\overline{m}\,d^2$. -/
theorem IsRegularOfDegree.forgottenCoindex_eq {d : ℕ} (h : G.IsRegularOfDegree d) :
    G.forgottenCoindex = (#Gᶜ.edgeFinset : ℝ) * (2 * (d : ℝ) ^ 2) := by
  rw [forgottenCoindex_eq_edgeDegreeCoindexSum, h.edgeDegreeCoindexSum_eq, two_mul]

/-- Regular-graph evaluation of `somborCoindex`: $\overline{SO}(G) = \sqrt{2}\,\overline{m}\,d$. -/
theorem IsRegularOfDegree.somborCoindex_eq {d : ℕ} (h : G.IsRegularOfDegree d) :
    G.somborCoindex = (#Gᶜ.edgeFinset : ℝ) * (Real.sqrt 2 * (d : ℝ)) := by
  rw [somborCoindex_def, h.edgeDegreeCoindexSum_eq, coindex_sqrt_sq_add_sq_self]

/-- Regular-graph evaluation of `firstZagrebCoindex` in terms of `minDegree`. -/
theorem IsRegular.firstZagrebCoindex_eq_minDegree (h : G.IsRegular) :
    G.firstZagrebCoindex = (#Gᶜ.edgeFinset : ℝ) * (2 * (G.minDegree : ℝ)) :=
  h.isRegularOfDegree_minDegree.firstZagrebCoindex_eq

/-- Regular-graph evaluation of `secondZagrebCoindex` in terms of `minDegree`. -/
theorem IsRegular.secondZagrebCoindex_eq_minDegree (h : G.IsRegular) :
    G.secondZagrebCoindex = (#Gᶜ.edgeFinset : ℝ) * (G.minDegree : ℝ) ^ 2 :=
  h.isRegularOfDegree_minDegree.secondZagrebCoindex_eq

/-- Regular-graph evaluation of `forgottenCoindex` in terms of `minDegree`. -/
theorem IsRegular.forgottenCoindex_eq_minDegree (h : G.IsRegular) :
    G.forgottenCoindex = (#Gᶜ.edgeFinset : ℝ) * (2 * (G.minDegree : ℝ) ^ 2) :=
  h.isRegularOfDegree_minDegree.forgottenCoindex_eq

/-- Regular-graph evaluation of `somborCoindex` in terms of `minDegree`. -/
theorem IsRegular.somborCoindex_eq_minDegree (h : G.IsRegular) :
    G.somborCoindex = (#Gᶜ.edgeFinset : ℝ) * (Real.sqrt 2 * (G.minDegree : ℝ)) :=
  h.isRegularOfDegree_minDegree.somborCoindex_eq

/-- Graph isomorphisms preserve `SimpleGraph.firstZagrebCoindex`. -/
theorem Iso.firstZagrebCoindex_eq [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (e : G ≃g H) : G.firstZagrebCoindex = H.firstZagrebCoindex :=
  e.edgeDegreeCoindexSum_eq _ _

/-- Graph isomorphisms preserve `SimpleGraph.secondZagrebCoindex`. -/
theorem Iso.secondZagrebCoindex_eq [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (e : G ≃g H) : G.secondZagrebCoindex = H.secondZagrebCoindex :=
  e.edgeDegreeCoindexSum_eq _ _

/-- Graph isomorphisms preserve `SimpleGraph.somborCoindex`. -/
theorem Iso.somborCoindex_eq [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (e : G ≃g H) : G.somborCoindex = H.somborCoindex :=
  e.edgeDegreeCoindexSum_eq _ _

end RegularIso
end ClassicalCoindices

/-! ### 5. Concrete `[Nontrivial]` Witnesses on `Fin 3` and `Fin 4` -/

section Witnesses

/-- Complete-graph `Fin 3` witness: all four classical coindices vanish on $K_3$. -/
theorem coindices_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).firstZagrebCoindex = 0 ∧
      (⊤ : SimpleGraph (Fin 3)).secondZagrebCoindex = 0 ∧
      (⊤ : SimpleGraph (Fin 3)).forgottenCoindex = 0 ∧
      (⊤ : SimpleGraph (Fin 3)).somborCoindex = 0 := by simp

/-- Edgeless `Fin 3` witness: all four classical coindices vanish on $\overline{K}_3$. -/
theorem coindices_bot_fin_three :
    (⊥ : SimpleGraph (Fin 3)).firstZagrebCoindex = 0 ∧
      (⊥ : SimpleGraph (Fin 3)).secondZagrebCoindex = 0 ∧
      (⊥ : SimpleGraph (Fin 3)).forgottenCoindex = 0 ∧
      (⊥ : SimpleGraph (Fin 3)).somborCoindex = 0 := by simp

/-- Explicit evaluation of the Sombor coindex on $C_4$: $\overline{SO}(C_4) = 4\sqrt{2}$. -/
theorem somborCoindex_cycleGraph_four : (cycleGraph 4).somborCoindex = 4 * Real.sqrt 2 := by
  have hreg : (cycleGraph 4).IsRegularOfDegree 2 := fun _ ↦ cycleGraph_degree_three_le (n := 1)
  have hm : #(cycleGraph 4).edgeFinset = 4 := by decide
  have hmc : #(cycleGraph 4)ᶜ.edgeFinset = 2 := by
    have hadd := (cycleGraph 4).card_edgeFinset_add_card_edgeFinset_compl
    have hch : (Fintype.card (Fin 4)).choose 2 = 6 := by decide
    omega
  rw [hreg.somborCoindex_eq, hmc]
  push_cast
  ring

/-- Explicit evaluation of the Sombor index on $\overline{C_4}$:
$SO(\overline{C_4}) = 2\sqrt{2}$. -/
theorem somborIndex_compl_cycleGraph_four : (cycleGraph 4)ᶜ.somborIndex = 2 * Real.sqrt 2 := by
  have hreg : (cycleGraph 4).IsRegularOfDegree 2 := fun _ ↦ cycleGraph_degree_three_le (n := 1)
  have hregc : (cycleGraph 4)ᶜ.IsRegularOfDegree 1 := by simpa using hreg.compl
  have hm : #(cycleGraph 4).edgeFinset = 4 := by decide
  have hmc : #(cycleGraph 4)ᶜ.edgeFinset = 2 := by
    have hadd := (cycleGraph 4).card_edgeFinset_add_card_edgeFinset_compl
    have hch : (Fintype.card (Fin 4)).choose 2 = 6 := by decide
    omega
  rw [hregc.somborIndex_eq, hmc]
  push_cast
  ring

/-- Separation witness on $C_4$: $\overline{SO}(C_4) = 4\sqrt{2} \neq 2\sqrt{2} =
SO(\overline{C_4})$, showing that the Sombor coindex of $G$ differs from the Sombor index of
$\overline{G}$ in general. -/
theorem somborCoindex_cycleGraph_four_ne_somborIndex_compl :
    (cycleGraph 4).somborCoindex ≠ (cycleGraph 4)ᶜ.somborIndex := by
  rw [somborCoindex_cycleGraph_four, somborIndex_compl_cycleGraph_four]
  have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  linarith

end Witnesses

end SimpleGraph
