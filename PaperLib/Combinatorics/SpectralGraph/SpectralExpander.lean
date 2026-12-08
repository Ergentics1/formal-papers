module

public import PaperLib.Combinatorics.Digraph.ExpanderMixing
public import PaperLib.Combinatorics.SimpleGraph.Spectrum

import PaperLib.Combinatorics.SpectralGraph.SpectralRadius

/-!
# Undirected Spectral Expanders, Expander Mixing, and Component / Star Lemmas

This module defines undirected `(n, d, μ)`-spectral expander graphs
(`SimpleGraph.IsSpectralExpander`), bridges them to Vu's directed singular-value spectral expanders
(`Digraph.IsSpectralExpander`) via the spectral theorem for real symmetric adjacency matrices and
Perron–Frobenius identification of the top eigenvalue `d`, derives the undirected Expander Mixing
Lemma (within-set and between-set forms), and proves the expander large-component and
star-neighborhood lemmas used in extremal and coding-theoretic applications, together with concrete
`[Nontrivial]` positive and sharpness witnesses on `Fin 3`.

## Main declarations

- **Predicate and API**: `SimpleGraph.IsSpectralExpander`, `SimpleGraph.isSpectralExpander_def`,
  `SimpleGraph.isSpectralExpander_iff`, `SimpleGraph.IsSpectralExpander.nonneg`,
  `SimpleGraph.IsSpectralExpander.isRegularOfDegree`,
  `SimpleGraph.IsSpectralExpander.connected`,
  `SimpleGraph.IsSpectralExpander.abs_adjEigenvalues_le`,
  `SimpleGraph.IsSpectralExpander.mono`, `SimpleGraph.Iso.isSpectralExpander_iff`,
  `SimpleGraph.IsSpectralExpander.adjEigenvalues_zero_eq`,
  `SimpleGraph.IsSpectralExpander.mu_pos`.
- **Directed bridge**: `SimpleGraph.IsSpectralExpander.toDigraph_isSpectralExpander`.
- **Undirected Expander Mixing Lemma**:
  `SimpleGraph.card_interedges_self_eq_two_mul_card_edgeFinset_induce`,
  `SimpleGraph.IsSpectralExpander.abs_two_mul_card_edgeFinset_induce_sub_le`,
  `SimpleGraph.IsSpectralExpander.abs_card_interedges_sub_div_le`.
- **Component and star lemmas**:
  `SimpleGraph.IsSpectralExpander.exists_connectedComponent_card_ge`,
  `SimpleGraph.IsSpectralExpander.exists_connectedComponent_finset_card_ge`,
  `SimpleGraph.IsSpectralExpander.exists_connectedComponent_induce_card_ge`,
  `SimpleGraph.IsSpectralExpander.exists_subset_connected_card_ge`,
  `SimpleGraph.IsSpectralExpander.exists_mem_adj_all`.
- **Witnesses**: `SimpleGraph.isSpectralExpander_top_fin_three_iff`,
  `SimpleGraph.isSpectralExpander_top_fin_three`,
  `SimpleGraph.not_isSpectralExpander_top_fin_three`.
-/

@[expose] public section

open Finset
open scoped Matrix

namespace SimpleGraph

private lemma adjEigenvalues_congr {V : Type*} [Fintype V] {G : SimpleGraph V}
    (d₁ d₂ : DecidableEq V) (r₁ r₂ : DecidableRel G.Adj) :
    @adjEigenvalues V _ d₁ G r₁ = @adjEigenvalues V _ d₂ G r₂ := by
  have hd : d₁ = d₂ := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  have hr : r₁ = r₂ := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  subst hd hr
  rfl

private lemma isRegularOfDegree_congr {V : Type*} {G : SimpleGraph V}
    (l₁ l₂ : G.LocallyFinite) (d : ℕ) :
    @IsRegularOfDegree V G l₁ d ↔ @IsRegularOfDegree V G l₂ d := by
  have hl : l₁ = l₂ := funext fun _ ↦ Subsingleton.elim _ _
  subst hl
  rfl

private lemma connected_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : G.Connected) : H.Connected :=
  { preconnected := fun u v ↦ by simpa using (hG.preconnected (e.symm u) (e.symm v)).map e.toHom
    nonempty := ⟨e hG.nonempty.some⟩ }

/-! ### 1. Undirected Spectral Expanders and Basic API -/

section PredicateAndAPI

/-- A finite simple graph `G` on `V` is a `(d, μ)`-spectral expander if `0 ≤ μ`, `G` is
`d`-regular and connected, and every nontrivial real adjacency eigenvalue `G.adjEigenvalues i`
(`0 < i`) satisfies `|G.adjEigenvalues i| ≤ μ`. -/
def IsSpectralExpander {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) (μ : ℝ) : Prop := by
  classical
  exact 0 ≤ μ ∧ G.IsRegularOfDegree d ∧ G.Connected ∧
    ∀ i : Fin (Fintype.card V), 0 < (i : ℕ) → |G.adjEigenvalues i| ≤ μ

/-- Characterization of `SimpleGraph.IsSpectralExpander` with explicit decidability instances. -/
@[grind =]
theorem isSpectralExpander_iff {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (μ : ℝ) :
    G.IsSpectralExpander d μ ↔
      0 ≤ μ ∧ G.IsRegularOfDegree d ∧ G.Connected ∧
        ∀ i : Fin (Fintype.card V), 0 < (i : ℕ) → |G.adjEigenvalues i| ≤ μ := by
  classical
  simp only [IsSpectralExpander, isRegularOfDegree_congr inferInstance _,
    adjEigenvalues_congr inferInstance _ inferInstance _]

/-- Definitional equality for `SimpleGraph.IsSpectralExpander`. -/
theorem isSpectralExpander_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (μ : ℝ) :
    G.IsSpectralExpander d μ =
      (0 ≤ μ ∧ G.IsRegularOfDegree d ∧ G.Connected ∧
        ∀ i : Fin (Fintype.card V), 0 < (i : ℕ) → |G.adjEigenvalues i| ≤ μ) :=
  propext (isSpectralExpander_iff G d μ)

section Accessors

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {d : ℕ} {μ : ℝ}

/-- The spectral bound `μ` of a `(d, μ)`-spectral expander is nonnegative. -/
theorem IsSpectralExpander.nonneg (h : G.IsSpectralExpander d μ) : 0 ≤ μ := by
  classical exact (isSpectralExpander_iff G d μ).mp h |>.1

/-- A `(d, μ)`-spectral expander is `d`-regular. -/
theorem IsSpectralExpander.isRegularOfDegree [LocallyFinite G] (h : G.IsSpectralExpander d μ) :
    G.IsRegularOfDegree d := by
  classical
  have h' := ((isSpectralExpander_iff G d μ).mp h).2.1
  exact (isRegularOfDegree_congr _ _ d).mpr h'

/-- A `(d, μ)`-spectral expander is connected. -/
theorem IsSpectralExpander.connected (h : G.IsSpectralExpander d μ) : G.Connected := by
  classical exact ((isSpectralExpander_iff G d μ).mp h).2.2.1

/-- Every nontrivial real adjacency eigenvalue (`0 < i`) of a `(d, μ)`-spectral expander satisfies
`|G.adjEigenvalues i| ≤ μ`. -/
theorem IsSpectralExpander.abs_adjEigenvalues_le [DecidableEq V] [DecidableRel G.Adj]
    (h : G.IsSpectralExpander d μ) {i : Fin (Fintype.card V)} (hi : 0 < (i : ℕ)) :
    |G.adjEigenvalues i| ≤ μ :=
  ((isSpectralExpander_iff G d μ).mp h).2.2.2 i hi

/-- The vertex type of a spectral expander is nonempty (from connectedness). -/
theorem IsSpectralExpander.nonempty (h : G.IsSpectralExpander d μ) : Nonempty V :=
  h.connected.nonempty

/-- Monotonicity of `SimpleGraph.IsSpectralExpander` in the spectral parameter `μ`. -/
theorem IsSpectralExpander.mono {μ' : ℝ} (h : G.IsSpectralExpander d μ) (hle : μ ≤ μ') :
    G.IsSpectralExpander d μ' := by
  classical
  rw [isSpectralExpander_iff]
  exact ⟨h.nonneg.trans hle, h.isRegularOfDegree, h.connected,
    fun i hi ↦ (h.abs_adjEigenvalues_le hi).trans hle⟩

end Accessors

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsSpectralExpander`. -/
theorem Iso.isSpectralExpander_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {d : ℕ} {μ : ℝ} :
    G.IsSpectralExpander d μ ↔ H.IsSpectralExpander d μ := by
  classical
  rw [SimpleGraph.isSpectralExpander_iff, SimpleGraph.isSpectralExpander_iff]
  have hreg : G.IsRegularOfDegree d ↔ H.IsRegularOfDegree d := by
    refine ⟨fun h w ↦ ?_, fun h v ↦ ?_⟩
    · rw [← e.apply_symm_apply w, e.degree_eq]
      exact h (e.symm w)
    · rw [← e.degree_eq v]
      exact h (e v)
  have hconn : G.Connected ↔ H.Connected := ⟨connected_of_iso e, connected_of_iso e.symm⟩
  have heig :
      (∀ i : Fin (Fintype.card V), 0 < (i : ℕ) → |G.adjEigenvalues i| ≤ μ) ↔
        ∀ j : Fin (Fintype.card W), 0 < (j : ℕ) → |H.adjEigenvalues j| ≤ μ := by
    let c := finCongr (Fintype.card_congr e.toEquiv)
    have hfun : G.adjEigenvalues = H.adjEigenvalues ∘ c := e.adjEigenvalues_eq
    refine ⟨fun h j hj ↦ ?_, fun h i hi ↦ ?_⟩
    · have hc : G.adjEigenvalues (c.symm j) = H.adjEigenvalues j := by
        simpa [c] using congrFun hfun (c.symm j)
      rw [← hc]
      exact h (c.symm j) (by simpa [c] using hj)
    · rw [congrFun hfun i]
      exact h (c i) (by simpa [c] using hi)
  exact and_congr_right fun _ ↦ and_congr hreg (and_congr hconn heig)

/-- In a connected `d`-regular graph, the leading real adjacency eigenvalue equals `d`. -/
theorem IsSpectralExpander.adjEigenvalues_zero_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {μ : ℝ} (h : G.IsSpectralExpander d μ) :
    G.adjEigenvalues ⟨0, Fintype.card_pos_iff.mpr h.nonempty⟩ = (d : ℝ) := by
  have : Nonempty V := h.nonempty
  let ones : V → ℝ := Function.const V 1
  have hones_nn : ∀ v : V, 0 ≤ ones v := fun _ ↦ zero_le_one
  have hones_ne : ones ≠ 0 := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    exact Function.ne_iff.mpr ⟨v₀, by simp [ones]⟩
  have heig : G.adjMatrix ℝ *ᵥ ones = (d : ℝ) • ones := by
    ext v
    simp only [adjMatrix_mulVec_const_apply, Pi.smul_apply, smul_eq_mul, ones,
      Function.const_apply, mul_one, h.isRegularOfDegree.degree_eq v]
  have hrad := h.connected.eq_adjSpectralRadius_of_nonneg_mulVec_eq_smul hones_nn hones_ne heig
  rw [G.adjSpectralRadius_eq_adjEigenvalues_zero] at hrad
  exact hrad.symm

/-- Every `(d, μ)`-spectral expander with `0 < d` satisfies `0 < μ`. -/
theorem IsSpectralExpander.mu_pos {V : Type*} [Fintype V] {G : SimpleGraph V} {d : ℕ} {μ : ℝ}
    (h : G.IsSpectralExpander d μ) (hd : 0 < d) : 0 < μ := by
  classical
  have : Nonempty V := h.nonempty
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hdeg_pos : 0 < G.degree v₀ := by rw [h.isRegularOfDegree.degree_eq v₀]; exact hd
  obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (by rwa [G.card_neighborFinset_eq_degree])
  have hadj : G.Adj v₀ w₀ := (G.mem_neighborFinset v₀ w₀).mp hw₀
  have : Nontrivial V := ⟨⟨v₀, w₀, G.ne_of_adj hadj⟩⟩
  have hcard : 1 < Fintype.card V := Fintype.one_lt_card
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  have hsum : ∑ i : Fin (Fintype.card V), G.adjEigenvalues i = 0 := G.sum_adjEigenvalues_eq_zero
  rw [← Finset.add_sum_erase Finset.univ G.adjEigenvalues (Finset.mem_univ i₀),
    h.adjEigenvalues_zero_eq] at hsum
  have htail_lt : ∑ i ∈ Finset.univ.erase i₀, G.adjEigenvalues i < 0 := by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    linarith
  have hex : ∃ i ∈ Finset.univ.erase i₀, G.adjEigenvalues i < 0 := by
    by_contra hnone
    push Not at hnone
    exact absurd (Finset.sum_nonneg hnone) htail_lt.not_ge
  obtain ⟨i, hi_mem, hi_lt⟩ := hex
  have hi_ne : i ≠ i₀ := (Finset.mem_erase.mp hi_mem).1
  have hi_pos : 0 < (i : ℕ) := Nat.pos_of_ne_zero fun h0 ↦ hi_ne (Fin.ext h0)
  have habs := h.abs_adjEigenvalues_le hi_pos
  linarith [(neg_le_abs (G.adjEigenvalues i)).trans habs]

end PredicateAndAPI

/-! ### 2. Bridge to Directed Spectral Expanders (`Digraph.IsSpectralExpander`) -/

section DigraphBridge

private lemma toDigraph_isRegularOfDegree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [LocallyFinite G] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    G.toDigraph.IsRegularOfDegree d := by
  classical
  intro v
  have hout : G.toDigraph.outDegree v = G.degree v := by
    rw [Digraph.outDegree_eq_card_filter, ← G.card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp [G.mem_neighborFinset]
  have hin : G.toDigraph.inDegree v = G.degree v := by
    rw [Digraph.inDegree_eq_card_filter, ← G.card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp [G.mem_neighborFinset, G.adj_comm]
  exact ⟨hout.trans (hreg.degree_eq v), hin.trans (hreg.degree_eq v)⟩

private lemma toDigraph_adjMatrix_transpose {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Type*) [Zero R] [One R] :
    (PaperLib.Digraph.adjMatrix G.toDigraph R)ᵀ = G.adjMatrix R := by
  classical
  ext u v
  simp [SimpleGraph.adjMatrix_apply, G.adj_comm]

/-- Every undirected `(d, μ)`-spectral expander `G` defines a directed `(d, μ)`-spectral expander
`G.toDigraph` in the sense of `Digraph.IsSpectralExpander`. -/
theorem IsSpectralExpander.toDigraph_isSpectralExpander {V : Type*} [Fintype V]
    {G : SimpleGraph V} {d : ℕ} {μ : ℝ} (hG : G.IsSpectralExpander d μ) :
    G.toDigraph.IsSpectralExpander d μ := by
  classical
  rw [Digraph.isSpectralExpander_iff_transpose_mulVec]
  refine ⟨hG.nonneg, toDigraph_isRegularOfDegree hG.isRegularOfDegree, fun g hg ↦ ?_⟩
  rw [toDigraph_adjMatrix_transpose]
  have : Nonempty V := hG.nonempty
  by_cases hcard1 : Fintype.card V = 1
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard1.le
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hg0 : g = 0 := by
      ext v
      have hsum_eq : ∑ u : V, g u = g v₀ := by
        rw [Finset.sum_eq_single v₀ (fun u _ hu ↦ absurd (Subsingleton.elim u v₀) hu)
          (fun h ↦ absurd (Finset.mem_univ v₀) h)]
      rw [Subsingleton.elim v v₀, ← hsum_eq, hg]
      rfl
    simp [hg0]
  · have hcard : 1 < Fintype.card V := Nat.lt_of_le_of_ne Fintype.card_pos (Ne.symm hcard1)
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    let b : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V) :=
      G.isHermitian_adjMatrix_real.eigenvectorBasis.reindex e.symm
    let lam : Fin (Fintype.card V) → ℝ := G.adjEigenvalues
    let T := (G.adjMatrix ℝ).toEuclideanLin
    have hT_symm : T.IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr G.isHermitian_adjMatrix_real
    have hb_eig : ∀ i : Fin (Fintype.card V), T (b i) = lam i • b i := fun i ↦ by
      have heig_val : G.isHermitian_adjMatrix_real.eigenvalues (e i) = lam i := by
        simp [Matrix.IsHermitian.eigenvalues, e, lam, adjEigenvalues_def]
      apply WithLp.ofLp_injective 2
      simpa [T, Matrix.toLpLin_apply, b, OrthonormalBasis.reindex_apply, heig_val] using
        G.isHermitian_adjMatrix_real.mulVec_eigenvectorBasis (e i)
    let gE : EuclideanSpace ℝ V := WithLp.toLp 2 g
    let AgE : EuclideanSpace ℝ V := T gE
    have hAgE_coe : AgE.ofLp = G.adjMatrix ℝ *ᵥ g := rfl
    have hnorm_eq : ∀ f : V → ℝ, ‖WithLp.toLp 2 f‖ ^ 2 = f ⬝ᵥ f := fun f ↦ by
      rw [EuclideanSpace.norm_sq_eq]
      simp [dotProduct, sq]
    have hnorm_g : g ⬝ᵥ g = ∑ i : Fin (Fintype.card V), (inner ℝ (b i) gE) ^ 2 := by
      rw [← hnorm_eq g, ← b.sum_sq_norm_inner_right gE]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [sq_abs]
    have hnorm_Ag : (G.adjMatrix ℝ *ᵥ g) ⬝ᵥ (G.adjMatrix ℝ *ᵥ g) =
        ∑ i : Fin (Fintype.card V), (lam i) ^ 2 * (inner ℝ (b i) gE) ^ 2 := by
      rw [← hAgE_coe, ← hnorm_eq, ← b.sum_sq_norm_inner_right AgE]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hinn : inner ℝ (b i) AgE = lam i * inner ℝ (b i) gE := by
        change inner ℝ (b i) (T gE) = lam i * inner ℝ (b i) gE
        rw [← hT_symm (b i) gE, hb_eig i, inner_smul_left]
        simp
      rw [hinn, Real.norm_eq_abs, sq_abs, mul_pow]
    rw [hnorm_Ag, hnorm_g, Finset.mul_sum]
    let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
    let i₁ : Fin (Fintype.card V) := ⟨1, hcard⟩
    by_cases hlam1 : lam i₁ = (d : ℝ)
    · have hd_le : (d : ℝ) ≤ μ := by
        have h1 := hG.abs_adjEigenvalues_le (i := i₁) (by simp [i₁])
        change |lam i₁| ≤ μ at h1
        rw [hlam1, abs_of_nonneg (Nat.cast_nonneg d)] at h1
        exact h1
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have habs : |lam i| ≤ μ := by
        by_cases hi0 : (i : ℕ) = 0
        · have hi_eq : i = i₀ := Fin.ext hi0
          rw [hi_eq]
          change |G.adjEigenvalues i₀| ≤ μ
          rw [hG.adjEigenvalues_zero_eq, abs_of_nonneg (Nat.cast_nonneg d)]
          exact hd_le
        · exact hG.abs_adjEigenvalues_le (Nat.pos_of_ne_zero hi0)
      have hsq : lam i ^ 2 ≤ μ ^ 2 := by
        rw [← sq_abs (lam i)]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    · have hlam0 : lam i₀ = (d : ℝ) := hG.adjEigenvalues_zero_eq
      have hlam1_lt : lam i₁ < (d : ℝ) :=
        lt_of_le_of_ne (hlam0 ▸ G.adjEigenvalues_antitone (Fin.zero_le i₁)) hlam1
      have hne_d : ∀ i : Fin (Fintype.card V), i ≠ i₀ → lam i ≠ (d : ℝ) := fun i hi0 ↦ by
        have hi1 : i₁ ≤ i := Fin.le_def.mpr (Nat.succ_le_of_lt (Nat.pos_of_ne_zero
          (fun h0 ↦ hi0 (Fin.ext h0))))
        exact ((G.adjEigenvalues_antitone hi1).trans_lt hlam1_lt).ne
      let ones : V → ℝ := Function.const V 1
      let onesE : EuclideanSpace ℝ V := WithLp.toLp 2 ones
      have hT_ones : T onesE = (d : ℝ) • onesE := by
        apply WithLp.ofLp_injective 2
        ext v
        simp [T, Matrix.toLpLin_apply, onesE, ones, hG.isRegularOfDegree.degree_eq v]
      have hones_orth : ∀ i : Fin (Fintype.card V), i ≠ i₀ → inner ℝ (b i) onesE = 0 := by
        intro i hi0
        have h1 : lam i * inner ℝ (b i) onesE = (d : ℝ) * inner ℝ (b i) onesE := by
          calc lam i * inner ℝ (b i) onesE
              = inner ℝ (lam i • b i) onesE := by rw [inner_smul_left]; simp
            _ = inner ℝ (T (b i)) onesE := by rw [hb_eig i]
            _ = inner ℝ (b i) (T onesE) := hT_symm (b i) onesE
            _ = inner ℝ (b i) ((d : ℝ) • onesE) := by rw [hT_ones]
            _ = (d : ℝ) * inner ℝ (b i) onesE := by rw [inner_smul_right]
        have hmul : (lam i - (d : ℝ)) * inner ℝ (b i) onesE = 0 := by linarith
        exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (hne_d i hi0))
      have hones_repr : onesE = inner ℝ (b i₀) onesE • b i₀ := by
        conv_lhs => rw [← b.sum_repr' onesE]
        rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by rw [hones_orth i hi, zero_smul])
          (fun h ↦ absurd (Finset.mem_univ i₀) h)]
      have hones_inn_ne : inner ℝ (b i₀) onesE ≠ 0 := by
        intro h0
        have hzero : onesE = 0 := by rw [hones_repr, h0, zero_smul]
        obtain ⟨v₀⟩ := ‹Nonempty V›
        have := congrArg (fun x : EuclideanSpace ℝ V ↦ x.ofLp v₀) hzero
        simp [onesE, ones] at this
      have hbg0 : inner ℝ (b i₀) gE = 0 := by
        have h0 : inner ℝ onesE gE = 0 := by
          simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, onesE,
            ones, Function.const_apply, mul_one, gE] using hg
        have h1 : inner ℝ onesE gE = inner ℝ (b i₀) onesE * inner ℝ (b i₀) gE := by
          conv_lhs => rw [hones_repr, inner_smul_left]
          simp
        rw [h1] at h0
        exact (mul_eq_zero.mp h0).resolve_left hones_inn_ne
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hi0 : i = i₀
      · subst hi0
        simp [hbg0]
      · have hi_pos : 0 < (i : ℕ) := Nat.pos_of_ne_zero fun h0 ↦ hi0 (Fin.ext h0)
        have hsq : lam i ^ 2 ≤ μ ^ 2 := by
          rw [← sq_abs (lam i)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hG.abs_adjEigenvalues_le hi_pos) 2
        exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

end DigraphBridge

/-! ### 3. Undirected Expander Mixing Lemma -/

section ExpanderMixing

/-- For any finite simple graph `G` and vertex subset `U : Finset V`, the number of directed arcs
of `G.toDigraph` inside `U × U` equals twice the number of undirected edges of `G.induce U`. -/
theorem card_interedges_self_eq_two_mul_card_edgeFinset_induce {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) :
    #(G.toDigraph.interedges U U) = 2 * #(G.induce (U : Set V)).edgeFinset := by
  have h1 : #(G.toDigraph.interedges U U) = ∑ u ∈ U, #(U.filter fun v ↦ G.Adj u v) := by
    classical
    have heq : G.toDigraph.interedges U U = (U ×ˢ U).filter fun p ↦ G.Adj p.1 p.2 := by
      ext ⟨u, v⟩
      simp [Digraph.mem_interedges_iff, and_assoc]
    rw [heq, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.card_filter]
  have h2 : ∑ u ∈ U, #(U.filter fun v ↦ G.Adj u v) =
      ∑ u : (U : Set V), (G.induce (U : Set V)).degree u := by
    rw [← Finset.sum_coe_sort U]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have heq : U.filter (fun v ↦ G.Adj u.1 v) =
        ((G.induce (U : Set V)).neighborFinset u).map (.subtype (· ∈ (U : Set V))) := by
      ext v
      simp [and_comm]
    rw [heq, Finset.card_map, card_neighborFinset_eq_degree]
  rw [h1, h2, (G.induce (U : Set V)).sum_degrees_eq_twice_card_edges]

/-- **Undirected Expander Mixing Lemma (within-set form)**: for a `(d, μ)`-spectral expander `G` on
`V` and any `U : Finset V`, `|2 * #E(G[U]) - (d / |V|) * |U|^2| ≤ μ * |U|`. -/
theorem IsSpectralExpander.abs_two_mul_card_edgeFinset_induce_sub_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {μ : ℝ}
    (hG : G.IsSpectralExpander d μ) (U : Finset V) :
    |(2 : ℝ) * #(G.induce (U : Set V)).edgeFinset -
        (d : ℝ) / Fintype.card V * (#U : ℝ) ^ 2| ≤ μ * (#U : ℝ) := by
  have hmix := hG.toDigraph_isSpectralExpander.abs_card_interedges_sub_div_le_mul_sqrt_card U U
  rw [card_interedges_self_eq_two_mul_card_edgeFinset_induce] at hmix
  have hsq : Real.sqrt ((#U : ℝ) * (#U : ℝ)) = (#U : ℝ) :=
    Real.sqrt_mul_self (Nat.cast_nonneg _)
  rw [hsq] at hmix
  simpa only [Nat.cast_mul, Nat.cast_ofNat, sq, mul_assoc] using hmix

/-- **Undirected Expander Mixing Lemma (between-set form)**: for a `(d, μ)`-spectral expander `G`
on `V` and any `U W : Finset V`, `|e_G(U, W) - (d / |V|) * |U| * |W|| ≤ μ * √(|U| * |W|)`. -/
theorem IsSpectralExpander.abs_card_interedges_sub_div_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {μ : ℝ}
    (hG : G.IsSpectralExpander d μ) (U W : Finset V) :
    |((Rel.interedges G.Adj U W).card : ℝ) -
        (d : ℝ) / Fintype.card V * (#U : ℝ) * (#W : ℝ)| ≤
      μ * Real.sqrt ((#U : ℝ) * (#W : ℝ)) := by
  have hcard : (Rel.interedges G.Adj U W).card = #(G.toDigraph.interedges U W) := by
    congr 1
    ext ⟨u, v⟩
    simp [Rel.mem_interedges_iff, Digraph.mem_interedges_iff]
  rw [hcard]
  simpa only [mul_assoc] using
    hG.toDigraph_isSpectralExpander.abs_card_interedges_sub_div_le_mul_sqrt_card U W

end ExpanderMixing

/-! ### 4. Expander Component and Star Lemmas -/

section ComponentAndStar

private lemma card_edgeFinset_induce_upper_of_isSpectralExpander {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {μ : ℝ}
    (hG : G.IsSpectralExpander d μ) (U : Finset V) :
    (2 : ℝ) * #(G.induce (U : Set V)).edgeFinset ≤
      (d : ℝ) / Fintype.card V * (#U : ℝ) ^ 2 + μ * (#U : ℝ) := by
  have h := (abs_le.mp (hG.abs_two_mul_card_edgeFinset_induce_sub_le U)).2
  linarith

private lemma card_edgeFinset_induce_lower_of_isSpectralExpander {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {μ : ℝ}
    (hG : G.IsSpectralExpander d μ) (U : Finset V) :
    (d : ℝ) / Fintype.card V * (#U : ℝ) ^ 2 - μ * (#U : ℝ) ≤
      (2 : ℝ) * #(G.induce (U : Set V)).edgeFinset := by
  have h := (abs_le.mp (hG.abs_two_mul_card_edgeFinset_induce_sub_le U)).1
  linarith

/-- If `G` is a `(d, μ)`-spectral expander with `0 < d`, then every spanning subgraph `H ≤ G` with
at least `μ * |V|` edges has a connected component of size at least `|E(H)| / d`. -/
theorem IsSpectralExpander.exists_connectedComponent_card_ge {V : Type*} [Fintype V]
    {G H : SimpleGraph V} [DecidableRel H.Adj] {d : ℕ} {μ : ℝ}
    (hG : G.IsSpectralExpander d μ) (hd : 0 < d) (hHG : H ≤ G)
    (hE : μ * Fintype.card V ≤ (#H.edgeFinset : ℝ)) :
    ∃ c : H.ConnectedComponent, (#H.edgeFinset : ℝ) / d ≤ (c.supp.ncard : ℝ) := by
  classical
  have : Nonempty V := hG.nonempty
  have : Nonempty H.ConnectedComponent := SimpleGraph.nonempty_connectedComponent_iff.mpr this
  obtain ⟨c₀, -, hc₀_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset H.ConnectedComponent)
      (fun c ↦ c.supp.ncard) Finset.univ_nonempty
  let b : ℕ := c₀.supp.ncard
  let U : H.ConnectedComponent → Finset V := fun c ↦ c.supp.toFinset
  have hU_card : ∀ c : H.ConnectedComponent, #(U c) = c.supp.ncard := fun c ↦ by
    rw [← Set.ncard_coe_finset (U c)]
    simp [U]
  have hU_le : ∀ c : H.ConnectedComponent, (#(U c) : ℝ) ≤ (b : ℝ) := fun c ↦ by
    rw [hU_card]
    exact Nat.cast_le.mpr (hc₀_max c (Finset.mem_univ c))
  have hU_sum : ∑ c : H.ConnectedComponent, (#(U c) : ℝ) = (Fintype.card V : ℝ) := by
    have hnat : ∑ c : H.ConnectedComponent, c.supp.ncard = Fintype.card V := by
      simpa [Nat.card_eq_fintype_card] using H.sum_connectedComponent_ncard_supp
    simp_rw [hU_card]
    exact_mod_cast hnat
  have hE_sum : (2 : ℝ) * (#H.edgeFinset : ℝ) ≤
      ∑ c : H.ConnectedComponent, (2 : ℝ) * #(G.induce (U c : Set V)).edgeFinset := by
    have hnat_sum : ∑ c : H.ConnectedComponent, c.toSimpleGraph.edgeSet.ncard = H.edgeSet.ncard :=
      H.sum_connectedComponent_ncard_edgeSet
    have hH_card : #H.edgeFinset = H.edgeSet.ncard := by
      rw [← Set.ncard_coe_finset H.edgeFinset, coe_edgeFinset]
    have hterm : ∀ c : H.ConnectedComponent,
        c.toSimpleGraph.edgeSet.ncard ≤ #(G.induce (U c : Set V)).edgeFinset := fun c ↦ by
      rw [← coe_edgeFinset c.toSimpleGraph, Set.ncard_coe_finset]
      let f : c.toSimpleGraph.edgeFinset → (G.induce (U c : Set V)).edgeFinset := fun e ↦
        ⟨e.1.map fun x ↦ ⟨x.1, by simp [U]⟩, by
          rcases e with ⟨e, he⟩
          induction e with
          | h x y =>
            simp only [mem_edgeFinset, mem_edgeSet] at he
            simpa [mem_edgeFinset] using hHG he⟩
      have hf_inj : Function.Injective f := fun e₁ e₂ he ↦ by
        apply Subtype.ext
        have hval := congrArg Subtype.val he
        have hinj : Function.Injective (fun x : c ↦ (⟨x.1, by simp [U]⟩ : (U c : Set V))) :=
          fun x y hxy ↦ Subtype.ext (congrArg (fun z : (U c : Set V) ↦ z.1) hxy)
        exact Sym2.map.injective hinj hval
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf_inj
    have hle_nat : #H.edgeFinset ≤ ∑ c : H.ConnectedComponent,
        #(G.induce (U c : Set V)).edgeFinset := by
      rw [hH_card, ← hnat_sum]
      exact Finset.sum_le_sum fun c _ ↦ hterm c
    have hle_real : (#H.edgeFinset : ℝ) ≤
        ∑ c : H.ConnectedComponent, (#(G.induce (U c : Set V)).edgeFinset : ℝ) := by
      exact_mod_cast hle_nat
    rw [← Finset.mul_sum]
    linarith
  have hmix_sum : ∑ c : H.ConnectedComponent, (2 : ℝ) * #(G.induce (U c : Set V)).edgeFinset ≤
      ((d : ℝ) / Fintype.card V * (b : ℝ) + μ) * (Fintype.card V : ℝ) := by
    calc ∑ c : H.ConnectedComponent, (2 : ℝ) * #(G.induce (U c : Set V)).edgeFinset
        ≤ ∑ c : H.ConnectedComponent,
            ((d : ℝ) / Fintype.card V * (#(U c) : ℝ) ^ 2 + μ * (#(U c) : ℝ)) :=
          Finset.sum_le_sum fun c _ ↦ card_edgeFinset_induce_upper_of_isSpectralExpander hG (U c)
      _ ≤ ∑ c : H.ConnectedComponent,
            ((d : ℝ) / Fintype.card V * (b : ℝ) + μ) * (#(U c) : ℝ) := by
          refine Finset.sum_le_sum fun c _ ↦ ?_
          have hsq : (d : ℝ) / Fintype.card V * (#(U c) : ℝ) ^ 2 ≤
              (d : ℝ) / Fintype.card V * (b : ℝ) * (#(U c) : ℝ) := by
            have hcoeff : 0 ≤ (d : ℝ) / Fintype.card V * (#(U c) : ℝ) := by positivity
            calc (d : ℝ) / Fintype.card V * (#(U c) : ℝ) ^ 2
                = (d : ℝ) / Fintype.card V * (#(U c) : ℝ) * (#(U c) : ℝ) := by ring
              _ ≤ (d : ℝ) / Fintype.card V * (#(U c) : ℝ) * (b : ℝ) :=
                  mul_le_mul_of_nonneg_left (hU_le c) hcoeff
              _ = (d : ℝ) / Fintype.card V * (b : ℝ) * (#(U c) : ℝ) := by ring
          linarith
      _ = ((d : ℝ) / Fintype.card V * (b : ℝ) + μ) *
            ∑ c : H.ConnectedComponent, (#(U c) : ℝ) := (Finset.mul_sum _ _ _).symm
      _ = ((d : ℝ) / Fintype.card V * (b : ℝ) + μ) * (Fintype.card V : ℝ) := by rw [hU_sum]
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hcomb : (2 : ℝ) * (#H.edgeFinset : ℝ) ≤ (d : ℝ) * (b : ℝ) + μ * (Fintype.card V : ℝ) := by
    have hrhs : ((d : ℝ) / Fintype.card V * (b : ℝ) + μ) * (Fintype.card V : ℝ) =
        (d : ℝ) * (b : ℝ) + μ * (Fintype.card V : ℝ) := by
      field_simp [hn_pos.ne']
    exact hE_sum.trans (hmix_sum.trans_eq hrhs)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  refine ⟨c₀, (div_le_iff₀ hd_pos).mpr ?_⟩
  change (#H.edgeFinset : ℝ) ≤ (b : ℝ) * d
  linarith

/-- Finset version of `exists_connectedComponent_card_ge`: under the same hypotheses, there is a
vertex `Finset` `S` realizing the vertex set of a connected component of `H` with
`#E(H) / d ≤ #S`. -/
theorem IsSpectralExpander.exists_connectedComponent_finset_card_ge {V : Type*} [Fintype V]
    {G H : SimpleGraph V} [DecidableRel H.Adj] {d : ℕ} {μ : ℝ}
    (hG : G.IsSpectralExpander d μ) (hd : 0 < d) (hHG : H ≤ G)
    (hE : μ * Fintype.card V ≤ (#H.edgeFinset : ℝ)) :
    ∃ S : Finset V, (∃ c : H.ConnectedComponent, (S : Set V) = c.supp) ∧
      (#H.edgeFinset : ℝ) / d ≤ (#S : ℝ) := by
  classical
  obtain ⟨c, hc⟩ := hG.exists_connectedComponent_card_ge hd hHG hE
  refine ⟨c.supp.toFinset, ⟨c, by simp⟩, ?_⟩
  rw [← Set.ncard_coe_finset c.supp.toFinset, Set.coe_toFinset]
  exact hc

/-- `Fintype.card` version of `exists_connectedComponent_card_ge`. -/
theorem IsSpectralExpander.exists_connectedComponent_fintypeCard_ge {V : Type*} [Fintype V]
    {G H : SimpleGraph V} [DecidableRel H.Adj]
    [∀ c : H.ConnectedComponent, Fintype c] {d : ℕ} {μ : ℝ}
    (hG : G.IsSpectralExpander d μ) (hd : 0 < d) (hHG : H ≤ G)
    (hE : μ * Fintype.card V ≤ (#H.edgeFinset : ℝ)) :
    ∃ c : H.ConnectedComponent, (#H.edgeFinset : ℝ) / d ≤ (Fintype.card c : ℝ) := by
  obtain ⟨c, hc⟩ := hG.exists_connectedComponent_card_ge hd hHG hE
  refine ⟨c, ?_⟩
  rwa [ConnectedComponent.ncard_supp, Nat.card_eq_fintype_card] at hc

private def componentValIso {V : Type*} {G : SimpleGraph V} {U : Finset V}
    (c : (G.induce (U : Set V)).ConnectedComponent) (S : Finset V)
    (hS : (S : Set V) = Subtype.val '' c.supp) :
    c.toSimpleGraph ≃g G.induce (S : Set V) where
  toFun x := ⟨x.1.1, by
    rw [hS]
    exact ⟨x.1, x.2, rfl⟩⟩
  invFun y := ⟨⟨y.1, by
    have hy : y.1 ∈ Subtype.val '' c.supp := hS ▸ Finset.mem_coe.mpr y.2
    obtain ⟨u, _, hu⟩ := hy
    exact hu ▸ u.2⟩, by
    have hy : y.1 ∈ Subtype.val '' c.supp := hS ▸ Finset.mem_coe.mpr y.2
    obtain ⟨u, hu_mem, hu_eq⟩ := hy
    have hu_sub : (⟨y.1, by rw [← hu_eq]; exact u.2⟩ : (U : Set V)) = u := Subtype.ext hu_eq.symm
    rw [hu_sub]
    exact hu_mem⟩
  left_inv x := Subtype.ext (Subtype.ext rfl)
  right_inv y := Subtype.ext rfl
  map_rel_iff' := Iff.rfl

/-- If `G` is a `(d, μ)`-spectral expander with `0 < d`, then for any nonempty `U : Finset V`, the
induced subgraph `G[U]` has a connected component of size at least `|U| - 2 * μ * |V| / d`. -/
theorem IsSpectralExpander.exists_connectedComponent_induce_card_ge {V : Type*} [Fintype V]
    {G : SimpleGraph V} {d : ℕ} {μ : ℝ} (hG : G.IsSpectralExpander d μ) (hd : 0 < d)
    {U : Finset V} (hU : U.Nonempty) :
    ∃ c : (G.induce (U : Set V)).ConnectedComponent,
      (#U : ℝ) - 2 * μ * Fintype.card V / d ≤ (c.supp.ncard : ℝ) := by
  classical
  let GU := G.induce (U : Set V)
  have : Nonempty (U : Set V) := hU.to_subtype
  have : Nonempty GU.ConnectedComponent := SimpleGraph.nonempty_connectedComponent_iff.mpr this
  obtain ⟨c₀, -, hc₀_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset GU.ConnectedComponent)
      (fun c ↦ c.supp.ncard) Finset.univ_nonempty
  let b : ℕ := c₀.supp.ncard
  let W : GU.ConnectedComponent → Finset V :=
    fun c ↦ (Subtype.val '' c.supp).toFinset
  have hW_coe : ∀ c : GU.ConnectedComponent, (W c : Set V) = Subtype.val '' c.supp :=
    fun c ↦ by simp [W]
  have hW_card : ∀ c : GU.ConnectedComponent, #(W c) = c.supp.ncard := fun c ↦ by
    rw [← Set.ncard_coe_finset (W c), hW_coe c,
      Set.ncard_image_of_injective _ Subtype.val_injective]
  have hW_le : ∀ c : GU.ConnectedComponent, (#(W c) : ℝ) ≤ (b : ℝ) := fun c ↦ by
    rw [hW_card]
    exact Nat.cast_le.mpr (hc₀_max c (Finset.mem_univ c))
  have hW_sum : ∑ c : GU.ConnectedComponent, (#(W c) : ℝ) = (#U : ℝ) := by
    have hnat : ∑ c : GU.ConnectedComponent, c.supp.ncard = #U := by
      simpa [Nat.card_eq_fintype_card, Fintype.card_coe] using GU.sum_connectedComponent_ncard_supp
    simp_rw [hW_card]
    exact_mod_cast hnat
  have hE_eq : (#(GU.edgeFinset) : ℝ) =
      ∑ c : GU.ConnectedComponent, (#(G.induce (W c : Set V)).edgeFinset : ℝ) := by
    have hnat_sum : ∑ c : GU.ConnectedComponent, c.toSimpleGraph.edgeSet.ncard = GU.edgeSet.ncard :=
      GU.sum_connectedComponent_ncard_edgeSet
    have hGU_card : #GU.edgeFinset = GU.edgeSet.ncard := by
      rw [← Set.ncard_coe_finset GU.edgeFinset, coe_edgeFinset]
    have hterm : ∀ c : GU.ConnectedComponent,
        c.toSimpleGraph.edgeSet.ncard = #(G.induce (W c : Set V)).edgeFinset := fun c ↦ by
      rw [← Set.ncard_coe_finset (G.induce (W c : Set V)).edgeFinset, coe_edgeFinset]
      have hcard_iso := (componentValIso c (W c) (hW_coe c)).card_edgeFinset_eq
      rwa [← Set.ncard_coe_finset c.toSimpleGraph.edgeFinset, coe_edgeFinset,
        ← Set.ncard_coe_finset (G.induce (W c : Set V)).edgeFinset, coe_edgeFinset] at hcard_iso
    have hnat : #GU.edgeFinset =
        ∑ c : GU.ConnectedComponent, #(G.induce (W c : Set V)).edgeFinset := by
      rw [hGU_card, ← hnat_sum]
      exact Finset.sum_congr rfl fun c _ ↦ hterm c
    exact_mod_cast hnat
  have hlo := card_edgeFinset_induce_lower_of_isSpectralExpander hG U
  have hup : (2 : ℝ) * #(GU.edgeFinset) ≤
      ((d : ℝ) / Fintype.card V * (b : ℝ) + μ) * (#U : ℝ) := by
    rw [hE_eq, Finset.mul_sum]
    calc ∑ c : GU.ConnectedComponent, (2 : ℝ) * #(G.induce (W c : Set V)).edgeFinset
        ≤ ∑ c : GU.ConnectedComponent,
            ((d : ℝ) / Fintype.card V * (#(W c) : ℝ) ^ 2 + μ * (#(W c) : ℝ)) :=
          Finset.sum_le_sum fun c _ ↦ card_edgeFinset_induce_upper_of_isSpectralExpander hG (W c)
      _ ≤ ∑ c : GU.ConnectedComponent,
            ((d : ℝ) / Fintype.card V * (b : ℝ) + μ) * (#(W c) : ℝ) := by
          refine Finset.sum_le_sum fun c _ ↦ ?_
          have hsq : (d : ℝ) / Fintype.card V * (#(W c) : ℝ) ^ 2 ≤
              (d : ℝ) / Fintype.card V * (b : ℝ) * (#(W c) : ℝ) := by
            have hcoeff : 0 ≤ (d : ℝ) / Fintype.card V * (#(W c) : ℝ) := by positivity
            calc (d : ℝ) / Fintype.card V * (#(W c) : ℝ) ^ 2
                = (d : ℝ) / Fintype.card V * (#(W c) : ℝ) * (#(W c) : ℝ) := by ring
              _ ≤ (d : ℝ) / Fintype.card V * (#(W c) : ℝ) * (b : ℝ) :=
                  mul_le_mul_of_nonneg_left (hW_le c) hcoeff
              _ = (d : ℝ) / Fintype.card V * (b : ℝ) * (#(W c) : ℝ) := by ring
          linarith
      _ = ((d : ℝ) / Fintype.card V * (b : ℝ) + μ) * ∑ c : GU.ConnectedComponent, (#(W c) : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ = ((d : ℝ) / Fintype.card V * (b : ℝ) + μ) * (#U : ℝ) := by rw [hW_sum]
  have hU_pos : (0 : ℝ) < #U := Nat.cast_pos.mpr hU.card_pos
  have hmul : ((d : ℝ) / Fintype.card V * (#U : ℝ) - μ) * (#U : ℝ) ≤
      ((d : ℝ) / Fintype.card V * (b : ℝ) + μ) * (#U : ℝ) := by
    have hlhs : ((d : ℝ) / Fintype.card V * (#U : ℝ) - μ) * (#U : ℝ) =
        (d : ℝ) / Fintype.card V * (#U : ℝ) ^ 2 - μ * (#U : ℝ) := by ring
    exact hlhs.symm ▸ hlo.trans hup
  have hdiv := le_of_mul_le_mul_right hmul hU_pos
  have : Nonempty V := hG.nonempty
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hstep : (d : ℝ) / Fintype.card V * ((#U : ℝ) - 2 * μ * Fintype.card V / d) ≤
      (d : ℝ) / Fintype.card V * (b : ℝ) := by
    have hid : (d : ℝ) / Fintype.card V * ((#U : ℝ) - 2 * μ * Fintype.card V / d) =
        (d : ℝ) / Fintype.card V * (#U : ℝ) - 2 * μ := by
      field_simp [hn_pos.ne', hd_pos.ne']
    rw [hid]
    linarith
  exact ⟨c₀, le_of_mul_le_mul_left hstep (div_pos hd_pos hn_pos)⟩

/-- Subset version of `exists_connectedComponent_induce_card_ge`: if `G` is a `(d, μ)`-spectral
expander with `0 < d` and `2 * μ * |V| / d < |U|`, then `U` contains a subset `S` of size at least
`|U| - 2 * μ * |V| / d` inducing a connected subgraph `G[S]`. -/
theorem IsSpectralExpander.exists_subset_connected_card_ge {V : Type*} [Fintype V]
    {G : SimpleGraph V} {d : ℕ} {μ : ℝ} (hG : G.IsSpectralExpander d μ) (hd : 0 < d)
    {U : Finset V} (hU : 2 * μ * Fintype.card V / d < (#U : ℝ)) :
    ∃ S ⊆ U, (G.induce (S : Set V)).Connected ∧
      (#U : ℝ) - 2 * μ * Fintype.card V / d ≤ (#S : ℝ) := by
  classical
  have hU_nonempty : U.Nonempty := by
    have hnonneg : 0 ≤ 2 * μ * Fintype.card V / d :=
      div_nonneg (mul_nonneg (mul_nonneg zero_le_two hG.nonneg) (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)
    exact Finset.card_pos.mp (Nat.cast_pos.mp (hnonneg.trans_lt hU))
  obtain ⟨c₀, hc₀⟩ := hG.exists_connectedComponent_induce_card_ge hd hU_nonempty
  let S : Finset V := (Subtype.val '' c₀.supp).toFinset
  have hS_coe : (S : Set V) = Subtype.val '' c₀.supp := by simp [S]
  have hSU : S ⊆ U := fun v hv ↦ by
    have hv' : v ∈ (S : Set V) := hv
    rw [hS_coe] at hv'
    obtain ⟨u, _, rfl⟩ := hv'
    exact u.2
  have hS_card : #S = c₀.supp.ncard := by
    rw [← Set.ncard_coe_finset S, hS_coe, Set.ncard_image_of_injective _ Subtype.val_injective]
  have hS_conn : (G.induce (S : Set V)).Connected :=
    connected_of_iso (componentValIso c₀ S hS_coe) c₀.connected_toSimpleGraph
  exact ⟨S, hSU, hS_conn, hS_card ▸ hc₀⟩

/-- **Expander star-neighborhood lemma**: if `G` is a `(d, μ)`-spectral expander with `0 < d`, and
`U₀` and `U i` (`i : ι`) satisfy `|ι| * μ * |V| / d < |U₀|` and `μ * |V| / d ≤ |U i|` for all
`i`, then some vertex `x ∈ U₀` has a neighbor in `U i` for every `i : ι`. -/
theorem IsSpectralExpander.exists_mem_adj_all {V ι : Type*} [Fintype V] [Fintype ι]
    {G : SimpleGraph V} {d : ℕ} {μ : ℝ} (hG : G.IsSpectralExpander d μ) (hd : 0 < d)
    (U₀ : Finset V) (U : ι → Finset V)
    (hU₀ : (Fintype.card ι : ℝ) * μ * Fintype.card V / d < (#U₀ : ℝ))
    (hU : ∀ i : ι, μ * Fintype.card V / d ≤ (#(U i) : ℝ)) :
    ∃ x ∈ U₀, ∀ i : ι, ∃ y ∈ U i, G.Adj x y := by
  classical
  have : Nonempty V := hG.nonempty
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hμ_pos : 0 < μ := hG.mu_pos hd
  let b : ℝ := μ * Fintype.card V / d
  have hb_pos : 0 < b := div_pos (mul_pos hμ_pos hn_pos) hd_pos
  let N : ι → Finset V := fun i ↦ U₀.filter fun x ↦ ¬ ∃ y ∈ U i, G.Adj x y
  have hN_le : ∀ i : ι, (#(N i) : ℝ) ≤ b := fun i ↦ by
    by_cases hNi : #(N i) = 0
    · simp [hNi, hb_pos.le]
    · have hNi_pos : (0 : ℝ) < #(N i) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hNi)
      have hUi_pos : (0 : ℝ) < #(U i) := hb_pos.trans_le (hU i)
      have hinter_empty : Rel.interedges G.Adj (N i) (U i) = ∅ := by
        ext ⟨x, y⟩
        simp only [Rel.mem_interedges_iff, Finset.mem_filter, Finset.notMem_empty, iff_false, N]
        rintro ⟨⟨_, hno⟩, hy, hadj⟩
        exact hno ⟨y, hy, hadj⟩
      have hmix := hG.abs_card_interedges_sub_div_le (N i) (U i)
      rw [hinter_empty, Finset.card_empty, Nat.cast_zero, zero_sub, abs_neg] at hmix
      have hpos_prod : 0 ≤ (d : ℝ) / Fintype.card V * (#(N i) : ℝ) * (#(U i) : ℝ) := by positivity
      rw [abs_of_nonneg hpos_prod] at hmix
      have hroot_pos : 0 < Real.sqrt ((#(N i) : ℝ) * (#(U i) : ℝ)) :=
        Real.sqrt_pos.mpr (mul_pos hNi_pos hUi_pos)
      have hsq_id : (d : ℝ) / Fintype.card V * (#(N i) : ℝ) * (#(U i) : ℝ) =
          ((d : ℝ) / Fintype.card V * Real.sqrt ((#(N i) : ℝ) * (#(U i) : ℝ))) *
            Real.sqrt ((#(N i) : ℝ) * (#(U i) : ℝ)) := by
        rw [mul_assoc _ (Real.sqrt _) (Real.sqrt _),
          Real.mul_self_sqrt (mul_pos hNi_pos hUi_pos).le, mul_assoc]
      rw [hsq_id] at hmix
      have hdiv_root : (d : ℝ) / Fintype.card V * Real.sqrt ((#(N i) : ℝ) * (#(U i) : ℝ)) ≤ μ :=
        le_of_mul_le_mul_right hmix hroot_pos
      have hroot_b : Real.sqrt ((#(N i) : ℝ) * b) ≤ Real.sqrt ((#(N i) : ℝ) * (#(U i) : ℝ)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hU i) hNi_pos.le)
      have hstep : (d : ℝ) / Fintype.card V * Real.sqrt ((#(N i) : ℝ) * b) ≤ μ :=
        (mul_le_mul_of_nonneg_left hroot_b (div_nonneg hd_pos.le hn_pos.le)).trans hdiv_root
      have hsq_step := pow_le_pow_left₀ (by positivity) hstep 2
      rw [mul_pow, Real.sq_sqrt (mul_pos hNi_pos hb_pos).le] at hsq_step
      have hcancel : ((d : ℝ) / Fintype.card V) ^ 2 * ((#(N i) : ℝ) * b) =
          (d : ℝ) / Fintype.card V * μ * (#(N i) : ℝ) := by
        dsimp only [b]
        field_simp [hn_pos.ne', hd_pos.ne']
      rw [hcancel] at hsq_step
      have hdiv_mu : (d : ℝ) / Fintype.card V * (#(N i) : ℝ) ≤ μ :=
        le_of_mul_le_mul_right (by linarith) hμ_pos
      rw [le_div_iff₀ hd_pos]
      calc (#(N i) : ℝ) * d
          = ((d : ℝ) / Fintype.card V * (#(N i) : ℝ)) * Fintype.card V := by
            field_simp [hn_pos.ne']
        _ ≤ μ * Fintype.card V := mul_le_mul_of_nonneg_right hdiv_mu hn_pos.le
  let Bad : Finset V := Finset.univ.biUnion N
  have hBad_sub : Bad ⊆ U₀ := Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _
  have hBad_card : (#Bad : ℝ) < (#U₀ : ℝ) := by
    have h1 : (#Bad : ℝ) ≤ ∑ i : ι, (#(N i) : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have h2 : ∑ i : ι, (#(N i) : ℝ) ≤ ∑ _i : ι, b := Finset.sum_le_sum fun i _ ↦ hN_le i
    have h3 : ∑ _i : ι, b = (Fintype.card ι : ℝ) * b := by simp
    have h4 : (Fintype.card ι : ℝ) * b = (Fintype.card ι : ℝ) * μ * Fintype.card V / d := by
      dsimp only [b]; ring
    linarith [h1.trans (h2.trans_eq (h3.trans h4))]
  have hnot_sub : ¬ U₀ ⊆ Bad := fun hsub ↦
    not_lt_of_ge (Nat.cast_le.mpr (Finset.card_le_card hsub) : (#U₀ : ℝ) ≤ #Bad) hBad_card
  obtain ⟨x, hxU₀, hxBad⟩ := Finset.not_subset.mp hnot_sub
  refine ⟨x, hxU₀, fun i ↦ ?_⟩
  by_contra hnone
  exact hxBad (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hxU₀, hnone⟩⟩)

end ComponentAndStar

/-! ### 5. Concrete `[Nontrivial]` Positive and Sharpness Witnesses -/

section Witnesses

private lemma adjEigenvalues_top_fin_three_eq {i : Fin (Fintype.card (Fin 3))}
    (hi : 0 < (i : ℕ)) :
    (⊤ : SimpleGraph (Fin 3)).adjEigenvalues i = -1 := by
  let G : SimpleGraph (Fin 3) := ⊤
  have heig_mem : ∀ j : Fin (Fintype.card (Fin 3)),
      G.adjEigenvalues j = 2 ∨ G.adjEigenvalues j = -1 := fun j ↦ by
    have heval := G.eval_signedAdjCharpoly_adjEigenvalues j
    have hmap := congrArg (Polynomial.map (Int.castRingHom ℝ))
      signedAdjCharpoly_completeGraph_fin_three
    rw [signedAdjCharpoly_map] at hmap
    have hpoly : (G.signedAdjCharpoly ℝ).eval (G.adjEigenvalues j) =
        -(G.adjEigenvalues j) ^ 3 + 3 * (G.adjEigenvalues j) + 2 := by
      rw [hmap]
      simp [G]
    rw [hpoly] at heval
    have hfac : (G.adjEigenvalues j - 2) * (G.adjEigenvalues j + 1) ^ 2 = 0 := by
      linear_combination -heval
    rcases mul_eq_zero.mp hfac with h2 | h1
    · exact Or.inl (sub_eq_zero.mp h2)
    · exact Or.inr (eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp h1))
  have h0 : G.adjEigenvalues 0 = 2 := by
    have hrad := G.adjSpectralRadius_eq_adjEigenvalues_zero
    rw [adjSpectralRadius_top] at hrad
    have hcard : (Fintype.card (Fin 3) : ℝ) - 1 = 2 := by norm_num
    rw [hcard] at hrad
    exact hrad.symm
  have hsum : G.adjEigenvalues 0 + G.adjEigenvalues 1 + G.adjEigenvalues 2 = 0 := by
    let c := finCongr (Fintype.card_fin 3)
    have hs := G.sum_adjEigenvalues_eq_zero
    rw [Fintype.sum_equiv c _ (fun k : Fin 3 ↦ G.adjEigenvalues (c.symm k))
      (fun x ↦ by simp [c]), Fin.sum_univ_three] at hs
    have hc0 : c.symm 0 = 0 := Fin.ext rfl
    have hc1 : c.symm 1 = 1 := Fin.ext rfl
    have hc2 : c.symm 2 = 2 := Fin.ext rfl
    rwa [hc0, hc1, hc2] at hs
  rcases heig_mem 1 with h1 | h1 <;> rcases heig_mem 2 with h2 | h2
  · linarith
  · linarith
  · linarith
  · fin_cases i
    · simp at hi
    · exact h1
    · exact h2

/-- Exact spectral-expansion threshold for the complete graph `K₃` on `Fin 3`:
`(⊤ : SimpleGraph (Fin 3)).IsSpectralExpander 2 μ ↔ 1 ≤ μ`. -/
theorem isSpectralExpander_top_fin_three_iff {μ : ℝ} :
    (⊤ : SimpleGraph (Fin 3)).IsSpectralExpander 2 μ ↔ 1 ≤ μ := by
  rw [isSpectralExpander_iff]
  constructor
  · rintro ⟨_, _, _, heig⟩
    have h1 := heig 1 (by decide)
    rw [adjEigenvalues_top_fin_three_eq (i := 1) (by decide)] at h1
    norm_num at h1
    exact h1
  · intro hμ
    refine ⟨by linarith, IsRegularOfDegree.top, connected_top, fun i hi ↦ ?_⟩
    rw [adjEigenvalues_top_fin_three_eq hi]
    norm_num
    exact hμ

/-- Non-vacuity positive witness: `K₃` is a `(2, 1)`-spectral expander. -/
theorem isSpectralExpander_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).IsSpectralExpander 2 1 :=
  isSpectralExpander_top_fin_three_iff.mpr le_rfl

/-- Sharpness negative witness: `K₃` is not a `(2, 1 / 2)`-spectral expander. -/
theorem not_isSpectralExpander_top_fin_three :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsSpectralExpander 2 (1 / 2) := fun h ↦ by
  have h1 := isSpectralExpander_top_fin_three_iff.mp h
  norm_num at h1

end Witnesses

end SimpleGraph
