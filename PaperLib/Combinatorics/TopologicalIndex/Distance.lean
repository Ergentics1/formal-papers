module

public import PaperLib.Combinatorics.SimpleGraph.WienerIndex
public import PaperLib.Combinatorics.TopologicalIndex.Degree

import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Distance-Based Topological Indices on Finite Simple Graphs

Theory (under standard Lean axioms) of distance-based and mixed degree-distance topological
indices on finite simple graphs `G : SimpleGraph V`:

1. `SimpleGraph.hyperWienerIndex` ($WW(G) = \frac{1}{4}\sum_{u,v} (d(u,v) + d(u,v)^2)$):
   `Sym2` sum, $\frac{1}{2}W(G) + \frac{1}{4}\sum D(G)_{uv}^2$, `⊥`/`⊤`/subsingleton/`Iso`,
   and $\mathrm{ediam} \le 2$ formula.
2. `SimpleGraph.hararyIndex` ($H(G) = \frac{1}{2}\sum_{u,v} d(u,v)^{-1}$): `Sym2` and
   `distanceMatrix` forms, `⊥`/`⊤`/subsingleton/`Iso`, and $\mathrm{ediam} \le 2$ formula.
3. `SimpleGraph.degreeDistanceIndex` ($DD(G) = \frac{1}{2}\sum_{u,v} (d_u + d_v) d(u,v)$):
   `Sym2` and transmission identities, `⊥`/`⊤`/subsingleton/`Iso`, and $\mathrm{ediam} \le 2$.
4. `SimpleGraph.gutmanIndex` ($\mathrm{Gut}(G) = \frac{1}{2}\sum_{u,v} d_u d_v d(u,v)$): `Sym2`
   form, `⊥`/`⊤`/subsingleton/`Iso`, and $\mathrm{ediam} \le 2$ formula.
5. `SimpleGraph.harmonicIndex` ($Hm(G) = \sum_{uv \in E(G)} \frac{2}{d_u + d_v}$) via
   `SimpleGraph.edgeDegreeSum`.
6. `SimpleGraph.balabanIndex` ($J(G) = \frac{m}{m-n+2}\sum_{uv \in E(G)}
   (\mathrm{Tr}_G(u)\mathrm{Tr}_G(v))^{-1/2}$): `-1/2` rpow, connected nonnegativity, `⊥`/`⊤`.
7. `SimpleGraph.closerVertexCount`, `SimpleGraph.mostarIndex` ($Mo(G)$): finite-distance
   reduction, real `symEdgeWeightSum` bridge, and $\mathrm{ediam} \le 2$ Albertson identity.
8. Concrete `[Nontrivial]` witnesses on `Fin 3` (`⊤`, `⊥`, `pathGraph 3`).
-/

public section

open scoped Finset

namespace SimpleGraph

variable {V W : Type*}

/-! ### 0. Shared Unordered-Pair, Edge-Sum, and Diameter-≤-2 Helpers -/

private lemma edgeFinset_eq_empty_of_subsingleton [Subsingleton V] (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj] : G.edgeFinset = ∅ := by
  ext e; induction e using Sym2.ind with | _ u v => simp [Subsingleton.elim u v]

private lemma cast_choose_two (n : ℕ) :
    ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) / 2 := by
  rw [Nat.choose_two_right]
  obtain ⟨k, hk⟩ := even_iff_two_dvd.mp (Nat.even_mul_pred_self n)
  have hk' : (n : ℝ) * ((n - 1 : ℕ) : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hk
  rw [hk, Nat.mul_div_right _ (by decide)]; linarith

private lemma ediam_top_le_two (V : Type*) : (⊤ : SimpleGraph V).ediam ≤ 2 := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · rw [ediam_eq_zero_of_subsingleton]; exact bot_le
  · rw [ediam_top]; decide

private lemma half_double_sum_eq_sum_sym2_filter [Fintype V] [DecidableEq V] (f : V → V → ℝ)
    (hf : ∀ u v, f u v = f v u) :
    (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, (if u = v then 0 else f u v) =
      ∑ e ∈ (Finset.univ : Finset (Sym2 V)).filter (fun e ↦ ¬ e.IsDiag),
        Sym2.lift ⟨f, hf⟩ e := by
  let g : Sym2 V → ℝ := Sym2.lift ⟨f, hf⟩
  have h2 : 2 * ∑ e ∈ (Finset.univ : Finset (Sym2 V)).filter (fun e ↦ ¬ e.IsDiag), g e =
      ∑ u : V, ∑ v : V, (if u = v then 0 else f u v) := by
    have hdiag :
        ∑ p ∈ (Finset.univ : Finset V).diag, (if p.1 = p.2 then (0 : ℝ) else f p.1 p.2) = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by simp [(Finset.mem_diag.mp hp).2]
    have hoff : ∑ p ∈ (Finset.univ : Finset V).offDiag, (if p.1 = p.2 then 0 else f p.1 p.2) =
        ∑ p ∈ (Finset.univ : Finset V).offDiag, f p.1 p.2 :=
      Finset.sum_congr rfl fun p hp ↦
        ite_eq_right_iff.mpr fun h ↦ False.elim ((Finset.mem_offDiag.mp hp).2.2 h)
    have hmaps : ∀ p ∈ (Finset.univ : Finset V).offDiag,
        s(p.1, p.2) ∈ (Finset.univ : Finset (Sym2 V)).filter (fun e ↦ ¬ e.IsDiag) := fun p hp ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.not_isDiag_mk_of_mem_offDiag hp⟩
    rw [Finset.mul_sum, ← Fintype.sum_prod_type', ← Finset.univ_product_univ,
      ← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag _),
      hdiag, zero_add, hoff, ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ a b =>
      have hne : a ≠ b := Sym2.mk_isDiag_iff.not.mp (Finset.mem_filter.mp he).2
      have hfib : (Finset.univ : Finset V).offDiag.filter (fun p ↦ s(p.1, p.2) = s(a, b)) =
          {(a, b), (b, a)} := by
        ext ⟨u, v⟩
        simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
        exact ⟨And.right, fun h ↦
          ⟨by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hne, hne.symm], h⟩⟩
      rw [hfib, Finset.sum_pair (by simp [hne])]; simp [g, two_mul, hf a b]
  rw [← h2]; ring

private lemma sum_double_ite_diag [Fintype V] [DecidableEq V] (f : V → V → ℝ)
    (h0 : ∀ v, f v v = 0) :
    ∑ u : V, ∑ v : V, f u v = ∑ u : V, ∑ v : V, (if u = v then 0 else f u v) :=
  Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
    by_cases h : u = v <;> simp [h, h0]

private lemma half_double_sum_eq_sum_sym2 [Fintype V] (f : V → V → ℝ)
    (hf : ∀ u v, f u v = f v u) (hdiag : ∀ v, f v v = 0) :
    (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, f u v = ∑ e : Sym2 V, Sym2.lift ⟨f, hf⟩ e := by
  classical
  have hfilt : ∑ e : Sym2 V, Sym2.lift ⟨f, hf⟩ e =
      ∑ e ∈ (Finset.univ : Finset (Sym2 V)).filter (fun e ↦ ¬ e.IsDiag), Sym2.lift ⟨f, hf⟩ e :=
    (Finset.sum_filter_of_ne (s := Finset.univ) (p := fun e : Sym2 V ↦ ¬ e.IsDiag)
      fun e _ hne h ↦ by
        induction e using Sym2.ind with
        | _ u v => obtain rfl := Sym2.mk_isDiag_iff.mp h; exact hne (hdiag u)).symm
  rw [hfilt, sum_double_ite_diag f hdiag]; exact half_double_sum_eq_sum_sym2_filter f hf

private lemma sum_ite_adj_eq_twice_edgeWeightSum [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → V → ℝ) (hw : ∀ u v, w u v = w v u) :
    (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, (if G.Adj u v then w u v else 0) =
      G.symEdgeWeightSum w hw := by
  classical
  let f : Sym2 V → ℝ := Sym2.lift ⟨w, hw⟩
  have hdouble : ∑ u : V, ∑ v : V, (if G.Adj u v then w u v else 0) = ∑ d : G.Dart, f d.edge := by
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
    exact Finset.sum_bij (fun p hp ↦ (⟨p, (Finset.mem_filter.mp hp).2⟩ : G.Dart))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Dart.toProd h)
      (fun d _ ↦ ⟨d.toProd, Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.adj⟩, rfl⟩)
      fun _ _ ↦ rfl
  have hfiber : ∑ d : G.Dart, f d.edge = 2 * ∑ e ∈ G.edgeFinset, f e := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Dart.edge) (t := G.edgeFinset)
        (fun d _ ↦ G.mem_edgeFinset.mpr d.edge_mem), Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [Finset.sum_congr rfl (fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2]), Finset.sum_const,
      G.dart_edge_fiber_card e (G.mem_edgeFinset.mp he), nsmul_eq_mul, Nat.cast_ofNat]
  rw [hdouble, hfiber, edgeWeightSum_def]; ring

private lemma iso_edgeWeightSum_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H)
    {wG : V → V → ℝ} (hwG : ∀ u v, wG u v = wG v u)
    {wH : W → W → ℝ} (hwH : ∀ u v, wH u v = wH v u)
    (he : ∀ u v, G.Adj u v → wG u v = wH (e u) (e v)) :
    G.symEdgeWeightSum wG hwG = H.symEdgeWeightSum wH hwH := by
  rw [edgeWeightSum_def, edgeWeightSum_def]
  refine Finset.sum_bij (fun a _ ↦ Sym2.map e a)
    (fun a ha ↦ H.mem_edgeFinset.mpr <| by
      induction a using Sym2.ind with | _ u v => exact e.map_adj_iff.mpr (G.mem_edgeFinset.mp ha))
    (fun _ _ _ _ h ↦ (Sym2.map.injective e.injective) h)
    (fun b hb ↦ ⟨Sym2.map e.symm b, G.mem_edgeFinset.mpr <| by
      induction b using Sym2.ind with
      | _ u v => exact e.symm.map_adj_iff.mpr (H.mem_edgeFinset.mp hb), by
      induction b using Sym2.ind with | _ u v => simp⟩)
    fun a ha ↦ by
      induction a using Sym2.ind with | _ u v => exact he u v (G.mem_edgeFinset.mp ha)

private lemma iso_card_edgeFinset_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    #G.edgeFinset = #H.edgeFinset := by
  have h := iso_edgeWeightSum_eq e (wG := fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl)
    (wH := fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  rw [edgeWeightSum_const, edgeWeightSum_const] at h
  exact_mod_cast (by simpa using h : (#G.edgeFinset : ℝ) = (#H.edgeFinset : ℝ))

private lemma dist_of_ediam_le_two {G : SimpleGraph V} (h : G.ediam ≤ 2) (u v : V)
    [Decidable (u = v)] [Decidable (G.Adj u v)] :
    G.dist u v = if u = v then 0 else if G.Adj u v then 1 else 2 := by
  split_ifs with huv hadj
  · subst huv; simp
  · exact dist_eq_one_iff_adj.mpr hadj
  · have hed : G.edist u v ≤ 2 := G.edist_le_ediam.trans h
    have hlt := (reachable_of_edist_ne_top (ne_top_of_le_ne_top (by decide)
      hed)).one_lt_dist_of_ne_of_not_adj huv hadj
    have hle : G.dist u v ≤ 2 := by exact_mod_cast ((G.natCast_dist_le_edist).trans hed)
    omega

private lemma sum_offDiag_const [Fintype V] [DecidableEq V] (c : ℝ) :
    ∑ u : V, ∑ v : V, (if u = v then (0 : ℝ) else c) =
      ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) * c := by
  have hrow : ∀ u : V, ∑ v : V, (if u = v then (0 : ℝ) else c) =
      ((Fintype.card V - 1 : ℕ) : ℝ) * c := fun u ↦ by
    simp only [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
      show (Finset.univ.filter fun v : V ↦ ¬ u = v) = Finset.univ.erase u from by
        ext v; simp [ne_comm],
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
  rw [Finset.sum_congr rfl fun u _ ↦ hrow u, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Nat.cast_mul]; ring

private lemma sum_dist_fn_of_ediam_le_two {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (h : G.ediam ≤ 2) (f : ℕ → ℝ) (hf0 : f 0 = 0) :
    ∑ u : V, ∑ v : V, f (G.dist u v) =
      ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) * f 2 +
        2 * (#G.edgeFinset : ℝ) * (f 1 - f 2) := by
  classical
  have hsplit : ∑ u : V, ∑ v : V, f (G.dist u v) =
      (∑ u : V, ∑ v : V, (if u = v then (0 : ℝ) else f 2)) +
        ∑ u : V, ∑ v : V, (if G.Adj u v then f 1 - f 2 else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    rw [dist_of_ediam_le_two h u v]
    by_cases huv : u = v
    · subst huv; simp [hf0]
    · by_cases hadj : G.Adj u v <;> simp [huv, hadj]
  have hadj := G.sum_ite_adj_eq_twice_edgeWeightSum (fun _ _ ↦ f 1 - f 2) (fun _ _ ↦ rfl)
  rw [G.edgeWeightSum_const] at hadj; rw [hsplit, sum_offDiag_const]; linarith

/-! ### 1. Hyper-Wiener Index -/

/-- The **hyper-Wiener index** $WW(G) = \frac{1}{4}\sum_{u, v \in V} (d_G(u, v) + d_G(u, v)^2)$
of a finite simple graph `G` (disconnected pairs contribute `0` via `SimpleGraph.dist`). -/
noncomputable def hyperWienerIndex (G : SimpleGraph V) [Fintype V] : ℝ :=
  (1 / 4 : ℝ) * ∑ u : V, ∑ v : V, ((G.dist u v : ℝ) + (G.dist u v : ℝ) ^ 2)

/-- Definitional unfolding of `SimpleGraph.hyperWienerIndex`. -/
theorem hyperWienerIndex_def (G : SimpleGraph V) [Fintype V] :
    G.hyperWienerIndex =
      (1 / 4 : ℝ) * ∑ u : V, ∑ v : V, ((G.dist u v : ℝ) + (G.dist u v : ℝ) ^ 2) := by rfl

/-- Unordered-pair `Sym2` representation of `SimpleGraph.hyperWienerIndex`. -/
theorem hyperWienerIndex_eq_sum_sym2 (G : SimpleGraph V) [Fintype V] [DecidableEq V] :
    G.hyperWienerIndex =
      (1 / 2 : ℝ) * ∑ e ∈ (Finset.univ : Finset (Sym2 V)).filter (fun e ↦ ¬ e.IsDiag),
        Sym2.lift ⟨fun u v ↦ (G.dist u v : ℝ) + (G.dist u v : ℝ) ^ 2,
          fun u v ↦ by dsimp only; rw [G.dist_comm]⟩ e := by
  have hsym := half_double_sum_eq_sum_sym2_filter
    (fun u v ↦ (G.dist u v : ℝ) + (G.dist u v : ℝ) ^ 2) (fun u v ↦ by rw [G.dist_comm])
  rw [hyperWienerIndex_def, sum_double_ite_diag _ (by simp), ← hsym]; ring

/-- Decomposition $WW(G) = \frac{1}{2}W(G) + \frac{1}{4}\sum_{u, v} D(G)_{u, v}^2$. -/
theorem hyperWienerIndex_eq_half_wienerIndex_add_quarter_sum_sq (G : SimpleGraph V) [Fintype V] :
    G.hyperWienerIndex =
      (G.wienerIndex : ℝ) / 2 + (∑ u : V, ∑ v : V, G.distanceMatrix ℝ u v ^ 2) / 4 := by
  have h2 : (2 * G.wienerIndex : ℝ) = ∑ u : V, ∑ v : V, (G.dist u v : ℝ) := by
    exact_mod_cast
      G.two_mul_wienerIndex.trans (Finset.sum_congr rfl fun u _ ↦ G.transmission_def u)
  rw [hyperWienerIndex_def]; simp_rw [Finset.sum_add_distrib, distanceMatrix_apply]; linarith

/-- The edgeless simple graph `⊥` has hyper-Wiener index `0`. -/
@[simp, grind =]
theorem hyperWienerIndex_bot [Fintype V] : (⊥ : SimpleGraph V).hyperWienerIndex = 0 := by
  simp [hyperWienerIndex_def]

/-- The hyper-Wiener index of any finite simple graph is nonnegative. -/
theorem hyperWienerIndex_nonneg (G : SimpleGraph V) [Fintype V] : 0 ≤ G.hyperWienerIndex := by
  rw [hyperWienerIndex_def]; positivity

/-- Any finite simple graph on a subsingleton vertex type has hyper-Wiener index `0`. -/
theorem hyperWienerIndex_eq_zero_of_subsingleton [Subsingleton V] (G : SimpleGraph V)
    [Fintype V] : G.hyperWienerIndex = 0 := by
  rw [hyperWienerIndex_def, Finset.sum_eq_zero, mul_zero]
  exact fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ by rw [Subsingleton.elim u v, dist_self]; simp

/-- Graph isomorphisms preserve `SimpleGraph.hyperWienerIndex`. -/
theorem Iso.hyperWienerIndex_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.hyperWienerIndex = H.hyperWienerIndex := by
  rw [hyperWienerIndex_def, hyperWienerIndex_def]; congr 1
  exact Fintype.sum_equiv e.toEquiv _ _ fun u ↦
    Fintype.sum_equiv e.toEquiv _ _ fun v ↦ by simp [e.dist_eq]

/-- Closed form for `SimpleGraph.hyperWienerIndex` when `G.ediam ≤ 2`. -/
theorem hyperWienerIndex_eq_of_ediam_le_two {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (h : G.ediam ≤ 2) :
    G.hyperWienerIndex =
      3 * ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) / 2 - 2 * (#G.edgeFinset : ℝ) := by
  rw [hyperWienerIndex_def,
    sum_dist_fn_of_ediam_le_two h (fun d ↦ (d : ℝ) + (d : ℝ) ^ 2) (by simp)]
  norm_num; ring

/-- The complete graph `⊤` on `V` has hyper-Wiener index `|V| * (|V| - 1) / 2`. -/
theorem hyperWienerIndex_top [Fintype V] :
    (⊤ : SimpleGraph V).hyperWienerIndex =
      ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) / 2 := by
  classical
  rw [hyperWienerIndex_eq_of_ediam_le_two (ediam_top_le_two V),
    card_edgeFinset_top_eq_card_choose_two, cast_choose_two, Nat.cast_mul]; ring

/-! ### 2. Harary Index -/

/-- The **Harary index** $H(G) = \frac{1}{2}\sum_{u, v \in V} d_G(u, v)^{-1}$ of a finite simple
graph `G` (diagonal and unreachable pairs satisfy `G.dist u v = 0` and contribute `0`). -/
noncomputable def hararyIndex (G : SimpleGraph V) [Fintype V] : ℝ :=
  (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, 1 / (G.dist u v : ℝ)

/-- Definitional unfolding of `SimpleGraph.hararyIndex`. -/
theorem hararyIndex_def (G : SimpleGraph V) [Fintype V] :
    G.hararyIndex = (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, 1 / (G.dist u v : ℝ) := by rfl

/-- Unordered-pair `Sym2` representation of `SimpleGraph.hararyIndex`. -/
theorem hararyIndex_eq_sum_sym2 (G : SimpleGraph V) [Fintype V] [DecidableEq V] :
    G.hararyIndex =
      ∑ e ∈ (Finset.univ : Finset (Sym2 V)).filter (fun e ↦ ¬ e.IsDiag),
        Sym2.lift ⟨fun u v ↦ 1 / (G.dist u v : ℝ),
          fun u v ↦ by dsimp only; rw [G.dist_comm]⟩ e := by
  rw [hararyIndex_def, sum_double_ite_diag _ (by simp)]
  exact half_double_sum_eq_sum_sym2_filter (fun u v ↦ 1 / (G.dist u v : ℝ))
    (fun u v ↦ by rw [G.dist_comm])

/-- Matrix-entry formula $H(G) = \frac{1}{2}\sum_{u, v} (D(G)_{u, v})^{-1}$. -/
theorem hararyIndex_eq_half_sum_inv_distanceMatrix (G : SimpleGraph V) [Fintype V] :
    G.hararyIndex = (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, (G.distanceMatrix ℝ u v)⁻¹ := by
  rw [hararyIndex_def]; simp_rw [distanceMatrix_apply, one_div]

/-- The edgeless simple graph `⊥` has Harary index `0`. -/
@[simp, grind =]
theorem hararyIndex_bot [Fintype V] : (⊥ : SimpleGraph V).hararyIndex = 0 := by
  simp [hararyIndex_def]

/-- The Harary index of any finite simple graph is nonnegative. -/
theorem hararyIndex_nonneg (G : SimpleGraph V) [Fintype V] : 0 ≤ G.hararyIndex := by
  rw [hararyIndex_def]; positivity

/-- Any finite simple graph on a subsingleton vertex type has Harary index `0`. -/
theorem hararyIndex_eq_zero_of_subsingleton [Subsingleton V] (G : SimpleGraph V) [Fintype V] :
    G.hararyIndex = 0 := by
  rw [hararyIndex_def, Finset.sum_eq_zero, mul_zero]
  exact fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ by rw [Subsingleton.elim u v, dist_self]; simp

/-- Graph isomorphisms preserve `SimpleGraph.hararyIndex`. -/
theorem Iso.hararyIndex_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.hararyIndex = H.hararyIndex := by
  rw [hararyIndex_def, hararyIndex_def]; congr 1
  exact Fintype.sum_equiv e.toEquiv _ _ fun u ↦
    Fintype.sum_equiv e.toEquiv _ _ fun v ↦ by simp [e.dist_eq]

/-- Closed form for `SimpleGraph.hararyIndex` when `G.ediam ≤ 2`. -/
theorem hararyIndex_eq_of_ediam_le_two {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (h : G.ediam ≤ 2) :
    G.hararyIndex =
      ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) / 4 + (#G.edgeFinset : ℝ) / 2 := by
  rw [hararyIndex_def, sum_dist_fn_of_ediam_le_two h (fun d ↦ 1 / (d : ℝ)) (by simp)]
  norm_num; ring

/-- The complete graph `⊤` on `V` has Harary index `|V| * (|V| - 1) / 2`. -/
theorem hararyIndex_top [Fintype V] :
    (⊤ : SimpleGraph V).hararyIndex =
      ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) / 2 := by
  classical
  rw [hararyIndex_eq_of_ediam_le_two (ediam_top_le_two V),
    card_edgeFinset_top_eq_card_choose_two, cast_choose_two, Nat.cast_mul]; ring

/-! ### 3. Degree Distance Index -/

/-- The **degree distance index** (Dobrynin–Kochetova index)
$DD(G) = \frac{1}{2}\sum_{u, v \in V} (\deg_G(u) + \deg_G(v))\,d_G(u, v)$. -/
noncomputable def degreeDistanceIndex (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : ℝ :=
  (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, ((G.degree u : ℝ) + (G.degree v : ℝ)) * (G.dist u v : ℝ)

/-- Definitional unfolding of `SimpleGraph.degreeDistanceIndex`. -/
theorem degreeDistanceIndex_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    G.degreeDistanceIndex =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, ((G.degree u : ℝ) + (G.degree v : ℝ)) * (G.dist u v : ℝ) :=
  by rfl

/-- Unordered-pair `Sym2` representation of `SimpleGraph.degreeDistanceIndex`. -/
theorem degreeDistanceIndex_eq_sum_sym2 (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    G.degreeDistanceIndex =
      ∑ e : Sym2 V, Sym2.lift
        ⟨fun u v ↦ ((G.degree u : ℝ) + (G.degree v : ℝ)) * (G.dist u v : ℝ),
          fun u v ↦ by dsimp only; rw [add_comm, G.dist_comm]⟩ e := by
  rw [degreeDistanceIndex_def]
  exact half_double_sum_eq_sum_sym2
    (fun u v ↦ ((G.degree u : ℝ) + (G.degree v : ℝ)) * (G.dist u v : ℝ))
    (fun u v ↦ by rw [add_comm, G.dist_comm]) (fun v ↦ by simp)

/-- Transmission identity $DD(G) = \sum_{u \in V} \deg_G(u)\,\mathrm{Tr}_G(u)$. -/
theorem degreeDistanceIndex_eq_sum_degree_mul_transmission (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] :
    G.degreeDistanceIndex = ∑ u : V, (G.degree u : ℝ) * (G.transmission u : ℝ) := by
  rw [degreeDistanceIndex_def]
  have h1 : ∑ u : V, ∑ v : V, (G.degree u : ℝ) * (G.dist u v : ℝ) =
      ∑ u : V, (G.degree u : ℝ) * (G.transmission u : ℝ) :=
    Finset.sum_congr rfl fun u _ ↦ by rw [← Finset.mul_sum, transmission_def, Nat.cast_sum]
  have h2 : ∑ u : V, ∑ v : V, (G.degree v : ℝ) * (G.dist u v : ℝ) =
      ∑ v : V, (G.degree v : ℝ) * (G.transmission v : ℝ) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.mul_sum, transmission_def, Nat.cast_sum]
    congr 1; exact Finset.sum_congr rfl fun u _ ↦ by rw [G.dist_comm]
  simp_rw [add_mul, Finset.sum_add_distrib]; rw [h1, h2]; ring

/-- The edgeless simple graph `⊥` has degree distance index `0`. -/
@[simp, grind =]
theorem degreeDistanceIndex_bot [Fintype V] : (⊥ : SimpleGraph V).degreeDistanceIndex = 0 := by
  simp [degreeDistanceIndex_def]

/-- The degree distance index of any finite simple graph is nonnegative. -/
theorem degreeDistanceIndex_nonneg (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    0 ≤ G.degreeDistanceIndex := by
  rw [degreeDistanceIndex_def]; positivity

/-- Any finite simple graph on a subsingleton vertex type has degree distance index `0`. -/
theorem degreeDistanceIndex_eq_zero_of_subsingleton [Subsingleton V] (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj] : G.degreeDistanceIndex = 0 := by
  rw [degreeDistanceIndex_eq_sum_degree_mul_transmission]
  exact Finset.sum_eq_zero fun u _ ↦ by rw [G.transmission_eq_zero_of_subsingleton u]; simp

/-- The complete graph `⊤` on `V` has degree distance index `|V| * (|V| - 1)^2`. -/
theorem degreeDistanceIndex_top [Fintype V] [DecidableEq V] :
    (⊤ : SimpleGraph V).degreeDistanceIndex =
      (Fintype.card V : ℝ) * ((Fintype.card V - 1 : ℕ) : ℝ) ^ 2 := by
  rw [degreeDistanceIndex_eq_sum_degree_mul_transmission]
  simp_rw [IsRegularOfDegree.top _, transmission_top, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]; ring

/-- Graph isomorphisms preserve `SimpleGraph.degreeDistanceIndex`. -/
theorem Iso.degreeDistanceIndex_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    G.degreeDistanceIndex = H.degreeDistanceIndex := by
  simp_rw [degreeDistanceIndex_eq_sum_degree_mul_transmission]
  exact Fintype.sum_equiv e.toEquiv _ _ fun u ↦ by
    simp only [RelIso.coe_fn_toEquiv, e.degree_eq, e.transmission_eq]

/-- Closed form for `SimpleGraph.degreeDistanceIndex` when `G.ediam ≤ 2`. -/
theorem degreeDistanceIndex_eq_of_ediam_le_two {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] (h : G.ediam ≤ 2) :
    G.degreeDistanceIndex =
      4 * ((Fintype.card V - 1 : ℕ) : ℝ) * (#G.edgeFinset : ℝ) - G.firstZagrebIndex := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [degreeDistanceIndex_eq_zero_of_subsingleton, firstZagrebIndex_def,
      edgeDegreeSum_eq_zero_of_subsingleton, edgeFinset_eq_empty_of_subsingleton G]; simp
  · have hconn : G.Connected := G.connected_of_ediam_ne_top (ne_top_of_le_ne_top (by decide) h)
    have htr : ∀ u : V, (G.transmission u : ℝ) =
        2 * ((Fintype.card V - 1 : ℕ) : ℝ) - (G.degree u : ℝ) := fun u ↦ by
      have hdeg_le : G.degree u ≤ 2 * (Fintype.card V - 1) := by
        have := G.degree_lt_card_verts u; omega
      rw [(hconn.transmission_eq_two_mul_card_sub_two_sub_degree_iff u).mpr
        (G.eccent_le_ediam.trans h), Nat.cast_sub hdeg_le, Nat.cast_mul, Nat.cast_ofNat]
    have hdegsum : ∑ u : V, (G.degree u : ℝ) = 2 * (#G.edgeFinset : ℝ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    rw [degreeDistanceIndex_eq_sum_degree_mul_transmission, firstZagrebIndex_eq_sum_degree_sq]
    simp_rw [htr, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hdegsum, ← sq]; ring

/-! ### 4. Gutman Index -/

/-- The **Gutman index** $\mathrm{Gut}(G) = \frac{1}{2}\sum_{u, v \in V} \deg_G(u)\deg_G(v)
d_G(u, v)$. -/
noncomputable def gutmanIndex (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : ℝ :=
  (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, (G.degree u : ℝ) * (G.degree v : ℝ) * (G.dist u v : ℝ)

/-- Definitional unfolding of `SimpleGraph.gutmanIndex`. -/
theorem gutmanIndex_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    G.gutmanIndex =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, (G.degree u : ℝ) * (G.degree v : ℝ) * (G.dist u v : ℝ) := by
  rfl

/-- Unordered-pair `Sym2` representation of `SimpleGraph.gutmanIndex`. -/
theorem gutmanIndex_eq_sum_sym2 (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    G.gutmanIndex =
      ∑ e : Sym2 V, Sym2.lift
        ⟨fun u v ↦ (G.degree u : ℝ) * (G.degree v : ℝ) * (G.dist u v : ℝ),
          fun u v ↦ by dsimp only; rw [mul_comm (G.degree u : ℝ), G.dist_comm]⟩ e := by
  rw [gutmanIndex_def]
  exact half_double_sum_eq_sum_sym2
    (fun u v ↦ (G.degree u : ℝ) * (G.degree v : ℝ) * (G.dist u v : ℝ))
    (fun u v ↦ by rw [mul_comm (G.degree u : ℝ), G.dist_comm]) (fun v ↦ by simp)

/-- The edgeless simple graph `⊥` has Gutman index `0`. -/
@[simp, grind =]
theorem gutmanIndex_bot [Fintype V] : (⊥ : SimpleGraph V).gutmanIndex = 0 := by
  simp [gutmanIndex_def]

/-- The Gutman index of any finite simple graph is nonnegative. -/
theorem gutmanIndex_nonneg (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    0 ≤ G.gutmanIndex := by
  rw [gutmanIndex_def]; positivity

/-- Any finite simple graph on a subsingleton vertex type has Gutman index `0`. -/
theorem gutmanIndex_eq_zero_of_subsingleton [Subsingleton V] (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] : G.gutmanIndex = 0 := by
  rw [gutmanIndex_def, Finset.sum_eq_zero, mul_zero]
  exact fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ by rw [Subsingleton.elim u v, dist_self]; simp

/-- The complete graph `⊤` on `V` has Gutman index `|V|.choose 2 * (|V| - 1)^2`. -/
theorem gutmanIndex_top [Fintype V] [DecidableEq V] :
    (⊤ : SimpleGraph V).gutmanIndex =
      (((Fintype.card V).choose 2 : ℕ) : ℝ) * ((Fintype.card V - 1 : ℕ) : ℝ) ^ 2 := by
  rw [gutmanIndex_def]
  have hite :
      ∑ u : V, ∑ v : V, ((⊤ : SimpleGraph V).degree u : ℝ) * ((⊤ : SimpleGraph V).degree v : ℝ) *
          ((⊤ : SimpleGraph V).dist u v : ℝ) =
        ∑ u : V, ∑ v : V, (if u = v then (0 : ℝ) else ((Fintype.card V - 1 : ℕ) : ℝ) ^ 2) :=
    Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
      split_ifs with h
      · subst h; simp
      · rw [IsRegularOfDegree.top _, IsRegularOfDegree.top _, dist_top_of_ne h]; ring
  rw [hite, sum_offDiag_const, cast_choose_two, Nat.cast_mul]; ring

/-- Graph isomorphisms preserve `SimpleGraph.gutmanIndex`. -/
theorem Iso.gutmanIndex_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    G.gutmanIndex = H.gutmanIndex := by
  rw [gutmanIndex_def, gutmanIndex_def]; congr 1
  exact Fintype.sum_equiv e.toEquiv _ _ fun u ↦ Fintype.sum_equiv e.toEquiv _ _ fun v ↦ by
    simp only [RelIso.coe_fn_toEquiv, e.degree_eq, e.dist_eq]

/-- Closed form for `SimpleGraph.gutmanIndex` when `G.ediam ≤ 2`. -/
theorem gutmanIndex_eq_of_ediam_le_two {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (h : G.ediam ≤ 2) :
    G.gutmanIndex = 4 * (#G.edgeFinset : ℝ) ^ 2 - G.firstZagrebIndex - G.secondZagrebIndex := by
  classical
  rw [gutmanIndex_def]
  have h1 : ∑ u : V, ∑ v : V, (G.degree u : ℝ) * (G.degree v : ℝ) * (G.dist u v : ℝ) =
      (∑ u : V, ∑ v : V, 2 * ((G.degree u : ℝ) * (G.degree v : ℝ))) -
        (∑ u : V, ∑ v : V, (if u = v then 2 * ((G.degree u : ℝ) * (G.degree v : ℝ)) else 0)) -
        ∑ u : V, ∑ v : V, (if G.Adj u v then (G.degree u : ℝ) * (G.degree v : ℝ) else 0) := by
    simp_rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    rw [dist_of_ediam_le_two h u v]
    by_cases huv : u = v
    · subst huv; simp
    · by_cases hadj : G.Adj u v <;> simp [huv, hadj] <;> ring
  have hdegsum : ∑ u : V, (G.degree u : ℝ) = 2 * (#G.edgeFinset : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hdiag : ∑ u : V, ∑ v : V,
      (if u = v then 2 * ((G.degree u : ℝ) * (G.degree v : ℝ)) else 0) =
      2 * ∑ u : V, (G.degree u : ℝ) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by simp [sq]
  have h2m : ∑ u : V, ∑ v : V, 2 * ((G.degree u : ℝ) * (G.degree v : ℝ)) =
      8 * (#G.edgeFinset : ℝ) ^ 2 := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hdegsum]; ring
  have hm2 := G.sum_ite_adj_eq_twice_edgeWeightSum (fun u v ↦ (G.degree u : ℝ) * (G.degree v : ℝ))
    (fun _ _ ↦ mul_comm _ _)
  rw [h1, hdiag, h2m, ← G.firstZagrebIndex_eq_sum_degree_sq]
  rw [secondZagrebIndex_def, edgeDegreeSum_def]
  linarith

/-! ### 5. Harmonic Index -/

/-- The **harmonic index** $Hm(G) = \sum_{uv \in E(G)} \frac{2}{\deg_G(u) + \deg_G(v)}$. -/
noncomputable def harmonicIndex (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : ℝ :=
  G.edgeDegreeSum (fun x y ↦ 2 / ((x : ℝ) + (y : ℝ))) (fun _ _ ↦ by rw [add_comm])

/-- Definitional unfolding of `SimpleGraph.harmonicIndex`. -/
theorem harmonicIndex_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    G.harmonicIndex =
      G.edgeDegreeSum (fun x y ↦ 2 / ((x : ℝ) + (y : ℝ))) (fun _ _ ↦ by rw [add_comm]) := by rfl

/-- Edge-finset expansion of `SimpleGraph.harmonicIndex`. -/
theorem harmonicIndex_eq_sum_edgeFinset (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    G.harmonicIndex =
      ∑ e ∈ G.edgeFinset, Sym2.lift
        ⟨fun u v ↦ 2 / ((G.degree u : ℝ) + (G.degree v : ℝ)),
          fun _ _ ↦ by dsimp only; rw [add_comm]⟩ e := by
  rw [harmonicIndex_def, edgeDegreeSum_def, edgeWeightSum_def]

/-- The edgeless simple graph `⊥` has harmonic index `0`. -/
@[simp, grind =]
theorem harmonicIndex_bot [Fintype V] : (⊥ : SimpleGraph V).harmonicIndex = 0 := by
  rw [harmonicIndex_def, edgeDegreeSum_bot]

/-- The harmonic index of any finite simple graph is nonnegative. -/
theorem harmonicIndex_nonneg (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    0 ≤ G.harmonicIndex := by
  rw [harmonicIndex_def]; exact G.edgeDegreeSum_nonneg _ fun _ _ _ ↦ by positivity

/-- Any finite simple graph on a subsingleton vertex type has harmonic index `0`. -/
theorem harmonicIndex_eq_zero_of_subsingleton [Subsingleton V] (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] : G.harmonicIndex = 0 := by
  rw [harmonicIndex_def, G.edgeDegreeSum_eq_zero_of_subsingleton]

/-- Unconditional formula for the harmonic index of the complete graph `⊤` on `V`. -/
theorem harmonicIndex_top [Fintype V] [DecidableEq V] :
    (⊤ : SimpleGraph V).harmonicIndex =
      (((Fintype.card V).choose 2 : ℕ) : ℝ) / ((Fintype.card V - 1 : ℕ) : ℝ) := by
  rw [harmonicIndex_def, edgeDegreeSum_top]; ring

/-- For nontrivial finite `V`, the complete graph `⊤` has harmonic index `|V| / 2`. -/
theorem harmonicIndex_top_of_nontrivial [Fintype V] [DecidableEq V] [Nontrivial V] :
    (⊤ : SimpleGraph V).harmonicIndex = (Fintype.card V : ℝ) / 2 := by
  have hne : ((Fintype.card V - 1 : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.sub_pos_of_lt Fintype.one_lt_card).ne'
  rw [harmonicIndex_top, cast_choose_two]; field_simp

/-- Graph isomorphisms preserve `SimpleGraph.harmonicIndex`. -/
theorem Iso.harmonicIndex_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    G.harmonicIndex = H.harmonicIndex := by
  rw [harmonicIndex_def, harmonicIndex_def, e.edgeDegreeSum_eq]

/-! ### 6. Balaban Index -/

/-- The **Balaban index** $J(G) = \frac{|E(G)|}{|E(G)| - |V| + 2} \sum_{uv \in E(G)}
(\mathrm{Tr}_G(u)\,\mathrm{Tr}_G(v))^{-1/2}$. -/
noncomputable def balabanIndex (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : ℝ :=
  ((#G.edgeFinset : ℝ) / ((#G.edgeFinset : ℝ) - (Fintype.card V : ℝ) + 2)) *
    G.symEdgeWeightSum
      (fun u v ↦ 1 / Real.sqrt ((G.transmission u : ℝ) * (G.transmission v : ℝ)))
      (fun _ _ ↦ by rw [mul_comm])

/-- Definitional unfolding of `SimpleGraph.balabanIndex`. -/
theorem balabanIndex_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    G.balabanIndex =
      ((#G.edgeFinset : ℝ) / ((#G.edgeFinset : ℝ) - (Fintype.card V : ℝ) + 2)) *
        G.symEdgeWeightSum
          (fun u v ↦ 1 / Real.sqrt ((G.transmission u : ℝ) * (G.transmission v : ℝ)))
          (fun _ _ ↦ by rw [mul_comm]) := by rfl

/-- Exponent-$-1/2$ form of `SimpleGraph.balabanIndex`. -/
theorem balabanIndex_eq_rpow (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    G.balabanIndex =
      ((#G.edgeFinset : ℝ) / ((#G.edgeFinset : ℝ) - (Fintype.card V : ℝ) + 2)) *
        G.symEdgeWeightSum
          (fun u v ↦ ((G.transmission u : ℝ) * (G.transmission v : ℝ)) ^ (-1 / 2 : ℝ))
          (fun _ _ ↦ by rw [mul_comm]) := by
  rw [balabanIndex_def]; congr 1
  refine G.edgeWeightSum_congr _ _ fun u v _ ↦ ?_
  have hnn : 0 ≤ (G.transmission u : ℝ) * (G.transmission v : ℝ) := by positivity
  rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hnn, ← Real.sqrt_eq_rpow, one_div]

/-- The edgeless simple graph `⊥` has Balaban index `0`. -/
@[simp, grind =]
theorem balabanIndex_bot [Fintype V] : (⊥ : SimpleGraph V).balabanIndex = 0 := by
  simp [balabanIndex_def]

/-- The Balaban index of any finite connected simple graph is nonnegative. -/
theorem balabanIndex_nonneg_of_connected {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (hG : G.Connected) : 0 ≤ G.balabanIndex := by
  have hcard : (Fintype.card V : ℝ) ≤ (#G.edgeFinset : ℝ) + 1 := by
    have h := hG.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← G.edgeFinset_card] at h
    exact_mod_cast h
  rw [balabanIndex_def]
  exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by linarith))
    (G.edgeWeightSum_nonneg _ fun _ _ _ ↦ by positivity)

/-- Any finite simple graph on a subsingleton vertex type has Balaban index `0`. -/
theorem balabanIndex_eq_zero_of_subsingleton [Subsingleton V] (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] : G.balabanIndex = 0 := by
  rw [balabanIndex_def, G.edgeWeightSum_eq_zero_of_subsingleton, mul_zero]

/-- Closed form for the Balaban index of the complete graph `⊤` on `V`. -/
theorem balabanIndex_top [Fintype V] [DecidableEq V] :
    (⊤ : SimpleGraph V).balabanIndex =
      ((Fintype.card V : ℝ) ^ 2 * ((Fintype.card V - 1 : ℕ) : ℝ)) /
        (2 * ((Fintype.card V : ℝ) ^ 2 - 3 * (Fintype.card V : ℝ) + 4)) := by
  by_cases hsub : Subsingleton V
  · rw [balabanIndex_eq_zero_of_subsingleton,
      Nat.sub_eq_zero_of_le (Fintype.card_le_one_iff_subsingleton.mpr hsub)]; simp
  · have h1 : 1 < Fintype.card V :=
      @Fintype.one_lt_card V _ (not_subsingleton_iff_nontrivial.mp hsub)
    have hn1_pos : (0 : ℝ) < ((Fintype.card V - 1 : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.sub_pos_of_lt h1)
    have hws := (⊤ : SimpleGraph V).edgeWeightSum_congr
      (w₁ := fun u v ↦ 1 / Real.sqrt (((⊤ : SimpleGraph V).transmission u : ℝ) *
        ((⊤ : SimpleGraph V).transmission v : ℝ)))
      (w₂ := fun _ _ ↦ 1 / ((Fintype.card V - 1 : ℕ) : ℝ))
      (fun _ _ ↦ by rw [mul_comm]) (fun _ _ ↦ rfl) fun u v _ ↦ by
        rw [transmission_top, transmission_top, ← sq, Real.sqrt_sq hn1_pos.le]
    rw [edgeWeightSum_const, mul_one_div] at hws
    have hm : (#(⊤ : SimpleGraph V).edgeFinset : ℝ) =
        (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 2 := by
      rw [card_edgeFinset_top_eq_card_choose_two, cast_choose_two, Nat.cast_sub h1.le,
        Nat.cast_one]
    have hden1 : (Fintype.card V : ℝ) ^ 2 - 3 * (Fintype.card V : ℝ) + 4 ≠ 0 := by nlinarith
    have hden2 : (#(⊤ : SimpleGraph V).edgeFinset : ℝ) - (Fintype.card V : ℝ) + 2 ≠ 0 :=
      fun h0 ↦ hden1 <| by rw [hm] at h0; linarith
    rw [balabanIndex_def, hws, hm, Nat.cast_sub h1.le, Nat.cast_one]; field_simp; ring

/-- Graph isomorphisms preserve `SimpleGraph.balabanIndex`. -/
theorem Iso.balabanIndex_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    G.balabanIndex = H.balabanIndex := by
  simp_rw [balabanIndex_def, iso_card_edgeFinset_eq e, Fintype.card_congr e.toEquiv]
  exact congrArg _ <| iso_edgeWeightSum_eq e _ _ fun _ _ _ ↦ by
    rw [e.transmission_eq, e.transmission_eq]

/-! ### 7. Closer Vertex Counts and Mostar Index -/

/-- The number $n_u(u, v) = |\{x \in V : d_G(x, u) < d_G(x, v)\}|$ of vertices strictly closer
to `u` than to `v` in extended graph distance `G.edist`. -/
noncomputable def closerVertexCount (G : SimpleGraph V) [Fintype V] (u v : V) : ℕ :=
  (Finset.univ.filter fun x ↦ G.edist x u < G.edist x v).card

/-- Definitional unfolding of `SimpleGraph.closerVertexCount`. -/
theorem closerVertexCount_def (G : SimpleGraph V) [Fintype V] (u v : V) :
    G.closerVertexCount u v = (Finset.univ.filter fun x ↦ G.edist x u < G.edist x v).card := by
  rfl

/-- No vertex is strictly closer to `u` than to `u` itself. -/
@[simp, grind =]
theorem closerVertexCount_self (G : SimpleGraph V) [Fintype V] (u : V) :
    G.closerVertexCount u u = 0 := by
  simp [closerVertexCount_def]

/-- In a connected finite simple graph, `G.closerVertexCount u v` counts vertices with
`G.dist x u < G.dist x v`. -/
theorem Connected.closerVertexCount_eq_filter_dist [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (u v : V) :
    G.closerVertexCount u v = (Finset.univ.filter fun x ↦ G.dist x u < G.dist x v).card := by
  rw [closerVertexCount_def]; congr 1; ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    ← (hG x u).coe_dist_eq_edist, ← (hG x v).coe_dist_eq_edist, Nat.cast_lt]

/-- Graph isomorphisms preserve `SimpleGraph.closerVertexCount`. -/
theorem Iso.closerVertexCount_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (u v : V) : H.closerVertexCount (e u) (e v) = G.closerVertexCount u v := by
  simp_rw [closerVertexCount_def]
  refine Finset.card_bij (fun w _ ↦ e.symm w)
    (fun w hw ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hlt := (Finset.mem_filter.mp hw).2
      rwa [← e.edist_eq (e.symm w) u, ← e.edist_eq (e.symm w) v, e.apply_symm_apply]⟩)
    (fun _ _ _ _ h ↦ e.symm.injective h) (fun x hx ↦ ⟨e x, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa [e.edist_eq] using (Finset.mem_filter.mp hx).2⟩,
      e.symm_apply_apply x⟩)

/-- The **Mostar index** $Mo(G) = \sum_{uv \in E(G)} |n_u(uv) - n_v(uv)|$ of `G`. -/
noncomputable def mostarIndex (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : ℕ :=
  ∑ e ∈ G.edgeFinset, Sym2.lift
    ⟨fun u v ↦ Int.natAbs ((G.closerVertexCount u v : ℤ) - (G.closerVertexCount v u : ℤ)),
      fun _ _ ↦ by dsimp only; rw [← Int.natAbs_neg, neg_sub]⟩ e

/-- Definitional unfolding of `SimpleGraph.mostarIndex`. -/
theorem mostarIndex_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    G.mostarIndex =
      ∑ e ∈ G.edgeFinset, Sym2.lift
        ⟨fun u v ↦ Int.natAbs ((G.closerVertexCount u v : ℤ) - (G.closerVertexCount v u : ℤ)),
          fun _ _ ↦ by dsimp only; rw [← Int.natAbs_neg, neg_sub]⟩ e := by rfl

/-- Real cast of `SimpleGraph.mostarIndex` as an `symEdgeWeightSum`. -/
theorem cast_mostarIndex_eq_edgeWeightSum (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    (G.mostarIndex : ℝ) =
      G.symEdgeWeightSum
        (fun u v ↦ |(G.closerVertexCount u v : ℝ) - (G.closerVertexCount v u : ℝ)|)
        (fun _ _ ↦ abs_sub_comm _ _) := by
  rw [mostarIndex_def, edgeWeightSum_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ ↦ by
    induction e using Sym2.ind with | _ u v =>
      simp only [Sym2.lift_mk]; rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      push_cast; rfl

/-- The edgeless simple graph `⊥` has Mostar index `0`. -/
@[simp, grind =]
theorem mostarIndex_bot [Fintype V] : (⊥ : SimpleGraph V).mostarIndex = 0 := by
  simp [mostarIndex_def]

/-- Any finite simple graph on a subsingleton vertex type has Mostar index `0`. -/
theorem mostarIndex_eq_zero_of_subsingleton [Subsingleton V] (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] : G.mostarIndex = 0 := by
  rw [mostarIndex_def, G.edgeFinset_eq_empty_of_subsingleton, Finset.sum_empty]

/-- Graph isomorphisms preserve `SimpleGraph.mostarIndex`. -/
theorem Iso.mostarIndex_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    G.mostarIndex = H.mostarIndex := by
  apply Nat.cast_injective (R := ℝ)
  rw [cast_mostarIndex_eq_edgeWeightSum, cast_mostarIndex_eq_edgeWeightSum]
  refine iso_edgeWeightSum_eq e _ _ fun u v _ ↦ ?_
  rw [e.closerVertexCount_eq u v, e.closerVertexCount_eq v u]

private lemma closerVertexCount_eq_card_sdiff_of_ediam_le_two {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] [DecidableEq V] (h : G.ediam ≤ 2) {u v : V} (hadj : G.Adj u v) :
    G.closerVertexCount u v = #(G.neighborFinset u \ G.neighborFinset v) := by
  have hv_mem : v ∈ G.neighborFinset u \ G.neighborFinset v := by simp [hadj]
  have hfilter : (Finset.univ.filter fun x ↦ G.edist x u < G.edist x v) =
      insert u ((G.neighborFinset u \ G.neighborFinset v).erase v) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase,
      Finset.mem_sdiff, mem_neighborFinset]
    constructor
    · intro hlt
      rcases eq_or_ne x u with rfl | hxu0
      · exact Or.inl rfl
      · right
        have hxu1 : G.edist x u = 1 := le_antisymm
          (Order.le_of_lt_add_one (lt_of_lt_of_le hlt (G.edist_le_ediam.trans h)))
          (Order.one_le_iff_pos.mpr (G.edist_pos_of_ne hxu0))
        have hxv2 : 1 < G.edist x v := hxu1 ▸ hlt
        exact ⟨fun hxv0 ↦ by subst hxv0; simp at hxv2, (edist_eq_one_iff_adj.mp hxu1).symm,
          fun hadjvx ↦ (lt_irrefl (1 : ℕ∞)) <|
            by rwa [edist_eq_one_iff_adj.mpr hadjvx.symm] at hxv2⟩
    · rintro (rfl | ⟨hnxv, haxu, hna⟩)
      · simp [edist_eq_one_iff_adj.mpr hadj]
      · have hxv2 : 1 < G.edist x v := lt_of_le_of_ne
          (Order.one_le_iff_ne_zero.mpr (G.edist_eq_zero_iff.ne.mpr hnxv))
          (Ne.symm fun h1 ↦ hna (edist_eq_one_iff_adj.mp h1).symm)
        rwa [edist_eq_one_iff_adj.mpr haxu.symm]
  rw [closerVertexCount_def, hfilter, Finset.card_insert_of_notMem (by simp),
    Finset.card_erase_of_mem hv_mem]
  have hpos := Finset.card_pos.mpr ⟨v, hv_mem⟩; omega

/-- When `G.ediam ≤ 2`, `SimpleGraph.mostarIndex` coincides with the Albertson irregularity index
`∑ e ∈ G.edgeFinset, |d_u - d_v|` (`ℕ` form). -/
theorem mostarIndex_eq_of_ediam_le_two {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (h : G.ediam ≤ 2) :
    G.mostarIndex =
      ∑ e ∈ G.edgeFinset, Sym2.lift
        ⟨fun u v ↦ Int.natAbs ((G.degree u : ℤ) - (G.degree v : ℤ)),
          fun _ _ ↦ by dsimp only; rw [← Int.natAbs_neg, neg_sub]⟩ e := by
  classical
  rw [mostarIndex_def]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u v := G.mem_edgeFinset.mp he
    simp only [Sym2.lift_mk]
    rw [closerVertexCount_eq_card_sdiff_of_ediam_le_two h hadj,
      closerVertexCount_eq_card_sdiff_of_ediam_le_two h hadj.symm]
    have hu := Finset.card_sdiff_add_card_inter (G.neighborFinset u) (G.neighborFinset v)
    have hv := Finset.card_sdiff_add_card_inter (G.neighborFinset v) (G.neighborFinset u)
    rw [G.card_neighborFinset_eq_degree] at hu hv; rw [Finset.inter_comm] at hv
    rw [show (#(G.neighborFinset u \ G.neighborFinset v) : ℤ) -
        (#(G.neighborFinset v \ G.neighborFinset u) : ℤ) =
        (G.degree u : ℤ) - (G.degree v : ℤ) by omega]

/-- When `G.ediam ≤ 2`, `(G.mostarIndex : ℝ)` coincides with the `edgeDegreeSum` Albertson
irregularity index `∑ e ∈ G.edgeFinset, |d_u - d_v|` (`ℝ` form). -/
theorem cast_mostarIndex_eq_edgeDegreeSum_of_ediam_le_two {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] (h : G.ediam ≤ 2) :
    (G.mostarIndex : ℝ) =
      G.edgeDegreeSum (fun x y ↦ |(x : ℝ) - (y : ℝ)|) (fun _ _ ↦ abs_sub_comm _ _) := by
  rw [mostarIndex_eq_of_ediam_le_two h, edgeDegreeSum_def, edgeWeightSum_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ ↦ by
    induction e using Sym2.ind with | _ u v =>
      simp only [Sym2.lift_mk]; rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      push_cast; rfl

/-- The complete graph `⊤` on `V` has Mostar index `0`. -/
theorem mostarIndex_top [Fintype V] [DecidableEq V] : (⊤ : SimpleGraph V).mostarIndex = 0 := by
  rw [mostarIndex_eq_of_ediam_le_two (ediam_top_le_two V)]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  induction e using Sym2.ind with | _ u v => simp [IsRegularOfDegree.top _]

/-! ### 8. Concrete `[Nontrivial]` Witnesses on `Fin 3` -/

private lemma edgeWeightSum_pathGraph_three (w : Fin 3 → Fin 3 → ℝ) (hw : ∀ u v, w u v = w v u) :
    (pathGraph 3).symEdgeWeightSum w hw = w 0 1 + w 1 2 := by
  rw [← (pathGraph 3).sum_ite_adj_eq_twice_edgeWeightSum w hw]
  simp only [Fin.sum_univ_three, pathGraph_adj]; norm_num [hw 1 0, hw 2 1]; ring

/-- Exact distance-based topological indices on `(⊤ : SimpleGraph (Fin 3))` ($K_3$). -/
theorem distance_indices_top_fin_three :
    Nontrivial (Fin 3) ∧
      (⊤ : SimpleGraph (Fin 3)).hyperWienerIndex = 3 ∧
      (⊤ : SimpleGraph (Fin 3)).hararyIndex = 3 ∧
      (⊤ : SimpleGraph (Fin 3)).degreeDistanceIndex = 12 ∧
      (⊤ : SimpleGraph (Fin 3)).gutmanIndex = 12 ∧
      (⊤ : SimpleGraph (Fin 3)).harmonicIndex = 3 / 2 ∧
      (⊤ : SimpleGraph (Fin 3)).balabanIndex = 9 / 4 ∧
      (⊤ : SimpleGraph (Fin 3)).mostarIndex = 0 :=
  ⟨inferInstance, by rw [hyperWienerIndex_top]; norm_num, by rw [hararyIndex_top]; norm_num,
    by rw [degreeDistanceIndex_top]; norm_num, by rw [gutmanIndex_top]; norm_num,
    by rw [harmonicIndex_top_of_nontrivial]; norm_num, by rw [balabanIndex_top]; norm_num,
    mostarIndex_top⟩

/-- Exact distance-based topological indices on `(⊥ : SimpleGraph (Fin 3))` ($\overline{K}_3$). -/
theorem distance_indices_bot_fin_three :
    Nontrivial (Fin 3) ∧
      (⊥ : SimpleGraph (Fin 3)).hyperWienerIndex = 0 ∧
      (⊥ : SimpleGraph (Fin 3)).hararyIndex = 0 ∧
      (⊥ : SimpleGraph (Fin 3)).degreeDistanceIndex = 0 ∧
      (⊥ : SimpleGraph (Fin 3)).gutmanIndex = 0 ∧
      (⊥ : SimpleGraph (Fin 3)).harmonicIndex = 0 ∧
      (⊥ : SimpleGraph (Fin 3)).balabanIndex = 0 ∧
      (⊥ : SimpleGraph (Fin 3)).mostarIndex = 0 :=
  ⟨inferInstance, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩

/-- Exact distance-based topological indices on `pathGraph 3` ($P_3$):
$WW(P_3) = 5$, $H(P_3) = 5/2$, $DD(P_3) = 10$, $\mathrm{Gut}(P_3) = 6$,
$Hm(P_3) = 4/3$, $J(P_3) = 4/\sqrt{6}$, and $Mo(P_3) = 2$. -/
theorem distance_indices_pathGraph_three :
    Nontrivial (Fin 3) ∧
      (pathGraph 3).hyperWienerIndex = 5 ∧
      (pathGraph 3).hararyIndex = 5 / 2 ∧
      (pathGraph 3).degreeDistanceIndex = 10 ∧
      (pathGraph 3).gutmanIndex = 6 ∧
      (pathGraph 3).harmonicIndex = 4 / 3 ∧
      (pathGraph 3).balabanIndex = 4 / Real.sqrt 6 ∧
      (pathGraph 3).mostarIndex = 2 := by
  have hdeg : (pathGraph 3).degree 0 = 1 ∧ (pathGraph 3).degree 1 = 2 ∧
      (pathGraph 3).degree 2 = 1 := by
    simp_rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]; decide
  have he : (#(pathGraph 3).edgeFinset : ℝ) = 2 := by
    have h2 := (pathGraph 3).sum_degrees_eq_twice_card_edges
    rw [Fin.sum_univ_three, hdeg.1, hdeg.2.1, hdeg.2.2] at h2
    exact_mod_cast (by omega : #(pathGraph 3).edgeFinset = 2)
  have hed : (pathGraph 3).ediam ≤ 2 := ediam_le_iff.mpr fun _ _ ↦
    le_trans (pathGraph 3).edist_le_eccent (by rw [eccent_pathGraph]; norm_cast; omega)
  have htr : (pathGraph 3).transmission 0 = 3 ∧ (pathGraph 3).transmission 1 = 2 ∧
      (pathGraph 3).transmission 2 = 3 := by
    simp_rw [transmission_def, dist_pathGraph_eq_natDist]; decide
  have hm1 : (pathGraph 3).firstZagrebIndex = 6 := by
    rw [firstZagrebIndex_eq_sum_degree_sq, Fin.sum_univ_three, hdeg.1, hdeg.2.1, hdeg.2.2]
    norm_num
  refine ⟨inferInstance,
    by rw [hyperWienerIndex_eq_of_ediam_le_two hed, he]; norm_num,
    by rw [hararyIndex_eq_of_ediam_le_two hed, he]; norm_num,
    by rw [degreeDistanceIndex_eq_of_ediam_le_two hed, he, hm1]; norm_num,
    by rw [gutmanIndex_eq_of_ediam_le_two hed, he, hm1, secondZagrebIndex_def, edgeDegreeSum_def,
         edgeWeightSum_pathGraph_three, hdeg.1, hdeg.2.1, hdeg.2.2]; norm_num,
    by rw [harmonicIndex_def, edgeDegreeSum_def, edgeWeightSum_pathGraph_three,
         hdeg.1, hdeg.2.1, hdeg.2.2]; norm_num,
    by rw [balabanIndex_def, he, edgeWeightSum_pathGraph_three, htr.1, htr.2.1, htr.2.2]
       norm_num; ring,
    Nat.cast_injective (R := ℝ) <| by
      rw [cast_mostarIndex_eq_edgeDegreeSum_of_ediam_le_two hed, edgeDegreeSum_def,
        edgeWeightSum_pathGraph_three, hdeg.1, hdeg.2.1, hdeg.2.2]; norm_num⟩

end SimpleGraph
