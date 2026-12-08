module

public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import PaperLib.Combinatorics.Ramsey.DoubleStar
public import PaperLib.Combinatorics.Ramsey.SizeRamsey
import PaperLib.Combinatorics.GraphMinor.TreePartition
import PaperLib.Combinatorics.Ramsey.ResilientTreeHost

/-!
# Multicolor Size-Ramsey Numbers and Universal Host Graphs of Bounded Treewidth

This module develops multicolor and diagonal size-Ramsey numbers on canonical `SimpleGraph`
carriers, establishes base cases under standard Lean axioms (`Δ = 0`, `t = 0`, and `Δ = 1` for
arbitrary palettes), proves the Berger–Kohayakawa–Maesaka–Martins–Mendonça–Mota–Parczyk
bounded-degree universal Ramsey host theorem for graphs of bounded maximum degree and bounded
treewidth unconditionally under standard Lean axioms together with its ergonomic corollaries, and
proves sharpness theorems under standard Lean axioms showing that every hypothesis (`Δ` bounded,
`t` bounded, `1 ≤ k`) is essential.

## Main declarations

- **Multicolor and diagonal size-Ramsey numbers (under standard Lean axioms)**:
  - `SimpleGraph.multicolorSizeRamseyNumber`, `SimpleGraph.multicolorSizeRamseyNumber_def`:
    minimum edge count of a finite host graph `F : SimpleGraph (Fin N)` satisfying
    `F.IsEdgeRamsey H`.
  - `SimpleGraph.diagSizeRamseyNumber`, `SimpleGraph.diagSizeRamseyNumber_def`: symmetric `k`-color
    size-Ramsey number `r̂_k(H)`.
  - `SimpleGraph.exists_isEdgeRamsey_multicolorSizeRamseyNumber`,
    `SimpleGraph.exists_isEdgeRamsey_diagSizeRamseyNumber`,
    `SimpleGraph.multicolorSizeRamseyNumber_le_ncard_edgeSet`,
    `SimpleGraph.diagSizeRamseyNumber_le_ncard_edgeSet`,
    `SimpleGraph.multicolorSizeRamseyNumber_le_iff`,
    `SimpleGraph.diagSizeRamseyNumber_le_iff`,
    `SimpleGraph.le_multicolorSizeRamseyNumber_iff`,
    `SimpleGraph.le_diagSizeRamseyNumber_iff`: attainment and threshold characterizations.
  - `SimpleGraph.multicolorSizeRamseyNumber_mono`, `SimpleGraph.diagSizeRamseyNumber_mono`,
    `SimpleGraph.multicolorSizeRamseyNumber_congr`, `SimpleGraph.diagSizeRamseyNumber_congr`,
    `SimpleGraph.multicolorSizeRamseyNumber_reindex`: subgraph monotonicity, isomorphism
    invariance, and palette-bijection invariance.
  - `SimpleGraph.multicolorSizeRamseyNumber_fin_two`, `SimpleGraph.diagSizeRamseyNumber_two`,
    `SimpleGraph.diagSizeRamseyNumber_one`, `SimpleGraph.diagSizeRamseyNumber_bot`: exact two-color
    bridge, one-color evaluation, and edgeless evaluation.
- **Unmarked base cases under standard Lean axioms (`Δ = 0`, `t = 0`, and `Δ = 1`)**:
  - `SimpleGraph.bot_fin_isContained_labelGraph_of_eq_bot`,
    `SimpleGraph.exists_edgeless_ramsey_host_of_maxDegree_zero_or_treewidth_zero`: edgeless host
    universality when `Δ = 0` or `t = 0`.
  - `SimpleGraph.exists_boundedDegree_ramsey_host_maxDegree_one`,
    `SimpleGraph.diagSizeRamseyNumber_le_mul_of_maxDegree_one`: explicit matching host of order
    `2 * k * n`, maximum degree `1`, and `k * n` edges for all graphs of maximum degree at most `1`.
- **Bounded-treewidth universal Ramsey host theorem and corollaries (standard Lean axioms)**:
  - `SimpleGraph.berger_boundedTreewidth_universal_host`: Berger et al. (2021), *J. London Math.
    Soc.* (2) **103**(4), 1314–1332, Theorem 1 and Corollary 2.
  - `SimpleGraph.exists_boundedDegree_ramsey_host_of_treewidth_le`,
    `SimpleGraph.exists_boundedDegree_ramsey_host_fintype`,
    `SimpleGraph.diagSizeRamseyNumber_le_linear_of_treewidth_le`,
    `SimpleGraph.diagSizeRamseyNumber_le_linear_of_maxDegree_le`: universe-polymorphic host-graph
    and linear size-Ramsey corollaries across all `(Δ, t, n : ℕ)`.
- **Unmarked hypothesis-sharpness theorems under standard Lean axioms**:
  - `SimpleGraph.treewidth_doubleStar_le_one`, `SimpleGraph.treewidth_doubleStar`,
    `SimpleGraph.sq_le_diagSizeRamseyNumber_doubleStar`,
    `SimpleGraph.not_exists_linear_diagSizeRamseyNumber_of_treewidth_le_one`: quadratic lower bound
    `(m + 1) ^ 2 ≤ diagSizeRamseyNumber 2 (doubleStar m m)` on trees (`t = 1`), refuting any
    `Δ`-independent linear constant.
  - `SimpleGraph.not_forall_edgeLabeling_fin_zero_bot`, `SimpleGraph.isEdgeRamsey_fin_zero_iff`,
    `SimpleGraph.diagSizeRamseyNumber_zero`,
    `SimpleGraph.not_exists_linear_diagSizeRamseyNumber_zero`,
    `SimpleGraph.diagSizeRamseyNumber_two_completeGraph_fin`,
    `SimpleGraph.choose_two_pow_le_diagSizeRamseyNumber_completeGraph_fin`: sharpness of `1 ≤ k` at
    `k = 0` and exponential clique size-Ramsey growth in treewidth `t`.
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### 1. Multicolor and Diagonal Size-Ramsey Numbers -/

section MulticolorSizeRamsey

private lemma ncard_edgeSet_eq_card_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.edgeSet.ncard = #G.edgeFinset := by
  rw [← coe_edgeFinset, Set.ncard_coe_finset]

private lemma Iso.ncard_edgeSet_eq' {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : G ≃g G') : G.edgeSet.ncard = G'.edgeSet.ncard := by
  rw [Set.ncard_def, Set.ncard_def]
  exact Nat.card_congr e.mapEdgeSet

private lemma Iso.ncard_neighborSet_eq {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : G ≃g G') (v : V) : (G.neighborSet v).ncard = (G'.neighborSet (e v)).ncard := by
  have himg : e '' G.neighborSet v = G'.neighborSet (e v) := by
    ext w
    simp only [Set.mem_image, mem_neighborSet]
    exact ⟨by rintro ⟨u, hu, rfl⟩; exact e.map_adj_iff.mpr hu,
      fun hw ↦ ⟨e.symm w, e.map_adj_iff.mp (by simpa using hw), e.apply_symm_apply w⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ e.injective]

private lemma ncard_edgeSet_le_mul_of_ncard_neighborSet_le {N d : ℕ} (G : SimpleGraph (Fin N))
    (hdeg : ∀ v : Fin N, (G.neighborSet v).ncard ≤ d) :
    2 * G.edgeSet.ncard ≤ N * d := by
  classical
  have hdeg' : ∀ v : Fin N, G.degree v ≤ d := fun v ↦ by
    simpa [ncard_neighborSet] using hdeg v
  calc 2 * G.edgeSet.ncard
      = 2 * #G.edgeFinset := by rw [ncard_edgeSet_eq_card_edgeFinset]
    _ = ∑ v : Fin N, G.degree v := (G.sum_degrees_eq_twice_card_edges).symm
    _ ≤ ∑ _v : Fin N, d := Finset.sum_le_sum fun v _ ↦ hdeg' v
    _ = N * d := by simp

/-- The multicolor size-Ramsey number `r̂((H_i)_{i ∈ ι})` of a palette family of target
graphs `H : ∀ i, SimpleGraph (W i)`: the minimum edge count of a finite host graph
`F : SimpleGraph (Fin N)` satisfying `F.IsEdgeRamsey H`. -/
noncomputable def multicolorSizeRamseyNumber {ι : Type*} {W : ι → Type*}
    (H : ∀ i, SimpleGraph (W i)) : ℕ :=
  sInf {m : ℕ | ∃ (N : ℕ) (F : SimpleGraph (Fin N)), F.IsEdgeRamsey H ∧ F.edgeSet.ncard = m}

/-- Definitional unfolding of `SimpleGraph.multicolorSizeRamseyNumber`. -/
lemma multicolorSizeRamseyNumber_def {ι : Type*} {W : ι → Type*}
    (H : ∀ i, SimpleGraph (W i)) :
    multicolorSizeRamseyNumber H =
      sInf {m : ℕ | ∃ (N : ℕ) (F : SimpleGraph (Fin N)),
        F.IsEdgeRamsey H ∧ F.edgeSet.ncard = m} := rfl

/-- The `k`-color diagonal size-Ramsey number `r̂_k(H)` of a simple graph `H`: the minimum edge
count of a finite host graph `F : SimpleGraph (Fin N)` that is `Fin k`-edge-Ramsey for `H`. -/
noncomputable def diagSizeRamseyNumber (k : ℕ) {W : Type*} (H : SimpleGraph W) : ℕ :=
  multicolorSizeRamseyNumber (fun _ : Fin k ↦ H)

/-- Definitional unfolding of `SimpleGraph.diagSizeRamseyNumber`. -/
lemma diagSizeRamseyNumber_def (k : ℕ) {W : Type*} (H : SimpleGraph W) :
    diagSizeRamseyNumber k H = multicolorSizeRamseyNumber (fun _ : Fin k ↦ H) := rfl

/-- Attainment of `SimpleGraph.multicolorSizeRamseyNumber` on `Fin N` for finite target graphs. -/
theorem exists_isEdgeRamsey_multicolorSizeRamseyNumber {ι : Type*} [Finite ι] {W : ι → Type*}
    [∀ i, Finite (W i)] (H : ∀ i, SimpleGraph (W i)) :
    ∃ (N : ℕ) (F : SimpleGraph (Fin N)),
      F.IsEdgeRamsey H ∧ F.edgeSet.ncard = multicolorSizeRamseyNumber H := by
  cases nonempty_fintype ι
  obtain ⟨N, hN⟩ := exists_top_isEdgeRamsey H
  rw [multicolorSizeRamseyNumber_def]
  exact Nat.sInf_mem (s := {m : ℕ | ∃ (N : ℕ) (F : SimpleGraph (Fin N)),
    F.IsEdgeRamsey H ∧ F.edgeSet.ncard = m}) ⟨_, N, ⊤, hN, rfl⟩

/-- Attainment of `SimpleGraph.diagSizeRamseyNumber` on `Fin N` for a finite target graph `H`. -/
theorem exists_isEdgeRamsey_diagSizeRamseyNumber (k : ℕ) {W : Type*} [Finite W]
    (H : SimpleGraph W) :
    ∃ (N : ℕ) (F : SimpleGraph (Fin N)),
      F.IsEdgeRamsey (fun _ : Fin k ↦ H) ∧ F.edgeSet.ncard = diagSizeRamseyNumber k H :=
  exists_isEdgeRamsey_multicolorSizeRamseyNumber (fun _ : Fin k ↦ H)

/-- Upper bound on `SimpleGraph.multicolorSizeRamseyNumber` from any finite host graph `F`. -/
theorem multicolorSizeRamseyNumber_le_ncard_edgeSet {V ι : Type*} [Finite V]
    {W : ι → Type*} {F : SimpleGraph V} {H : ∀ i, SimpleGraph (W i)} (hF : F.IsEdgeRamsey H) :
    multicolorSizeRamseyNumber H ≤ F.edgeSet.ncard := by
  cases nonempty_fintype V
  let e : F ≃g F.overFin rfl := F.overFinIso rfl
  rw [multicolorSizeRamseyNumber_def]
  exact Nat.sInf_le
    ⟨Fintype.card V, F.overFin rfl, e.isEdgeRamsey_iff.mp hF, e.ncard_edgeSet_eq'.symm⟩

/-- Upper bound on `SimpleGraph.diagSizeRamseyNumber` from any finite host graph `F`. -/
theorem diagSizeRamseyNumber_le_ncard_edgeSet {k : ℕ} {V W : Type*} [Finite V]
    {F : SimpleGraph V} {H : SimpleGraph W} (hF : F.IsEdgeRamsey (fun _ : Fin k ↦ H)) :
    diagSizeRamseyNumber k H ≤ F.edgeSet.ncard :=
  multicolorSizeRamseyNumber_le_ncard_edgeSet hF

/-- Upper threshold equivalence for `SimpleGraph.multicolorSizeRamseyNumber`. -/
@[simp, grind =]
theorem multicolorSizeRamseyNumber_le_iff {ι : Type*} [Finite ι] {W : ι → Type*}
    [∀ i, Finite (W i)] {H : ∀ i, SimpleGraph (W i)} {m : ℕ} :
    multicolorSizeRamseyNumber H ≤ m ↔
      ∃ (N : ℕ) (F : SimpleGraph (Fin N)), F.IsEdgeRamsey H ∧ F.edgeSet.ncard ≤ m := by
  refine ⟨fun hle ↦ ?_,
    fun ⟨_, _, hF, hle⟩ ↦ (multicolorSizeRamseyNumber_le_ncard_edgeSet hF).trans hle⟩
  obtain ⟨N, F, hF, hcard⟩ := exists_isEdgeRamsey_multicolorSizeRamseyNumber H
  exact ⟨N, F, hF, hcard ▸ hle⟩

/-- Upper threshold equivalence for `SimpleGraph.diagSizeRamseyNumber`. -/
@[simp, grind =]
theorem diagSizeRamseyNumber_le_iff {k : ℕ} {W : Type*} [Finite W] {H : SimpleGraph W} {m : ℕ} :
    diagSizeRamseyNumber k H ≤ m ↔
      ∃ (N : ℕ) (F : SimpleGraph (Fin N)),
        F.IsEdgeRamsey (fun _ : Fin k ↦ H) ∧ F.edgeSet.ncard ≤ m :=
  multicolorSizeRamseyNumber_le_iff

/-- Lower threshold equivalence for `SimpleGraph.multicolorSizeRamseyNumber`. -/
theorem le_multicolorSizeRamseyNumber_iff {ι : Type*} [Finite ι] {W : ι → Type*}
    [∀ i, Finite (W i)] {H : ∀ i, SimpleGraph (W i)} {m : ℕ} :
    m ≤ multicolorSizeRamseyNumber H ↔
      ∀ (N : ℕ) (F : SimpleGraph (Fin N)), F.IsEdgeRamsey H → m ≤ F.edgeSet.ncard := by
  refine ⟨fun hm _ _ hF ↦ hm.trans (multicolorSizeRamseyNumber_le_ncard_edgeSet hF), fun h ↦ ?_⟩
  obtain ⟨N, F, hF, hcard⟩ := exists_isEdgeRamsey_multicolorSizeRamseyNumber H
  exact hcard ▸ h N F hF

/-- Lower threshold equivalence for `SimpleGraph.diagSizeRamseyNumber`. -/
theorem le_diagSizeRamseyNumber_iff {k : ℕ} {W : Type*} [Finite W] {H : SimpleGraph W} {m : ℕ} :
    m ≤ diagSizeRamseyNumber k H ↔
      ∀ (N : ℕ) (F : SimpleGraph (Fin N)),
        F.IsEdgeRamsey (fun _ : Fin k ↦ H) → m ≤ F.edgeSet.ncard :=
  le_multicolorSizeRamseyNumber_iff

/-- Componentwise target-containment monotonicity of `SimpleGraph.multicolorSizeRamseyNumber`. -/
theorem multicolorSizeRamseyNumber_mono {ι : Type*} [Finite ι] {W₁ W₂ : ι → Type*}
    [∀ i, Finite (W₂ i)] {H₁ : ∀ i, SimpleGraph (W₁ i)} {H₂ : ∀ i, SimpleGraph (W₂ i)}
    (h : ∀ i, H₁ i ⊑ H₂ i) :
    multicolorSizeRamseyNumber H₁ ≤ multicolorSizeRamseyNumber H₂ := by
  obtain ⟨_, _, hF, hcard⟩ := exists_isEdgeRamsey_multicolorSizeRamseyNumber H₂
  exact hcard ▸ multicolorSizeRamseyNumber_le_ncard_edgeSet (hF.mono_target h)

/-- Subgraph/copy monotonicity of `SimpleGraph.diagSizeRamseyNumber`. -/
theorem diagSizeRamseyNumber_mono (k : ℕ) {W₁ W₂ : Type*} [Finite W₂]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (h : H₁ ⊑ H₂) :
    diagSizeRamseyNumber k H₁ ≤ diagSizeRamseyNumber k H₂ :=
  multicolorSizeRamseyNumber_mono (fun _ ↦ h)

/-- Invariance of `SimpleGraph.multicolorSizeRamseyNumber` under componentwise target graph
isomorphisms. -/
theorem multicolorSizeRamseyNumber_congr {ι : Type*} {W₁ W₂ : ι → Type*}
    {H₁ : ∀ i, SimpleGraph (W₁ i)} {H₂ : ∀ i, SimpleGraph (W₂ i)} (e : ∀ i, H₁ i ≃g H₂ i) :
    multicolorSizeRamseyNumber H₁ = multicolorSizeRamseyNumber H₂ := by
  rw [multicolorSizeRamseyNumber_def, multicolorSizeRamseyNumber_def]
  congr 1; ext m; simp_rw [isEdgeRamsey_iff_of_target_iso e]

/-- Invariance of `SimpleGraph.diagSizeRamseyNumber` under target graph isomorphism. -/
theorem diagSizeRamseyNumber_congr (k : ℕ) {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) :
    diagSizeRamseyNumber k H₁ = diagSizeRamseyNumber k H₂ :=
  multicolorSizeRamseyNumber_congr (fun _ ↦ e)

/-- Invariance of `SimpleGraph.multicolorSizeRamseyNumber` under reindexing the palette along an
equivalence `e : ι₁ ≃ ι₂`. -/
theorem multicolorSizeRamseyNumber_reindex {ι₁ ι₂ : Type*}
    (e : ι₁ ≃ ι₂) {W : ι₂ → Type*} (H : ∀ i, SimpleGraph (W i)) :
    multicolorSizeRamseyNumber (fun j ↦ H (e j)) = multicolorSizeRamseyNumber H := by
  rw [multicolorSizeRamseyNumber_def, multicolorSizeRamseyNumber_def]
  congr 1; ext m
  refine exists_congr fun N ↦ exists_congr fun F ↦ and_congr_left' ?_
  rw [isEdgeRamsey_iff, isEdgeRamsey_iff]
  refine ⟨fun h C ↦ ?_, fun h C ↦ ?_⟩
  · obtain ⟨j, hj⟩ := h (C.compRight e.symm)
    have hlg : (C.compRight e.symm).labelGraph j = C.labelGraph (e j) := by
      simpa using C.labelGraph_compRight_of_injective e.symm.injective (e j)
    exact ⟨e j, hlg ▸ hj⟩
  · obtain ⟨i, hi⟩ := h (C.compRight e)
    have hlg : (C.compRight e).labelGraph i = C.labelGraph (e.symm i) := by
      simpa using C.labelGraph_compRight_of_injective e.injective (e.symm i)
    refine ⟨e.symm i, ?_⟩
    rw [e.apply_symm_apply]
    exact hlg ▸ hi

/-- Consistency between `SimpleGraph.multicolorSizeRamseyNumber` over `Fin 2` via `Fin.cases` and
`SimpleGraph.sizeRamseyNumber₂`. -/
theorem multicolorSizeRamseyNumber_fin_two.{u} {W₀ W₁ : Type u}
    (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    multicolorSizeRamseyNumber
        (W := Fin.cases (motive := fun _ ↦ Type u) W₀ (fun _ : Fin 1 ↦ W₁))
        (Fin.cases H₀ (fun _ ↦ H₁)) =
      sizeRamseyNumber₂ H₀ H₁ := by
  rw [multicolorSizeRamseyNumber_def, sizeRamseyNumber₂_def]
  congr 1; ext m
  simp_rw [isEdgeRamsey_fin_two_iff]

/-- Exact two-color bridge: `diagSizeRamseyNumber 2 H = sizeRamseyNumber₂ H H`. -/
theorem diagSizeRamseyNumber_two {W : Type*} (H : SimpleGraph W) :
    diagSizeRamseyNumber 2 H = sizeRamseyNumber₂ H H := by
  rw [diagSizeRamseyNumber_def, multicolorSizeRamseyNumber_def, sizeRamseyNumber₂_def]
  congr 1; ext m
  refine exists_congr fun N ↦ exists_congr fun F ↦ and_congr_left' ?_
  rw [isEdgeRamsey_iff, isEdgeRamsey₂_iff]
  refine forall_congr' fun C ↦ ⟨fun ⟨i, hi⟩ ↦ by fin_cases i; exacts [Or.inl hi, Or.inr hi],
    fun h ↦ h.elim (⟨0, ·⟩) (⟨1, ·⟩)⟩

/-- Exact one-color evaluation: for any finite graph `H`, `diagSizeRamseyNumber 1 H` equals the
number of edges `H.edgeSet.ncard` of `H`. -/
@[simp]
theorem diagSizeRamseyNumber_one {W : Type*} [Finite W] (H : SimpleGraph W) :
    diagSizeRamseyNumber 1 H = H.edgeSet.ncard := by
  apply le_antisymm
  · refine diagSizeRamseyNumber_le_ncard_edgeSet (isEdgeRamsey_iff.mpr fun C ↦ ⟨0, ?_⟩)
    have hlg : C.labelGraph 0 = H := by
      ext x y
      rw [EdgeLabeling.labelGraph_adj]
      exact ⟨fun ⟨hadj, _⟩ ↦ hadj, fun hadj ↦ ⟨hadj, Subsingleton.elim _ 0⟩⟩
    rw [hlg]
    exact IsContained.rfl
  · refine le_diagSizeRamseyNumber_iff.mpr fun N F hF ↦ ?_
    obtain ⟨i, ⟨g⟩⟩ := isEdgeRamsey_iff.mp hF (fun _ ↦ 0)
    let g' : Copy H F := (Copy.ofLE _ _ (EdgeLabeling.labelGraph_le _)).comp g
    have hinj : Function.Injective g'.toHom.mapEdgeSet := by
      rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ heq
      apply Subtype.ext
      exact Sym2.map.injective g'.injective (congrArg Subtype.val heq)
    rw [Set.ncard_def, Set.ncard_def]
    exact Nat.card_le_card_of_injective g'.toHom.mapEdgeSet hinj

/-- Exact edgeless evaluation: for `1 ≤ k` and any finite vertex type `W`,
`diagSizeRamseyNumber k (⊥ : SimpleGraph W) = 0`. -/
theorem diagSizeRamseyNumber_bot {W : Type*} [Finite W] {k : ℕ} (hk : 1 ≤ k) :
    diagSizeRamseyNumber k (⊥ : SimpleGraph W) = 0 := by
  cases nonempty_fintype W
  apply Nat.eq_zero_of_le_zero
  have hR : (⊥ : SimpleGraph (Fin (Fintype.card W))).IsEdgeRamsey
      (fun _ : Fin k ↦ (⊥ : SimpleGraph W)) := by
    rw [isEdgeRamsey_iff]
    intro C
    let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
    exact ⟨⟨0, hk⟩, ⟨⟨⟨e, fun h ↦ False.elim h⟩, e.injective⟩⟩⟩
  refine (diagSizeRamseyNumber_le_ncard_edgeSet hR).trans ?_
  simp

end MulticolorSizeRamsey

/-! ### 2. Base Cases Under Standard Lean Axioms (`Δ = 0`, `t = 0`, and `Δ = 1`) -/

section BaseCases

/-- **Base case 1a under standard Lean axioms (edgeless containment)**: for `1 ≤ k`, `n : ℕ`, and
any labeling `c : (⊥ : SimpleGraph (Fin n)).EdgeLabeling (Fin k)`, color `⟨0, hk⟩` contains every
edgeless finite graph `H = ⊥` on at most `n` vertices. -/
theorem bot_fin_isContained_labelGraph_of_eq_bot {k n : ℕ} (hk : 1 ≤ k)
    (c : (⊥ : SimpleGraph (Fin n)).EdgeLabeling (Fin k))
    {V : Type*} [Finite V] {H : SimpleGraph V} (hcard : Nat.card V ≤ n) (hbot : H = ⊥) :
    H ⊑ c.labelGraph ⟨0, hk⟩ := by
  cases nonempty_fintype V
  rw [Nat.card_eq_fintype_card] at hcard
  let f : V ↪ Fin n := (Fintype.equivFin V).toEmbedding.trans (Fin.castLEEmb hcard)
  subst hbot
  exact ⟨⟨⟨f, fun h ↦ False.elim h⟩, f.injective⟩⟩

private lemma eq_bot_of_forall_ncard_neighborSet_le_zero {V : Type*} [Finite V]
    {H : SimpleGraph V} (hdeg : ∀ u : V, (H.neighborSet u).ncard ≤ 0) : H = ⊥ := by
  ext u v
  simp only [bot_adj, iff_false]
  intro huv
  have hpos : 0 < (H.neighborSet u).ncard :=
    (Set.ncard_pos (Set.toFinite (H.neighborSet u))).mpr ⟨v, huv⟩
  have hle := hdeg u
  omega

/-- **Base case 1 under standard Lean axioms (`Δ = 0` or `t = 0` edgeless universality)**: for
every `1 ≤ k` and `n : ℕ`, the edgeless graph `Γ = (⊥ : SimpleGraph (Fin n))` has `0` edges, vertex
degrees `0`, and satisfies that under every `Fin k`-edge-labeling `c`, color `⟨0, hk⟩`
simultaneously contains every finite graph `H` on at most `n` vertices having maximum degree `0` or
treewidth `0`. -/
theorem exists_edgeless_ramsey_host_of_maxDegree_zero_or_treewidth_zero.{u} (k n : ℕ)
    (hk : 1 ≤ k) :
    (⊥ : SimpleGraph (Fin n)).edgeSet.ncard = 0 ∧
    (∀ v : Fin n, ((⊥ : SimpleGraph (Fin n)).neighborSet v).ncard = 0) ∧
    ∀ c : (⊥ : SimpleGraph (Fin n)).EdgeLabeling (Fin k),
      ∀ {V : Type u} [Finite V] (H : SimpleGraph V),
        Nat.card V ≤ n →
        ((∀ u : V, (H.neighborSet u).ncard ≤ 0) ∨ H.treewidth ≤ 0) →
        H ⊑ c.labelGraph ⟨0, hk⟩ := by
  refine ⟨by simp, fun _ ↦ by simp, fun c {V} _ H hcard h0 ↦ ?_⟩
  have hbot : H = ⊥ := by
    rcases h0 with hdeg | htw
    · exact eq_bot_of_forall_ncard_neighborSet_le_zero hdeg
    · exact treewidth_eq_zero_iff.mp (Nat.eq_zero_of_le_zero htw)
  exact bot_fin_isContained_labelGraph_of_eq_bot hk c hcard hbot

/-- The matching graph on `Fin (2 * M)` consisting of `M` disjoint edges `{2 * j, 2 * j + 1}`. -/
private def matchingGraph (M : ℕ) : SimpleGraph (Fin (2 * M)) where
  Adj x y := x ≠ y ∧ x.1 / 2 = y.1 / 2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma matchingGraph_ncard_neighborSet_le_one {M : ℕ} (v : Fin (2 * M)) :
    ((matchingGraph M).neighborSet v).ncard ≤ 1 := by
  let w : Fin (2 * M) := ⟨2 * (v.1 / 2) + (1 - v.1 % 2), by omega⟩
  have hsub : (matchingGraph M).neighborSet v ⊆ {w} := by
    intro u hu
    obtain ⟨hne, hdiv⟩ : v ≠ u ∧ v.1 / 2 = u.1 / 2 := hu
    have hne_val : v.1 ≠ u.1 := fun h ↦ hne (Fin.ext h)
    rw [Set.mem_singleton_iff]
    apply Fin.ext
    change u.1 = 2 * (v.1 / 2) + (1 - v.1 % 2)
    omega
  exact (Set.ncard_le_ncard hsub).trans (by simp)

private lemma eq_of_adj_of_ncard_neighborSet_le_one {V : Type*} [Finite V] {H : SimpleGraph V}
    {u v x : V} (huv : H.Adj u v) (hux : H.Adj u x) (hdeg : (H.neighborSet u).ncard ≤ 1) :
    x = v := by
  have hsub : ({v, x} : Set V) ⊆ H.neighborSet u := fun z hz ↦ by
    rcases hz with rfl | rfl <;> assumption
  have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans hdeg
  by_contra hxv
  rw [Set.ncard_pair (Ne.symm hxv)] at hle; omega

private lemma ncard_neighborSet_induce_le_one {V : Type*} [Finite V] {H : SimpleGraph V}
    (T : Set V) (hdeg : ∀ u : V, (H.neighborSet u).ncard ≤ 1) (u : T) :
    ((H.induce T).neighborSet u).ncard ≤ 1 := by
  have himg : Subtype.val '' ((H.induce T).neighborSet u) ⊆ H.neighborSet u.1 := by
    rintro _ ⟨w, hw, rfl⟩; exact hw
  exact (Set.ncard_image_of_injective _ Subtype.coe_injective).symm ▸
    (Set.ncard_le_ncard himg (Set.toFinite _)).trans (hdeg u.1)

/-- Every finite graph `H` on at most `n` vertices with maximum degree at most `1` embeds into any
graph `G` containing `n` vertex-disjoint edges. -/
private lemma isContained_of_disjoint_edges_of_maxDegree_one :
    ∀ (n : ℕ) {W : Type*} {G : SimpleGraph W} (p : Fin n × Bool ↪ W),
      (∀ r : Fin n, G.Adj (p (r, false)) (p (r, true))) →
      ∀ {V : Type*} [Finite V] (H : SimpleGraph V),
        Nat.card V ≤ n → (∀ u : V, (H.neighborSet u).ncard ≤ 1) → H ⊑ G
  | 0, _, _, _, _, V, _, _, hcard, _ => by
    have hempty : IsEmpty V := Nat.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard) |>.resolve_right
      (not_infinite_iff_finite.mpr ‹Finite V›)
    exact ⟨⟨⟨hempty.elim, fun {x} ↦ hempty.elim x⟩, fun x ↦ hempty.elim x⟩⟩
  | n + 1, W, G, p, hp, V, _, H, hcard, hdeg => by
    classical
    cases nonempty_fintype V
    by_cases hneV : Nonempty V
    · obtain ⟨u₀⟩ := hneV
      let a₀ : W := p (Fin.last n, false)
      let b₀ : W := p (Fin.last n, true)
      have hab₀ : G.Adj a₀ b₀ := hp (Fin.last n)
      have hne_ab₀ : a₀ ≠ b₀ := G.ne_of_adj hab₀
      let S : Set W := {w : W | w ≠ a₀ ∧ w ≠ b₀}
      let p' : Fin n × Bool ↪ S :=
        { toFun := fun ⟨r, b⟩ ↦ ⟨p (r.castSucc, b),
            ⟨fun h ↦ Fin.castSucc_ne_last r (Prod.mk.inj (p.injective h)).1,
             fun h ↦ Fin.castSucc_ne_last r (Prod.mk.inj (p.injective h)).1⟩⟩
          inj' := fun x y hxy ↦ by
            have := p.injective (congrArg Subtype.val hxy)
            exact Prod.ext (Fin.castSucc_inj.mp (Prod.mk.inj this).1) (Prod.mk.inj this).2 }
      have hp' : ∀ r : Fin n, (G.induce S).Adj (p' (r, false)) (p' (r, true)) :=
        fun r ↦ hp r.castSucc
      by_cases hiso : (H.neighborSet u₀).Nonempty
      · obtain ⟨v₀, huv₀⟩ := hiso
        have hne_uv₀ : u₀ ≠ v₀ := H.ne_of_adj huv₀
        have honly_u₀ : ∀ {x : V}, H.Adj u₀ x → x = v₀ :=
          fun hux ↦ eq_of_adj_of_ncard_neighborSet_le_one huv₀ hux (hdeg u₀)
        have honly_v₀ : ∀ {x : V}, H.Adj v₀ x → x = u₀ :=
          fun hvx ↦ eq_of_adj_of_ncard_neighborSet_le_one huv₀.symm hvx (hdeg v₀)
        let T : Set V := {x : V | x ≠ u₀ ∧ x ≠ v₀}
        have hcardT : Nat.card T ≤ n := by
          rw [Nat.card_eq_fintype_card] at hcard ⊢
          have hmem : u₀ ∈ (Finset.univ.erase v₀ : Finset V) :=
            Finset.mem_erase.mpr ⟨hne_uv₀, Finset.mem_univ u₀⟩
          have heq : #(Finset.univ.filter (fun x : V ↦ x ≠ u₀ ∧ x ≠ v₀)) = Fintype.card T :=
            (Fintype.card_of_subtype _ (fun x ↦ by simp [T])).symm
          have hfilt : Finset.univ.filter (fun x : V ↦ x ≠ u₀ ∧ x ≠ v₀) =
              (Finset.univ.erase v₀).erase u₀ := by ext x; simp [and_comm]
          have : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨u₀, v₀, hne_uv₀⟩
          have h1 : Fintype.card T + 2 = Fintype.card V := by
            rw [← heq, hfilt, Finset.card_erase_of_mem hmem,
              Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ]; omega
          omega
        obtain ⟨f'⟩ := isContained_of_disjoint_edges_of_maxDegree_one n p' hp'
          (H.induce T) hcardT (ncard_neighborSet_induce_le_one T hdeg)
        let f : V → W := fun x ↦
          if hx0 : x = u₀ then a₀ else if hx1 : x = v₀ then b₀ else (f' ⟨x, ⟨hx0, hx1⟩⟩).1
        have hf_u₀ : f u₀ = a₀ := by simp [f]
        have hf_v₀ : f v₀ = b₀ := by simp [f, hne_uv₀.symm]
        have hf_ne {x : V} (hx0 : x ≠ u₀) (hx1 : x ≠ v₀) :
            f x = (f' ⟨x, ⟨hx0, hx1⟩⟩).1 := by simp [f, hx0, hx1]
        have hfinj : Function.Injective f := by
          intro x y hxy
          by_cases hx0 : x = u₀
          · by_cases hy0 : y = u₀
            · exact hx0.trans hy0.symm
            · by_cases hy1 : y = v₀
              · rw [hx0, hy1, hf_u₀, hf_v₀] at hxy; exact absurd hxy hne_ab₀
              · rw [hx0, hf_u₀, hf_ne hy0 hy1] at hxy
                exact absurd hxy.symm (f' ⟨y, ⟨hy0, hy1⟩⟩).2.1
          · by_cases hy0 : y = u₀
            · by_cases hx1 : x = v₀
              · rw [hx1, hy0, hf_v₀, hf_u₀] at hxy; exact absurd hxy.symm hne_ab₀
              · rw [hy0, hf_ne hx0 hx1, hf_u₀] at hxy
                exact absurd hxy (f' ⟨x, ⟨hx0, hx1⟩⟩).2.1
            · by_cases hx1 : x = v₀
              · by_cases hy1 : y = v₀
                · exact hx1.trans hy1.symm
                · rw [hx1, hf_v₀, hf_ne hy0 hy1] at hxy
                  exact absurd hxy.symm (f' ⟨y, ⟨hy0, hy1⟩⟩).2.2
              · by_cases hy1 : y = v₀
                · rw [hy1, hf_ne hx0 hx1, hf_v₀] at hxy
                  exact absurd hxy (f' ⟨x, ⟨hx0, hx1⟩⟩).2.2
                · rw [hf_ne hx0 hx1, hf_ne hy0 hy1] at hxy
                  exact congrArg Subtype.val (f'.injective (Subtype.ext hxy))
        refine ⟨⟨⟨f, fun {x y} hxy ↦ ?_⟩, hfinj⟩⟩
        by_cases hx0 : x = u₀
        · subst hx0; obtain rfl := honly_u₀ hxy
          simp only [f, ↓reduceDIte, hne_uv₀.symm]; exact hab₀
        · by_cases hx1 : x = v₀
          · subst hx1; obtain rfl := honly_v₀ hxy
            simp only [f, hx0, ↓reduceDIte]; exact hab₀.symm
          · have hy0 : y ≠ u₀ := fun h ↦ hx1 (honly_u₀ (h ▸ hxy.symm))
            have hy1 : y ≠ v₀ := fun h ↦ hx0 (honly_v₀ (h ▸ hxy.symm))
            simp only [f, hx0, hx1, hy0, hy1, ↓reduceDIte]
            exact f'.toHom.map_adj hxy
      · have hno_u₀ : ∀ {x : V}, ¬ H.Adj u₀ x := fun {x} hux ↦ hiso ⟨x, hux⟩
        let T : Set V := {x : V | x ≠ u₀}
        have hcardT : Nat.card T ≤ n := by
          rw [Nat.card_eq_fintype_card] at hcard ⊢
          have heq : #(Finset.univ.filter (fun x : V ↦ x ≠ u₀)) = Fintype.card T :=
            (Fintype.card_of_subtype _ (fun x ↦ by simp [T])).symm
          have hfilt : Finset.univ.filter (fun x : V ↦ x ≠ u₀) = Finset.univ.erase u₀ := by
            ext x; simp
          have : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u₀⟩
          have h1 : Fintype.card T + 1 = Fintype.card V := by
            rw [← heq, hfilt, Finset.card_erase_of_mem (Finset.mem_univ u₀), Finset.card_univ]
            omega
          omega
        obtain ⟨f'⟩ := isContained_of_disjoint_edges_of_maxDegree_one n p' hp'
          (H.induce T) hcardT (ncard_neighborSet_induce_le_one T hdeg)
        let f : V → W := fun x ↦ if hx : x = u₀ then a₀ else (f' ⟨x, hx⟩).1
        have hfinj : Function.Injective f := by
          intro x y hxy
          by_cases hx : x = u₀ <;> by_cases hy : y = u₀
          · exact hx.trans hy.symm
          · simp only [f, hx, hy, ↓reduceDIte] at hxy; exact absurd hxy.symm (f' ⟨y, hy⟩).2.1
          · simp only [f, hx, hy, ↓reduceDIte] at hxy; exact absurd hxy (f' ⟨x, hx⟩).2.1
          · simp only [f, hx, hy, ↓reduceDIte] at hxy
            exact congrArg Subtype.val (f'.injective (Subtype.ext hxy))
        refine ⟨⟨⟨f, fun {x y} hxy ↦ ?_⟩, hfinj⟩⟩
        have hx : x ≠ u₀ := fun h ↦ hno_u₀ (h ▸ hxy)
        have hy : y ≠ u₀ := fun h ↦ hno_u₀ (h ▸ hxy.symm)
        simp only [f, hx, hy, ↓reduceDIte]; exact f'.toHom.map_adj hxy
    · have hempty : IsEmpty V := not_nonempty_iff.mp hneV
      exact ⟨⟨⟨hempty.elim, fun {x} ↦ hempty.elim x⟩, fun x ↦ hempty.elim x⟩⟩

/-- **Base case 2 under standard Lean axioms (`Δ = 1` for all `k ≥ 1` and all `n : ℕ`)**: there
exists an explicit matching host graph `Γ` on `Fin (2 * k * n)` of maximum degree at most `1` and
at most `k * n` edges such that for every `Fin k`-edge-labeling `c` of `Γ`, some color `i : Fin k`
simultaneously contains every finite graph `H` on at most `n` vertices of maximum degree at most
`1`. -/
theorem exists_boundedDegree_ramsey_host_maxDegree_one.{u} (k n : ℕ) (hk : 1 ≤ k) :
    ∃ Γ : SimpleGraph (Fin (2 * (k * n))),
      (∀ v : Fin (2 * (k * n)), (Γ.neighborSet v).ncard ≤ 1) ∧
      Γ.edgeSet.ncard ≤ k * n ∧
      ∀ c : Γ.EdgeLabeling (Fin k), ∃ i : Fin k,
        ∀ {V : Type u} [Finite V] (H : SimpleGraph V),
          Nat.card V ≤ n →
          (∀ u : V, (H.neighborSet u).ncard ≤ 1) →
          H ⊑ c.labelGraph i := by
  let M : ℕ := k * n
  refine ⟨matchingGraph M, matchingGraph_ncard_neighborSet_le_one, ?_, fun c ↦ ?_⟩
  · have h2 := ncard_edgeSet_le_mul_of_ncard_neighborSet_le (matchingGraph M)
      matchingGraph_ncard_neighborSet_le_one
    omega
  · let e₀ : Fin M → Fin (2 * M) := fun j ↦ ⟨2 * j.1, by omega⟩
    let e₁ : Fin M → Fin (2 * M) := fun j ↦ ⟨2 * j.1 + 1, by omega⟩
    have hadj : ∀ j : Fin M, (matchingGraph M).Adj (e₀ j) (e₁ j) := fun j ↦ by
      refine ⟨fun h ↦ ?_, ?_⟩
      · have : 2 * j.1 = 2 * j.1 + 1 := congrArg Fin.val h
        omega
      · change (2 * j.1) / 2 = (2 * j.1 + 1) / 2
        omega
    let col : Fin M → Fin k := fun j ↦ c.get (e₀ j) (e₁ j) (hadj j)
    have hex : ∃ i : Fin k, n ≤ #(Finset.univ.filter (fun j : Fin M ↦ col j = i)) := by
      by_contra! hlt
      have hsum : ∑ i : Fin k, #(Finset.univ.filter (fun j : Fin M ↦ col j = i)) =
          #(Finset.univ : Finset (Fin M)) :=
        (Finset.card_eq_sum_card_fiberwise
          (f := col) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm
      rw [Finset.card_univ, Fintype.card_fin] at hsum
      by_cases hn : n = 0
      · exact absurd (hlt ⟨0, hk⟩) (by omega)
      · have hle : ∑ i : Fin k, #(Finset.univ.filter (fun j : Fin M ↦ col j = i)) ≤
            ∑ _i : Fin k, (n - 1) :=
          Finset.sum_le_sum fun i _ ↦ Nat.le_sub_one_of_lt (hlt i)
        rw [hsum, Finset.sum_const, Finset.card_fin, smul_eq_mul] at hle
        have hpos : 1 ≤ n := Nat.pos_of_ne_zero hn
        have hlt_mul : k * (n - 1) < k * n :=
          Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        exact absurd hle (not_le_of_gt hlt_mul)
    obtain ⟨i, hi⟩ := hex
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hi
    let embIdx : Fin n ↪ Fin M :=
      (S.equivFinOfCardEq hS_card).symm.toEmbedding.trans (Function.Embedding.subtype _)
    have hcol : ∀ r : Fin n, col (embIdx r) = i := fun r ↦ by
      have hmem : embIdx r ∈ S := (S.equivFinOfCardEq hS_card).symm r |>.2
      exact (Finset.mem_filter.mp (hS_sub hmem)).2
    let p : Fin n × Bool ↪ Fin (2 * M) :=
      { toFun := fun ⟨r, b⟩ ↦ if b then e₁ (embIdx r) else e₀ (embIdx r)
        inj' := by
          rintro ⟨r₁, b₁⟩ ⟨r₂, b₂⟩ heq
          cases b₁ <;> cases b₂
          · have hval : 2 * (embIdx r₁).1 = 2 * (embIdx r₂).1 := congrArg Fin.val heq
            have hr : r₁ = r₂ := embIdx.injective (Fin.ext (by omega))
            exact Prod.ext hr rfl
          · have hval : 2 * (embIdx r₁).1 = 2 * (embIdx r₂).1 + 1 := congrArg Fin.val heq
            omega
          · have hval : 2 * (embIdx r₁).1 + 1 = 2 * (embIdx r₂).1 := congrArg Fin.val heq
            omega
          · have hval : 2 * (embIdx r₁).1 + 1 = 2 * (embIdx r₂).1 + 1 := congrArg Fin.val heq
            have hr : r₁ = r₂ := embIdx.injective (Fin.ext (by omega))
            exact Prod.ext hr rfl }
    have hp : ∀ r : Fin n, (c.labelGraph i).Adj (p (r, false)) (p (r, true)) := fun r ↦
      (EdgeLabeling.labelGraph_adj (e₀ (embIdx r)) (e₁ (embIdx r))).mpr ⟨hadj (embIdx r), hcol r⟩
    exact ⟨i, fun {V} _ H hcard hdeg ↦
      isContained_of_disjoint_edges_of_maxDegree_one n p hp H hcard hdeg⟩

/-- **Linear size-Ramsey bound at `Δ = 1` under standard Lean axioms**: for `1 ≤ k` and every
finite graph `H` of maximum degree at most `1`, `diagSizeRamseyNumber k H ≤ k * Nat.card V`. -/
theorem diagSizeRamseyNumber_le_mul_of_maxDegree_one {k : ℕ} (hk : 1 ≤ k)
    {V : Type*} [Finite V] (H : SimpleGraph V) (hdeg : ∀ u : V, (H.neighborSet u).ncard ≤ 1) :
    diagSizeRamseyNumber k H ≤ k * Nat.card V := by
  obtain ⟨Γ, -, hedge, huniv⟩ := exists_boundedDegree_ramsey_host_maxDegree_one k (Nat.card V) hk
  have hR : Γ.IsEdgeRamsey (fun _ : Fin k ↦ H) :=
    isEdgeRamsey_iff.mpr fun c ↦ let ⟨i, hi⟩ := huniv c; ⟨i, hi H le_rfl hdeg⟩
  exact (diagSizeRamseyNumber_le_ncard_edgeSet hR).trans hedge

end BaseCases

/-! ### 3. Berger et al. Bounded-Treewidth Universal Host Theorem and Corollaries -/

section BergerBoundedTreewidthHost

/-- **Bounded-Degree Universal Ramsey Host for Graphs of Bounded Treewidth** (Berger, Kohayakawa,
Maesaka, Martins, Mendonça, Mota, and Parczyk 2021, *J. London Math. Soc.* (2) **103**(4),
1314–1332, Theorem 1 and Corollary 2): for all positive integers `k, Δ, t`, there exists a constant
`C ≥ 1` such that for every `n ≥ 1`, there exists a host graph `Γ` on `N ≤ C * n` vertices of
maximum degree at most `C` with the partition-universality property that under every `k`-coloring
`c` of the edges of `Γ`, some color class `c.labelGraph i` contains a copy of every graph `H` on at
most `n` vertices having maximum degree at most `Δ` and treewidth at most `t`. -/
theorem berger_boundedTreewidth_universal_host (k d t : ℕ)
    (hk : 1 ≤ k) (hd : 1 ≤ d) (ht : 1 ≤ t) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      ∃ (N : ℕ) (G_host : SimpleGraph (Fin N)),
        N ≤ C * n ∧
        (∀ v : Fin N, (G_host.neighborSet v).ncard ≤ C) ∧
        ∀ c : G_host.EdgeLabeling (Fin k), ∃ i : Fin k,
          ∀ (m : ℕ) (H : SimpleGraph (Fin m)),
            m ≤ n → (∀ u : Fin m, (H.neighborSet u).ncard ≤ d) → H.treewidth ≤ t →
            H ⊑ c.labelGraph i := by
  let w : ℕ := (4 * d ^ 2 + 2 * d) * (t + 1)
  let D : ℕ := d * w + 3
  have hw : 1 ≤ w := Nat.mul_pos (by nlinarith) (Nat.succ_pos t)
  have hD : 1 ≤ D := by omega
  obtain ⟨C, b, hC, _, hhost⟩ :=
    PaperLib.SimpleGraph.exists_resilient_ramsey_host_strongProdComplete k D w hk hD hw
  refine ⟨C, hC, fun n hn ↦ ?_⟩
  obtain ⟨N, G_host, -, hNC, hdegG, huniv⟩ := hhost n hn
  refine ⟨N, G_host, hNC, hdegG, fun c ↦ ?_⟩
  let W : Finset (Fin N) := Finset.univ
  have hW : b * (N - W.card) ≤ N := by simp [W]
  let c' : (G_host.induce (W : Set (Fin N))).EdgeLabeling (Fin k) :=
    EdgeLabeling.mk (fun x y hxy ↦ c.get x.val y.val hxy) (fun x y hxy ↦ by
      simp [EdgeLabeling.get, Sym2.eq_swap])
  obtain ⟨i, hi⟩ := huniv W hW c'
  refine ⟨i, fun m H hmn hdegH htwH ↦ ?_⟩
  by_cases hm0 : m = 0
  · subst hm0
    exact ⟨⟨⟨Fin.elim0, fun {a} ↦ a.elim0⟩, fun a ↦ a.elim0⟩⟩
  · have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
    obtain ⟨s, T, hs, hsm, hT, hdegT, hHsub⟩ :=
      PaperLib.SimpleGraph.exists_tree_strongProdComplete_embedding_of_treewidth_le
        hd ht hm H hdegH htwH
    have hTsub : (PaperLib.SimpleGraph.strongProdComplete T w).IsContained (c'.labelGraph i) :=
      hi s T hs (hsm.trans hmn) hT hdegT
    have hproj : (c'.labelGraph i).IsContained (c.labelGraph i) := by
      refine ⟨⟨⟨Subtype.val, fun {x y} hxy ↦ ?_⟩, Subtype.coe_injective⟩⟩
      rw [EdgeLabeling.labelGraph_adj] at hxy ⊢
      obtain ⟨hadj, hcol⟩ := hxy
      exact ⟨hadj, hcol⟩
    exact (hHsub.trans hTsub).trans hproj

/-- Universe-polymorphic bounded-degree Ramsey host corollary across all `(Δ, t, n : ℕ)` (handling
`Δ = 0`, `t = 0`, and `n = 0` via the edgeless base case under standard Lean axioms) together with
the quadratic-in-`C` linear edge bound `Γ.edgeSet.ncard ≤ C ^ 2 * n`. -/
theorem exists_boundedDegree_ramsey_host_of_treewidth_le.{u} (k Δ t : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ,
      ∃ (N : ℕ) (Γ : SimpleGraph (Fin N)),
        N ≤ C * n ∧
        (∀ v : Fin N, (Γ.neighborSet v).ncard ≤ C) ∧
        Γ.edgeSet.ncard ≤ C ^ 2 * n ∧
        ∀ c : Γ.EdgeLabeling (Fin k), ∃ i : Fin k,
          ∀ {V : Type u} [Finite V] (H : SimpleGraph V),
            Nat.card V ≤ n →
            (∀ u : V, (H.neighborSet u).ncard ≤ Δ) →
            H.treewidth ≤ t →
            H ⊑ c.labelGraph i := by
  by_cases h0 : Δ = 0 ∨ t = 0
  · refine ⟨1, le_rfl, fun n ↦ ⟨n, ⊥, by simp, fun _ ↦ by simp, by simp, fun c ↦ ⟨⟨0, hk⟩, ?_⟩⟩⟩
    intro V _ H hcard hdeg htw
    have h0' : (∀ u : V, (H.neighborSet u).ncard ≤ 0) ∨ H.treewidth ≤ 0 := by
      rcases h0 with rfl | rfl
      exacts [Or.inl hdeg, Or.inr htw]
    exact (exists_edgeless_ramsey_host_of_maxDegree_zero_or_treewidth_zero.{u} k n hk).2.2
      c H hcard h0'
  · push Not at h0
    obtain ⟨hΔ0, ht0⟩ := h0
    obtain ⟨C, hC, hhost⟩ := berger_boundedTreewidth_universal_host k Δ t hk
      (Nat.pos_of_ne_zero hΔ0) (Nat.pos_of_ne_zero ht0)
    refine ⟨C, hC, fun n ↦ ?_⟩
    by_cases hn : n = 0
    · subst hn
      refine ⟨0, ⊥, by simp, fun v ↦ v.elim0, by simp, fun c ↦ ⟨⟨0, hk⟩, ?_⟩⟩
      intro V _ H hcard _ _
      have hempty : IsEmpty V := Nat.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard) |>.resolve_right
        (not_infinite_iff_finite.mpr ‹Finite V›)
      exact ⟨⟨⟨hempty.elim, fun {x} ↦ hempty.elim x⟩, fun x ↦ hempty.elim x⟩⟩
    · obtain ⟨N, Γ, hN, hdegΓ, huniv⟩ := hhost n (Nat.pos_of_ne_zero hn)
      have hedge : Γ.edgeSet.ncard ≤ C ^ 2 * n := by
        have h2 := ncard_edgeSet_le_mul_of_ncard_neighborSet_le Γ hdegΓ
        have hNC : N * C ≤ C ^ 2 * n := by
          calc N * C ≤ (C * n) * C := Nat.mul_le_mul_right C hN
            _ = C ^ 2 * n := by ring
        omega
      refine ⟨N, Γ, hN, hdegΓ, hedge, fun c ↦ ?_⟩
      obtain ⟨i, hi⟩ := huniv c
      refine ⟨i, fun {V} _ H hcard hdegH htwH ↦ ?_⟩
      cases nonempty_fintype V
      let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
      let H' : SimpleGraph (Fin (Fintype.card V)) := H.comap e.symm
      let iso : H ≃g H' :=
        { toEquiv := e
          map_rel_iff' := by
            intro a b
            change H.Adj (e.symm (e a)) (e.symm (e b)) ↔ H.Adj a b
            simp }
      have hm : Fintype.card V ≤ n := by rwa [← Nat.card_eq_fintype_card]
      have hdegH' : ∀ u : Fin (Fintype.card V), (H'.neighborSet u).ncard ≤ Δ := fun u ↦ by
        have heq := iso.ncard_neighborSet_eq (e.symm u)
        rw [show iso (e.symm u) = u from e.apply_symm_apply u] at heq
        exact heq ▸ hdegH (e.symm u)
      have htwH' : H'.treewidth ≤ t := iso.treewidth_eq ▸ htwH
      exact iso.isContained.trans (hi (Fintype.card V) H' hm hdegH' htwH')

/-- `[Fintype]` / `maxDegree` version of `exists_boundedDegree_ramsey_host_of_treewidth_le`: for
`1 ≤ k` and any `Δ, t : ℕ`, produces a bounded-degree host `Γ` universal in one color for all
finite graphs `H` with `Fintype.card V ≤ n`, `H.maxDegree ≤ Δ`, and `H.treewidth ≤ t`. -/
theorem exists_boundedDegree_ramsey_host_fintype.{u} (k Δ t : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ,
      ∃ (N : ℕ) (Γ : SimpleGraph (Fin N)),
        N ≤ C * n ∧
        (∀ v : Fin N, (Γ.neighborSet v).ncard ≤ C) ∧
        Γ.edgeSet.ncard ≤ C ^ 2 * n ∧
        ∀ c : Γ.EdgeLabeling (Fin k), ∃ i : Fin k,
          ∀ {V : Type u} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj],
            Fintype.card V ≤ n →
            H.maxDegree ≤ Δ →
            H.treewidth ≤ t →
            H ⊑ c.labelGraph i := by
  obtain ⟨C, hC, hhost⟩ := exists_boundedDegree_ramsey_host_of_treewidth_le.{u} k Δ t hk
  refine ⟨C, hC, fun n ↦ ?_⟩
  obtain ⟨N, Γ, hN, hdegΓ, hedgeΓ, huniv⟩ := hhost n
  refine ⟨N, Γ, hN, hdegΓ, hedgeΓ, fun c ↦ ?_⟩
  obtain ⟨i, hi⟩ := huniv c
  refine ⟨i, fun {V} _ H _ hcard hmax htw ↦
    hi H (by rwa [Nat.card_eq_fintype_card]) (fun u ↦ ?_) htw⟩
  rw [H.ncard_neighborSet u]
  exact (H.degree_le_maxDegree u).trans hmax

/-- **Linear `k`-color size-Ramsey number of bounded-degree, bounded-treewidth graphs**
(Berger et al. 2021, Corollary 2): for every `1 ≤ k` and any `Δ, t : ℕ`, there exists `C ≥ 1` such
that every finite simple graph `H` of maximum degree at most `Δ` and treewidth at most `t`
satisfies `diagSizeRamseyNumber k H ≤ C * Nat.card V`. -/
theorem diagSizeRamseyNumber_le_linear_of_treewidth_le.{u} (k Δ t : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ {V : Type u} [Finite V] (H : SimpleGraph V),
        (∀ u : V, (H.neighborSet u).ncard ≤ Δ) →
        H.treewidth ≤ t →
        diagSizeRamseyNumber k H ≤ C * Nat.card V := by
  obtain ⟨C₀, hC₀, hhost⟩ := exists_boundedDegree_ramsey_host_of_treewidth_le.{u} k Δ t hk
  refine ⟨C₀ ^ 2, Nat.one_le_pow 2 C₀ hC₀, fun {V} _ H hdeg htw ↦ ?_⟩
  obtain ⟨N, Γ, -, -, hedge, huniv⟩ := hhost (Nat.card V)
  have hR : Γ.IsEdgeRamsey (fun _ : Fin k ↦ H) :=
    isEdgeRamsey_iff.mpr fun c ↦ let ⟨i, hi⟩ := huniv c; ⟨i, hi H le_rfl hdeg htw⟩
  exact (diagSizeRamseyNumber_le_ncard_edgeSet hR).trans hedge

/-- `[Fintype]` / `maxDegree` formulation of `diagSizeRamseyNumber_le_linear_of_treewidth_le`. -/
theorem diagSizeRamseyNumber_le_linear_of_maxDegree_le.{u} (k Δ t : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ {V : Type u} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj],
        H.maxDegree ≤ Δ →
        H.treewidth ≤ t →
        diagSizeRamseyNumber k H ≤ C * Fintype.card V := by
  obtain ⟨C, hC, hlin⟩ := diagSizeRamseyNumber_le_linear_of_treewidth_le.{u} k Δ t hk
  refine ⟨C, hC, fun {V} _ H _ hmax htw ↦ ?_⟩
  rw [← Nat.card_eq_fintype_card]
  refine hlin H (fun u ↦ ?_) htw
  rw [H.ncard_neighborSet u]
  exact (H.degree_le_maxDegree u).trans hmax

end BergerBoundedTreewidthHost

/-! ### 4. Hypothesis-Sharpness Counterexamples Under Standard Lean Axioms -/

section HypothesisSharpness

/-- Every double star `doubleStar m n` is acyclic and therefore has treewidth at most `1`. -/
theorem treewidth_doubleStar_le_one (m n : ℕ) : (doubleStar m n).treewidth ≤ 1 :=
  treewidth_le_one_iff_isAcyclic.mpr (isTree_doubleStar m n).isAcyclic

/-- Every double star `doubleStar m n` has treewidth exactly `1`. -/
@[simp]
theorem treewidth_doubleStar (m n : ℕ) : (doubleStar m n).treewidth = 1 := by
  refine treewidth_eq_one_iff.mpr ⟨(isTree_doubleStar m n).isAcyclic, fun hbot ↦ ?_⟩
  have hadj : (doubleStar m n).Adj (.inl none) (.inr none) := by simp
  rw [hbot] at hadj
  exact hadj

private lemma degree_le_of_copy' {W V : Type*} [Fintype W] [Fintype V]
    {H : SimpleGraph W} {G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj]
    (f : Copy H G) (w : W) : H.degree w ≤ G.degree (f w) := by
  classical
  have hsub : (H.neighborFinset w).image f ⊆ G.neighborFinset (f w) := fun v hv ↦ by
    rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
    exact (mem_neighborFinset G _ _).mpr (f.toHom.map_adj ((mem_neighborFinset H _ _).mp hx))
  calc H.degree w
      = #(H.neighborFinset w) := (card_neighborFinset_eq_degree H w).symm
    _ = #((H.neighborFinset w).image f) := (Finset.card_image_of_injective _ f.injective).symm
    _ ≤ #(G.neighborFinset (f w)) := Finset.card_le_card hsub
    _ = G.degree (f w) := card_neighborFinset_eq_degree G (f w)

/-- **Sharpness 1a under standard Lean axioms (quadratic two-color size-Ramsey lower bound on
double stars)**: for every `m : ℕ`, `(m + 1) ^ 2 ≤ diagSizeRamseyNumber 2 (doubleStar m m)`,
whereas `doubleStar m m` is a tree (`treewidth = 1`) on `2 * m + 2` vertices. -/
theorem sq_le_diagSizeRamseyNumber_doubleStar (m : ℕ) :
    (m + 1) ^ 2 ≤ diagSizeRamseyNumber 2 (doubleStar m m) := by
  rw [diagSizeRamseyNumber_two]
  refine le_sizeRamseyNumber₂_of_forall_card_edgeFinset fun N F _ hF ↦ ?_
  by_contra! hlt
  let U : Finset (Fin N) := Finset.univ.filter (fun v ↦ m + 1 ≤ F.degree v)
  have hU_lt : #U < 2 * m + 2 := by
    by_contra! hU_ge
    have hsum : #U * (m + 1) ≤ 2 * #F.edgeFinset := by
      calc #U * (m + 1)
          = ∑ _v ∈ U, (m + 1) := by simp
        _ ≤ ∑ v ∈ U, F.degree v := Finset.sum_le_sum fun v hv ↦ (Finset.mem_filter.mp hv).2
        _ ≤ ∑ v : Fin N, F.degree v :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        _ = 2 * #F.edgeFinset := F.sum_degrees_eq_twice_card_edges
    have hsq : 2 * (m + 1) ^ 2 ≤ #U * (m + 1) := by
      calc 2 * (m + 1) ^ 2
          = (2 * m + 2) * (m + 1) := by ring
        _ ≤ #U * (m + 1) := Nat.mul_le_mul_right (m + 1) hU_ge
    omega
  let C : F.EdgeLabeling (Fin 2) :=
    EdgeLabeling.mk (fun x y _ ↦ if x ∈ U ∧ y ∈ U then 0 else 1)
      (fun x y _ ↦ by simp only [and_comm])
  rcases isEdgeRamsey₂_iff.mp hF C with h0 | h1
  · obtain ⟨φ⟩ := h0
    have hmemU : ∀ x : Option (Fin m) ⊕ Option (Fin m), φ x ∈ U := fun x ↦ by
      have ⟨y, hxy⟩ : ∃ y : Option (Fin m) ⊕ Option (Fin m), (doubleStar m m).Adj x y := by
        rcases x with (_ | i) | (_ | j)
        exacts [⟨.inr none, by simp⟩, ⟨.inl none, by simp⟩,
          ⟨.inl none, by simp⟩, ⟨.inr none, by simp⟩]
      obtain ⟨hFadj, hcol⟩ := (EdgeLabeling.labelGraph_adj (φ x) (φ y)).mp (φ.toHom.map_adj hxy)
      change C.get (φ x) (φ y) hFadj = 0 at hcol
      rw [EdgeLabeling.get_mk] at hcol
      by_cases h : φ x ∈ U ∧ φ y ∈ U
      · exact h.1
      · simp only [C, h, ↓reduceIte, one_ne_zero] at hcol
    have hsub : Finset.univ.image φ ⊆ U := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨x, -, rfl⟩
      exact hmemU x
    have hcard_dom : #(Finset.univ : Finset (Option (Fin m) ⊕ Option (Fin m))) = 2 * m + 2 := by
      simp [Fintype.card_sum, Fintype.card_option]
      omega
    have hle : 2 * m + 2 ≤ #U := by
      calc 2 * m + 2
          = #(Finset.univ : Finset (Option (Fin m) ⊕ Option (Fin m))) := hcard_dom.symm
        _ = #(Finset.univ.image φ) := (Finset.card_image_of_injective _ φ.injective).symm
        _ ≤ #U := Finset.card_le_card hsub
    omega
  · obtain ⟨φ⟩ := h1
    let φF : Copy (doubleStar m m) F := (Copy.ofLE _ _ C.labelGraph_le).comp φ
    have hdeg_l : m + 1 ≤ F.degree (φ (.inl none)) :=
      (degree_doubleStar_inl_none m m).symm ▸ degree_le_of_copy' φF (.inl none)
    have hdeg_r : m + 1 ≤ F.degree (φ (.inr none)) :=
      (degree_doubleStar_inr_none m m).symm ▸ degree_le_of_copy' φF (.inr none)
    have hlU : φ (.inl none) ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg_l⟩
    have hrU : φ (.inr none) ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg_r⟩
    have hadj1 : (C.labelGraph 1).Adj (φ (.inl none)) (φ (.inr none)) :=
      φ.toHom.map_adj (by simp)
    obtain ⟨hFadj, hcol⟩ := (EdgeLabeling.labelGraph_adj _ _).mp hadj1
    change C.get (φ (.inl none)) (φ (.inr none)) hFadj = 1 at hcol
    rw [EdgeLabeling.get_mk] at hcol
    simp [hlU, hrU] at hcol

/-- **Sharpness 1b under standard Lean axioms (bounded maximum degree `Δ` is essential even at
`t = 1, k = 2`)**: no constant `C : ℕ` satisfies `diagSizeRamseyNumber 2 H ≤ C * Nat.card V` across
all finite graphs `H` of treewidth at most `1`. -/
theorem not_exists_linear_diagSizeRamseyNumber_of_treewidth_le_one.{u} :
    ¬ ∃ C : ℕ, ∀ {V : Type u} [Finite V] (H : SimpleGraph V),
        H.treewidth ≤ 1 → diagSizeRamseyNumber 2 H ≤ C * Nat.card V := by
  rintro ⟨C, hlin⟩
  let m : ℕ := 2 * C + 1
  let W := ULift.{u} (Option (Fin m) ⊕ Option (Fin m))
  let H : SimpleGraph W := (doubleStar m m).comap ULift.down
  let iso : H ≃g doubleStar m m := { toEquiv := Equiv.ulift, map_rel_iff' := Iff.rfl }
  have htw : H.treewidth ≤ 1 := iso.treewidth_eq.symm ▸ treewidth_doubleStar_le_one m m
  have hle : diagSizeRamseyNumber 2 (doubleStar m m) ≤ C * Nat.card W :=
    diagSizeRamseyNumber_congr 2 iso.symm ▸ hlin H htw
  have hcard : Nat.card W = 2 * m + 2 := by
    simp [W, Nat.card_eq_fintype_card, Fintype.card_ulift, Fintype.card_sum, Fintype.card_option]
    omega
  have hsq : (m + 1) ^ 2 ≤ C * (2 * m + 2) :=
    (sq_le_diagSizeRamseyNumber_doubleStar m).trans (hcard ▸ hle)
  have hcontra : C * (2 * m + 2) < (m + 1) ^ 2 := by
    calc C * (2 * (2 * C + 1) + 2)
        = 4 * C ^ 2 + 4 * C := by ring
      _ < 4 * C ^ 2 + 8 * C + 4 := by omega
      _ = (2 * C + 1 + 1) ^ 2 := by ring
  omega

/-- **Sharpness 2a under standard Lean axioms (`k ≥ 1` necessity for edgeless hosts)**: at `k = 0`,
the edgeless graph `⊥ : SimpleGraph V` admits an `EdgeLabeling (Fin 0)`, so no property of the form
`∀ c : (⊥ : SimpleGraph V).EdgeLabeling (Fin 0), ∃ i : Fin 0, P c i` can hold. -/
theorem not_forall_edgeLabeling_fin_zero_bot {V : Type*}
    (P : (⊥ : SimpleGraph V).EdgeLabeling (Fin 0) → Fin 0 → Prop) :
    ¬ ∀ c : (⊥ : SimpleGraph V).EdgeLabeling (Fin 0), ∃ i : Fin 0, P c i := by
  intro h
  obtain ⟨i, -⟩ := h (fun e ↦ False.elim (by simpa using e.2))
  exact i.elim0

/-- Over the empty palette `Fin 0`, a host graph `G` is edge-Ramsey for `H` if and only if `G` has
at least one edge (`G ≠ ⊥`). -/
theorem isEdgeRamsey_fin_zero_iff {V : Type*} {W : Fin 0 → Type*} {G : SimpleGraph V}
    {H : ∀ i : Fin 0, SimpleGraph (W i)} :
    G.IsEdgeRamsey H ↔ G ≠ ⊥ := by
  rw [isEdgeRamsey_iff]
  refine ⟨fun h hbot ↦ ?_, fun hne C ↦ ?_⟩
  · subst hbot
    exact not_forall_edgeLabeling_fin_zero_bot (fun C i ↦ H i ⊑ C.labelGraph i) h
  · have ⟨u, v, huv⟩ : ∃ u v : V, G.Adj u v := by
      by_contra! h0
      exact hne (SimpleGraph.ext (funext fun u ↦ funext fun v ↦ propext ⟨h0 u v, False.elim⟩))
    exact (C ⟨s(u, v), huv⟩).elim0

/-- At `k = 0`, `diagSizeRamseyNumber 0 H = 1` for every simple graph `H` (requiring at least one
host edge to rule out the empty `Fin 0`-coloring, in contrast to `diagSizeRamseyNumber_bot` for
`1 ≤ k`). -/
@[simp]
theorem diagSizeRamseyNumber_zero {W : Type*} (H : SimpleGraph W) :
    diagSizeRamseyNumber 0 H = 1 := by
  rw [diagSizeRamseyNumber_def, multicolorSizeRamseyNumber_def]
  have htop : (⊤ : SimpleGraph (Fin 2)) ≠ ⊥ := fun h ↦ by
    have hadj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
    rw [h] at hadj; exact hadj
  have hcard2 : (⊤ : SimpleGraph (Fin 2)).edgeSet.ncard = 1 := by
    rw [ncard_edgeSet_eq_card_edgeFinset]; decide
  apply le_antisymm
  · exact Nat.sInf_le ⟨2, ⊤, isEdgeRamsey_fin_zero_iff.mpr htop, hcard2⟩
  · refine le_csInf ⟨1, 2, ⊤, isEdgeRamsey_fin_zero_iff.mpr htop, hcard2⟩ ?_
    rintro m ⟨N, F, hF, rfl⟩
    have hne : F ≠ ⊥ := isEdgeRamsey_fin_zero_iff.mp hF
    have ⟨u, v, huv⟩ : ∃ u v : Fin N, F.Adj u v := by
      by_contra! h0
      exact hne (SimpleGraph.ext (funext fun u ↦ funext fun v ↦ propext ⟨h0 u v, False.elim⟩))
    exact (Set.ncard_pos (Set.toFinite F.edgeSet)).mpr ⟨s(u, v), huv⟩

/-- **Sharpness 2b under standard Lean axioms (`k ≥ 1` necessity in
`diagSizeRamseyNumber_le_linear_of_treewidth_le`)**: at `k = 0`, no constant `C : ℕ` bounds
`diagSizeRamseyNumber 0 H` by `C * Nat.card V` even for `Δ = 0` and `t = 0` (witnessed on an empty
vertex type). -/
theorem not_exists_linear_diagSizeRamseyNumber_zero.{u} :
    ¬ ∃ C : ℕ, ∀ {V : Type u} [Finite V] (H : SimpleGraph V),
        (∀ u : V, (H.neighborSet u).ncard ≤ 0) →
        H.treewidth ≤ 0 →
        diagSizeRamseyNumber 0 H ≤ C * Nat.card V := by
  rintro ⟨C, hlin⟩
  have hle := hlin (⊥ : SimpleGraph (ULift.{u} (Fin 0))) (fun u ↦ u.down.elim0)
    (by simp [treewidth_bot])
  simp at hle

/-- **Sharpness 2c under standard Lean axioms (clique treewidth and Chvátal's formula)**: the
complete graph `completeGraph (Fin (t + 1))` has treewidth `t` and two-color diagonal size-Ramsey
number `(cliqueRamsey (t + 1) (t + 1)).choose 2`. -/
theorem diagSizeRamseyNumber_two_completeGraph_fin (t : ℕ) :
    diagSizeRamseyNumber 2 (completeGraph (Fin (t + 1))) =
      (cliqueRamsey (t + 1) (t + 1)).choose 2 := by
  rw [diagSizeRamseyNumber_two]
  exact sizeRamseyNumber₂_top_top_eq_choose (t + 1) (t + 1)

/-- **Sharpness 2d under standard Lean axioms (exponential size-Ramsey growth in treewidth `t`)**:
for every `2 ≤ t`, `completeGraph (Fin (t + 1))` has order `t + 1`, maximum degree `t`, and
treewidth `t`, yet its two-color diagonal size-Ramsey number is at least
`(2 ^ ((t + 1) / 2) + 1).choose 2`. -/
theorem choose_two_pow_le_diagSizeRamseyNumber_completeGraph_fin {t : ℕ} (ht : 2 ≤ t) :
    (completeGraph (Fin (t + 1))).treewidth = t ∧
      (2 ^ ((t + 1) / 2) + 1).choose 2 ≤
        diagSizeRamseyNumber 2 (completeGraph (Fin (t + 1))) := by
  refine ⟨by simp [treewidth_completeGraph_fin], ?_⟩
  rw [diagSizeRamseyNumber_two_completeGraph_fin]
  have hlt : 2 ^ ((t + 1) / 2) < cliqueRamsey (t + 1) (t + 1) :=
    two_pow_div_two_lt_cliqueRamsey (by omega)
  exact Nat.choose_le_choose 2 hlt

end HypothesisSharpness

end SimpleGraph
