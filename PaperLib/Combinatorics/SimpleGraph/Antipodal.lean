module

public import PaperLib.Combinatorics.SimpleGraph.DistanceRegular
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Antipodal Distance-Regular Graphs, Taylor Graphs, and Hadamard Graphs

This module develops antipodal distance-regular graphs and their canonical diameter-$3$ and
diameter-$4$ realizations on top of `PaperLib.Combinatorics.SimpleGraph.DistanceRegular`:

1. **Antipodality and imprimitivity**: `SimpleGraph.antipodalRel`, `SimpleGraph.IsAntipodal`,
   `SimpleGraph.IsAntipodal.isImprimitive`, `SimpleGraph.antipodalFiberFinset`, and the
   distance-regular sphere-size recurrence
   `SimpleGraph.IsDistanceRegular.card_distSphereFinset_mul_bVal`.
2. **Taylor graphs and antipodal double covers of complete graphs**:
   `SimpleGraph.IsTaylorGraphWith`, `SimpleGraph.IsAntipodalDoubleCoverOfComplete` (defined
   geometrically without baking in the Taylor intersection-array identities), and the equivalence
   `SimpleGraph.isAntipodalDoubleCoverOfComplete_iff_isTaylorGraph` together with antipodality and
   imprimitivity of every Taylor graph.
3. **Hadamard graphs**: `SimpleGraph.IsHadamardGraph`, diameter-$4$ intersection array
   $(n, n - 1, n / 2, 1; 1, n / 2, n - 1, n)$ on $4n$ vertices, and antipodality/imprimitivity.
4. **Non-vacuity and sharpness witnesses (`[Nontrivial]` carriers)**: the $3$-cube $Q_3$
   (Taylor graph with $k = 3, \mu = 2$, antipodal, imprimitive), the $4$-cycle $C_4$ (antipodal of
   diameter $2$), the $3$-clique $K_3$ (not antipodal, primitive), and `⊥ : SimpleGraph (Fin 3)`
   (disconnected, not antipodal).

## Main declarations

- `SimpleGraph.antipodalRel`, `SimpleGraph.IsAntipodal`, `SimpleGraph.IsAntipodal.isImprimitive`,
  `SimpleGraph.antipodalFiberFinset`,
  `SimpleGraph.IsDistanceRegular.card_distSphereFinset_one`,
  `SimpleGraph.IsDistanceRegular.card_distSphereFinset_mul_bVal`,
  `SimpleGraph.Connected.sum_card_distSphereFinset`,
  `SimpleGraph.IsDistanceRegular.antipodal_diam3_params`
- `SimpleGraph.IsTaylorGraphWith`, `SimpleGraph.IsAntipodalDoubleCoverOfComplete`,
  `SimpleGraph.IsTaylorGraphWith.isAntipodalDoubleCoverOfComplete`,
  `SimpleGraph.IsAntipodalDoubleCoverOfComplete.isTaylorGraph`,
  `SimpleGraph.isAntipodalDoubleCoverOfComplete_iff_isTaylorGraph`,
  `SimpleGraph.IsTaylorGraphWith.isAntipodal`, `SimpleGraph.IsTaylorGraphWith.isImprimitive`
- `SimpleGraph.IsHadamardGraph`, `SimpleGraph.IsHadamardGraph.isAntipodal`,
  `SimpleGraph.IsHadamardGraph.isImprimitive`
- `SimpleGraph.cubeThreeGraph`, `SimpleGraph.cubeThreeArray`,
  `SimpleGraph.isTaylorGraph_cubeThreeGraph`,
  `SimpleGraph.isAntipodal_cycleGraph_four`, `SimpleGraph.not_isAntipodal_top_fin_three`,
  `SimpleGraph.not_isAntipodal_bot_fin_three`
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Antipodal Relations, Antipodal Graphs, and Sphere Recurrences -/

section Antipodal

variable {V W : Type*}

/-- The antipodal relation on a simple graph `G`: two vertices are antipodally related when they
coincide or lie at distance `G.diam` (via `G.edist` to avoid disconnected `dist = 0` artifacts). -/
def antipodalRel (G : SimpleGraph V) (u v : V) : Prop :=
  u = v ∨ G.edist u v = G.diam

/-- Definitional expansion of `SimpleGraph.antipodalRel`. -/
theorem antipodalRel_def (G : SimpleGraph V) (u v : V) :
    G.antipodalRel u v ↔ u = v ∨ G.edist u v = G.diam := Iff.rfl

/-- Reflexivity of `SimpleGraph.antipodalRel`. -/
@[simp] theorem antipodalRel_refl (G : SimpleGraph V) (u : V) : G.antipodalRel u u :=
  Or.inl rfl

/-- Symmetry of `SimpleGraph.antipodalRel`. -/
theorem antipodalRel_symm {G : SimpleGraph V} {u v : V} (h : G.antipodalRel u v) :
    G.antipodalRel v u := by
  rcases h with rfl | hd
  · exact Or.inl rfl
  · exact Or.inr (by rwa [edist_comm])

/-- On a connected graph, `G.antipodalRel u v` holds iff `u = v ∨ G.dist u v = G.diam`. -/
theorem Connected.antipodalRel_iff {G : SimpleGraph V} (hG : G.Connected) {u v : V} :
    G.antipodalRel u v ↔ u = v ∨ G.dist u v = G.diam := by
  rw [antipodalRel_def, ← (hG u v).coe_dist_eq_edist, Nat.cast_inj]

/-- A simple graph `G` is *antipodal* if it is connected, has diameter `G.diam ≥ 2`, and the
antipodal relation `G.antipodalRel` is an equivalence relation on `V` (equivalently, transitive on
`V`, meaning the distance-`G.diam` graph is a disjoint union of cliques of size `≥ 2`). -/
def IsAntipodal (G : SimpleGraph V) : Prop :=
  G.Connected ∧ 2 ≤ G.diam ∧ Equivalence G.antipodalRel

/-- Definitional expansion of `SimpleGraph.IsAntipodal`. -/
theorem isAntipodal_def (G : SimpleGraph V) :
    G.IsAntipodal ↔ G.Connected ∧ 2 ≤ G.diam ∧ Equivalence G.antipodalRel := Iff.rfl

/-- Equivalence characterization of `IsAntipodal`: connectedness, diameter `≥ 2`, and transitivity
of `antipodalRel`. -/
theorem isAntipodal_iff_transitive (G : SimpleGraph V) :
    G.IsAntipodal ↔
      G.Connected ∧ 2 ≤ G.diam ∧
        ∀ ⦃u v w : V⦄, G.antipodalRel u v → G.antipodalRel v w → G.antipodalRel u w := by
  refine ⟨fun ⟨hc, hd, heq⟩ ↦ ⟨hc, hd, fun _ _ _ h₁ h₂ ↦ heq.trans h₁ h₂⟩,
    fun ⟨hc, hd, htr⟩ ↦ ⟨hc, hd, ⟨G.antipodalRel_refl, fun h ↦ G.antipodalRel_symm h,
      fun h₁ h₂ ↦ htr h₁ h₂⟩⟩⟩

/-- Connectedness of an antipodal graph. -/
theorem IsAntipodal.connected {G : SimpleGraph V} (hG : G.IsAntipodal) : G.Connected := hG.1

/-- Diameter bound `2 ≤ G.diam` of an antipodal graph. -/
theorem IsAntipodal.two_le_diam {G : SimpleGraph V} (hG : G.IsAntipodal) : 2 ≤ G.diam := hG.2.1

/-- Equivalence property of `antipodalRel` on an antipodal graph. -/
theorem IsAntipodal.equivalence {G : SimpleGraph V} (hG : G.IsAntipodal) :
    Equivalence G.antipodalRel := hG.2.2

/-- Graph isomorphisms preserve `antipodalRel`. -/
theorem Iso.antipodalRel_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) (u v : V) :
    H.antipodalRel (φ u) (φ v) ↔ G.antipodalRel u v := by
  simp [antipodalRel_def, φ.edist_eq, φ.diam_eq]

/-- Graph isomorphisms preserve `IsAntipodal`. -/
theorem Iso.isAntipodal_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    G.IsAntipodal ↔ H.IsAntipodal := by
  rw [isAntipodal_iff_transitive, isAntipodal_iff_transitive, φ.connected_iff, φ.diam_eq]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h u v w huv hvw ↦ ?_,
    fun h u v w huv hvw ↦ ?_⟩
  · have h' := h ((φ.antipodalRel_iff (φ.symm u) (φ.symm v)).mp (by simpa using huv))
      ((φ.antipodalRel_iff (φ.symm v) (φ.symm w)).mp (by simpa using hvw))
    simpa using (φ.antipodalRel_iff (φ.symm u) (φ.symm w)).mpr h'
  · exact (φ.antipodalRel_iff u w).mp
      (h ((φ.antipodalRel_iff u v).mpr huv) ((φ.antipodalRel_iff v w).mpr hvw))

/-- Every finite antipodal graph is imprimitive: its distance-`G.diam` graph `G.distGraph G.diam` is
disconnected because adjacent vertices in `G` have distance `1 ≠ G.diam` and cannot lie in the same
antipodal class. -/
theorem IsAntipodal.isImprimitive [Finite V] {G : SimpleGraph V} (hG : G.IsAntipodal) :
    G.IsImprimitive := by
  rw [hG.connected.isImprimitive_iff]
  refine ⟨G.diam, by have := hG.two_le_diam; omega, le_rfl, ?_⟩
  intro hconn
  obtain ⟨u, v, huv⟩ :=
    hG.connected.exists_dist_eq_of_le_diam (l := 1) (by have := hG.two_le_diam; omega)
  have hreach : (G.distGraph G.diam).Reachable u v := hconn u v
  have hant : G.antipodalRel u v := by
    suffices ∀ {a b : V}, (G.distGraph G.diam).Walk a b → G.antipodalRel a b by
      obtain ⟨p⟩ := hreach; exact this p
    intro a b p
    induction p with
    | nil => exact G.antipodalRel_refl _
    | @cons x y z hxy _ ih =>
      exact hG.equivalence.trans (Or.inr hxy.2) ih
  rw [hG.connected.antipodalRel_iff] at hant
  rcases hant with rfl | hd
  · simp at huv
  · have := hG.two_le_diam; omega

/-- Finite antipodal fiber `{v | G.antipodalRel u v}` of a vertex `u` in a finite graph `G`. -/
noncomputable def antipodalFiberFinset [Fintype V] (G : SimpleGraph V) (u : V) : Finset V :=
  by classical exact Finset.univ.filter fun v ↦ G.antipodalRel u v

/-- Definitional membership in `SimpleGraph.antipodalFiberFinset`. -/
@[simp, grind =] theorem mem_antipodalFiberFinset [Fintype V] {G : SimpleGraph V} {u v : V} :
    v ∈ G.antipodalFiberFinset u ↔ G.antipodalRel u v := by
  classical simp [antipodalFiberFinset]

/-- On a connected graph with `1 ≤ G.diam`, the antipodal fiber of `u` is the disjoint union of
`{u}` and `G.distSphereFinset u G.diam`, so its cardinality is
`1 + (G.distSphereFinset u G.diam).card`. -/
theorem Connected.card_antipodalFiberFinset [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    (hd : 1 ≤ G.diam) (u : V) :
    (G.antipodalFiberFinset u).card = 1 + (G.distSphereFinset u G.diam).card := by
  classical
  have hunion : G.antipodalFiberFinset u = insert u (G.distSphereFinset u G.diam) := by
    ext v
    simp only [mem_antipodalFiberFinset, antipodalRel_def, Finset.mem_insert,
      mem_distSphereFinset, eq_comm (a := v)]
  have hnotmem : u ∉ G.distSphereFinset u G.diam := by
    rw [hG.mem_distSphereFinset_iff, dist_self]; omega
  rw [hunion, Finset.card_insert_of_notMem hnotmem, add_comm]

/-- A connected graph with `2 ≤ G.diam` in which every vertex has a unique vertex at distance
`G.diam` is antipodal. -/
theorem isAntipodal_of_existsUnique_dist_eq_diam {G : SimpleGraph V}
    (hG : G.Connected) (hd : 2 ≤ G.diam)
    (huniq : ∀ u : V, ∃! v : V, G.dist u v = G.diam) : G.IsAntipodal := by
  rw [isAntipodal_iff_transitive]
  refine ⟨hG, hd, fun u v w huv hvw ↦ ?_⟩
  rw [hG.antipodalRel_iff] at huv hvw ⊢
  rcases huv with rfl | huv
  · exact hvw
  · rcases hvw with rfl | hvw
    · exact Or.inr huv
    · obtain ⟨z, _, hzu⟩ := huniq v
      have hu : u = z := hzu u (by dsimp only; rwa [dist_comm])
      have hw : w = z := hzu w hvw
      exact Or.inl (hu.trans hw.symm)

/-! #### Distance-regular sphere cardinality recurrences -/

/-- In a finite distance-regular graph of valency `k`, `|Γ_1(u)| = k`. -/
theorem IsDistanceRegular.card_distSphereFinset_one [Fintype V] {G : SimpleGraph V}
    {k ρ : ℕ} {arr : IntersectionArray ρ} (hG : G.IsDistanceRegular k ρ arr) (u : V) :
    (G.distSphereFinset u 1).card = k := by
  classical
  have hset : (G.distSphereFinset u 1 : Set V) = G.neighborSet u := by
    rw [coe_distSphereFinset, distSphere_one]
  rw [← Set.ncard_coe_finset, hset, hG.regular u]

/-- **Sphere-size recurrence for distance-regular graphs**: double-counting edges between
$\Gamma_l(u)$ and $\Gamma_{l+1}(u)$ gives
$|\Gamma_l(u)| \cdot b_l = |\Gamma_{l+1}(u)| \cdot c_{l+1}$ for every $l \in \mathbb{N}$. -/
theorem IsDistanceRegular.card_distSphereFinset_mul_bVal [Fintype V] {G : SimpleGraph V}
    {k ρ : ℕ} {arr : IntersectionArray ρ} (hG : G.IsDistanceRegular k ρ arr) (u : V) (l : ℕ) :
    (G.distSphereFinset u l).card * arr.bVal l =
      (G.distSphereFinset u (l + 1)).card * arr.cVal (l + 1) := by
  classical
  let E := ((G.distSphereFinset u l) ×ˢ (G.distSphereFinset u (l + 1))).filter
    fun p : V × V ↦ G.Adj p.1 p.2
  have hleft : E.card = (G.distSphereFinset u l).card * arr.bVal l := by
    have hfiber : E.card = ∑ v ∈ G.distSphereFinset u l,
        ((G.distSphereFinset u (l + 1)).filter fun w ↦ G.Adj v w).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij
        (fun p _ ↦ ⟨p.1, p.2⟩)
        (fun p hp ↦ ?_)
        (fun _ _ _ _ h ↦ Prod.ext (by simpa using congrArg Sigma.fst h)
          (by simpa using congrArg Sigma.snd h))
        (fun q hq ↦ ?_)
      · simp only [E, Finset.mem_filter, Finset.mem_product] at hp
        simp only [Finset.mem_sigma, Finset.mem_filter]
        exact ⟨hp.1.1, hp.1.2, hp.2⟩
      · simp only [Finset.mem_sigma, Finset.mem_filter] at hq
        exact ⟨(q.1, q.2), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hq.1, hq.2.1⟩, hq.2.2⟩, rfl⟩
    rw [hfiber]
    have hconst : ∀ v ∈ G.distSphereFinset u l,
        ((G.distSphereFinset u (l + 1)).filter fun w ↦ G.Adj v w).card = arr.bVal l := by
      intro v hv
      have hdist : G.dist u v = l := (hG.connected.mem_distSphereFinset_iff).mp hv
      have heq : (G.distSphereFinset u (l + 1)).filter (fun w ↦ G.Adj v w) =
          G.neighborSphereFinset u v (l + 1) := by
        ext w; simp [mem_distSphereFinset, mem_neighborSphereFinset, and_comm]
      rw [heq, ← neighborSphereCount_eq_card_neighborSphereFinset, hG.bVal_spec hdist]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  have hright : E.card = (G.distSphereFinset u (l + 1)).card * arr.cVal (l + 1) := by
    have hfiber : E.card = ∑ w ∈ G.distSphereFinset u (l + 1),
        ((G.distSphereFinset u l).filter fun v ↦ G.Adj w v).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij
        (fun p _ ↦ ⟨p.2, p.1⟩)
        (fun p hp ↦ ?_)
        (fun _ _ _ _ h ↦ Prod.ext (by simpa using congrArg Sigma.snd h)
          (by simpa using congrArg Sigma.fst h))
        (fun q hq ↦ ?_)
      · simp only [E, Finset.mem_filter, Finset.mem_product] at hp
        simp only [Finset.mem_sigma, Finset.mem_filter]
        exact ⟨hp.1.2, hp.1.1, hp.2.symm⟩
      · simp only [Finset.mem_sigma, Finset.mem_filter] at hq
        exact ⟨(q.2, q.1), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hq.2.1, hq.1⟩, hq.2.2.symm⟩, rfl⟩
    rw [hfiber]
    have hconst : ∀ w ∈ G.distSphereFinset u (l + 1),
        ((G.distSphereFinset u l).filter fun v ↦ G.Adj w v).card = arr.cVal (l + 1) := by
      intro w hw
      have hdist : G.dist u w = l + 1 := (hG.connected.mem_distSphereFinset_iff).mp hw
      have heq : (G.distSphereFinset u l).filter (fun v ↦ G.Adj w v) =
          G.neighborSphereFinset u w l := by
        ext v; simp [mem_distSphereFinset, mem_neighborSphereFinset, and_comm]
      rw [heq, ← neighborSphereCount_eq_card_neighborSphereFinset]
      simpa using hG.cVal_spec (Nat.succ_pos l) hdist
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  exact hleft.symm.trans hright

/-- Every pair of vertices in a finite connected graph has distance at most `G.diam`. -/
theorem Connected.dist_le_diam_of_finite [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (u v : V) : G.dist u v ≤ G.diam := by
  let _ : Fintype V := Fintype.ofFinite V
  have hed : G.edist u v ≤ G.ediam := edist_le_ediam
  have hle : G.ediam ≤ (Finset.univ.sup (fun p : V × V ↦ G.dist p.1 p.2) : ℕ) := by
    rw [ediam_le_iff]
    intro a b
    rw [← (hG a b).coe_dist_eq_edist]
    exact Nat.cast_le.mpr
      (Finset.le_sup (f := fun p : V × V ↦ G.dist p.1 p.2) (Finset.mem_univ (a, b)))
  have hne : G.ediam ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
  rw [← (hG u v).coe_dist_eq_edist, ← ENat.natCast_toNat hne] at hed
  exact_mod_cast hed

/-- The distance spheres `Γ_0(u), ..., Γ_ρ(u)` partition `Finset.univ` in any finite connected
graph of diameter `ρ`. -/
theorem Connected.sum_card_distSphereFinset [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (u : V) :
    ∑ i ∈ Finset.range (G.diam + 1), (G.distSphereFinset u i).card = Fintype.card V := by
  classical
  have hdisj : Set.PairwiseDisjoint (Finset.range (G.diam + 1) : Set ℕ)
      (fun i ↦ G.distSphereFinset u i) := by
    intro i _ j _ hij
    change Disjoint (G.distSphereFinset u i) (G.distSphereFinset u j)
    rw [Finset.disjoint_left]
    intro v hvi hvj
    rw [hG.mem_distSphereFinset_iff] at hvi hvj
    exact hij (hvi.symm.trans hvj)
  rw [← Finset.card_biUnion hdisj]
  congr 1
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_range, hG.mem_distSphereFinset_iff, Finset.mem_univ,
    iff_true]
  exact ⟨G.dist u v, Nat.lt_succ_of_le (hG.dist_le_diam_of_finite u v), rfl⟩

end Antipodal

/-! ### 2. Taylor Graphs, Antipodal Double Covers of Complete Graphs, and Hadamard Graphs -/

section TaylorAndHadamard

variable {V : Type*}

private lemma ncard_pos_of_nonempty {V : Type*} [Finite V] {s : Set V} (hs : s.Nonempty) :
    0 < s.ncard := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  rw [Set.ncard_eq_toFinset_card']
  obtain ⟨x, hx⟩ := hs
  exact Finset.card_pos.mpr ⟨x, Set.mem_toFinset.mpr hx⟩

private lemma ncard_le_one_of_subsingleton {V : Type*} [Finite V] {s : Set V}
    (hs : s.Subsingleton) : s.ncard ≤ 1 := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  rw [Set.ncard_eq_toFinset_card']
  exact Finset.card_le_one.mpr fun a ha b hb ↦
    hs ((Set.mem_toFinset).mp ha) ((Set.mem_toFinset).mp hb)

/-- In any antipodal distance-regular graph of diameter `3`, the boundary parameters satisfy
`b_0 = k`, `c_1 = 1`, `b_2 = 1`, `c_3 = k`, and `b_1 = |Γ_3(u)| * c_2`. -/
theorem IsDistanceRegular.antipodal_diam3_params [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {arr : IntersectionArray 3} (hDR : G.IsDistanceRegular k 3 arr) (hAnt : G.IsAntipodal) :
    arr.bVal 0 = k ∧ arr.cVal 1 = 1 ∧ arr.bVal 2 = 1 ∧ arr.cVal 3 = k ∧
      ∀ u : V, arr.bVal 1 = (G.distSphereFinset u 3).card * arr.cVal 2 := by
  have hb0 : arr.bVal 0 = k := hDR.bVal_zero
  have hc1 : arr.cVal 1 = 1 := hDR.cVal_one (by decide)
  have hkpos : 0 < k := by
    obtain ⟨x, y, hxy⟩ :=
      hDR.connected.exists_dist_eq_of_le_diam (l := 1) (by rw [hDR.diam_eq]; decide)
    have hpos : 0 < (G.neighborSet x).ncard :=
      ncard_pos_of_nonempty ⟨y, dist_eq_one_iff_adj.mp hxy⟩
    rwa [hDR.regular x] at hpos
  have hc3 : arr.cVal 3 = k := by
    obtain ⟨u, v, huv⟩ := hDR.connected.exists_dist_eq_of_le_diam (l := 3) (by rw [hDR.diam_eq])
    have ha3_eq := hDR.aVal_spec (u := u) (v := v) (l := 3) huv
    have ha3_zero : G.neighborSphereCount u v 3 = 0 := by
      rw [neighborSphereCount_def, Set.ncard_eq_zero]
      ext w
      simp only [Set.mem_inter_iff, mem_neighborSet, mem_distSphere, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro hadj hdw
      have hdw' : G.dist u w = 3 := (hDR.connected.mem_distSphere_iff).mp hdw
      have hant_uv : G.antipodalRel u v :=
        (hDR.connected.antipodalRel_iff).mpr (Or.inr (by rw [hDR.diam_eq]; exact huv))
      have hant_uw : G.antipodalRel u w :=
        (hDR.connected.antipodalRel_iff).mpr (Or.inr (by rw [hDR.diam_eq]; exact hdw'))
      have hant_vw : G.antipodalRel v w :=
        hAnt.equivalence.trans (G.antipodalRel_symm hant_uv) hant_uw
      rw [hDR.connected.antipodalRel_iff, hDR.diam_eq] at hant_vw
      rcases hant_vw with rfl | hdvw
      · exact hadj.ne rfl
      · have h1 : G.dist v w = 1 := dist_eq_one_iff_adj.mpr hadj
        omega
    have hsum := hDR.bVal_add_cVal_add_aVal 3
    rw [arr.bVal_self, zero_add] at hsum
    rw [ha3_zero] at ha3_eq
    omega
  have hb2 : arr.bVal 2 = 1 := by
    obtain ⟨u, v, huv⟩ :=
      hDR.connected.exists_dist_eq_of_le_diam (l := 2) (by rw [hDR.diam_eq]; decide)
    have hb2_le : arr.bVal 2 ≤ 1 := by
      rw [← hDR.bVal_spec huv, neighborSphereCount_def]
      refine ncard_le_one_of_subsingleton fun w₁ hw₁ w₂ hw₂ ↦ ?_
      by_contra hne
      have hd₁ : G.dist u w₁ = 3 := (hDR.connected.mem_distSphere_iff).mp hw₁.2
      have hd₂ : G.dist u w₂ = 3 := (hDR.connected.mem_distSphere_iff).mp hw₂.2
      have hant₁ : G.antipodalRel u w₁ :=
        (hDR.connected.antipodalRel_iff).mpr (Or.inr (by rw [hDR.diam_eq]; exact hd₁))
      have hant₂ : G.antipodalRel u w₂ :=
        (hDR.connected.antipodalRel_iff).mpr (Or.inr (by rw [hDR.diam_eq]; exact hd₂))
      have hant₁₂ : G.antipodalRel w₁ w₂ :=
        hAnt.equivalence.trans (G.antipodalRel_symm hant₁) hant₂
      rw [hDR.connected.antipodalRel_iff, hDR.diam_eq] at hant₁₂
      rcases hant₁₂ with rfl | hd12
      · exact hne rfl
      · have htri : G.dist w₁ w₂ ≤ G.dist w₁ v + G.dist v w₂ :=
          hDR.connected.dist_triangle (u := w₁) (v := v) (w := w₂)
        have h1 : G.dist w₁ v = 1 := dist_eq_one_iff_adj.mpr hw₁.1.symm
        have h2 : G.dist v w₂ = 1 := dist_eq_one_iff_adj.mpr hw₂.1
        omega
    have hb2_pos : 0 < arr.bVal 2 := by
      obtain ⟨a, b, hab⟩ := hDR.connected.exists_dist_eq_of_le_diam (l := 3) (by rw [hDR.diam_eq])
      have h3pos : 0 < (G.distSphereFinset a 3).card :=
        Finset.card_pos.mpr ⟨b, (hDR.connected.mem_distSphereFinset_iff).mpr hab⟩
      have hrec := hDR.card_distSphereFinset_mul_bVal a 2
      rw [hc3] at hrec
      nlinarith
    omega
  refine ⟨hb0, hc1, hb2, hc3, fun u ↦ ?_⟩
  have h1 : (G.distSphereFinset u 1).card = k := hDR.card_distSphereFinset_one u
  have hrec1 := hDR.card_distSphereFinset_mul_bVal u 1
  have hrec2 := hDR.card_distSphereFinset_mul_bVal u 2
  rw [h1] at hrec1
  rw [hb2, hc3, mul_one] at hrec2
  rw [hrec2] at hrec1
  have hmul : arr.bVal 1 * k = (G.distSphereFinset u 3).card * arr.cVal 2 * k := by
    calc
      arr.bVal 1 * k = k * arr.bVal 1 := mul_comm _ _
      _ = (G.distSphereFinset u 3).card * k * arr.cVal 2 := hrec1
      _ = (G.distSphereFinset u 3).card * arr.cVal 2 * k := by ring
  exact Nat.eq_of_mul_eq_mul_right hkpos hmul

/-- A finite simple graph `G` is a *Taylor graph* with parameters `(k, μ)` and diameter-`3`
intersection array `arr` if it has `2 * (k + 1)` vertices, is distance-regular of valency `k` and
diameter `3`, and its intersection array is `(k, μ, 1; 1, μ, k)`. -/
def IsTaylorGraphWith [Fintype V] (G : SimpleGraph V) (arr : IntersectionArray 3) (k μ : ℕ) :
    Prop :=
  Fintype.card V = 2 * (k + 1) ∧
    G.IsDistanceRegular k 3 arr ∧
    arr.bVal 0 = k ∧ arr.bVal 1 = μ ∧ arr.bVal 2 = 1 ∧
    arr.cVal 1 = 1 ∧ arr.cVal 2 = μ ∧ arr.cVal 3 = k

/-- Definitional expansion of `SimpleGraph.IsTaylorGraphWith`. -/
theorem isTaylorGraphWith_def [Fintype V] (G : SimpleGraph V) (arr : IntersectionArray 3)
    (k μ : ℕ) :
    G.IsTaylorGraphWith arr k μ ↔
      Fintype.card V = 2 * (k + 1) ∧
        G.IsDistanceRegular k 3 arr ∧
        arr.bVal 0 = k ∧ arr.bVal 1 = μ ∧ arr.bVal 2 = 1 ∧
        arr.cVal 1 = 1 ∧ arr.cVal 2 = μ ∧ arr.cVal 3 = k := Iff.rfl

/-- A finite simple graph `G` is an *antipodal distance-regular `2`-cover of $K_m$* with parameter
`μ` and diameter-`3` intersection array `arr` if `m ≥ 2`, `|V| = 2 * m`, `G` is antipodal and
distance-regular of valency `m - 1` and diameter `3`, every antipodal fiber has cardinality `2`,
and `arr.bVal 1 = μ`. (The remaining Taylor intersection-array identities follow from antipodality
and sphere-size recurrences via `IsAntipodalDoubleCoverOfComplete.isTaylorGraph`.) -/
def IsAntipodalDoubleCoverOfComplete [Fintype V] (G : SimpleGraph V)
    (arr : IntersectionArray 3) (m μ : ℕ) : Prop :=
  2 ≤ m ∧
    Fintype.card V = 2 * m ∧
    G.IsAntipodal ∧
    (∀ u : V, (G.antipodalFiberFinset u).card = 2) ∧
    G.IsDistanceRegular (m - 1) 3 arr ∧
    arr.bVal 1 = μ

/-- Definitional expansion of `SimpleGraph.IsAntipodalDoubleCoverOfComplete`. -/
theorem isAntipodalDoubleCoverOfComplete_def [Fintype V] (G : SimpleGraph V)
    (arr : IntersectionArray 3) (m μ : ℕ) :
    G.IsAntipodalDoubleCoverOfComplete arr m μ ↔
      2 ≤ m ∧
        Fintype.card V = 2 * m ∧
        G.IsAntipodal ∧
        (∀ u : V, (G.antipodalFiberFinset u).card = 2) ∧
        G.IsDistanceRegular (m - 1) 3 arr ∧
        arr.bVal 1 = μ := Iff.rfl

/-- Every Taylor graph has positive valency `1 ≤ k`. -/
theorem IsTaylorGraphWith.one_le_valency [Fintype V] {G : SimpleGraph V}
    {arr : IntersectionArray 3} {k μ : ℕ} (hT : G.IsTaylorGraphWith arr k μ) : 1 ≤ k := by
  have hDR := hT.2.1
  have h2 := hDR.bVal_add_cVal_le 2
  have hb2 : arr.bVal 2 = 1 := hT.2.2.2.2.1
  omega

/-- Every Taylor graph has `|Γ_3(u)| = 1` for every vertex `u`. -/
theorem IsTaylorGraphWith.card_distSphereFinset_three [Fintype V] {G : SimpleGraph V}
    {arr : IntersectionArray 3} {k μ : ℕ} (hT : G.IsTaylorGraphWith arr k μ) (u : V) :
    (G.distSphereFinset u 3).card = 1 := by
  have hpos : 0 < k := hT.one_le_valency
  obtain ⟨hcard, hDR, _, _, hb2, _, _, hc3⟩ := hT
  have h0 : (G.distSphereFinset u 0).card = 1 := by simp
  have h1 : (G.distSphereFinset u 1).card = k := hDR.card_distSphereFinset_one u
  have hsum := hDR.connected.sum_card_distSphereFinset u
  rw [hDR.diam_eq] at hsum
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hsum
  have hrec2 := hDR.card_distSphereFinset_mul_bVal u 2
  rw [hb2, hc3, mul_one] at hrec2
  rw [h0, h1, hrec2, hcard] at hsum
  nlinarith

/-- Every Taylor graph is antipodal. -/
theorem IsTaylorGraphWith.isAntipodal [Fintype V] {G : SimpleGraph V}
    {arr : IntersectionArray 3} {k μ : ℕ} (hT : G.IsTaylorGraphWith arr k μ) : G.IsAntipodal := by
  have hDR := hT.2.1
  refine isAntipodal_of_existsUnique_dist_eq_diam hDR.connected (by rw [hDR.diam_eq]; decide) ?_
  intro u
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (hT.card_distSphereFinset_three u)
  refine ⟨v, ?_, fun w hw ↦ ?_⟩
  · have hmem : v ∈ G.distSphereFinset u 3 := by rw [hv]; exact Finset.mem_singleton_self v
    rw [hDR.diam_eq]
    exact (hDR.connected.mem_distSphereFinset_iff).mp hmem
  · rw [hDR.diam_eq] at hw
    have hmem : w ∈ G.distSphereFinset u 3 := (hDR.connected.mem_distSphereFinset_iff).mpr hw
    rw [hv, Finset.mem_singleton] at hmem
    exact hmem

/-- Every Taylor graph is imprimitive. -/
theorem IsTaylorGraphWith.isImprimitive [Fintype V] {G : SimpleGraph V}
    {arr : IntersectionArray 3} {k μ : ℕ} (hT : G.IsTaylorGraphWith arr k μ) :
    G.IsImprimitive :=
  hT.isAntipodal.isImprimitive

/-- Every Taylor graph with parameters `(k, μ)` is an antipodal distance-regular `2`-cover of
$K_{k + 1}$ with parameter `μ`. -/
theorem IsTaylorGraphWith.isAntipodalDoubleCoverOfComplete [Fintype V] {G : SimpleGraph V}
    {arr : IntersectionArray 3} {k μ : ℕ} (hT : G.IsTaylorGraphWith arr k μ) :
    G.IsAntipodalDoubleCoverOfComplete arr (k + 1) μ := by
  have hk : 1 ≤ k := hT.one_le_valency
  have hDR := hT.2.1
  refine ⟨by omega, hT.1, hT.isAntipodal, fun u ↦ ?_, by simpa using hDR, hT.2.2.2.1⟩
  rw [hDR.connected.card_antipodalFiberFinset (by rw [hDR.diam_eq]; decide) u,
    hDR.diam_eq, hT.card_distSphereFinset_three u]

/-- Every antipodal distance-regular `2`-cover of $K_m$ with parameter `μ` is a Taylor graph with
parameters `(m - 1, μ)`, deducing all remaining intersection numbers via
`antipodal_diam3_params`. -/
theorem IsAntipodalDoubleCoverOfComplete.isTaylorGraph [Fintype V] {G : SimpleGraph V}
    {arr : IntersectionArray 3} {m μ : ℕ} (hC : G.IsAntipodalDoubleCoverOfComplete arr m μ) :
    G.IsTaylorGraphWith arr (m - 1) μ := by
  obtain ⟨hm, hcard, hAnt, hfib, hDR, hb1⟩ := hC
  obtain ⟨hb0, hc1, hb2, hc3, hrel⟩ := hDR.antipodal_diam3_params hAnt
  obtain ⟨u⟩ := hDR.connected.nonempty
  have hfib_u := hfib u
  rw [hDR.connected.card_antipodalFiberFinset (by rw [hDR.diam_eq]; decide) u,
    hDR.diam_eq] at hfib_u
  have h3card : (G.distSphereFinset u 3).card = 1 := by omega
  have hc2 : arr.cVal 2 = μ := by
    have hr := hrel u
    rw [h3card, one_mul, hb1] at hr
    exact hr.symm
  refine ⟨?_, hDR, hb0, hb1, hb2, hc1, hc2, hc3⟩
  rw [hcard, Nat.sub_add_cancel (by omega)]

/-- Equivalence between Taylor graphs of parameters `(k, μ)` and antipodal distance-regular
`2`-covers of $K_{k + 1}$ with parameter `μ`. -/
theorem isAntipodalDoubleCoverOfComplete_iff_isTaylorGraph [Fintype V] (G : SimpleGraph V)
    (arr : IntersectionArray 3) (k μ : ℕ) :
    G.IsAntipodalDoubleCoverOfComplete arr (k + 1) μ ↔ G.IsTaylorGraphWith arr k μ :=
  ⟨fun h ↦ by simpa using h.isTaylorGraph, fun h ↦ h.isAntipodalDoubleCoverOfComplete⟩

/-- A finite simple graph `G` is a *Hadamard graph of order `n`* with diameter-`4` intersection
array `arr` if it has `4 * n` vertices, is distance-regular of valency `n` and diameter `4`, and
its intersection array is `(n, n - 1, n / 2, 1; 1, n / 2, n - 1, n)` with `Even n` and `2 ≤ n`. -/
def IsHadamardGraph [Fintype V] (G : SimpleGraph V) (arr : IntersectionArray 4) (n : ℕ) : Prop :=
  Even n ∧ 2 ≤ n ∧
    Fintype.card V = 4 * n ∧
    G.IsDistanceRegular n 4 arr ∧
    arr.bVal 0 = n ∧ arr.bVal 1 = n - 1 ∧ arr.bVal 2 = n / 2 ∧ arr.bVal 3 = 1 ∧
    arr.cVal 1 = 1 ∧ arr.cVal 2 = n / 2 ∧ arr.cVal 3 = n - 1 ∧ arr.cVal 4 = n

/-- Definitional expansion of `SimpleGraph.IsHadamardGraph`. -/
theorem isHadamardGraph_def [Fintype V] (G : SimpleGraph V) (arr : IntersectionArray 4) (n : ℕ) :
    G.IsHadamardGraph arr n ↔
      Even n ∧ 2 ≤ n ∧
        Fintype.card V = 4 * n ∧
        G.IsDistanceRegular n 4 arr ∧
        arr.bVal 0 = n ∧ arr.bVal 1 = n - 1 ∧ arr.bVal 2 = n / 2 ∧ arr.bVal 3 = 1 ∧
        arr.cVal 1 = 1 ∧ arr.cVal 2 = n / 2 ∧ arr.cVal 3 = n - 1 ∧ arr.cVal 4 = n := Iff.rfl

/-- Every Hadamard graph of order `n` has `|Γ_4(u)| = 1` for every vertex `u`. -/
theorem IsHadamardGraph.card_distSphereFinset_four [Fintype V] {G : SimpleGraph V}
    {arr : IntersectionArray 4} {n : ℕ} (hH : G.IsHadamardGraph arr n) (u : V) :
    (G.distSphereFinset u 4).card = 1 := by
  obtain ⟨⟨r, hr⟩, hn2, _, hDR, _, hb1, hb2, hb3, _, hc2, hc3, hc4⟩ := hH
  have hr1 : 1 ≤ r := by omega
  have hdiv : n / 2 = r := by omega
  have h1 : (G.distSphereFinset u 1).card = n := hDR.card_distSphereFinset_one u
  have hrec1 := hDR.card_distSphereFinset_mul_bVal u 1
  have hrec2 := hDR.card_distSphereFinset_mul_bVal u 2
  have hrec3 := hDR.card_distSphereFinset_mul_bVal u 3
  rw [h1, hb1, hc2, hdiv] at hrec1
  rw [hb2, hc3, hdiv] at hrec2
  rw [hb3, hc4, mul_one] at hrec3
  have hk2 : (G.distSphereFinset u 2).card = 2 * (n - 1) := by
    have hmul : 2 * (n - 1) * r = (G.distSphereFinset u 2).card * r := by
      have : n = 2 * r := by omega
      calc
        2 * (n - 1) * r = (2 * r) * (n - 1) := by ring
        _ = n * (n - 1) := by rw [← this]
        _ = (G.distSphereFinset u 2).card * r := hrec1
    exact Nat.eq_of_mul_eq_mul_right (by omega) hmul.symm
  have hk3 : (G.distSphereFinset u 3).card = n := by
    rw [hk2] at hrec2
    have hmul : (G.distSphereFinset u 3).card * (n - 1) = n * (n - 1) := by
      have : 2 * r = n := by omega
      calc
        (G.distSphereFinset u 3).card * (n - 1) = 2 * (n - 1) * r := hrec2.symm
        _ = (2 * r) * (n - 1) := by ring
        _ = n * (n - 1) := by rw [this]
    exact Nat.eq_of_mul_eq_mul_right (by omega) hmul
  rw [hk3] at hrec3
  have hmul : (G.distSphereFinset u 4).card * n = 1 * n := by
    simpa [one_mul] using hrec3.symm
  exact Nat.eq_of_mul_eq_mul_right (by omega) hmul

/-- Every Hadamard graph is antipodal. -/
theorem IsHadamardGraph.isAntipodal [Fintype V] {G : SimpleGraph V} {arr : IntersectionArray 4}
    {n : ℕ} (hH : G.IsHadamardGraph arr n) : G.IsAntipodal := by
  have hDR := hH.2.2.2.1
  refine isAntipodal_of_existsUnique_dist_eq_diam hDR.connected (by rw [hDR.diam_eq]; decide) ?_
  intro u
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (hH.card_distSphereFinset_four u)
  refine ⟨v, ?_, fun w hw ↦ ?_⟩
  · have hmem : v ∈ G.distSphereFinset u 4 := by rw [hv]; exact Finset.mem_singleton_self v
    rw [hDR.diam_eq]; exact (hDR.connected.mem_distSphereFinset_iff).mp hmem
  · rw [hDR.diam_eq] at hw
    have hmem : w ∈ G.distSphereFinset u 4 := (hDR.connected.mem_distSphereFinset_iff).mpr hw
    rw [hv, Finset.mem_singleton] at hmem; exact hmem

/-- Every Hadamard graph is imprimitive. -/
theorem IsHadamardGraph.isImprimitive [Fintype V] {G : SimpleGraph V} {arr : IntersectionArray 4}
    {n : ℕ} (hH : G.IsHadamardGraph arr n) : G.IsImprimitive :=
  hH.isAntipodal.isImprimitive

end TaylorAndHadamard

/-! ### 3. Concrete `[Nontrivial]` Positive and Negative Witnesses -/

section Witnesses

/-- The $3$-dimensional hypercube graph $Q_3$ on `Fin 3 → Bool`, with vertices adjacent when they
differ in exactly one coordinate. -/
def cubeThreeGraph : SimpleGraph (Fin 3 → Bool) where
  Adj u v := (Finset.univ.filter fun i : Fin 3 ↦ u i ≠ v i).card = 1
  symm := ⟨fun u v h ↦ by
    have heq : (Finset.univ.filter fun i : Fin 3 ↦ v i ≠ u i) =
        (Finset.univ.filter fun i : Fin 3 ↦ u i ≠ v i) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ne_comm
    exact heq.symm ▸ h⟩
  loopless := ⟨fun _ h ↦ by simp at h⟩

instance : DecidableRel cubeThreeGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable ((Finset.univ.filter fun i : Fin 3 ↦ u i ≠ v i).card = 1))

/-- Intersection array `(3, 2, 1; 1, 2, 3)` of the $3$-cube $Q_3$. -/
def cubeThreeArray : IntersectionArray 3 where
  b := ![3, 2, 1]
  c := ![1, 2, 3]

private lemma cubeThreeGraph_edist_eq (u v : Fin 3 → Bool) :
    cubeThreeGraph.edist u v = ((Finset.univ.filter fun i : Fin 3 ↦ u i ≠ v i).card : ℕ) := by
  refine le_antisymm ?_ ?_
  · suffices ∀ n : ℕ, ∀ x y : Fin 3 → Bool,
        (Finset.univ.filter fun i : Fin 3 ↦ x i ≠ y i).card = n →
        cubeThreeGraph.edist x y ≤ n from this _ u v rfl
    intro n
    induction n with
    | zero =>
      intro x y h0
      have hxy : x = y := funext fun i ↦ by
        by_contra hne
        have : i ∈ Finset.univ.filter fun j : Fin 3 ↦ x j ≠ y j := by simp [hne]
        rw [Finset.card_eq_zero.mp h0] at this; simp at this
      subst hxy; simp
    | succ k ih =>
      intro x y hk
      obtain ⟨j, hj⟩ := Finset.card_pos.mp
        (by omega : 0 < (Finset.univ.filter fun i : Fin 3 ↦ x i ≠ y i).card)
      have hjne : x j ≠ y j := (Finset.mem_filter.mp hj).2
      let x' : Fin 3 → Bool := Function.update x j (y j)
      have hadj : cubeThreeGraph.Adj x x' := by
        change (Finset.univ.filter fun i : Fin 3 ↦ x i ≠ x' i).card = 1
        have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ x i ≠ x' i) = {j} := by
          ext i
          by_cases hij : i = j
          · subst hij; simp [x', hjne]
          · simp [x', hij]
        rw [hfilt, Finset.card_singleton]
      have hfilt' : (Finset.univ.filter fun i : Fin 3 ↦ x' i ≠ y i) =
          (Finset.univ.filter fun i : Fin 3 ↦ x i ≠ y i).erase j := by
        ext i
        by_cases hij : i = j
        · subst hij; simp [x']
        · simp [x', hij]
      have hcard' : (Finset.univ.filter fun i : Fin 3 ↦ x' i ≠ y i).card = k := by
        rw [hfilt', Finset.card_erase_of_mem hj, hk]; omega
      calc
        cubeThreeGraph.edist x y ≤ cubeThreeGraph.edist x x' + cubeThreeGraph.edist x' y :=
          SimpleGraph.edist_triangle
        _ ≤ 1 + (k : ℕ) := add_le_add (by rw [edist_eq_one_iff_adj.mpr hadj]) (ih x' y hcard')
        _ = ((k + 1 : ℕ) : ENat) := by norm_cast; omega
  · rw [edist_eq_sInf]
    refine le_sInf ?_
    rintro _ ⟨p, rfl⟩
    suffices ∀ {a b : Fin 3 → Bool} (q : cubeThreeGraph.Walk a b),
        (Finset.univ.filter fun i : Fin 3 ↦ a i ≠ b i).card ≤ q.length by
      exact Nat.cast_le.mpr (this p)
    intro a b q
    induction q with
    | nil => simp
    | @cons x y z hxy r ih =>
      have hsub : (Finset.univ.filter fun i : Fin 3 ↦ x i ≠ z i) ⊆
          (Finset.univ.filter fun i : Fin 3 ↦ x i ≠ y i) ∪
            (Finset.univ.filter fun i : Fin 3 ↦ y i ≠ z i) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
        by_contra h; push Not at h; exact hi (h.1.trans h.2)
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h1 : (Finset.univ.filter fun i : Fin 3 ↦ x i ≠ y i).card = 1 := hxy
      simp only [Walk.length_cons]; omega

/-- `cubeThreeGraph` is connected. -/
theorem cubeThreeGraph_connected : cubeThreeGraph.Connected := by
  refine Connected.mk fun u v ↦ ?_
  rw [← edist_ne_top_iff_reachable, cubeThreeGraph_edist_eq]
  exact ENat.natCast_ne_top _

/-- Concrete Hamming-distance formula on `cubeThreeGraph`. -/
theorem cubeThreeGraph_dist (u v : Fin 3 → Bool) :
    cubeThreeGraph.dist u v = (Finset.univ.filter fun i : Fin 3 ↦ u i ≠ v i).card := by
  have h := (cubeThreeGraph_connected u v).coe_dist_eq_edist
  rw [cubeThreeGraph_edist_eq] at h
  exact Nat.cast_injective h

/-- `cubeThreeGraph` is distance-regular of valency `3`, diameter `3`, with intersection array
`(3, 2, 1; 1, 2, 3)`. -/
theorem isDistanceRegular_cubeThreeGraph :
    cubeThreeGraph.IsDistanceRegular 3 3 cubeThreeArray := by
  have hdiam : cubeThreeGraph.diam = 3 := by
    refine le_antisymm ?_ ?_
    · have hed : cubeThreeGraph.ediam ≤ 3 := by
        rw [ediam_le_iff]
        intro u v
        rw [cubeThreeGraph_edist_eq]
        exact_mod_cast (Finset.card_le_univ _).trans_eq (by decide)
      have hne : cubeThreeGraph.ediam ≠ ⊤ := ne_top_of_le_ne_top (by decide) hed
      rw [← ENat.natCast_toNat hne] at hed
      exact_mod_cast hed
    · have h01 : cubeThreeGraph.dist (fun _ ↦ false) (fun _ ↦ true) = 3 := by
        rw [cubeThreeGraph_dist]; decide
      have hle := cubeThreeGraph_connected.dist_le_diam_of_finite (fun _ ↦ false) (fun _ ↦ true)
      omega
  have hflip_adj : ∀ (v : Fin 3 → Bool) (j : Fin 3),
      cubeThreeGraph.Adj v (Function.update v j !(v j)) := by
    intro v j
    change (Finset.univ.filter fun i : Fin 3 ↦ v i ≠ (Function.update v j !(v j)) i).card = 1
    have hfilt :
        (Finset.univ.filter fun i : Fin 3 ↦ v i ≠ (Function.update v j !(v j)) i) = {j} := by
      ext i
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [hfilt, Finset.card_singleton]
  have hadj_iff : ∀ v w : Fin 3 → Bool,
      cubeThreeGraph.Adj v w ↔ ∃ j : Fin 3, w = Function.update v j !(v j) := by
    intro v w
    constructor
    · intro h
      have h' : (Finset.univ.filter fun i : Fin 3 ↦ v i ≠ w i).card = 1 := h
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h'
      refine ⟨j, funext fun i ↦ ?_⟩
      by_cases hij : i = j
      · subst hij
        have hne : v i ≠ w i := by
          have : i ∈ Finset.univ.filter fun t : Fin 3 ↦ v t ≠ w t := by
            rw [hj]; exact Finset.mem_singleton_self i
          exact (Finset.mem_filter.mp this).2
        cases hv : v i <;> cases hw : w i <;> simp_all
      · have heq : v i = w i := by
          by_contra hne
          have : i ∈ Finset.univ.filter fun t : Fin 3 ↦ v t ≠ w t := by simp [hne]
          rw [hj, Finset.mem_singleton] at this
          exact hij this
        simp [hij, heq]
    · rintro ⟨j, rfl⟩; exact hflip_adj v j
  have hcard_flip_diff : ∀ (u v : Fin 3 → Bool) (j : Fin 3),
      (Finset.univ.filter fun t : Fin 3 ↦ u t ≠ (Function.update v j !(v j)) t).card =
        if u j = v j then (Finset.univ.filter fun t : Fin 3 ↦ u t ≠ v t).card + 1
        else (Finset.univ.filter fun t : Fin 3 ↦ u t ≠ v t).card - 1 := by
    intro u v j
    by_cases hj : u j = v j
    · simp only [hj, ↓reduceIte]
      have hnotmem : j ∉ Finset.univ.filter fun t : Fin 3 ↦ u t ≠ v t := by simp [hj]
      have hset : (Finset.univ.filter fun t : Fin 3 ↦ u t ≠ (Function.update v j !(v j)) t) =
          insert j (Finset.univ.filter fun t : Fin 3 ↦ u t ≠ v t) := by
        ext t
        by_cases ht : t = j
        · subst ht; simp [hj]
        · simp [ht]
      rw [hset, Finset.card_insert_of_notMem hnotmem]
    · simp only [hj, ↓reduceIte]
      have hmem : j ∈ Finset.univ.filter fun t : Fin 3 ↦ u t ≠ v t := by simp [hj]
      have hset : (Finset.univ.filter fun t : Fin 3 ↦ u t ≠ (Function.update v j !(v j)) t) =
          (Finset.univ.filter fun t : Fin 3 ↦ u t ≠ v t).erase j := by
        ext t
        by_cases ht : t = j
        · subst ht
          cases hu : u t <;> cases hv : v t <;> simp_all
        · simp [ht]
      rw [hset, Finset.card_erase_of_mem hmem]
  have hflip_inj : ∀ v : Fin 3 → Bool,
      Function.Injective (fun j : Fin 3 ↦ Function.update v j !(v j)) := by
    intro v j₁ j₂ h
    by_contra hne
    have hval := congrFun h j₁
    simp [hne] at hval
  refine ⟨cubeThreeGraph_connected, fun u ↦ ?_, hdiam, fun u v i huv ↦ ?_, fun u v i huv ↦ ?_⟩
  · have hset : cubeThreeGraph.neighborSet u =
        Set.range (fun j : Fin 3 ↦ Function.update u j !(u j)) := by
      ext w; simp [hadj_iff, eq_comm]
    rw [hset, ← Set.image_univ, Set.ncard_image_of_injective _ (hflip_inj u),
      Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  · rw [neighborSphereCount_eq_card_neighborSphereFinset]
    have hdist_uv : (Finset.univ.filter fun t : Fin 3 ↦ u t ≠ v t).card = i.val + 1 := by
      rwa [← cubeThreeGraph_dist]
    have hbij : (cubeThreeGraph.neighborSphereFinset u v i.val).card =
        (Finset.univ.filter fun t : Fin 3 ↦ u t ≠ v t).card := by
      refine Finset.card_bij (fun w hw ↦ Classical.choose ((hadj_iff v w).mp
          (mem_neighborSphereFinset.mp hw).1)) ?_ ?_ ?_
      · intro w hw
        have hw' := mem_neighborSphereFinset.mp hw
        set j := Classical.choose ((hadj_iff v w).mp hw'.1)
        have hwj : w = Function.update v j !(v j) := Classical.choose_spec ((hadj_iff v w).mp hw'.1)
        have hdw : (Finset.univ.filter fun t : Fin 3 ↦ u t ≠ w t).card = i.val := by
          have := hw'.2; rw [cubeThreeGraph_edist_eq] at this; exact Nat.cast_injective this
        rw [hwj, hcard_flip_diff, hdist_uv] at hdw
        by_cases hj : u j = v j
        · simp [hj] at hdw; omega
        · simp [hj]
      · intro w₁ hw₁ w₂ hw₂ heq
        have h1 := Classical.choose_spec ((hadj_iff v w₁).mp (mem_neighborSphereFinset.mp hw₁).1)
        have h2 := Classical.choose_spec ((hadj_iff v w₂).mp (mem_neighborSphereFinset.mp hw₂).1)
        rw [h1, h2, heq]
      · intro j hj
        have hjne : u j ≠ v j := (Finset.mem_filter.mp hj).2
        refine ⟨Function.update v j !(v j), ?_, ?_⟩
        · rw [mem_neighborSphereFinset]
          refine ⟨hflip_adj v j, ?_⟩
          rw [cubeThreeGraph_edist_eq, hcard_flip_diff,
            ite_eq_right_iff.mpr (fun h ↦ (hjne h).elim), hdist_uv]
          simp
        · apply hflip_inj v
          exact (Classical.choose_spec
            ((hadj_iff v (Function.update v j !(v j))).mp (hflip_adj v j))).symm
    rw [hbij, hdist_uv]
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
  · rw [neighborSphereCount_eq_card_neighborSphereFinset]
    have hdist_uv : (Finset.univ.filter fun t : Fin 3 ↦ u t ≠ v t).card = i.val := by
      rwa [← cubeThreeGraph_dist]
    have hbij : (cubeThreeGraph.neighborSphereFinset u v (i.val + 1)).card =
        (Finset.univ.filter fun t : Fin 3 ↦ u t = v t).card := by
      refine Finset.card_bij (fun w hw ↦ Classical.choose ((hadj_iff v w).mp
          (mem_neighborSphereFinset.mp hw).1)) ?_ ?_ ?_
      · intro w hw
        have hw' := mem_neighborSphereFinset.mp hw
        set j := Classical.choose ((hadj_iff v w).mp hw'.1)
        have hwj : w = Function.update v j !(v j) := Classical.choose_spec ((hadj_iff v w).mp hw'.1)
        have hdw : (Finset.univ.filter fun t : Fin 3 ↦ u t ≠ w t).card = i.val + 1 := by
          have := hw'.2; rw [cubeThreeGraph_edist_eq] at this; exact Nat.cast_injective this
        rw [hwj, hcard_flip_diff, hdist_uv] at hdw
        by_cases hj : u j = v j
        · simp [hj]
        · simp [hj] at hdw
      · intro w₁ hw₁ w₂ hw₂ heq
        have h1 := Classical.choose_spec ((hadj_iff v w₁).mp (mem_neighborSphereFinset.mp hw₁).1)
        have h2 := Classical.choose_spec ((hadj_iff v w₂).mp (mem_neighborSphereFinset.mp hw₂).1)
        rw [h1, h2, heq]
      · intro j hj
        have hjeq : u j = v j := (Finset.mem_filter.mp hj).2
        refine ⟨Function.update v j !(v j), ?_, ?_⟩
        · rw [mem_neighborSphereFinset]
          refine ⟨hflip_adj v j, ?_⟩
          rw [cubeThreeGraph_edist_eq, hcard_flip_diff,
            ite_eq_left_iff.mpr (fun h ↦ (h hjeq).elim), hdist_uv]
        · apply hflip_inj v
          exact (Classical.choose_spec
            ((hadj_iff v (Function.update v j !(v j))).mp (hflip_adj v j))).symm
    have hcomp : (Finset.univ.filter fun t : Fin 3 ↦ u t = v t).card +
        (Finset.univ.filter fun t : Fin 3 ↦ u t ≠ v t).card = 3 := by
      have h := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin 3))) (p := fun t : Fin 3 ↦ u t = v t)
      simpa using h
    rw [hbij]
    have hval : (Finset.univ.filter fun t : Fin 3 ↦ u t = v t).card = 3 - i.val := by omega
    rw [hval]
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl

/-- Positive `[Nontrivial]` Taylor-graph witness: the $3$-cube $Q_3$ is a Taylor graph with
parameters `(3, 2)`. -/
theorem isTaylorGraph_cubeThreeGraph :
    cubeThreeGraph.IsTaylorGraphWith cubeThreeArray 3 2 :=
  ⟨by decide, isDistanceRegular_cubeThreeGraph, by decide, by decide, by decide, by decide,
    by decide, by decide⟩

/-- Positive `[Nontrivial]` diameter-$2$ antipodal witness: the $4$-cycle $C_4$ is antipodal. -/
theorem isAntipodal_cycleGraph_four : (cycleGraph 4).IsAntipodal := by
  have hDR := isDistanceRegular_cycleGraph_four
  refine isAntipodal_of_existsUnique_dist_eq_diam hDR.connected (by rw [hDR.diam_eq]) ?_
  intro u
  refine ⟨u + 2, ?_, fun v hv ↦ ?_⟩
  · rw [hDR.diam_eq]
    have h2 : ∀ x : Fin 4, (cycleGraph 4).edist x (x + 2) = 2 := by
      intro x
      have h1 : (cycleGraph 4).Adj x (x + 1) := by fin_cases x <;> decide
      have h2' : (cycleGraph 4).Adj (x + 1) (x + 2) := by fin_cases x <;> decide
      have hle : (cycleGraph 4).edist x (x + 2) ≤ 2 := by
        simpa using edist_le (Walk.cons h1 (Walk.cons h2' .nil))
      have hne0 : x ≠ x + 2 := by fin_cases x <;> decide
      have hne1 : ¬(cycleGraph 4).Adj x (x + 2) := by fin_cases x <;> decide
      have hge : 2 ≤ (cycleGraph 4).edist x (x + 2) := by
        by_contra hlt
        have hlt' : (cycleGraph 4).edist x (x + 2) < 2 := lt_of_not_ge hlt
        rcases (hDR.connected x (x + 2)).exists_walk_length_eq_dist with ⟨p, hp⟩
        have hlen : p.length < 2 := by
          have := (hDR.connected x (x + 2)).coe_dist_eq_edist
          rw [← hp] at this
          rw [← this] at hlt'
          exact_mod_cast hlt'
        have hbad : ∀ {a b : Fin 4}, a ≠ b → ¬(cycleGraph 4).Adj a b →
            ∀ q : (cycleGraph 4).Walk a b, ¬ q.length < 2 := by
          intro a b hab hadj q hq
          cases q with
          | nil => exact hab rfl
          | cons hstep r =>
            cases r with
            | nil => exact hadj hstep
            | cons _ _ => simp at hq
        exact hbad hne0 hne1 p hlen
      exact le_antisymm hle hge
    have hc := (hDR.connected u (u + 2)).coe_dist_eq_edist
    rw [h2 u] at hc
    exact Nat.cast_injective hc
  · rw [hDR.diam_eq] at hv
    by_contra hne
    have hcases : ∀ a b : Fin 4, b ≠ a + 2 → b = a ∨ (cycleGraph 4).Adj a b := by decide
    rcases hcases u v hne with rfl | hadj
    · simp at hv
    · have := dist_eq_one_iff_adj.mpr hadj; omega

/-- Negative `[Nontrivial]` witness: the complete graph $K_3$ is not antipodal (its diameter is
$1 < 2$). -/
theorem not_isAntipodal_top_fin_three : ¬ (⊤ : SimpleGraph (Fin 3)).IsAntipodal := by
  intro h
  have hd := isDistanceRegular_top_fin_three.diam_eq
  have h2 := h.two_le_diam
  omega

/-- Negative `[Nontrivial]` witness: `⊥ : SimpleGraph (Fin 3)` is not antipodal (not connected). -/
theorem not_isAntipodal_bot_fin_three : ¬ (⊥ : SimpleGraph (Fin 3)).IsAntipodal :=
  fun h ↦ not_connected_bot h.connected

end Witnesses

end SimpleGraph
