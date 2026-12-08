module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Degree Complexity and Equidistant Degree Spectra

Theory of the degree finset `SimpleGraph.degreeFinset` and degree complexity
`SimpleGraph.degreeComplexity` (the number of distinct vertex degrees) of a finite simple graph,
the pigeonhole bound on distinct degrees, equidistant arithmetic-progression degree spectra, and
concrete `[Nontrivial]` witnesses.

## Main declarations

* `Finset.card_image_sub_mul_of_le`: cardinality of a descending arithmetic progression
  `i ↦ M - i * k` on `Finset.range r`.
* `SimpleGraph.degreeFinset`, `SimpleGraph.degreeComplexity`: the finite set of distinct vertex
  degrees of `G` and its cardinality, with extrema containment, isomorphism invariance
  (`SimpleGraph.Iso.degreeFinset_eq`, `SimpleGraph.Iso.degreeComplexity_eq`), and regularity
  characterizations (`SimpleGraph.degreeComplexity_eq_one_iff_isRegularOfDegree`,
  `SimpleGraph.degreeComplexity_eq_one_iff_minDegree_eq_maxDegree`).
* `SimpleGraph.exists_ne_degree_eq`, `SimpleGraph.degreeComplexity_le_card_sub_one`,
  `SimpleGraph.degreeComplexity_le_maxDegree_sub_minDegree_add_one`: pigeonhole bound
  `C_d(G) ≤ n - 1` (`n ≥ 2`) and interval bound `C_d(G) ≤ Δ(G) - δ(G) + 1`.
* Equidistant degree spectra (`SimpleGraph.degreeFinset_eq_image_sub_mul`,
  `SimpleGraph.degreeComplexity_eq_of_degreeFinset_eq_image_sub_mul`,
  `SimpleGraph.maxDegree_sub_minDegree_div_add_one_eq_degreeComplexity`,
  `SimpleGraph.exists_degree_eq_maxDegree_sub_mul_of_lt`,
  `SimpleGraph.exists_degreeFinset_eq_image_sub_mul_of_mem_step`) and complete bipartite degrees.
* Concrete `[Nontrivial]` witnesses on `Fin 3`, `Fin 2 ⊕ Fin 3`, and `Fin 1 ⊕ Fin 2`.
-/

@[expose] public section

namespace Finset

/-- For `1 ≤ k` and `(r - 1) * k ≤ M`, the descending arithmetic progression `i ↦ M - i * k`
is injective on `Finset.range r`, so its image has cardinality `r`. -/
theorem card_image_sub_mul_of_le {r M k : ℕ} (hk : 1 ≤ k) (hr : (r - 1) * k ≤ M) :
    ((Finset.range r).image fun i ↦ M - i * k).card = r := by
  rw [Finset.card_image_of_injOn ?_, Finset.card_range]
  intro i hi j hj hij
  dsimp only at hij
  rw [Finset.coe_range, Set.mem_Iio] at hi hj
  have hiM : i * k ≤ M := (Nat.mul_le_mul_right k (by omega)).trans hr
  have hjM : j * k ≤ M := (Nat.mul_le_mul_right k (by omega)).trans hr
  have hmul : i * k = j * k := by omega
  exact Nat.eq_of_mul_eq_mul_right hk hmul

end Finset

namespace SimpleGraph

/-! ### 1. Degree Finset and Degree Complexity -/

section Basic

variable {V : Type*}

/-- The finite set of distinct vertex degrees occurring in a finite simple graph `G`. -/
def degreeFinset (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : Finset ℕ :=
  Finset.univ.image fun v ↦ G.degree v

/-- Definitional unfolding of `SimpleGraph.degreeFinset`. -/
theorem degreeFinset_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    G.degreeFinset = Finset.univ.image fun v ↦ G.degree v :=
  rfl

/-- Membership in `G.degreeFinset` characterizes the realized vertex degrees of `G`. -/
@[simp, grind =]
theorem mem_degreeFinset_iff (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (d : ℕ) :
    d ∈ G.degreeFinset ↔ ∃ v : V, G.degree v = d := by
  simp [degreeFinset]

/-- The degree of any vertex belongs to `G.degreeFinset`. -/
theorem degree_mem_degreeFinset (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (v : V) :
    G.degree v ∈ G.degreeFinset :=
  (G.mem_degreeFinset_iff (G.degree v)).mpr ⟨v, rfl⟩

/-- On a nonempty finite vertex type, `G.degreeFinset` is nonempty. -/
theorem degreeFinset_nonempty (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] [Nonempty V] :
    G.degreeFinset.Nonempty := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact ⟨G.degree v, G.degree_mem_degreeFinset v⟩

/-- On a nonempty finite vertex type, `G.minDegree` belongs to `G.degreeFinset`. -/
theorem minDegree_mem_degreeFinset (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [Nonempty V] : G.minDegree ∈ G.degreeFinset := by
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  rw [hv]
  exact G.degree_mem_degreeFinset v

/-- On a nonempty finite vertex type, `G.maxDegree` belongs to `G.degreeFinset`. -/
theorem maxDegree_mem_degreeFinset (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [Nonempty V] : G.maxDegree ∈ G.degreeFinset := by
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  rw [hv]
  exact G.degree_mem_degreeFinset v

/-- Every degree in `G.degreeFinset` is strictly less than `Fintype.card V`. -/
theorem degreeFinset_subset_range (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    G.degreeFinset ⊆ Finset.range (Fintype.card V) := by
  intro d hd
  rcases (G.mem_degreeFinset_iff d).mp hd with ⟨v, rfl⟩
  rw [Finset.mem_range]
  exact G.degree_lt_card_verts v

/-- Every degree in `G.degreeFinset` lies in the closed interval `[G.minDegree, G.maxDegree]`. -/
theorem degreeFinset_subset_Icc (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    G.degreeFinset ⊆ Finset.Icc G.minDegree G.maxDegree := by
  intro d hd
  rcases (G.mem_degreeFinset_iff d).mp hd with ⟨v, rfl⟩
  exact Finset.mem_Icc.mpr ⟨G.minDegree_le_degree v, G.degree_le_maxDegree v⟩

/-- The degree finset of the empty simple graph on a nonempty finite vertex type is `{0}`. -/
@[simp, grind =]
theorem degreeFinset_bot [Fintype V] [Nonempty V] :
    (⊥ : SimpleGraph V).degreeFinset = {0} := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun d hd ↦ ?_⟩
  · exact (mem_degreeFinset_iff _ _).mpr ⟨v₀, by simp⟩
  · rcases (mem_degreeFinset_iff _ _).mp hd with ⟨v, rfl⟩
    simp

/-- The degree finset of the complete simple graph on a nonempty finite vertex type is
`{Fintype.card V - 1}`. -/
@[simp, grind =]
theorem degreeFinset_top [Fintype V] [Nonempty V] [DecidableEq V] :
    (⊤ : SimpleGraph V).degreeFinset = {Fintype.card V - 1} := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun d hd ↦ ?_⟩
  · exact (mem_degreeFinset_iff _ _).mpr ⟨v₀, by simp⟩
  · rcases (mem_degreeFinset_iff _ _).mp hd with ⟨v, rfl⟩
    simp

/-- Graph isomorphisms preserve `SimpleGraph.degreeFinset`. -/
theorem Iso.degreeFinset_eq {W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (f : G ≃g H) : G.degreeFinset = H.degreeFinset := by
  ext d
  simp only [mem_degreeFinset_iff]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨f v, f.degree_eq v⟩
  · rintro ⟨w, rfl⟩
    exact ⟨f.symm w, by rw [← f.degree_eq (f.symm w), f.apply_symm_apply]⟩

/-- The *degree complexity* of a finite simple graph `G` is the number of distinct vertex degrees
in `G`. -/
def degreeComplexity (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : ℕ :=
  G.degreeFinset.card

/-- Definitional unfolding of `SimpleGraph.degreeComplexity`. -/
theorem degreeComplexity_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    G.degreeComplexity = G.degreeFinset.card :=
  rfl

/-- Graph isomorphisms preserve `SimpleGraph.degreeComplexity`. -/
theorem Iso.degreeComplexity_eq {W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (f : G ≃g H) : G.degreeComplexity = H.degreeComplexity :=
  congrArg Finset.card f.degreeFinset_eq

/-- The degree complexity of a finite simple graph is `0` if and only if the vertex type is
empty. -/
@[simp]
theorem degreeComplexity_eq_zero_iff (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    G.degreeComplexity = 0 ↔ IsEmpty V := by
  rw [degreeComplexity, Finset.card_eq_zero, degreeFinset, Finset.image_eq_empty,
    Finset.univ_eq_empty_iff]

/-- Every finite simple graph on a nonempty vertex type has degree complexity at least `1`. -/
theorem one_le_degreeComplexity (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [Nonempty V] : 1 ≤ G.degreeComplexity :=
  Finset.Nonempty.card_pos G.degreeFinset_nonempty

/-- Every finite simple graph on a nonempty vertex type has strictly positive degree
complexity. -/
theorem degreeComplexity_pos (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] [Nonempty V] :
    0 < G.degreeComplexity :=
  G.one_le_degreeComplexity

/-- The empty simple graph on a nonempty finite vertex type has degree complexity `1`. -/
@[simp, grind =]
theorem degreeComplexity_bot [Fintype V] [Nonempty V] :
    (⊥ : SimpleGraph V).degreeComplexity = 1 := by
  rw [degreeComplexity, degreeFinset_bot, Finset.card_singleton]

/-- The complete simple graph on a nonempty finite vertex type has degree complexity `1`. -/
@[simp, grind =]
theorem degreeComplexity_top [Fintype V] [Nonempty V] [DecidableEq V] :
    (⊤ : SimpleGraph V).degreeComplexity = 1 := by
  rw [degreeComplexity, degreeFinset_top, Finset.card_singleton]

/-- A `d`-regular finite simple graph on a nonempty vertex type has degree finset `{d}`. -/
theorem IsRegularOfDegree.degreeFinset_eq {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    [Nonempty V] {d : ℕ} (h : G.IsRegularOfDegree d) : G.degreeFinset = {d} := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun k hk ↦ ?_⟩
  · rw [← h v₀]
    exact G.degree_mem_degreeFinset v₀
  · rcases (G.mem_degreeFinset_iff k).mp hk with ⟨v, rfl⟩
    exact h v

/-- A regular finite simple graph on a nonempty vertex type has degree complexity `1`. -/
theorem IsRegularOfDegree.degreeComplexity_eq_one {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] [Nonempty V] {d : ℕ} (h : G.IsRegularOfDegree d) :
    G.degreeComplexity = 1 := by
  rw [degreeComplexity, h.degreeFinset_eq, Finset.card_singleton]

/-- A finite simple graph on a nonempty vertex type has degree complexity `1` if and only if it is
regular of some degree `d`. -/
theorem degreeComplexity_eq_one_iff_isRegularOfDegree (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] [Nonempty V] :
    G.degreeComplexity = 1 ↔ ∃ d, G.IsRegularOfDegree d := by
  constructor
  · intro h
    rw [degreeComplexity, Finset.card_eq_one] at h
    rcases h with ⟨d, hd⟩
    refine ⟨d, fun v ↦ ?_⟩
    have hv := G.degree_mem_degreeFinset v
    rw [hd, Finset.mem_singleton] at hv
    exact hv
  · rintro ⟨d, hd⟩
    exact hd.degreeComplexity_eq_one

/-- A finite simple graph on a nonempty vertex type has degree complexity `1` if and only if its
minimum and maximum degrees coincide. -/
theorem degreeComplexity_eq_one_iff_minDegree_eq_maxDegree (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] [Nonempty V] :
    G.degreeComplexity = 1 ↔ G.minDegree = G.maxDegree := by
  constructor
  · intro h
    rcases G.degreeComplexity_eq_one_iff_isRegularOfDegree.mp h with ⟨d, hd⟩
    rw [hd.minDegree_eq, hd.maxDegree_eq]
  · intro h
    refine G.degreeComplexity_eq_one_iff_isRegularOfDegree.mpr ⟨G.minDegree, fun v ↦ ?_⟩
    have hmin := G.minDegree_le_degree v
    have hmax := G.degree_le_maxDegree v
    omega

end Basic

/-! ### 2. Pigeonhole Bound on Distinct Vertex Degrees -/

section Pigeonhole

variable {V : Type*}

/-- **Degree complexity pigeonhole bound**: in any finite simple graph on `n ≥ 2` vertices, at
most `n - 1` distinct degrees occur (`C_d(G) ≤ n - 1`), because `0` and `n - 1` cannot
simultaneously be vertex degrees. -/
theorem degreeComplexity_le_card_sub_one (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hV : 2 ≤ Fintype.card V) : G.degreeComplexity ≤ Fintype.card V - 1 := by
  have hne : G.degreeFinset ≠ Finset.range (Fintype.card V) := by
    intro heq
    have h0 : 0 ∈ G.degreeFinset := by
      rw [heq, Finset.mem_range]
      omega
    have hn : Fintype.card V - 1 ∈ G.degreeFinset := by
      rw [heq, Finset.mem_range]
      omega
    rcases (G.mem_degreeFinset_iff 0).mp h0 with ⟨u, hu⟩
    rcases (G.mem_degreeFinset_iff (Fintype.card V - 1)).mp hn with ⟨w, hw⟩
    have huniv : G.IsUniversal w := (G.degree_eq_card_sub_one w).mp hw
    have huw : u ≠ w := by
      intro h
      subst h
      omega
    have hadj : G.Adj u w := (huniv huw.symm).symm
    have hpos : 0 < G.degree u := hadj.degree_pos_left
    omega
  have hlt : G.degreeFinset.card < (Finset.range (Fintype.card V)).card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨G.degreeFinset_subset_range, hne⟩)
  rw [Finset.card_range, ← degreeComplexity_def] at hlt
  omega

/-- Every finite simple graph on at least two vertices has two distinct vertices of the same
degree. -/
theorem exists_ne_degree_eq (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hV : 2 ≤ Fintype.card V) : ∃ u v : V, u ≠ v ∧ G.degree u = G.degree v := by
  by_contra hno
  push Not at hno
  have hinj : Function.Injective (fun v ↦ G.degree v) := fun u v huv ↦ by
    by_contra hne
    exact hno u v hne huv
  have hcard : G.degreeComplexity = Fintype.card V := by
    rw [degreeComplexity, degreeFinset, Finset.card_image_of_injective _ hinj, Finset.card_univ]
  have hle := G.degreeComplexity_le_card_sub_one hV
  omega

/-- The degree complexity of any finite simple graph is at most `G.maxDegree - G.minDegree + 1`. -/
theorem degreeComplexity_le_maxDegree_sub_minDegree_add_one (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] : G.degreeComplexity ≤ G.maxDegree - G.minDegree + 1 := by
  have hle : G.degreeComplexity ≤ (Finset.Icc G.minDegree G.maxDegree).card :=
    Finset.card_le_card G.degreeFinset_subset_Icc
  rw [Nat.card_Icc] at hle
  have hminmax : G.minDegree ≤ G.maxDegree := G.minDegree_le_maxDegree
  omega

end Pigeonhole

/-! ### 3. Equidistant / Arithmetic-Progression Degree Spectra -/

section ArithmeticProgression

variable {V : Type*}

/-- Characterization of an equidistant descending arithmetic-progression degree finset
`{M - i * k : i < r}`: it holds whenever every vertex degree has the form `M - i * k` for some
`i < r`, and conversely every index `i < r` is realized by some vertex. -/
theorem degreeFinset_eq_image_sub_mul (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    {r M k : ℕ} (hmem : ∀ v : V, ∃ i < r, G.degree v = M - i * k)
    (hsurj : ∀ i < r, ∃ v : V, G.degree v = M - i * k) :
    G.degreeFinset = (Finset.range r).image fun i ↦ M - i * k := by
  ext d
  simp only [mem_degreeFinset_iff, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨v, rfl⟩
    rcases hmem v with ⟨i, hi, hid⟩
    exact ⟨i, hi, hid.symm⟩
  · rintro ⟨i, hi, rfl⟩
    exact hsurj i hi

/-- When `G.degreeFinset` is the arithmetic progression `(Finset.range r).image (M - · * k)` with
`1 ≤ k` and `(r - 1) * k ≤ M`, the degree complexity equals `r`. -/
theorem degreeComplexity_eq_of_degreeFinset_eq_image_sub_mul (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] {r M k : ℕ} (hk : 1 ≤ k) (hr : (r - 1) * k ≤ M)
    (hdeg : G.degreeFinset = (Finset.range r).image fun i ↦ M - i * k) :
    G.degreeComplexity = r := by
  rw [degreeComplexity, hdeg, Finset.card_image_sub_mul_of_le hk hr]

/-- When `G.degreeFinset` is a nonempty descending arithmetic progression `(Finset.range r).image
(M - · * k)` (`0 < r`), the maximum degree of `G` equals `M`. -/
theorem maxDegree_eq_of_degreeFinset_eq_image_sub_mul (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] {r M k : ℕ} (hr : 0 < r)
    (hdeg : G.degreeFinset = (Finset.range r).image fun i ↦ M - i * k) :
    G.maxDegree = M := by
  apply le_antisymm
  · apply G.maxDegree_le_of_forall_degree_le
    intro v
    have hv := G.degree_mem_degreeFinset v
    rw [hdeg, Finset.mem_image] at hv
    rcases hv with ⟨i, _, hi⟩
    omega
  · have hM : M ∈ G.degreeFinset := by
      rw [hdeg, Finset.mem_image]
      exact ⟨0, Finset.mem_range.mpr hr, by simp⟩
    rcases (G.mem_degreeFinset_iff M).mp hM with ⟨v, hv⟩
    rw [← hv]
    exact G.degree_le_maxDegree v

/-- When `G.degreeFinset` is a nonempty descending arithmetic progression `(Finset.range r).image
(M - · * k)` (`0 < r`), the minimum degree of `G` equals `M - (r - 1) * k`. -/
theorem minDegree_eq_sub_of_degreeFinset_eq_image_sub_mul (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] {r M k : ℕ} (hr : 0 < r)
    (hdeg : G.degreeFinset = (Finset.range r).image fun i ↦ M - i * k) :
    G.minDegree = M - (r - 1) * k := by
  have hm : M - (r - 1) * k ∈ G.degreeFinset := by
    rw [hdeg, Finset.mem_image]
    exact ⟨r - 1, Finset.mem_range.mpr (Nat.sub_lt hr Nat.one_pos), rfl⟩
  rcases (G.mem_degreeFinset_iff (M - (r - 1) * k)).mp hm with ⟨v₀, hv₀⟩
  have : Nonempty V := ⟨v₀⟩
  apply le_antisymm
  · rw [← hv₀]
    exact G.minDegree_le_degree v₀
  · apply G.le_minDegree_of_forall_le_degree
    intro v
    have hv := G.degree_mem_degreeFinset v
    rw [hdeg, Finset.mem_image] at hv
    rcases hv with ⟨i, hi, hid⟩
    rw [Finset.mem_range] at hi
    have hik : i * k ≤ (r - 1) * k := Nat.mul_le_mul_right k (by omega)
    omega

/-- When `G.degreeFinset` is an arithmetic progression `(Finset.range r).image (M - · * k)` with
`1 ≤ k` and `(r - 1) * k ≤ M`, `(G.degreeComplexity - 1) * k = G.maxDegree - G.minDegree`. -/
theorem degreeComplexity_sub_one_mul_eq_maxDegree_sub_minDegree (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] {r M k : ℕ} (hk : 1 ≤ k) (hr : (r - 1) * k ≤ M)
    (hdeg : G.degreeFinset = (Finset.range r).image fun i ↦ M - i * k) :
    (G.degreeComplexity - 1) * k = G.maxDegree - G.minDegree := by
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · have hemp : IsEmpty V := ⟨fun v ↦ by
      have hv := G.degree_mem_degreeFinset v
      simp [hdeg] at hv⟩
    have hc : G.degreeComplexity = 0 := G.degreeComplexity_eq_zero_iff.mpr hemp
    simp [hc]
  · rw [G.degreeComplexity_eq_of_degreeFinset_eq_image_sub_mul hk hr hdeg,
      G.maxDegree_eq_of_degreeFinset_eq_image_sub_mul hr_pos hdeg,
      G.minDegree_eq_sub_of_degreeFinset_eq_image_sub_mul hr_pos hdeg]
    omega

/-- When `G.degreeFinset` is a nonempty descending arithmetic progression
`(Finset.range r).image (M - · * k)` (`0 < r`, `1 ≤ k`, `(r - 1) * k ≤ M`), the degree complexity
satisfies `(G.maxDegree - G.minDegree) / k + 1 = G.degreeComplexity`. -/
theorem maxDegree_sub_minDegree_div_add_one_eq_degreeComplexity (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] {r M k : ℕ} (hr_pos : 0 < r) (hk : 1 ≤ k) (hr : (r - 1) * k ≤ M)
    (hdeg : G.degreeFinset = (Finset.range r).image fun i ↦ M - i * k) :
    (G.maxDegree - G.minDegree) / k + 1 = G.degreeComplexity := by
  have hc : G.degreeComplexity = r :=
    G.degreeComplexity_eq_of_degreeFinset_eq_image_sub_mul hk hr hdeg
  rw [← G.degreeComplexity_sub_one_mul_eq_maxDegree_sub_minDegree hk hr hdeg,
    Nat.mul_div_left _ hk]
  omega

/-- Every index `i < G.degreeComplexity` in a descending arithmetic-progression degree spectrum
`(Finset.range r).image (M - · * k)` (`1 ≤ k`, `(r - 1) * k ≤ M`) is realized by at least one
vertex of degree `G.maxDegree - i * k`. -/
theorem exists_degree_eq_maxDegree_sub_mul_of_lt (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] {r M k : ℕ} (hk : 1 ≤ k) (hr : (r - 1) * k ≤ M)
    (hdeg : G.degreeFinset = (Finset.range r).image fun i ↦ M - i * k)
    {i : ℕ} (hi : i < G.degreeComplexity) :
    ∃ v : V, G.degree v = G.maxDegree - i * k := by
  have hc : G.degreeComplexity = r :=
    G.degreeComplexity_eq_of_degreeFinset_eq_image_sub_mul hk hr hdeg
  have hir : i < r := hc ▸ hi
  have hr_pos : 0 < r := Nat.zero_lt_of_lt hir
  rw [G.maxDegree_eq_of_degreeFinset_eq_image_sub_mul hr_pos hdeg, ← G.mem_degreeFinset_iff, hdeg]
  exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hir)

/-- Step-closure criterion for an equidistant degree spectrum: if `V` is nonempty, `1 ≤ k`,
every vertex degree is of the form `G.maxDegree - i * k` (`i * k ≤ G.maxDegree`), and
`G.degreeFinset` is closed under subtracting `k` above `G.minDegree`, then `G.degreeFinset` equals
the image of `Finset.range ((G.maxDegree - G.minDegree) / k + 1)` under `i ↦ G.maxDegree - i * k`.
-/
theorem degreeFinset_eq_image_sub_mul_of_mem_step (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] [Nonempty V] {k : ℕ} (hk : 1 ≤ k)
    (hstep : ∀ v : V, ∃ i, i * k ≤ G.maxDegree ∧ G.degree v = G.maxDegree - i * k)
    (hdown : ∀ d ∈ G.degreeFinset, G.minDegree < d → d - k ∈ G.degreeFinset) :
    G.degreeFinset =
      (Finset.range ((G.maxDegree - G.minDegree) / k + 1)).image fun i ↦ G.maxDegree - i * k := by
  obtain ⟨vmin, hvmin⟩ := G.exists_minimal_degree_vertex
  obtain ⟨s, hs_le, hs_eq⟩ := hstep vmin
  have hdiff : G.maxDegree - G.minDegree = s * k := by
    rw [hvmin, hs_eq]
    omega
  have hdiv : (G.maxDegree - G.minDegree) / k = s := by
    rw [hdiff, Nat.mul_div_left s hk]
  rw [hdiv]
  refine G.degreeFinset_eq_image_sub_mul ?_ ?_
  · intro v
    obtain ⟨i, hi_le, hi_eq⟩ := hstep v
    have hmin_v : G.minDegree ≤ G.degree v := G.minDegree_le_degree v
    have hmul_le : i * k ≤ s * k := by
      rw [hvmin, hs_eq] at hmin_v
      omega
    have hik : i ≤ s := Nat.le_of_mul_le_mul_right hmul_le hk
    exact ⟨i, Nat.lt_succ_of_le hik, hi_eq⟩
  · intro i hi
    rw [← G.mem_degreeFinset_iff]
    induction i with
    | zero => simpa using G.maxDegree_mem_degreeFinset
    | succ i ih =>
      have hi_lt_s : i < s := by omega
      have hmem_i : G.maxDegree - i * k ∈ G.degreeFinset := ih (Nat.lt_succ_of_le hi_lt_s.le)
      have hgt : G.minDegree < G.maxDegree - i * k := by
        have hmul_lt : i * k < s * k := Nat.mul_lt_mul_of_pos_right hi_lt_s hk
        rw [hvmin, hs_eq]
        omega
      have hsub : G.maxDegree - (i + 1) * k = (G.maxDegree - i * k) - k := by
        rw [Nat.add_mul, one_mul, Nat.sub_sub]
      rw [hsub]
      exact hdown _ hmem_i hgt

/-- Existential step-closure criterion for an equidistant degree spectrum: under the hypotheses of
`SimpleGraph.degreeFinset_eq_image_sub_mul_of_mem_step`, there exists `0 < r` with
`(r - 1) * k ≤ G.maxDegree` and
`G.degreeFinset = (Finset.range r).image fun i ↦ G.maxDegree - i * k`. -/
theorem exists_degreeFinset_eq_image_sub_mul_of_mem_step (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] [Nonempty V] {k : ℕ} (hk : 1 ≤ k)
    (hstep : ∀ v : V, ∃ i, i * k ≤ G.maxDegree ∧ G.degree v = G.maxDegree - i * k)
    (hdown : ∀ d ∈ G.degreeFinset, G.minDegree < d → d - k ∈ G.degreeFinset) :
    ∃ r : ℕ, 0 < r ∧ (r - 1) * k ≤ G.maxDegree ∧
      G.degreeFinset = (Finset.range r).image fun i ↦ G.maxDegree - i * k := by
  refine ⟨(G.maxDegree - G.minDegree) / k + 1, Nat.zero_lt_succ _, ?_,
    G.degreeFinset_eq_image_sub_mul_of_mem_step hk hstep hdown⟩
  simpa using (Nat.div_mul_le_self (G.maxDegree - G.minDegree) k).trans (Nat.sub_le _ _)

end ArithmeticProgression

/-! ### 4. Complete Bipartite Degrees and Concrete Witnesses -/

section Witnesses

/-- Every vertex in the left part of `completeBipartiteGraph α β` has degree `Fintype.card β`. -/
theorem degree_completeBipartiteGraph_inl {α β : Type*} [Fintype β] (a : α)
    [Fintype ((completeBipartiteGraph α β).neighborSet (.inl a))] :
    (completeBipartiteGraph α β).degree (.inl a) = Fintype.card β := by
  rw [← card_neighborSet_eq_degree]
  refine Fintype.card_congr
    { toFun := fun ⟨x, hx⟩ ↦ match x with
        | .inl _ => False.elim (by simp [mem_neighborSet, completeBipartiteGraph_adj] at hx)
        | .inr b => b
      invFun := fun b ↦ ⟨.inr b, by simp [mem_neighborSet, completeBipartiteGraph_adj]⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        cases x with
        | inl _ => simp [mem_neighborSet, completeBipartiteGraph_adj] at hx
        | inr _ => rfl
      right_inv := fun _ ↦ rfl }

/-- Every vertex in the right part of `completeBipartiteGraph α β` has degree `Fintype.card α`. -/
theorem degree_completeBipartiteGraph_inr {α β : Type*} [Fintype α] (b : β)
    [Fintype ((completeBipartiteGraph α β).neighborSet (.inr b))] :
    (completeBipartiteGraph α β).degree (.inr b) = Fintype.card α := by
  rw [← card_neighborSet_eq_degree]
  refine Fintype.card_congr
    { toFun := fun ⟨x, hx⟩ ↦ match x with
        | .inl a => a
        | .inr _ => False.elim (by simp [mem_neighborSet, completeBipartiteGraph_adj] at hx)
      invFun := fun a ↦ ⟨.inl a, by simp [mem_neighborSet, completeBipartiteGraph_adj]⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        cases x with
        | inl _ => rfl
        | inr _ => simp [mem_neighborSet, completeBipartiteGraph_adj] at hx
      right_inv := fun _ ↦ rfl }

/-- The degree finset of `completeBipartiteGraph α β` on nonempty finite parts equals
`{Fintype.card β, Fintype.card α}`. -/
theorem degreeFinset_completeBipartiteGraph (α β : Type*) [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] [DecidableRel (completeBipartiteGraph α β).Adj] :
    (completeBipartiteGraph α β).degreeFinset = {Fintype.card β, Fintype.card α} := by
  ext d
  simp only [mem_degreeFinset_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨a | b, rfl⟩
    · exact Or.inl (degree_completeBipartiteGraph_inl a)
    · exact Or.inr (degree_completeBipartiteGraph_inr b)
  · rintro (rfl | rfl)
    · obtain ⟨a⟩ := ‹Nonempty α›
      exact ⟨.inl a, degree_completeBipartiteGraph_inl a⟩
    · obtain ⟨b⟩ := ‹Nonempty β›
      exact ⟨.inr b, degree_completeBipartiteGraph_inr b⟩

/-- On nonempty finite parts of unequal cardinalities, `completeBipartiteGraph α β` has degree
complexity `2`. -/
theorem degreeComplexity_completeBipartiteGraph_of_ne (α β : Type*) [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] [DecidableRel (completeBipartiteGraph α β).Adj]
    (hcard : Fintype.card α ≠ Fintype.card β) :
    (completeBipartiteGraph α β).degreeComplexity = 2 := by
  rw [degreeComplexity, degreeFinset_completeBipartiteGraph, Finset.card_pair (Ne.symm hcard)]

/-- Concrete `[Nontrivial]` regular witness: the complete graph on `Fin 3` has degree complexity
`1`. -/
theorem degreeComplexity_top_fin_three_witness :
    Nontrivial (Fin 3) ∧ (⊤ : SimpleGraph (Fin 3)).degreeComplexity = 1 :=
  ⟨inferInstance, degreeComplexity_top⟩

/-- Concrete `[Nontrivial]` non-regular equidistant witness: `completeBipartiteGraph (Fin 2)
(Fin 3)` has degrees `3` on `Sum.inl` and `2` on `Sum.inr`, degree finset `{2, 3}`, degree
complexity `2`, and attains the bound `G.degreeComplexity = G.maxDegree - G.minDegree + 1`. -/
theorem degreeComplexity_completeBipartiteGraph_two_three_witness
    [DecidableRel (completeBipartiteGraph (Fin 2) (Fin 3)).Adj] :
    let G := completeBipartiteGraph (Fin 2) (Fin 3)
    Nontrivial (Fin 2 ⊕ Fin 3) ∧
      (∀ i : Fin 2, G.degree (.inl i) = 3) ∧
      (∀ j : Fin 3, G.degree (.inr j) = 2) ∧
      G.degreeFinset = {2, 3} ∧
      G.degreeComplexity = 2 ∧
      G.degreeComplexity = G.maxDegree - G.minDegree + 1 := by
  intro G
  have hl : ∀ i : Fin 2, G.degree (.inl i) = 3 := fun i ↦ by
    simpa using degree_completeBipartiteGraph_inl (α := Fin 2) (β := Fin 3) i
  have hr : ∀ j : Fin 3, G.degree (.inr j) = 2 := fun j ↦ by
    simpa using degree_completeBipartiteGraph_inr (α := Fin 2) (β := Fin 3) j
  have hfin : G.degreeFinset = {2, 3} := by
    rw [degreeFinset_completeBipartiteGraph, Fintype.card_fin, Fintype.card_fin, Finset.pair_comm]
  have hap : G.degreeFinset = (Finset.range 2).image fun i ↦ 3 - i * 1 := by
    rw [hfin]
    decide
  have hc : G.degreeComplexity = 2 :=
    G.degreeComplexity_eq_of_degreeFinset_eq_image_sub_mul (by omega) (by omega) hap
  have hmax : G.maxDegree = 3 :=
    G.maxDegree_eq_of_degreeFinset_eq_image_sub_mul (by omega) hap
  have hmin : G.minDegree = 2 := by
    simpa using G.minDegree_eq_sub_of_degreeFinset_eq_image_sub_mul (by omega) hap
  exact ⟨inferInstance, hl, hr, hfin, hc, by omega⟩

/-- Concrete `[Nontrivial]` sharp pigeonhole witness: `completeBipartiteGraph (Fin 1) (Fin 2)` has
degree finset `{1, 2}` and degree complexity `2 = Fintype.card (Fin 1 ⊕ Fin 2) - 1`. -/
theorem degreeComplexity_completeBipartiteGraph_one_two_witness
    [DecidableRel (completeBipartiteGraph (Fin 1) (Fin 2)).Adj] :
    let G := completeBipartiteGraph (Fin 1) (Fin 2)
    Nontrivial (Fin 1 ⊕ Fin 2) ∧
      G.degreeFinset = {1, 2} ∧
      G.degreeComplexity = 2 ∧
      G.degreeComplexity = Fintype.card (Fin 1 ⊕ Fin 2) - 1 := by
  intro G
  have hfin : G.degreeFinset = {1, 2} := by
    rw [degreeFinset_completeBipartiteGraph, Fintype.card_fin, Fintype.card_fin, Finset.pair_comm]
  have hc : G.degreeComplexity = 2 :=
    degreeComplexity_completeBipartiteGraph_of_ne (Fin 1) (Fin 2) (by decide)
  have hcard : Fintype.card (Fin 1 ⊕ Fin 2) = 3 := by decide
  exact ⟨inferInstance, hfin, hc, by omega⟩

/-- Concrete `[Nontrivial]` disconnected-isolated pigeonhole witness: the empty graph on `Fin 3`
has degree complexity `1 ≤ Fintype.card (Fin 3) - 1` and distinct vertices of equal degree. -/
theorem degreeComplexity_bot_fin_three_witness :
    let G : SimpleGraph (Fin 3) := ⊥
    Nontrivial (Fin 3) ∧
      G.degreeComplexity = 1 ∧
      G.degreeComplexity ≤ Fintype.card (Fin 3) - 1 ∧
      ∃ u v : Fin 3, u ≠ v ∧ G.degree u = G.degree v := by
  intro G
  refine ⟨inferInstance, degreeComplexity_bot,
    G.degreeComplexity_le_card_sub_one (by decide),
    G.exists_ne_degree_eq (by decide)⟩

end Witnesses

end SimpleGraph
