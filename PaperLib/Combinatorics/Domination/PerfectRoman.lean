module

public import PaperLib.Combinatorics.Domination.RomanDomination
public import PaperLib.Combinatorics.Domination.PerfectDomination
public import PaperLib.Combinatorics.TotalDomination.Basic

/-!
# Perfect Roman Domination, Perfect Roman Graphs, and Total Roman Domination

Reusable foundations for perfect Roman dominating functions
(`SimpleGraph.IsPerfectRomanDomination`), the perfect Roman domination number $\gamma_R^p(G)$
(`SimpleGraph.perfectRomanDominationNumber`), perfect Roman graphs
(`SimpleGraph.IsPerfectRomanGraph`), total Roman dominating functions
(`SimpleGraph.IsTotalRomanDomination`), and the total Roman domination number $\gamma_{tR}(G)$
(`SimpleGraph.totalRomanDominationNumber`) on `SimpleGraph` carriers under standard Lean axioms.

## Main declarations

- **Perfect Roman dominating functions**: `SimpleGraph.IsPerfectRomanDomination`,
  `SimpleGraph.isPerfectRomanDomination_def`, `SimpleGraph.isPerfectRomanDomination_iff`,
  `SimpleGraph.IsPerfectRomanDomination.isRomanDomination`,
  `SimpleGraph.IsPerfectRomanDomination.le_two`,
  `SimpleGraph.IsPerfectRomanDomination.existsUnique_adj_eq_two`,
  `SimpleGraph.isPerfectRomanDomination_const_one`,
  `SimpleGraph.isPerfectRomanDomination_two_mul_indicator_of_isPerfectDomination`,
  `SimpleGraph.isPerfectRomanDomination_two_mul_indicator_of_isPerfectCode`,
  `SimpleGraph.isPerfectDomination_of_isPerfectRomanDomination_ne_one`,
  `SimpleGraph.Iso.isPerfectRomanDomination_comp_symm_iff`,
  `SimpleGraph.Iso.isPerfectRomanDomination_comp_iff`,
  `SimpleGraph.decidableIsPerfectRomanDomination`,
  `SimpleGraph.exists_isPerfectRomanDomination`,
  `SimpleGraph.exists_not_isPerfectRomanDomination`.
- **Perfect Roman domination number**: `SimpleGraph.perfectRomanDominationNumber`,
  `SimpleGraph.perfectRomanDominationNumber_def`,
  `SimpleGraph.exists_isPerfectRomanDomination_sum_eq_perfectRomanDominationNumber`,
  `SimpleGraph.perfectRomanDominationNumber_le_of_isPerfectRomanDomination`,
  `SimpleGraph.perfectRomanDominationNumber_le_card`,
  `SimpleGraph.perfectRomanDominationNumber_le_two_mul_card`,
  `SimpleGraph.romanDominationNumber_le_perfectRomanDominationNumber`,
  `SimpleGraph.perfectRomanDominationNumber_le_two_mul_perfectDominationNumber`,
  `SimpleGraph.IsPerfectCode.perfectRomanDominationNumber_le_two_mul_dominationNumber`,
`SimpleGraph.IsEfficientClosedDomination.perfectRomanDominationNumber_le_two_mul_dominationNumber`,
  `SimpleGraph.Iso.perfectRomanDominationNumber_eq`,
  `SimpleGraph.perfectRomanDominationNumber_of_isEmpty`,
  `SimpleGraph.one_le_perfectRomanDominationNumber_of_nonempty`,
  `SimpleGraph.perfectRomanDominationNumber_eq_zero_iff`,
  `SimpleGraph.two_le_perfectRomanDominationNumber_of_nontrivial`.
- **Perfect Roman graphs**: `SimpleGraph.IsPerfectRomanGraph`,
  `SimpleGraph.isPerfectRomanGraph_def`, `SimpleGraph.isPerfectRomanGraph_iff`,
  `SimpleGraph.Iso.isPerfectRomanGraph_iff`,
  `SimpleGraph.isPerfectRomanGraph_iff_exists_isPerfectRomanDomination_ne_one`.
- **Total Roman domination**: `SimpleGraph.IsTotalRomanDomination`,
  `SimpleGraph.isTotalRomanDomination_def`, `SimpleGraph.isTotalRomanDomination_iff`,
  `SimpleGraph.IsTotalRomanDomination.isRomanDomination`,
  `SimpleGraph.IsTotalRomanDomination.isTotalDominatingSet`,
  `SimpleGraph.isTotalRomanDomination_iff_forall_ne_zero`,
  `SimpleGraph.IsTotalRomanDomination.of_le`, `SimpleGraph.isTotalRomanDomination_const_one`,
  `SimpleGraph.isTotalRomanDomination_two_mul_indicator_of_isTotalDominatingSet`,
  `SimpleGraph.Iso.isTotalRomanDomination_comp_symm_iff`,
  `SimpleGraph.Iso.isTotalRomanDomination_comp_iff`, `SimpleGraph.decidableIsTotalRomanDomination`,
  `SimpleGraph.totalRomanDominationNumber`, `SimpleGraph.totalRomanDominationNumber_def`,
  `SimpleGraph.exists_isTotalRomanDomination_sum_eq_totalRomanDominationNumber`,
  `SimpleGraph.totalRomanDominationNumber_le_of_isTotalRomanDomination`,
  `SimpleGraph.totalRomanDominationNumber_le_card`,
  `SimpleGraph.totalRomanDominationNumber_le_two_mul_card`,
  `SimpleGraph.romanDominationNumber_le_totalRomanDominationNumber`,
  `SimpleGraph.totalDominationNumber_le_totalRomanDominationNumber`,
  `SimpleGraph.totalRomanDominationNumber_le_two_mul_totalDominationNumber`,
  `SimpleGraph.HasNoIsolatedVertices.two_mul_dominationNumber_le_card`,
  `SimpleGraph.two_mul_dominationNumber_le_totalRomanDominationNumber`,
  `SimpleGraph.Iso.totalRomanDominationNumber_eq`,
  `SimpleGraph.totalRomanDominationNumber_of_isEmpty`,
  `SimpleGraph.two_le_totalRomanDominationNumber_of_nonempty`,
  `SimpleGraph.totalRomanDominationNumber_le_of_le`.
- **Exact evaluations and separating witnesses**:
  `SimpleGraph.perfectRomanDominationNumber_top`, `SimpleGraph.isPerfectRomanGraph_top`,
  `SimpleGraph.totalRomanDominationNumber_top_fin_two`,
  `SimpleGraph.totalRomanDominationNumber_top_of_three_le`,
  `SimpleGraph.perfectRomanDominationNumber_starGraph_four`,
  `SimpleGraph.isPerfectRomanGraph_starGraph_four`,
  `SimpleGraph.perfectRomanDominationNumber_cycleGraph_four`,
  `SimpleGraph.not_isPerfectRomanGraph_cycleGraph_four`,
  `SimpleGraph.perfectRomanDominationNumber_cycleGraph_five`,
  `SimpleGraph.not_isPerfectRomanGraph_cycleGraph_five`,
  `SimpleGraph.perfectRomanDominationNumber_cycleGraph_six`,
  `SimpleGraph.isPerfectRomanGraph_cycleGraph_six`.
-/

@[expose] public section

namespace SimpleGraph

open PaperLib.SimpleGraph

/-! ### 1. Perfect Roman Dominating Functions -/

section PerfectRomanDomination

variable {V W : Type*}

/-- A function $f : V \to \mathbb{N}$ is a **perfect Roman dominating function** of `G` if every
vertex receives weight at most `2` and every vertex of weight `0` is adjacent to a unique vertex
of weight `2`. -/
def IsPerfectRomanDomination (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  (∀ v, f v ≤ 2) ∧ ∀ u, f u = 0 → ∃! v, f v = 2 ∧ G.Adj u v

lemma isPerfectRomanDomination_def (G : SimpleGraph V) (f : V → ℕ) :
    G.IsPerfectRomanDomination f =
      ((∀ v, f v ≤ 2) ∧ ∀ u, f u = 0 → ∃! v, f v = 2 ∧ G.Adj u v) := rfl

@[simp, grind =]
lemma isPerfectRomanDomination_iff (G : SimpleGraph V) (f : V → ℕ) :
    G.IsPerfectRomanDomination f ↔
      (∀ v, f v ≤ 2) ∧ ∀ u, f u = 0 → ∃! v, f v = 2 ∧ G.Adj u v := Iff.rfl

/-- Every perfect Roman dominating function is a Roman dominating function. -/
lemma IsPerfectRomanDomination.isRomanDomination {G : SimpleGraph V} {f : V → ℕ}
    (hf : G.IsPerfectRomanDomination f) : G.IsRomanDomination f :=
  (G.isRomanDomination_iff f).mpr ⟨hf.1, fun u hu ↦ (hf.2 u hu).exists⟩

/-- Every vertex receives weight at most `2` under a perfect Roman dominating function. -/
lemma IsPerfectRomanDomination.le_two {G : SimpleGraph V} {f : V → ℕ}
    (hf : G.IsPerfectRomanDomination f) (v : V) : f v ≤ 2 := hf.1 v

/-- Every vertex of weight `0` under a perfect Roman dominating function has a unique neighbor of
weight `2`. -/
lemma IsPerfectRomanDomination.existsUnique_adj_eq_two {G : SimpleGraph V} {f : V → ℕ}
    (hf : G.IsPerfectRomanDomination f) {u : V} (hu : f u = 0) :
    ∃! v, f v = 2 ∧ G.Adj u v := hf.2 u hu

/-- The constant weight-`1` function is a perfect Roman dominating function on every graph. -/
lemma isPerfectRomanDomination_const_one (G : SimpleGraph V) :
    G.IsPerfectRomanDomination (fun _ ↦ 1) :=
  ⟨fun _ ↦ by simp, fun _ h ↦ absurd h one_ne_zero⟩

/-- Twice the indicator function of any perfect dominating set `S` is a perfect Roman dominating
function on `G`. -/
lemma isPerfectRomanDomination_two_mul_indicator_of_isPerfectDomination
    {G : SimpleGraph V} {S : Set V} (hS : G.IsPerfectDomination S) :
    G.IsPerfectRomanDomination (2 * S.indicator 1) := by
  classical
  refine ⟨fun v ↦ ?_, fun u hu ↦ ?_⟩
  · by_cases hv : v ∈ S <;> simp [hv]
  · have huS : u ∉ S := fun hmem ↦ by simp [hmem] at hu
    obtain ⟨v, ⟨hvS, hadj⟩, huniq⟩ := (G.isPerfectDomination_iff S).mp hS u huS
    refine ⟨v, ⟨by simp [hvS], hadj⟩, fun v' ⟨hv'2, hadj'⟩ ↦ ?_⟩
    have hv'S : v' ∈ S := by
      by_contra hv'n
      simp [hv'n] at hv'2
    exact huniq v' ⟨hv'S, hadj'⟩

/-- Twice the indicator function of any perfect code `C` is a perfect Roman dominating function on
`G`. -/
lemma isPerfectRomanDomination_two_mul_indicator_of_isPerfectCode
    {G : SimpleGraph V} {C : Set V} (hC : G.IsPerfectCode C) :
    G.IsPerfectRomanDomination (2 * C.indicator 1) :=
  isPerfectRomanDomination_two_mul_indicator_of_isPerfectDomination hC.isPerfectDomination

/-- If `f` is a perfect Roman dominating function taking no value `1`, then `{v | f v = 2}` is a
perfect dominating set of `G`. -/
lemma isPerfectDomination_of_isPerfectRomanDomination_ne_one
    {G : SimpleGraph V} {f : V → ℕ} (hf : G.IsPerfectRomanDomination f)
    (hne : ∀ v, f v ≠ 1) :
    G.IsPerfectDomination {v | f v = 2} := by
  rw [isPerfectDomination_iff]
  intro u hu
  have hu2 : f u ≠ 2 := hu
  have hle : f u ≤ 2 := hf.le_two u
  have hne1 : f u ≠ 1 := hne u
  have hu0 : f u = 0 := by omega
  exact hf.existsUnique_adj_eq_two hu0

/-- Graph isomorphisms preserve perfect Roman dominating functions via precomposition with the
inverse map. -/
lemma Iso.isPerfectRomanDomination_comp_symm_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (f : V → ℕ) :
    H.IsPerfectRomanDomination (f ∘ e.symm) ↔ G.IsPerfectRomanDomination f := by
  simp only [isPerfectRomanDomination_iff, Function.comp_apply]
  refine and_congr
    ⟨fun h v ↦ by simpa using h (e v), fun h w ↦ h (e.symm w)⟩
    ⟨fun h v hv ↦ ?_, fun h w hw ↦ ?_⟩
  · obtain ⟨w, ⟨hw2, hadj⟩, huniq⟩ := h (e v) (by simpa using hv)
    refine ⟨e.symm w, ⟨hw2, e.map_adj_iff.mp (by simpa using hadj)⟩, ?_⟩
    rintro v' ⟨hv'2, hadj'⟩
    exact e.injective <| by
      simpa using huniq (e v') ⟨by simpa using hv'2, by simpa using e.map_adj_iff.mpr hadj'⟩
  · obtain ⟨v, ⟨hv2, hadj⟩, huniq⟩ := h (e.symm w) hw
    refine ⟨e v, ⟨by simpa using hv2, by simpa using e.map_adj_iff.mpr hadj⟩, ?_⟩
    rintro w' ⟨hw'2, hadj'⟩
    exact e.symm.injective <| by
      simpa using huniq (e.symm w') ⟨hw'2, e.map_adj_iff.mp (by simpa using hadj')⟩

/-- Graph isomorphisms preserve perfect Roman dominating functions via precomposition. -/
lemma Iso.isPerfectRomanDomination_comp_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (g : W → ℕ) :
    G.IsPerfectRomanDomination (g ∘ e) ↔ H.IsPerfectRomanDomination g := by
  have h : g ∘ e = g ∘ e.symm.symm := rfl
  rw [h]
  exact e.symm.isPerfectRomanDomination_comp_symm_iff g

/-- Decidability of perfect Roman domination for a weight function on a finite decidable graph. -/
instance decidableIsPerfectRomanDomination [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V → ℕ) : Decidable (G.IsPerfectRomanDomination f) :=
  decidable_of_iff'
    ((∀ v, f v ≤ 2) ∧ ∀ u, f u = 0 → ∃ v, (f v = 2 ∧ G.Adj u v) ∧
      ∀ v', f v' = 2 ∧ G.Adj u v' → v' = v)
    (by
      rw [isPerfectRomanDomination_iff]
      rfl)

/-- Positive witness for `SimpleGraph.IsPerfectRomanDomination`: the constant weight-`1` function
is perfect Roman dominating on every graph. -/
theorem exists_isPerfectRomanDomination (G : SimpleGraph V) :
    ∃ f : V → ℕ, G.IsPerfectRomanDomination f :=
  ⟨fun _ ↦ 1, G.isPerfectRomanDomination_const_one⟩

/-- Negative witness for `SimpleGraph.IsPerfectRomanDomination`: on any nonempty vertex type, the
all-zero function is never a perfect Roman dominating function. -/
theorem exists_not_isPerfectRomanDomination [Nonempty V] (G : SimpleGraph V) :
    ∃ f : V → ℕ, ¬ G.IsPerfectRomanDomination f :=
  ⟨fun _ ↦ 0, fun h ↦ h.isRomanDomination |> fun hR ↦ by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    obtain ⟨_, hv2, _⟩ := hR.exists_adj_eq_two (u := v₀) rfl
    omega⟩

end PerfectRomanDomination

/-! ### 2. Perfect Roman Domination Number and Bounds -/

section PerfectRomanDominationNumber

variable {V W : Type*}

/-- The **perfect Roman domination number** $\gamma_R^p(G)$ of a finite graph `G`: the minimum
total weight $\sum_{v \in V} f(v)$ of a perfect Roman dominating function $f : V \to \mathbb{N}$
on `G`. -/
noncomputable def perfectRomanDominationNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {w | w ≤ 2 * Fintype.card V ∧
    ∃ f : V → ℕ, G.IsPerfectRomanDomination f ∧ ∑ v, f v = w}

lemma perfectRomanDominationNumber_def [Fintype V] (G : SimpleGraph V) :
    G.perfectRomanDominationNumber =
      sInf {w | ∃ f : V → ℕ, G.IsPerfectRomanDomination f ∧ ∑ v, f v = w} := by
  rw [perfectRomanDominationNumber]; congr 1; ext w
  refine ⟨fun ⟨_, h⟩ ↦ h, fun ⟨f, hf, hw⟩ ↦ ⟨?_, f, hf, hw⟩⟩
  calc w = ∑ v, f v := hw.symm
    _ ≤ ∑ _ : V, 2 := Finset.sum_le_sum fun v _ ↦ hf.le_two v
    _ = 2 * Fintype.card V := by simp [mul_comm]

/-- Every finite graph admits a perfect Roman dominating function achieving its perfect Roman
domination number. -/
theorem exists_isPerfectRomanDomination_sum_eq_perfectRomanDominationNumber [Fintype V]
    (G : SimpleGraph V) :
    ∃ f : V → ℕ, G.IsPerfectRomanDomination f ∧ ∑ v, f v = G.perfectRomanDominationNumber := by
  rw [perfectRomanDominationNumber_def]
  exact Nat.sInf_mem (s := {w | ∃ f : V → ℕ, G.IsPerfectRomanDomination f ∧ ∑ v, f v = w})
    ⟨Fintype.card V, fun _ ↦ 1, G.isPerfectRomanDomination_const_one, by simp⟩

/-- The total weight of any perfect Roman dominating function bounds `perfectRomanDominationNumber`
from above. -/
lemma perfectRomanDominationNumber_le_of_isPerfectRomanDomination [Fintype V]
    {G : SimpleGraph V} {f : V → ℕ} (hf : G.IsPerfectRomanDomination f) :
    G.perfectRomanDominationNumber ≤ ∑ v, f v := by
  rw [perfectRomanDominationNumber_def]; exact Nat.sInf_le ⟨f, hf, rfl⟩

/-- The perfect Roman domination number of a finite graph never exceeds its vertex
cardinality. -/
lemma perfectRomanDominationNumber_le_card [Fintype V] (G : SimpleGraph V) :
    G.perfectRomanDominationNumber ≤ Fintype.card V :=
  (G.perfectRomanDominationNumber_le_of_isPerfectRomanDomination
    G.isPerfectRomanDomination_const_one).trans_eq (by simp)

/-- The perfect Roman domination number of a finite graph never exceeds twice its vertex
cardinality. -/
lemma perfectRomanDominationNumber_le_two_mul_card [Fintype V] (G : SimpleGraph V) :
    G.perfectRomanDominationNumber ≤ 2 * Fintype.card V :=
  G.perfectRomanDominationNumber_le_card.trans (by omega)

/-- Every finite graph satisfies $\gamma_R(G) \le \gamma_R^p(G)$. -/
theorem romanDominationNumber_le_perfectRomanDominationNumber [Fintype V] (G : SimpleGraph V) :
    G.romanDominationNumber ≤ G.perfectRomanDominationNumber := by
  obtain ⟨f, hf, hsum⟩ := G.exists_isPerfectRomanDomination_sum_eq_perfectRomanDominationNumber
  exact (G.romanDominationNumber_le_of_isRomanDomination hf.isRomanDomination).trans_eq hsum

/-- Every finite graph satisfies $\gamma_R^p(G) \le 2\gamma_p(G)$. -/
theorem perfectRomanDominationNumber_le_two_mul_perfectDominationNumber [Fintype V]
    (G : SimpleGraph V) :
    G.perfectRomanDominationNumber ≤ 2 * G.perfectDominationNumber := by
  classical
  obtain ⟨S, hS, hcard⟩ := G.exists_isPerfectDomination_card_eq_perfectDominationNumber
  let f : V → ℕ := 2 * (S : Set V).indicator 1
  have hP : G.IsPerfectRomanDomination f :=
    isPerfectRomanDomination_two_mul_indicator_of_isPerfectDomination hS
  have hsum : ∑ v : V, f v = 2 * S.card := by
    have hite : ∀ v : V, f v = if v ∈ S then 2 else 0 := fun v ↦ by
      by_cases hv : v ∈ S <;> simp [f, hv]
    simp [hite, Finset.sum_ite_mem, mul_comm]
  exact (G.perfectRomanDominationNumber_le_of_isPerfectRomanDomination hP).trans_eq
    (by rw [hsum, hcard])

/-- If `G` admits a perfect code `C`, then $\gamma_R^p(G) \le 2\gamma(G)$. -/
theorem IsPerfectCode.perfectRomanDominationNumber_le_two_mul_dominationNumber [Fintype V]
    {G : SimpleGraph V} {C : Set V} (hC : G.IsPerfectCode C) :
    G.perfectRomanDominationNumber ≤ 2 * G.dominationNumber := by
  calc G.perfectRomanDominationNumber
      ≤ 2 * G.perfectDominationNumber :=
        G.perfectRomanDominationNumber_le_two_mul_perfectDominationNumber
    _ = 2 * Nat.card C := by rw [hC.perfectDominationNumber_eq]
    _ = 2 * G.dominationNumber := by rw [hC.dominationNumber_eq]

/-- If `G` admits efficient closed domination, then $\gamma_R^p(G) \le 2\gamma(G)$. -/
theorem IsEfficientClosedDomination.perfectRomanDominationNumber_le_two_mul_dominationNumber
    [Fintype V] {G : SimpleGraph V} (hG : G.IsEfficientClosedDomination) :
    G.perfectRomanDominationNumber ≤ 2 * G.dominationNumber := by
  rw [← hG.perfectDominationNumber_eq_dominationNumber]
  exact G.perfectRomanDominationNumber_le_two_mul_perfectDominationNumber

/-- Isomorphic finite graphs have equal perfect Roman domination numbers. -/
lemma Iso.perfectRomanDominationNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    G.perfectRomanDominationNumber = H.perfectRomanDominationNumber := by
  rw [perfectRomanDominationNumber_def, perfectRomanDominationNumber_def]; congr 1; ext w
  refine ⟨fun ⟨f, hf, hw⟩ ↦ ⟨f ∘ e.symm, (e.isPerfectRomanDomination_comp_symm_iff f).mpr hf, ?_⟩,
    fun ⟨g, hg, hw⟩ ↦ ⟨g ∘ e.symm.symm, (e.symm.isPerfectRomanDomination_comp_symm_iff g).mpr hg,
      ?_⟩⟩
  · exact (Equiv.sum_comp e.toEquiv.symm f).trans hw
  · exact (Equiv.sum_comp e.symm.symm.toEquiv g).trans hw

@[simp]
lemma perfectRomanDominationNumber_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    G.perfectRomanDominationNumber = 0 :=
  Nat.eq_zero_of_le_zero (G.perfectRomanDominationNumber_le_card.trans_eq Fintype.card_eq_zero)

/-- Every nonempty finite graph has perfect Roman domination number at least `1`. -/
lemma one_le_perfectRomanDominationNumber_of_nonempty [Fintype V] [Nonempty V]
    (G : SimpleGraph V) : 1 ≤ G.perfectRomanDominationNumber :=
  G.one_le_romanDominationNumber_of_nonempty.trans
    G.romanDominationNumber_le_perfectRomanDominationNumber

@[grind =]
lemma perfectRomanDominationNumber_eq_zero_iff [Fintype V] (G : SimpleGraph V) :
    G.perfectRomanDominationNumber = 0 ↔ IsEmpty V :=
  ⟨fun h ↦ not_nonempty_iff.mp fun _ ↦ by
    have := G.one_le_perfectRomanDominationNumber_of_nonempty; omega,
    fun _ ↦ G.perfectRomanDominationNumber_of_isEmpty⟩

/-- Every finite graph on at least two vertices has perfect Roman domination number at least `2`. -/
theorem two_le_perfectRomanDominationNumber_of_nontrivial [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) : 2 ≤ G.perfectRomanDominationNumber :=
  G.two_le_romanDominationNumber_of_nontrivial.trans
    G.romanDominationNumber_le_perfectRomanDominationNumber

end PerfectRomanDominationNumber

/-! ### 3. Perfect Roman Graphs -/

section PerfectRomanGraphs

variable {V W : Type*}

/-- A finite graph `G` is a **perfect Roman graph** if $\gamma_R^p(G) = 2\gamma_p(G)$. -/
def IsPerfectRomanGraph [Fintype V] (G : SimpleGraph V) : Prop :=
  G.perfectRomanDominationNumber = 2 * G.perfectDominationNumber

lemma isPerfectRomanGraph_def [Fintype V] (G : SimpleGraph V) :
    G.IsPerfectRomanGraph = (G.perfectRomanDominationNumber = 2 * G.perfectDominationNumber) :=
  rfl

@[simp, grind =]
lemma isPerfectRomanGraph_iff [Fintype V] (G : SimpleGraph V) :
    G.IsPerfectRomanGraph ↔ G.perfectRomanDominationNumber = 2 * G.perfectDominationNumber :=
  Iff.rfl

/-- Graph isomorphisms preserve the perfect Roman graph property. -/
lemma Iso.isPerfectRomanGraph_iff [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : G.IsPerfectRomanGraph ↔ H.IsPerfectRomanGraph := by
  rw [SimpleGraph.isPerfectRomanGraph_iff, SimpleGraph.isPerfectRomanGraph_iff,
    e.perfectRomanDominationNumber_eq, e.perfectDominationNumber_eq]

/-- A finite graph `G` is a perfect Roman graph iff it admits a minimum-weight perfect Roman
dominating function taking no value `1`. -/
theorem isPerfectRomanGraph_iff_exists_isPerfectRomanDomination_ne_one [Fintype V]
    (G : SimpleGraph V) :
    G.IsPerfectRomanGraph ↔
      ∃ f : V → ℕ, G.IsPerfectRomanDomination f ∧
        ∑ v, f v = G.perfectRomanDominationNumber ∧ ∀ v, f v ≠ 1 := by
  classical
  rw [isPerfectRomanGraph_iff]
  refine ⟨fun hG ↦ ?_, ?_⟩
  · obtain ⟨S, hS, hcard⟩ := G.exists_isPerfectDomination_card_eq_perfectDominationNumber
    let f : V → ℕ := 2 * (S : Set V).indicator 1
    have hP : G.IsPerfectRomanDomination f :=
      isPerfectRomanDomination_two_mul_indicator_of_isPerfectDomination hS
    have hsum : ∑ v : V, f v = 2 * S.card := by
      have hite : ∀ v : V, f v = if v ∈ S then 2 else 0 := fun v ↦ by
        by_cases hv : v ∈ S <;> simp [f, hv]
      simp [hite, Finset.sum_ite_mem, mul_comm]
    refine ⟨f, hP, hsum.trans (by rw [hcard, hG]), fun v hv1 ↦ ?_⟩
    by_cases hv : v ∈ S <;> simp [f, hv] at hv1
  · rintro ⟨f, hf, hsum, hne1⟩
    have hS : G.IsPerfectDomination {v | f v = 2} :=
      isPerfectDomination_of_isPerfectRomanDomination_ne_one hf hne1
    let S : Finset V := Finset.univ.filter fun v ↦ f v = 2
    have hS_fin : G.IsPerfectDomination (S : Set V) := by
      simpa [S] using hS
    have hle_pdom : G.perfectDominationNumber ≤ S.card :=
      G.perfectDominationNumber_le_of_isPerfectDomination hS_fin
    have hsum_eq : ∑ v : V, f v = 2 * S.card := by
      have hite : ∀ v : V, f v = if v ∈ S then 2 else 0 := fun v ↦ by
        by_cases hv : v ∈ S
        · have hv2 : f v = 2 := (Finset.mem_filter.mp hv).2
          simp [hv, hv2]
        · have hv2 : f v ≠ 2 := fun h ↦ hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
          have hle : f v ≤ 2 := hf.le_two v
          have hv1 : f v ≠ 1 := hne1 v
          have hv0 : f v = 0 := by omega
          simp [hv, hv0]
      simp [hite, Finset.sum_ite_mem, mul_comm]
    have hge : 2 * G.perfectDominationNumber ≤ G.perfectRomanDominationNumber := by omega
    exact le_antisymm G.perfectRomanDominationNumber_le_two_mul_perfectDominationNumber hge

end PerfectRomanGraphs

/-! ### 4. Total Roman Domination -/

section TotalRomanDomination

variable {V W : Type*}

/-- A function $f : V \to \mathbb{N}$ is a **total Roman dominating function** of `G` if `f` is a
Roman dominating function and its support $\{v \in V \mid f(v) \ne 0\}$ is a total dominating set
of `G`. -/
def IsTotalRomanDomination (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  G.IsRomanDomination f ∧ IsTotalDominatingSet G {v | f v ≠ 0}

lemma isTotalRomanDomination_def (G : SimpleGraph V) (f : V → ℕ) :
    G.IsTotalRomanDomination f =
      (G.IsRomanDomination f ∧ IsTotalDominatingSet G {v | f v ≠ 0}) := rfl

@[simp, grind =]
lemma isTotalRomanDomination_iff (G : SimpleGraph V) (f : V → ℕ) :
    G.IsTotalRomanDomination f ↔
      G.IsRomanDomination f ∧ IsTotalDominatingSet G {v | f v ≠ 0} := Iff.rfl

/-- Every total Roman dominating function is a Roman dominating function. -/
lemma IsTotalRomanDomination.isRomanDomination {G : SimpleGraph V} {f : V → ℕ}
    (hf : G.IsTotalRomanDomination f) : G.IsRomanDomination f := hf.1

/-- The support $\{v \in V \mid f(v) \ne 0\}$ of any total Roman dominating function is a total
dominating set of `G`. -/
lemma IsTotalRomanDomination.isTotalDominatingSet {G : SimpleGraph V} {f : V → ℕ}
    (hf : G.IsTotalRomanDomination f) : IsTotalDominatingSet G {v | f v ≠ 0} := hf.2

/-- A Roman dominating function `f` is total Roman dominating iff every vertex of nonzero weight
has a neighbor of nonzero weight. -/
theorem isTotalRomanDomination_iff_forall_ne_zero (G : SimpleGraph V) (f : V → ℕ) :
    G.IsTotalRomanDomination f ↔
      G.IsRomanDomination f ∧ ∀ v, f v ≠ 0 → ∃ w, f w ≠ 0 ∧ G.Adj v w := by
  rw [isTotalRomanDomination_iff, isTotalDominatingSet_iff]
  refine and_congr_right fun hR ↦ ⟨fun h v _ ↦ h v, fun h v ↦ ?_⟩
  by_cases hv : f v = 0
  · obtain ⟨w, hw2, hadj⟩ := hR.exists_adj_eq_two hv
    exact ⟨w, fun h0 ↦ by simp [h0] at hw2, hadj⟩
  · exact h v hv

/-- Total Roman dominating functions are preserved under passing to spanning supergraphs. -/
lemma IsTotalRomanDomination.of_le {G H : SimpleGraph V} {f : V → ℕ}
    (hf : G.IsTotalRomanDomination f) (hGH : G ≤ H) : H.IsTotalRomanDomination f :=
  ⟨hf.isRomanDomination.of_le hGH, hf.isTotalDominatingSet.of_le hGH⟩

/-- On any graph with no isolated vertices, the constant weight-`1` function is a total Roman
dominating function. -/
lemma isTotalRomanDomination_const_one {G : SimpleGraph V} (hG : G.HasNoIsolatedVertices) :
    G.IsTotalRomanDomination (fun _ ↦ 1) := by
  refine ⟨G.isRomanDomination_const_one, ?_⟩
  have huniv : {_v : V | (1 : ℕ) ≠ 0} = Set.univ := by ext; simp
  rw [huniv]
  exact (isTotalDominatingSet_univ_iff G).mpr hG

/-- Twice the indicator function of any total dominating set `S` is a total Roman dominating
function on `G`. -/
lemma isTotalRomanDomination_two_mul_indicator_of_isTotalDominatingSet
    {G : SimpleGraph V} {S : Set V} (hS : IsTotalDominatingSet G S) :
    G.IsTotalRomanDomination (2 * S.indicator 1) := by
  classical
  refine ⟨isRomanDomination_two_mul_indicator_of_isDominatingSet hS.isDominatingSet, ?_⟩
  have hsupp : {v : V | (2 * S.indicator (1 : V → ℕ)) v ≠ 0} = S := by
    ext v; by_cases hv : v ∈ S <;> simp [hv]
  rw [hsupp]
  exact hS

/-- Graph isomorphisms preserve total Roman dominating functions via precomposition with the
inverse map. -/
lemma Iso.isTotalRomanDomination_comp_symm_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (f : V → ℕ) :
    H.IsTotalRomanDomination (f ∘ e.symm) ↔ G.IsTotalRomanDomination f := by
  rw [isTotalRomanDomination_iff, isTotalRomanDomination_iff, e.isRomanDomination_comp_symm_iff]
  have himg : {w : W | (f ∘ e.symm) w ≠ 0} = e '' {v : V | f v ≠ 0} := by
    ext w
    simp only [Set.mem_ofPred_eq, Function.comp_apply, Set.mem_image]
    exact ⟨fun h ↦ ⟨e.symm w, h, e.apply_symm_apply w⟩, by rintro ⟨v, hv, rfl⟩; simpa using hv⟩
  rw [himg, PaperLib.SimpleGraph.Iso.isTotalDominatingSet_image_iff e]

/-- Graph isomorphisms preserve total Roman dominating functions via precomposition. -/
lemma Iso.isTotalRomanDomination_comp_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (g : W → ℕ) :
    G.IsTotalRomanDomination (g ∘ e) ↔ H.IsTotalRomanDomination g := by
  have h : g ∘ e = g ∘ e.symm.symm := rfl
  rw [h]
  exact e.symm.isTotalRomanDomination_comp_symm_iff g

/-- Decidability of total Roman domination for a weight function on a finite decidable graph. -/
instance decidableIsTotalRomanDomination [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℕ) : Decidable (G.IsTotalRomanDomination f) :=
  decidable_of_iff'
    (G.IsRomanDomination f ∧ ∀ v : V, ∃ u : V, f u ≠ 0 ∧ G.Adj v u)
    (by
      rw [isTotalRomanDomination_iff, isTotalDominatingSet_iff]
      rfl)

/-- The **total Roman domination number** $\gamma_{tR}(G)$ of a finite graph `G`: the minimum
total weight $\sum_{v \in V} f(v)$ of a total Roman dominating function $f : V \to \mathbb{N}$
on `G`. -/
noncomputable def totalRomanDominationNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {w | w ≤ 2 * Fintype.card V ∧
    ∃ f : V → ℕ, G.IsTotalRomanDomination f ∧ ∑ v, f v = w}

lemma totalRomanDominationNumber_def [Fintype V] (G : SimpleGraph V) :
    G.totalRomanDominationNumber =
      sInf {w | ∃ f : V → ℕ, G.IsTotalRomanDomination f ∧ ∑ v, f v = w} := by
  rw [totalRomanDominationNumber]; congr 1; ext w
  refine ⟨fun ⟨_, h⟩ ↦ h, fun ⟨f, hf, hw⟩ ↦ ⟨?_, f, hf, hw⟩⟩
  calc w = ∑ v, f v := hw.symm
    _ ≤ ∑ _ : V, 2 := Finset.sum_le_sum fun v _ ↦ hf.isRomanDomination.le_two v
    _ = 2 * Fintype.card V := by simp [mul_comm]

/-- Every finite graph with no isolated vertices admits a total Roman dominating function achieving
its total Roman domination number. -/
theorem exists_isTotalRomanDomination_sum_eq_totalRomanDominationNumber [Fintype V]
    {G : SimpleGraph V} (hG : G.HasNoIsolatedVertices) :
    ∃ f : V → ℕ, G.IsTotalRomanDomination f ∧ ∑ v, f v = G.totalRomanDominationNumber := by
  rw [totalRomanDominationNumber_def]
  exact Nat.sInf_mem (s := {w | ∃ f : V → ℕ, G.IsTotalRomanDomination f ∧ ∑ v, f v = w})
    ⟨Fintype.card V, fun _ ↦ 1, isTotalRomanDomination_const_one hG, by simp⟩

/-- The total weight of any total Roman dominating function bounds `totalRomanDominationNumber`
from above. -/
lemma totalRomanDominationNumber_le_of_isTotalRomanDomination [Fintype V]
    {G : SimpleGraph V} {f : V → ℕ} (hf : G.IsTotalRomanDomination f) :
    G.totalRomanDominationNumber ≤ ∑ v, f v := by
  rw [totalRomanDominationNumber_def]; exact Nat.sInf_le ⟨f, hf, rfl⟩

/-- The total Roman domination number of a finite graph without isolated vertices never exceeds
its vertex cardinality. -/
lemma totalRomanDominationNumber_le_card [Fintype V] {G : SimpleGraph V}
    (hG : G.HasNoIsolatedVertices) : G.totalRomanDominationNumber ≤ Fintype.card V :=
  (totalRomanDominationNumber_le_of_isTotalRomanDomination
    (isTotalRomanDomination_const_one hG)).trans_eq (by simp)

/-- The total Roman domination number of a finite graph without isolated vertices never exceeds
twice its vertex cardinality. -/
lemma totalRomanDominationNumber_le_two_mul_card [Fintype V] {G : SimpleGraph V}
    (hG : G.HasNoIsolatedVertices) : G.totalRomanDominationNumber ≤ 2 * Fintype.card V :=
  (totalRomanDominationNumber_le_card hG).trans (by omega)

/-- Every finite graph without isolated vertices satisfies
$\gamma_R(G) \le \gamma_{tR}(G)$. -/
theorem romanDominationNumber_le_totalRomanDominationNumber [Fintype V]
    {G : SimpleGraph V} (hG : G.HasNoIsolatedVertices) :
    G.romanDominationNumber ≤ G.totalRomanDominationNumber := by
  obtain ⟨f, hf, hsum⟩ := exists_isTotalRomanDomination_sum_eq_totalRomanDominationNumber hG
  exact (G.romanDominationNumber_le_of_isRomanDomination hf.isRomanDomination).trans_eq hsum

/-- Every finite graph without isolated vertices satisfies
$\gamma_t(G) \le \gamma_{tR}(G)$. -/
theorem totalDominationNumber_le_totalRomanDominationNumber [Fintype V]
    {G : SimpleGraph V} (hG : G.HasNoIsolatedVertices) :
    totalDominationNumber G ≤ G.totalRomanDominationNumber := by
  classical
  obtain ⟨f, hf, hsum⟩ := exists_isTotalRomanDomination_sum_eq_totalRomanDominationNumber hG
  let S : Finset V := Finset.univ.filter fun v ↦ f v ≠ 0
  have hS : IsTotalDominatingSet G (S : Set V) := by
    simpa [S, Set.ext_iff] using hf.isTotalDominatingSet
  have hcard : S.card ≤ ∑ v, f v := by
    calc S.card = ∑ _ ∈ S, 1 := by simp
      _ ≤ ∑ v ∈ S, f v := Finset.sum_le_sum fun v hv ↦
          Nat.pos_of_ne_zero (Finset.mem_filter.mp hv).2
      _ ≤ ∑ v, f v := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  exact (totalDominationNumber_le_of_isTotalDominatingSet hS).trans (hcard.trans_eq hsum)

/-- Every finite graph without isolated vertices satisfies
$\gamma_{tR}(G) \le 2\gamma_t(G)$. -/
theorem totalRomanDominationNumber_le_two_mul_totalDominationNumber [Fintype V]
    {G : SimpleGraph V} (hG : G.HasNoIsolatedVertices) :
    G.totalRomanDominationNumber ≤ 2 * totalDominationNumber G := by
  classical
  obtain ⟨S, hS, hcard⟩ := exists_isTotalDominatingSet_card_eq_totalDominationNumber hG
  let f : V → ℕ := 2 * (S : Set V).indicator 1
  have hT : G.IsTotalRomanDomination f :=
    isTotalRomanDomination_two_mul_indicator_of_isTotalDominatingSet hS
  have hsum : ∑ v : V, f v = 2 * S.card := by
    have hite : ∀ v : V, f v = if v ∈ S then 2 else 0 := fun v ↦ by
      by_cases hv : v ∈ S <;> simp [f, hv]
    simp [hite, Finset.sum_ite_mem, mul_comm]
  exact (totalRomanDominationNumber_le_of_isTotalRomanDomination hT).trans_eq
    (by rw [hsum, hcard])

/-- Ore's bound: every finite graph without isolated vertices satisfies
$2\gamma(G) \le |V(G)|$. -/
theorem HasNoIsolatedVertices.two_mul_dominationNumber_le_card [Fintype V]
    {G : SimpleGraph V} (hG : G.HasNoIsolatedVertices) :
    2 * G.dominationNumber ≤ Fintype.card V := by
  classical
  obtain ⟨D, hD, hcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  have hcompl : G.IsDominatingSet ((Finset.univ \ D : Finset V) : Set V) := by
    refine isDominatingSet_iff.mpr fun v ↦ or_iff_not_imp_left.mpr fun hv ↦ ?_
    have hvD : v ∈ D := by
      by_contra hnot
      exact hv (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnot⟩))
    by_contra! hnone
    obtain ⟨w, hvw⟩ := hG v
    have hwD : w ∈ D := by
      by_contra hw_not
      exact hnone w (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw_not⟩)) hvw
    have hw_er : w ∈ D.erase v := Finset.mem_erase.mpr ⟨hvw.ne.symm, hwD⟩
    have hDer : G.IsDominatingSet ((D.erase v : Finset V) : Set V) := by
      refine isDominatingSet_iff.mpr fun u ↦ or_iff_not_imp_left.mpr fun hu ↦ ?_
      by_cases huv : u = v
      · exact ⟨w, Finset.mem_coe.mpr hw_er, huv ▸ hvw⟩
      · have huD : u ∉ (D : Set V) := fun hm ↦
          hu (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨huv, hm⟩))
        obtain ⟨z, hzD, huz⟩ := (isDominatingSet_iff.mp hD u).resolve_left huD
        have hzv : z ≠ v := fun heq ↦
          hnone u (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huD⟩))
            (heq ▸ huz.symm)
        exact ⟨z, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hzv, hzD⟩), huz⟩
    have hle := G.dominationNumber_le_of_isDominatingSet hDer
    have her_card : (D.erase v).card = D.card - 1 := Finset.card_erase_of_mem hvD
    have hpos : 1 ≤ D.card := Finset.card_pos.mpr ⟨v, hvD⟩
    omega
  have hle_compl : G.dominationNumber ≤ (Finset.univ \ D).card :=
    G.dominationNumber_le_of_isDominatingSet hcompl
  have hsdiff : (Finset.univ \ D).card = Fintype.card V - D.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ]
  have hdle : D.card ≤ Fintype.card V := Finset.card_le_univ D
  omega

/-- Every finite graph without isolated vertices satisfies
$2\gamma(G) \le \gamma_{tR}(G)$. -/
theorem two_mul_dominationNumber_le_totalRomanDominationNumber [Fintype V]
    {G : SimpleGraph V} (hG : G.HasNoIsolatedVertices) :
    2 * G.dominationNumber ≤ G.totalRomanDominationNumber := by
  classical
  obtain ⟨f, hf, hsum⟩ := exists_isTotalRomanDomination_sum_eq_totalRomanDominationNumber hG
  let V₁ : Finset V := Finset.univ.filter fun v ↦ f v = 1
  let V₂ : Finset V := Finset.univ.filter fun v ↦ f v = 2
  let U : Finset V := V₁.filter fun u ↦ ∀ v ∈ V₂, ¬ G.Adj u v
  let W' : Finset V := U ∪ V₁.filter fun w ↦ ∃ u ∈ U, G.Adj w u
  have hU_sub : U ⊆ V₁ := Finset.filter_subset _ V₁
  have hW'_sub : W' ⊆ V₁ := Finset.union_subset hU_sub (Finset.filter_subset _ V₁)
  let H' : SimpleGraph {x : V // x ∈ W'} := G.induce (W' : Set V)
  have hH'_noiso : H'.HasNoIsolatedVertices := by
    intro ⟨x, hxW'⟩
    rcases Finset.mem_union.mp hxW' with hxU | hxN
    · obtain ⟨y, hy_supp, hxy⟩ :=
        (isTotalDominatingSet_iff G _).mp hf.isTotalDominatingSet x
      have hy_ne0 : f y ≠ 0 := hy_supp
      have hy_ne2 : f y ≠ 2 := fun hy2 ↦
        (Finset.mem_filter.mp hxU).2 y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy2⟩) hxy
      have hy1 : y ∈ V₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ y, by
        have := hf.isRomanDomination.le_two y; omega⟩
      have hyW' : y ∈ W' := Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hy1, ⟨x, hxU, hxy.symm⟩⟩)
      exact ⟨⟨y, hyW'⟩, hxy⟩
    · obtain ⟨_, u, huU, hxu⟩ := Finset.mem_filter.mp hxN
      exact ⟨⟨u, Finset.mem_union_left _ huU⟩, hxu⟩
  obtain ⟨D', hD', hD'card⟩ := H'.exists_isDominatingSet_card_eq_dominationNumber
  have hOre := hH'_noiso.two_mul_dominationNumber_le_card
  rw [Fintype.card_coe] at hOre
  let D₁ : Finset V := D'.image Subtype.val
  have hD₁_card : 2 * D₁.card ≤ V₁.card := by
    have him : D₁.card ≤ D'.card := Finset.card_image_le
    have hw_le : W'.card ≤ V₁.card := Finset.card_le_card hW'_sub
    omega
  have hdom_all : G.IsDominatingSet (((V₂ ∪ D₁ : Finset V) : Set V)) := by
    refine isDominatingSet_iff.mpr fun x ↦ or_iff_not_imp_left.mpr fun hx ↦ ?_
    have hxV₂ : x ∉ V₂ := fun h ↦ hx (Finset.mem_coe.mpr (Finset.mem_union_left _ h))
    have hxD₁ : x ∉ D₁ := fun h ↦ hx (Finset.mem_coe.mpr (Finset.mem_union_right _ h))
    by_cases hfx0 : f x = 0
    · obtain ⟨v, hv2, hxv⟩ := hf.isRomanDomination.exists_adj_eq_two hfx0
      exact ⟨v, Finset.mem_coe.mpr (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv2⟩)), hxv⟩
    · have hx1 : x ∈ V₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ x, by
        have hle := hf.isRomanDomination.le_two x
        have hne2 : f x ≠ 2 := fun h2 ↦ hxV₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h2⟩)
        omega⟩
      by_cases hxU : x ∈ U
      · have hxW' : x ∈ W' := Finset.mem_union_left _ hxU
        have hx_not_D' : (⟨x, hxW'⟩ : {z : V // z ∈ W'}) ∉ (D' : Set _) := fun hm ↦
          hxD₁ (Finset.mem_image_of_mem Subtype.val hm)
        obtain ⟨⟨w, hwW'⟩, hwD', hxw⟩ :=
          (isDominatingSet_iff.mp hD' ⟨x, hxW'⟩).resolve_left hx_not_D'
        exact ⟨w, Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.mem_image_of_mem Subtype.val hwD')), hxw⟩
      · have hex : ∃ v ∈ V₂, G.Adj x v := by
          by_contra! hall
          exact hxU (Finset.mem_filter.mpr ⟨hx1, hall⟩)
        obtain ⟨v, hvV₂, hxv⟩ := hex
        exact ⟨v, Finset.mem_coe.mpr (Finset.mem_union_left _ hvV₂), hxv⟩
  have hdom_le : G.dominationNumber ≤ V₂.card + D₁.card :=
    (G.dominationNumber_le_of_isDominatingSet hdom_all).trans (Finset.card_union_le V₂ D₁)
  have hsum_eq : ∑ v : V, f v = V₁.card + 2 * V₂.card := by
    have hpt : ∀ v : V,
        f v = (if f v = 1 then 1 else 0) + 2 * (if f v = 2 then 1 else 0) := fun v ↦ by
      have hv := hf.isRomanDomination.le_two v; split_ifs <;> omega
    rw [Finset.sum_congr rfl fun v _ ↦ hpt v, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.card_filter, Finset.card_filter]
  omega

/-- Isomorphic finite graphs have equal total Roman domination numbers. -/
lemma Iso.totalRomanDominationNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    G.totalRomanDominationNumber = H.totalRomanDominationNumber := by
  rw [totalRomanDominationNumber_def, totalRomanDominationNumber_def]; congr 1; ext w
  refine ⟨fun ⟨f, hf, hw⟩ ↦ ⟨f ∘ e.symm, (e.isTotalRomanDomination_comp_symm_iff f).mpr hf, ?_⟩,
    fun ⟨g, hg, hw⟩ ↦ ⟨g ∘ e.symm.symm, (e.symm.isTotalRomanDomination_comp_symm_iff g).mpr hg,
      ?_⟩⟩
  · exact (Equiv.sum_comp e.toEquiv.symm f).trans hw
  · exact (Equiv.sum_comp e.symm.symm.toEquiv g).trans hw

@[simp]
lemma totalRomanDominationNumber_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    G.totalRomanDominationNumber = 0 :=
  Nat.eq_zero_of_le_zero
    ((totalRomanDominationNumber_le_card (fun v ↦ isEmptyElim v)).trans_eq Fintype.card_eq_zero)

/-- Every nonempty finite graph without isolated vertices has
$\gamma_{tR}(G) \ge 2$. -/
theorem two_le_totalRomanDominationNumber_of_nonempty [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (hG : G.HasNoIsolatedVertices) :
    2 ≤ G.totalRomanDominationNumber :=
  (two_le_totalDominationNumber_of_nonempty hG).trans
    (totalDominationNumber_le_totalRomanDominationNumber hG)

/-- Passing to a spanning supergraph does not increase the total Roman domination number. -/
lemma totalRomanDominationNumber_le_of_le [Fintype V] {G H : SimpleGraph V} (hle : G ≤ H)
    (hG : G.HasNoIsolatedVertices) :
    H.totalRomanDominationNumber ≤ G.totalRomanDominationNumber := by
  obtain ⟨f, hf, hsum⟩ := exists_isTotalRomanDomination_sum_eq_totalRomanDominationNumber hG
  exact (totalRomanDominationNumber_le_of_isTotalRomanDomination (hf.of_le hle)).trans_eq hsum

end TotalRomanDomination

/-! ### 5. Exact Evaluations and Separating Witnesses -/

section Witnesses

private lemma perfectDominationNumber_top_eq_one {V : Type*} [Fintype V] [Nonempty V] :
    (⊤ : SimpleGraph V).perfectDominationNumber = 1 := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  rw [(isPerfectCode_top_singleton v₀).perfectDominationNumber_eq]
  simp

/-- Every nontrivial finite complete graph $K_n$ ($n \ge 2$) has perfect Roman domination number
`2`. -/
theorem perfectRomanDominationNumber_top {V : Type*} [Fintype V] [Nontrivial V] :
    (⊤ : SimpleGraph V).perfectRomanDominationNumber = 2 := by
  refine le_antisymm ?_ (⊤ : SimpleGraph V).two_le_perfectRomanDominationNumber_of_nontrivial
  calc (⊤ : SimpleGraph V).perfectRomanDominationNumber
      ≤ 2 * (⊤ : SimpleGraph V).perfectDominationNumber :=
        (⊤ : SimpleGraph V).perfectRomanDominationNumber_le_two_mul_perfectDominationNumber
    _ = 2 := by rw [perfectDominationNumber_top_eq_one]

/-- Every nontrivial finite complete graph $K_n$ ($n \ge 2$) is a perfect Roman graph:
$\gamma_R^p(K_n) = 2 = 2\gamma_p(K_n)$. -/
theorem isPerfectRomanGraph_top {V : Type*} [Fintype V] [Nontrivial V] :
    (⊤ : SimpleGraph V).IsPerfectRomanGraph := by
  rw [isPerfectRomanGraph_iff, perfectRomanDominationNumber_top,
    perfectDominationNumber_top_eq_one]

/-- The complete graph $K_2$ has total Roman domination number `2`. -/
theorem totalRomanDominationNumber_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).totalRomanDominationNumber = 2 :=
  le_antisymm
    ((totalRomanDominationNumber_le_card PaperLib.SimpleGraph.HasNoIsolatedVertices.top).trans_eq
      (by simp))
    (two_le_totalRomanDominationNumber_of_nonempty
      PaperLib.SimpleGraph.HasNoIsolatedVertices.top)

/-- Every complete graph $K_n$ with $n \ge 3$ has total Roman domination number `3`. -/
theorem totalRomanDominationNumber_top_of_three_le {V : Type*} [Fintype V]
    (hcard : 3 ≤ Fintype.card V) :
    (⊤ : SimpleGraph V).totalRomanDominationNumber = 3 := by
  classical
  obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
  let f : V → ℕ := fun x ↦ if x = u then 2 else if x = v then 1 else 0
  have hf : (⊤ : SimpleGraph V).IsTotalRomanDomination f := by
    rw [isTotalRomanDomination_iff_forall_ne_zero, isRomanDomination_iff]
    refine ⟨⟨fun x ↦ ?_, fun x hx0 ↦ ?_⟩, fun x _ ↦ ?_⟩
    · by_cases hxu : x = u <;> by_cases hxv : x = v <;> simp [f, hxu, hxv, huv.symm]
    · have hxu : x ≠ u := fun h ↦ by simp [f, h] at hx0
      exact ⟨u, by simp [f], (top_adj x u).mpr hxu⟩
    · by_cases hxu : x = u
      · exact ⟨v, by simp [f, huv.symm], (top_adj x v).mpr (hxu ▸ huv)⟩
      · exact ⟨u, by simp [f], (top_adj x u).mpr hxu⟩
  have hsum : ∑ x : V, f x = 3 := by
    have hite : ∀ x : V, f x = (if x = u then 2 else 0) + (if x = v then 1 else 0) :=
      fun x ↦ by by_cases hxu : x = u <;> simp [f, hxu, huv]
    simp [hite, Finset.sum_add_distrib]
  refine le_antisymm ((totalRomanDominationNumber_le_of_isTotalRomanDomination hf).trans_eq hsum)
    ?_
  have hnoiso : (⊤ : SimpleGraph V).HasNoIsolatedVertices := by
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    exact PaperLib.SimpleGraph.HasNoIsolatedVertices.top
  obtain ⟨g, hg, hgsum⟩ := exists_isTotalRomanDomination_sum_eq_totalRomanDominationNumber hnoiso
  rw [← hgsum]
  by_contra! hlt
  let S : Finset V := Finset.univ.filter fun x ↦ g x ≠ 0
  have hS : IsTotalDominatingSet (⊤ : SimpleGraph V) (S : Set V) := by
    simpa [S, Set.ext_iff] using hg.isTotalDominatingSet
  have hS_ge : 2 ≤ S.card := by
    have : Nonempty V := ⟨u⟩
    exact (two_le_totalDominationNumber_of_nonempty hnoiso).trans
      (totalDominationNumber_le_of_isTotalDominatingSet hS)
  have hS_le : S.card ≤ ∑ x : V, g x := by
    calc S.card = ∑ _ ∈ S, 1 := by simp
      _ ≤ ∑ x ∈ S, g x := Finset.sum_le_sum fun x hx ↦
          Nat.pos_of_ne_zero (Finset.mem_filter.mp hx).2
      _ ≤ ∑ x : V, g x := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have hS_eq : S.card = 2 := by omega
  have hsum_S : ∑ x ∈ S, g x = ∑ _ ∈ S, 1 := by
    refine le_antisymm ?_
      (Finset.sum_le_sum fun x hx ↦ Nat.pos_of_ne_zero (Finset.mem_filter.mp hx).2)
    calc ∑ x ∈ S, g x ≤ ∑ x : V, g x :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ ≤ 2 := by omega
      _ = S.card := hS_eq.symm
      _ = ∑ _ ∈ S, 1 := by simp
  have hg1 : ∀ x ∈ S, g x = 1 := fun x hx ↦
    ((Finset.sum_eq_sum_iff_of_le
      fun y hy ↦ Nat.pos_of_ne_zero (Finset.mem_filter.mp hy).2).mp hsum_S.symm x hx).symm
  have hno2 : ∀ x : V, g x ≠ 2 := fun x hx2 ↦ by
    have := hg1 x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, by omega⟩)
    omega
  have hex0 : ∃ z : V, g z = 0 := by
    by_contra! hall
    have hsub : Finset.univ ⊆ S := fun x _ ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, hall x⟩
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_univ, hS_eq] at hcard_le
    omega
  obtain ⟨z, hz0⟩ := hex0
  obtain ⟨w, hw2, _⟩ := hg.isRomanDomination.exists_adj_eq_two hz0
  exact hno2 w hw2

/-- The `4`-vertex star `starGraph (0 : Fin 4)` has perfect Roman domination number `2`. -/
theorem perfectRomanDominationNumber_starGraph_four :
    (starGraph (0 : Fin 4)).perfectRomanDominationNumber = 2 := by
  refine le_antisymm ?_
    (starGraph (0 : Fin 4)).two_le_perfectRomanDominationNumber_of_nontrivial
  calc (starGraph (0 : Fin 4)).perfectRomanDominationNumber
      ≤ 2 * (starGraph (0 : Fin 4)).perfectDominationNumber :=
        (starGraph (0 : Fin 4)).perfectRomanDominationNumber_le_two_mul_perfectDominationNumber
    _ = 2 := by rw [perfectDominationNumber_starGraph_four]

/-- The `4`-vertex star `starGraph (0 : Fin 4)` is a perfect Roman graph. -/
theorem isPerfectRomanGraph_starGraph_four :
    (starGraph (0 : Fin 4)).IsPerfectRomanGraph := by
  rw [isPerfectRomanGraph_iff, perfectRomanDominationNumber_starGraph_four,
    perfectDominationNumber_starGraph_four]

/-- The `4`-cycle $C_4$ has perfect Roman domination number `3`. -/
theorem perfectRomanDominationNumber_cycleGraph_four :
    (cycleGraph 4).perfectRomanDominationNumber = 3 := by
  refine le_antisymm ?_ ?_
  · have hP : (cycleGraph 4).IsPerfectRomanDomination ![2, 0, 1, 0] := by decide
    exact ((cycleGraph 4).perfectRomanDominationNumber_le_of_isPerfectRomanDomination hP).trans_eq
      (by decide)
  · exact romanDominationNumber_cycleGraph_four ▸
      (cycleGraph 4).romanDominationNumber_le_perfectRomanDominationNumber

/-- The `4`-cycle $C_4$ is not a perfect Roman graph:
$\gamma_R^p(C_4) = 3 \ne 4 = 2\gamma_p(C_4)$. -/
theorem not_isPerfectRomanGraph_cycleGraph_four :
    ¬ (cycleGraph 4).IsPerfectRomanGraph := by
  rw [isPerfectRomanGraph_iff, perfectRomanDominationNumber_cycleGraph_four,
    perfectDominationNumber_cycleGraph_four]
  decide

/-- The `5`-cycle $C_5$ has perfect Roman domination number `4`. -/
theorem perfectRomanDominationNumber_cycleGraph_five :
    (cycleGraph 5).perfectRomanDominationNumber = 4 := by
  refine le_antisymm ?_ ?_
  · have hP : (cycleGraph 5).IsPerfectRomanDomination ![2, 0, 1, 1, 0] := by decide
    exact ((cycleGraph 5).perfectRomanDominationNumber_le_of_isPerfectRomanDomination hP).trans_eq
      (by decide)
  · obtain ⟨f, hf, hsum⟩ :=
      (cycleGraph 5).exists_isPerfectRomanDomination_sum_eq_perfectRomanDominationNumber
    rw [← hsum]
    by_contra! hlt
    have hex2 : ∃ v : Fin 5, f v = 2 := by
      by_contra! hne2
      have h1 : ∀ v : Fin 5, 1 ≤ f v := fun v ↦ Nat.pos_of_ne_zero fun hv0 ↦ by
        obtain ⟨w, hw2, _⟩ := hf.isRomanDomination.exists_adj_eq_two hv0
        exact hne2 w hw2
      have h5 : 5 ≤ ∑ v : Fin 5, f v :=
        (by decide : 5 = ∑ _ : Fin 5, (1 : ℕ)).trans_le (Finset.sum_le_sum fun v _ ↦ h1 v)
      omega
    obtain ⟨v₀, hv₀⟩ := hex2
    have hdist : v₀ ≠ v₀ + 2 ∧ v₀ ≠ v₀ + 3 ∧ v₀ + 2 ≠ v₀ + 3 :=
      (by decide : ∀ x : Fin 5, x ≠ x + 2 ∧ x ≠ x + 3 ∧ x + 2 ≠ x + 3) v₀
    have hsum3 : f v₀ + f (v₀ + 2) + f (v₀ + 3) ≤ ∑ v : Fin 5, f v := by
      have hle : ∑ x ∈ ({v₀, v₀ + 2, v₀ + 3} : Finset (Fin 5)), f x ≤ ∑ x : Fin 5, f x :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      rw [Finset.sum_insert (by simp [hdist.1, hdist.2.1]),
        Finset.sum_insert (by simp [hdist.2.2]), Finset.sum_singleton] at hle
      omega
    have hex0 : ∃ u : Fin 5, (u = v₀ + 2 ∨ u = v₀ + 3) ∧ f u = 0 := by
      by_cases h2 : f (v₀ + 2) = 0
      · exact ⟨v₀ + 2, Or.inl rfl, h2⟩
      · exact ⟨v₀ + 3, Or.inr rfl, by omega⟩
    obtain ⟨u, hu_eq, hu0⟩ := hex0
    obtain ⟨w, hw2, hadj⟩ := hf.isRomanDomination.exists_adj_eq_two hu0
    have hw_eq : w = v₀ := by
      by_contra hne
      have hpair : f v₀ + f w ≤ ∑ v : Fin 5, f v :=
        Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v₀)
          (Finset.mem_univ w) (fun h ↦ hne h.symm)
      omega
    rw [hw_eq] at hadj
    have hnadj : ¬ (cycleGraph 5).Adj (v₀ + 2) v₀ ∧ ¬ (cycleGraph 5).Adj (v₀ + 3) v₀ :=
      (by decide : ∀ x : Fin 5,
        ¬ (cycleGraph 5).Adj (x + 2) x ∧ ¬ (cycleGraph 5).Adj (x + 3) x) v₀
    rcases hu_eq with rfl | rfl
    · exact hnadj.1 hadj
    · exact hnadj.2 hadj

/-- The `5`-cycle $C_5$ is not a perfect Roman graph:
$\gamma_R^p(C_5) = 4 \ne 6 = 2\gamma_p(C_5)$. -/
theorem not_isPerfectRomanGraph_cycleGraph_five :
    ¬ (cycleGraph 5).IsPerfectRomanGraph := by
  rw [isPerfectRomanGraph_iff, perfectRomanDominationNumber_cycleGraph_five,
    perfectDominationNumber_cycleGraph_five]
  decide

/-- The `6`-cycle $C_6$ has perfect Roman domination number `4`. -/
theorem perfectRomanDominationNumber_cycleGraph_six :
    (cycleGraph 6).perfectRomanDominationNumber = 4 := by
  refine le_antisymm ?_ ?_
  · calc (cycleGraph 6).perfectRomanDominationNumber
        ≤ 2 * (cycleGraph 6).perfectDominationNumber :=
          (cycleGraph 6).perfectRomanDominationNumber_le_two_mul_perfectDominationNumber
      _ = 4 := by rw [perfectDominationNumber_cycleGraph_six]
  · obtain ⟨f, hf, hsum⟩ :=
      (cycleGraph 6).exists_isPerfectRomanDomination_sum_eq_perfectRomanDominationNumber
    rw [← hsum]
    by_contra! hlt
    have hex2 : ∃ v : Fin 6, f v = 2 := by
      by_contra! hne2
      have h1 : ∀ v : Fin 6, 1 ≤ f v := fun v ↦ Nat.pos_of_ne_zero fun hv0 ↦ by
        obtain ⟨w, hw2, _⟩ := hf.isRomanDomination.exists_adj_eq_two hv0
        exact hne2 w hw2
      have h6 : 6 ≤ ∑ v : Fin 6, f v :=
        (by decide : 6 = ∑ _ : Fin 6, (1 : ℕ)).trans_le (Finset.sum_le_sum fun v _ ↦ h1 v)
      omega
    obtain ⟨v₀, hv₀⟩ := hex2
    have hdist : v₀ ≠ v₀ + 2 ∧ v₀ ≠ v₀ + 4 ∧ v₀ + 2 ≠ v₀ + 4 :=
      (by decide : ∀ x : Fin 6, x ≠ x + 2 ∧ x ≠ x + 4 ∧ x + 2 ≠ x + 4) v₀
    have hsum3 : f v₀ + f (v₀ + 2) + f (v₀ + 4) ≤ ∑ v : Fin 6, f v := by
      have hle : ∑ x ∈ ({v₀, v₀ + 2, v₀ + 4} : Finset (Fin 6)), f x ≤ ∑ x : Fin 6, f x :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      rw [Finset.sum_insert (by simp [hdist.1, hdist.2.1]),
        Finset.sum_insert (by simp [hdist.2.2]), Finset.sum_singleton] at hle
      omega
    have hex0 : ∃ u : Fin 6, (u = v₀ + 2 ∨ u = v₀ + 4) ∧ f u = 0 := by
      by_cases h2 : f (v₀ + 2) = 0
      · exact ⟨v₀ + 2, Or.inl rfl, h2⟩
      · exact ⟨v₀ + 4, Or.inr rfl, by omega⟩
    obtain ⟨u, hu_eq, hu0⟩ := hex0
    obtain ⟨w, hw2, hadj⟩ := hf.isRomanDomination.exists_adj_eq_two hu0
    have hw_eq : w = v₀ := by
      by_contra hne
      have hpair : f v₀ + f w ≤ ∑ v : Fin 6, f v :=
        Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v₀)
          (Finset.mem_univ w) (fun h ↦ hne h.symm)
      omega
    rw [hw_eq] at hadj
    have hnadj : ¬ (cycleGraph 6).Adj (v₀ + 2) v₀ ∧ ¬ (cycleGraph 6).Adj (v₀ + 4) v₀ :=
      (by decide : ∀ x : Fin 6,
        ¬ (cycleGraph 6).Adj (x + 2) x ∧ ¬ (cycleGraph 6).Adj (x + 4) x) v₀
    rcases hu_eq with rfl | rfl
    · exact hnadj.1 hadj
    · exact hnadj.2 hadj

/-- The `6`-cycle $C_6$ is a perfect Roman graph:
$\gamma_R^p(C_6) = 4 = 2\gamma_p(C_6)$. -/
theorem isPerfectRomanGraph_cycleGraph_six :
    (cycleGraph 6).IsPerfectRomanGraph := by
  rw [isPerfectRomanGraph_iff, perfectRomanDominationNumber_cycleGraph_six,
    perfectDominationNumber_cycleGraph_six]

end Witnesses

end SimpleGraph
