module

public import PaperLib.Combinatorics.Domination.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Roman Dominating Functions, Roman Domination Number, and Roman Graphs

Reusable foundations for Roman dominating functions (`SimpleGraph.IsRomanDomination`), the Roman
domination number $\gamma_R(G)$ (`SimpleGraph.romanDominationNumber`), the fundamental bounds
$\gamma(G) \le \gamma_R(G) \le 2\gamma(G)$, edgeless-graph rigidity
($\gamma_R(G) = \gamma(G) \iff G = \bot$), and Roman graphs (`SimpleGraph.IsRomanGraph`) on
`SimpleGraph` carriers under standard Lean axioms.

## Main declarations

- **Roman dominating functions**: `SimpleGraph.IsRomanDomination`,
  `SimpleGraph.isRomanDomination_def`, `SimpleGraph.isRomanDomination_iff`,
  `SimpleGraph.IsRomanDomination.le_two`, `SimpleGraph.IsRomanDomination.exists_adj_eq_two`,
  `SimpleGraph.IsRomanDomination.isDominatingSet_support`,
  `SimpleGraph.IsRomanDomination.of_le`, `SimpleGraph.isRomanDomination_const_one`,
  `SimpleGraph.isRomanDomination_two_mul_indicator_of_isDominatingSet`,
  `SimpleGraph.Iso.isRomanDomination_comp_symm_iff`,
  `SimpleGraph.Iso.isRomanDomination_comp_iff`, `SimpleGraph.decidableIsRomanDomination`,
  `SimpleGraph.exists_isRomanDomination`, `SimpleGraph.exists_not_isRomanDomination`.
- **Roman domination number**: `SimpleGraph.romanDominationNumber`,
  `SimpleGraph.romanDominationNumber_def`,
  `SimpleGraph.exists_isRomanDomination_sum_eq_romanDominationNumber`,
  `SimpleGraph.romanDominationNumber_le_of_isRomanDomination`,
  `SimpleGraph.romanDominationNumber_le_card`,
  `SimpleGraph.romanDominationNumber_le_two_mul_card`,
  `SimpleGraph.dominationNumber_le_romanDominationNumber`,
  `SimpleGraph.romanDominationNumber_le_two_mul_dominationNumber`,
  `SimpleGraph.Iso.romanDominationNumber_eq`, `SimpleGraph.romanDominationNumber_of_isEmpty`,
  `SimpleGraph.one_le_romanDominationNumber_of_nonempty`,
  `SimpleGraph.romanDominationNumber_eq_zero_iff`,
  `SimpleGraph.two_le_romanDominationNumber_of_nontrivial`,
  `SimpleGraph.romanDominationNumber_le_of_le`, `SimpleGraph.romanDominationNumber_bot`,
  `SimpleGraph.romanDominationNumber_eq_dominationNumber_iff`.
- **Roman graphs and benchmarks**: `SimpleGraph.IsRomanGraph`, `SimpleGraph.isRomanGraph_def`,
  `SimpleGraph.isRomanGraph_iff`, `SimpleGraph.Iso.isRomanGraph_iff`,
  `SimpleGraph.romanDominationNumber_top`, `SimpleGraph.isRomanGraph_top`,
  `SimpleGraph.romanDominationNumber_cycleGraph_four`,
  `SimpleGraph.not_isRomanGraph_cycleGraph_four`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Roman Dominating Functions -/

section RomanDomination

variable {V W : Type*}

/-- A function $f : V \to \mathbb{N}$ is a **Roman dominating function** of `G` if every vertex
receives weight at most `2` and every vertex of weight `0` is adjacent to at least one vertex of
weight `2`. -/
def IsRomanDomination (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  (∀ v, f v ≤ 2) ∧ ∀ u, f u = 0 → ∃ v, f v = 2 ∧ G.Adj u v

lemma isRomanDomination_def (G : SimpleGraph V) (f : V → ℕ) :
    G.IsRomanDomination f =
      ((∀ v, f v ≤ 2) ∧ ∀ u, f u = 0 → ∃ v, f v = 2 ∧ G.Adj u v) := rfl

@[simp, grind =]
lemma isRomanDomination_iff (G : SimpleGraph V) (f : V → ℕ) :
    G.IsRomanDomination f ↔
      (∀ v, f v ≤ 2) ∧ ∀ u, f u = 0 → ∃ v, f v = 2 ∧ G.Adj u v := Iff.rfl

/-- Every vertex receives weight at most `2` under a Roman dominating function. -/
lemma IsRomanDomination.le_two {G : SimpleGraph V} {f : V → ℕ}
    (hf : G.IsRomanDomination f) (v : V) : f v ≤ 2 := hf.1 v

/-- Every vertex of weight `0` under a Roman dominating function has a neighbor of weight `2`. -/
lemma IsRomanDomination.exists_adj_eq_two {G : SimpleGraph V} {f : V → ℕ}
    (hf : G.IsRomanDomination f) {u : V} (hu : f u = 0) :
    ∃ v, f v = 2 ∧ G.Adj u v := hf.2 u hu

/-- The support $\{v \in V \mid f(v) \ne 0\}$ of any Roman dominating function is a dominating set
of `G`. -/
lemma IsRomanDomination.isDominatingSet_support {G : SimpleGraph V} {f : V → ℕ}
    (hf : G.IsRomanDomination f) : G.IsDominatingSet {v | f v ≠ 0} := by
  refine isDominatingSet_iff.mpr fun u ↦ or_iff_not_imp_left.mpr fun hu ↦ ?_
  have hu0 : f u = 0 := not_not.mp hu
  obtain ⟨v, hv2, hadj⟩ := hf.exists_adj_eq_two hu0
  exact ⟨v, by simp [hv2], hadj⟩

/-- Roman dominating functions are preserved under passing to spanning supergraphs. -/
lemma IsRomanDomination.of_le {G H : SimpleGraph V} {f : V → ℕ}
    (hf : G.IsRomanDomination f) (hGH : G ≤ H) : H.IsRomanDomination f :=
  ⟨hf.1, fun _ hu ↦ let ⟨v, hv2, hadj⟩ := hf.exists_adj_eq_two hu; ⟨v, hv2, hGH hadj⟩⟩

/-- The constant weight-`1` function is a Roman dominating function on every graph. -/
lemma isRomanDomination_const_one (G : SimpleGraph V) :
    G.IsRomanDomination (fun _ ↦ 1) :=
  ⟨fun _ ↦ by simp, fun _ h ↦ absurd h one_ne_zero⟩

/-- Twice the indicator function of any dominating set `S` is a Roman dominating function on
`G`. -/
lemma isRomanDomination_two_mul_indicator_of_isDominatingSet {G : SimpleGraph V} {S : Set V}
    (hS : G.IsDominatingSet S) : G.IsRomanDomination (2 * S.indicator 1) := by
  refine ⟨fun v ↦ ?_, fun u hu ↦ ?_⟩
  · by_cases hv : v ∈ S <;> simp [hv]
  · have huS : u ∉ S := fun hmem ↦ by simp [hmem] at hu
    obtain ⟨v, hvS, hadj⟩ := (isDominatingSet_iff.mp hS u).resolve_left huS
    exact ⟨v, by simp [hvS], hadj⟩

/-- Graph isomorphisms preserve Roman dominating functions via precomposition with the inverse
map. -/
lemma Iso.isRomanDomination_comp_symm_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (f : V → ℕ) :
    H.IsRomanDomination (f ∘ e.symm) ↔ G.IsRomanDomination f := by
  simp only [isRomanDomination_iff, Function.comp_apply]
  refine and_congr
    ⟨fun h v ↦ by simpa using h (e v), fun h w ↦ h (e.symm w)⟩
    ⟨fun h v hv ↦ ?_, fun h w hw ↦ ?_⟩
  · obtain ⟨w, hw2, hadj⟩ := h (e v) (by simpa using hv)
    exact ⟨e.symm w, hw2, e.map_adj_iff.mp (by simpa using hadj)⟩
  · obtain ⟨v, hv2, hadj⟩ := h (e.symm w) hw
    exact ⟨e v, by simpa using hv2, by simpa using e.map_adj_iff.mpr hadj⟩

/-- Graph isomorphisms preserve Roman dominating functions via precomposition. -/
lemma Iso.isRomanDomination_comp_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (g : W → ℕ) :
    G.IsRomanDomination (g ∘ e) ↔ H.IsRomanDomination g := by
  have h : g ∘ e = g ∘ e.symm.symm := rfl
  rw [h]
  exact e.symm.isRomanDomination_comp_symm_iff g

/-- Decidability of Roman domination for a weight function on a finite decidable graph. -/
instance decidableIsRomanDomination [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℕ) : Decidable (G.IsRomanDomination f) :=
  decidable_of_iff'
    ((∀ v, f v ≤ 2) ∧ ∀ u, f u = 0 → ∃ v, f v = 2 ∧ G.Adj u v)
    (G.isRomanDomination_iff f)

/-- Positive witness for `SimpleGraph.IsRomanDomination`: the constant weight-`1` function is
Roman dominating on every graph. -/
theorem exists_isRomanDomination (G : SimpleGraph V) :
    ∃ f : V → ℕ, G.IsRomanDomination f :=
  ⟨fun _ ↦ 1, G.isRomanDomination_const_one⟩

/-- Negative witness for `SimpleGraph.IsRomanDomination`: on any nonempty vertex type, the
all-zero function is never a Roman dominating function. -/
theorem exists_not_isRomanDomination [Nonempty V] (G : SimpleGraph V) :
    ∃ f : V → ℕ, ¬ G.IsRomanDomination f :=
  ⟨fun _ ↦ 0, fun h ↦ by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    obtain ⟨_, hv2, _⟩ := h.exists_adj_eq_two (u := v₀) rfl
    omega⟩

end RomanDomination

/-! ### 2. Roman Domination Number and Fundamental Bounds -/

section RomanDominationNumber

variable {V W : Type*}

/-- The **Roman domination number** $\gamma_R(G)$ of a finite graph `G`: the minimum total
weight $\sum_{v \in V} f(v)$ of a Roman dominating function $f : V \to \mathbb{N}$ on `G`.
Because `fun _ ↦ 1` is always Roman dominating with total weight `|V| ≤ 2|V|`, the infimum is
taken over a nonempty set of natural numbers. -/
noncomputable def romanDominationNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {w | w ≤ 2 * Fintype.card V ∧ ∃ f : V → ℕ, G.IsRomanDomination f ∧ ∑ v, f v = w}

lemma romanDominationNumber_def [Fintype V] (G : SimpleGraph V) :
    G.romanDominationNumber =
      sInf {w | ∃ f : V → ℕ, G.IsRomanDomination f ∧ ∑ v, f v = w} := by
  rw [romanDominationNumber]; congr 1; ext w
  refine ⟨fun ⟨_, h⟩ ↦ h, fun ⟨f, hf, hw⟩ ↦ ⟨?_, f, hf, hw⟩⟩
  calc w = ∑ v, f v := hw.symm
    _ ≤ ∑ _ : V, 2 := Finset.sum_le_sum fun v _ ↦ hf.le_two v
    _ = 2 * Fintype.card V := by simp [mul_comm]

/-- Every finite graph admits a Roman dominating function achieving its Roman domination
number. -/
theorem exists_isRomanDomination_sum_eq_romanDominationNumber [Fintype V]
    (G : SimpleGraph V) :
    ∃ f : V → ℕ, G.IsRomanDomination f ∧ ∑ v, f v = G.romanDominationNumber := by
  rw [romanDominationNumber_def]
  exact Nat.sInf_mem (s := {w | ∃ f : V → ℕ, G.IsRomanDomination f ∧ ∑ v, f v = w})
    ⟨Fintype.card V, fun _ ↦ 1, G.isRomanDomination_const_one, by simp⟩

/-- The total weight of any Roman dominating function bounds `romanDominationNumber` from above. -/
lemma romanDominationNumber_le_of_isRomanDomination [Fintype V] {G : SimpleGraph V}
    {f : V → ℕ} (hf : G.IsRomanDomination f) : G.romanDominationNumber ≤ ∑ v, f v := by
  rw [romanDominationNumber_def]; exact Nat.sInf_le ⟨f, hf, rfl⟩

/-- The Roman domination number of a finite graph never exceeds its vertex cardinality. -/
lemma romanDominationNumber_le_card [Fintype V] (G : SimpleGraph V) :
    G.romanDominationNumber ≤ Fintype.card V :=
  (G.romanDominationNumber_le_of_isRomanDomination G.isRomanDomination_const_one).trans_eq
    (by simp)

/-- The Roman domination number of a finite graph never exceeds twice its vertex cardinality. -/
lemma romanDominationNumber_le_two_mul_card [Fintype V] (G : SimpleGraph V) :
    G.romanDominationNumber ≤ 2 * Fintype.card V :=
  G.romanDominationNumber_le_card.trans (by omega)

/-- The domination number never exceeds the Roman domination number:
$\gamma(G) \le \gamma_R(G)$. -/
theorem dominationNumber_le_romanDominationNumber [Fintype V] (G : SimpleGraph V) :
    G.dominationNumber ≤ G.romanDominationNumber := by
  classical
  obtain ⟨f, hf, hsum⟩ := G.exists_isRomanDomination_sum_eq_romanDominationNumber
  let S : Finset V := Finset.univ.filter fun v ↦ f v ≠ 0
  have hS : G.IsDominatingSet (S : Set V) := by
    simpa [S, Set.ext_iff] using hf.isDominatingSet_support
  have hcard : S.card ≤ ∑ v, f v := by
    calc S.card = ∑ _ ∈ S, 1 := by simp
      _ ≤ ∑ v ∈ S, f v := Finset.sum_le_sum fun v hv ↦
          Nat.pos_of_ne_zero (Finset.mem_filter.mp hv).2
      _ ≤ ∑ v, f v := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  exact (G.dominationNumber_le_of_isDominatingSet hS).trans (hcard.trans_eq hsum)

/-- The Roman domination number is at most twice the domination number:
$\gamma_R(G) \le 2 \gamma(G)$. -/
theorem romanDominationNumber_le_two_mul_dominationNumber [Fintype V] (G : SimpleGraph V) :
    G.romanDominationNumber ≤ 2 * G.dominationNumber := by
  classical
  obtain ⟨D, hD, hcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  let f : V → ℕ := 2 * (D : Set V).indicator 1
  have hR : G.IsRomanDomination f := isRomanDomination_two_mul_indicator_of_isDominatingSet hD
  have hsum : ∑ v : V, f v = 2 * D.card := by
    have hite : ∀ v : V, f v = if v ∈ D then 2 else 0 := fun v ↦ by
      by_cases hv : v ∈ D <;> simp [f, hv]
    simp [hite, Finset.sum_ite_mem, mul_comm]
  exact (G.romanDominationNumber_le_of_isRomanDomination hR).trans_eq (by rw [hsum, hcard])

/-- Isomorphic finite graphs have equal Roman domination numbers. -/
lemma Iso.romanDominationNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : G.romanDominationNumber = H.romanDominationNumber := by
  rw [romanDominationNumber_def, romanDominationNumber_def]; congr 1; ext w
  refine ⟨fun ⟨f, hf, hw⟩ ↦ ⟨f ∘ e.symm, (e.isRomanDomination_comp_symm_iff f).mpr hf, ?_⟩,
    fun ⟨g, hg, hw⟩ ↦ ⟨g ∘ e.symm.symm, (e.symm.isRomanDomination_comp_symm_iff g).mpr hg, ?_⟩⟩
  · exact (Equiv.sum_comp e.toEquiv.symm f).trans hw
  · exact (Equiv.sum_comp e.symm.symm.toEquiv g).trans hw

@[simp]
lemma romanDominationNumber_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    G.romanDominationNumber = 0 :=
  Nat.eq_zero_of_le_zero (G.romanDominationNumber_le_card.trans_eq Fintype.card_eq_zero)

/-- Every nonempty finite graph has Roman domination number at least `1`. -/
lemma one_le_romanDominationNumber_of_nonempty [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ G.romanDominationNumber :=
  G.one_le_dominationNumber_of_nonempty.trans G.dominationNumber_le_romanDominationNumber

@[grind =]
lemma romanDominationNumber_eq_zero_iff [Fintype V] (G : SimpleGraph V) :
    G.romanDominationNumber = 0 ↔ IsEmpty V :=
  ⟨fun h ↦ not_nonempty_iff.mp fun _ ↦ by
    have := G.one_le_romanDominationNumber_of_nonempty; omega,
    fun _ ↦ G.romanDominationNumber_of_isEmpty⟩

/-- Every finite graph on at least two vertices has Roman domination number at least `2`. -/
theorem two_le_romanDominationNumber_of_nontrivial [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) : 2 ≤ G.romanDominationNumber := by
  obtain ⟨f, hf, hsum⟩ := G.exists_isRomanDomination_sum_eq_romanDominationNumber
  rw [← hsum]
  by_cases h2 : ∃ v : V, f v = 2
  · obtain ⟨v, hv⟩ := h2
    calc 2 = f v := hv.symm
      _ ≤ ∑ u : V, f u := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
  · push Not at h2
    have h1 : ∀ v : V, 1 ≤ f v := fun v ↦ Nat.pos_of_ne_zero fun hv0 ↦ by
      obtain ⟨w, hw2, _⟩ := hf.exists_adj_eq_two hv0
      exact h2 w hw2
    calc 2 ≤ Fintype.card V := Fintype.one_lt_card
      _ = ∑ _ : V, 1 := by simp
      _ ≤ ∑ v : V, f v := Finset.sum_le_sum fun v _ ↦ h1 v

/-- Passing to a spanning supergraph does not increase the Roman domination number. -/
lemma romanDominationNumber_le_of_le [Fintype V] {G H : SimpleGraph V} (hle : G ≤ H) :
    H.romanDominationNumber ≤ G.romanDominationNumber := by
  obtain ⟨f, hf, hsum⟩ := G.exists_isRomanDomination_sum_eq_romanDominationNumber
  exact (H.romanDominationNumber_le_of_isRomanDomination (hf.of_le hle)).trans_eq hsum

private lemma dominationNumber_bot_eq_card [Fintype V] :
    (⊥ : SimpleGraph V).dominationNumber = Fintype.card V := by
  refine le_antisymm (⊥ : SimpleGraph V).dominationNumber_le_card ?_
  obtain ⟨S, hS, hcard⟩ := (⊥ : SimpleGraph V).exists_isDominatingSet_card_eq_dominationNumber
  have huniv : S = Finset.univ := Finset.eq_univ_iff_forall.mpr fun u ↦ by
    rcases isDominatingSet_iff.mp hS u with hu | ⟨v, _, hadj⟩
    · exact hu
    · exact False.elim ((bot_adj u v).mp hadj)
  rw [← hcard, huniv, Finset.card_univ]

/-- The Roman domination number of any finite edgeless graph equals its vertex cardinality. -/
theorem romanDominationNumber_bot [Fintype V] :
    (⊥ : SimpleGraph V).romanDominationNumber = Fintype.card V :=
  le_antisymm (⊥ : SimpleGraph V).romanDominationNumber_le_card
    (dominationNumber_bot_eq_card.symm.trans_le
      (⊥ : SimpleGraph V).dominationNumber_le_romanDominationNumber)

/-- A finite graph satisfies $\gamma_R(G) = \gamma(G)$ if and only if it is edgeless
($G = \bot$). -/
theorem romanDominationNumber_eq_dominationNumber_iff [Fintype V] (G : SimpleGraph V) :
    G.romanDominationNumber = G.dominationNumber ↔ G = ⊥ := by
  classical
  refine ⟨fun heq ↦ ?_, fun hbot ↦ ?_⟩
  · obtain ⟨f, hf, hsum⟩ := G.exists_isRomanDomination_sum_eq_romanDominationNumber
    let S : Finset V := Finset.univ.filter fun v ↦ f v ≠ 0
    have hS : G.IsDominatingSet (S : Set V) := by
      simpa [S, Set.ext_iff] using hf.isDominatingSet_support
    have hcard_le : G.dominationNumber ≤ S.card := G.dominationNumber_le_of_isDominatingSet hS
    have hsum_eq : ∑ v ∈ S, f v = ∑ _ ∈ S, 1 := by
      refine le_antisymm ?_ (Finset.sum_le_sum fun v hv ↦
        Nat.pos_of_ne_zero (Finset.mem_filter.mp hv).2)
      calc ∑ v ∈ S, f v ≤ ∑ v, f v := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        _ = G.dominationNumber := hsum.trans heq
        _ ≤ S.card := hcard_le
        _ = ∑ _ ∈ S, 1 := by simp
    have h_eq_one : ∀ v ∈ S, f v = 1 := fun v hv ↦ by
      have hle : ∀ u ∈ S, 1 ≤ f u := fun u hu ↦ Nat.pos_of_ne_zero (Finset.mem_filter.mp hu).2
      have := (Finset.sum_eq_sum_iff_of_le hle).mp hsum_eq.symm v hv
      exact this.symm
    have hno2 : ∀ v : V, f v ≠ 2 := fun v hv2 ↦ by
      have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩
      have := h_eq_one v hvS
      omega
    have huniv : S = Finset.univ := Finset.eq_univ_iff_forall.mpr fun u ↦ by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, fun hu0 ↦ ?_⟩
      obtain ⟨w, hw2, _⟩ := hf.exists_adj_eq_two hu0
      exact hno2 w hw2
    have hdom_card : G.dominationNumber = Fintype.card V := by
      refine le_antisymm G.dominationNumber_le_card ?_
      calc Fintype.card V = S.card := by simp [huniv]
        _ = ∑ _ ∈ S, 1 := by simp
        _ ≤ ∑ v ∈ S, f v :=
            Finset.sum_le_sum fun v hv ↦ Nat.pos_of_ne_zero (Finset.mem_filter.mp hv).2
        _ ≤ ∑ v, f v := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        _ = G.dominationNumber := hsum.trans heq
    by_contra hne
    have hex_adj : ∃ u v : V, G.Adj u v := by
      by_contra! hnoadj
      apply hne
      ext u v
      exact ⟨fun h ↦ absurd h (hnoadj u v), fun h ↦ by simp at h⟩
    obtain ⟨u, v, hadj⟩ := hex_adj
    have herase : G.IsDominatingSet ((Finset.univ.erase u : Finset V) : Set V) :=
      isDominatingSet_iff.mpr fun x ↦ or_iff_not_imp_left.mpr fun hx ↦ by
        have hxu : x = u := by
          by_contra hne_xu
          exact hx (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne_xu, Finset.mem_univ x⟩))
        subst hxu
        exact ⟨v, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hadj.ne.symm, Finset.mem_univ v⟩),
          hadj⟩
    have hlt : G.dominationNumber < Fintype.card V := by
      calc G.dominationNumber ≤ (Finset.univ.erase u).card :=
            G.dominationNumber_le_of_isDominatingSet herase
        _ = Fintype.card V - 1 := by simp
        _ < Fintype.card V := Nat.sub_lt (Fintype.card_pos_iff.mpr ⟨u⟩) Nat.one_pos
    omega
  · subst hbot
    rw [romanDominationNumber_bot, dominationNumber_bot_eq_card]

end RomanDominationNumber

/-! ### 3. Roman Graphs and Exact Evaluations -/

section RomanGraphs

variable {V W : Type*}

/-- A finite graph `G` is a **Roman graph** if $\gamma_R(G) = 2\gamma(G)$. -/
def IsRomanGraph [Fintype V] (G : SimpleGraph V) : Prop :=
  G.romanDominationNumber = 2 * G.dominationNumber

lemma isRomanGraph_def [Fintype V] (G : SimpleGraph V) :
    G.IsRomanGraph = (G.romanDominationNumber = 2 * G.dominationNumber) := rfl

@[simp, grind =]
lemma isRomanGraph_iff [Fintype V] (G : SimpleGraph V) :
    G.IsRomanGraph ↔ G.romanDominationNumber = 2 * G.dominationNumber := Iff.rfl

lemma Iso.isRomanGraph_iff [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.IsRomanGraph ↔ H.IsRomanGraph := by
  rw [SimpleGraph.isRomanGraph_iff, SimpleGraph.isRomanGraph_iff, e.romanDominationNumber_eq,
    e.dominationNumber_eq]

private lemma dominationNumber_top_eq_one [Fintype V] [Nonempty V] :
    (⊤ : SimpleGraph V).dominationNumber = 1 := by
  classical
  refine le_antisymm ?_ (⊤ : SimpleGraph V).one_le_dominationNumber_of_nonempty
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine ((⊤ : SimpleGraph V).dominationNumber_le_of_isDominatingSet (S := {v₀})
    (isDominatingSet_iff.mpr fun u ↦ or_iff_not_imp_left.mpr fun hu ↦ ?_)).trans_eq
      (Finset.card_singleton v₀)
  exact ⟨v₀, Finset.mem_singleton_self v₀, by simpa using (show u ≠ v₀ from by simpa using hu)⟩

/-- Every nontrivial finite complete graph $K_n$ ($n \ge 2$) has Roman domination number `2`. -/
theorem romanDominationNumber_top [Fintype V] [Nontrivial V] :
    (⊤ : SimpleGraph V).romanDominationNumber = 2 := by
  refine le_antisymm ?_ (⊤ : SimpleGraph V).two_le_romanDominationNumber_of_nontrivial
  calc (⊤ : SimpleGraph V).romanDominationNumber
      ≤ 2 * (⊤ : SimpleGraph V).dominationNumber :=
        (⊤ : SimpleGraph V).romanDominationNumber_le_two_mul_dominationNumber
    _ = 2 := by rw [dominationNumber_top_eq_one]

/-- Every nontrivial finite complete graph $K_n$ ($n \ge 2$) is a Roman graph:
$\gamma_R(K_n) = 2 = 2\gamma(K_n)$. -/
theorem isRomanGraph_top [Fintype V] [Nontrivial V] :
    (⊤ : SimpleGraph V).IsRomanGraph := by
  rw [isRomanGraph_iff, romanDominationNumber_top, dominationNumber_top_eq_one]

private lemma dominationNumber_cycleGraph_four_eq_two : (cycleGraph 4).dominationNumber = 2 := by
  refine le_antisymm ?_ ?_
  · have hdom : (cycleGraph 4).IsDominatingSet (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
      decide
    simpa using (cycleGraph 4).dominationNumber_le_of_isDominatingSet hdom
  · obtain ⟨D, hD, hcard⟩ := (cycleGraph 4).exists_isDominatingSet_card_eq_dominationNumber
    rw [← hcard]; by_contra hlt
    have hbad : ∀ S : Finset (Fin 4), S.card ≤ 1 →
        ¬ (cycleGraph 4).IsDominatingSet (S : Set (Fin 4)) := by decide
    exact hbad D (by omega) hD

/-- The Roman domination number of the `4`-cycle $C_4$ is `3`. -/
theorem romanDominationNumber_cycleGraph_four : (cycleGraph 4).romanDominationNumber = 3 := by
  refine le_antisymm ?_ ?_
  · have hR : (cycleGraph 4).IsRomanDomination ![2, 0, 1, 0] := by decide
    exact ((cycleGraph 4).romanDominationNumber_le_of_isRomanDomination hR).trans_eq (by decide)
  · obtain ⟨f, hf, hsum⟩ := (cycleGraph 4).exists_isRomanDomination_sum_eq_romanDominationNumber
    rw [← hsum]
    by_contra! hlt
    have hex2 : ∃ v : Fin 4, f v = 2 := by
      by_contra! hne2
      have h1 : ∀ v : Fin 4, 1 ≤ f v := fun v ↦ Nat.pos_of_ne_zero fun hv0 ↦ by
        obtain ⟨w, hw2, _⟩ := hf.exists_adj_eq_two hv0
        exact hne2 w hw2
      have h4 : 4 ≤ ∑ v : Fin 4, f v :=
        (by decide : 4 = ∑ _ : Fin 4, 1).trans_le (Finset.sum_le_sum fun v _ ↦ h1 v)
      omega
    obtain ⟨v₀, hv₀⟩ := hex2
    have hv2_0 : f (v₀ + 2) = 0 := by
      have hne : v₀ + 2 ≠ v₀ := by fin_cases v₀ <;> decide
      have hpair : f v₀ + f (v₀ + 2) ≤ ∑ v : Fin 4, f v :=
        Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v₀)
          (Finset.mem_univ (v₀ + 2)) hne.symm
      omega
    obtain ⟨w, hw2, hadj⟩ := hf.exists_adj_eq_two hv2_0
    have hw_eq : w = v₀ := by
      by_contra hne
      have hpair : f v₀ + f w ≤ ∑ v : Fin 4, f v :=
        Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v₀)
          (Finset.mem_univ w) (fun h ↦ hne h.symm)
      omega
    rw [hw_eq] at hadj
    fin_cases v₀ <;> revert hadj <;> decide

/-- The `4`-cycle $C_4$ is not a Roman graph: $\gamma_R(C_4) = 3 \ne 4 = 2\gamma(C_4)$. -/
theorem not_isRomanGraph_cycleGraph_four : ¬ (cycleGraph 4).IsRomanGraph := by
  rw [isRomanGraph_iff, romanDominationNumber_cycleGraph_four,
    dominationNumber_cycleGraph_four_eq_two]
  decide

end RomanGraphs

end SimpleGraph
