module

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.IndepNum
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
public import Mathlib.Combinatorics.SimpleGraph.Extremal.TuranDensity

import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Ramsey–Turán Numbers, Extremal Families, and the Turán and Trivial Regimes

Foundational finite and asymptotic Ramsey–Turán theory on `SimpleGraph`: `ex_ℓ(n, s)`, extremal
graphs, asymptotic density `f_ℓ(α)` with Erdős–Hajnal–Sós–Szemerédi limit existence, exact Turán
regime evaluation (`α ≥ 1 / (ℓ - 1)`), and triangle-free degree/edge bounds.

## Main declarations

* `SimpleGraph.cliqueFree_comap`, `SimpleGraph.indepNum_comap_sigma_fst_le`,
  `SimpleGraph.two_mul_card_edgeFinset_comap_sigma_fst`:
  clique-freeness, independence-number, and edge-count transfer along pullbacks and blow-ups.
* `SimpleGraph.ramseyTuranNumber`, `SimpleGraph.IsRamseyTuranExtremal`,
  `SimpleGraph.isRamseyTuranExtremal_iff_isExtremal`,
  `SimpleGraph.exists_isRamseyTuranExtremal_iff_exists`, `SimpleGraph.ramseyTuranDensity`,
  `SimpleGraph.tendsto_ramseyTuranDensity`: Ramsey–Turán numbers, extremal graphs, and densities.
* `SimpleGraph.ramseyTuranNumber_eq_turanNumber_of_le_mul`,
  `SimpleGraph.ramseyTuranNumber_three_eq_of_le_two_mul`,
  `SimpleGraph.exists_cliqueFree_three_indepNum_le_of_le_two_mul`,
  `SimpleGraph.ramseyTuranDensity_eq_of_inv_le`,
  `SimpleGraph.ramseyTuranDensity_three_eq_half_of_half_le`,
  `SimpleGraph.tendsto_ramseyTuranNumber_div_choose_two_of_inv_le`: exact Turán regime.
* `SimpleGraph.CliqueFree.degree_le_indepNum`, `SimpleGraph.CliqueFree.maxDegree_le_indepNum`,
  `SimpleGraph.two_mul_card_edgeFinset_le_card_mul_indepNum`,
  `SimpleGraph.two_mul_ramseyTuranNumber_three_le`, `SimpleGraph.ramseyTuranDensity_three_le`,
  `SimpleGraph.not_exists_cliqueFree_three_indepNum_le_one_fin_three`,
  `SimpleGraph.ramseyTuranNumber_three_three_one`: triangle-free bounds and `(3, 1)` emptiness.
-/

@[expose] public section

open Filter Finset Fintype
open scoped Topology

namespace SimpleGraph

/-! ### 0. Pullbacks, Weighted Blow-Ups, and Isomorphism Invariance -/

section ComapBlowup

/-- Pulling back a `K_ℓ`-free simple graph along any map `f : V → W` preserves `K_ℓ`-freeness. -/
theorem cliqueFree_comap {V W : Type*} {H : SimpleGraph W} (f : V → W) {ℓ : ℕ}
    (hcf : H.CliqueFree ℓ) : (H.comap f).CliqueFree ℓ := by
  classical
  intro s hs; rw [isNClique_iff] at hs
  have hinj : Set.InjOn f (s : Set V) := fun u hu v hv huv ↦ by
    by_contra hne; exact (show H.Adj (f u) (f v) from hs.1 hu hv hne).ne huv
  refine hcf (s.image f) ⟨fun x hx y hy hxy ↦ ?_, by rw [Finset.card_image_of_injOn hinj, hs.2]⟩
  rw [Finset.coe_image, Set.mem_image] at hx hy
  rcases hx with ⟨u, hu, rfl⟩; rcases hy with ⟨v, hv, rfl⟩
  exact hs.1 hu hv fun huv ↦ hxy (congrArg f huv)

/-- If every independent subset `J` of a finite graph `H` has fiber weight sum `∑ i ∈ J, w i ≤ s`,
then `H.comap Sigma.fst` on `Σ i, Fin (w i)` has independence number at most `s`. -/
theorem indepNum_comap_sigma_fst_le {ι : Type*} [Finite ι] (H : SimpleGraph ι) (w : ι → ℕ)
    {s : ℕ} (hJ : ∀ J : Finset ι, H.IsIndepSet (J : Set ι) → ∑ i ∈ J, w i ≤ s) :
    (H.comap (Sigma.fst : (Σ i : ι, Fin (w i)) → ι)).indepNum ≤ s := by
  cases nonempty_fintype ι; classical
  let G := H.comap (Sigma.fst : (Σ i : ι, Fin (w i)) → ι)
  obtain ⟨I, hI, hcard⟩ := G.exists_isNIndepSet_indepNum; rw [← hcard]
  let J : Finset ι := I.image Sigma.fst
  have hJ_ind : H.IsIndepSet (J : Set ι) := fun x hx y hy hxy ↦ by
    rw [Finset.coe_image, Set.mem_image] at hx hy
    rcases hx with ⟨u, hu, rfl⟩; rcases hy with ⟨v, hv, rfl⟩
    exact hI hu hv fun huv ↦ hxy (congrArg Sigma.fst huv)
  have hsub : I ⊆ J.sigma (fun i ↦ (Finset.univ : Finset (Fin (w i)))) := fun u hu ↦
    Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem Sigma.fst hu, Finset.mem_univ u.2⟩
  exact (Finset.card_le_card hsub).trans
    ((by simp [Finset.card_sigma] : _ = ∑ i ∈ J, w i).trans_le (hJ J hJ_ind))

/-- Twice the edge count of `H.comap Sigma.fst` on `Σ i, Fin (w i)` equals the sum of `w i * w j`
over all ordered adjacent pairs `(i, j)` of `H`. -/
theorem two_mul_card_edgeFinset_comap_sigma_fst {ι : Type*} [Fintype ι]
    (H : SimpleGraph ι) [DecidableRel H.Adj] (w : ι → ℕ)
    [DecidableRel (H.comap (Sigma.fst : (Σ i : ι, Fin (w i)) → ι)).Adj] :
    2 * #(H.comap (Sigma.fst : (Σ i : ι, Fin (w i)) → ι)).edgeFinset =
      ∑ i : ι, ∑ j : ι, if H.Adj i j then w i * w j else 0 := by
  let G := H.comap (Sigma.fst : (Σ i : ι, Fin (w i)) → ι)
  rw [← G.sum_degrees_eq_twice_card_edges]
  have hdeg : ∀ u : Σ i : ι, Fin (w i),
      G.degree u = ∑ v : Σ j : ι, Fin (w j), if H.Adj u.1 v.1 then 1 else 0 := fun u ↦ by
    rw [← card_neighborFinset_eq_degree, ← Finset.card_filter]
    congr 1; ext v; simp [mem_neighborFinset, G]
  simp_rw [hdeg]; rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [Fintype.sum_sigma]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; by_cases hadj : H.Adj i j <;> simp [hadj]

private lemma tendsto_nat_div_pred :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (n : ℝ)⁻¹) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  simp only [sub_zero] at h1
  have h2 := h1.inv₀ one_ne_zero; simp only [inv_one] at h2
  refine h2.congr' ?_; filter_upwards [eventually_ge_atTop 2] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

private lemma tendsto_sub_sq_div_mul_pred (C : ℝ) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) - C) ^ 2 / ((n : ℝ) * ((n : ℝ) - 1))) atTop (𝓝 1) := by
  have hsub : Tendsto (fun n : ℕ ↦ (1 : ℝ) - C * (n : ℝ)⁻¹) atTop (𝓝 (1 - C * 0)) :=
    tendsto_const_nhds.sub
      (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
  simp only [mul_zero, sub_zero] at hsub
  have hprod := (hsub.pow 2).mul tendsto_nat_div_pred; simp only [one_pow, mul_one] at hprod
  refine hprod.congr' ?_; filter_upwards [eventually_ge_atTop 2] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ n from mod_cast hn]
  field_simp

end ComapBlowup

/-! ### 1. Ramsey–Turán Numbers, Extremal Graphs, and Densities -/

section RamseyTuranNumber

/-- The Ramsey–Turán number `ex_ℓ(n, s)`: the maximum number of edges in a `K_ℓ`-free simple
graph on `n` vertices with independence number at most `s` (or `0` if no such graph exists). -/
noncomputable def ramseyTuranNumber (ℓ n s : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ G : SimpleGraph (Fin n), ∃ _ : DecidableRel G.Adj,
    G.CliqueFree ℓ ∧ G.indepNum ≤ s ∧ #G.edgeFinset = m}

/-- Definitional unfolding of `SimpleGraph.ramseyTuranNumber`. -/
theorem ramseyTuranNumber_def (ℓ n s : ℕ) :
    ramseyTuranNumber ℓ n s =
      sSup {m : ℕ | ∃ G : SimpleGraph (Fin n), ∃ _ : DecidableRel G.Adj,
        G.CliqueFree ℓ ∧ G.indepNum ≤ s ∧ #G.edgeFinset = m} := rfl

private lemma bddAbove_ramseyTuranEdgeSet (V : Type*) [Fintype V] (ℓ s : ℕ) :
    BddAbove {m : ℕ | ∃ G : SimpleGraph V, ∃ _ : DecidableRel G.Adj,
      G.CliqueFree ℓ ∧ G.indepNum ≤ s ∧ #G.edgeFinset = m} :=
  ⟨(Fintype.card V).choose 2, by
    rintro _ ⟨G, _, -, -, rfl⟩; exact G.card_edgeFinset_le_card_choose_two⟩

/-- Transport of `SimpleGraph.ramseyTuranNumber` to any finite vertex type `V` of size `n`. -/
theorem ramseyTuranNumber_of_fintypeCard_eq {V : Type*} [Fintype V] (ℓ : ℕ) {n : ℕ}
    (hc : Fintype.card V = n) (s : ℕ) :
    ramseyTuranNumber ℓ n s =
      sSup {m : ℕ | ∃ G : SimpleGraph V, ∃ _ : DecidableRel G.Adj,
        G.CliqueFree ℓ ∧ G.indepNum ≤ s ∧ #G.edgeFinset = m} := by
  let e : V ≃ Fin n := Fintype.equivFinOfCardEq hc
  rw [ramseyTuranNumber_def]; congr 1; ext m; constructor
  · rintro ⟨G, _, hcf, hind, rfl⟩
    exact ⟨G.comap e, inferInstance, cliqueFree_comap e hcf,
      ((Iso.comap e G).indepNum_eq.trans_le hind), (Iso.comap e G).card_edgeFinset_eq⟩
  · rintro ⟨G, _, hcf, hind, rfl⟩
    exact ⟨G.comap e.symm, inferInstance, cliqueFree_comap e.symm hcf,
      ((Iso.comap e.symm G).indepNum_eq.trans_le hind), (Iso.comap e.symm G).card_edgeFinset_eq⟩

/-- Any `K_ℓ`-free graph `G` on `V` with `G.indepNum ≤ s` has `#G.edgeFinset` at most
`ramseyTuranNumber ℓ (Fintype.card V) s`. -/
theorem card_edgeFinset_le_ramseyTuranNumber {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {ℓ s : ℕ} (hcf : G.CliqueFree ℓ) (hind : G.indepNum ≤ s) :
    #G.edgeFinset ≤ ramseyTuranNumber ℓ (Fintype.card V) s := by
  rw [ramseyTuranNumber_of_fintypeCard_eq ℓ rfl s]
  exact le_csSup (bddAbove_ramseyTuranEdgeSet V ℓ s) ⟨G, inferInstance, hcf, hind, rfl⟩

/-- `ramseyTuranNumber ℓ (Fintype.card V) s ≤ m` holds iff every `K_ℓ`-free graph on `V` with
independence number at most `s` has at most `m` edges. -/
theorem ramseyTuranNumber_le_iff {V : Type*} [Fintype V] {ℓ s m : ℕ} :
    ramseyTuranNumber ℓ (Fintype.card V) s ≤ m ↔
      ∀ ⦃G : SimpleGraph V⦄ [DecidableRel G.Adj],
        G.CliqueFree ℓ → G.indepNum ≤ s → #G.edgeFinset ≤ m := by
  refine ⟨fun h G _ hcf hind ↦ (card_edgeFinset_le_ramseyTuranNumber hcf hind).trans h, fun h ↦ ?_⟩
  rw [ramseyTuranNumber_of_fintypeCard_eq ℓ rfl s]
  let S := {k : ℕ | ∃ G : SimpleGraph V, ∃ _ : DecidableRel G.Adj,
    G.CliqueFree ℓ ∧ G.indepNum ≤ s ∧ #G.edgeFinset = k}
  change sSup S ≤ m
  rcases S.eq_empty_or_nonempty with hemp | hne
  · rw [hemp, csSup_empty, Nat.bot_eq_zero]; exact Nat.zero_le m
  · refine csSup_le hne ?_; rintro _ ⟨G, _, hcf, hind, rfl⟩; exact h hcf hind

/-- `m < ramseyTuranNumber ℓ (Fintype.card V) s` holds iff there exists a `K_ℓ`-free graph on `V`
with independence number at most `s` and strictly more than `m` edges. -/
theorem lt_ramseyTuranNumber_iff {V : Type*} [Fintype V] {ℓ s m : ℕ} :
    m < ramseyTuranNumber ℓ (Fintype.card V) s ↔
      ∃ G : SimpleGraph V, ∃ _ : DecidableRel G.Adj,
        G.CliqueFree ℓ ∧ G.indepNum ≤ s ∧ m < #G.edgeFinset := by
  rw [ramseyTuranNumber_of_fintypeCard_eq ℓ rfl s]
  let S := {k : ℕ | ∃ G : SimpleGraph V, ∃ _ : DecidableRel G.Adj,
    G.CliqueFree ℓ ∧ G.indepNum ≤ s ∧ #G.edgeFinset = k}
  change m < sSup S ↔ _
  rcases S.eq_empty_or_nonempty with hemp | hne
  · rw [hemp, csSup_empty, Nat.bot_eq_zero]
    exact ⟨fun h ↦ (Nat.not_lt_zero m h).elim, fun ⟨G, _, hcf, hind, _⟩ ↦
      (Set.eq_empty_iff_forall_notMem.mp hemp #G.edgeFinset
        ⟨G, inferInstance, hcf, hind, rfl⟩).elim⟩
  · rw [lt_csSup_iff (bddAbove_ramseyTuranEdgeSet V ℓ s) hne]
    exact ⟨fun ⟨_, ⟨G, _, hcf, hind, rfl⟩, hlt⟩ ↦ ⟨G, inferInstance, hcf, hind, hlt⟩,
      fun ⟨G, _, hcf, hind, hlt⟩ ↦ ⟨#G.edgeFinset, ⟨G, inferInstance, hcf, hind, rfl⟩, hlt⟩⟩

/-- Monotonicity of `SimpleGraph.ramseyTuranNumber` in `s`. -/
theorem ramseyTuranNumber_mono_indep {ℓ n s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    ramseyTuranNumber ℓ n s₁ ≤ ramseyTuranNumber ℓ n s₂ := by
  rw [← Fintype.card_fin n, ramseyTuranNumber_le_iff]; exact fun G _ hcf hind ↦
    (card_edgeFinset_le_ramseyTuranNumber hcf (hind.trans hs)).trans_eq (by simp)

/-- Monotonicity of `SimpleGraph.ramseyTuranNumber` in `ℓ`. -/
theorem ramseyTuranNumber_mono_clique {ℓ₁ ℓ₂ n s : ℕ} (hℓ : ℓ₁ ≤ ℓ₂) :
    ramseyTuranNumber ℓ₁ n s ≤ ramseyTuranNumber ℓ₂ n s := by
  rw [← Fintype.card_fin n, ramseyTuranNumber_le_iff]; exact fun G _ hcf hind ↦
    (card_edgeFinset_le_ramseyTuranNumber (hcf.mono hℓ) hind).trans_eq (by simp)

/-- On `0` vertices, `ramseyTuranNumber ℓ 0 s = 0`. -/
@[simp] theorem ramseyTuranNumber_zero_vertices (ℓ s : ℕ) : ramseyTuranNumber ℓ 0 s = 0 := by
  rw [← Nat.le_zero, ← Fintype.card_fin 0, ramseyTuranNumber_le_iff]
  exact fun G _ _ _ ↦ by simp [Finset.eq_empty_of_isEmpty G.edgeFinset]

/-- If no `K_ℓ`-free graph on `Fin n` has `indepNum ≤ s`, then `ramseyTuranNumber ℓ n s = 0`. -/
theorem ramseyTuranNumber_eq_zero_of_not_exists {ℓ n s : ℕ}
    (h : ¬ ∃ G : SimpleGraph (Fin n), G.CliqueFree ℓ ∧ G.indepNum ≤ s) :
    ramseyTuranNumber ℓ n s = 0 := by
  rw [ramseyTuranNumber_def, show {m : ℕ | ∃ G : SimpleGraph (Fin n), ∃ _ : DecidableRel G.Adj,
      G.CliqueFree ℓ ∧ G.indepNum ≤ s ∧ #G.edgeFinset = m} = ∅ from
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨G, _, hcf, hind, _⟩ ↦ h ⟨G, hcf, hind⟩,
    csSup_empty, Nat.bot_eq_zero]

/-- For `ℓ = 0`, `ramseyTuranNumber 0 n s = 0` since no graph is `0`-clique-free. -/
@[simp] theorem ramseyTuranNumber_zero_left (n s : ℕ) : ramseyTuranNumber 0 n s = 0 :=
  ramseyTuranNumber_eq_zero_of_not_exists fun ⟨_, hcf, _⟩ ↦ not_cliqueFree_zero hcf

/-- For `ℓ = 1`, `ramseyTuranNumber 1 n s = 0`. -/
@[simp] theorem ramseyTuranNumber_one_left (n s : ℕ) : ramseyTuranNumber 1 n s = 0 := by
  rcases n.eq_zero_or_pos with rfl | hn; · exact ramseyTuranNumber_zero_vertices 1 s
  exact ramseyTuranNumber_eq_zero_of_not_exists fun ⟨_, hcf, _⟩ ↦
    (cliqueFree_one.mp hcf).false ⟨0, hn⟩

/-- For `ℓ = 2`, `ramseyTuranNumber 2 n s = 0` since every `K_2`-free graph is edgeless. -/
@[simp] theorem ramseyTuranNumber_two_left (n s : ℕ) : ramseyTuranNumber 2 n s = 0 := by
  rw [← Nat.le_zero, ← Fintype.card_fin n, ramseyTuranNumber_le_iff]
  intro G _ hcf _; rw [cliqueFree_two] at hcf; subst hcf; simp

/-- For `s = 0`, `ramseyTuranNumber ℓ n 0 = 0`. -/
@[simp] theorem ramseyTuranNumber_zero_right (ℓ n : ℕ) : ramseyTuranNumber ℓ n 0 = 0 := by
  rcases n.eq_zero_or_pos with rfl | hn; · exact ramseyTuranNumber_zero_vertices ℓ 0
  refine ramseyTuranNumber_eq_zero_of_not_exists fun ⟨G, _, hind⟩ ↦ ?_
  have hsing : G.IsIndepSet (({⟨0, hn⟩} : Finset (Fin n)) : Set (Fin n)) := by simp
  have h1 : 1 ≤ G.indepNum := by simpa using hsing.card_le_indepNum
  omega

/-- For `2 ≤ ℓ`, `ramseyTuranNumber ℓ n s ≤ turanNumber n (ℓ - 1)`. -/
theorem ramseyTuranNumber_le_turanNumber {ℓ n s : ℕ} (hℓ : 2 ≤ ℓ) :
    ramseyTuranNumber ℓ n s ≤ turanNumber n (ℓ - 1) := by
  rw [← Fintype.card_fin n, ramseyTuranNumber_le_iff]; intro G _ hcf _
  have hcf' : G.CliqueFree ((ℓ - 1) + 1) := by rwa [Nat.sub_add_cancel (by omega)]
  simpa using hcf'.card_edgeFinset_le

/-- `G` is Ramsey–Turán extremal (`G ∈ ℰ_ℓ(n, s)`) if `G` is `K_ℓ`-free with `indepNum ≤ s` and
maximizes `#G.edgeFinset` among all such graphs on `V`. -/
def IsRamseyTuranExtremal {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ℓ s : ℕ) : Prop := G.IsExtremal (fun G' ↦ G'.CliqueFree ℓ ∧ G'.indepNum ≤ s)

/-- Definitional unfolding of `SimpleGraph.IsRamseyTuranExtremal`. -/
theorem isRamseyTuranExtremal_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ℓ s : ℕ) :
    G.IsRamseyTuranExtremal ℓ s = G.IsExtremal (fun G' ↦ G'.CliqueFree ℓ ∧ G'.indepNum ≤ s) := rfl

/-- Bridge equivalence between `SimpleGraph.IsRamseyTuranExtremal` and `SimpleGraph.IsExtremal`. -/
theorem isRamseyTuranExtremal_iff_isExtremal {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {ℓ s : ℕ} :
    G.IsRamseyTuranExtremal ℓ s ↔ G.IsExtremal (fun H ↦ H.CliqueFree ℓ ∧ H.indepNum ≤ s) := Iff.rfl

/-- Characterization of Ramsey–Turán extremal graphs via `SimpleGraph.ramseyTuranNumber`. -/
theorem isRamseyTuranExtremal_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {ℓ s : ℕ} :
    G.IsRamseyTuranExtremal ℓ s ↔
      G.CliqueFree ℓ ∧ G.indepNum ≤ s ∧ #G.edgeFinset = ramseyTuranNumber ℓ (Fintype.card V) s := by
  rw [IsRamseyTuranExtremal, IsExtremal, and_assoc]
  exact ⟨fun ⟨hcf, hind, hmax⟩ ↦ ⟨hcf, hind, le_antisymm
      (card_edgeFinset_le_ramseyTuranNumber hcf hind)
      (ramseyTuranNumber_le_iff.mpr fun G' _ hcf' hind' ↦ hmax ⟨hcf', hind'⟩)⟩,
    fun ⟨hcf, hind, heq⟩ ↦ ⟨hcf, hind, fun G' _ ⟨hcf', hind'⟩ ↦
      heq ▸ card_edgeFinset_le_ramseyTuranNumber hcf' hind'⟩⟩

/-- Existence of a Ramsey–Turán extremal graph on `V` (explicit parameter binders). -/
theorem exists_isRamseyTuranExtremal_iff {V : Type*} [Fintype V] (ℓ s : ℕ) :
    (∃ G : SimpleGraph V, ∃ _ : DecidableRel G.Adj, G.IsRamseyTuranExtremal ℓ s) ↔
      ∃ G : SimpleGraph V, G.CliqueFree ℓ ∧ G.indepNum ≤ s := exists_isExtremal_iff_exists _

/-- Existence of a Ramsey–Turán extremal graph on `V` iff a `(K_ℓ, s)`-admissible graph exists. -/
theorem exists_isRamseyTuranExtremal_iff_exists {V : Type*} [Fintype V] {ℓ s : ℕ} :
    (∃ G : SimpleGraph V, ∃ _ : DecidableRel G.Adj, G.IsRamseyTuranExtremal ℓ s) ↔
      ∃ G : SimpleGraph V, G.CliqueFree ℓ ∧ G.indepNum ≤ s := exists_isExtremal_iff_exists _

/-- The Ramsey–Turán density `f_ℓ(α) = lim_{n → ∞} ex_ℓ(n, ⌊α n⌋) / n.choose 2`. -/
noncomputable def ramseyTuranDensity (ℓ : ℕ) (α : ℝ) : ℝ :=
  limUnder atTop fun n : ℕ ↦ (ramseyTuranNumber ℓ n ⌊α * n⌋₊ : ℝ) / (n.choose 2 : ℝ)

/-- Definitional unfolding of `SimpleGraph.ramseyTuranDensity`. -/
theorem ramseyTuranDensity_def (ℓ : ℕ) (α : ℝ) :
    ramseyTuranDensity ℓ α =
      limUnder atTop fun n : ℕ ↦ (ramseyTuranNumber ℓ n ⌊α * n⌋₊ : ℝ) / (n.choose 2 : ℝ) := rfl

/-! #### Limit Existence for `SimpleGraph.ramseyTuranDensity` -/

private lemma two_mul_pow_le_succ_pow (m : ℕ) (hm : 1 ≤ m) :
    2 * m ^ (m + 1) ≤ (m + 1) ^ (m + 1) := by
  have haux : ∀ k : ℕ, 1 ≤ k → m ^ k + k * m ^ (k - 1) ≤ (m + 1) ^ k := fun k hk ↦ by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
        set X : ℕ := m ^ (k - 1)
        have hm_k : m ^ k = m * X := by dsimp [X]; rw [← pow_succ', show k - 1 + 1 = k by omega]
        calc m ^ (k + 1) + (k + 1) * m ^ k
            = m * (m * X) + (k + 1) * (m * X) := by rw [pow_succ', hm_k]
          _ ≤ (m + 1) * (m * X + k * X) := by nlinarith
          _ = (m + 1) * (m ^ k + k * m ^ (k - 1)) := by rw [← hm_k]
          _ ≤ (m + 1) * (m + 1) ^ k := Nat.mul_le_mul_left (m + 1) ih
          _ = (m + 1) ^ (k + 1) := (pow_succ' (m + 1) k).symm
  have h := haux (m + 1) (by omega); simp only [Nat.add_sub_cancel] at h
  have hle : m ^ (m + 1) ≤ (m + 1) * m ^ m := by
    rw [pow_succ']; exact Nat.mul_le_mul_right (m ^ m) (by omega)
  omega

private lemma twenty_mul_sq_le_two_pow {L : ℕ} (hL : 12 ≤ L) : 20 * L ^ 2 ≤ 2 ^ L := by
  induction L, hL using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      calc 20 * (k + 1) ^ 2 ≤ 2 * (20 * k ^ 2) := by nlinarith
        _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k + 1) := (pow_succ' 2 k).symm

private lemma card_fun_mem_subset {E : Type*} [Fintype E] [DecidableEq E] {M : ℕ}
    (A : Finset E) (B : Finset (Fin M)) :
    #{f : E → Fin M | ∀ e ∈ A, f e ∈ B} = (#B) ^ #A * M ^ (Fintype.card E - #A) := by
  rw [← Fintype.card_subtype]
  let equivFun : {f : E → Fin M // ∀ e ∈ A, f e ∈ B} ≃
      (({e : E // e ∈ A} → {c : Fin M // c ∈ B}) × ({e : E // e ∉ A} → Fin M)) :=
    { toFun := fun f ↦ (fun x ↦ ⟨f.1 x.1, f.2 x.1 x.2⟩, fun y ↦ f.1 y.1)
      invFun := fun fg ↦ ⟨fun e ↦ if he : e ∈ A then (fg.1 ⟨e, he⟩).1 else fg.2 ⟨e, he⟩,
        fun e he ↦ by simp [he, (fg.1 ⟨e, he⟩).2]⟩
      left_inv := fun ⟨_, _⟩ ↦ by ext e; by_cases he : e ∈ A <;> simp [he]
      right_inv := fun ⟨_, _⟩ ↦ by ext x <;> simp [x.2] }
  rw [Fintype.card_congr equivFun, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_coe, Fintype.card_coe]; simp

private lemma exists_cliqueFree_three_of_params (n u M : ℕ) (hn4 : 4 ≤ n) (hM1 : 1 ≤ M)
    (hC3_bd : 12 * (n.choose 3 * M ^ (n.choose 2 - 3)) ≤ 2 * n * M ^ (n.choose 2))
    (hIu_bd : 4 * (n * (n.choose u * ((M - 1) ^ (u.choose 2) * M ^ (n.choose 2 - u.choose 2)))) ≤
      M ^ (n.choose 2)) :
    ∃ t : ℕ, n < 2 * t ∧ ∃ F : SimpleGraph (Fin t), F.CliqueFree 3 ∧ F.indepNum < u := by
  classical
  let P2 : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard 2
  let T := {e : Finset (Fin n) // e ∈ P2}
  have hcardT : Fintype.card T = n.choose 2 := by simp [T, P2]
  let edgeSub : Finset (Fin n) → Finset T := fun S ↦ {e : T | e.1 ⊆ S}
  have hcard_edgeSub : ∀ S : Finset (Fin n), #(edgeSub S) = (#S).choose 2 := fun S ↦ by
    rw [← Finset.card_powersetCard 2 S]
    refine Finset.card_bij (fun e _ ↦ e.1)
      (fun e he ↦ Finset.mem_powersetCard.mpr
        ⟨(Finset.mem_filter.mp he).2, (Finset.mem_powersetCard.mp e.2).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) fun s hs ↦ ?_
    rcases Finset.mem_powersetCard.mp hs with ⟨hsS, hs2⟩
    exact ⟨⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hs2⟩⟩,
      by simp [edgeSub, hsS], rfl⟩
  let c0 : Fin M := ⟨0, hM1⟩
  let P3 : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard 3
  let Pu : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard u
  let C3 : (T → Fin M) → Finset (Finset (Fin n)) :=
    fun f ↦ P3.filter fun S ↦ ∀ e ∈ edgeSub S, f e ∈ ({c0} : Finset (Fin M))
  let Iu : (T → Fin M) → Finset (Finset (Fin n)) :=
    fun f ↦ Pu.filter fun S ↦ ∀ e ∈ edgeSub S, f e ∈ Finset.univ.erase c0
  have hsum_C3 : ∑ f : T → Fin M, #(C3 f) = n.choose 3 * M ^ (n.choose 2 - 3) := by
    simp only [C3, Finset.card_filter]; rw [Finset.sum_comm]
    have hterm : ∀ S ∈ P3, (∑ f : T → Fin M,
        if ∀ e ∈ edgeSub S, f e ∈ ({c0} : Finset (Fin M)) then 1 else 0) =
          M ^ (n.choose 2 - 3) := fun S hS ↦ by
      rw [← Finset.card_filter, card_fun_mem_subset, hcardT, hcard_edgeSub,
        (Finset.mem_powersetCard.mp hS).2]; norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]; simp [P3]
  have hsum_Iu : ∑ f : T → Fin M, #(Iu f) =
      n.choose u * ((M - 1) ^ (u.choose 2) * M ^ (n.choose 2 - u.choose 2)) := by
    simp only [Iu, Pu, Finset.card_filter]; rw [Finset.sum_comm]
    have hterm : ∀ S ∈ Pu, (∑ f : T → Fin M,
        if ∀ e ∈ edgeSub S, f e ∈ Finset.univ.erase c0 then 1 else 0) =
          (M - 1) ^ (u.choose 2) * M ^ (n.choose 2 - u.choose 2) := fun S hS ↦ by
      rw [← Finset.card_filter, card_fun_mem_subset, hcardT, hcard_edgeSub,
        (Finset.mem_powersetCard.mp hS).2, Finset.card_erase_of_mem (Finset.mem_univ c0),
        Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]; simp [Pu]
  have hsum_lt : ∑ f : T → Fin M, (2 * #(C3 f) + n * #(Iu f)) < ∑ _f : T → Fin M, n := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_C3, hsum_Iu,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hcardT, smul_eq_mul]
    have hX : 1 ≤ M ^ (n.choose 2) := Nat.one_le_pow _ _ hM1
    nlinarith
  obtain ⟨f₀, -, hf₀⟩ := Finset.exists_lt_of_sum_lt hsum_lt
  have hIu_zero : #(Iu f₀) = 0 := by nlinarith
  have hpair_mem : ∀ {x y : Fin n}, x ≠ y → ({x, y} : Finset (Fin n)) ∈ P2 := fun hxy ↦
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hxy⟩
  let G₀ : SimpleGraph (Fin n) :=
    { Adj := fun x y ↦ ∃ hxy : x ≠ y, f₀ ⟨{x, y}, hpair_mem hxy⟩ = c0
      symm := ⟨fun x y ⟨hxy, hf⟩ ↦ ⟨hxy.symm, by simp_rw [Finset.pair_comm y x]; exact hf⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩ }
  let pickV : Finset (Fin n) → Fin n := fun S ↦ if h : S.Nonempty then h.choose else ⟨0, by omega⟩
  let D : Finset (Fin n) := (C3 f₀).image pickV
  let U : Finset (Fin n) := Finset.univ \ D
  have hD_le : #D ≤ #(C3 f₀) := Finset.card_image_le
  have hU_add : #U + #D = n := by
    simpa [U] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ D)
  set t : ℕ := #U
  let eU : Fin t ≃ {x : Fin n // x ∈ U} := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
  let emb : Fin t ↪ Fin n := ⟨fun a ↦ (eU a).1, fun a b h ↦ eU.injective (Subtype.ext h)⟩
  let F : SimpleGraph (Fin t) := G₀.comap emb
  refine ⟨t, by omega, F, fun S hS ↦ ?_, ?_⟩
  · rw [isNClique_iff] at hS
    have hmem : S.map emb ∈ C3 f₀ := by
      simp only [C3, P3, edgeSub, Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_univ,
        true_and, Finset.card_map, Finset.mem_singleton]
      refine ⟨⟨Finset.subset_univ _, hS.2⟩, fun e he ↦ ?_⟩
      obtain ⟨x, y, hxy, he_eq⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp e.2).2
      rcases Finset.mem_map.mp (he (he_eq ▸ Finset.mem_insert_self x {y})) with ⟨a, ha, rfl⟩
      rcases Finset.mem_map.mp
        (he (he_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))) with ⟨b, hb, rfl⟩
      rcases hS.1 ha hb (fun h ↦ hxy (congrArg emb h)) with ⟨_, hf⟩
      convert hf using 2; exact Subtype.ext he_eq
    have hne : (S.map emb).Nonempty := by rw [← Finset.card_pos, Finset.card_map, hS.2]; omega
    have hpick : pickV (S.map emb) ∈ S.map emb := by
      dsimp [pickV]; rw [dite_eq_left hne]; exact hne.choose_spec
    rcases Finset.mem_map.mp hpick with ⟨a, -, ha_eq⟩
    have haU : emb a ∈ U := (eU a).2; rw [ha_eq] at haU
    exact (Finset.mem_sdiff.mp haU).2 (Finset.mem_image_of_mem pickV hmem)
  · obtain ⟨I, hI, hcard⟩ := F.exists_isNIndepSet_indepNum; rw [← hcard]; by_contra! hge
    obtain ⟨S', hS'sub, hS'card⟩ :=
      Finset.exists_subset_card_eq (n := u) (s := I.map emb) (by simpa using hge)
    have hmem : S' ∈ Iu f₀ := by
      simp only [Iu, Pu, edgeSub, Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_univ,
        true_and, Finset.mem_erase, ne_eq, and_true]
      refine ⟨⟨Finset.subset_univ S', hS'card⟩, fun e he hf0 ↦ ?_⟩
      obtain ⟨x, y, hxy, he_eq⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp e.2).2
      rcases Finset.mem_map.mp
        (hS'sub (he (he_eq ▸ Finset.mem_insert_self x {y}))) with ⟨a, ha, rfl⟩
      rcases Finset.mem_map.mp (hS'sub
        (he (he_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))) with ⟨b, hb, rfl⟩
      exact hI ha hb (fun h ↦ hxy (congrArg emb h))
        ⟨hxy, by convert hf0 using 2; exact Subtype.ext he_eq.symm⟩
    have := Finset.card_pos.mpr ⟨S', hmem⟩; omega

private lemma exists_cliqueFree_three_indepNum_lt {α : ℝ} (hα : 0 < α) :
    ∃ t : ℕ, 1 ≤ t ∧ ∃ F : SimpleGraph (Fin t), F.CliqueFree 3 ∧ (F.indepNum : ℝ) < α * t := by
  set L : ℕ := max 12 (⌊1 / α⌋₊ + 1)
  have hL12 : 12 ≤ L := le_max_left _ _
  have hL_pos : (0 : ℝ) < L := by positivity
  have hinvL_lt : (1 : ℝ) / L < α := by
    have h1 : ((⌊1 / α⌋₊ + 1 : ℕ) : ℝ) ≤ L := mod_cast le_max_right 12 (⌊1 / α⌋₊ + 1)
    have hL_gt : 1 / α < (L : ℝ) := by push_cast at h1; linarith [Nat.lt_floor_add_one (1 / α)]
    rw [div_lt_iff₀ hL_pos]; rw [div_lt_iff₀ hα] at hL_gt; linarith
  set M : ℕ := 2 ^ (2 * L); set n : ℕ := 2 ^ (3 * L); set u : ℕ := 10 * L * M
  have h20 : 20 * L ^ 2 ≤ 2 ^ L := twenty_mul_sq_le_two_pow hL12
  have hM_ge2 : 2 ≤ M := by
    have := Nat.pow_le_pow_right (n := 2) (by omega) (show 1 ≤ 2 * L by omega); omega
  have hu_lt_half : 2 * u < n := by
    calc 2 * u = 20 * L * 2 ^ (2 * L) := by dsimp [u, M]; ring
      _ < 2 ^ L * 2 ^ (2 * L) := Nat.mul_lt_mul_of_pos_right (by nlinarith) (by positivity)
      _ = n := by dsimp [n]; rw [← pow_add]; ring_nf
  have hn_ge4 : 4 ≤ n := by
    have := Nat.pow_le_pow_right (n := 2) (by omega) (show 2 ≤ 3 * L by omega)
    norm_num at this; exact this
  have h3_le : 3 ≤ n.choose 2 := by
    rw [Nat.choose_two_right]; have := Nat.mul_le_mul hn_ge4 (show 3 ≤ n - 1 by omega); omega
  have hu2_le : u.choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 (by omega)
  have hbd_C3 : 12 * (n.choose 3 * M ^ (n.choose 2 - 3)) ≤ 2 * n * M ^ (n.choose 2) := by
    have hch3 : 6 * n.choose 3 ≤ n ^ 3 := by
      have h1 := Nat.descFactorial_eq_factorial_mul_choose n 3
      rw [show Nat.factorial 3 = 6 by decide] at h1; linarith [Nat.descFactorial_le_pow n 3]
    have hn3_eq : n ^ 3 = n * M ^ 3 := by
      dsimp [n, M]; rw [← pow_mul, ← pow_mul, ← pow_add]; ring_nf
    calc 12 * (n.choose 3 * M ^ (n.choose 2 - 3))
        = 2 * (6 * n.choose 3) * M ^ (n.choose 2 - 3) := by ring
      _ ≤ 2 * (n * M ^ 3) * M ^ (n.choose 2 - 3) := by rw [← hn3_eq]; gcongr
      _ = 2 * n * M ^ (n.choose 2) := by
          rw [← mul_assoc 2 n (M ^ 3), mul_assoc (2 * n), ← pow_add, Nat.add_sub_of_le h3_le]
  have hbd_Iu :
      4 * (n * (n.choose u * ((M - 1) ^ (u.choose 2) * M ^ (n.choose 2 - u.choose 2)))) ≤
        M ^ (n.choose 2) := by
    set q : ℕ := 4 * L * u
    have hMq_le : M * q ≤ u.choose 2 := by
      rw [Nat.choose_two_right]
      have hu_ge : 8 * L * M + 1 ≤ u := by dsimp [u]; nlinarith
      have hmul : u * (8 * L * M) ≤ u * (u - 1) := Nat.mul_le_mul_left u (by omega)
      have heq : 2 * (M * q) = u * (8 * L * M) := by dsimp [q]; ring
      omega
    have hbern : 2 * (M - 1) ^ M ≤ M ^ M := by
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ M)] using
        two_mul_pow_le_succ_pow (M - 1) (by omega)
    have hpow_u : 2 ^ q * (M - 1) ^ (u.choose 2) ≤ M ^ (u.choose 2) := by
      have hbq : 2 ^ q * (M - 1) ^ (M * q) ≤ M ^ (M * q) := by
        calc 2 ^ q * (M - 1) ^ (M * q)
            = (2 * (M - 1) ^ M) ^ q := by rw [mul_pow, ← pow_mul]
          _ ≤ (M ^ M) ^ q := Nat.pow_le_pow_left hbern q
          _ = M ^ (M * q) := (pow_mul M M q).symm
      rw [(Nat.add_sub_of_le hMq_le).symm, pow_add, pow_add, ← mul_assoc]
      exact Nat.mul_le_mul hbq (Nat.pow_le_pow_left (by omega) _)
    have hchu : n.choose u ≤ n ^ u := by
      nlinarith [Nat.descFactorial_eq_factorial_mul_choose n u, Nat.descFactorial_le_pow n u,
        Nat.factorial_pos u]
    have h4n_le : 4 * (n * n.choose u) ≤ 2 ^ q := by
      have hle1 : 4 * (n * n.choose u) ≤ 2 ^ 2 * (2 ^ (3 * L) * (2 ^ (3 * L)) ^ u) := by
        dsimp [n]; gcongr
      rw [← pow_mul, ← pow_add, ← pow_add] at hle1
      exact hle1.trans (Nat.pow_le_pow_right (by omega) (by dsimp [q, u]; nlinarith))
    calc 4 * (n * (n.choose u * ((M - 1) ^ (u.choose 2) * M ^ (n.choose 2 - u.choose 2))))
        = (4 * (n * n.choose u)) * (M - 1) ^ (u.choose 2) * M ^ (n.choose 2 - u.choose 2) := by
            ring
      _ ≤ (2 ^ q * (M - 1) ^ (u.choose 2)) * M ^ (n.choose 2 - u.choose 2) := by gcongr
      _ ≤ M ^ (u.choose 2) * M ^ (n.choose 2 - u.choose 2) := by gcongr
      _ = M ^ (n.choose 2) := by rw [← pow_add, Nat.add_sub_of_le hu2_le]
  obtain ⟨t, ht_gt, F, hF_cf, hF_ind⟩ :=
    exists_cliqueFree_three_of_params n u M hn_ge4 (by omega) hbd_C3 hbd_Iu
  refine ⟨t, by omega, F, hF_cf, ?_⟩
  have hu_real : (u : ℝ) ≤ (1 : ℝ) / L * ((n : ℝ) / 2) := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hL_pos]
    have h20' : (20 : ℝ) * (L : ℝ) ^ 2 ≤ (2 : ℝ) ^ L := mod_cast h20
    have heq1 : (u : ℝ) * L = 10 * (L : ℝ) ^ 2 * (2 : ℝ) ^ (2 * L) := by
      dsimp [u, M]; push_cast; ring
    have heq2 : (n : ℝ) / 2 = ((2 : ℝ) ^ L / 2) * (2 : ℝ) ^ (2 * L) := by
      dsimp [n]; rw [pow_mul', pow_mul']; push_cast; ring
    rw [heq1, heq2]; nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (2 * L) by positivity]
  have hn2_lt_t : (n : ℝ) / 2 < t := by linarith [show (n : ℝ) < 2 * t from mod_cast ht_gt]
  calc (F.indepNum : ℝ) < u := mod_cast hF_ind
    _ ≤ (1 : ℝ) / L * ((n : ℝ) / 2) := hu_real
    _ < (1 : ℝ) / L * t := mul_lt_mul_of_pos_left hn2_lt_t (by positivity)
    _ < α * t := mul_lt_mul_of_pos_right hinvL_lt (Nat.cast_pos.mpr (by omega))

private lemma card_edgeFinset_le_ramseyTuranNumber_add {ℓ n₁ n₂ s₁ s₂ : ℕ} (hℓ : 2 ≤ ℓ)
    {G₁ : SimpleGraph (Fin n₁)} [DecidableRel G₁.Adj] (hG₁_cf : G₁.CliqueFree ℓ)
    (hG₁_ind : G₁.indepNum ≤ s₁) {G₂ : SimpleGraph (Fin n₂)} (hG₂_cf : G₂.CliqueFree ℓ)
    (hG₂_ind : G₂.indepNum ≤ s₂) :
    #G₁.edgeFinset ≤ ramseyTuranNumber ℓ (n₁ + n₂) (s₁ + s₂) := by
  classical
  let G : SimpleGraph (Fin n₁ ⊕ Fin n₂) :=
    { Adj := fun u v ↦ match u, v with
        | Sum.inl a, Sum.inl b => G₁.Adj a b
        | Sum.inr a, Sum.inr b => G₂.Adj a b
        | _, _ => False
      symm := ⟨by rintro (a | a) (b | b) h <;> first | exact h.symm | exact h⟩
      loopless := ⟨by rintro (a | a) h; exacts [G₁.loopless.irrefl a h, G₂.loopless.irrefl a h]⟩ }
  have hcf : G.CliqueFree ℓ := by
    intro S hS; rw [isNClique_iff] at hS
    obtain ⟨u, hu, -, -, -⟩ := Finset.one_lt_card.mp (by omega : 1 < #S)
    rcases u with a | a
    · let S₁ : Finset (Fin n₁) := {x | Sum.inl x ∈ S}
      have heq : S = S₁.map ⟨Sum.inl, Sum.inl_injective⟩ := by
        ext (b | b); · simp [S₁]
        simp [S₁, show Sum.inr b ∉ S from fun hb ↦ hS.1 hu hb (by simp)]
      refine hG₁_cf S₁ ⟨fun x hx y hy hxy ↦ ?_,
        by simpa using (congrArg Finset.card heq).symm.trans hS.2⟩
      rw [Finset.mem_coe, Finset.mem_filter] at hx hy
      exact hS.1 hx.2 hy.2 fun h ↦ hxy (Sum.inl_injective h)
    · let S₂ : Finset (Fin n₂) := {x | Sum.inr x ∈ S}
      have heq : S = S₂.map ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext (b | b)
        · simp [S₂, show Sum.inl b ∉ S from fun hb ↦ hS.1 hu hb (by simp)]
        · simp [S₂]
      refine hG₂_cf S₂ ⟨fun x hx y hy hxy ↦ ?_,
        by simpa using (congrArg Finset.card heq).symm.trans hS.2⟩
      rw [Finset.mem_coe, Finset.mem_filter] at hx hy
      exact hS.1 hx.2 hy.2 fun h ↦ hxy (Sum.inr_injective h)
  have hind : G.indepNum ≤ s₁ + s₂ := by
    obtain ⟨I, hI, hcard⟩ := G.exists_isNIndepSet_indepNum; rw [← hcard]
    let I₁ : Finset (Fin n₁) := Finset.univ.filter fun a ↦ Sum.inl a ∈ I
    let I₂ : Finset (Fin n₂) := Finset.univ.filter fun b ↦ Sum.inr b ∈ I
    have hI_eq : #I = #I₁ + #I₂ := by
      have hb : I = I₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ I₂.map ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext (a | b) <;> simp [I₁, I₂]
      rw [hb, Finset.card_union_of_disjoint] <;> simp [Finset.disjoint_left]
    have h1 : #I₁ ≤ s₁ := (show G₁.IsIndepSet (I₁ : Set (Fin n₁)) from fun a ha b hb hab ↦ by
      rw [Finset.mem_coe, Finset.mem_filter] at ha hb
      exact hI ha.2 hb.2 fun h ↦ hab (Sum.inl_injective h)).card_le_indepNum.trans hG₁_ind
    have h2 : #I₂ ≤ s₂ := (show G₂.IsIndepSet (I₂ : Set (Fin n₂)) from fun a ha b hb hab ↦ by
      rw [Finset.mem_coe, Finset.mem_filter] at ha hb
      exact hI ha.2 hb.2 fun h ↦ hab (Sum.inr_injective h)).card_le_indepNum.trans hG₂_ind
    omega
  have hedges : #G₁.edgeFinset ≤ #G.edgeFinset := by
    suffices 2 * #G₁.edgeFinset ≤ 2 * #G.edgeFinset by omega
    rw [← G₁.sum_degrees_eq_twice_card_edges, ← G.sum_degrees_eq_twice_card_edges,
      Fintype.sum_sum_type]
    refine le_trans (Finset.sum_le_sum fun a _ ↦ ?_) (Nat.le_add_right _ _)
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    refine (by simp : _ = #((G₁.neighborFinset a).map ⟨Sum.inl, Sum.inl_injective⟩)).trans_le
      (Finset.card_le_card fun z hz ↦ ?_)
    rcases Finset.mem_map.mp hz with ⟨b, hb, rfl⟩; rw [mem_neighborFinset] at hb ⊢; exact hb
  exact hedges.trans
    (by simpa [Fintype.card_sum] using card_edgeFinset_le_ramseyTuranNumber hcf hind)

private lemma ramseyTuranNumber_le_add_of_exists {ℓ n₁ n₂ s₁ s₂ : ℕ} (hℓ : 2 ≤ ℓ)
    {G₂ : SimpleGraph (Fin n₂)} (hG₂_cf : G₂.CliqueFree ℓ) (hG₂_ind : G₂.indepNum ≤ s₂) :
    ramseyTuranNumber ℓ n₁ s₁ ≤ ramseyTuranNumber ℓ (n₁ + n₂) (s₁ + s₂) := by
  rw [← Fintype.card_fin n₁, ramseyTuranNumber_le_iff]; intro G₁ _ hcf hind
  simpa using card_edgeFinset_le_ramseyTuranNumber_add hℓ hcf hind hG₂_cf hG₂_ind

private lemma exists_blowup_disjoint_copies {ℓ m t s₁ k rF rem n : ℕ} (hℓ : 3 ≤ ℓ)
    {G₁ : SimpleGraph (Fin m)} [DecidableRel G₁.Adj] (hG₁_cf : G₁.CliqueFree ℓ)
    (hG₁_ind : G₁.indepNum ≤ s₁) {F : SimpleGraph (Fin t)} (hF_cf : F.CliqueFree ℓ)
    (hn : k * m + rF * t + rem = n) :
    k ^ 2 * #G₁.edgeFinset ≤ ramseyTuranNumber ℓ n (k * s₁ + rF * F.indepNum + rem) := by
  classical
  have hbw : k ^ 2 * #G₁.edgeFinset ≤ ramseyTuranNumber ℓ (k * m) (k * s₁) := by
    let w : Fin m → ℕ := fun _ ↦ k
    let B := G₁.comap (Sigma.fst : (Σ i : Fin m, Fin (w i)) → Fin m)
    have hcard : Fintype.card (Σ i : Fin m, Fin (w i)) = k * m := by simp [w, Nat.mul_comm]
    have hcf : B.CliqueFree ℓ := cliqueFree_comap _ hG₁_cf
    have hind : B.indepNum ≤ k * s₁ := indepNum_comap_sigma_fst_le G₁ w fun J hJ ↦ by
      simpa [w, Nat.mul_comm] using Nat.mul_le_mul_left k (hJ.card_le_indepNum.trans hG₁_ind)
    have hedges : k ^ 2 * #G₁.edgeFinset = #B.edgeFinset := by
      suffices 2 * (k ^ 2 * #G₁.edgeFinset) = 2 * #B.edgeFinset by omega
      rw [two_mul_card_edgeFinset_comap_sigma_fst G₁ w,
        show 2 * (k ^ 2 * #G₁.edgeFinset) = k ^ 2 * (2 * #G₁.edgeFinset) by ring,
        ← G₁.sum_degrees_eq_twice_card_edges, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← card_neighborFinset_eq_degree]
      have h1 : #(G₁.neighborFinset a) = ∑ b : Fin m, if G₁.Adj a b then 1 else 0 := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
        congr 1; ext b; simp [mem_neighborFinset]
      rw [h1, Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases h : G₁.Adj a b <;> simp [h, w, sq]
    rw [hedges, ← hcard]; exact card_edgeFinset_le_ramseyTuranNumber hcf hind
  have hrF : ∀ c : ℕ, ramseyTuranNumber ℓ (k * m) (k * s₁) ≤
      ramseyTuranNumber ℓ (k * m + c * t) (k * s₁ + c * F.indepNum) := fun c ↦ by
    induction c with
    | zero => simp
    | succ c ih =>
        simpa [Nat.succ_mul, Nat.add_assoc] using
          ih.trans (ramseyTuranNumber_le_add_of_exists (by omega) hF_cf le_rfl)
  have hbot_ind : (⊥ : SimpleGraph (Fin rem)).indepNum ≤ rem := by
    obtain ⟨I, _, hI⟩ := (⊥ : SimpleGraph (Fin rem)).exists_isNIndepSet_indepNum
    rw [← hI]; simpa using Finset.card_le_univ I
  rw [← hn]; exact hbw.trans ((hrF rF).trans (ramseyTuranNumber_le_add_of_exists (by omega)
    (cliqueFree_bot (by omega : 2 ≤ ℓ)) hbot_ind))

/-- **Erdős–Hajnal–Sós–Szemerédi (1983) limit existence**: for every `ℓ : ℕ` and `α : ℝ`, the
normalized sequence `ex_ℓ(n, ⌊α n⌋) / n.choose 2` converges to `ramseyTuranDensity ℓ α`. -/
theorem tendsto_ramseyTuranDensity (ℓ : ℕ) (α : ℝ) :
    Tendsto (fun n : ℕ ↦ (ramseyTuranNumber ℓ n ⌊α * n⌋₊ : ℝ) / (n.choose 2 : ℝ))
      atTop (𝓝 (ramseyTuranDensity ℓ α)) := by
  suffices hconv : ∃ L : ℝ,
      Tendsto (fun n : ℕ ↦ (ramseyTuranNumber ℓ n ⌊α * n⌋₊ : ℝ) / (n.choose 2 : ℝ)) atTop (𝓝 L) by
    rcases hconv with ⟨L, hL⟩; rw [ramseyTuranDensity, hL.limUnder_eq]; exact hL
  rcases ℓ with _ | _ | _ | ℓ₀; · exact ⟨0, by simp⟩
  · exact ⟨0, by simp⟩
  · exact ⟨0, by simp⟩
  set ℓ : ℕ := ℓ₀ + 3; have hℓ : 3 ≤ ℓ := by omega
  by_cases hα : α ≤ 0
  · refine ⟨0, ?_⟩
    have hzero : ∀ n : ℕ, (ramseyTuranNumber ℓ n ⌊α * n⌋₊ : ℝ) / (n.choose 2 : ℝ) = 0 := fun n ↦ by
      simp [Nat.floor_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hα (Nat.cast_nonneg n))]
    simp_rw [hzero]; exact tendsto_const_nhds
  push Not at hα
  set μ : ℕ → ℝ := fun m ↦ 2 * (ramseyTuranNumber ℓ m ⌊α * m⌋₊ : ℝ) / (m : ℝ) ^ 2
  have hμ_bdd : BddAbove (Set.range μ) := by
    refine ⟨1, ?_⟩; rintro _ ⟨m, rfl⟩; rcases m.eq_zero_or_pos with rfl | hm; · simp [μ]
    have hle_c2 : ramseyTuranNumber ℓ m ⌊α * m⌋₊ ≤ m.choose 2 := by
      rw [← Fintype.card_fin m, ramseyTuranNumber_le_iff]
      exact fun G _ _ _ ↦ by simpa using G.card_edgeFinset_le_card_choose_two
    have h2c2 : 2 * m.choose 2 ≤ m ^ 2 := by
      rw [Nat.choose_two_right, sq]
      exact (Nat.mul_div_le (m * (m - 1)) 2).trans (Nat.mul_le_mul_left m (Nat.sub_le m 1))
    dsimp [μ]; rw [div_le_one (by positivity)]
    exact_mod_cast (show 2 * ramseyTuranNumber ℓ m ⌊α * m⌋₊ ≤ m ^ 2 by omega)
  set L : ℝ := ⨆ m : ℕ, μ m
  obtain ⟨t, -, F, hF_cf3, hF_ind⟩ := exists_cliqueFree_three_indepNum_lt hα
  have hF_cf : F.CliqueFree ℓ := hF_cf3.mono hℓ
  set δ : ℝ := α * t - F.indepNum; have hδ_pos : 0 < δ := sub_pos.mpr hF_ind
  refine ⟨L, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  have hup_ev : ∀ᶠ n : ℕ in atTop,
      (ramseyTuranNumber ℓ n ⌊α * n⌋₊ : ℝ) / (n.choose 2 : ℝ) < L + ε := by
    have hlim_up : Tendsto (fun n : ℕ ↦ L * ((n : ℝ) / ((n : ℝ) - 1))) atTop (𝓝 L) := by
      simpa using tendsto_const_nhds.mul tendsto_nat_div_pred
    filter_upwards [eventually_ge_atTop 2,
      hlim_up.eventually (eventually_lt_nhds (show L < L + ε by linarith))] with n hn hlt
    have heq : (ramseyTuranNumber ℓ n ⌊α * n⌋₊ : ℝ) / (n.choose 2 : ℝ) =
        μ n * ((n : ℝ) / ((n : ℝ) - 1)) := by
      dsimp [μ]; rw [Nat.cast_choose_two]
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ n from mod_cast hn]
      field_simp
    have hpos : 0 ≤ (n : ℝ) / ((n : ℝ) - 1) :=
      div_nonneg (by positivity) (by linarith [show (2 : ℝ) ≤ n from mod_cast hn])
    exact (heq ▸ mul_le_mul_of_nonneg_right (le_ciSup hμ_bdd n) hpos).trans_lt hlt
  have hlo_ev : ∀ᶠ n : ℕ in atTop,
      L - ε < (ramseyTuranNumber ℓ n ⌊α * n⌋₊ : ℝ) / (n.choose 2 : ℝ) := by
    by_cases hL_le : L ≤ ε / 2
    · filter_upwards [eventually_ge_atTop 0] with n _
      linarith [show 0 ≤ (ramseyTuranNumber ℓ n ⌊α * n⌋₊ : ℝ) / (n.choose 2 : ℝ) by positivity]
    push Not at hL_le
    obtain ⟨m, hm_gt⟩ : ∃ m : ℕ, L - ε / 2 < μ m := exists_lt_of_lt_ciSup (by linarith)
    have hμm_pos : 0 < μ m := by linarith
    have hm_pos : 0 < m := by
      by_contra hm0; rw [show m = 0 by omega] at hμm_pos; simp [μ] at hμm_pos
    have hrt_pos : 0 < ramseyTuranNumber ℓ m ⌊α * m⌋₊ := by
      by_contra h0; simp [μ, show ramseyTuranNumber ℓ m ⌊α * m⌋₊ = 0 by omega] at hμm_pos
    obtain ⟨G₀, _, hG₀_cf, hG₀_ind, _⟩ :=
      (lt_ramseyTuranNumber_iff (V := Fin m)).mp (by simpa using hrt_pos)
    obtain ⟨G₁, _, hG₁_ext⟩ :=
      (exists_isRamseyTuranExtremal_iff_exists (V := Fin m)).mpr ⟨G₀, hG₀_cf, hG₀_ind⟩
    rw [isRamseyTuranExtremal_iff, Fintype.card_fin] at hG₁_ext
    rcases hG₁_ext with ⟨hG₁_cf, hG₁_ind, hG₁_edges⟩
    set rF : ℕ := ⌊(m : ℝ) / δ⌋₊ + 1
    have hrF_gt : (m : ℝ) < (rF : ℝ) * δ :=
      (div_lt_iff₀ hδ_pos).mp (by dsimp [rF]; push_cast; exact Nat.lt_floor_add_one _)
    set C : ℕ := rF * t + m
    have hlim_lo : Tendsto (fun n : ℕ ↦ (((n : ℝ) - C) ^ 2 / ((n : ℝ) * ((n : ℝ) - 1))) * μ m)
        atTop (𝓝 (μ m)) := by
      simpa using (tendsto_sub_sq_div_mul_pred (C : ℝ)).mul tendsto_const_nhds
    filter_upwards [eventually_ge_atTop (C + 2),
      hlim_lo.eventually (eventually_gt_nhds (show L - ε < μ m by linarith))] with n hn hgt
    set k : ℕ := (n - rF * t) / m; set rem : ℕ := (n - rF * t) % m
    have hrem_lt : rem < m := Nat.mod_lt _ hm_pos
    have hn_decomp : k * m + rF * t + rem = n := by
      have hdm := Nat.div_add_mod (n - rF * t) m; rw [Nat.mul_comm] at hdm
      have : rF * t ≤ n := by dsimp [C] at hn; omega
      dsimp [k, rem]; omega
    have hs_le : k * ⌊α * m⌋₊ + rF * F.indepNum + rem ≤ ⌊α * n⌋₊ := Nat.le_floor <| by
      have hfl_m : (⌊α * m⌋₊ : ℝ) ≤ α * m := Nat.floor_le (by positivity)
      have hF_eq : (F.indepNum : ℝ) = α * t - δ := by dsimp [δ]; ring
      have hkm_le_n : (k : ℝ) * m + (rF : ℝ) * t ≤ n := mod_cast (show k * m + rF * t ≤ n by omega)
      have hrem_m : (rem : ℝ) ≤ m := mod_cast hrem_lt.le
      calc ((k * ⌊α * m⌋₊ + rF * F.indepNum + rem : ℕ) : ℝ)
          = (k : ℝ) * (⌊α * m⌋₊ : ℝ) + (rF : ℝ) * (F.indepNum : ℝ) + rem := by push_cast; ring
        _ ≤ (k : ℝ) * (α * m) + (rF : ℝ) * (α * t - δ) + m := by rw [hF_eq]; gcongr
        _ = α * ((k : ℝ) * m + (rF : ℝ) * t) + ((m : ℝ) - (rF : ℝ) * δ) := by ring
        _ ≤ α * n := by linarith [mul_le_mul_of_nonneg_left hkm_le_n hα.le]
    have hrt_ge : k ^ 2 * ramseyTuranNumber ℓ m ⌊α * m⌋₊ ≤ ramseyTuranNumber ℓ n ⌊α * n⌋₊ :=
      (hG₁_edges ▸ exists_blowup_disjoint_copies hℓ hG₁_cf hG₁_ind hF_cf hn_decomp).trans
        (ramseyTuranNumber_mono_indep hs_le)
    have hkm_ge : (n : ℝ) - C ≤ (k : ℝ) * m := by
      linarith [show (n : ℝ) ≤ (k : ℝ) * m + C from mod_cast (by dsimp [C]; omega : n ≤ k * m + C)]
    have hnC_nn : 0 ≤ (n : ℝ) - C := by linarith [show (C : ℝ) ≤ n from mod_cast (by omega : C ≤ n)]
    have hsq_le : ((n : ℝ) - C) ^ 2 ≤ ((k : ℝ) * m) ^ 2 := pow_le_pow_left₀ hnC_nn hkm_ge 2
    have hc2_pos : (0 : ℝ) < (n.choose 2 : ℝ) := mod_cast Nat.choose_pos (by omega : 2 ≤ n)
    have hrt_real : ((k : ℝ) ^ 2 * (ramseyTuranNumber ℓ m ⌊α * m⌋₊ : ℝ)) / (n.choose 2 : ℝ) ≤
        (ramseyTuranNumber ℓ n ⌊α * n⌋₊ : ℝ) / (n.choose 2 : ℝ) :=
      div_le_div_of_nonneg_right (mod_cast hrt_ge) hc2_pos.le
    have halg : (((n : ℝ) - C) ^ 2 / ((n : ℝ) * ((n : ℝ) - 1))) * μ m ≤
        ((k : ℝ) ^ 2 * (ramseyTuranNumber ℓ m ⌊α * m⌋₊ : ℝ)) / (n.choose 2 : ℝ) := by
      dsimp [μ]; rw [Nat.cast_choose_two]
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hn_nn : 0 < (n : ℝ) * ((n : ℝ) - 1) := by
        nlinarith [show (2 : ℝ) ≤ n from mod_cast (by omega : 2 ≤ n)]
      calc (((n : ℝ) - C) ^ 2 / ((n : ℝ) * ((n : ℝ) - 1))) *
            (2 * (ramseyTuranNumber ℓ m ⌊α * m⌋₊ : ℝ) / (m : ℝ) ^ 2)
          ≤ (((k : ℝ) * m) ^ 2 / ((n : ℝ) * ((n : ℝ) - 1))) *
              (2 * (ramseyTuranNumber ℓ m ⌊α * m⌋₊ : ℝ) / (m : ℝ) ^ 2) := by gcongr
        _ = ((k : ℝ) ^ 2 * (ramseyTuranNumber ℓ m ⌊α * m⌋₊ : ℝ)) /
              ((n : ℝ) * ((n : ℝ) - 1) / 2) := by field_simp
    linarith
  filter_upwards [hup_ev, hlo_ev] with n hup hlo
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

end RamseyTuranNumber

/-! ### 2. Turán Regime -/

section TuranRegime

private lemma indepNum_turanGraph_le {n r s : ℕ} (hr : 0 < r) (hs : n ≤ s * r) :
    (turanGraph n r).indepNum ≤ s := by
  obtain ⟨I, hI, hcard⟩ := (turanGraph n r).exists_isNIndepSet_indepNum; rw [← hcard]
  rcases I.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · simp
  · have hmod_eq : ∀ v ∈ I, v.val % r = u.val % r := fun v hv ↦ by
      by_cases hvu : v = u
      · rw [hvu]
      · have hna : ¬ (turanGraph n r).Adj v u := hI hv hu hvu
        rwa [turanGraph_adj, not_ne_iff] at hna
    have hinj : Set.InjOn (fun v : Fin n ↦ v.val / r) (I : Set (Fin n)) :=
      fun v₁ hv₁ v₂ hv₂ hdiv ↦ by
        dsimp at hdiv; apply Fin.ext
        rw [← Nat.div_add_mod v₁.val r, ← Nat.div_add_mod v₂.val r, hdiv,
          hmod_eq v₁ hv₁, hmod_eq v₂ hv₂]
    have hmaps : ∀ v ∈ I, v.val / r ∈ Finset.range s := fun v _ ↦
      Finset.mem_range.mpr
        ((Nat.mul_lt_mul_left hr).mp (by nlinarith [Nat.mul_div_le v.val r, v.isLt]))
    exact (Finset.card_image_of_injOn hinj).symm.trans_le
      ((Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)).trans_eq (Finset.card_range s))

/-- Exact finite Turán regime: for `2 ≤ ℓ` and `n ≤ s * (ℓ - 1)`,
`ramseyTuranNumber ℓ n s = turanNumber n (ℓ - 1)`. -/
theorem ramseyTuranNumber_eq_turanNumber_of_le_mul {ℓ n s : ℕ} (hℓ : 2 ≤ ℓ)
    (hs : n ≤ s * (ℓ - 1)) :
    ramseyTuranNumber ℓ n s = turanNumber n (ℓ - 1) := by
  refine le_antisymm (ramseyTuranNumber_le_turanNumber hℓ) ?_
  have hr : 0 < ℓ - 1 := by omega
  have hcf : (turanGraph n (ℓ - 1)).CliqueFree ℓ := by
    have := turanGraph_cliqueFree (n := n) hr; rwa [Nat.sub_add_cancel (by omega)] at this
  simpa [turanNumber] using card_edgeFinset_le_ramseyTuranNumber hcf (indepNum_turanGraph_le hr hs)

/-- Exact finite Mantel–Turán regime for triangle-free graphs: for `n ≤ 2 * s`,
`ramseyTuranNumber 3 n s = n ^ 2 / 4`. -/
theorem ramseyTuranNumber_three_eq_of_le_two_mul {n s : ℕ} (hs : n ≤ 2 * s) :
    ramseyTuranNumber 3 n s = n ^ 2 / 4 := by
  rw [ramseyTuranNumber_eq_turanNumber_of_le_mul (by omega) (by omega), turanNumber_two]

/-- For `Fintype.card V ≤ 2 * s`, there exists a triangle-free graph on `V` with `indepNum ≤ s`. -/
theorem exists_cliqueFree_three_indepNum_le_of_le_two_mul {V : Type*} [Fintype V] {s : ℕ}
    (hs : Fintype.card V ≤ 2 * s) :
    ∃ G : SimpleGraph V, G.CliqueFree 3 ∧ G.indepNum ≤ s := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  refine ⟨(turanGraph (Fintype.card V) 2).comap e,
    cliqueFree_comap e (turanGraph_cliqueFree (by omega : 0 < 2)), ?_⟩
  rw [(Iso.comap e (turanGraph (Fintype.card V) 2)).indepNum_eq]
  exact indepNum_turanGraph_le (by omega) (by omega)

/-- In the Turán regime `2 ≤ ℓ` and `1 / (ℓ - 1) ≤ α`,
`ramseyTuranDensity ℓ α = (ℓ - 2) / (ℓ - 1)`. -/
theorem ramseyTuranDensity_eq_of_inv_le {ℓ : ℕ} {α : ℝ}
    (hℓ : 2 ≤ ℓ) (hα : (1 : ℝ) / (ℓ - 1 : ℝ) ≤ α) :
    ramseyTuranDensity ℓ α = (ℓ - 2 : ℝ) / (ℓ - 1 : ℝ) := by
  set r : ℕ := ℓ - 1; have hr : 0 < r := by omega
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hr_eq : (ℓ - 1 : ℝ) = r := by dsimp [r]; rw [Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one]
  have hr2_eq : (ℓ - 2 : ℝ) = (r : ℝ) - 1 := by
    dsimp [r]; rw [Nat.cast_sub (by omega : 1 ≤ ℓ)]; push_cast; ring
  let f : ℕ → ℕ := fun k ↦ k * r
  have hf_top : Tendsto f atTop atTop :=
    tendsto_atTop_mono (fun k ↦ Nat.le_mul_of_pos_right k hr) tendsto_id
  have h1 := (tendsto_ramseyTuranDensity ℓ α).comp hf_top
  have h2 : Tendsto (fun k : ℕ ↦ ((r - 1 : ℝ) / r) * ((f k : ℝ) / ((f k : ℝ) - 1)))
      atTop (𝓝 ((ℓ - 2 : ℝ) / (ℓ - 1 : ℝ))) := by
    rw [hr_eq, hr2_eq]; simpa using tendsto_const_nhds.mul (tendsto_nat_div_pred.comp hf_top)
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [eventually_ge_atTop 2] with k hk
  have hk_fl : k ≤ ⌊α * (f k : ℝ)⌋₊ := Nat.le_floor <| by
    have hα' : (1 : ℝ) / r ≤ α := by rwa [← hr_eq]
    calc (k : ℝ) = (1 : ℝ) / r * (k * r : ℝ) := by field_simp
      _ ≤ α * (f k : ℝ) := by
          dsimp [f]; push_cast; exact mul_le_mul_of_nonneg_right hα' (by positivity)
  have hrt : ramseyTuranNumber ℓ (f k) ⌊α * (f k : ℝ)⌋₊ = turanNumber (f k) r :=
    ramseyTuranNumber_eq_turanNumber_of_le_mul hℓ (Nat.mul_le_mul_right r hk_fl)
  have hturan : (turanNumber (f k) r : ℝ) = ((f k : ℝ) ^ 2 * ((r : ℝ) - 1)) / (2 * r) := by
    rw [turanNumber_eq]; dsimp [f]; rw [Nat.mul_mod_left]
    have hc0 : Nat.choose 0 2 = 0 := rfl
    simp only [zero_pow two_ne_zero, tsub_zero, hc0, add_zero]
    rcases Nat.even_mul_pred_self r with ⟨m, hm⟩
    have hdvd : (k * r) ^ 2 * (r - 1) = (2 * r) * (k ^ 2 * m) := by
      calc (k * r) ^ 2 * (r - 1) = k ^ 2 * r * (r * (r - 1)) := by ring
        _ = (2 * r) * (k ^ 2 * m) := by rw [hm]; ring
    rw [hdvd, Nat.mul_div_right _ (by omega)]
    have hm_r : (r : ℝ) * ((r : ℝ) - 1) = 2 * m := by
      have hc := congrArg (Nat.cast (R := ℤ)) hm; zify [(show 1 ≤ r by omega)] at hc
      exact_mod_cast (by linarith : (r : ℤ) * (r - 1) = 2 * m)
    push_cast; rw [eq_div_iff (by positivity : (2 * (r : ℝ)) ≠ 0)]
    calc (k : ℝ) ^ 2 * m * (2 * r) = (k : ℝ) ^ 2 * r * (2 * m) := by ring
      _ = (k * r : ℝ) ^ 2 * (r - 1) := by rw [← hm_r]; ring
  have hf2 : 2 ≤ f k := by dsimp [f]; nlinarith
  have hfk0 : (f k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfk1 : (f k : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ f k from mod_cast hf2]
  dsimp only [Function.comp_def]; rw [hrt, hturan, Nat.cast_choose_two]; field_simp

/-- In the triangle-free Turán regime `1 / 2 ≤ α`, `ramseyTuranDensity 3 α = 1 / 2`. -/
theorem ramseyTuranDensity_three_eq_half_of_half_le {α : ℝ} (hα : 1 / 2 ≤ α) :
    ramseyTuranDensity 3 α = 1 / 2 := by
  have h := ramseyTuranDensity_eq_of_inv_le (ℓ := 3) (α := α) (by omega) (by norm_num; linarith)
  norm_num at h; exact h

/-- Asymptotic Turán regime: for `2 ≤ ℓ` and `1 / (ℓ - 1) ≤ α`,
`ex_ℓ(n, ⌊α n⌋) / n.choose 2 → (ℓ - 2) / (ℓ - 1)` as `n → ∞`. -/
theorem tendsto_ramseyTuranNumber_div_choose_two_of_inv_le {ℓ : ℕ} {α : ℝ}
    (hℓ : 2 ≤ ℓ) (hα : (1 : ℝ) / (ℓ - 1 : ℝ) ≤ α) :
    Tendsto (fun n : ℕ ↦ (ramseyTuranNumber ℓ n ⌊α * n⌋₊ : ℝ) / (n.choose 2 : ℝ))
      atTop (𝓝 ((ℓ - 2 : ℝ) / (ℓ - 1 : ℝ))) :=
  ramseyTuranDensity_eq_of_inv_le hℓ hα ▸ tendsto_ramseyTuranDensity ℓ α

end TuranRegime

/-! ### 3. Triangle-Free Trivial Bounds and Emptiness Witness -/

section TriangleFreeTrivial

/-- In a finite triangle-free graph `G`, every vertex has degree at most `G.indepNum`. -/
theorem CliqueFree.degree_le_indepNum {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : G.CliqueFree 3) (v : V) : G.degree v ≤ G.indepNum := by
  have hind : G.IsIndepSet (G.neighborFinset v : Set V) := by
    rw [coe_neighborFinset]; exact G.isIndepSet_neighborSet_of_triangleFree h v
  simpa [card_neighborFinset_eq_degree] using hind.card_le_indepNum

/-- In a finite triangle-free graph `G`, the maximum degree is at most `G.indepNum`. -/
theorem CliqueFree.maxDegree_le_indepNum {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : G.CliqueFree 3) : G.maxDegree ≤ G.indepNum := by
  rcases isEmpty_or_nonempty V with hE | hNE; · simp [maxDegree]
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex; rw [hv]; exact h.degree_le_indepNum v

/-- In a finite triangle-free graph `G`, `2 * #G.edgeFinset ≤ Fintype.card V * G.indepNum`. -/
theorem two_mul_card_edgeFinset_le_card_mul_indepNum {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : G.CliqueFree 3) :
    2 * #G.edgeFinset ≤ Fintype.card V * G.indepNum := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  simpa using Finset.sum_le_card_nsmul Finset.univ (fun v ↦ G.degree v) G.indepNum
    (fun v _ ↦ h.degree_le_indepNum v)

/-- For all `n, s : ℕ`, `2 * ramseyTuranNumber 3 n s ≤ n * s`. -/
theorem two_mul_ramseyTuranNumber_three_le (n s : ℕ) : 2 * ramseyTuranNumber 3 n s ≤ n * s := by
  rw [ramseyTuranNumber_def]
  let S := {m : ℕ | ∃ G : SimpleGraph (Fin n), ∃ _ : DecidableRel G.Adj,
    G.CliqueFree 3 ∧ G.indepNum ≤ s ∧ #G.edgeFinset = m}
  change 2 * sSup S ≤ n * s
  rcases S.eq_empty_or_nonempty with hemp | hne
  · rw [hemp, csSup_empty, Nat.bot_eq_zero, mul_zero]; exact Nat.zero_le _
  · obtain ⟨G, _, hcf, hind, hsup⟩ := Nat.sSup_mem hne (bddAbove_ramseyTuranEdgeSet (Fin n) 3 s)
    rw [← hsup]; exact (two_mul_card_edgeFinset_le_card_mul_indepNum hcf).trans
      (by simpa using Nat.mul_le_mul_left n hind)

/-- Real upper bound `(ramseyTuranNumber 3 n s : ℝ) ≤ n * s / 2`. -/
theorem ramseyTuranNumber_three_le_half (n s : ℕ) :
    (ramseyTuranNumber 3 n s : ℝ) ≤ (n : ℝ) * s / 2 := by
  have h : ((2 * ramseyTuranNumber 3 n s : ℕ) : ℝ) ≤ ((n * s : ℕ) : ℝ) :=
    Nat.cast_le.mpr (two_mul_ramseyTuranNumber_three_le n s)
  push_cast at h; linarith

/-- Eventual upper bound `ex_3(n, ⌊α n⌋) / n.choose 2 ≤ α + ε` for `0 ≤ α` and `ε > 0`. -/
theorem eventually_ramseyTuranNumber_three_div_choose_two_le {α : ℝ} (hα : 0 ≤ α) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (ramseyTuranNumber 3 n ⌊α * n⌋₊ : ℝ) / (n.choose 2 : ℝ) ≤ α + ε := by
  have hlim : Tendsto (fun n : ℕ ↦ α * ((n : ℝ) / ((n : ℝ) - 1))) atTop (𝓝 α) := by
    simpa using tendsto_const_nhds.mul tendsto_nat_div_pred
  filter_upwards [eventually_ge_atTop 2,
    hlim.eventually (eventually_le_nhds (show α < α + ε by linarith))] with n hn hbd
  have hc2_pos : (0 : ℝ) < (n.choose 2 : ℝ) := mod_cast Nat.choose_pos hn
  have hfl : (⌊α * n⌋₊ : ℝ) ≤ α * n := Nat.floor_le (by positivity)
  have hrt : (ramseyTuranNumber 3 n ⌊α * n⌋₊ : ℝ) ≤ α * (n : ℝ) ^ 2 / 2 :=
    (ramseyTuranNumber_three_le_half n ⌊α * n⌋₊).trans
      ((by gcongr : (n : ℝ) * (⌊α * n⌋₊ : ℝ) / 2 ≤ (n : ℝ) * (α * n) / 2).trans_eq (by ring))
  calc (ramseyTuranNumber 3 n ⌊α * n⌋₊ : ℝ) / (n.choose 2 : ℝ)
      ≤ (α * (n : ℝ) ^ 2 / 2) / (n.choose 2 : ℝ) := div_le_div_of_nonneg_right hrt hc2_pos.le
    _ = α * ((n : ℝ) / ((n : ℝ) - 1)) := by
        rw [Nat.cast_choose_two]
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ n from mod_cast hn]
        field_simp
    _ ≤ α + ε := hbd

/-- Trivial asymptotic upper bound `f_3(α) ≤ α` for all `0 ≤ α`. -/
theorem ramseyTuranDensity_three_le {α : ℝ} (hα : 0 ≤ α) : ramseyTuranDensity 3 α ≤ α := by
  by_contra! hgt
  have hle := le_of_tendsto (tendsto_ramseyTuranDensity 3 α)
    (eventually_ramseyTuranNumber_three_div_choose_two_le hα
      (show 0 < (ramseyTuranDensity 3 α - α) / 2 by linarith))
  linarith

/-- Ramsey emptiness witness (`R(3, 2) = 3`): no triangle-free graph on `Fin 3` has independence
number at most `1`. -/
theorem not_exists_cliqueFree_three_indepNum_le_one_fin_three :
    ¬ ∃ G : SimpleGraph (Fin 3), G.CliqueFree 3 ∧ G.indepNum ≤ 1 := by
  rintro ⟨G, hcf, hind⟩
  have hadj : ∀ u v : Fin 3, u ≠ v → G.Adj u v := fun u v huv ↦ by
    by_contra hna
    have hpair : G.IsIndepSet (({u, v} : Finset (Fin 3)) : Set (Fin 3)) := fun x hx y hy hxy ↦ by
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy rfl).elim
      · exact hna
      · exact fun h ↦ hna h.symm
      · exact (hxy rfl).elim
    have hc := hpair.card_le_indepNum; rw [Finset.card_pair huv] at hc; omega
  exact hcf Finset.univ ⟨fun u _ v _ huv ↦ hadj u v huv, rfl⟩

/-- Exact evaluation `ex_3(3, 1) = 0`. -/
theorem ramseyTuranNumber_three_three_one : ramseyTuranNumber 3 3 1 = 0 :=
  ramseyTuranNumber_eq_zero_of_not_exists not_exists_cliqueFree_three_indepNum_le_one_fin_three

end TriangleFreeTrivial

end SimpleGraph
