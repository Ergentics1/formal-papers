module

public import PaperLib.Combinatorics.Hypergraph.CoveringSystem

import PaperLib.Combinatorics.Hypergraph.CoveringSystemGraph
import Mathlib.Algebra.Order.Chebyshev

/-!
# De Caen's Bound, Turán's `(4, 3)`-Construction, and Partite Covering Bounds

Lower and upper extremal bounds for Turán `(k, r)`-covering systems built on
`PaperLib.Combinatorics.Hypergraph.CoveringSystem`:

1. **De Caen's (1983) lower bound**: double-counting independent extensions gives
   `(|V| + 1 - k) * |V|.choose r ≤ (|V| + 1 - r) * (k - 1).choose (r - 1) * #H.edges`,
   yielding `1 / (k - 1).choose (r - 1) ≤ t(k, r)` and `π(K_k^{(r)}) ≤ 1 - 1 / (k - 1).choose
   (r - 1)`.
2. **Turán's (1941) `(4, 3)`-construction and conjecture**: `turanSystemFourThree` proves
   `t(4, 3) ≤ 4 / 9` and `5 / 9 ≤ π(K_4^{(3)})`, non-monochromatic `m`-partite coverings yield
   `t(s, r) ≤ 1 / m ^ (r - 1)` for `m * (r - 1) < s`, and `TuranConjectureFourThree` captures the
   open conjecture `t(4, 3) = 4 / 9 ↔ π(K_4^{(3)}) = 5 / 9`.
3. **Non-vacuity and separation witnesses**: exact value `T(5, 4, 3) = 3` and sharp density
   intervals for `(4, 3)` and `(5, 3)`.

## Main declarations

- `TauCeti.UniformHypergraph.deCaen_card_edges_lower_bound`,
  `deCaen_turanSystemNumber_lower_bound`, `deCaen_turanSystemDensity_lower_bound`,
  `deCaen_singleTuranDensity_complete_le`
- `TauCeti.UniformHypergraph.turanSystemFourThree`, `isTuranSystem_turanSystemFourThree`,
  `card_edges_turanSystemFourThree_mul`, `turanSystemNumber_three_four_mul_le`,
  `turanSystemDensity_three_four_le`, `five_ninths_le_singleTuranDensity_complete_three_four`,
  `isTuranSystem_compl_nonMonoPartite`, `card_edges_compl_nonMonoPartite_mul`,
  `turanSystemDensity_le_inv_pow`, `TuranConjectureFourThree`,
  `turanConjectureFourThree_iff_singleTuranDensity`
- `TauCeti.UniformHypergraph.turanSystemNumber_three_four_five`,
  `turanSystemDensity_three_four_bounds`, `turanSystemDensity_three_five_bounds`
-/

public section

open Finset
open Filter (Tendsto atTop eventually_ge_atTop)
open PaperLib.UniformHypergraph

namespace TauCeti.UniformHypergraph

/-! ### 1. De Caen's (1983) lower bound -/

section DeCaenBound

variable {r : ℕ} {V : Type*}

private def weakIndepSets [Fintype V] (H : UniformHypergraph r V)
    [DecidablePred H.IsWeakIndep] (j : ℕ) : Finset (Finset V) :=
  ((univ : Finset V).powersetCard j).filter H.IsWeakIndep

private def weakIndepExt [Fintype V] [DecidableEq V] (H : UniformHypergraph r V)
    [DecidablePred H.IsWeakIndep] (i : ℕ) (A : Finset V) : Finset V :=
  (univ \ A).filter fun z ↦ insert z A ∈ weakIndepSets H i

private def weakIndepPairs [Fintype V] [DecidableEq V] (H : UniformHypergraph r V)
    [DecidablePred H.IsWeakIndep] (i : ℕ) : Finset (Σ _ : Finset V, V × V) :=
  (weakIndepSets H (i - 1)).sigma fun A ↦
    (weakIndepExt H i A ×ˢ weakIndepExt H i A).filter fun p ↦ p.1 ≠ p.2

private def weakIndepExtCand [Fintype V] [DecidableEq V] (H : UniformHypergraph r V)
    [DecidablePred H.IsWeakIndep] (i : ℕ) : Finset (Σ _ : Finset V, V) :=
  (weakIndepSets H i).sigma fun B ↦ univ \ B

private lemma mem_weakIndepSets_iff [Fintype V] (H : UniformHypergraph r V)
    [DecidablePred H.IsWeakIndep] (j : ℕ) (S : Finset V) :
    S ∈ weakIndepSets H j ↔ #S = j ∧ H.IsWeakIndep S := by
  simp [weakIndepSets, mem_filter, mem_powersetCard]

private lemma card_sigma_self_weakIndepSets [Fintype V] (H : UniformHypergraph r V)
    [DecidablePred H.IsWeakIndep] (j : ℕ) :
    j * #(weakIndepSets H j) = #((weakIndepSets H j).sigma fun B ↦ B) := by
  rw [card_sigma]
  calc j * #(weakIndepSets H j) = ∑ _ ∈ weakIndepSets H j, j := by
        rw [sum_const, smul_eq_mul, mul_comm]
    _ = ∑ B ∈ weakIndepSets H j, #B :=
        sum_congr rfl fun B hB ↦ ((mem_weakIndepSets_iff H j B).mp hB).1.symm

private lemma deCaen_card_ext_sigma [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) [DecidablePred H.IsWeakIndep] (i : ℕ) :
    ∑ A ∈ weakIndepSets H (i - 1), #(weakIndepExt H i A) = i * #(weakIndepSets H i) := by
  rw [← card_sigma, card_sigma_self_weakIndepSets H i]
  refine Finset.card_bij (fun p _ ↦ ⟨insert p.2 p.1, p.2⟩) ?_ ?_ ?_
  · intro ⟨A, z⟩ hp
    exact mem_sigma.mpr ⟨(mem_filter.mp (mem_sigma.mp hp).2).2, mem_insert_self z A⟩
  · intro ⟨A₁, z₁⟩ hp₁ ⟨A₂, z₂⟩ hp₂ hEq
    have hz₁ : z₁ ∉ A₁ := (mem_sdiff.mp (mem_filter.mp (mem_sigma.mp hp₁).2).1).2
    have hz₂ : z₂ ∉ A₂ := (mem_sdiff.mp (mem_filter.mp (mem_sigma.mp hp₂).2).1).2
    have hzEq : z₁ = z₂ := by simpa using congrArg Sigma.snd hEq
    have hAEq : insert z₁ A₁ = insert z₂ A₂ := congrArg Sigma.fst hEq
    have hA_eq : A₁ = A₂ := by rw [← erase_insert hz₁, ← erase_insert hz₂, hAEq, hzEq]
    subst hzEq; subst hA_eq; rfl
  · intro ⟨B, y⟩ hB
    rcases mem_sigma.mp hB with ⟨hBC, hyB⟩
    rcases (mem_weakIndepSets_iff H i B).mp hBC with ⟨hBcard, hBind⟩
    have hA_mem : B.erase y ∈ weakIndepSets H (i - 1) :=
      (mem_weakIndepSets_iff H (i - 1) (B.erase y)).mpr
        ⟨by rw [card_erase_of_mem hyB, hBcard], hBind.subset (erase_subset y B)⟩
    refine ⟨⟨B.erase y, y⟩, mem_sigma.mpr ⟨hA_mem, mem_filter.mpr ⟨mem_sdiff.mpr
      ⟨mem_univ y, notMem_erase y B⟩, by rwa [insert_erase hyB]⟩⟩, ?_⟩
    ext <;> simp [insert_erase hyB]

private lemma deCaen_card_pairs_lower [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) [DecidablePred H.IsWeakIndep] (i : ℕ) :
    i ^ 2 * (#(weakIndepSets H i)) ^ 2 ≤
      #(weakIndepSets H (i - 1)) * (#(weakIndepPairs H i) + i * #(weakIndepSets H i)) := by
  have hsum_ext := deCaen_card_ext_sigma H i
  have hP_card : #(weakIndepPairs H i) + i * #(weakIndepSets H i) =
      ∑ A ∈ weakIndepSets H (i - 1), (#(weakIndepExt H i A)) ^ 2 := by
    have h1 : #(weakIndepPairs H i) = ∑ A ∈ weakIndepSets H (i - 1),
        (#(weakIndepExt H i A) * #(weakIndepExt H i A) - #(weakIndepExt H i A)) := by
      rw [weakIndepPairs, card_sigma]
      refine sum_congr rfl fun A _ ↦ ?_
      have hdiag : ((weakIndepExt H i A ×ˢ weakIndepExt H i A).filter fun p ↦
          p.1 = p.2).card = #(weakIndepExt H i A) := by
        refine card_bij (fun p _ ↦ p.1) (fun _ hp ↦ (mem_product.mp (mem_filter.mp hp).1).1)
          (fun _ hp₁ _ hp₂ hEq ↦ Prod.ext hEq
            ((mem_filter.mp hp₁).2.symm.trans (hEq.trans (mem_filter.mp hp₂).2)))
          (fun a ha ↦ ⟨(a, a), mem_filter.mpr ⟨mem_product.mpr ⟨ha, ha⟩, rfl⟩, rfl⟩)
      have hpart := card_filter_add_card_filter_not
        (s := weakIndepExt H i A ×ˢ weakIndepExt H i A) (fun p : V × V ↦ p.1 ≠ p.2)
      simp only [not_not] at hpart
      rw [hdiag, card_product] at hpart; omega
    rw [h1, ← hsum_ext, ← sum_add_distrib]
    exact sum_congr rfl fun A _ ↦ by rw [sq, Nat.sub_add_cancel (Nat.le_mul_self _)]
  rw [hP_card]
  have hcs : (∑ A ∈ weakIndepSets H (i - 1), #(weakIndepExt H i A)) ^ 2 ≤
      #(weakIndepSets H (i - 1)) *
        ∑ A ∈ weakIndepSets H (i - 1), (#(weakIndepExt H i A)) ^ 2 := by
    exact_mod_cast sq_sum_le_card_mul_sum_sq
      (s := weakIndepSets H (i - 1)) (f := fun A ↦ (#(weakIndepExt H i A) : ℝ))
  calc i ^ 2 * (#(weakIndepSets H i)) ^ 2 = (i * #(weakIndepSets H i)) ^ 2 := by ring
    _ = (∑ A ∈ weakIndepSets H (i - 1), #(weakIndepExt H i A)) ^ 2 := by rw [hsum_ext]
    _ ≤ #(weakIndepSets H (i - 1)) *
          ∑ A ∈ weakIndepSets H (i - 1), (#(weakIndepExt H i A)) ^ 2 := hcs

private lemma deCaen_card_Q [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) [DecidablePred H.IsWeakIndep] (i : ℕ) :
    #(weakIndepExtCand H i) = (Fintype.card V - i) * #(weakIndepSets H i) ∧
      #((weakIndepExtCand H i).filter fun q ↦ insert q.2 q.1 ∈ weakIndepSets H (i + 1)) =
        (i + 1) * #(weakIndepSets H (i + 1)) := by
  refine ⟨?_, ?_⟩
  · rw [weakIndepExtCand, card_sigma]
    calc ∑ B ∈ weakIndepSets H i, #(univ \ B)
        = ∑ _ ∈ weakIndepSets H i, (Fintype.card V - i) := sum_congr rfl fun B hB ↦ by
          rw [card_sdiff_of_subset (subset_univ B), card_univ,
            ((mem_weakIndepSets_iff H i B).mp hB).1]
      _ = (Fintype.card V - i) * #(weakIndepSets H i) := by
          rw [sum_const, smul_eq_mul, mul_comm]
  · rw [card_sigma_self_weakIndepSets H (i + 1)]
    refine Finset.card_bij (fun q _ ↦ ⟨insert q.2 q.1, q.2⟩)
      (fun ⟨B, x⟩ hq ↦ mem_sigma.mpr ⟨(mem_filter.mp hq).2, mem_insert_self x B⟩) ?_ ?_
    · intro ⟨B₁, x₁⟩ hq₁ ⟨B₂, x₂⟩ hq₂ hEq
      have hx₁ : x₁ ∉ B₁ := (mem_sdiff.mp (mem_sigma.mp (mem_filter.mp hq₁).1).2).2
      have hx₂ : x₂ ∉ B₂ := (mem_sdiff.mp (mem_sigma.mp (mem_filter.mp hq₂).1).2).2
      have hxEq : x₁ = x₂ := by simpa using congrArg Sigma.snd hEq
      have hBEq : insert x₁ B₁ = insert x₂ B₂ := congrArg Sigma.fst hEq
      have hB_eq : B₁ = B₂ := by rw [← erase_insert hx₁, ← erase_insert hx₂, hBEq, hxEq]
      subst hxEq; subst hB_eq; rfl
    · intro ⟨D, x⟩ hD
      rcases mem_sigma.mp hD with ⟨hDC, hxD⟩
      rcases (mem_weakIndepSets_iff H (i + 1) D).mp hDC with ⟨hDcard, hDind⟩
      have hB_mem : D.erase x ∈ weakIndepSets H i :=
        (mem_weakIndepSets_iff H i (D.erase x)).mpr
          ⟨by rw [card_erase_of_mem hxD, hDcard, Nat.add_sub_cancel],
            hDind.subset (erase_subset x D)⟩
      refine ⟨⟨D.erase x, x⟩, mem_filter.mpr ⟨mem_sigma.mpr ⟨hB_mem, mem_sdiff.mpr
        ⟨mem_univ x, notMem_erase x D⟩⟩, by rwa [insert_erase hxD]⟩, ?_⟩
      ext <;> simp [insert_erase hxD]

private lemma deCaen_card_pairs_eq_sum_fibers [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) [DecidablePred H.IsWeakIndep] (i : ℕ) :
    #(weakIndepPairs H i) =
      ∑ q ∈ weakIndepExtCand H i,
        #(q.1.filter fun y ↦ insert q.2 (q.1.erase y) ∈ weakIndepSets H i) := by
  rw [← card_sigma, weakIndepPairs]
  refine Finset.card_bij (fun p _ ↦ ⟨⟨insert p.2.1 p.1, p.2.2⟩, p.2.1⟩) ?_ ?_ ?_
  · intro ⟨A, y, x⟩ hp
    rcases mem_sigma.mp hp with ⟨_, hprod⟩
    rcases mem_filter.mp hprod with ⟨hxy, hyx_ne⟩
    rcases mem_product.mp hxy with ⟨hy, hx⟩
    have hy_not : y ∉ A := (mem_sdiff.mp (mem_filter.mp hy).1).2
    have hx_not : x ∉ A := (mem_sdiff.mp (mem_filter.mp hx).1).2
    have hx_notB : x ∉ insert y A := by simp [hx_not, hyx_ne.symm]
    refine mem_sigma.mpr ⟨mem_sigma.mpr ⟨(mem_filter.mp hy).2,
      mem_sdiff.mpr ⟨mem_univ x, hx_notB⟩⟩, mem_filter.mpr ⟨mem_insert_self y A, ?_⟩⟩
    dsimp only; rw [erase_insert hy_not]; exact (mem_filter.mp hx).2
  · intro ⟨A₁, y₁, x₁⟩ hp₁ ⟨A₂, y₂, x₂⟩ hp₂ hEq
    have hy₁ : y₁ ∉ A₁ := (mem_sdiff.mp
      (mem_filter.mp (mem_product.mp (mem_filter.mp (mem_sigma.mp hp₁).2).1).1).1).2
    have hy₂ : y₂ ∉ A₂ := (mem_sdiff.mp
      (mem_filter.mp (mem_product.mp (mem_filter.mp (mem_sigma.mp hp₂).2).1).1).1).2
    have hyEq : y₁ = y₂ := by simpa using congrArg Sigma.snd hEq
    have hB_eq : insert y₁ A₁ = insert y₂ A₂ := congrArg (fun z ↦ z.1.1) hEq
    have hxEq : x₁ = x₂ := congrArg (fun z ↦ z.1.2) hEq
    have hA_eq : A₁ = A₂ := by rw [← erase_insert hy₁, ← erase_insert hy₂, hB_eq, hyEq]
    subst hyEq; subst hxEq; subst hA_eq; rfl
  · intro ⟨⟨B, x⟩, y⟩ h
    rcases mem_sigma.mp h with ⟨hq, hyf⟩
    rcases mem_sigma.mp hq with ⟨hBC, hxB⟩
    rcases mem_filter.mp hyf with ⟨hyB, hCins⟩
    have hx_notB : x ∉ B := (mem_sdiff.mp hxB).2
    have hxy_ne : y ≠ x := fun hEq ↦ hx_notB (hEq ▸ hyB)
    rcases (mem_weakIndepSets_iff H i B).mp hBC with ⟨hBcard, hBind⟩
    have hA_mem : B.erase y ∈ weakIndepSets H (i - 1) :=
      (mem_weakIndepSets_iff H (i - 1) (B.erase y)).mpr
        ⟨by rw [card_erase_of_mem hyB, hBcard], hBind.subset (erase_subset y B)⟩
    have hy_ext : y ∈ weakIndepExt H i (B.erase y) := mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨mem_univ y, notMem_erase y B⟩, by rwa [insert_erase hyB]⟩
    have hx_ext : x ∈ weakIndepExt H i (B.erase y) := mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨mem_univ x, fun hx ↦ hx_notB (erase_subset y B hx)⟩, hCins⟩
    refine ⟨⟨B.erase y, y, x⟩, mem_sigma.mpr ⟨hA_mem, mem_filter.mpr
      ⟨mem_product.mpr ⟨hy_ext, hx_ext⟩, hxy_ne⟩⟩, ?_⟩
    ext <;> simp [insert_erase hyB]

private lemma deCaen_fiber_le_sub_one [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) [DecidablePred H.IsWeakIndep] (i : ℕ) {B : Finset V} {x : V}
    (hBC : B ∈ weakIndepSets H i) (hxB : x ∉ B)
    (hnot : insert x B ∉ weakIndepSets H (i + 1)) :
    #(B.filter fun y ↦ insert x (B.erase y) ∈ weakIndepSets H i) ≤ r - 1 := by
  rcases (mem_weakIndepSets_iff H i B).mp hBC with ⟨hBcard, hBind⟩
  rw [isWeakIndep_iff] at hBind
  have hnot_ind : ¬ H.IsWeakIndep (insert x B) := fun hind ↦ hnot
    ((mem_weakIndepSets_iff H (i + 1) (insert x B)).mpr
      ⟨by rw [card_insert_of_notMem hxB, hBcard], hind⟩)
  rw [isWeakIndep_iff] at hnot_ind
  push Not at hnot_ind
  rcases hnot_ind with ⟨e, heH, hesub⟩
  have hx_e : x ∈ e := by
    by_contra hx_ne
    exact hBind e heH fun v hv ↦ by
      rcases mem_insert.mp (hesub hv) with rfl | hvB
      · exact (hx_ne hv).elim
      · exact hvB
  have hsub_erase : (B.filter fun y ↦ insert x (B.erase y) ∈ weakIndepSets H i) ⊆ e.erase x :=
    fun y hy ↦ by
      rcases mem_filter.mp hy with ⟨hyB, hCins⟩
      have hy_ind := isWeakIndep_iff.mp ((mem_weakIndepSets_iff H i _).mp hCins).2
      have hye : y ∈ e := by
        by_contra hy_ne
        exact hy_ind e heH fun v hv ↦ by
          rcases mem_insert.mp (hesub hv) with hvx | hvB
          · rw [hvx]; exact mem_insert_self x _
          · exact mem_insert_of_mem (mem_erase.mpr ⟨fun hvy ↦ hy_ne (hvy ▸ hv), hvB⟩)
      exact mem_erase.mpr ⟨fun hEq ↦ hxB (hEq ▸ hyB), hye⟩
  exact (card_le_card hsub_erase).trans_eq (by rw [card_erase_of_mem hx_e, H.edge_card e heH])

private lemma deCaen_clique_step [Fintype V]
    (H : UniformHypergraph r V) [DecidablePred H.IsWeakIndep] (hr : 1 ≤ r)
    {i : ℕ} (hri : r ≤ i) :
    i ^ 2 * (#(weakIndepSets H i)) ^ 2 ≤
      #(weakIndepSets H (i - 1)) * ((i - r + 1) * (i + 1) * #(weakIndepSets H (i + 1)) +
        (i + (r - 1) * (Fintype.card V - i)) * #(weakIndepSets H i)) := by
  classical
  let Q₁ := (weakIndepExtCand H i).filter fun q ↦ insert q.2 q.1 ∈ weakIndepSets H (i + 1)
  let Q₂ := (weakIndepExtCand H i).filter fun q ↦ insert q.2 q.1 ∉ weakIndepSets H (i + 1)
  let fibers : (Σ _ : Finset V, V) → Finset V :=
    fun q ↦ q.1.filter fun y ↦ insert q.2 (q.1.erase y) ∈ weakIndepSets H i
  have hP_lo := deCaen_card_pairs_lower H i
  obtain ⟨hQ_card, hQ₁_card⟩ := deCaen_card_Q H i
  have hP_eq_fibers := deCaen_card_pairs_eq_sum_fibers H i
  have hQ_split : #Q₁ + #Q₂ = #(weakIndepExtCand H i) := by
    simpa [Q₁, Q₂] using card_filter_add_card_filter_not (s := weakIndepExtCand H i)
      (fun q : Σ _ : Finset V, V ↦ insert q.2 q.1 ∈ weakIndepSets H (i + 1))
  have hfib₁ : ∀ q ∈ Q₁, #(fibers q) ≤ i := fun ⟨B, x⟩ hq ↦
    (card_filter_le _ _).trans_eq
      ((mem_weakIndepSets_iff H i B).mp (mem_sigma.mp (mem_filter.mp hq).1).1).1
  have hfib₂ : ∀ q ∈ Q₂, #(fibers q) ≤ r - 1 := fun ⟨B, x⟩ hq ↦ by
    rcases mem_sigma.mp (mem_filter.mp hq).1 with ⟨hBC, hxB⟩
    exact deCaen_fiber_le_sub_one H i hBC (mem_sdiff.mp hxB).2 (mem_filter.mp hq).2
  have hdisj : Disjoint Q₁ Q₂ := disjoint_filter.mpr fun _ _ h₁ h₂ ↦ h₂ h₁
  have hunion : Q₁ ∪ Q₂ = weakIndepExtCand H i := by
    ext q; simp only [Q₁, Q₂, mem_union, mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hq ↦
      if h : insert q.2 q.1 ∈ weakIndepSets H (i + 1) then Or.inl ⟨hq, h⟩ else Or.inr ⟨hq, h⟩⟩
  have hP_sum : #(weakIndepPairs H i) ≤ i * #Q₁ + (r - 1) * #Q₂ := by
    calc #(weakIndepPairs H i) = ∑ q ∈ Q₁ ∪ Q₂, #(fibers q) := by rw [hP_eq_fibers, hunion]
      _ = ∑ q ∈ Q₁, #(fibers q) + ∑ q ∈ Q₂, #(fibers q) := sum_union hdisj
      _ ≤ ∑ _ ∈ Q₁, i + ∑ _ ∈ Q₂, (r - 1) :=
          add_le_add (sum_le_sum hfib₁) (sum_le_sum hfib₂)
      _ = i * #Q₁ + (r - 1) * #Q₂ := by simp [sum_const, smul_eq_mul, mul_comm]
  have hP_hi : #(weakIndepPairs H i) ≤
      (i - r + 1) * (i + 1) * #(weakIndepSets H (i + 1)) +
        (r - 1) * (Fintype.card V - i) * #(weakIndepSets H i) := by
    zify [hr, show r ≤ i by omega, show #Q₁ ≤ #(weakIndepExtCand H i) by omega] at hP_sum ⊢
    have hqsplitz : (#Q₁ : ℤ) + (#Q₂ : ℤ) = (#(weakIndepExtCand H i) : ℤ) := by
      exact_mod_cast hQ_split
    have hq1z : (#Q₁ : ℤ) = ((i : ℤ) + 1) * (#(weakIndepSets H (i + 1)) : ℤ) := by
      exact_mod_cast hQ₁_card
    have hqz : (#(weakIndepExtCand H i) : ℤ) =
        ((Fintype.card V - i : ℕ) : ℤ) * (#(weakIndepSets H i) : ℤ) := by
      exact_mod_cast hQ_card
    have hq2z : (#Q₂ : ℤ) =
        ((Fintype.card V - i : ℕ) : ℤ) * (#(weakIndepSets H i) : ℤ) -
          ((i : ℤ) + 1) * (#(weakIndepSets H (i + 1)) : ℤ) := by linarith
    rw [hq1z, hq2z] at hP_sum; nlinarith
  refine hP_lo.trans (Nat.mul_le_mul_left (#(weakIndepSets H (i - 1))) ?_)
  calc #(weakIndepPairs H i) + i * #(weakIndepSets H i)
      ≤ ((i - r + 1) * (i + 1) * #(weakIndepSets H (i + 1)) +
          (r - 1) * (Fintype.card V - i) * #(weakIndepSets H i)) +
          i * #(weakIndepSets H i) := Nat.add_le_add_right hP_hi _
    _ = (i - r + 1) * (i + 1) * #(weakIndepSets H (i + 1)) +
          (i + (r - 1) * (Fintype.card V - i)) * #(weakIndepSets H i) := by ring

private lemma deCaen_real_step {n r i : ℕ} {m : ℕ → ℕ}
    (hr : 1 ≤ r) (hri : r ≤ i) (hin : i ≤ n)
    (hmi : 0 < m i) (hmipred : 0 < m (i - 1))
    (hclique : i ^ 2 * (m i) ^ 2 ≤
      m (i - 1) * ((i - r + 1) * (i + 1) * m (i + 1) + (i + (r - 1) * (n - i)) * m i)) :
    let y : ℕ → ℝ := fun j ↦
      ((j : ℝ) * (m j : ℝ)) / (((j - 1).choose (r - 1) : ℝ) * (m (j - 1) : ℝ))
    y i - ((n : ℝ) + 1 - (i : ℝ)) / ((i - 1).choose (r - 1) : ℝ) ≤
      y (i + 1) - ((n : ℝ) + 1 - ((i : ℝ) + 1)) / (i.choose (r - 1) : ℝ) := by
  intro y
  have hmi_r : (0 : ℝ) < (m i : ℝ) := by exact_mod_cast hmi
  have hmipred_r : (0 : ℝ) < (m (i - 1) : ℝ) := by exact_mod_cast hmipred
  have hch_pred : (0 : ℝ) < ((i - 1).choose (r - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : r - 1 ≤ i - 1)
  have hch_i : (0 : ℝ) < (i.choose (r - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : r - 1 ≤ i)
  have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (hr.trans hri)
  have hbinom : ((i - 1).choose (r - 1) : ℝ) * (i : ℝ) =
      (i.choose (r - 1) : ℝ) * ((i : ℝ) - (r : ℝ) + 1) := by
    have h := Nat.choose_mul_succ_eq (i - 1) (r - 1)
    rw [show i - 1 + 1 = i by omega, show i - (r - 1) = i - r + 1 by omega] at h
    zify [show r ≤ i by omega] at h; exact_mod_cast h
  have hch_rw : ((i - 1).choose (r - 1) : ℝ) =
      (i.choose (r - 1) : ℝ) * ((i : ℝ) - (r : ℝ) + 1) / (i : ℝ) := by
    rw [eq_div_iff hi_pos.ne']; exact hbinom
  have hclique_r : (i : ℝ) ^ 2 * (m i : ℝ) ^ 2 ≤ (m (i - 1) : ℝ) *
      (((i : ℝ) - (r : ℝ) + 1) * ((i : ℝ) + 1) * (m (i + 1) : ℝ) +
        ((i : ℝ) + ((r : ℝ) - 1) * ((n : ℝ) - (i : ℝ))) * (m i : ℝ)) := by
    zify [hri, hr, hin] at hclique; exact_mod_cast hclique
  have hri1_pos : (0 : ℝ) < (i : ℝ) - (r : ℝ) + 1 := by
    have : (r : ℝ) ≤ i := by exact_mod_cast hri
    linarith
  have hdiv_pos : (0 : ℝ) < (m (i - 1) : ℝ) * (m i : ℝ) *
      ((i : ℝ) - (r : ℝ) + 1) * (i.choose (r - 1) : ℝ) := by positivity
  have hL : y i = ((i : ℝ) ^ 2 * (m i : ℝ) ^ 2) /
      ((m (i - 1) : ℝ) * (m i : ℝ) * ((i : ℝ) - (r : ℝ) + 1) * (i.choose (r - 1) : ℝ)) := by
    dsimp only [y]; rw [hch_rw]; field_simp
  have hR : y (i + 1) + ((i : ℝ) + ((r : ℝ) - 1) * ((n : ℝ) - (i : ℝ))) /
        ((i : ℝ) * ((i - 1).choose (r - 1) : ℝ)) =
      ((m (i - 1) : ℝ) * (((i : ℝ) - (r : ℝ) + 1) * ((i : ℝ) + 1) * (m (i + 1) : ℝ) +
        ((i : ℝ) + ((r : ℝ) - 1) * ((n : ℝ) - (i : ℝ))) * (m i : ℝ))) /
        ((m (i - 1) : ℝ) * (m i : ℝ) * ((i : ℝ) - (r : ℝ) + 1) * (i.choose (r - 1) : ℝ)) := by
    dsimp only [y]; rw [Nat.add_sub_cancel, hch_rw]; push_cast; field_simp
  have hy_diff : y i ≤ y (i + 1) + ((i : ℝ) + ((r : ℝ) - 1) * ((n : ℝ) - (i : ℝ))) /
        ((i : ℝ) * ((i - 1).choose (r - 1) : ℝ)) := by
    rw [hL, hR]; exact div_le_div_of_nonneg_right hclique_r hdiv_pos.le
  have htel : ((i : ℝ) + ((r : ℝ) - 1) * ((n : ℝ) - (i : ℝ))) /
        ((i : ℝ) * ((i - 1).choose (r - 1) : ℝ)) =
      ((n : ℝ) + 1 - (i : ℝ)) / ((i - 1).choose (r - 1) : ℝ) -
        ((n : ℝ) + 1 - ((i : ℝ) + 1)) / (i.choose (r - 1) : ℝ) := by
    rw [hch_rw]; field_simp; ring
  linarith

private lemma deCaen_weakIndep_counts [Fintype V]
    {H : UniformHypergraph r V} [DecidablePred H.IsWeakIndep] {k : ℕ}
    (hH : IsTuranSystem H k) (hr : 1 ≤ r) :
    #(weakIndepSets H (r - 1)) = (Fintype.card V).choose (r - 1) ∧
      #(weakIndepSets H r) + #H.edges = (Fintype.card V).choose r ∧
      #(weakIndepSets H k) = 0 := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · have hfilt : weakIndepSets H (r - 1) = (univ : Finset V).powersetCard (r - 1) := by
      rw [weakIndepSets, filter_eq_self]
      intro S hS
      refine isWeakIndep_iff.mpr fun e he heS ↦ ?_
      have hcard := H.edge_card e he
      have hsub := card_le_card heS
      rw [(mem_powersetCard.mp hS).2] at hsub; omega
    rw [hfilt, card_powersetCard, card_univ]
  · have hpart : #(weakIndepSets H r) +
        #(((univ : Finset V).powersetCard r).filter fun S ↦ ¬ H.IsWeakIndep S) =
        (Fintype.card V).choose r := by
      rw [weakIndepSets, card_filter_add_card_filter_not, card_powersetCard, card_univ]
    have hcomp : ((univ : Finset V).powersetCard r).filter (fun S ↦ ¬ H.IsWeakIndep S) =
        H.edges := by
      ext e
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and, isWeakIndep_iff,
        not_forall, not_not]
      exact ⟨fun ⟨hecard, f, hf, hfe⟩ ↦
        (eq_of_subset_of_card_le hfe (by rw [hecard, H.edge_card f hf])) ▸ hf,
        fun he ↦ ⟨H.edge_card e he, e, he, Subset.rfl⟩⟩
    rwa [hcomp] at hpart
  · rw [card_eq_zero]
    ext S; simp only [notMem_empty, iff_false]
    intro hS
    rcases (mem_weakIndepSets_iff H k S).mp hS with ⟨hSk, hSind⟩
    rcases (isTuranSystem_iff.mp hH) S hSk with ⟨e, he, heS⟩
    exact isWeakIndep_iff.mp hSind e he heS

/-- **De Caen's (1983) lower bound** on hyperedges of any Turán `(k, r)`-system `H` on finite `V`
with `1 ≤ r ≤ k ≤ |V|`:
`(|V| + 1 - k) * |V|.choose r ≤ (|V| + 1 - r) * (k - 1).choose (r - 1) * #H.edges`. -/
theorem deCaen_card_edges_lower_bound [Fintype V]
    {H : UniformHypergraph r V} {k : ℕ} (hH : IsTuranSystem H k)
    (hr : 1 ≤ r) (hrk : r ≤ k) (hkn : k ≤ Fintype.card V) :
    (Fintype.card V + 1 - k) * (Fintype.card V).choose r ≤
      (Fintype.card V + 1 - r) * (k - 1).choose (r - 1) * #H.edges := by
  classical
  set n := Fintype.card V
  let m : ℕ → ℕ := fun j ↦ #(weakIndepSets H j)
  obtain ⟨hm_pred, hm_r, hm_k⟩ : m (r - 1) = n.choose (r - 1) ∧
      m r + #H.edges = n.choose r ∧ m k = 0 := deCaen_weakIndep_counts hH hr
  have hid_nr : r * n.choose r = (n + 1 - r) * n.choose (r - 1) := by
    have hmul := Nat.choose_succ_right_eq n (r - 1)
    rw [show r - 1 + 1 = r by omega] at hmul
    rw [mul_comm r _, hmul, mul_comm (n.choose (r - 1)) _, show n - (r - 1) = n + 1 - r by omega]
  by_cases hmr0 : m r = 0
  · have hEeq : #H.edges = n.choose r := by omega
    rw [hEeq]
    exact Nat.mul_le_mul_right _ ((by omega : n + 1 - k ≤ n + 1 - r).trans
      (Nat.le_mul_of_pos_right _ (Nat.choose_pos (by omega))))
  · have hex : ∃ t, r ≤ t ∧ m t = 0 := ⟨k, hrk, hm_k⟩
    let t₀ := Nat.find hex
    have ht₀ := Nat.find_spec hex
    have ht₀_le : t₀ ≤ k := Nat.find_min' hex ⟨hrk, hm_k⟩
    have hr_lt_t₀ : r < t₀ := lt_of_le_of_ne ht₀.1 fun hEq ↦ hmr0 (hEq.symm ▸ ht₀.2)
    let s := t₀ - 1
    have hms1 : m (s + 1) = 0 := by rw [show s + 1 = t₀ by omega]; exact ht₀.2
    have hmi_pos : ∀ i, r - 1 ≤ i → i ≤ s → 0 < m i := fun i hri his ↦ by
      by_cases hir : i = r - 1
      · subst hir; rw [hm_pred]; exact Nat.choose_pos (by omega)
      · exact Nat.pos_of_ne_zero fun h0 ↦ Nat.find_min hex (by omega) ⟨by omega, h0⟩
    let y : ℕ → ℝ := fun j ↦
      ((j : ℝ) * (m j : ℝ)) / (((j - 1).choose (r - 1) : ℝ) * (m (j - 1) : ℝ))
    have hchain : ∀ t, r ≤ t → t ≤ s + 1 →
        y r - ((n : ℝ) + 1 - (r : ℝ)) / ((r - 1).choose (r - 1) : ℝ) ≤
          y t - ((n : ℝ) + 1 - (t : ℝ)) / ((t - 1).choose (r - 1) : ℝ) := by
      intro t hrt hts
      induction t with
      | zero => omega
      | succ u ih =>
        by_cases hru : u < r
        · rw [show u + 1 = r by omega]
        · have hstep := deCaen_real_step hr (by omega : r ≤ u) (by omega : u ≤ n)
            (hmi_pos u (by omega) (by omega)) (hmi_pos (u - 1) (by omega) (by omega))
            (deCaen_clique_step H hr (by omega : r ≤ u))
          dsimp only at hstep; rw [Nat.add_sub_cancel] at hstep
          have hstep' : y u - ((n : ℝ) + 1 - (u : ℝ)) / ((u - 1).choose (r - 1) : ℝ) ≤
              y (u + 1) - ((n : ℝ) + 1 - ((u + 1 : ℕ) : ℝ)) / (u.choose (r - 1) : ℝ) := by
            push_cast; exact hstep
          exact (ih (by omega) (by omega)).trans (by simpa [Nat.add_sub_cancel] using hstep')
    have hfinal := hchain (s + 1) (by omega) le_rfl
    have hys1 : y (s + 1) = 0 := by simp [y, hms1]
    have hyr : y r = (r : ℝ) * (m r : ℝ) / (n.choose (r - 1) : ℝ) := by
      dsimp only [y]; rw [hm_pred, Nat.choose_self, Nat.cast_one, one_mul]
    rw [hys1, hyr, Nat.choose_self, Nat.cast_one, div_one, Nat.add_sub_cancel] at hfinal
    push_cast at hfinal
    have hch_s : (s.choose (r - 1) : ℝ) ≤ ((k - 1).choose (r - 1) : ℝ) :=
      Nat.cast_le.mpr (Nat.choose_le_choose (r - 1) (by omega : s ≤ k - 1))
    have hch_s_pos : (0 : ℝ) < (s.choose (r - 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega : r - 1 ≤ s))
    have hch_k_pos : (0 : ℝ) < ((k - 1).choose (r - 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega : r - 1 ≤ k - 1))
    have hnum_le : ((n : ℝ) + 1 - (k : ℝ)) ≤ ((n : ℝ) + 1 - ((s : ℝ) + 1)) := by
      have : (s : ℝ) + 1 ≤ k := by exact_mod_cast (by omega : s + 1 ≤ k)
      linarith
    have hnum_s_nonneg : (0 : ℝ) ≤ (n : ℝ) + 1 - ((s : ℝ) + 1) := by
      have : (s : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : s + 1 ≤ n)
      linarith
    have hfrac_le := div_le_div₀ hnum_s_nonneg hnum_le hch_s_pos hch_s
    have hnr_pos : (0 : ℝ) < (n.choose (r - 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega : r - 1 ≤ n))
    have hid_nr_r : (r : ℝ) * (n.choose r : ℝ) =
        ((n : ℝ) + 1 - (r : ℝ)) * (n.choose (r - 1) : ℝ) := by
      zify [show r ≤ n + 1 by omega] at hid_nr; exact_mod_cast hid_nr
    have hmr_r : (r : ℝ) * (m r : ℝ) + (r : ℝ) * (#H.edges : ℝ) =
        ((n : ℝ) + 1 - (r : ℝ)) * (n.choose (r - 1) : ℝ) := by
      have hm_r'' : (r : ℝ) * (m r : ℝ) + (r : ℝ) * (#H.edges : ℝ) =
          (r : ℝ) * (n.choose r : ℝ) := by
        exact_mod_cast (show r * m r + r * #H.edges = r * n.choose r by rw [← hm_r]; ring)
      linarith
    have hkey : ((n : ℝ) + 1 - (k : ℝ)) / ((k - 1).choose (r - 1) : ℝ) ≤
        (r : ℝ) * (#H.edges : ℝ) / (n.choose (r - 1) : ℝ) := by
      have h1 : (r : ℝ) * (m r : ℝ) / (n.choose (r - 1) : ℝ) - ((n : ℝ) + 1 - (r : ℝ)) =
          -((r : ℝ) * (#H.edges : ℝ) / (n.choose (r - 1) : ℝ)) := by field_simp; linarith
      linarith
    rw [div_le_div_iff₀ hch_k_pos hnr_pos] at hkey
    have hnr_ge : (0 : ℝ) ≤ (n : ℝ) + 1 - (r : ℝ) := by
      have : (r : ℝ) ≤ n := by exact_mod_cast hrk.trans hkn
      linarith
    have hfin_r : ((n : ℝ) + 1 - (k : ℝ)) * ((n : ℝ) + 1 - (r : ℝ)) * (n.choose (r - 1) : ℝ) ≤
        ((n : ℝ) + 1 - (r : ℝ)) * ((k - 1).choose (r - 1) : ℝ) * (r : ℝ) * (#H.edges : ℝ) := by
      nlinarith
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
    have hreal : ((n : ℝ) + 1 - (k : ℝ)) * (n.choose r : ℝ) ≤
        ((n : ℝ) + 1 - (r : ℝ)) * ((k - 1).choose (r - 1) : ℝ) * (#H.edges : ℝ) := by nlinarith
    have hcast_lhs : (((n + 1 - k) * n.choose r : ℕ) : ℝ) =
        ((n : ℝ) + 1 - (k : ℝ)) * (n.choose r : ℝ) := by push_cast [show k ≤ n + 1 by omega]; ring
    have hcast_rhs : (((n + 1 - r) * (k - 1).choose (r - 1) * #H.edges : ℕ) : ℝ) =
        ((n : ℝ) + 1 - (r : ℝ)) * ((k - 1).choose (r - 1) : ℝ) * (#H.edges : ℝ) := by
      push_cast [show r ≤ n + 1 by omega]; ring
    exact_mod_cast hcast_lhs ▸ hcast_rhs ▸ hreal

/-- **De Caen's (1983) lower bound** on `turanSystemNumber k r n` for `1 ≤ r ≤ k ≤ n`:
`(n + 1 - k) * n.choose r ≤ (n + 1 - r) * (k - 1).choose (r - 1) * turanSystemNumber k r n`. -/
theorem deCaen_turanSystemNumber_lower_bound {k r n : ℕ}
    (hr : 1 ≤ r) (hrk : r ≤ k) (hkn : k ≤ n) :
    (n + 1 - k) * n.choose r ≤
      (n + 1 - r) * (k - 1).choose (r - 1) * turanSystemNumber k r n := by
  rcases exists_isTuranSystem_card_edges_eq_turanSystemNumber (k := k) (r := r) (n := n)
    (Or.inl hrk) with ⟨H, hH, hHcard⟩
  simpa [hHcard] using deCaen_card_edges_lower_bound hH hr hrk (by simpa using hkn)

/-- **De Caen's (1983) lower bound** on `turanSystemDensity k r`:
`1 / (k - 1).choose (r - 1) ≤ turanSystemDensity k r` for `1 ≤ r ≤ k`. -/
theorem deCaen_turanSystemDensity_lower_bound {k r : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k) :
    1 / ((k - 1).choose (r - 1) : ℝ) ≤ turanSystemDensity k r := by
  have hch_pos : (0 : ℝ) < ((k - 1).choose (r - 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega : r - 1 ≤ k - 1))
  have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1 - (k : ℝ)) /
      (((n : ℝ) + 1 - (r : ℝ)) * ((k - 1).choose (r - 1) : ℝ))) atTop
      (nhds (1 / ((k - 1).choose (r - 1) : ℝ))) := by
    have hratio : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1 - (k : ℝ)) / ((n : ℝ) + 1 - (r : ℝ))) atTop
        (nhds 1) := by
      have hsub : ∀ᶠ n : ℕ in atTop,
          ((n : ℝ) + 1 - (k : ℝ)) / ((n : ℝ) + 1 - (r : ℝ)) =
            1 - ((k : ℝ) - (r : ℝ)) / ((n : ℝ) + 1 - (r : ℝ)) := by
        filter_upwards [eventually_ge_atTop k] with n hn
        have hpos : (n : ℝ) + 1 - (r : ℝ) ≠ 0 := by
          have : (r : ℝ) ≤ n := by exact_mod_cast hrk.trans hn
          linarith
        field_simp; ring
      have hdiv : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1 - (r : ℝ)) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨Nat.ceil b + r, fun n hn ↦ by
          have h1 : (b : ℝ) ≤ ((Nat.ceil b : ℕ) : ℝ) := Nat.le_ceil b
          have h2 : ((Nat.ceil b + r : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          push_cast at h2; linarith⟩
      have h0 := (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (k : ℝ) - (r : ℝ))).div_atTop hdiv)
      rw [sub_zero] at h0; exact h0.congr' (hsub.mono fun _ h ↦ h.symm)
    simpa [div_mul_eq_div_div, one_div] using hratio.div_const ((k - 1).choose (r - 1) : ℝ)
  refine le_of_tendsto_of_tendsto hlim (tendsto_turanSystemNumber_div_choose k r) ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  have hc_pos : (0 : ℝ) < (n.choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (hrk.trans hn))
  have hnr_pos : (0 : ℝ) < (n : ℝ) + 1 - (r : ℝ) := by
    have : (r : ℝ) ≤ n := by exact_mod_cast hrk.trans hn
    linarith
  have hbound : (((n + 1 - k) * n.choose r : ℕ) : ℝ) ≤
      (((n + 1 - r) * (k - 1).choose (r - 1) * turanSystemNumber k r n : ℕ) : ℝ) := by
    exact_mod_cast deCaen_turanSystemNumber_lower_bound hr hrk hn
  push_cast [show k ≤ n + 1 by omega, show r ≤ n + 1 by omega] at hbound
  rw [div_le_div_iff₀ (by positivity) hc_pos]; linarith

/-- **De Caen's (1983) upper bound** on the Turán density of complete hypergraphs:
`singleTuranDensity (complete r (Fin k)) ≤ 1 - 1 / (k - 1).choose (r - 1)` for `1 ≤ r ≤ k`. -/
theorem deCaen_singleTuranDensity_complete_le {k r : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k) :
    singleTuranDensity (complete r (Fin k)) ≤ 1 - 1 / ((k - 1).choose (r - 1) : ℝ) := by
  linarith [turanSystemDensity_add_singleTuranDensity_complete k r,
    deCaen_turanSystemDensity_lower_bound hr hrk]

end DeCaenBound

/-! ### 2. Turán's `(4, 3)` construction, partite upper bounds, and Turán's conjecture -/

section TuranConstructionAndConjecture

/-- **Turán's (1941) `(4, 3)`-covering construction** on `Fin n`: partition `Fin n` into three
residue classes `C_0, C_1, C_2` modulo `3`, and include every triple `e` having at least two
vertices in some class `C_i` and zero vertices in `C_{i + 1}` (equivalently, all monochromatic
triples and all `(2 in C_i, 1 in C_{i - 1})` triples). Its complement is Turán's famous
`K_4^{(3)}`-free `3`-uniform hypergraph. -/
def turanSystemFourThree (n : ℕ) : UniformHypergraph 3 (Fin n) where
  edges := (univ : Finset (Fin n)).powersetCard 3 |>.filter fun e ↦
    ∃ i : ZMod 3, 2 ≤ #(e.filter fun x ↦ (x.val : ZMod 3) = i) ∧
      ∀ x ∈ e, (x.val : ZMod 3) ≠ i + 1
  edge_card _ he := (mem_powersetCard.mp (mem_filter.mp he).1).2

/-- Definitional unfolding of `turanSystemFourThree n`. -/
lemma turanSystemFourThree_def (n : ℕ) :
    turanSystemFourThree n =
      ⟨(univ : Finset (Fin n)).powersetCard 3 |>.filter fun e ↦
          ∃ i : ZMod 3, 2 ≤ #(e.filter fun x ↦ (x.val : ZMod 3) = i) ∧
            ∀ x ∈ e, (x.val : ZMod 3) ≠ i + 1,
        fun _ he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2⟩ := by rfl

/-- Membership characterization for edges of `turanSystemFourThree n`. -/
@[simp, grind =] lemma mem_edges_turanSystemFourThree_iff {n : ℕ} {e : Finset (Fin n)} :
    e ∈ (turanSystemFourThree n).edges ↔
      #e = 3 ∧ ∃ i : ZMod 3, 2 ≤ #(e.filter fun x ↦ (x.val : ZMod 3) = i) ∧
        ∀ x ∈ e, (x.val : ZMod 3) ≠ i + 1 := by
  change e ∈ ((univ : Finset (Fin n)).powersetCard 3 |>.filter _) ↔ _
  simp [mem_filter, mem_powersetCard]

private lemma zmod3_eq_zero_one_or_two (c : ZMod 3) : c = 0 ∨ c = 1 ∨ c = 2 := by
  fin_cases c
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private def modThreeClass (n : ℕ) (i : ZMod 3) : Finset (Fin n) :=
  (univ : Finset (Fin n)).filter fun x ↦ (x.val : ZMod 3) = i

private lemma disjoint_modThreeClass {n : ℕ} {i j : ZMod 3} (hij : i ≠ j) :
    Disjoint (modThreeClass n i) (modThreeClass n j) :=
  disjoint_filter.mpr fun _ _ h₁ h₂ ↦ hij (h₁.symm.trans h₂)

private def turanFourThreePiece (t : ℕ) (i : ZMod 3) : Finset (Finset (Fin (3 * t))) :=
  (modThreeClass (3 * t) i).powersetCard 3 ∪
    ((modThreeClass (3 * t) i).powersetCard 2 ×ˢ modThreeClass (3 * t) (i - 1)).image
      fun p ↦ insert p.2 p.1

private lemma mem_turanFourThreePiece_props {t : ℕ} {i : ZMod 3}
    {e : Finset (Fin (3 * t))} (he : e ∈ turanFourThreePiece t i) :
    #e = 3 ∧ 2 ≤ #(e.filter fun x ↦ (x.val : ZMod 3) = i) ∧
      ∀ x ∈ e, (x.val : ZMod 3) ≠ i + 1 := by
  rw [turanFourThreePiece, mem_union] at he
  rcases he with hmono | htwo
  · rcases mem_powersetCard.mp hmono with ⟨hesub, hecard⟩
    refine ⟨hecard, ?_, fun x hx heq ↦ ?_⟩
    · rw [filter_eq_self.mpr fun x hx ↦ (mem_filter.mp (hesub hx)).2, hecard]; omega
    · rw [(mem_filter.mp (hesub hx)).2] at heq
      exact (by decide : ∀ j : ZMod 3, j ≠ j + 1) i heq
  · rcases mem_image.mp htwo with ⟨⟨p, q⟩, hpq, rfl⟩
    rcases mem_product.mp hpq with ⟨hp, hq⟩
    rcases mem_powersetCard.mp hp with ⟨hpsub, hpcard⟩
    have hq_not : q ∉ p := fun hqp ↦ disjoint_left.mp
      (disjoint_modThreeClass ((by decide : ∀ j : ZMod 3, j ≠ j - 1) i)) (hpsub hqp) hq
    refine ⟨by rw [card_insert_of_notMem hq_not, hpcard], ?_, fun x hx heq ↦ ?_⟩
    · exact hpcard ▸ card_le_card fun x hx ↦
        mem_filter.mpr ⟨mem_insert_of_mem hx, (mem_filter.mp (hpsub hx)).2⟩
    · rcases mem_insert.mp hx with rfl | hxp
      · rw [(mem_filter.mp hq).2] at heq
        exact (by decide : ∀ j : ZMod 3, j - 1 ≠ j + 1) i heq
      · rw [(mem_filter.mp (hpsub hxp)).2] at heq
        exact (by decide : ∀ j : ZMod 3, j ≠ j + 1) i heq

private lemma turanFourThree_part_card_sum {n : ℕ} {S : Finset (Fin n)} (hS : #S = 4) :
    #(S.filter fun x ↦ (x.val : ZMod 3) = 0) +
      #(S.filter fun x ↦ (x.val : ZMod 3) = 1) +
      #(S.filter fun x ↦ (x.val : ZMod 3) = 2) = 4 := by
  let part : ZMod 3 → Finset (Fin n) := fun i ↦ S.filter fun x ↦ (x.val : ZMod 3) = i
  have hunion : S = part 0 ∪ part 1 ∪ part 2 := by
    ext x; simp only [part, mem_union, mem_filter]
    refine ⟨fun hx ↦ ?_, fun h ↦ by rcases h with (h | h) | h <;> exact h.1⟩
    rcases zmod3_eq_zero_one_or_two (x.val : ZMod 3) with h0 | h1 | h2
    · exact Or.inl (Or.inl ⟨hx, h0⟩)
    · exact Or.inl (Or.inr ⟨hx, h1⟩)
    · exact Or.inr ⟨hx, h2⟩
  have hd01 : Disjoint (part 0) (part 1) :=
    disjoint_filter.mpr fun x _ h0 h1 ↦ by rw [h0] at h1; exact absurd h1 (by decide)
  have hd012 : Disjoint (part 0 ∪ part 1) (part 2) :=
    disjoint_union_left.mpr
      ⟨disjoint_filter.mpr fun x _ h0 h2 ↦ by rw [h0] at h2; exact absurd h2 (by decide),
       disjoint_filter.mpr fun x _ h1 h2 ↦ by rw [h1] at h2; exact absurd h2 (by decide)⟩
  change #(part 0) + #(part 1) + #(part 2) = 4
  rw [← hS]
  conv_rhs => rw [hunion, card_union_of_disjoint hd012, card_union_of_disjoint hd01]

/-- For every `n : ℕ`, `turanSystemFourThree n` is a Turán `(4, 3)`-system. -/
theorem isTuranSystem_turanSystemFourThree (n : ℕ) :
    IsTuranSystem (turanSystemFourThree n) 4 := by
  rw [isTuranSystem_iff]
  intro S hS
  let part : ZMod 3 → Finset (Fin n) := fun i ↦ S.filter fun x ↦ (x.val : ZMod 3) = i
  have hsum : #(part 0) + #(part 1) + #(part 2) = 4 := turanFourThree_part_card_sum hS
  have hcase : (∃ i : ZMod 3, 3 ≤ #(part i)) ∨
      (∃ i : ZMod 3, 2 ≤ #(part i) ∧ 1 ≤ #(part (i - 1))) := by
    by_cases h0 : 3 ≤ #(part 0)
    · exact Or.inl ⟨0, h0⟩
    · by_cases h1 : 3 ≤ #(part 1)
      · exact Or.inl ⟨1, h1⟩
      · by_cases h2 : 3 ≤ #(part 2)
        · exact Or.inl ⟨2, h2⟩
        · right
          by_cases h02 : #(part 0) = 2
          · by_cases h21 : 1 ≤ #(part 2)
            · exact ⟨0, by omega, by rw [show (0 - 1 : ZMod 3) = 2 by decide]; exact h21⟩
            · exact ⟨1, by omega, by rw [show (1 - 1 : ZMod 3) = 0 by decide]; omega⟩
          · by_cases h01 : 1 ≤ #(part 0)
            · by_cases h12 : 2 ≤ #(part 1)
              · exact ⟨1, by omega, by rw [show (1 - 1 : ZMod 3) = 0 by decide]; exact h01⟩
              · exact ⟨2, by omega, by rw [show (2 - 1 : ZMod 3) = 1 by decide]; omega⟩
            · exact ⟨2, by omega, by rw [show (2 - 1 : ZMod 3) = 1 by decide]; omega⟩
  rcases hcase with ⟨i, hi⟩ | ⟨i, hi2, hi1⟩
  · rcases Finset.exists_subset_card_eq hi with ⟨e, hesub, hecard⟩
    refine ⟨e, mem_edges_turanSystemFourThree_iff.mpr ⟨hecard, i, ?_, ?_⟩,
      hesub.trans (filter_subset _ S)⟩
    · rw [filter_eq_self.mpr fun x hx ↦ (mem_filter.mp (hesub hx)).2, hecard]; omega
    · intro x hx heq
      rw [(mem_filter.mp (hesub hx)).2] at heq
      exact (by decide : ∀ j : ZMod 3, j ≠ j + 1) i heq
  · rcases Finset.exists_subset_card_eq hi2 with ⟨e₂, he₂sub, he₂card⟩
    rcases Finset.exists_subset_card_eq hi1 with ⟨e₁, he₁sub, he₁card⟩
    have hdisj : Disjoint e₂ e₁ := (disjoint_filter.mpr fun x _ h₁ h₂ ↦ by
      rw [h₁] at h₂; exact (by decide : ∀ j : ZMod 3, j ≠ j - 1) i h₂).mono he₂sub he₁sub
    refine ⟨e₂ ∪ e₁, mem_edges_turanSystemFourThree_iff.mpr
      ⟨by rw [card_union_of_disjoint hdisj, he₂card, he₁card], i, ?_, ?_⟩,
      union_subset (he₂sub.trans (filter_subset _ S)) (he₁sub.trans (filter_subset _ S))⟩
    · exact he₂card ▸ card_le_card fun x hx ↦
        mem_filter.mpr ⟨mem_union_left e₁ hx, (mem_filter.mp (he₂sub hx)).2⟩
    · intro x hx heq
      rcases mem_union.mp hx with hx₂ | hx₁
      · rw [(mem_filter.mp (he₂sub hx₂)).2] at heq
        exact (by decide : ∀ j : ZMod 3, j ≠ j + 1) i heq
      · rw [(mem_filter.mp (he₁sub hx₁)).2] at heq
        exact (by decide : ∀ j : ZMod 3, j - 1 ≠ j + 1) i heq

private lemma card_modThreeClass {t : ℕ} (i : ZMod 3) :
    #(modThreeClass (3 * t) i) = t := by
  have hi_val : i.val < 3 := ZMod.val_lt i
  rw [modThreeClass]
  conv_rhs => rw [← Fintype.card_fin t, ← card_univ]
  refine Finset.card_bij (fun x _ ↦ (⟨x.val / 3, by omega⟩ : Fin t)) (fun _ _ ↦ mem_univ _) ?_ ?_
  · intro x₁ hx₁ x₂ hx₂ hEq
    have hq : x₁.val / 3 = x₂.val / 3 := congrArg Fin.val hEq
    have hmod (x : Fin (3 * t)) (hx : (x.val : ZMod 3) = i) : x.val % 3 = i.val := by
      have : ((x.val % 3 : ℕ) : ZMod 3) = i := by simpa [ZMod.natCast_mod] using hx
      rw [← this, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
    have hm1 := hmod x₁ (mem_filter.mp hx₁).2
    have hm2 := hmod x₂ (mem_filter.mp hx₂).2
    ext; have := Nat.div_add_mod x₁.val 3; have := Nat.div_add_mod x₂.val 3; omega
  · intro q _
    refine ⟨⟨3 * q.val + i.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, by ext; simp; omega⟩
    push_cast
    have h0 : (3 : ZMod 3) = 0 := by decide
    rw [h0, zero_mul, zero_add, ZMod.natCast_zmod_val]

private lemma turanSystemFourThree_edges_eq_biUnion (t : ℕ) :
    (turanSystemFourThree (3 * t)).edges =
      (univ : Finset (ZMod 3)).biUnion (turanFourThreePiece t) := by
  ext e
  rw [mem_edges_turanSystemFourThree_iff, mem_biUnion]
  constructor
  · rintro ⟨hecard, i, hi2, hino⟩
    refine ⟨i, mem_univ i, ?_⟩
    rw [turanFourThreePiece, mem_union]
    let ei := e.filter fun x ↦ (x.val : ZMod 3) = i
    have hei_sub : ei ⊆ modThreeClass (3 * t) i := fun x hx ↦
      mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2⟩
    have hei_ge : 2 ≤ #ei := hi2
    have hei_le : #ei ≤ 3 := (card_filter_le e _).trans_eq hecard
    rcases (by omega : #ei = 3 ∨ #ei = 2) with hei3 | hei2
    · left
      have heq : ei = e := eq_of_subset_of_card_le (filter_subset _ e) (by omega)
      rw [← heq]; exact mem_powersetCard.mpr ⟨hei_sub, hei3⟩
    · right
      have hsdiff_card : #(e \ ei) = 1 := by
        rw [card_sdiff_of_subset (filter_subset _ e), hecard, hei2]
      rcases card_eq_one.mp hsdiff_card with ⟨q, hq⟩
      have hq_mem : q ∈ e \ ei := by rw [hq]; exact mem_singleton_self q
      have hqe : q ∈ e := (mem_sdiff.mp hq_mem).1
      have hqni : (q.val : ZMod 3) ≠ i := fun hqi ↦
        (mem_sdiff.mp hq_mem).2 (mem_filter.mpr ⟨hqe, hqi⟩)
      have hqni1 : (q.val : ZMod 3) ≠ i + 1 := hino q hqe
      have hq_prev : (q.val : ZMod 3) = i - 1 := by
        rcases zmod3_eq_zero_one_or_two (q.val : ZMod 3) with h0 | h1 | h2 <;>
          fin_cases i <;>
          first
          | exact absurd h0 hqni | exact absurd h0 hqni1
          | exact absurd h1 hqni | exact absurd h1 hqni1
          | exact absurd h2 hqni | exact absurd h2 hqni1
          | (rw [h0]; decide) | (rw [h1]; decide) | (rw [h2]; decide)
      have heq_ins : e = insert q ei := by
        rw [← singleton_union, ← hq, sdiff_union_of_subset (filter_subset _ e)]
      exact mem_image.mpr ⟨⟨ei, q⟩, mem_product.mpr ⟨mem_powersetCard.mpr ⟨hei_sub, hei2⟩,
        mem_filter.mpr ⟨mem_univ q, hq_prev⟩⟩, heq_ins.symm⟩
  · rintro ⟨i, -, he_piece⟩
    rcases mem_turanFourThreePiece_props he_piece with ⟨hcard, hge, hno⟩
    exact ⟨hcard, i, hge, hno⟩

private lemma turanSystemFourThree_piece_disjoint (t : ℕ) :
    (↑(univ : Finset (ZMod 3)) : Set (ZMod 3)).PairwiseDisjoint (turanFourThreePiece t) := by
  intro i _ j _ hij
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro e hei hej
  rcases mem_turanFourThreePiece_props hei with ⟨hecard, hi, -⟩
  have hj := (mem_turanFourThreePiece_props hej).2.1
  have hdisj_f : Disjoint (e.filter fun x ↦ (x.val : ZMod 3) = i)
      (e.filter fun x ↦ (x.val : ZMod 3) = j) :=
    disjoint_filter.mpr fun x _ h₁ h₂ ↦ hij (h₁.symm.trans h₂)
  have hsum_le : #(e.filter fun x ↦ (x.val : ZMod 3) = i) +
      #(e.filter fun x ↦ (x.val : ZMod 3) = j) ≤ #e := by
    rw [← card_union_of_disjoint hdisj_f]
    exact card_le_card (union_subset (filter_subset _ e) (filter_subset _ e))
  omega

/-- Exact edge count of `turanSystemFourThree (3 * t)`:
`#(turanSystemFourThree (3 * t)).edges = 3 * t.choose 3 + 3 * t.choose 2 * t`. -/
theorem card_edges_turanSystemFourThree_mul (t : ℕ) :
    #(turanSystemFourThree (3 * t)).edges = 3 * t.choose 3 + 3 * t.choose 2 * t := by
  let monoPiece : ZMod 3 → Finset (Finset (Fin (3 * t))) :=
    fun i ↦ (modThreeClass (3 * t) i).powersetCard 3
  let twoOnePiece : ZMod 3 → Finset (Finset (Fin (3 * t))) := fun i ↦
    ((modThreeClass (3 * t) i).powersetCard 2 ×ˢ modThreeClass (3 * t) (i - 1)).image
      fun p ↦ insert p.2 p.1
  have hdisj_in : ∀ i, Disjoint (monoPiece i) (twoOnePiece i) := fun i ↦ by
    rw [disjoint_left]
    intro e he₁ he₂
    rcases mem_image.mp he₂ with ⟨⟨p, q⟩, hpq, rfl⟩
    exact disjoint_left.mp (disjoint_modThreeClass ((by decide : ∀ j : ZMod 3, j ≠ j - 1) i))
      ((mem_powersetCard.mp he₁).1 (mem_insert_self q p)) (mem_product.mp hpq).2
  have htwo_card : ∀ i : ZMod 3, #(twoOnePiece i) = t.choose 2 * t := fun i ↦ by
    dsimp only [twoOnePiece]
    rw [card_image_of_injOn, card_product, card_powersetCard, card_modThreeClass,
      card_modThreeClass]
    rintro ⟨p₁, q₁⟩ hp₁ ⟨p₂, q₂⟩ hp₂ hEq
    dsimp only at hEq
    have hp₁s : p₁ ∈ (modThreeClass (3 * t) i).powersetCard 2 :=
      (mem_product.mp (mem_coe.mp hp₁)).1
    have hp₂s : p₂ ∈ (modThreeClass (3 * t) i).powersetCard 2 :=
      (mem_product.mp (mem_coe.mp hp₂)).1
    have hq₁s : q₁ ∈ modThreeClass (3 * t) (i - 1) := (mem_product.mp (mem_coe.mp hp₁)).2
    have hnot : ∀ {p}, p ∈ (modThreeClass (3 * t) i).powersetCard 2 → q₁ ∉ p := fun hp h ↦
      disjoint_left.mp (disjoint_modThreeClass ((by decide : ∀ k : ZMod 3, k ≠ k - 1) i))
        ((mem_powersetCard.mp hp).1 h) hq₁s
    have hq₁_eq : q₁ = q₂ := by
      rcases mem_insert.mp (hEq ▸ mem_insert_self q₁ p₁) with rfl | hq₁p₂
      · rfl
      · exact False.elim (hnot hp₂s hq₁p₂)
    subst hq₁_eq
    have hp_eq : p₁ = p₂ := by rw [← erase_insert (hnot hp₁s), ← erase_insert (hnot hp₂s), hEq]
    simp [hp_eq]
  rw [turanSystemFourThree_edges_eq_biUnion t, card_biUnion (turanSystemFourThree_piece_disjoint t)]
  calc ∑ i : ZMod 3, #(turanFourThreePiece t i)
      = ∑ i : ZMod 3, (#(monoPiece i) + #(twoOnePiece i)) :=
        sum_congr rfl fun i _ ↦ card_union_of_disjoint (hdisj_in i)
    _ = ∑ _ : ZMod 3, (t.choose 3 + t.choose 2 * t) := sum_congr rfl fun i _ ↦ by
        dsimp only [monoPiece]; rw [card_powersetCard, card_modThreeClass, htwo_card]
    _ = 3 * t.choose 3 + 3 * t.choose 2 * t := by
        rw [sum_const, card_univ, ZMod.card, smul_eq_mul]; ring

/-- Turán's construction gives `T(3 * t, 4, 3) ≤ 3 * t.choose 3 + 3 * t.choose 2 * t`. -/
theorem turanSystemNumber_three_four_mul_le (t : ℕ) :
    turanSystemNumber 4 3 (3 * t) ≤ 3 * t.choose 3 + 3 * t.choose 2 * t := by
  rw [← card_edges_turanSystemFourThree_mul t]
  exact turanSystemNumber_le_card_edges (isTuranSystem_turanSystemFourThree (3 * t))

/-- **Turán's (1941) upper bound** on `(4, 3)`-covering density: `turanSystemDensity 4 3 ≤ 4 / 9`.
-/
theorem turanSystemDensity_three_four_le : turanSystemDensity 4 3 ≤ 4 / 9 := by
  have hmul3 : Tendsto (fun t : ℕ ↦ 3 * t) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩
  have hsub : Tendsto (fun t : ℕ ↦ (6 : ℝ) * (turanSystemNumber 4 3 (3 * t) : ℝ) /
      ((3 * t : ℕ) : ℝ) ^ 3) atTop (nhds (turanSystemDensity 4 3)) := by
    have ht := (tendsto_factorial_mul_turanSystemNumber_div_pow 4 3).comp hmul3
    have hf3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
    simpa [Function.comp_def, hf3] using ht
  have hbound : Tendsto (fun t : ℕ ↦ (6 : ℝ) *
      ((3 * t.choose 3 + 3 * t.choose 2 * t : ℕ) : ℝ) / ((3 * t : ℕ) : ℝ) ^ 3)
      atTop (nhds (4 / 9)) := by
    have hpoly : ∀ᶠ t : ℕ in atTop,
        (6 : ℝ) * ((3 * t.choose 3 + 3 * t.choose 2 * t : ℕ) : ℝ) / ((3 * t : ℕ) : ℝ) ^ 3 =
          ((t : ℝ) - 1) * (4 * (t : ℝ) - 2) / (9 * (t : ℝ) ^ 2) := by
      filter_upwards [eventually_ge_atTop 2] with t ht
      have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
      have hc3 : (6 : ℝ) * (t.choose 3 : ℝ) = (t : ℝ) * ((t : ℝ) - 1) * ((t : ℝ) - 2) := by
        have h := Nat.descFactorial_eq_factorial_mul_choose t 3
        simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.factorial,
          Nat.sub_zero] at h
        have h_r : (((t - 2) * ((t - 1) * t) : ℕ) : ℝ) =
            ((Nat.succ 2 * (Nat.succ 1 * Nat.succ 0) * t.choose 3 : ℕ) : ℝ) := by exact_mod_cast h
        push_cast [show 2 ≤ t by omega, show 1 ≤ t by omega] at h_r; linarith
      have hc2 : (2 : ℝ) * (t.choose 2 : ℝ) = (t : ℝ) * ((t : ℝ) - 1) := by
        rw [Nat.choose_two_right]
        have hmul2 : (2 : ℝ) * ((t * (t - 1) / 2 : ℕ) : ℝ) = ((t * (t - 1) : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_div_cancel' (Nat.even_mul_pred_self t).two_dvd
        rw [hmul2]; push_cast [show 1 ≤ t by omega]; ring
      push_cast
      have hnum : (6 : ℝ) * (3 * (t.choose 3 : ℝ) + 3 * (t.choose 2 : ℝ) * (t : ℝ)) =
          3 * (t : ℝ) * ((t : ℝ) - 1) * (4 * (t : ℝ) - 2) := by
        calc (6 : ℝ) * (3 * (t.choose 3 : ℝ) + 3 * (t.choose 2 : ℝ) * (t : ℝ))
            = 3 * (6 * (t.choose 3 : ℝ)) + 9 * (2 * (t.choose 2 : ℝ)) * (t : ℝ) := by ring
          _ = 3 * (t : ℝ) * ((t : ℝ) - 1) * (4 * (t : ℝ) - 2) := by rw [hc3, hc2]; ring
      rw [hnum]; field_simp [ht_pos.ne']; ring
    have hlim : Tendsto (fun t : ℕ ↦ ((t : ℝ) - 1) * (4 * (t : ℝ) - 2) / (9 * (t : ℝ) ^ 2))
        atTop (nhds (4 / 9)) := by
      have hrew : ∀ᶠ t : ℕ in atTop,
          ((t : ℝ) - 1) * (4 * (t : ℝ) - 2) / (9 * (t : ℝ) ^ 2) =
            (1 - 1 / (t : ℝ)) * (4 - 2 / (t : ℝ)) / 9 := by
        filter_upwards [eventually_ge_atTop 1] with t ht
        have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
        field_simp [ht0]
      have ht0 : Tendsto (fun t : ℕ ↦ (1 - 1 / (t : ℝ)) * (4 - 2 / (t : ℝ)) / 9) atTop
          (nhds ((1 - 0) * (4 - 0) / 9)) :=
        ((tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).mul
          (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
            tendsto_natCast_atTop_atTop))).div_const 9
      rw [sub_zero, sub_zero, one_mul] at ht0; exact ht0.congr' (hrew.mono fun _ h ↦ h.symm)
    exact hlim.congr' (hpoly.mono fun _ h ↦ h.symm)
  refine le_of_tendsto_of_tendsto hsub hbound ?_
  filter_upwards [eventually_ge_atTop 1] with t _
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast turanSystemNumber_three_four_mul_le t)
    (by norm_num)

/-- **Turán's (1941) lower bound** on `K_4^{(3)}`:
`5 / 9 ≤ singleTuranDensity (complete 3 (Fin 4))`. -/
theorem five_ninths_le_singleTuranDensity_complete_three_four :
    (5 : ℝ) / 9 ≤ singleTuranDensity (complete 3 (Fin 4)) := by
  linarith [turanSystemDensity_add_singleTuranDensity_complete 4 3,
    turanSystemDensity_three_four_le]

/-- The complement of `nonMonoPartite r m n` (all monochromatic `r`-subsets modulo `m`) is a
Turán `(s, r)`-system whenever `1 ≤ m`, `1 ≤ r`, and `m * (r - 1) < s`. -/
theorem isTuranSystem_compl_nonMonoPartite {r m s n : ℕ}
    (hm : 1 ≤ m) (hr : 1 ≤ r) (hs : m * (r - 1) < s) :
    IsTuranSystem (nonMonoPartite r m n).edgeCompl s :=
  (not_embeds_complete_iff_isTuranSystem_compl (nonMonoPartite r m n) s).mp
    (not_embeds_complete_nonMonoPartite hm hr hs)

/-- Exact edge count of `(nonMonoPartite r m (m * t)).edgeCompl`: `m * t.choose r`. -/
theorem card_edges_compl_nonMonoPartite_mul {r m : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) (t : ℕ) :
    #((nonMonoPartite r m (m * t)).edgeCompl).edges = m * t.choose r := by
  have h1 := (nonMonoPartite r m (m * t)).card_edges_compl_add_card_edges
  have h2 := card_edges_nonMonoPartite_mul hm hr t
  rw [Fintype.card_fin] at h1; omega

/-- Upper bound on Turán covering density from monochromatic `m`-partite coverings:
for `2 ≤ r`, `1 ≤ m`, and `m * (r - 1) < s`, `turanSystemDensity s r ≤ 1 / (m : ℝ) ^ (r - 1)`. -/
theorem turanSystemDensity_le_inv_pow {r m s : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m)
    (hs : m * (r - 1) < s) : turanSystemDensity s r ≤ 1 / (m : ℝ) ^ (r - 1) := by
  linarith [turanSystemDensity_add_singleTuranDensity_complete s r,
    one_sub_inv_pow_le_singleTuranDensity_complete hr hm hs]

/-- **Turán's `(4, 3)`-Conjecture** (1941): the open conjecture asserting that the asymptotic
Turán covering density `t(4, 3)` equals `4 / 9`. -/
def TuranConjectureFourThree : Prop := turanSystemDensity 4 3 = 4 / 9

/-- Definitional unfolding of `TuranConjectureFourThree`. -/
lemma turanConjectureFourThree_def :
    TuranConjectureFourThree = (turanSystemDensity 4 3 = 4 / 9) := by rfl

/-- Equivalence characterization of `TuranConjectureFourThree`. -/
@[simp, grind =] lemma turanConjectureFourThree_iff :
    TuranConjectureFourThree ↔ turanSystemDensity 4 3 = 4 / 9 := Iff.rfl

/-- `TuranConjectureFourThree` holds iff `singleTuranDensity (complete 3 (Fin 4)) = 5 / 9`. -/
theorem turanConjectureFourThree_iff_singleTuranDensity :
    TuranConjectureFourThree ↔ singleTuranDensity (complete 3 (Fin 4)) = 5 / 9 := by
  rw [turanConjectureFourThree_iff]
  have h := turanSystemDensity_add_singleTuranDensity_complete 4 3
  exact ⟨fun hEq ↦ by linarith, fun hEq ↦ by linarith⟩

end TuranConstructionAndConjecture

/-! ### 3. Non-vacuity and separation witnesses -/

section Witnesses

/-- Exact small covering number `T(5, 4, 3) = 3` (attained by `turanSystemFourThree 5`). -/
theorem turanSystemNumber_three_four_five : turanSystemNumber 4 3 5 = 3 := by
  have hlo := choose_le_turanSystemNumber_mul_choose (k := 4) (r := 3) (n := 5) (by decide)
  have hhi := turanSystemNumber_le_card_edges (isTuranSystem_turanSystemFourThree 5)
  have hcard : #(turanSystemFourThree 5).edges = 3 := by decide
  norm_num at hlo; omega

/-- Sharp density interval for `(4, 3)`: `1 / 3 ≤ t(4, 3) ≤ 4 / 9`. -/
theorem turanSystemDensity_three_four_bounds :
    (1 : ℝ) / 3 ≤ turanSystemDensity 4 3 ∧ turanSystemDensity 4 3 ≤ 4 / 9 :=
  ⟨by simpa using deCaen_turanSystemDensity_lower_bound (k := 4) (r := 3) (by decide) (by decide),
    turanSystemDensity_three_four_le⟩

/-- Sharp density interval for `(5, 3)`: `1 / 6 ≤ t(5, 3) ≤ 1 / 4`. -/
theorem turanSystemDensity_three_five_bounds :
    (1 : ℝ) / 6 ≤ turanSystemDensity 5 3 ∧ turanSystemDensity 5 3 ≤ 1 / 4 := by
  refine ⟨?_, ?_⟩
  · have h := deCaen_turanSystemDensity_lower_bound (k := 5) (r := 3) (by decide) (by decide)
    rw [show (5 - 1 : ℕ).choose (3 - 1) = 6 by decide] at h; norm_num at h ⊢; exact h
  · have h := turanSystemDensity_le_inv_pow (r := 3) (m := 2) (s := 5)
      (by decide) (by decide) (by decide)
    norm_num at h; exact h

end Witnesses

end TauCeti.UniformHypergraph
