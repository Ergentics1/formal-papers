module

public import PaperLib.Combinatorics.GraphMinor.Bramble
public import PaperLib.Combinatorics.GraphMinor.ObstructionSet
public import PaperLib.Combinatorics.SimpleGraph.BalancedSeparator.CliqueMinor

/-!
# Sublinear Treewidth in Clique-Minor-Free and Proper Minor-Closed Graph Classes

This module establishes the Alon–Seymour–Thomas sublinear treewidth theorem under standard Lean
axioms by recursively refining linear-in-$h$ balanced vertex separators while simultaneously
balancing adhesion sets: every finite $K_h$-minor-free simple graph `G` on `n` vertices satisfies
`G.treewidth ≤ 504 * h * √n`, and consequently every proper minor-closed graph class
(`SimpleGraph.IsMinorClosedPred`) admits a uniform $O(\sqrt{n})$ treewidth bound.

## Main declarations

- `SimpleGraph.exists_joint_balanced_separator_of_not_isMinor_completeGraph`: simultaneous vertex-
  and adhesion-balanced separator lemma in $K_h$-minor-free finite graphs (`|S| ≤ (231 / 2) h √|A|`,
  balancing both `A` and `Z` within factor `2 / 3`).
- `SimpleGraph.treewidth_le_of_not_isMinor_completeGraph` and
  `SimpleGraph.treewidth_le_of_not_hasCliqueMinor`: explicit Alon–Seymour–Thomas treewidth bound
  `G.treewidth ≤ 504 * h * √|V|` under standard Lean axioms for every finite $K_h$-minor-free
  simple graph `G`.
- `SimpleGraph.exists_treewidth_le_mul_sqrt_of_isMinorClosedPred`: $O(\sqrt{n})$ treewidth theorem
  under standard Lean axioms for every proper minor-closed graph predicate `P`.
- Concrete non-vacuity and sharpness witnesses under standard Lean axioms:
  `SimpleGraph.not_isMinor_completeGraph_four_cycleGraph_four`,
  `SimpleGraph.treewidth_le_cycleGraph_four`,
  `SimpleGraph.exists_treewidth_le_mul_sqrt_of_isWagnerPlanar`, and
  `SimpleGraph.not_exists_treewidth_le_mul_sqrt_all`.
-/

public section

namespace SimpleGraph

open PaperLib.SimpleGraph.Bramble

/-! ### 1. Simultaneous Vertex- and Adhesion-Balanced Separators and Rooted Tree Gluing -/

section TreewidthMinorFree

section Helpers

variable {V : Type*}

private noncomputable def compFinset [Finite V] {G : SimpleGraph V} {W : Set V}
    (D : (G.induce W).ConnectedComponent) : Finset V :=
  (Set.toFinite (Subtype.val '' D.supp)).toFinset

private lemma mem_compFinset_iff [Finite V] {G : SimpleGraph V} {W : Set V}
    {D : (G.induce W).ConnectedComponent} {v : V} :
    v ∈ compFinset D ↔ v ∈ Subtype.val '' D.supp :=
  (Set.toFinite _).mem_toFinset

private lemma coe_compFinset [Finite V] {G : SimpleGraph V} {W : Set V}
    (D : (G.induce W).ConnectedComponent) :
    (compFinset D : Set V) = Subtype.val '' D.supp :=
  (Set.toFinite _).coe_toFinset

private lemma compFinset_subset [Finite V] {G : SimpleGraph V} {W : Finset V}
    (D : (G.induce (W : Set V)).ConnectedComponent) :
    compFinset D ⊆ W := by
  intro v hv
  rcases mem_compFinset_iff.mp hv with ⟨x, -, rfl⟩
  exact x.2

private lemma disjoint_compFinset [Finite V] {G : SimpleGraph V} {W : Set V}
    {D₁ D₂ : (G.induce W).ConnectedComponent} (hne : D₁ ≠ D₂) :
    Disjoint (compFinset D₁) (compFinset D₂) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  rcases mem_compFinset_iff.mp hv₁ with ⟨x₁, hx₁, rfl⟩
  rcases mem_compFinset_iff.mp hv₂ with ⟨x₂, hx₂, hEq⟩
  have hx : x₁ = x₂ := Subtype.ext hEq.symm
  subst hx
  exact hne (((D₁.mem_supp_iff x₁).mp hx₁).symm.trans ((D₂.mem_supp_iff x₁).mp hx₂))

private lemma exists_mem_compFinset [Finite V] {G : SimpleGraph V} {W : Finset V}
    {v : V} (hv : v ∈ W) :
    ∃ D : (G.induce (W : Set V)).ConnectedComponent, v ∈ compFinset D :=
  ⟨(G.induce (W : Set V)).connectedComponentMk ⟨v, hv⟩,
    mem_compFinset_iff.mpr ⟨⟨v, hv⟩, (ConnectedComponent.mem_supp_iff _ _).mpr rfl, rfl⟩⟩

private lemma exists_adj_compFinset [Finite V] {G : SimpleGraph V} {W : Finset V}
    {u v : V} (hu : u ∈ W) (hv : v ∈ W) (hadj : G.Adj u v) :
    ∃ D : (G.induce (W : Set V)).ConnectedComponent, u ∈ compFinset D ∧ v ∈ compFinset D := by
  let D := (G.induce (W : Set V)).connectedComponentMk ⟨u, hu⟩
  have hadjW : (G.induce (W : Set V)).Adj ⟨v, hv⟩ ⟨u, hu⟩ := hadj.symm
  exact ⟨D, mem_compFinset_iff.mpr ⟨⟨u, hu⟩, (D.mem_supp_iff _).mpr rfl, rfl⟩,
    mem_compFinset_iff.mpr ⟨⟨v, hv⟩,
      (D.mem_supp_iff _).mpr (ConnectedComponent.eq.mpr hadjW.reachable), rfl⟩⟩

private lemma reachable_induce_of_walk_supp [Finite V] {G : SimpleGraph V}
    {W₁ W₂ : Finset V} {F : (G.induce (W₁ : Set V)).ConnectedComponent}
    (hsub : compFinset F ⊆ W₂) {a b : (W₁ : Set V)}
    (p : (G.induce (W₁ : Set V)).Walk a b) :
    a ∈ F.supp →
      ∃ (ha₂ : a.1 ∈ W₂) (hb₂ : b.1 ∈ W₂),
        (G.induce (W₂ : Set V)).Reachable ⟨a.1, ha₂⟩ ⟨b.1, hb₂⟩ := by
  induction p with
  | nil =>
    rename_i u
    intro hu
    have hu₂ : u.1 ∈ W₂ := hsub (mem_compFinset_iff.mpr ⟨u, hu, rfl⟩)
    exact ⟨hu₂, hu₂, .refl _⟩
  | cons hadj q ih =>
    rename_i u a' w
    intro hu
    have hu₂ : u.1 ∈ W₂ := hsub (mem_compFinset_iff.mpr ⟨u, hu, rfl⟩)
    have ha' : a' ∈ F.supp := by
      rw [F.mem_supp_iff] at hu ⊢
      exact (ConnectedComponent.eq.mpr hadj.symm.reachable).trans hu
    obtain ⟨ha'₂, hw₂, hr⟩ := ih ha'
    exact ⟨hu₂, hw₂,
      (show (G.induce (W₂ : Set V)).Adj ⟨u.1, hu₂⟩ ⟨a'.1, ha'₂⟩ from hadj).reachable.trans hr⟩

private lemma exists_compFinset_subset [Finite V] {G : SimpleGraph V} {W₁ W₂ : Finset V}
    (F : (G.induce (W₁ : Set V)).ConnectedComponent) (hsub : compFinset F ⊆ W₂) :
    ∃ D : (G.induce (W₂ : Set V)).ConnectedComponent, compFinset F ⊆ compFinset D := by
  obtain ⟨x₀, hx₀⟩ := F.nonempty_supp
  have hx₀₂ : x₀.1 ∈ W₂ := hsub (mem_compFinset_iff.mpr ⟨x₀, hx₀, rfl⟩)
  refine ⟨(G.induce (W₂ : Set V)).connectedComponentMk ⟨x₀.1, hx₀₂⟩, fun v hv ↦ ?_⟩
  rcases mem_compFinset_iff.mp hv with ⟨y, hy, rfl⟩
  obtain ⟨p⟩ := ConnectedComponent.exact
    (((F.mem_supp_iff x₀).mp hx₀).trans ((F.mem_supp_iff y).mp hy).symm)
  obtain ⟨_, hy₂, hr⟩ := reachable_induce_of_walk_supp hsub p hx₀
  exact mem_compFinset_iff.mpr ⟨⟨y.1, hy₂⟩,
    (ConnectedComponent.mem_supp_iff _ _).mpr (ConnectedComponent.eq.mpr hr.symm), rfl⟩

private lemma exists_finset_subset_balanced [Finite V] [DecidableEq V] {G : SimpleGraph V} {h : ℕ}
    (hfree : ¬ IsMinor (completeGraph (Fin h)) G) (A : Finset V) :
    ∃ S : Finset V, S ⊆ A ∧
      (S.card : ℝ) ≤ 21 * (h : ℝ) * Real.sqrt (A.card : ℝ) ∧
      ∀ D : (G.induce ((A \ S : Finset V) : Set V)).ConnectedComponent,
        3 * (compFinset D).card ≤ 2 * A.card := by
  cases nonempty_fintype V
  have hfreeA : ¬ IsMinor (completeGraph (Fin h)) (G.induce (A : Set V)) :=
    fun hmin ↦ hfree (hmin.trans (isMinor_induce G (A : Set V)))
  obtain ⟨S', hS'bal, hS'card⟩ :=
    exists_finset_isBalancedSeparator_all_t (G.induce (A : Set V)) h hfreeA
  have hcardA : Fintype.card (A : Set V) = A.card := Fintype.card_coe A
  rw [hcardA] at hS'card
  let S : Finset V := S'.map ⟨Subtype.val, Subtype.coe_injective⟩
  refine ⟨S, ?_, ?_, fun D ↦ ?_⟩
  · intro v hv
    rcases Finset.mem_map.mp hv with ⟨x, -, rfl⟩
    exact x.2
  · simpa only [S, Finset.card_map] using hS'card
  · obtain ⟨x₀, hx₀⟩ := D.nonempty_supp
    let φ : G.induce ((A \ S : Finset V) : Set V) →g
        (G.induce (A : Set V)).induce ((S' : Set (A : Set V))ᶜ) :=
      { toFun := fun x ↦ ⟨⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩,
          fun hxS' ↦ (Finset.mem_sdiff.mp x.2).2 (Finset.mem_map.mpr ⟨_, hxS', rfl⟩)⟩
        map_rel' := fun hadj ↦ hadj }
    let D' :=
      ((G.induce (A : Set V)).induce ((S' : Set (A : Set V))ᶜ)).connectedComponentMk (φ x₀)
    have hsub_img : (compFinset D : Set V) ⊆ Subtype.val '' (Subtype.val '' D'.supp) := by
      intro v hv
      rcases mem_compFinset_iff.mp hv with ⟨y, hy, rfl⟩
      have hreach : (G.induce ((A \ S : Finset V) : Set V)).Reachable x₀ y :=
        ConnectedComponent.exact
          (((D.mem_supp_iff x₀).mp hx₀).trans ((D.mem_supp_iff y).mp hy).symm)
      have hmem' : φ y ∈ D'.supp :=
        (D'.mem_supp_iff _).mpr (ConnectedComponent.eq.mpr (hreach.map φ).symm)
      exact ⟨(φ y).1, ⟨φ y, hmem', rfl⟩, rfl⟩
    have hncard : (compFinset D).card ≤ (Subtype.val '' D'.supp).ncard := by
      rw [← Set.ncard_coe_finset]
      exact (Set.ncard_le_ncard hsub_img (Set.toFinite _)).trans
        (by rw [Set.ncard_image_of_injective _ Subtype.coe_injective])
    have hD' := (PaperLib.SimpleGraph.isBalancedSeparator_iff_fintypeCard _ _).mp hS'bal D'
    rw [hcardA] at hD'
    have hcast : ((compFinset D).card : ℝ) ≤ 2 * (A.card : ℝ) / 3 :=
      (Nat.cast_le.mpr hncard).trans hD'
    have h3 : (3 * (compFinset D).card : ℝ) ≤ (2 * A.card : ℝ) := by
      linarith
    exact_mod_cast h3

private lemma exists_joint_balanced_separator_aux [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {h : ℕ} (hfree : ¬ IsMinor (completeGraph (Fin h)) G) (Z : Finset V) :
    ∀ k : ℕ, ∀ A : Finset V, A.card = k →
      ∃ S : Finset V, S ⊆ A ∧
        (S.card : ℝ) ≤ (231 / 2 : ℝ) * (h : ℝ) * Real.sqrt (A.card : ℝ) ∧
        ∀ D : (G.induce ((A \ S : Finset V) : Set V)).ConnectedComponent,
          3 * (compFinset D).card ≤ 2 * A.card ∧ 3 * (Z ∩ compFinset D).card ≤ 2 * Z.card := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro A hk
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have hA : A = ∅ := Finset.card_eq_zero.mp hk
      refine ⟨∅, Finset.empty_subset A, ?_, fun D ↦ ?_⟩
      · simp only [Finset.card_empty, CharP.cast_eq_zero]
        positivity
      · obtain ⟨x, -⟩ := D.nonempty_supp
        subst hA
        exact False.elim (Finset.notMem_empty x.1 x.2)
    · obtain ⟨S₁, hS₁_sub, hS₁_card, hS₁_bal⟩ := exists_finset_subset_balanced hfree A
      by_cases hall : ∀ D : (G.induce ((A \ S₁ : Finset V) : Set V)).ConnectedComponent,
          3 * (Z ∩ compFinset D).card ≤ 2 * Z.card
      · refine ⟨S₁, hS₁_sub, ?_, fun D ↦ ⟨hS₁_bal D, hall D⟩⟩
        have hnonneg : (0 : ℝ) ≤ (h : ℝ) * Real.sqrt (A.card : ℝ) := by positivity
        linarith
      · push Not at hall
        obtain ⟨D₀, hD₀_heavy⟩ := hall
        let A₁ : Finset V := compFinset D₀
        change 2 * Z.card < 3 * (Z ∩ A₁).card at hD₀_heavy
        have hA₁_sub : A₁ ⊆ A \ S₁ := compFinset_subset D₀
        have hA₁_bal : 3 * A₁.card ≤ 2 * A.card := hS₁_bal D₀
        have hA₁_lt : A₁.card < k := by omega
        have hother : ∀ D : (G.induce ((A \ S₁ : Finset V) : Set V)).ConnectedComponent,
            D ≠ D₀ → 3 * (Z ∩ compFinset D).card ≤ 2 * Z.card := fun D hne ↦ by
          have hdisj : Disjoint (Z ∩ compFinset D) (Z ∩ A₁) :=
            (disjoint_compFinset hne).inf_left' Z |>.inf_right' Z
          have hle_Z : (Z ∩ compFinset D).card + (Z ∩ A₁).card ≤ Z.card := by
            rw [← Finset.card_union_of_disjoint hdisj]
            exact Finset.card_le_card
              (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
          omega
        obtain ⟨S₂, hS₂_sub, hS₂_card, hS₂_bal⟩ := ih A₁.card hA₁_lt A₁ rfl
        let S : Finset V := S₁ ∪ S₂
        refine ⟨S, Finset.union_subset hS₁_sub (hS₂_sub.trans (hA₁_sub.trans Finset.sdiff_subset)),
          ?_, fun F ↦ ?_⟩
        · have hsq : (A₁.card : ℝ) ≤ ((9 / 11 : ℝ) * Real.sqrt (A.card : ℝ)) ^ 2 := by
            have hcast : 3 * (A₁.card : ℝ) ≤ 2 * (A.card : ℝ) := by exact_mod_cast hA₁_bal
            have hn0 : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
            have hsqrt_sq : Real.sqrt (A.card : ℝ) ^ 2 = (A.card : ℝ) := Real.sq_sqrt hn0
            nlinarith
          have hsqrt_A₁ : Real.sqrt (A₁.card : ℝ) ≤ (9 / 11 : ℝ) * Real.sqrt (A.card : ℝ) := by
            rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (9 / 11 : ℝ) * Real.sqrt (A.card : ℝ))]
            exact Real.sqrt_le_sqrt hsq
          have hS₂_bound : (S₂.card : ℝ) ≤
              (231 / 2 : ℝ) * (h : ℝ) * ((9 / 11 : ℝ) * Real.sqrt (A.card : ℝ)) :=
            hS₂_card.trans (mul_le_mul_of_nonneg_left hsqrt_A₁ (by positivity))
          have hScard_nat : (S.card : ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ) := by
            exact_mod_cast Finset.card_union_le S₁ S₂
          linarith
        · have hF_sub₁ : compFinset F ⊆ A \ S₁ :=
            (compFinset_subset F).trans (Finset.sdiff_subset_sdiff le_rfl Finset.subset_union_left)
          obtain ⟨D, hFD⟩ := exists_compFinset_subset F hF_sub₁
          have hcard₁ : 3 * (compFinset F).card ≤ 2 * A.card := by
            have hle := Finset.card_le_card hFD
            have := hS₁_bal D
            omega
          refine ⟨hcard₁, ?_⟩
          by_cases hDD₀ : D = D₀
          · subst hDD₀
            have hF_sub₂ : compFinset F ⊆ A₁ \ S₂ := fun v hv ↦ by
              have hvAS : v ∈ A \ S := compFinset_subset F hv
              exact Finset.mem_sdiff.mpr ⟨hFD hv,
                fun hvS₂ ↦ (Finset.mem_sdiff.mp hvAS).2 (Finset.mem_union_right S₁ hvS₂)⟩
            obtain ⟨E, hFE⟩ := exists_compFinset_subset F hF_sub₂
            have hleE : (Z ∩ compFinset F).card ≤ (Z ∩ compFinset E).card :=
              Finset.card_le_card (Finset.inter_subset_inter_left hFE)
            have := (hS₂_bal E).2
            omega
          · have hleD : (Z ∩ compFinset F).card ≤ (Z ∩ compFinset D).card :=
              Finset.card_le_card (Finset.inter_subset_inter_left hFD)
            have := hother D hDD₀
            omega

private def starGlueTree {K : Type*} {I : K → Type*} (T : ∀ D : K, SimpleGraph (I D))
    (r : ∀ D : K, I D) : SimpleGraph (Option (Σ D : K, I D)) where
  Adj
    | none, none => False
    | none, some x => x.2 = r x.1
    | some x, none => x.2 = r x.1
    | some x, some y => ∃ h : x.1 = y.1, (T y.1).Adj (h ▸ x.2) y.2
  symm := ⟨by
    rintro (_ | ⟨D₁, t₁⟩) (_ | ⟨D₂, t₂⟩)
    · exact id
    · exact id
    · exact id
    · dsimp only
      rintro ⟨rfl, hadj⟩
      exact ⟨rfl, hadj.symm⟩⟩
  loopless := ⟨by
    rintro (_ | ⟨D, t⟩)
    · exact id
    · rintro ⟨_, hadj⟩
      exact hadj.ne rfl⟩

private def starGlueLift {K : Type*} {I : K → Type*} {T : ∀ D : K, SimpleGraph (I D)}
    {r : ∀ D : K, I D} (D : K) : T D →g starGlueTree T r where
  toFun t := some ⟨D, t⟩
  map_rel' hadj := ⟨rfl, hadj⟩

private lemma walk_avoid_none_starGlueTree {K : Type*} {I : K → Type*}
    {T : ∀ D : K, SimpleGraph (I D)} {r : ∀ D : K, I D}
    {u v : Option (Σ D : K, I D)} (p : (starGlueTree T r).Walk u v)
    {D₀ : K} {t₀ : I D₀} (hu : u = some ⟨D₀, t₀⟩) (hnone : none ∉ p.support) :
    ∃ (t₁ : I D₀) (hv : v = some ⟨D₀, t₁⟩) (p₀ : (T D₀).Walk t₀ t₁),
      p = (p₀.map (starGlueLift D₀)).copy hu.symm hv.symm := by
  induction p generalizing D₀ t₀ with
  | nil =>
    subst hu
    exact ⟨t₀, rfl, .nil, rfl⟩
  | @cons u w v hadj q ih =>
    subst hu
    rcases w with _ | ⟨D₁, t'⟩
    · exact False.elim (hnone (List.mem_cons_of_mem _ q.start_mem_support))
    · dsimp only [starGlueTree] at hadj
      rcases hadj with ⟨rfl, hadj'⟩
      have hq_none : none ∉ q.support := fun hm ↦ hnone (List.mem_cons_of_mem _ hm)
      obtain ⟨t₁, hv, q₀, hq_eq⟩ := ih rfl hq_none
      subst hv
      exact ⟨t₁, rfl, .cons hadj' q₀, by simp [hq_eq, starGlueLift]⟩

private lemma isTree_starGlueTree {K : Type*} {I : K → Type*} {T : ∀ D : K, SimpleGraph (I D)}
    {r : ∀ D : K, I D} (hT : ∀ D : K, (T D).IsTree) :
    (starGlueTree T r).IsTree := by
  classical
  refine ⟨?_, ?_⟩
  · have to_none : ∀ a : Option (Σ D : K, I D), (starGlueTree T r).Reachable none a
      | none => .refl _
      | some ⟨D, t⟩ =>
        have hadj₀ : (starGlueTree T r).Adj none (some ⟨D, r D⟩) := rfl
        let ⟨p⟩ := (hT D).connected (r D) t
        hadj₀.reachable.trans ⟨p.map (starGlueLift D)⟩
    exact (connected_iff _).mpr ⟨fun a b ↦ (to_none a).symm.trans (to_none b), ⟨none⟩⟩
  · intro a c hc
    by_cases hnone : none ∈ c.support
    · let cr := c.rotate none hnone
      have hcr : cr.IsCycle := hc.rotate hnone
      have h3 : 3 ≤ cr.length := hcr.three_le_length
      have hnodup : cr.support.tail.Nodup := hcr.support_nodup
      cases hcr_eq : cr with
      | nil =>
        simp [hcr_eq] at h3
      | @cons _ w₁ _ hadj₁ q =>
        have hlen_cr : 3 ≤ q.length + 1 := by
          rw [hcr_eq] at h3
          exact h3
        rw [hcr_eq] at hnodup
        simp only [Walk.support_cons, List.tail_cons] at hnodup
        have hrev_nodup : q.reverse.support.Nodup := by
          rw [Walk.support_reverse]
          exact List.nodup_reverse.mpr hnodup
        have hlen_rev : q.reverse.length = q.length := Walk.length_reverse q
        cases hqr : q.reverse with
        | nil =>
          exact hadj₁
        | @cons _ w₂ _ hadj₂ p =>
          have hlen_q : p.length + 1 = q.length := by
            rw [← hlen_rev, hqr]
            rfl
          rw [hqr] at hrev_nodup
          simp only [Walk.support_cons, List.nodup_cons] at hrev_nodup
          rcases w₁ with _ | ⟨D₁, t₁⟩
          · exact hadj₁
          · rcases w₂ with _ | ⟨D₂, t₂⟩
            · exact hadj₂
            · change t₁ = r D₁ at hadj₁
              change t₂ = r D₂ at hadj₂
              subst hadj₁ hadj₂
              obtain ⟨_, hv, _, -⟩ := walk_avoid_none_starGlueTree p rfl hrev_nodup.1
              have hD : D₁ = D₂ := (Sigma.mk.inj (Option.some.inj hv)).1
              subst hD
              cases hp : p with
              | nil =>
                have hp0 : p.length = 0 := by rw [hp]; rfl
                omega
              | @cons _ _ _ _ p' =>
                have hp_nodup := hrev_nodup.2
                rw [hp, Walk.support_cons, List.nodup_cons] at hp_nodup
                exact hp_nodup.1 p'.end_mem_support
    · rcases a with _ | ⟨D₀, t₀⟩
      · exact hnone c.start_mem_support
      · obtain ⟨t₁, hv, c₀, hc_eq⟩ := walk_avoid_none_starGlueTree c rfl hnone
        have ht : t₀ = t₁ := eq_of_heq (Sigma.mk.inj (Option.some.inj hv)).2
        subst ht
        have hhv : hv = rfl := rfl
        subst hhv
        have hc_eq' : c = c₀.map (starGlueLift (r := r) D₀) := hc_eq
        rw [hc_eq'] at hc
        exact (hT D₀).isAcyclic c₀ (Walk.IsCycle.of_map hc)

private def IsSubsetTreeDecomp {I : Type*} (G : SimpleGraph V) (U : Finset V)
    (T : SimpleGraph I) (X : I → Finset V) : Prop :=
  T.IsTree ∧
    (∀ i : I, X i ⊆ U) ∧
    (∀ v ∈ U, ∃ i : I, v ∈ X i) ∧
    (∀ ⦃u v : V⦄, u ∈ U → v ∈ U → G.Adj u v → ∃ i : I, u ∈ X i ∧ v ∈ X i) ∧
    (∀ v ∈ U, (T.induce {i : I | v ∈ X i}).Preconnected)

private lemma IsSubsetTreeDecomp.comap_equiv {I I' : Type*} {G : SimpleGraph V} {U : Finset V}
    {T : SimpleGraph I} {X : I → Finset V} (h : IsSubsetTreeDecomp G U T X) (e : I' ≃ I) :
    IsSubsetTreeDecomp G U (T.comap e) (X ∘ e) := by
  rcases h with ⟨hT, hsub, hcov, hadj, hfib⟩
  let iso : T.comap e ≃g T := { toEquiv := e, map_rel_iff' := Iff.rfl }
  refine ⟨iso.isTree_iff.mpr hT, fun i ↦ hsub (e i),
    fun v hv ↦ let ⟨i, hi⟩ := hcov v hv; ⟨e.symm i, by simpa using hi⟩,
    fun u v hu hv huv ↦ let ⟨i, hiu, hiv⟩ := hadj hu hv huv;
      ⟨e.symm i, by simpa using hiu, by simpa using hiv⟩,
    fun v hv ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ ↦ ?_⟩
  obtain ⟨p⟩ := hfib v hv ⟨e i₁, hi₁⟩ ⟨e i₂, hi₂⟩
  let φ : T.induce {i : I | v ∈ X i} →g (T.comap e).induce {i' : I' | v ∈ (X ∘ e) i'} :=
    { toFun := fun z ↦ ⟨e.symm z.1, by dsimp [Function.comp]; rw [e.apply_symm_apply]; exact z.2⟩
      map_rel' := fun hadj' ↦ by change T.Adj (e (e.symm _)) (e (e.symm _)); simpa using hadj' }
  exact ⟨(p.map φ).copy (Subtype.ext (e.symm_apply_apply i₁))
    (Subtype.ext (e.symm_apply_apply i₂))⟩

private lemma isSubsetTreeDecomp_starGlue [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {U Z S : Finset V} (hZU : Z ⊆ U) (hSU : S ⊆ U)
    {I : (G.induce ((U \ S : Finset V) : Set V)).ConnectedComponent → Type*}
    {T : ∀ D, SimpleGraph (I D)} {X : ∀ D, I D → Finset V} {r : ∀ D, I D}
    (hTD : ∀ D, IsSubsetTreeDecomp G (compFinset D ∪ S) (T D) (X D))
    (hroot : ∀ D, (Z ∩ compFinset D) ∪ S ⊆ X D (r D)) :
    IsSubsetTreeDecomp G U (starGlueTree T r)
      (fun o ↦ Option.elim o (Z ∪ S) (fun x ↦ X x.1 x.2)) := by
  let X' : Option (Σ D, I D) → Finset V :=
    fun o ↦ Option.elim o (Z ∪ S) (fun x ↦ X x.1 x.2)
  refine ⟨isTree_starGlueTree (fun D ↦ (hTD D).1), ?_, ?_, ?_, ?_⟩
  · rintro (_ | ⟨D, t⟩)
    · exact Finset.union_subset hZU hSU
    · exact ((hTD D).2.1 t).trans
        (Finset.union_subset ((compFinset_subset D).trans Finset.sdiff_subset) hSU)
  · intro v hvU
    by_cases hvS : v ∈ S
    · exact ⟨none, Finset.mem_union_right Z hvS⟩
    · obtain ⟨D, hvD⟩ := exists_mem_compFinset (G := G) (Finset.mem_sdiff.mpr ⟨hvU, hvS⟩)
      obtain ⟨t, ht⟩ := (hTD D).2.2.1 v (Finset.mem_union_left S hvD)
      exact ⟨some ⟨D, t⟩, ht⟩
  · intro u v huU hvU hadj
    by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S
    · exact ⟨none, Finset.mem_union_right Z huS, Finset.mem_union_right Z hvS⟩
    · obtain ⟨D, hvD⟩ := exists_mem_compFinset (G := G) (Finset.mem_sdiff.mpr ⟨hvU, hvS⟩)
      obtain ⟨t, htu, htv⟩ := (hTD D).2.2.2.1
        (Finset.mem_union_right _ huS) (Finset.mem_union_left _ hvD) hadj
      exact ⟨some ⟨D, t⟩, htu, htv⟩
    · obtain ⟨D, huD⟩ := exists_mem_compFinset (G := G) (Finset.mem_sdiff.mpr ⟨huU, huS⟩)
      obtain ⟨t, htu, htv⟩ := (hTD D).2.2.2.1
        (Finset.mem_union_left _ huD) (Finset.mem_union_right _ hvS) hadj
      exact ⟨some ⟨D, t⟩, htu, htv⟩
    · obtain ⟨D, huD, hvD⟩ := exists_adj_compFinset
        (Finset.mem_sdiff.mpr ⟨huU, huS⟩) (Finset.mem_sdiff.mpr ⟨hvU, hvS⟩) hadj
      obtain ⟨t, htu, htv⟩ := (hTD D).2.2.2.1
        (Finset.mem_union_left _ huD) (Finset.mem_union_left _ hvD) hadj
      exact ⟨some ⟨D, t⟩, htu, htv⟩
  · intro v _
    have liftReach : ∀ (D : (G.induce ((U \ S : Finset V) : Set V)).ConnectedComponent)
        (hv : v ∈ compFinset D ∪ S) {t₁ t₂ : I D} (ht₁ : v ∈ X D t₁) (ht₂ : v ∈ X D t₂),
        ((starGlueTree T r).induce {o | v ∈ X' o}).Reachable
          ⟨some ⟨D, t₁⟩, ht₁⟩ ⟨some ⟨D, t₂⟩, ht₂⟩ := by
      intro D hv t₁ t₂ ht₁ ht₂
      obtain ⟨p⟩ := (hTD D).2.2.2.2 v hv ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
      let φ : (T D).induce {t | v ∈ X D t} →g (starGlueTree T r).induce {o | v ∈ X' o} :=
        { toFun := fun z ↦ ⟨some ⟨D, z.1⟩, z.2⟩
          map_rel' := fun hadj ↦ ⟨rfl, hadj⟩ }
      exact ⟨p.map φ⟩
    by_cases hv_root : v ∈ Z ∪ S
    · have to_none : ∀ a : {o | v ∈ X' o},
          ((starGlueTree T r).induce {o | v ∈ X' o}).Reachable ⟨none, hv_root⟩ a := by
        rintro ⟨_ | ⟨D, t⟩, ht⟩
        · exact .refl _
        · have hv_UD : v ∈ compFinset D ∪ S := (hTD D).2.1 t ht
          have hv_ZD : v ∈ (Z ∩ compFinset D) ∪ S := by
            rcases Finset.mem_union.mp hv_UD with hvD | hvS
            · rcases Finset.mem_union.mp hv_root with hvZ | hvS
              · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvZ, hvD⟩)
              · exact Finset.mem_union_right _ hvS
            · exact Finset.mem_union_right _ hvS
          have hv_r : v ∈ X D (r D) := hroot D hv_ZD
          have hadj₀ : ((starGlueTree T r).induce {o | v ∈ X' o}).Adj
              ⟨none, hv_root⟩ ⟨some ⟨D, r D⟩, hv_r⟩ := rfl
          exact hadj₀.reachable.trans (liftReach D hv_UD hv_r ht)
      exact fun a b ↦ (to_none a).symm.trans (to_none b)
    · rintro ⟨_ | ⟨D₁, t₁⟩, ht₁⟩ ⟨_ | ⟨D₂, t₂⟩, ht₂⟩
      · exact False.elim (hv_root ht₁)
      · exact False.elim (hv_root ht₁)
      · exact False.elim (hv_root ht₂)
      · have hvS : v ∉ S := fun h ↦ hv_root (Finset.mem_union_right Z h)
        have hv₁ : v ∈ compFinset D₁ :=
          (Finset.mem_union.mp ((hTD D₁).2.1 t₁ ht₁)).resolve_right hvS
        have hv₂ : v ∈ compFinset D₂ :=
          (Finset.mem_union.mp ((hTD D₂).2.1 t₂ ht₂)).resolve_right hvS
        have hD : D₁ = D₂ := by
          by_contra hne
          exact Finset.disjoint_left.mp (disjoint_compFinset hne) hv₁ hv₂
        subst hD
        exact liftReach D₁ ((hTD D₁).2.1 t₁ ht₁) ht₁ ht₂

private lemma exists_subsetTreeDecomp_aux [Fintype V] {G : SimpleGraph V} {h : ℕ}
    (hfree : ¬ IsMinor (completeGraph (Fin h)) G) :
    let M : ℕ := ⌊126 * (h : ℝ) * Real.sqrt (Fintype.card V : ℝ)⌋₊
    ∀ k : ℕ, ∀ (U Z : Finset V), U.card = k → Z ⊆ U → Z.card ≤ 3 * M →
      ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (X : Fin m → Finset V) (r : Fin m),
        IsSubsetTreeDecomp G U T X ∧ Z ⊆ X r ∧ ∀ i : Fin m, (X i).card ≤ 4 * M := by
  classical
  intro M k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro U Z hk hZU hZcard
    by_cases hUle : U.card ≤ 4 * M
    · exact ⟨1, ⊥, fun _ ↦ U, 0,
        ⟨IsTree.of_subsingleton, fun _ ↦ le_rfl, fun _ hv ↦ ⟨0, hv⟩,
          fun _ _ hu hv _ ↦ ⟨0, hu, hv⟩, fun _ _ ↦ Preconnected.of_subsingleton⟩,
        hZU, fun _ ↦ hUle⟩
    · push Not at hUle
      obtain ⟨S, hSU, hScard, hSbal⟩ := exists_joint_balanced_separator_aux hfree Z U.card U rfl
      have hSM : S.card ≤ M := by
        apply Nat.le_floor
        have hUn : (U.card : ℝ) ≤ (Fintype.card V : ℝ) := by
          exact_mod_cast Finset.card_le_univ U
        have hsqrt : Real.sqrt (U.card : ℝ) ≤ Real.sqrt (Fintype.card V : ℝ) :=
          Real.sqrt_le_sqrt hUn
        have h1 : (S.card : ℝ) ≤ (231 / 2 : ℝ) * (h : ℝ) * Real.sqrt (Fintype.card V : ℝ) :=
          hScard.trans (mul_le_mul_of_nonneg_left hsqrt (by positivity))
        have h2 : (0 : ℝ) ≤ (h : ℝ) * Real.sqrt (Fintype.card V : ℝ) := by positivity
        linarith
      let K := (G.induce ((U \ S : Finset V) : Set V)).ConnectedComponent
      have hcomp_ih : ∀ D : K,
          ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (X : Fin m → Finset V) (r : Fin m),
            IsSubsetTreeDecomp G (compFinset D ∪ S) T X ∧
              (Z ∩ compFinset D) ∪ S ⊆ X r ∧ ∀ i : Fin m, (X i).card ≤ 4 * M := by
        intro D
        obtain ⟨hD_U, hD_Z⟩ := hSbal D
        have hUD_lt : (compFinset D ∪ S).card < k := by
          have hle := Finset.card_union_le (compFinset D) S
          omega
        have hZD_sub : (Z ∩ compFinset D) ∪ S ⊆ compFinset D ∪ S :=
          Finset.union_subset_union Finset.inter_subset_right le_rfl
        have hZD_card : ((Z ∩ compFinset D) ∪ S).card ≤ 3 * M := by
          have hle := Finset.card_union_le (Z ∩ compFinset D) S
          omega
        exact ih (compFinset D ∪ S).card hUD_lt (compFinset D ∪ S) ((Z ∩ compFinset D) ∪ S)
          rfl hZD_sub hZD_card
      let mD : K → ℕ := fun D ↦ (hcomp_ih D).choose
      let TD : ∀ D : K, SimpleGraph (Fin (mD D)) := fun D ↦ (hcomp_ih D).choose_spec.choose
      let XD : ∀ D : K, Fin (mD D) → Finset V :=
        fun D ↦ (hcomp_ih D).choose_spec.choose_spec.choose
      let rD : ∀ D : K, Fin (mD D) :=
        fun D ↦ (hcomp_ih D).choose_spec.choose_spec.choose_spec.choose
      have hspec : ∀ D : K,
          IsSubsetTreeDecomp G (compFinset D ∪ S) (TD D) (XD D) ∧
            (Z ∩ compFinset D) ∪ S ⊆ XD D (rD D) ∧ ∀ i : Fin (mD D), (XD D i).card ≤ 4 * M :=
        fun D ↦ (hcomp_ih D).choose_spec.choose_spec.choose_spec.choose_spec
      let J := Option (Σ D : K, Fin (mD D))
      let XJ : J → Finset V :=
        fun o ↦ Option.elim o (Z ∪ S) (fun x ↦ XD x.1 x.2)
      have hglue : IsSubsetTreeDecomp G U (starGlueTree TD rD) XJ :=
        isSubsetTreeDecomp_starGlue hZU hSU (fun D ↦ (hspec D).1) (fun D ↦ (hspec D).2.1)
      let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
      refine ⟨Fintype.card J, (starGlueTree TD rD).comap e, XJ ∘ e, e.symm none,
        hglue.comap_equiv e, ?_, fun i ↦ ?_⟩
      · change Z ⊆ XJ (e (e.symm none))
        rw [e.apply_symm_apply]
        exact Finset.subset_union_left
      · change (XJ (e i)).card ≤ 4 * M
        rcases e i with _ | ⟨D, t⟩
        · dsimp only [XJ, Option.elim]
          have hle := Finset.card_union_le Z S
          omega
        · exact (hspec D).2.2 t

end Helpers

/-! ### 2. Main Sublinear Treewidth Theorems -/

section PublicTheorems

variable {V : Type*}

/-- **Simultaneous vertex- and adhesion-balanced separator lemma**: in any finite simple graph `G`
excluding $K_h$ (`completeGraph (Fin h)`) as a minor, for every pair of subsets `A, Z : Set V`,
there exists a subset `S ⊆ A` with `S.ncard ≤ (231 / 2) * h * √(A.ncard)` such that every
connected component `D` of `G.induce (A \ S)` satisfies both `3 * |D| ≤ 2 * |A|` and
`3 * |Z ∩ D| ≤ 2 * |Z|`. -/
theorem exists_joint_balanced_separator_of_not_isMinor_completeGraph [Finite V]
    {G : SimpleGraph V} {h : ℕ} (hfree : ¬ IsMinor (completeGraph (Fin h)) G) (A Z : Set V) :
    ∃ S : Set V, S ⊆ A ∧
      (S.ncard : ℝ) ≤ (231 / 2 : ℝ) * (h : ℝ) * Real.sqrt (A.ncard : ℝ) ∧
      ∀ D : (G.induce (A \ S)).ConnectedComponent,
        3 * (Subtype.val '' D.supp).ncard ≤ 2 * A.ncard ∧
        3 * (Z ∩ Subtype.val '' D.supp).ncard ≤ 2 * Z.ncard := by
  cases nonempty_fintype V
  classical
  let A' : Finset V := A.toFinset
  let Z' : Finset V := Z.toFinset
  obtain ⟨S', hS'A, hS'card, hS'bal⟩ :=
    exists_joint_balanced_separator_aux hfree Z' A'.card A' rfl
  have hAS_eq : ((A' \ S' : Finset V) : Set V) = A \ (S' : Set V) := by
    rw [Finset.coe_sdiff, Set.coe_toFinset]
  refine ⟨(S' : Set V), ?_, ?_, fun D ↦ ?_⟩
  · exact (Finset.coe_subset.mpr hS'A).trans (by simp [A'])
  · have hAcard : A.ncard = A'.card := by
      rw [← Set.coe_toFinset A, Set.ncard_coe_finset]
    simpa only [Set.ncard_coe_finset, hAcard] using hS'card
  · obtain ⟨x₀, hx₀⟩ := D.nonempty_supp
    have hx₀' : x₀.1 ∈ ((A' \ S' : Finset V) : Set V) := by
      rw [hAS_eq]; exact x₀.2
    let φ : G.induce (A \ (S' : Set V)) →g G.induce ((A' \ S' : Finset V) : Set V) :=
      { toFun := fun x ↦ ⟨x.1, by rw [hAS_eq]; exact x.2⟩
        map_rel' := fun hadj ↦ hadj }
    let D' := (G.induce ((A' \ S' : Finset V) : Set V)).connectedComponentMk ⟨x₀.1, hx₀'⟩
    have hsub : Subtype.val '' D.supp ⊆ (compFinset D' : Set V) := by
      rw [coe_compFinset]
      rintro v ⟨y, hy, rfl⟩
      have hreach : (G.induce (A \ (S' : Set V))).Reachable x₀ y :=
        ConnectedComponent.exact
          (((D.mem_supp_iff x₀).mp hx₀).trans ((D.mem_supp_iff y).mp hy).symm)
      exact ⟨φ y, (D'.mem_supp_iff _).mpr (ConnectedComponent.eq.mpr (hreach.map φ).symm), rfl⟩
    obtain ⟨h1, h2⟩ := hS'bal D'
    have hAcard : A.ncard = A'.card := by
      rw [← Set.coe_toFinset A, Set.ncard_coe_finset]
    have hZcard : Z.ncard = Z'.card := by
      rw [← Set.coe_toFinset Z, Set.ncard_coe_finset]
    have hDle : (Subtype.val '' D.supp).ncard ≤ (compFinset D').card := by
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hsub (Set.toFinite _)
    have hZsub : Z ∩ Subtype.val '' D.supp ⊆ ((Z' ∩ compFinset D' : Finset V) : Set V) := by
      rw [Finset.coe_inter, Set.coe_toFinset]
      exact Set.inter_subset_inter_right Z hsub
    have hZle : (Z ∩ Subtype.val '' D.supp).ncard ≤ (Z' ∩ compFinset D').card := by
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hZsub (Set.toFinite _)
    omega

/-- **Alon–Seymour–Thomas sublinear treewidth bound for $K_h$-minor-free graphs**: every finite
simple graph `G` on `V` excluding $K_h$ (`completeGraph (Fin h)`) as a minor has treewidth at most
`504 * h * √(Nat.card V)`. -/
theorem treewidth_le_of_not_isMinor_completeGraph [Finite V] {G : SimpleGraph V} {h : ℕ}
    (hfree : ¬ IsMinor (completeGraph (Fin h)) G) :
    (G.treewidth : ℝ) ≤ 504 * (h : ℝ) * Real.sqrt (Nat.card V : ℝ) := by
  cases nonempty_fintype V
  classical
  rcases Nat.eq_zero_or_pos h with rfl | hh_pos
  · exact False.elim
      (hfree (PaperLib.SimpleGraph.Bramble.IsMinor.of_isEmpty (completeGraph (Fin 0)) G))
  · rcases Nat.eq_zero_or_pos (Fintype.card V) with hn0 | hn_pos
    · have htw0 : G.treewidth = 0 := by
        have hle := G.treewidth_le_natCard_sub_one
        rw [Nat.card_eq_fintype_card, hn0] at hle
        omega
      rw [htw0, Nat.cast_zero]
      positivity
    · let M : ℕ := ⌊126 * (h : ℝ) * Real.sqrt (Fintype.card V : ℝ)⌋₊
      have hM_pos : 1 ≤ M := by
        apply Nat.le_floor
        have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh_pos
        have hn1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card V : ℝ) := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt (by exact_mod_cast hn_pos)
        push_cast
        nlinarith
      obtain ⟨m, T, X, -, ⟨hT, -, hcov, hadj, hfib⟩, -, hbags⟩ :=
        exists_subsetTreeDecomp_aux hfree (Fintype.card V) Finset.univ ∅ Finset.card_univ
          (Finset.empty_subset _) (by simp)
      have htw_le : G.treewidth ≤ 4 * M - 1 := by
        rw [treewidth_le_iff_hasTreewidthLe, hasTreewidthLe_iff]
        refine ⟨m, T, fun i ↦ (X i : Set V),
          (isTreeDecomposition_iff).mpr ⟨hT, ?_, ?_, ?_⟩, fun i ↦ ⟨(X i).finite_toSet, ?_⟩⟩
        · ext v
          simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_univ, iff_true]
          exact hcov v (Finset.mem_univ v)
        · exact fun u v huv ↦ hadj (Finset.mem_univ u) (Finset.mem_univ v) huv
        · exact fun v ↦ hfib v (Finset.mem_univ v)
        · rw [Set.ncard_coe_finset]
          have := hbags i
          omega
      have htw_M : G.treewidth ≤ 4 * M := htw_le.trans (by omega)
      have htw_real : (G.treewidth : ℝ) ≤ 4 * (M : ℝ) := by exact_mod_cast htw_M
      have hM_le : (M : ℝ) ≤ 126 * (h : ℝ) * Real.sqrt (Fintype.card V : ℝ) :=
        Nat.floor_le (by positivity)
      rw [Nat.card_eq_fintype_card]
      linarith

/-- **`[Fintype V]` / `HasCliqueMinor` treewidth bound**: every finite simple graph `G` on `V`
without a $K_h$-minor (`¬ G.HasCliqueMinor h`) satisfies
`G.treewidth ≤ 504 * h * √(Fintype.card V)`. -/
theorem treewidth_le_of_not_hasCliqueMinor [Fintype V] {G : SimpleGraph V} {h : ℕ}
    (hfree : ¬ G.HasCliqueMinor h) :
    (G.treewidth : ℝ) ≤ 504 * (h : ℝ) * Real.sqrt (Fintype.card V : ℝ) := by
  have hfree' : ¬ IsMinor (completeGraph (Fin h)) G := by
    rwa [hasCliqueMinor_iff] at hfree
  simpa only [Nat.card_eq_fintype_card] using treewidth_le_of_not_isMinor_completeGraph hfree'

/-- **Sublinear $O(\sqrt{n})$ treewidth for proper minor-closed graph classes**: for every
minor-closed graph predicate `P` (`SimpleGraph.IsMinorClosedPred P`) that excludes at least one
finite simple graph `H₀`, there exists a constant `C > 0` such that every finite graph `G`
satisfying `P G` has `G.treewidth ≤ C * √(Nat.card X)`. -/
theorem exists_treewidth_le_mul_sqrt_of_isMinorClosedPred.{u}
    {P : ∀ {X : Type u}, SimpleGraph X → Prop} (hP : IsMinorClosedPred P)
    (hproper : ∃ (Y : Type u) (_ : Finite Y) (H₀ : SimpleGraph Y), ¬ P H₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : Type u} [Finite X] (G : SimpleGraph X),
      P G → (G.treewidth : ℝ) ≤ C * Real.sqrt (Nat.card X : ℝ) := by
  obtain ⟨Y, hYfin, H₀, hnotH₀⟩ := hproper
  let _ : Finite Y := hYfin
  let h : ℕ := max 1 (Nat.card Y)
  have hh_pos : 1 ≤ h := le_max_left 1 (Nat.card Y)
  refine ⟨504 * (h : ℝ), by positivity, fun {X} _ G hPG ↦ ?_⟩
  have hnot_minor : ¬ IsMinor H₀ G := fun hmin ↦ hnotH₀ (hP hPG hmin)
  have hnot_card : ¬ IsMinor (completeGraph (Fin (Nat.card Y))) G :=
    not_isMinor_completeGraph_natCard_of_not_isMinor hnot_minor
  have hnot_h : ¬ IsMinor (completeGraph (Fin h)) G :=
    fun hmin ↦ hnot_card
      (PaperLib.SimpleGraph.isMinor_completeGraph_of_le (le_max_right 1 (Nat.card Y)) hmin)
  exact treewidth_le_of_not_isMinor_completeGraph hnot_h

end PublicTheorems

end TreewidthMinorFree

/-! ### 3. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- The cyclic non-chordal graph `cycleGraph 4` has treewidth `2` and excludes $K_4$ as a minor. -/
theorem not_isMinor_completeGraph_four_cycleGraph_four :
    ¬ IsMinor (completeGraph (Fin 4)) (cycleGraph 4) := by
  intro hmin
  have hle := hmin.treewidth_le
  rw [treewidth_completeGraph_fin, treewidth_cycleGraph_four] at hle
  omega

/-- Non-vacuity witness for `treewidth_le_of_not_isMinor_completeGraph` on the cyclic $K_4$-minor-
free graph `cycleGraph 4` (which has positive cyclic treewidth `2`). -/
theorem treewidth_le_cycleGraph_four :
    ((cycleGraph 4).treewidth : ℝ) ≤ 504 * (4 : ℝ) * Real.sqrt (4 : ℝ) := by
  simpa using treewidth_le_of_not_isMinor_completeGraph
    not_isMinor_completeGraph_four_cycleGraph_four

/-- Concrete instantiation of `exists_treewidth_le_mul_sqrt_of_isMinorClosedPred` to the proper
minor-closed class of Wagner-planar graphs (`SimpleGraph.IsWagnerPlanar`), yielding an $O(\sqrt{n})$
treewidth bound across all finite Wagner-planar graphs. -/
theorem exists_treewidth_le_mul_sqrt_of_isWagnerPlanar.{u} :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : Type u} [Finite X] (G : SimpleGraph X),
      G.IsWagnerPlanar → (G.treewidth : ℝ) ≤ C * Real.sqrt (Nat.card X : ℝ) := by
  apply exists_treewidth_le_mul_sqrt_of_isMinorClosedPred
    (fun _ _ _ _ _ _ hG hHG ↦ hG.of_isMinor hHG)
  refine ⟨ULift.{u} (Fin 5), inferInstance, liftFinGraph.{u} (completeGraph (Fin 5)), fun hW ↦ ?_⟩
  exact not_isWagnerPlanar_completeGraph_fin5
    ((liftFinGraphIso.{u} (completeGraph (Fin 5))).isWagnerPlanar_iff.mp hW)

/-- Sharpness witness for the properness hypothesis `hproper` in
`exists_treewidth_le_mul_sqrt_of_isMinorClosedPred`: on the class of all finite graphs, no constant
`C` can bound `G.treewidth` by `C * √|V|` because `(completeGraph (Fin n)).treewidth = n - 1`. -/
theorem not_exists_treewidth_le_mul_sqrt_all :
    ¬ ∃ C : ℝ, ∀ n : ℕ,
        ((completeGraph (Fin n)).treewidth : ℝ) ≤ C * Real.sqrt (n : ℝ) := by
  rintro ⟨C, hC⟩
  let m : ℕ := max 2 (⌈C + 1⌉₊ + 1)
  have hm2 : 2 ≤ m := le_max_left _ _
  have hmC : C + 1 < (m : ℝ) := by
    have h1 : C + 1 ≤ (⌈C + 1⌉₊ : ℝ) := Nat.le_ceil (C + 1)
    have h2 : ⌈C + 1⌉₊ + 1 ≤ m := le_max_right _ _
    have h2R : (⌈C + 1⌉₊ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h2
    linarith
  have hspec := hC (m * m)
  have hmm : 1 ≤ m * m := by nlinarith
  rw [treewidth_completeGraph_fin, Nat.cast_sub hmm] at hspec
  push_cast at hspec
  have hsqrt : Real.sqrt ((m : ℝ) * (m : ℝ)) = (m : ℝ) :=
    Real.sqrt_mul_self (Nat.cast_nonneg m)
  rw [hsqrt] at hspec
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  nlinarith

end Witnesses

end SimpleGraph
