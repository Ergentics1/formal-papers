module

public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.ProjectionComplex.QuasiTree
public import Mathlib.Order.Interval.Finset.Nat

/-!
# BBF Projection Graph Connectivity and Distance Formula Lower Bounds

For any Bestvina–Bromberg–Fujiwara projection system `Metric.IsBBFProjection θ π` on metric
spaces $(X_i)_{i \in \iota}$, this module proves projection-graph connectivity via the canonical
strict total order on $\mathcal{I}_{3\theta}(x, z)$ together with single-piece and summed
distance-formula lower bounds on `Metric.QuasiTreeOfSpaces π K L`.

## Main declarations

- `Metric.bbfLt`, `Metric.IsBBFProjection.connected_projectionGraph`,
  `Metric.IsBBFProjection.exists_bottleneck_walk_projectionGraph`: canonical strict total order
  on $\mathcal{I}_{3\theta}(x, z)$, connectedness of `Metric.projectionGraph π K` for
  $K \ge 5\theta$ and `Nonempty ι`, and the Manning bottleneck-walk criterion for singleton-valued
  strong-Behrstock BBF projection systems.
- `Metric.projPoint`, `Metric.projPoint_same`, `Metric.projPoint_ne`,
  `Metric.QuasiTreeOfSpaces.dist_projPoint_le_dist_pieceIncl`: $1$-Lipschitz single-piece
  projection lower bound for singleton-valued BBF projections when $K \le L$.
- `Metric.QuasiTreeOfSpaces.sum_bbfDist_le_four_mul_dist`: distance-formula lower bound
  $\sum_{y \in \mathcal{I}_{K + 4\theta}(x, z)} d_y^\pi(x, z) \le
  4\,\mathrm{dist}(\iota_x(p), \iota_z(q))$ for $5\theta \le K \le L$.
-/

@[expose] public section

open Set

namespace Metric

section BBFOrderAndConnectivity

variable {ι : Type*} {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)]
variable {θ : ℝ} {π : ∀ i : ι, ι → Set (X i)}

/-- Strict BBF interval order relative to basepoint `x`: `w` precedes `y` if `w ≠ y` and
`θ < d_w^π(x, y)`. -/
def bbfLt (π : ∀ i : ι, ι → Set (X i)) (θ : ℝ) (x w y : ι) : Prop :=
  w ≠ y ∧ θ < bbfDist π w x y

private lemma bbfLt_props (hBBF : IsBBFProjection θ π) {x z w y : ι}
    (hw : w ∈ bbfInterval π (3 * θ) x z) (hy : y ∈ bbfInterval π (3 * θ) x z)
    (hlt : bbfLt π θ x w y) :
    bbfDist π y x w ≤ θ ∧ 2 * θ < bbfDist π y w z ∧
      bbfDist π w y z ≤ θ ∧ 2 * θ < bbfDist π w x y := by
  have hwy : w ≠ y := hlt.1
  have h1 : bbfDist π y x w ≤ θ := by
    rw [bbfDist_comm π y x w]
    exact hBBF.behrstock_of_gt hwy.symm hw.2.1 hy.2.1 (bbfDist_comm π w x y ▸ hlt.2)
  have h2 : 2 * θ < bbfDist π y w z := by
    have htri := hBBF.bbfDist_le_add hy.2.1.symm hwy hy.2.2.1.symm
    linarith [hy.2.2.2]
  have h3 : bbfDist π w y z ≤ θ :=
    hBBF.behrstock_of_gt hwy hy.2.2.1 hw.2.2.1 (by linarith [hBBF.theta_pos])
  have h4 : 2 * θ < bbfDist π w x y := by
    have htri := hBBF.bbfDist_le_add hw.2.1.symm hwy.symm hw.2.2.1.symm
    linarith [hw.2.2.2]
  exact ⟨h1, h2, h3, h4⟩

private lemma bbfLt_total (hBBF : IsBBFProjection θ π) {x z w y : ι}
    (hw : w ∈ bbfInterval π (3 * θ) x z) (hy : y ∈ bbfInterval π (3 * θ) x z)
    (hwy : w ≠ y) : bbfLt π θ x w y ∨ bbfLt π θ x y w := by
  by_cases h : θ < bbfDist π w x y
  · exact Or.inl ⟨hwy, h⟩
  · right
    have htri_w := hBBF.bbfDist_le_add hw.2.1.symm hwy.symm hw.2.2.1.symm
    have hwyz : θ < bbfDist π w y z := by linarith [hw.2.2.2, hBBF.theta_pos]
    have hywz : bbfDist π y w z ≤ θ := by
      rw [bbfDist_comm π y w z]
      exact (bbfDist_comm π y z w) ▸
        hBBF.behrstock_of_gt hwy.symm hw.2.2.1 hy.2.2.1 hwyz
    have htri_y := hBBF.bbfDist_le_add hy.2.1.symm hwy hy.2.2.1.symm
    exact ⟨hwy.symm, by linarith [hy.2.2.2, hBBF.theta_pos]⟩

private lemma bbfLt_asymm (hBBF : IsBBFProjection θ π) {x z w y : ι}
    (hw : w ∈ bbfInterval π (3 * θ) x z) (hy : y ∈ bbfInterval π (3 * θ) x z)
    (hlt : bbfLt π θ x w y) : ¬ bbfLt π θ x y w := fun hlt' ↦ by
  linarith [(bbfLt_props hBBF hw hy hlt).1, hlt'.2]

private lemma bbfLt_trans (hBBF : IsBBFProjection θ π) {x z u v w : ι}
    (hu : u ∈ bbfInterval π (3 * θ) x z) (hv : v ∈ bbfInterval π (3 * θ) x z)
    (hw : w ∈ bbfInterval π (3 * θ) x z)
    (huv : bbfLt π θ x u v) (hvw : bbfLt π θ x v w) : bbfLt π θ x u w := by
  have huw : u ≠ w := by rintro rfl; exact bbfLt_asymm hBBF hu hv huv hvw
  have hp_uv := bbfLt_props hBBF hu hv huv
  have hp_vw := bbfLt_props hBBF hv hw hvw
  have hv_uw : θ < bbfDist π v u w := by
    have htri2 := hBBF.bbfDist_le_add hv.2.1.symm huv.1 hvw.1.symm
    linarith [hp_uv.1, hp_vw.2.2.2, htri2]
  have hu_vw : bbfDist π u v w ≤ θ :=
    hBBF.behrstock_of_gt huv.1 hvw.1 huw hv_uw
  have htri_u := hBBF.bbfDist_le_add hu.2.1.symm huw.symm huv.1.symm
  rw [bbfDist_comm π u w v] at htri_u
  exact ⟨huw, by linarith [hp_uv.2.2.2]⟩

private lemma exists_min_of_strictTotal {α : Type*} {r : α → α → Prop} (S : Finset α)
    (hS : S.Nonempty)
    (htrans : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, r a b → r b c → r a c)
    (htotal : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → r a b ∨ r b a) :
    ∃ m ∈ S, ∀ a ∈ S, a ≠ m → r m a := by
  classical
  induction S using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hS)
  | @insert x T hxT ih =>
    by_cases hT : T.Nonempty
    · obtain ⟨m, hmT, hm_min⟩ := ih hT
        (fun a ha b hb c hc ↦ htrans a (Finset.mem_insert_of_mem ha)
          b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hc))
        (fun a ha b hb ↦ htotal a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb))
      have hxm : x ≠ m := fun h ↦ hxT (h ▸ hmT)
      rcases htotal x (Finset.mem_insert_self _ _) m (Finset.mem_insert_of_mem hmT) hxm with
        h | h
      · refine ⟨x, Finset.mem_insert_self _ _, fun a ha hax ↦ ?_⟩
        rcases Finset.mem_insert.mp ha with rfl | haT
        · exact False.elim (hax rfl)
        · by_cases ham : a = m
          · exact ham ▸ h
          · exact htrans x (Finset.mem_insert_self _ _) m (Finset.mem_insert_of_mem hmT)
              a (Finset.mem_insert_of_mem haT) h (hm_min a haT ham)
      · refine ⟨m, Finset.mem_insert_of_mem hmT, fun a ha ham ↦ ?_⟩
        rcases Finset.mem_insert.mp ha with rfl | haT
        · exact h
        · exact hm_min a haT ham
    · rw [Finset.not_nonempty_iff_eq_empty] at hT
      subst hT
      exact ⟨x, Finset.mem_singleton_self x, fun a ha hax ↦
        False.elim (hax (Finset.mem_singleton.mp ha))⟩

private lemma exists_sorted_list {α : Type*} {r : α → α → Prop} (S : Finset α)
    (htrans : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, r a b → r b c → r a c)
    (htotal : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → r a b ∨ r b a) :
    ∃ l : List α, l.Nodup ∧ (∀ a, a ∈ l ↔ a ∈ S) ∧ l.Pairwise r := by
  classical
  induction hn : S.card generalizing S with
  | zero =>
    rw [Finset.card_eq_zero] at hn; subst hn
    exact ⟨[], List.nodup_nil, by simp, List.Pairwise.nil⟩
  | succ k ih =>
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨m, hmS, hm_min⟩ := exists_min_of_strictTotal S hSne htrans htotal
    let S' := S.erase m
    have hcard : S'.card = k := by rw [Finset.card_erase_of_mem hmS, hn]; omega
    obtain ⟨l', hnd', hmem', hpw'⟩ := ih S'
      (fun a ha b hb c hc ↦ htrans a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)
        c (Finset.mem_of_mem_erase hc))
      (fun a ha b hb ↦ htotal a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb))
      hcard
    refine ⟨m :: l',
      List.nodup_cons.mpr ⟨fun hm ↦ (Finset.notMem_erase m S) ((hmem' m).mp hm), hnd'⟩,
      fun a ↦ ?_, List.pairwise_cons.mpr ⟨fun a ha ↦ ?_, hpw'⟩⟩
    · simp only [List.mem_cons, hmem', S', Finset.mem_erase]
      exact ⟨fun h ↦ h.elim (fun heq ↦ heq ▸ hmS) And.right,
        fun ha ↦ (eq_or_ne a m).imp id fun hne ↦ ⟨hne, ha⟩⟩
    · have haS' := (hmem' a).mp ha
      exact hm_min a (Finset.mem_of_mem_erase haS') (Finset.ne_of_mem_erase haS')

private lemma exists_walk_of_chain_adj {V : Type*} {G : SimpleGraph V} {l : List V} {x z : V}
    (hhead : ∀ a, l.head? = some a → G.Adj x a)
    (hlast : ∀ b, l.getLast? = some b → G.Adj b z)
    (hempty : l = [] → G.Adj x z)
    (hchain : l.IsChain G.Adj) :
    ∃ w : G.Walk x z, ∀ v ∈ w.support, v = x ∨ v = z ∨ v ∈ l := by
  induction l generalizing x with
  | nil =>
    refine ⟨SimpleGraph.Walk.cons (hempty rfl) .nil, fun v hv ↦ ?_⟩
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hv
    exact hv.elim Or.inl (Or.inr ∘ Or.inl)
  | cons a t ih =>
    have hxa : G.Adj x a := hhead a rfl
    cases t with
    | nil =>
      refine ⟨SimpleGraph.Walk.cons hxa (.cons (hlast a rfl) .nil), fun v hv ↦ ?_⟩
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (List.mem_cons_self ..))
      · exact Or.inr (Or.inl rfl)
    | cons b t' =>
      cases hchain with
      | cons_cons hab ht_chain =>
        obtain ⟨w', hw'⟩ := ih (fun c hc ↦ by
          simp only [List.head?, Option.some.injEq] at hc
          exact hc ▸ hab)
          (fun c hc ↦ hlast c (by simpa using hc)) (fun h ↦ by simp at h) ht_chain
        refine ⟨SimpleGraph.Walk.cons hxa w', fun v hv ↦ ?_⟩
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
        rcases hv with rfl | hv'
        · exact Or.inl rfl
        · rcases hw' v hv' with rfl | rfl | hmem
          · exact Or.inr (Or.inr (List.mem_cons_self ..))
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (List.mem_cons_of_mem a hmem))

private lemma exists_canonical_walk_projectionGraph (hBBF : IsBBFProjection θ π)
    {K : ℝ} (hK : 5 * θ ≤ K) (x z : ι) :
    ∃ α : (projectionGraph π K).Walk x z,
      ∀ v ∈ α.support, v = x ∨ v = z ∨ v ∈ bbfInterval π (3 * θ) x z := by
  by_cases hxz : x = z
  · subst hxz
    refine ⟨SimpleGraph.Walk.nil, fun v hv ↦ ?_⟩
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv
    exact Or.inl hv
  have h3θ : θ ≤ 3 * θ := by linarith [hBBF.theta_pos]
  let F : Finset ι := (hBBF.finite_bbfInterval h3θ x z).toFinset
  have hmemF (y : ι) : y ∈ F ↔ y ∈ bbfInterval π (3 * θ) x z := by simp [F]
  obtain ⟨l, _, hmeml, hpw⟩ := exists_sorted_list (r := bbfLt π θ x) F
    (fun a ha b hb c hc ↦ bbfLt_trans hBBF ((hmemF a).mp ha) ((hmemF b).mp hb) ((hmemF c).mp hc))
    (fun a ha b hb ↦ bbfLt_total hBBF ((hmemF a).mp ha) ((hmemF b).mp hb))
  have hmemlF (y : ι) : y ∈ l ↔ y ∈ bbfInterval π (3 * θ) x z := (hmeml y).trans (hmemF y)
  have hadj_x_head (a : ι) (ha : l.head? = some a) : (projectionGraph π K).Adj x a := by
    have hal : a ∈ l := List.mem_of_head? ha
    have haF : a ∈ bbfInterval π (3 * θ) x z := (hmemlF a).mp hal
    rw [projectionGraph_adj_iff_forall]
    refine ⟨haF.2.1.symm, fun w hwx hwa ↦ ?_⟩
    by_contra! hgt
    have hgt5 : 5 * θ < bbfDist π w x a := hK.trans_lt hgt
    have ha_xw : bbfDist π a x w ≤ θ := by
      rw [bbfDist_comm π a x w]
      exact hBBF.behrstock_of_gt hwa.symm hwx haF.2.1
        (bbfDist_comm π w x a ▸ (by linarith [hBBF.theta_pos]))
    have ha_wz : 2 * θ < bbfDist π a w z := by
      have htri := hBBF.bbfDist_le_add haF.2.1.symm hwa haF.2.2.1.symm
      linarith [haF.2.2.2]
    have hwz : w ≠ z := by
      rintro rfl
      linarith [hBBF.bbfDist_self_le haF.2.2.1.symm, hBBF.theta_pos]
    have hw_az : bbfDist π w a z ≤ θ :=
      hBBF.behrstock_of_gt hwa haF.2.2.1 hwz (by linarith [hBBF.theta_pos])
    have hw_xz : 4 * θ < bbfDist π w x z := by
      have htri := hBBF.bbfDist_le_add hwx.symm hwz.symm hwa.symm
      rw [bbfDist_comm π w z a] at htri
      linarith
    have hwF : w ∈ bbfInterval π (3 * θ) x z :=
      ⟨hxz, hwx, hwz, by linarith [hBBF.theta_pos]⟩
    have hwl : w ∈ l := (hmemlF w).mpr hwF
    cases l with
    | nil => simp at ha
    | cons a' t =>
      simp only [List.head?_cons, Option.some.injEq] at ha; subst ha
      rcases List.mem_cons.mp hwl with rfl | hwt
      · exact hwa rfl
      · exact bbfLt_asymm hBBF hwF haF ⟨hwa, by linarith [hBBF.theta_pos]⟩
          ((List.pairwise_cons.mp hpw).1 w hwt)
  have hadj_last_z (b : ι) (hb : l.getLast? = some b) : (projectionGraph π K).Adj b z := by
    have hbl : b ∈ l := List.mem_of_getLast? hb
    have hbF : b ∈ bbfInterval π (3 * θ) x z := (hmemlF b).mp hbl
    rw [projectionGraph_adj_iff_forall]
    refine ⟨hbF.2.2.1, fun w hwb hwz ↦ ?_⟩
    by_contra! hgt
    have hgt5 : 5 * θ < bbfDist π w b z := hK.trans_lt hgt
    have hb_wz : bbfDist π b w z ≤ θ :=
      hBBF.behrstock_of_gt hwb.symm hwz hbF.2.2.1 (by linarith [hBBF.theta_pos])
    have hb_xw : 2 * θ < bbfDist π b x w := by
      have htri := hBBF.bbfDist_le_add hbF.2.1.symm hwb hbF.2.2.1.symm
      linarith [hbF.2.2.2]
    have hwx : w ≠ x := by
      rintro rfl
      linarith [hBBF.bbfDist_self_le hbF.2.1.symm, hBBF.theta_pos]
    have hw_xb : bbfDist π w x b ≤ θ := by
      rw [bbfDist_comm π w x b]
      exact hBBF.behrstock_of_gt hwb hbF.2.1 hwx
        (bbfDist_comm π b x w ▸ (by linarith [hBBF.theta_pos]))
    have hw_xz : 4 * θ < bbfDist π w x z := by
      have htri := hBBF.bbfDist_le_add hwb.symm hwx.symm hwz.symm
      rw [bbfDist_comm π w b x] at htri
      linarith
    have hwF : w ∈ bbfInterval π (3 * θ) x z :=
      ⟨hxz, hwx, hwz, by linarith [hBBF.theta_pos]⟩
    have hwl : w ∈ l := (hmemlF w).mpr hwF
    have hbw : bbfLt π θ x b w := ⟨hwb.symm, by linarith [hBBF.theta_pos]⟩
    have hwb_lt : bbfLt π θ x w b := by
      obtain ⟨init, rfl⟩ : ∃ init, l = init ++ [b] := by
        cases hrev : l.reverse with
        | nil => simp [List.reverse_eq_nil_iff.mp hrev] at hb
        | cons b' t =>
          have hlast : l.getLast? = some b' := by
            rw [← List.head?_reverse, hrev]; rfl
          rw [hb, Option.some.injEq] at hlast; subst hlast
          refine ⟨t.reverse, ?_⟩
          rw [← List.reverse_reverse l, hrev, List.reverse_cons]
      have hpw_app := List.pairwise_append.mp hpw
      rcases List.mem_append.mp hwl with hw_init | hw_sing
      · exact hpw_app.2.2 w hw_init b (List.mem_singleton_self b)
      · exact False.elim (hwb (List.mem_singleton.mp hw_sing))
    exact bbfLt_asymm hBBF hwF hbF hwb_lt hbw
  have hempty (hl : l = []) : (projectionGraph π K).Adj x z := by
    rw [projectionGraph_adj_iff_forall]
    refine ⟨hxz, fun w hwx hwz ↦ ?_⟩
    by_contra! hgt
    have hwF : w ∈ bbfInterval π (3 * θ) x z :=
      ⟨hxz, hwx, hwz, by linarith [hBBF.theta_pos]⟩
    have hwl := (hmemlF w).mpr hwF
    rw [hl] at hwl; simp at hwl
  have hchain : l.IsChain (projectionGraph π K).Adj := by
    have hconsec : ∀ i (hi : i + 1 < l.length),
        (projectionGraph π K).Adj (l[i]'(Nat.lt_of_succ_lt hi)) (l[i + 1]'hi) := by
      intro i hi
      let a := l[i]'(Nat.lt_of_succ_lt hi)
      let b := l[i + 1]'hi
      have haF : a ∈ bbfInterval π (3 * θ) x z := (hmemlF a).mp (List.getElem_mem _)
      have hbF : b ∈ bbfInterval π (3 * θ) x z := (hmemlF b).mp (List.getElem_mem _)
      have hab_lt : bbfLt π θ x a b :=
        List.pairwise_iff_getElem.mp hpw i (i + 1) (Nat.lt_of_succ_lt hi) hi (Nat.lt_succ_self i)
      have hp_ab := bbfLt_props hBBF haF hbF hab_lt
      rw [projectionGraph_adj_iff_forall]
      refine ⟨hab_lt.1, fun w hwa hwb ↦ ?_⟩
      by_contra! hgt
      have hgt5 : 5 * θ < bbfDist π w a b := hK.trans_lt hgt
      have ha_wb : bbfDist π a w b ≤ θ :=
        hBBF.behrstock_of_gt hwa.symm hwb hab_lt.1 (by linarith [hBBF.theta_pos])
      have ha_xw : θ < bbfDist π a x w := by
        have htri := hBBF.bbfDist_le_add haF.2.1.symm hwa hab_lt.1.symm
        linarith [hp_ab.2.2.2]
      have hwx : w ≠ x := by
        rintro rfl
        linarith [hBBF.bbfDist_self_le haF.2.1.symm]
      have hw_xa : bbfDist π w x a ≤ θ := by
        rw [bbfDist_comm π w x a]
        exact hBBF.behrstock_of_gt hwa haF.2.1 hwx (bbfDist_comm π a x w ▸ ha_xw)
      have hb_aw : bbfDist π b a w ≤ θ := by
        rw [bbfDist_comm π b a w]
        exact hBBF.behrstock_of_gt hwb.symm hwa hab_lt.1.symm
          (bbfDist_comm π w a b ▸ (by linarith [hBBF.theta_pos]))
      have hb_wz : θ < bbfDist π b w z := by
        have htri := hBBF.bbfDist_le_add hab_lt.1 hwb hbF.2.2.1.symm
        linarith [hp_ab.2.1]
      have hwz : w ≠ z := by
        rintro rfl
        linarith [hBBF.bbfDist_self_le hbF.2.2.1.symm]
      have hw_bz : bbfDist π w b z ≤ θ :=
        hBBF.behrstock_of_gt hwb hbF.2.2.1 hwz hb_wz
      have hw_xz : 3 * θ < bbfDist π w x z := by
        have htri1 := hBBF.bbfDist_le_add hwa.symm hwx.symm hwb.symm
        have htri2 := hBBF.bbfDist_le_add hwx.symm hwz.symm hwb.symm
        rw [bbfDist_comm π w a x] at htri1
        rw [bbfDist_comm π w z b] at htri2
        linarith
      have hwF : w ∈ bbfInterval π (3 * θ) x z := ⟨hxz, hwx, hwz, hw_xz⟩
      have haw_lt : bbfLt π θ x a w := ⟨hwa.symm, ha_xw⟩
      have hwb_lt : bbfLt π θ x w b := by
        have htri := hBBF.bbfDist_le_add hwa.symm hwx.symm hwb.symm
        rw [bbfDist_comm π w a x] at htri
        exact ⟨hwb, by linarith [hBBF.theta_pos]⟩
      obtain ⟨j, hj, hlj⟩ := List.getElem_of_mem ((hmemlF w).mpr hwF)
      have hji : j ≠ i := fun h ↦ hwa (by subst h; exact hlj.symm)
      have hji1 : j ≠ i + 1 := fun h ↦ hwb (by subst h; exact hlj.symm)
      rcases lt_or_gt_of_ne hji with hlt | hgt'
      · have hwa_lt : bbfLt π θ x w a := by
          rw [← hlj]
          exact List.pairwise_iff_getElem.mp hpw j i hj (Nat.lt_of_succ_lt hi) hlt
        exact bbfLt_asymm hBBF haF hwF haw_lt hwa_lt
      · have hi1j : i + 1 < j := by omega
        have hbw_lt : bbfLt π θ x b w := by
          rw [← hlj]
          exact List.pairwise_iff_getElem.mp hpw (i + 1) j hi hj hi1j
        exact bbfLt_asymm hBBF hwF hbF hwb_lt hbw_lt
    exact List.isChain_iff_getElem.mpr hconsec
  obtain ⟨α, hα⟩ := exists_walk_of_chain_adj hadj_x_head hadj_last_z hempty hchain
  exact ⟨α, fun v hv ↦ (hα v hv).imp_right (Or.imp_right (hmemlF v).mp)⟩

/-- For any BBF projection system `Metric.IsBBFProjection θ π` on a nonempty index type `ι` and
any threshold `K ≥ 5 * θ`, the projection graph `Metric.projectionGraph π K` is connected. -/
theorem IsBBFProjection.connected_projectionGraph (hBBF : IsBBFProjection θ π) [Nonempty ι]
    {K : ℝ} (hK : 5 * θ ≤ K) : (projectionGraph π K).Connected :=
  ⟨fun x z ↦ let ⟨α, _⟩ := exists_canonical_walk_projectionGraph hBBF hK x z; ⟨α⟩⟩

private lemma bbfDist_eq_dist_of_singleton' (p_proj : ∀ i : ι, ι → X i)
    (hπ_eq : ∀ ⦃i j : ι⦄, i ≠ j → π i j = {p_proj i j})
    {y x z : ι} (hxy : x ≠ y) (hzy : z ≠ y) :
    bbfDist π y x z = dist (p_proj y x) (p_proj y z) := by
  rw [bbfDist_def, hπ_eq hxy.symm, hπ_eq hzy.symm]
  refine le_antisymm ?_ (Metric.dist_le_diam_of_mem
    ((Bornology.isBounded_singleton (x := p_proj y x)).union
      (Bornology.isBounded_singleton (x := p_proj y z)))
    (Or.inl rfl) (Or.inr rfl))
  refine Metric.diam_le_of_forall_dist_le dist_nonneg fun a ha b hb ↦ ?_
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · simp [dist_nonneg]
  · exact le_rfl
  · rw [dist_comm]
  · simp [dist_nonneg]

private lemma exists_walk_le_two_of_gt_bbfDist (hBBF : IsBBFProjection θ π)
    (p_proj : ∀ i : ι, ι → X i) (hπ_eq : ∀ ⦃i j : ι⦄, i ≠ j → π i j = {p_proj i j})
    (hstrong : ∀ ⦃x y z : ι⦄, x ≠ y → y ≠ z → x ≠ z →
      θ < bbfDist π y x z → p_proj x y = p_proj x z)
    {K : ℝ} (hK : 5 * θ ≤ K) {x y z : ι} (hyx : y ≠ x)
    (hgt : θ < bbfDist π y x z) (w : (projectionGraph π K).Walk x z) :
    ∃ u ∈ w.support, ∃ p : (projectionGraph π K).Walk u y, p.length ≤ 2 := by
  classical
  by_cases hy : y ∈ w.support
  · exact ⟨y, hy, .nil, Nat.zero_le 2⟩
  have hne_y : ∀ k ≤ w.length, w.getVert k ≠ y := fun k _ h ↦
    hy (h ▸ w.getVert_mem_support k)
  have hex : ∃ k : ℕ, k ≤ w.length ∧ θ < bbfDist π y x (w.getVert k) :=
    ⟨w.length, le_rfl, by simpa only [SimpleGraph.Walk.getVert_length] using hgt⟩
  let s : ℕ := Nat.find hex
  have hs : s ≤ w.length ∧ θ < bbfDist π y x (w.getVert s) := Nat.find_spec hex
  have hs_min : ∀ t < s, t ≤ w.length → bbfDist π y x (w.getVert t) ≤ θ := fun t ht htl ↦
    not_lt.mp fun hlt ↦ Nat.find_min hex ht ⟨htl, hlt⟩
  have hs_pos : 0 < s := by
    refine Nat.pos_of_ne_zero fun hs0 ↦ ?_
    have h0 := hs.2
    rw [hs0, SimpleGraph.Walk.getVert_zero,
      bbfDist_eq_dist_of_singleton' p_proj hπ_eq hyx.symm hyx.symm, dist_self] at h0
    linarith [hBBF.theta_pos]
  let v_prev : ι := w.getVert (s - 1)
  let v_s : ι := w.getVert s
  have hv_prev_ne_y : v_prev ≠ y := hne_y (s - 1) (by omega)
  have hv_s_ne_y : v_s ≠ y := hne_y s hs.1
  have hadj_s : (projectionGraph π K).Adj v_prev v_s := by
    have h := w.adj_getVert_succ (by omega : s - 1 < w.length)
    rwa [show s - 1 + 1 = s by omega] at h
  have h_prev_le : bbfDist π y x v_prev ≤ θ := hs_min (s - 1) (by omega) (by omega)
  have h_s_gt : θ < bbfDist π y x v_s := hs.2
  have hsubA : ∀ u ∈ bbfInterval π K v_s y,
      u ≠ v_prev ∧ bbfDist π u v_prev y ≤ θ := by
    intro u hu
    have hgt_u : θ < bbfDist π u y v_s := by
      rw [bbfDist_comm π u y v_s]; linarith [hu.2.2.2, hBBF.theta_pos]
    have hp_y : p_proj y u = p_proj y v_s :=
      hstrong hu.2.2.1.symm hu.2.1 hu.1.symm hgt_u
    have h_yu_gt : θ < bbfDist π y x u := by
      rw [bbfDist_eq_dist_of_singleton' p_proj hπ_eq hyx.symm hu.2.2.1, hp_y,
        ← bbfDist_eq_dist_of_singleton' p_proj hπ_eq hyx.symm hv_s_ne_y]
      exact h_s_gt
    have hu_prev : u ≠ v_prev := by
      rintro rfl; linarith
    refine ⟨hu_prev, by_contra fun hnot ↦ ?_⟩
    push Not at hnot
    have hgt_up : θ < bbfDist π u y v_prev := by rwa [bbfDist_comm π u y v_prev]
    have hp_y' : p_proj y u = p_proj y v_prev :=
      hstrong hu.2.2.1.symm hu_prev hv_prev_ne_y.symm hgt_up
    have h_eq : bbfDist π y x v_prev = bbfDist π y x v_s := by
      rw [bbfDist_eq_dist_of_singleton' p_proj hπ_eq hyx.symm hv_prev_ne_y,
        bbfDist_eq_dist_of_singleton' p_proj hπ_eq hyx.symm hv_s_ne_y, ← hp_y', hp_y]
    linarith
  have hsubB : ∀ w₁ ∈ bbfInterval π K v_s y, ∀ w₂ ∈ bbfInterval π K v_s y, w₁ = w₂ := by
    intro w₁ hw₁ w₂ hw₂
    by_contra hw12
    have h3K : 3 * θ ≤ K := by linarith [hBBF.theta_pos]
    have hw₁3 : w₁ ∈ bbfInterval π (3 * θ) v_s y := bbfInterval_anti h3K v_s y hw₁
    have hw₂3 : w₂ ∈ bbfInterval π (3 * θ) v_s y := bbfInterval_anti h3K v_s y hw₂
    wlog hlt12 : bbfLt π θ v_s w₁ w₂ generalizing w₁ w₂
    · exact this w₂ hw₂ w₁ hw₁ (Ne.symm hw12) hw₂3 hw₁3
        ((bbfLt_total hBBF hw₁3 hw₂3 hw12).resolve_left hlt12)
    have hprops := bbfLt_props hBBF hw₁3 hw₂3 hlt12
    have hp_w2 : p_proj w₂ w₁ = p_proj w₂ v_s := by
      refine hstrong (Ne.symm hw12) hw₁.2.1 hw₂.2.1 ?_
      rw [bbfDist_comm π w₁ w₂ v_s]; linarith [hBBF.theta_pos, hprops.2.2.2]
    have hp_w1 : p_proj w₁ w₂ = p_proj w₁ y :=
      hstrong hw12 hw₂.2.2.1 hw₁.2.2.1 (by linarith [hBBF.theta_pos, hprops.2.1])
    obtain ⟨hw₁_prev, _⟩ := hsubA w₁ hw₁
    obtain ⟨hw₂_prev, hw₂_le⟩ := hsubA w₂ hw₂
    have hw2_w1y : K < bbfDist π w₂ w₁ y := by
      rw [bbfDist_eq_dist_of_singleton' p_proj hπ_eq hw12 hw₂.2.2.1.symm, hp_w2,
        ← bbfDist_eq_dist_of_singleton' p_proj hπ_eq hw₂.2.1.symm hw₂.2.2.1.symm]
      exact hw₂.2.2.2
    have htri := hBBF.bbfDist_le_add hw12 hw₂_prev.symm hw₂.2.2.1.symm
    have hw2_w1p : θ < bbfDist π w₂ w₁ v_prev := by linarith [hBBF.theta_pos]
    have hp_w1' : p_proj w₁ w₂ = p_proj w₁ v_prev :=
      hstrong hw12 hw₂_prev hw₁_prev hw2_w1p
    have hw1_py : p_proj w₁ v_prev = p_proj w₁ y := hp_w1'.symm.trans hp_w1
    have hw1_eq : bbfDist π w₁ v_s y = bbfDist π w₁ v_prev v_s := by
      rw [bbfDist_eq_dist_of_singleton' p_proj hπ_eq hw₁.2.1.symm hw₁.2.2.1.symm,
        bbfDist_eq_dist_of_singleton' p_proj hπ_eq hw₁_prev.symm hw₁.2.1.symm,
        ← hw1_py, dist_comm]
    have hadj_le := (projectionGraph_adj_iff_forall.mp hadj_s).2 w₁ hw₁_prev hw₁.2.1
    linarith [hw₁.2.2.2]
  refine ⟨v_s, w.getVert_mem_support s, ?_⟩
  by_cases hem : bbfInterval π K v_s y = ∅
  · have hadj : (projectionGraph π K).Adj v_s y :=
      projectionGraph_adj_iff.mpr ⟨hv_s_ne_y, hem⟩
    exact ⟨SimpleGraph.Walk.cons hadj .nil, by simp⟩
  · obtain ⟨w₀, hw₀⟩ := Set.nonempty_iff_ne_empty.mpr hem
    have hadj1 : (projectionGraph π K).Adj v_s w₀ := by
      rw [projectionGraph_adj_iff_forall]
      refine ⟨hw₀.2.1.symm, fun u huv huw ↦ by_contra fun hnot ↦ ?_⟩
      push Not at hnot
      by_cases huy : u = y
      · rw [huy] at hnot
        have hp_y : p_proj y w₀ = p_proj y v_s :=
          hstrong hw₀.2.2.1.symm hw₀.2.1 hv_s_ne_y.symm
            (by rw [bbfDist_comm π w₀ y v_s]; linarith [hw₀.2.2.2, hBBF.theta_pos])
        rw [bbfDist_eq_dist_of_singleton' p_proj hπ_eq hv_s_ne_y hw₀.2.2.1, hp_y, dist_self] at hnot
        linarith [hBBF.theta_pos]
      · have hp_w0 : p_proj w₀ u = p_proj w₀ v_s :=
          hstrong huw.symm huv hw₀.2.1
            (by rw [bbfDist_comm π u w₀ v_s]; linarith [hBBF.theta_pos])
        have hw0_uy : θ < bbfDist π w₀ u y := by
          rw [bbfDist_eq_dist_of_singleton' p_proj hπ_eq huw hw₀.2.2.1.symm, hp_w0,
            ← bbfDist_eq_dist_of_singleton' p_proj hπ_eq hw₀.2.1.symm hw₀.2.2.1.symm]
          linarith [hw₀.2.2.2, hBBF.theta_pos]
        have hp_u : p_proj u w₀ = p_proj u y :=
          hstrong huw hw₀.2.2.1 huy hw0_uy
        have hu_mem : u ∈ bbfInterval π K v_s y := by
          refine ⟨hv_s_ne_y, huv, huy, ?_⟩
          rw [bbfDist_eq_dist_of_singleton' p_proj hπ_eq huv.symm (Ne.symm huy), ← hp_u,
            ← bbfDist_eq_dist_of_singleton' p_proj hπ_eq huv.symm huw.symm]
          exact hnot
        exact huw (hsubB u hu_mem w₀ hw₀)
    have hadj2 : (projectionGraph π K).Adj w₀ y := by
      rw [projectionGraph_adj_iff_forall]
      refine ⟨hw₀.2.2.1, fun u huw huy ↦ by_contra fun hnot ↦ ?_⟩
      push Not at hnot
      by_cases huv : u = v_s
      · rw [huv] at hnot
        have hp_v : p_proj v_s w₀ = p_proj v_s y :=
          hstrong hw₀.2.1.symm hw₀.2.2.1 hv_s_ne_y (by linarith [hw₀.2.2.2, hBBF.theta_pos])
        rw [bbfDist_eq_dist_of_singleton' p_proj hπ_eq hw₀.2.1 hv_s_ne_y.symm,
          hp_v, dist_self] at hnot
        linarith [hBBF.theta_pos]
      · have hp_w0 : p_proj w₀ u = p_proj w₀ y :=
          hstrong huw.symm huy hw₀.2.2.1 (by linarith [hBBF.theta_pos])
        have hw0_vu : θ < bbfDist π w₀ v_s u := by
          rw [bbfDist_eq_dist_of_singleton' p_proj hπ_eq hw₀.2.1.symm huw, hp_w0,
            ← bbfDist_eq_dist_of_singleton' p_proj hπ_eq hw₀.2.1.symm hw₀.2.2.1.symm]
          linarith [hw₀.2.2.2, hBBF.theta_pos]
        have hp_u : p_proj u w₀ = p_proj u v_s :=
          hstrong huw hw₀.2.1 huv (by rw [bbfDist_comm π w₀ u v_s]; exact hw0_vu)
        have hu_mem : u ∈ bbfInterval π K v_s y := by
          refine ⟨hv_s_ne_y, huv, huy, ?_⟩
          rw [bbfDist_eq_dist_of_singleton' p_proj hπ_eq (Ne.symm huv) huy.symm, ← hp_u,
            ← bbfDist_eq_dist_of_singleton' p_proj hπ_eq huw.symm huy.symm]
          exact hnot
        exact huw (hsubB u hu_mem w₀ hw₀)
    exact ⟨SimpleGraph.Walk.cons hadj1 (.cons hadj2 .nil), by simp⟩

/-- **Strong-BBF Manning bottleneck criterion**: for any singleton-valued BBF projection system
satisfying exact strong Behrstock (`θ < d_y^π(x, z) → p_proj x y = p_proj x z`) and threshold
`5 * θ ≤ K`, every pair of vertices `x, z` in `Metric.projectionGraph π K` is joined by a walk `α`
such that every walk `w` from `x` to `z` has a vertex connected to every vertex of `α` by a walk of
length at most `2`. -/
theorem IsBBFProjection.exists_bottleneck_walk_projectionGraph (hBBF : IsBBFProjection θ π)
    (p_proj : ∀ i : ι, ι → X i) (hπ_eq : ∀ ⦃i j : ι⦄, i ≠ j → π i j = {p_proj i j})
    (hstrong : ∀ ⦃x y z : ι⦄, x ≠ y → y ≠ z → x ≠ z →
      θ < bbfDist π y x z → p_proj x y = p_proj x z)
    {K : ℝ} (hK : 5 * θ ≤ K) (x z : ι) :
    ∃ α : (projectionGraph π K).Walk x z,
      ∀ v ∈ α.support, ∀ w : (projectionGraph π K).Walk x z,
        ∃ u ∈ w.support, ∃ p : (projectionGraph π K).Walk u v, p.length ≤ 2 := by
  obtain ⟨α, hα⟩ := exists_canonical_walk_projectionGraph hBBF hK x z
  refine ⟨α, fun v hv w ↦ ?_⟩
  rcases hα v hv with rfl | rfl | hvI
  · exact ⟨v, w.start_mem_support, .nil, Nat.zero_le 2⟩
  · exact ⟨v, w.end_mem_support, .nil, Nat.zero_le 2⟩
  · exact exists_walk_le_two_of_gt_bbfDist hBBF p_proj hπ_eq hstrong hK
      hvI.2.1 (by linarith [hvI.2.2.2, hBBF.theta_pos]) w

end BBFOrderAndConnectivity

/-! ### Singleton-Projection Single-Piece and Sum Lower Bounds -/

section SingletonLowerBounds

variable {ι : Type*} {X : ι → Type*} [∀ i, MetricSpace (X i)]

private lemma diam_singleton_union_singleton {M : Type*} [PseudoMetricSpace M] (a b : M) :
    Metric.diam ({a} ∪ {b} : Set M) = dist a b := by
  refine le_antisymm ?_ (Metric.dist_le_diam_of_mem
    ((Bornology.isBounded_singleton (x := a)).union (Bornology.isBounded_singleton (x := b)))
    (Or.inl rfl) (Or.inr rfl))
  refine Metric.diam_le_of_forall_dist_le dist_nonneg fun x hx y hy ↦ ?_
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · simp [dist_nonneg]
  · exact le_rfl
  · rw [dist_comm]
  · simp [dist_nonneg]

private lemma bbfDist_eq_dist_of_singleton {π : ∀ i : ι, ι → Set (X i)}
    (p_proj : ∀ i : ι, ι → X i)
    (hπ_eq : ∀ ⦃i j : ι⦄, i ≠ j → π i j = {p_proj i j})
    {y x z : ι} (hxy : x ≠ y) (hzy : z ≠ y) :
    bbfDist π y x z = dist (p_proj y x) (p_proj y z) := by
  rw [bbfDist_def, hπ_eq hxy.symm, hπ_eq hzy.symm, diam_singleton_union_singleton]

/-- Projection of a disjoint-union point `⟨i, p⟩` onto piece `y` using singleton projections
`p_proj`: identity on piece `y`, and `p_proj y i` on pieces `i ≠ y`. -/
noncomputable def projPoint (p_proj : ∀ i : ι, ι → X i) (y : ι) (u : Σ i, X i) : X y := by
  classical exact if h : u.1 = y then h ▸ u.2 else p_proj y u.1

omit [∀ i, MetricSpace (X i)] in
/-- On the target piece `y`, `Metric.projPoint` acts as the identity. -/
@[simp] theorem projPoint_same (p_proj : ∀ i : ι, ι → X i) (y : ι) (p : X y) :
    projPoint p_proj y ⟨y, p⟩ = p := by simp [projPoint]

omit [∀ i, MetricSpace (X i)] in
/-- On any piece `i ≠ y`, `Metric.projPoint` maps every point to `p_proj y i`. -/
@[simp] theorem projPoint_ne (p_proj : ∀ i : ι, ι → X i) {y i : ι} (hi : i ≠ y) (p : X i) :
    projPoint p_proj y ⟨i, p⟩ = p_proj y i := by simp [projPoint, hi]

/-- Single-piece projection lower bound for singleton-valued BBF projections: when `K ≤ L`,
`⟨i, p⟩ ↦ projPoint p_proj y ⟨i, p⟩` is $1$-Lipschitz with respect to the distance on
`Metric.QuasiTreeOfSpaces π K L`. -/
theorem QuasiTreeOfSpaces.dist_projPoint_le_dist_pieceIncl {θ : ℝ}
    {π : ∀ i : ι, ι → Set (X i)} (hBBF : IsBBFProjection θ π) (p_proj : ∀ i : ι, ι → X i)
    (hπ_eq : ∀ ⦃i j : ι⦄, i ≠ j → π i j = {p_proj i j})
    {K L : ℝ} (hK_le_L : K ≤ L) (hL_nn : 0 ≤ L) (hconn : (projectionGraph π K).Connected)
    (y i j : ι) (p : X i) (q : X j) :
    dist (projPoint p_proj y ⟨i, p⟩) (projPoint p_proj y ⟨j, q⟩) ≤
      dist (pieceIncl π K L i p) (pieceIncl π K L j q) := by
  refine le_dist_pieceIncl_of_triangle hBBF.nonempty_proj hconn
    (f := fun u v ↦ dist (projPoint p_proj y u) (projPoint p_proj y v))
    (fun u ↦ by simp) (fun u v w ↦ dist_triangle _ _ _) (fun k r r' ↦ ?_)
    (fun k l hadj r hr s hs ↦ ?_) i j p q
  · by_cases hk : k = y
    · subst hk; simp
    · simp [hk, dist_nonneg]
  · have hkl : k ≠ l := hadj.1
    have hr' : r = p_proj k l := by simpa [hπ_eq hkl] using hr
    have hs' : s = p_proj l k := by simpa [hπ_eq hkl.symm] using hs
    subst hr'; subst hs'
    by_cases hky : k = y
    · subst hky; simp [hkl.symm, hL_nn]
    · by_cases hly : l = y
      · subst hly; simp [hky, hL_nn]
      · simp only [projPoint_ne p_proj hky, projPoint_ne p_proj hly]
        rw [← bbfDist_eq_dist_of_singleton p_proj hπ_eq hky hly]
        exact ((projectionGraph_adj_iff_forall.mp hadj).2 y
          (Ne.symm hky) (Ne.symm hly)).trans hK_le_L

/-! #### Indexed View of `WalkChain` and Sub-Chain Bounds -/

private def walkLen {π : ∀ i : ι, ι → Set (X i)} {K : ℝ} :
    ∀ {u v : Σ i, X i}, QuasiTreeOfSpaces.WalkChain π K u v → ℕ
  | _, _, .single _ _ => 0
  | _, _, .step _ _ _ _ rest => walkLen rest + 1

private def walkPiece {π : ∀ i : ι, ι → Set (X i)} {K : ℝ} :
    ∀ {u v : Σ i, X i}, QuasiTreeOfSpaces.WalkChain π K u v → ℕ → ι
  | _, _, .single (i := i) _ _, _ => i
  | _, _, .step (i := i) _ _ _ _ _, 0 => i
  | _, _, .step _ _ _ _ rest, r + 1 => walkPiece rest r

private def walkIntra {π : ∀ i : ι, ι → Set (X i)} {K : ℝ} :
    ∀ {u v : Σ i, X i}, QuasiTreeOfSpaces.WalkChain π K u v → ℕ → ℝ
  | _, _, .single p q, 0 => dist p q
  | _, _, .single _ _, _ + 1 => 0
  | _, _, .step p (a := a) _ _ _ _, 0 => dist p a
  | _, _, .step _ _ _ _ rest, r + 1 => walkIntra rest r

private def walkEntry {π : ∀ i : ι, ι → Set (X i)} {K : ℝ} :
    ∀ {u v : Σ i, X i}, QuasiTreeOfSpaces.WalkChain π K u v → ℕ → Σ i, X i
  | _, _, .single (i := i) p _, _ => ⟨i, p⟩
  | _, _, .step (i := i) p _ _ _ _, 0 => ⟨i, p⟩
  | _, _, .step _ _ _ _ rest, r + 1 => walkEntry rest r

private def walkExit {π : ∀ i : ι, ι → Set (X i)} {K : ℝ} :
    ∀ {u v : Σ i, X i}, QuasiTreeOfSpaces.WalkChain π K u v → ℕ → Σ i, X i
  | _, _, .single (i := i) _ q, _ => ⟨i, q⟩
  | _, _, .step (i := i) _ (a := a) _ _ _ _, 0 => ⟨i, a⟩
  | _, _, .step _ _ _ _ rest, r + 1 => walkExit rest r

private lemma walkPiece_zero {π : ∀ i : ι, ι → Set (X i)} {K : ℝ} {u v : Σ i, X i}
    (w : QuasiTreeOfSpaces.WalkChain π K u v) : walkPiece w 0 = u.1 := by
  cases w <;> rfl

private lemma walkPiece_len {π : ∀ i : ι, ι → Set (X i)} {K : ℝ} {u v : Σ i, X i}
    (w : QuasiTreeOfSpaces.WalkChain π K u v) : walkPiece w (walkLen w) = v.1 := by
  induction w with
  | single _ _ => rfl
  | step _ _ _ _ rest ih => exact ih

private lemma walkIntra_nonneg {π : ∀ i : ι, ι → Set (X i)} {K : ℝ} {u v : Σ i, X i}
    (w : QuasiTreeOfSpaces.WalkChain π K u v) (r : ℕ) : 0 ≤ walkIntra w r := by
  induction w generalizing r with
  | single p q => cases r <;> simp [walkIntra, dist_nonneg]
  | step p _ _ _ rest ih => cases r <;> [exact dist_nonneg; exact ih _]

private lemma walkCost_eq_sum {π : ∀ i : ι, ι → Set (X i)} {K : ℝ} (L : ℝ)
    {u v : Σ i, X i} (w : QuasiTreeOfSpaces.WalkChain π K u v) :
    w.cost L = (walkLen w : ℝ) * L + ∑ r ∈ Finset.range (walkLen w + 1), walkIntra w r := by
  induction w with
  | single p q => simp [walkLen, walkIntra]
  | step p ha hadj hb rest ih =>
    simp only [QuasiTreeOfSpaces.WalkChain.cost_step, walkLen, ih, Nat.cast_add, Nat.cast_one]
    rw [Finset.sum_range_succ' (fun r ↦ walkIntra (.step p ha hadj hb rest) r)]
    simp only [walkIntra]
    ring

private lemma walkPiece_adj {π : ∀ i : ι, ι → Set (X i)} {K : ℝ} {u v : Σ i, X i}
    (w : QuasiTreeOfSpaces.WalkChain π K u v) {r : ℕ} (hr : r < walkLen w) :
    (projectionGraph π K).Adj (walkPiece w r) (walkPiece w (r + 1)) := by
  induction w generalizing r with
  | single _ _ => simp [walkLen] at hr
  | @step i j p a ha hadj b hb v rest ih =>
    cases r with
    | zero => simpa [walkPiece, walkPiece_zero] using hadj
    | succ r' => exact ih (Nat.succ_lt_succ_iff.mp hr)

private lemma walkEntry_fst {π : ∀ i : ι, ι → Set (X i)} {K : ℝ} {u v : Σ i, X i}
    (w : QuasiTreeOfSpaces.WalkChain π K u v) (r : ℕ) : (walkEntry w r).1 = walkPiece w r := by
  induction w generalizing r with
  | single _ _ => rfl
  | step _ _ _ _ rest ih => cases r <;> [rfl; exact ih _]

private lemma walkExit_fst {π : ∀ i : ι, ι → Set (X i)} {K : ℝ} {u v : Σ i, X i}
    (w : QuasiTreeOfSpaces.WalkChain π K u v) (r : ℕ) : (walkExit w r).1 = walkPiece w r := by
  induction w generalizing r with
  | single _ _ => rfl
  | step _ _ _ _ rest ih => cases r <;> [rfl; exact ih _]

private lemma projPoint_intra_step {π : ∀ i : ι, ι → Set (X i)} {K : ℝ}
    (p_proj : ∀ i : ι, ι → X i) (y : ι) {u v : Σ i, X i}
    (w : QuasiTreeOfSpaces.WalkChain π K u v) {r : ℕ} (hr : r ≤ walkLen w) :
    dist (projPoint p_proj y (walkEntry w r)) (projPoint p_proj y (walkExit w r)) ≤
      walkIntra w r := by
  induction w generalizing r with
  | @single i p q =>
    have hr0 : r = 0 := Nat.eq_zero_of_le_zero hr
    subst hr0
    by_cases hi : i = y
    · subst hi; simp [walkEntry, walkExit, walkIntra]
    · simp [walkEntry, walkExit, walkIntra, hi, dist_nonneg]
  | @step i j p a ha hadj b hb v rest ih =>
    cases r with
    | zero =>
      by_cases hi : i = y
      · subst hi; simp [walkEntry, walkExit, walkIntra]
      · simp [walkEntry, walkExit, walkIntra, hi, dist_nonneg]
    | succ r' => exact ih (Nat.le_of_succ_le_succ hr)

private lemma projPoint_jump_step {π : ∀ i : ι, ι → Set (X i)} {K L : ℝ}
    (p_proj : ∀ i : ι, ι → X i)
    (hπ_eq : ∀ ⦃i j : ι⦄, i ≠ j → π i j = {p_proj i j})
    (hK_le_L : K ≤ L) (hL_nn : 0 ≤ L) (y : ι) {u v : Σ i, X i}
    (w : QuasiTreeOfSpaces.WalkChain π K u v) {r : ℕ} (hr : r < walkLen w) :
    dist (projPoint p_proj y (walkExit w r)) (projPoint p_proj y (walkEntry w (r + 1))) ≤ L := by
  induction w generalizing r with
  | single _ _ => simp [walkLen] at hr
  | @step i j p a ha hadj b hb v rest ih =>
    cases r with
    | zero =>
      have hij : i ≠ j := hadj.1
      have ha' : a = p_proj i j := by simpa [hπ_eq hij] using ha
      have hb' : b = p_proj j i := by simpa [hπ_eq hij.symm] using hb
      have hentry : walkEntry rest 0 = ⟨j, b⟩ := by cases rest <;> rfl
      simp only [walkExit, walkEntry, hentry, ha', hb']
      by_cases hiy : i = y
      · subst hiy; simp [hij.symm, hL_nn]
      · by_cases hjy : j = y
        · subst hjy; simp [hiy, hL_nn]
        · simp only [projPoint_ne p_proj hiy, projPoint_ne p_proj hjy]
          rw [← bbfDist_eq_dist_of_singleton p_proj hπ_eq hiy hjy]
          exact ((projectionGraph_adj_iff_forall.mp hadj).2 y
            (Ne.symm hiy) (Ne.symm hjy)).trans hK_le_L
    | succ r' => exact ih (Nat.succ_lt_succ_iff.mp hr)

private lemma dist_projPoint_subchain_le {π : ∀ i : ι, ι → Set (X i)} {K L : ℝ}
    (p_proj : ∀ i : ι, ι → X i)
    (hπ_eq : ∀ ⦃i j : ι⦄, i ≠ j → π i j = {p_proj i j})
    (hK_le_L : K ≤ L) (hL_nn : 0 ≤ L) (y : ι) {u v : Σ i, X i}
    (w : QuasiTreeOfSpaces.WalkChain π K u v) {s t : ℕ} (hst : s < t) (ht : t ≤ walkLen w) :
    dist (projPoint p_proj y (walkExit w s)) (projPoint p_proj y (walkEntry w t)) ≤
      ((t - s : ℕ) : ℝ) * L + ∑ r ∈ Finset.Ioo s t, walkIntra w r := by
  obtain ⟨k, rfl⟩ : ∃ k, t = s + (k + 1) := ⟨t - s - 1, by omega⟩
  induction k with
  | zero =>
    have h1 := projPoint_jump_step p_proj hπ_eq hK_le_L hL_nn y w (r := s) (by omega)
    have hIoo : Finset.Ioo s (s + 1) = ∅ := by
      ext r; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]; omega
    simpa [Nat.add_sub_cancel_left, hIoo] using h1
  | succ k ih =>
    have hprev := ih (by omega) (by omega)
    have hintra := projPoint_intra_step p_proj y w (r := s + (k + 1)) (by omega)
    have hjump :=
      projPoint_jump_step p_proj hπ_eq hK_le_L hL_nn y w (r := s + (k + 1)) (by omega)
    have hadd : s + (k + 1) + 1 = s + (k + 1 + 1) := by omega
    rw [hadd] at hjump
    have htri := dist_triangle4
      (projPoint p_proj y (walkExit w s))
      (projPoint p_proj y (walkEntry w (s + (k + 1))))
      (projPoint p_proj y (walkExit w (s + (k + 1))))
      (projPoint p_proj y (walkEntry w (s + (k + 1 + 1))))
    have hIoo : Finset.Ioo s (s + (k + 1 + 1)) =
        insert (s + (k + 1)) (Finset.Ioo s (s + (k + 1))) := by
      ext r; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
    have hnotMem : s + (k + 1) ∉ Finset.Ioo s (s + (k + 1)) := by simp
    rw [hIoo, Finset.sum_insert hnotMem]
    have hsub1 : ((s + (k + 1 + 1) - s : ℕ) : ℝ) = ((s + (k + 1) - s : ℕ) : ℝ) + 1 := by
      rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]; push_cast; ring
    rw [hsub1]
    linarith

private lemma bbfDist_walkPiece_le_subcost {π : ∀ i : ι, ι → Set (X i)} {K L : ℝ}
    (p_proj : ∀ i : ι, ι → X i)
    (hπ_eq : ∀ ⦃i j : ι⦄, i ≠ j → π i j = {p_proj i j})
    (hK_le_L : K ≤ L) (hL_nn : 0 ≤ L) (y : ι) {u v : Σ i, X i}
    (w : QuasiTreeOfSpaces.WalkChain π K u v) {s t : ℕ} (hst : s < t) (ht : t ≤ walkLen w)
    (hs_ne : walkPiece w s ≠ y) (ht_ne : walkPiece w t ≠ y) :
    bbfDist π y (walkPiece w s) (walkPiece w t) ≤
      ((t - s : ℕ) : ℝ) * L + ∑ r ∈ Finset.Ioo s t, walkIntra w r := by
  have h1 := dist_projPoint_subchain_le p_proj hπ_eq hK_le_L hL_nn y w hst ht
  have hs' : projPoint p_proj y (walkExit w s) = p_proj y (walkPiece w s) := by
    have hfst : (walkExit w s).1 = walkPiece w s := walkExit_fst w s
    rcases heq : walkExit w s with ⟨i, a⟩
    have hi : i = walkPiece w s := by rw [← hfst, heq]
    subst hi; exact projPoint_ne p_proj hs_ne a
  have ht' : projPoint p_proj y (walkEntry w t) = p_proj y (walkPiece w t) := by
    have hfst : (walkEntry w t).1 = walkPiece w t := walkEntry_fst w t
    rcases heq : walkEntry w t with ⟨i, a⟩
    have hi : i = walkPiece w t := by rw [← hfst, heq]
    subst hi; exact projPoint_ne p_proj ht_ne a
  rw [hs', ht', ← bbfDist_eq_dist_of_singleton p_proj hπ_eq hs_ne ht_ne] at h1
  exact h1

/-- BBF distance-formula sum lower bound for singleton-valued BBF projections: when `5 * θ ≤ K`
and `K ≤ L`, the sum of projection distances `bbfDist π y x z` over
`y ∈ bbfInterval π (K + 4 * θ) x z` is bounded above by
`4 * dist (pieceIncl π K L x p) (pieceIncl π K L z q)`. -/
theorem QuasiTreeOfSpaces.sum_bbfDist_le_four_mul_dist {θ : ℝ}
    {π : ∀ i : ι, ι → Set (X i)} (hBBF : IsBBFProjection θ π) (p_proj : ∀ i : ι, ι → X i)
    (hπ_eq : ∀ ⦃i j : ι⦄, i ≠ j → π i j = {p_proj i j})
    {K L : ℝ} (hK : 5 * θ ≤ K) (hK_le_L : K ≤ L) (hconn : (projectionGraph π K).Connected)
    (x z : ι) (p : X x) (q : X z) :
    ∑ y ∈ (hBBF.finite_bbfInterval (by linarith [hBBF.theta_pos] : θ ≤ K + 4 * θ)
        x z).toFinset, bbfDist π y x z ≤
      4 * dist (pieceIncl π K L x p) (pieceIncl π K L z q) := by
  classical
  have hθ : 0 < θ := hBBF.theta_pos
  have hL_nn : 0 ≤ L := by linarith
  let F : Finset ι :=
    (hBBF.finite_bbfInterval (by linarith : θ ≤ K + 4 * θ) x z).toFinset
  have hmemF (y : ι) : y ∈ F ↔ y ∈ bbfInterval π (K + 4 * θ) x z := by simp [F]
  have hF_sub_3 (y : ι) (hy : y ∈ F) : y ∈ bbfInterval π (3 * θ) x z := by
    have hy' := (hmemF y).mp hy
    exact ⟨hy'.1, hy'.2.1, hy'.2.2.1, by linarith [hy'.2.2.2]⟩
  suffices hwalk : ∀ w : WalkChain π K ⟨x, p⟩ ⟨z, q⟩,
      (∑ y ∈ F, bbfDist π y x z) / 4 ≤ w.cost L by
    have hle := le_dist_pieceIncl_of_walkChain hBBF.nonempty_proj hconn hwalk
    linarith
  intro w
  let S (y : ι) : Finset ℕ :=
    (Finset.range (walkLen w + 1)).filter
      fun r ↦ walkPiece w r ≠ y ∧ bbfDist π y x (walkPiece w r) ≤ 2 * θ
  have hSne (y : ι) (hy : y ∈ F) : (S y).Nonempty := by
    have hy' := (hmemF y).mp hy
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), ?_, ?_⟩⟩
    · rw [walkPiece_zero]; exact hy'.2.1.symm
    · rw [walkPiece_zero]; linarith [hBBF.bbfDist_self_le hy'.2.1.symm]
  let sIdx (y : ι) : ℕ := if hy : y ∈ F then (S y).max' (hSne y hy) else 0
  have hs_mem (y : ι) (hy : y ∈ F) : sIdx y ∈ S y := by
    simp only [sIdx, hy, ↓reduceDIte]; exact Finset.max'_mem _ _
  have hs_le_len (y : ι) (hy : y ∈ F) : sIdx y ≤ walkLen w :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (hs_mem y hy)).1)
  have hs_ne (y : ι) (hy : y ∈ F) : walkPiece w (sIdx y) ≠ y :=
    (Finset.mem_filter.mp (hs_mem y hy)).2.1
  have hs_dist (y : ι) (hy : y ∈ F) : bbfDist π y x (walkPiece w (sIdx y)) ≤ 2 * θ :=
    (Finset.mem_filter.mp (hs_mem y hy)).2.2
  have hs_max (y : ι) (hy : y ∈ F) {r : ℕ} (hr : r ≤ walkLen w)
      (hr_ne : walkPiece w r ≠ y) (hr_d : bbfDist π y x (walkPiece w r) ≤ 2 * θ) :
      r ≤ sIdx y := by
    simp only [sIdx, hy, ↓reduceDIte]
    exact Finset.le_max' (S y) r
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hr), hr_ne, hr_d⟩)
  have hs_lt_len (y : ι) (hy : y ∈ F) : sIdx y < walkLen w := by
    have hy' := (hmemF y).mp hy
    refine lt_of_le_of_ne (hs_le_len y hy) fun heq ↦ ?_
    have hd := hs_dist y hy
    rw [heq, walkPiece_len] at hd
    linarith [hy'.2.2.2]
  let T (y : ι) : Finset ℕ :=
    (Finset.range (walkLen w + 1)).filter
      fun r ↦ sIdx y < r ∧ walkPiece w r ≠ y ∧ bbfDist π y (walkPiece w r) z ≤ 2 * θ
  have hTne (y : ι) (hy : y ∈ F) : (T y).Nonempty := by
    have hy' := (hmemF y).mp hy
    refine ⟨walkLen w, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _),
      hs_lt_len y hy, ?_, ?_⟩⟩
    · rw [walkPiece_len]; exact hy'.2.2.1.symm
    · rw [walkPiece_len]; linarith [hBBF.bbfDist_self_le hy'.2.2.1.symm]
  let tIdx (y : ι) : ℕ := if hy : y ∈ F then (T y).min' (hTne y hy) else 0
  have ht_mem (y : ι) (hy : y ∈ F) : tIdx y ∈ T y := by
    simp only [tIdx, hy, ↓reduceDIte]; exact Finset.min'_mem _ _
  have ht_le_len (y : ι) (hy : y ∈ F) : tIdx y ≤ walkLen w :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (ht_mem y hy)).1)
  have hs_lt_t (y : ι) (hy : y ∈ F) : sIdx y < tIdx y :=
    (Finset.mem_filter.mp (ht_mem y hy)).2.1
  have ht_ne (y : ι) (hy : y ∈ F) : walkPiece w (tIdx y) ≠ y :=
    (Finset.mem_filter.mp (ht_mem y hy)).2.2.1
  have ht_dist (y : ι) (hy : y ∈ F) : bbfDist π y (walkPiece w (tIdx y)) z ≤ 2 * θ :=
    (Finset.mem_filter.mp (ht_mem y hy)).2.2.2
  have ht_min (y : ι) (hy : y ∈ F) {r : ℕ} (hr : r ≤ walkLen w) (hsr : sIdx y < r)
      (hr_ne : walkPiece w r ≠ y) (hr_d : bbfDist π y (walkPiece w r) z ≤ 2 * θ) :
      tIdx y ≤ r := by
    simp only [tIdx, hy, ↓reduceDIte]
    exact Finset.min'_le (T y) r
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hr), hsr, hr_ne, hr_d⟩)
  have hs2_le_t (y : ι) (hy : y ∈ F) : sIdx y + 2 ≤ tIdx y := by
    have hy' := (hmemF y).mp hy
    by_contra! hlt
    have heq : tIdx y = sIdx y + 1 := by have := hs_lt_t y hy; omega
    have hadj := walkPiece_adj w (r := sIdx y) (hs_lt_len y hy)
    have hstep : bbfDist π y (walkPiece w (sIdx y)) (walkPiece w (tIdx y)) ≤ K := by
      rw [heq]
      exact (projectionGraph_adj_iff_forall.mp hadj).2 y (Ne.symm (hs_ne y hy))
        (Ne.symm (by rw [← heq]; exact ht_ne y hy))
    have htri1 := hBBF.bbfDist_le_add hy'.2.1.symm (hs_ne y hy) hy'.2.2.1.symm
    have htri2 := hBBF.bbfDist_le_add (hs_ne y hy) (ht_ne y hy) hy'.2.2.1.symm
    linarith [hs_dist y hy, ht_dist y hy, hy'.2.2.2]
  have hord (y₁ y₂ : ι) (hy₁ : y₁ ∈ F) (hy₂ : y₂ ∈ F)
      (hlt : bbfLt π θ x y₁ y₂) : tIdx y₁ - 1 ≤ sIdx y₂ := by
    have hy₁3 := hF_sub_3 y₁ hy₁
    have hy₂3 := hF_sub_3 y₂ hy₂
    have hp := bbfLt_props hBBF hy₁3 hy₂3 hlt
    let r : ℕ := tIdx y₁ - 1
    have hsr : sIdx y₁ < r := by have := hs2_le_t y₁ hy₁; omega
    have hrt : r < tIdx y₁ := by have := hs2_le_t y₁ hy₁; omega
    have hr_le : r ≤ walkLen w := le_trans hrt.le (ht_le_len y₁ hy₁)
    let u : ι := walkPiece w r
    by_cases huy₁ : u = y₁
    · refine hs_max y₂ hy₂ hr_le ?_ ?_
      · change u ≠ y₂; rw [huy₁]; exact hlt.1
      · change bbfDist π y₂ x u ≤ 2 * θ; rw [huy₁]; linarith [hp.1]
    · have hu_gt_z : 2 * θ < bbfDist π y₁ u z := by
        by_contra! hle
        exact hrt.not_ge (ht_min y₁ hy₁ hr_le hsr huy₁ hle)
      have huy₂ : u ≠ y₂ := by
        rintro rfl
        linarith [hp.2.2.1]
      have hy₁_uy₂ : θ < bbfDist π y₁ u y₂ := by
        have htri := hBBF.bbfDist_le_add huy₁ hlt.1.symm hy₁3.2.2.1.symm
        linarith [hp.2.2.1]
      have hy₂_y₁u : bbfDist π y₂ y₁ u ≤ θ :=
        hBBF.behrstock_of_gt hlt.1.symm (Ne.symm huy₁) (Ne.symm huy₂)
          (bbfDist_comm π y₁ u y₂ ▸ hy₁_uy₂)
      have hy₂_xu : bbfDist π y₂ x u ≤ 2 * θ := by
        have htri := hBBF.bbfDist_le_add hy₂3.2.1.symm hlt.1 huy₂
        linarith [hp.1]
      exact hs_max y₂ hy₂ hr_le huy₂ hy₂_xu
  have hdisj : Set.PairwiseDisjoint (F : Set ι) fun y ↦ Finset.Ioo (sIdx y) (tIdx y) := by
    intro y₁ hy₁ y₂ hy₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro r hr₁ hr₂
    simp only [Finset.mem_Ioo] at hr₁ hr₂
    rcases bbfLt_total hBBF (hF_sub_3 y₁ hy₁) (hF_sub_3 y₂ hy₂) hne with hlt | hlt
    · have := hord y₁ y₂ hy₁ hy₂ hlt; omega
    · have := hord y₂ y₁ hy₂ hy₁ hlt; omega
  have hterm (y : ι) (hy : y ∈ F) :
      bbfDist π y x z / 4 ≤
        ((Finset.Ioo (sIdx y) (tIdx y)).card : ℝ) * L +
          ∑ r ∈ Finset.Ioo (sIdx y) (tIdx y), walkIntra w r := by
    have hy' := (hmemF y).mp hy
    have hsub := bbfDist_walkPiece_le_subcost p_proj hπ_eq hK_le_L hL_nn y w
      (hs_lt_t y hy) (ht_le_len y hy) (hs_ne y hy) (ht_ne y hy)
    have htri1 := hBBF.bbfDist_le_add hy'.2.1.symm (hs_ne y hy) hy'.2.2.1.symm
    have htri2 := hBBF.bbfDist_le_add (hs_ne y hy) (ht_ne y hy) hy'.2.2.1.symm
    have hgap : bbfDist π y x z - 4 * θ ≤
        ((tIdx y - sIdx y : ℕ) : ℝ) * L +
          ∑ r ∈ Finset.Ioo (sIdx y) (tIdx y), walkIntra w r := by
      linarith [hs_dist y hy, ht_dist y hy]
    have hhalf : bbfDist π y x z / 2 ≤ bbfDist π y x z - 4 * θ := by linarith [hy'.2.2.2]
    have hcard : (Finset.Ioo (sIdx y) (tIdx y)).card = tIdx y - 1 - sIdx y := by
      rw [Nat.card_Ioo]; omega
    have hts_le : tIdx y - sIdx y ≤ 2 * (Finset.Ioo (sIdx y) (tIdx y)).card := by
      rw [hcard]; have := hs2_le_t y hy; omega
    have hts_leR :
        ((tIdx y - sIdx y : ℕ) : ℝ) ≤ 2 * ((Finset.Ioo (sIdx y) (tIdx y)).card : ℝ) := by
      exact_mod_cast hts_le
    have hsum_nn : 0 ≤ ∑ r ∈ Finset.Ioo (sIdx y) (tIdx y), walkIntra w r :=
      Finset.sum_nonneg fun r _ ↦ walkIntra_nonneg w r
    nlinarith
  have hsum_step : (∑ y ∈ F, bbfDist π y x z) / 4 ≤
      (∑ y ∈ F, ((Finset.Ioo (sIdx y) (tIdx y)).card : ℝ) * L) +
        ∑ y ∈ F, ∑ r ∈ Finset.Ioo (sIdx y) (tIdx y), walkIntra w r := by
    simp_rw [div_eq_mul_inv] at hterm ⊢
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun y hy ↦ hterm y hy
  have hbi_sub_len :
      F.biUnion (fun y ↦ Finset.Ioo (sIdx y) (tIdx y)) ⊆ Finset.range (walkLen w) := by
    intro r hr
    obtain ⟨y, hy, hry⟩ := Finset.mem_biUnion.mp hr
    rw [Finset.mem_Ioo] at hry
    exact Finset.mem_range.mpr (lt_of_lt_of_le hry.2 (ht_le_len y hy))
  have hbi_sub_succ : F.biUnion (fun y ↦ Finset.Ioo (sIdx y) (tIdx y)) ⊆
      Finset.range (walkLen w + 1) :=
    hbi_sub_len.trans (Finset.range_mono (Nat.le_succ _))
  have hcard_sum : ∑ y ∈ F, (Finset.Ioo (sIdx y) (tIdx y)).card ≤ walkLen w := by
    rw [← Finset.card_biUnion hdisj]
    exact (Finset.card_le_card hbi_sub_len).trans_eq (Finset.card_range _)
  have hcard_sumR : (∑ y ∈ F, ((Finset.Ioo (sIdx y) (tIdx y)).card : ℝ) * L) ≤
      (walkLen w : ℝ) * L := by
    rw [← Finset.sum_mul, ← Nat.cast_sum]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_sum) hL_nn
  have hintra_sum : (∑ y ∈ F, ∑ r ∈ Finset.Ioo (sIdx y) (tIdx y), walkIntra w r) ≤
      ∑ r ∈ Finset.range (walkLen w + 1), walkIntra w r := by
    rw [← Finset.sum_biUnion hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hbi_sub_succ fun r _ _ ↦ walkIntra_nonneg w r
  rw [walkCost_eq_sum L w]
  linarith

end SingletonLowerBounds

end Metric
