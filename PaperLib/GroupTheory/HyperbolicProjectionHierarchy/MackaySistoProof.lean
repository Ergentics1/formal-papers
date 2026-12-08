module

public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.ConedOffGraph.Defs
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.ConeLinkProjection
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.MetricGraph
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.MetricTree
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.ProjectionLowerBound
import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.UltrametricTree

/-!
# Proof of the Mackay–Sisto Relatively Hyperbolic Blowup Theorem

Given a relatively hyperbolic pair $(G, \{H_k\}_{k \in \kappa})$ with nonempty finite index set
$\kappa$, finite generating sets $S \subseteq G$ and $S_{H,k} \subseteq H_k$, and a
$\delta$-Rips hyperbolic, fine coned-off Cayley graph
$\widehat{\Gamma} = \mathrm{conedOffCayleyGraph}(S, H)$, this module constructs:

1. Canonical singleton-valued Bestvina–Bromberg–Fujiwara projections `msProj` on the unit-edge
   peripheral metric graphs $X_c = \mathrm{MetricGraph}(\mathrm{mulCayley}(S_{H,c.1}))$ indexed by
   peripheral cosets $c \in \Sigma_{k : \kappa} G / H_k$, satisfying Behrstock's inequality,
   exact strong Behrstock, and finiteness via the Bounded Geodesic Image theorem
   (`Group.dist_coneProj_le_of_notMem_geodesic`, `Group.mem_geodesic_of_bgi_lt`).
2. Connected quasi-tree projection graph (via Manning's bottleneck criterion
   `Metric.IsBBFProjection.exists_bottleneck_walk_projectionGraph` and `Metric.UltrametricTree`)
   and geodesic BBF blowup `Metric.QuasiTreeOfSpaces` at threshold $5\theta \le K \le L$ via
   `Metric.IsBBFProjection.connected_projectionGraph` and
   `Metric.QuasiTreeOfSpaces.isGeodesicSpace_of_metricGraph`.
3. A quasi-isometric embedding of $(G, d_S)$ into the $\ell^\infty$-product of the BBF blowup
   and $V(\widehat{\Gamma})$, yielding `Group.exists_mackaySistoHierarchy_nonempty`.

## Main declarations

- `Group.exists_mackaySistoHierarchy_nonempty`
-/

public section

namespace Group
open PaperLib.GroupTheory

section Helpers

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

@[simp] private def inrOption {α β : Type*} : α ⊕ β → Option β
  | .inl _ => none
  | .inr b => some b

private lemma filterMap_inr_nodup {α β : Type*} :
    ∀ {l : List (α ⊕ β)}, l.Nodup → (l.filterMap inrOption).Nodup
  | [], _ => List.nodup_nil
  | .inl _ :: t, h => by
    rw [List.filterMap_cons_none rfl]
    exact filterMap_inr_nodup (List.nodup_cons.mp h).2
  | .inr _ :: _, h => by
    rw [List.nodup_cons] at h
    refine List.nodup_cons.mpr ⟨?_, filterMap_inr_nodup h.2⟩
    intro hb
    obtain ⟨x, hx, hfx⟩ := List.mem_filterMap.mp hb
    cases x with
    | inl _ => cases hfx
    | inr _ =>
      simp only [inrOption, Option.some.injEq] at hfx
      subst hfx
      exact h.1 hx

private lemma length_filterMap_le' {α β : Type*} (f : α → Option β) :
    ∀ l : List α, (l.filterMap f).length ≤ l.length
  | [] => le_rfl
  | a :: t => by
    cases hf : f a with
    | none =>
      rw [List.filterMap_cons_none hf, List.length_cons]
      exact (length_filterMap_le' f t).trans (Nat.le_succ _)
    | some b =>
      rw [List.filterMap_cons_some hf, List.length_cons, List.length_cons]
      exact Nat.succ_le_succ (length_filterMap_le' f t)

private def liftWalkInl {G : Type*} [Group G] {κ : Type*} (S : Set G) (H : κ → Subgroup G) :
    ∀ {a b : G}, (SimpleGraph.mulCayley S).Walk a b →
      (conedOffCayleyGraph S H).Walk (.inl a) (.inl b)
  | _, _, .nil => .nil
  | _, _, .cons hadj w => .cons ((conedOffCayleyGraph_adj_inl_inl S H _ _).mpr
      ((SimpleGraph.mulCayley_adj S _ _).mp hadj)) (liftWalkInl S H w)

private lemma liftWalkInl_length {G : Type*} [Group G] {κ : Type*} (S : Set G)
    (H : κ → Subgroup G) :
    ∀ {a b : G} (w : (SimpleGraph.mulCayley S).Walk a b),
      (liftWalkInl S H w).length = w.length
  | _, _, .nil => rfl
  | _, _, .cons _ w => congrArg Nat.succ (liftWalkInl_length S H w)

private lemma list_map_sum_eq_toFinset_sum {α : Type*} [DecidableEq α] (f : α → ℝ) :
    ∀ {l : List α}, l.Nodup → (l.map f).sum = ∑ a ∈ l.toFinset, f a
  | [], _ => by simp
  | a :: t, h => by
    rw [List.nodup_cons] at h
    have ha : a ∉ t.toFinset := by simpa using h.1
    rw [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert ha,
      list_map_sum_eq_toFinset_sum f h.2]

private def coneList {G : Type*} [Group G] {κ : Type*} {S : Set G} {H : κ → Subgroup G}
    {u v : G ⊕ Σ k : κ, G ⧸ H k} (w : (conedOffCayleyGraph S H).Walk u v) :
    List (Σ k : κ, G ⧸ H k) :=
  w.support.filterMap inrOption

private lemma coneList_nil {G : Type*} [Group G] {κ : Type*} {S : Set G} {H : κ → Subgroup G}
    (a : G) :
    coneList (SimpleGraph.Walk.nil (G := conedOffCayleyGraph S H) (u := .inl a)) = [] := rfl

private lemma coneList_length_le {G : Type*} [Group G] {κ : Type*} {S : Set G} {H : κ → Subgroup G}
    {a : G} {v : G ⊕ Σ k : κ, G ⧸ H k} (w : (conedOffCayleyGraph S H).Walk (.inl a) v) :
    (coneList w).length ≤ w.length := by
  cases w with
  | nil => simp [coneList_nil]
  | cons _ rest =>
    have hsup : (SimpleGraph.Walk.cons ‹_› rest).support = .inl a :: rest.support := rfl
    dsimp only [coneList]
    rw [hsup, List.filterMap_cons_none rfl]
    calc
      (rest.support.filterMap _).length ≤ rest.support.length := length_filterMap_le' _ _
      _ = rest.length + 1 := rest.length_support
      _ = (SimpleGraph.Walk.cons ‹_› rest).length := rfl

private lemma notMem_support_inr_of_length_le_three {G : Type*} [Group G] {κ : Type*}
    {S : Set G} {H : κ → Subgroup G} {c₁ c₂ w : Σ k : κ, G ⧸ H k}
    {γ : (conedOffCayleyGraph S H).Walk (.inr c₁) (.inr c₂)} (hlen : γ.length ≤ 3)
    (hw₁ : w ≠ c₁) (hw₂ : w ≠ c₂) :
    Sum.inr w ∉ γ.support := by
  intro hm
  obtain ⟨i, hi_lt, hgi⟩ := List.mem_iff_getElem.mp hm
  have hi_le : i ≤ γ.length := by rw [SimpleGraph.Walk.length_support] at hi_lt; omega
  have hgv : γ.getVert i = .inr w := by rw [γ.getVert_eq_support_getElem hi_le]; exact hgi
  by_cases hi0 : i = 0
  · subst hi0; simp at hgv; exact hw₁ hgv.symm
  · by_cases hi1 : i = 1
    · subst hi1
      have hadj := γ.adj_getVert_succ (by omega : 0 < γ.length)
      rw [SimpleGraph.Walk.getVert_zero, hgv] at hadj
      exact hadj
    · by_cases hiend : i = γ.length
      · subst hiend; simp at hgv; exact hw₂ hgv.symm
      · have hi_prev : i + 1 = γ.length := by omega
        have hadj := γ.adj_getVert_succ (by omega : i < γ.length)
        rw [hgv, hi_prev, SimpleGraph.Walk.getVert_length] at hadj
        exact hadj

private lemma walk_signedWordDist_le {G : Type*} [Group G] {κ : Type*}
    {S : Set G} (hS : Subgroup.closure S = ⊤) {H : κ → Subgroup G}
    {S_H : ∀ k, Set (H k)} (hSH_fin : ∀ k, (S_H k).Finite)
    (hSH : ∀ k, Subgroup.closure (S_H k) = ⊤)
    (M_S : ℕ) (hMS : ∀ k, (H k).subtypeLipschitzConst (S_H k) S ≤ M_S)
    (Bnd : (Σ k : κ, G ⧸ H k) → ℝ) :
    ∀ {n : ℕ} {a b : G} (w : (conedOffCayleyGraph S H).Walk (.inl a) (.inl b)),
      w.length ≤ n →
      (∀ (i : ℕ) (_ : i + 2 ≤ w.length) (u v : G) (c : Σ k : κ, G ⧸ H k),
        w.getVert i = .inl u → w.getVert (i + 1) = .inr c → w.getVert (i + 2) = .inl v →
        ∀ (hu : (u : G ⧸ H c.1) = c.2) (hv : (v : G ⧸ H c.1) = c.2),
        (signedWordDist (S_H c.1) (toPeripheral H c hu) (toPeripheral H c hv) : ℝ) ≤ Bnd c) →
      (signedWordDist S a b : ℝ) ≤
        (w.length : ℝ) + (M_S : ℝ) * ((coneList w).map Bnd).sum := by
  intro n
  induction n with
  | zero =>
    intro a b w hlen _
    cases w with
    | nil => simp [coneList_nil, signedWordDist_self]
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro a b w hlen htriple
    cases w with
    | nil => simp [coneList_nil, signedWordDist_self]
    | @cons _ m _ hadj rest =>
      cases m with
      | inl a' =>
        have hrest_len : rest.length ≤ n := by simp at hlen; omega
        have hrest_triple :
            ∀ (i : ℕ) (_ : i + 2 ≤ rest.length) (u v : G) (c : Σ k : κ, G ⧸ H k),
              rest.getVert i = .inl u → rest.getVert (i + 1) = .inr c →
              rest.getVert (i + 2) = .inl v →
              ∀ (hu : (u : G ⧸ H c.1) = c.2) (hv : (v : G ⧸ H c.1) = c.2),
              (signedWordDist (S_H c.1) (toPeripheral H c hu) (toPeripheral H c hv) : ℝ) ≤
                Bnd c := by
          intro i hi u v c h1 h2 h3 hu hv
          exact htriple (i + 1) (by simp; omega) u v c h1 h2 h3 hu hv
        have hih := ih rest hrest_len hrest_triple
        have hadj_mc : (SimpleGraph.mulCayley S).Adj a a' :=
          (SimpleGraph.mulCayley_adj S a a').mpr
            ((conedOffCayleyGraph_adj_inl_inl S H a a').mp hadj)
        have hd1 : signedWordDist S a a' = 1 := by
          rw [← mulCayley_dist_eq_signedWordDist hS,
            (SimpleGraph.dist_eq_one_iff_adj (G := SimpleGraph.mulCayley S)).mpr hadj_mc]
        have htri : (signedWordDist S a b : ℝ) ≤
            (signedWordDist S a a' : ℝ) + (signedWordDist S a' b : ℝ) := by
          exact_mod_cast signedWordDist_triangle hS a a' b
        have hcone : coneList (SimpleGraph.Walk.cons hadj rest) = coneList rest := rfl
        have hlen_c : ((SimpleGraph.Walk.cons hadj rest).length : ℝ) = (rest.length : ℝ) + 1 := by
          simp
        rw [hcone, hlen_c]
        rw [hd1] at htri
        norm_num at htri
        linarith
      | inr c =>
        cases rest with
        | @cons _ m' _ hadj₂ rest' =>
          cases m' with
          | inr c' => exact False.elim hadj₂
          | inl a' =>
            have hrest'_len : rest'.length ≤ n := by simp at hlen; omega
            have hrest'_triple :
                ∀ (i : ℕ) (_ : i + 2 ≤ rest'.length) (u v : G) (c' : Σ k : κ, G ⧸ H k),
                  rest'.getVert i = .inl u → rest'.getVert (i + 1) = .inr c' →
                  rest'.getVert (i + 2) = .inl v →
                  ∀ (hu : (u : G ⧸ H c'.1) = c'.2) (hv : (v : G ⧸ H c'.1) = c'.2),
                  (signedWordDist (S_H c'.1) (toPeripheral H c' hu) (toPeripheral H c' hv) : ℝ) ≤
                    Bnd c' := by
              intro i hi u v c' h1 h2 h3 hu hv
              exact htriple (i + 2) (by simp; omega) u v c' h1 h2 h3 hu hv
            have hih := ih rest' hrest'_len hrest'_triple
            have ha_q : (a : G ⧸ H c.1) = c.2 := hadj
            have ha'_q : (a' : G ⧸ H c.1) = c.2 := hadj₂
            have hstep_periph :
                (signedWordDist (S_H c.1) (toPeripheral H c ha_q) (toPeripheral H c ha'_q) : ℝ) ≤
                  Bnd c :=
              htriple 0 (by simp) a a' c rfl rfl (by simp) ha_q ha'_q
            have hstep_G_nat : signedWordDist S a a' ≤
                M_S * signedWordDist (S_H c.1) (toPeripheral H c ha_q)
                  (toPeripheral H c ha'_q) := by
              rw [← signedWordDist_coe_toPeripheral H S c ha_q ha'_q]
              exact ((H c.1).lipschitz_signedWordDist_subtype (hSH_fin c.1) (hSH c.1) hS _ _).trans
                (Nat.mul_le_mul_right _ (hMS c.1))
            have hstep_G : (signedWordDist S a a' : ℝ) ≤ (M_S : ℝ) * Bnd c := by
              have hcast : (signedWordDist S a a' : ℝ) ≤
                  (M_S : ℝ) * (signedWordDist (S_H c.1) (toPeripheral H c ha_q)
                    (toPeripheral H c ha'_q) : ℝ) := by
                exact_mod_cast hstep_G_nat
              exact hcast.trans (mul_le_mul_of_nonneg_left hstep_periph (Nat.cast_nonneg _))
            have htri : (signedWordDist S a b : ℝ) ≤
                (signedWordDist S a a' : ℝ) + (signedWordDist S a' b : ℝ) := by
              exact_mod_cast signedWordDist_triangle hS a a' b
            have hcone :
                coneList (SimpleGraph.Walk.cons hadj (SimpleGraph.Walk.cons hadj₂ rest')) =
                  c :: coneList rest' := rfl
            have hlen_c :
                ((SimpleGraph.Walk.cons hadj (SimpleGraph.Walk.cons hadj₂ rest')).length : ℝ) =
                  (rest'.length : ℝ) + 2 := by
              simp; ring
            rw [hcone, List.map_cons, List.sum_cons, hlen_c]
            linarith

private noncomputable def chooseFromSet {α : Type*} (s : Set α) (hs : s.Nonempty) : α :=
  hs.choose

private lemma chooseFromSet_mem {α : Type*} (s : Set α) (hs : s.Nonempty) :
    chooseFromSet s hs ∈ s :=
  hs.choose_spec

private lemma chooseFromSet_congr {α : Type*} {s t : Set α} (hs : s.Nonempty) (ht : t.Nonempty)
    (h : s = t) : chooseFromSet s hs = chooseFromSet t ht := by
  subst h; rfl

private lemma exists_isRealTree_isQuasiIsometric_of_bottleneck.{u}
    {V : Type u} [Nonempty V] {G : SimpleGraph V} (hconn : G.Connected)
    (hbottle : ∀ x z : V, ∃ α : G.Walk x z,
      ∀ v ∈ α.support, ∀ w : G.Walk x z, ∃ u ∈ w.support, ∃ p : G.Walk u v, p.length ≤ 2) :
    ∃ (T : Type u) (instT : MetricSpace T), @Metric.IsRealTree T instT ∧
      @Metric.IsQuasiIsometric V T hconn.metricSpace.toPseudoMetricSpace
        instT.toPseudoMetricSpace := by
  classical
  let v₀ : V := Classical.arbitrary V
  let connectedAbove (n : ℕ) (x y : V) : Prop :=
    ∃ w : G.Walk x y, ∀ v ∈ w.support, n ≤ G.dist v₀ v
  have hca_zero : ∀ x y : V, connectedAbove 0 x y := fun x y ↦
    ⟨hconn.geodesicWalk x y, fun _ _ ↦ Nat.zero_le _⟩
  have hca_symm : ∀ {n : ℕ} {x y : V}, connectedAbove n x y → connectedAbove n y x := by
    rintro n x y ⟨w, hw⟩
    refine ⟨w.reverse, fun v hv ↦ hw v ?_⟩
    rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hv
  have hca_trans : ∀ {n : ℕ} {x y z : V},
      connectedAbove n x y → connectedAbove n y z → connectedAbove n x z := by
    rintro n x y z ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩
    refine ⟨w₁.append w₂, fun v hv ↦ ?_⟩
    rw [SimpleGraph.Walk.support_append] at hv
    rcases List.mem_append.mp hv with h1 | h2
    · exact hw₁ v h1
    · exact hw₂ v (List.tail_subset _ h2)
  have hca_le_left : ∀ {n : ℕ} {x y : V}, connectedAbove n x y → n ≤ G.dist v₀ x := by
    rintro n x y ⟨w, hw⟩; exact hw x w.start_mem_support
  have hca_mono : ∀ {m n : ℕ} {x y : V}, m ≤ n → connectedAbove n x y → connectedAbove m x y := by
    rintro m n x y hmn ⟨w, hw⟩; exact ⟨w, fun v hv ↦ hmn.trans (hw v hv)⟩
  let overlapNat (x y : V) : ℕ :=
    Nat.findGreatest (fun n ↦ connectedAbove n x y) (G.dist v₀ x)
  have hov_le_left : ∀ x y : V, overlapNat x y ≤ G.dist v₀ x := fun x y ↦
    Nat.findGreatest_le (G.dist v₀ x)
  have hca_ov : ∀ x y : V, connectedAbove (overlapNat x y) x y := fun x y ↦
    Nat.findGreatest_spec (P := fun n ↦ connectedAbove n x y) (m := 0)
      (Nat.zero_le _) (hca_zero x y)
  have hle_ov : ∀ {n : ℕ} {x y : V}, connectedAbove n x y → n ≤ overlapNat x y := fun h ↦
    Nat.le_findGreatest (hca_le_left h) h
  have hov_comm : ∀ x y : V, overlapNat x y = overlapNat y x := fun x y ↦
    le_antisymm (hle_ov (hca_symm (hca_ov x y))) (hle_ov (hca_symm (hca_ov y x)))
  have hov_self : ∀ x : V, overlapNat x x = G.dist v₀ x := fun x ↦
    le_antisymm (hov_le_left x x) (hle_ov ⟨.nil, fun v hv ↦ by
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv
      rw [hv]⟩)
  have hov_min_le : ∀ x y z : V, min (overlapNat x y) (overlapNat y z) ≤ overlapNat x z :=
    fun x y z ↦ hle_ov (hca_trans (hca_mono (min_le_left _ _) (hca_ov x y))
      (hca_mono (min_le_right _ _) (hca_ov y z)))
  let D : Metric.UltrametricOverlap V :=
    { depth := fun x ↦ (G.dist v₀ x : ℝ)
      overlap := fun x y ↦ (overlapNat x y : ℝ)
      overlap_nonneg := fun x y ↦ Nat.cast_nonneg _
      overlap_comm := fun x y ↦ congrArg Nat.cast (hov_comm x y)
      overlap_self := fun x ↦ congrArg Nat.cast (hov_self x)
      overlap_le_left := fun x y ↦ Nat.cast_le.mpr (hov_le_left x y)
      min_le_overlap := fun x y z ↦ by
        exact_mod_cast hov_min_le x y z }
  let T : Type u := Metric.UltrametricTree D
  let instT : MetricSpace T := Metric.UltrametricTree.metricSpace D
  have htree : @Metric.IsRealTree T instT :=
    (Metric.isRealTree_iff T).mpr
      ⟨Metric.UltrametricTree.isGeodesicSpace D,
        Metric.UltrametricTree.isGromovHyperbolicWith_zero D⟩
  have hgeod_drop_ca : ∀ (x : V) {k : ℕ} (hk : k ≤ G.dist v₀ x),
      connectedAbove k ((hconn.geodesicWalk v₀ x).getVert k) x := by
    intro x k hk
    let γ := hconn.geodesicWalk v₀ x
    have hγ := hconn.isGeodesic_geodesicWalk v₀ x
    have hlen : γ.length = G.dist v₀ x := hconn.geodesicWalk_length v₀ x
    refine ⟨γ.drop k, fun v hv ↦ ?_⟩
    obtain ⟨j, hj_lt, hgj⟩ := List.mem_iff_getElem.mp hv
    have hj_le : j ≤ (γ.drop k).length := by rw [SimpleGraph.Walk.length_support] at hj_lt; omega
    have hv_eq : γ.getVert (k + j) = v := by
      rw [← SimpleGraph.Walk.drop_getVert, (γ.drop k).getVert_eq_support_getElem hj_le]
      exact hgj
    have hkj : k + j ≤ γ.length := by rw [SimpleGraph.Walk.drop_length] at hj_le; omega
    have hd := hγ.dist_getVert (Nat.zero_le (k + j)) hkj
    rw [SimpleGraph.Walk.getVert_zero, hv_eq] at hd
    omega
  have hdist_sphere : ∀ {n : ℕ} {a b : V}, G.dist v₀ a = n → G.dist v₀ b = n →
      connectedAbove n a b → G.dist a b ≤ 13 := by
    rintro n a b ha hb ⟨w, hw⟩
    obtain ⟨α, hα⟩ := hbottle a b
    let γa := hconn.geodesicWalk v₀ a
    let γb := hconn.geodesicWalk v₀ b
    have hγa := hconn.isGeodesic_geodesicWalk v₀ a
    have hγb := hconn.isGeodesic_geodesicWalk v₀ b
    have hγa_len : γa.length = n := (hconn.geodesicWalk_length v₀ a).trans ha
    have hγb_len : γb.length = n := (hconn.geodesicWalk_length v₀ b).trans hb
    let w_root : G.Walk a b := γa.reverse.append γb
    have hnear : ∀ v ∈ α.support, G.dist v a ≤ 6 ∨ G.dist v b ≤ 6 := by
      intro v hv
      obtain ⟨u, hu, p1, hp1⟩ := hα v hv w
      have hduv : G.dist u v ≤ 2 := (SimpleGraph.dist_le p1).trans hp1
      have hnu : n ≤ G.dist v₀ u := hw u hu
      have htri_uv : G.dist v₀ u ≤ G.dist v₀ v + G.dist v u := hconn.dist_triangle
      rw [SimpleGraph.dist_comm (u := v) (v := u)] at htri_uv
      obtain ⟨z, hz, p2, hp2⟩ := hα v hv w_root
      have hdzv : G.dist z v ≤ 2 := (SimpleGraph.dist_le p2).trans hp2
      have htri_vz : G.dist v₀ v ≤ G.dist v₀ z + G.dist z v := hconn.dist_triangle
      dsimp only [w_root] at hz
      rw [SimpleGraph.Walk.support_append] at hz
      rcases List.mem_append.mp hz with hza | hzb
      · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hza
        obtain ⟨i, hi_lt, hgi⟩ := List.mem_iff_getElem.mp hza
        have hi_le : i ≤ γa.length := by rw [SimpleGraph.Walk.length_support] at hi_lt; omega
        have hzi : γa.getVert i = z := by rw [γa.getVert_eq_support_getElem hi_le]; exact hgi
        have hd1 := hγa.dist_getVert (Nat.zero_le i) hi_le
        have hd2 := hγa.dist_getVert hi_le le_rfl
        rw [SimpleGraph.Walk.getVert_zero, hzi] at hd1
        rw [SimpleGraph.Walk.getVert_length, hzi] at hd2
        have htri_va : G.dist v a ≤ G.dist v z + G.dist z a := hconn.dist_triangle
        rw [SimpleGraph.dist_comm (u := v) (v := z)] at htri_va
        exact Or.inl (by omega)
      · have hzb' := List.tail_subset _ hzb
        obtain ⟨i, hi_lt, hgi⟩ := List.mem_iff_getElem.mp hzb'
        have hi_le : i ≤ γb.length := by rw [SimpleGraph.Walk.length_support] at hi_lt; omega
        have hzi : γb.getVert i = z := by rw [γb.getVert_eq_support_getElem hi_le]; exact hgi
        have hd1 := hγb.dist_getVert (Nat.zero_le i) hi_le
        have hd2 := hγb.dist_getVert hi_le le_rfl
        rw [SimpleGraph.Walk.getVert_zero, hzi] at hd1
        rw [SimpleGraph.Walk.getVert_length, hzi] at hd2
        have htri_vb : G.dist v b ≤ G.dist v z + G.dist z b := hconn.dist_triangle
        rw [SimpleGraph.dist_comm (u := v) (v := z)] at htri_vb
        exact Or.inr (by omega)
    have hstep : ∀ {u b' : V} (β : G.Walk u b'),
        (∀ v ∈ β.support, G.dist v a ≤ 6 ∨ G.dist v b' ≤ 6) →
        G.dist u a ≤ 6 → G.dist a b' ≤ 13 := by
      intro u b' β
      induction β with
      | nil =>
        intro _ hba
        rw [SimpleGraph.dist_comm] at hba
        omega
      | @cons u m b' hadj rest ih =>
        intro hβ hua
        have hm_mem : m ∈ (SimpleGraph.Walk.cons hadj rest).support :=
          List.mem_cons_of_mem u rest.start_mem_support
        rcases hβ m hm_mem with hma | hmb
        · exact ih (fun v hv ↦ hβ v (List.mem_cons_of_mem u hv)) hma
        · have hd_um : G.dist u m = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
          have htri1 : G.dist a b' ≤ G.dist a u + G.dist u b' := hconn.dist_triangle
          have htri2 : G.dist u b' ≤ G.dist u m + G.dist m b' := hconn.dist_triangle
          rw [SimpleGraph.dist_comm (u := a) (v := u)] at htri1
          omega
    exact hstep α hnear (by simp)
  refine ⟨T, instT, htree, 1, 13, Metric.UltrametricTree.embed D, ?_, ?_⟩
  · rw [@Metric.isQuasiIsometricEmbedding_iff V T hconn.metricSpace.toPseudoMetricSpace
      instT.toPseudoMetricSpace]
    refine ⟨le_rfl, by norm_num, fun x y ↦ ?_⟩
    rw [hconn.metricSpace_dist_eq, Metric.UltrametricTree.dist_embed D x y]
    dsimp only [D]
    have hlow : (G.dist v₀ x : ℝ) + (G.dist v₀ y : ℝ) - 2 * (overlapNat x y : ℝ) ≤
        (G.dist x y : ℝ) := by
      let w := hconn.geodesicWalk x y
      have hw : w.IsGeodesic := hconn.isGeodesic_geodesicWalk x y
      have hw_len : w.length = G.dist x y := hconn.geodesicWalk_length x y
      have hne_fin : w.support.toFinset.Nonempty := ⟨x, List.mem_toFinset.mpr w.start_mem_support⟩
      obtain ⟨z, hz_fin, hz_min⟩ := Finset.exists_min_image w.support.toFinset (G.dist v₀) hne_fin
      have hz_sup : z ∈ w.support := List.mem_toFinset.mp hz_fin
      have hca_z : connectedAbove (G.dist v₀ z) x y :=
        ⟨w, fun v hv ↦ hz_min v (List.mem_toFinset.mpr hv)⟩
      have hz_le_ov : G.dist v₀ z ≤ overlapNat x y := hle_ov hca_z
      obtain ⟨k, hk_lt, hgk⟩ := List.mem_iff_getElem.mp hz_sup
      have hk_le : k ≤ w.length := by rw [SimpleGraph.Walk.length_support] at hk_lt; omega
      have hzk : w.getVert k = z := by rw [w.getVert_eq_support_getElem hk_le]; exact hgk
      have hd1 := hw.dist_getVert (Nat.zero_le k) hk_le
      have hd2 := hw.dist_getVert hk_le le_rfl
      rw [SimpleGraph.Walk.getVert_zero, hzk] at hd1
      rw [SimpleGraph.Walk.getVert_length, hzk] at hd2
      have htx : G.dist v₀ x ≤ G.dist v₀ z + G.dist z x := hconn.dist_triangle
      have hty : G.dist v₀ y ≤ G.dist v₀ z + G.dist z y := hconn.dist_triangle
      rw [SimpleGraph.dist_comm (u := z) (v := x)] at htx
      have hnat : G.dist v₀ x + G.dist v₀ y ≤ 2 * overlapNat x y + G.dist x y := by omega
      have hcast : (G.dist v₀ x : ℝ) + (G.dist v₀ y : ℝ) ≤
          2 * (overlapNat x y : ℝ) + (G.dist x y : ℝ) := by exact_mod_cast hnat
      linarith
    have hhigh : (G.dist x y : ℝ) ≤
        (G.dist v₀ x : ℝ) + (G.dist v₀ y : ℝ) - 2 * (overlapNat x y : ℝ) + 13 := by
      set n := overlapNat x y with hn_def
      have hnx : n ≤ G.dist v₀ x := hov_le_left x y
      have hny : n ≤ G.dist v₀ y := hca_le_left (hca_symm (hca_ov x y))
      let γx := hconn.geodesicWalk v₀ x
      let γy := hconn.geodesicWalk v₀ y
      have hγx : γx.IsGeodesic := hconn.isGeodesic_geodesicWalk v₀ x
      have hγy : γy.IsGeodesic := hconn.isGeodesic_geodesicWalk v₀ y
      have hγx_len : γx.length = G.dist v₀ x := hconn.geodesicWalk_length v₀ x
      have hγy_len : γy.length = G.dist v₀ y := hconn.geodesicWalk_length v₀ y
      let a := γx.getVert n
      let b := γy.getVert n
      have hda : G.dist v₀ a = n := by
        have h := hγx.dist_getVert (Nat.zero_le n) (by omega)
        rw [SimpleGraph.Walk.getVert_zero, Nat.sub_zero] at h
        exact h
      have hdb : G.dist v₀ b = n := by
        have h := hγy.dist_getVert (Nat.zero_le n) (by omega)
        rw [SimpleGraph.Walk.getVert_zero, Nat.sub_zero] at h
        exact h
      have hdax : G.dist a x = G.dist v₀ x - n := by
        have h := hγx.dist_getVert (by omega : n ≤ γx.length) le_rfl
        rw [SimpleGraph.Walk.getVert_length, hγx_len] at h
        exact h
      have hdby : G.dist b y = G.dist v₀ y - n := by
        have h := hγy.dist_getVert (by omega : n ≤ γy.length) le_rfl
        rw [SimpleGraph.Walk.getVert_length, hγy_len] at h
        exact h
      have hca_ab : connectedAbove n a b :=
        hca_trans (hgeod_drop_ca x hnx) (hca_trans (hca_ov x y) (hca_symm (hgeod_drop_ca y hny)))
      have hdab : G.dist a b ≤ 13 := hdist_sphere hda hdb hca_ab
      have htri1 : G.dist x y ≤ G.dist x a + G.dist a y := hconn.dist_triangle
      have htri2 : G.dist a y ≤ G.dist a b + G.dist b y := hconn.dist_triangle
      rw [SimpleGraph.dist_comm (u := x) (v := a)] at htri1
      have hnat : G.dist x y + 2 * n ≤ G.dist v₀ x + G.dist v₀ y + 13 := by omega
      have hcast : (G.dist x y : ℝ) + 2 * (n : ℝ) ≤
          (G.dist v₀ x : ℝ) + (G.dist v₀ y : ℝ) + 13 := by exact_mod_cast hnat
      linarith
    constructor <;> linarith
  · intro q
    refine Quotient.inductionOn q fun p ↦ ?_
    let x : V := p.1.1
    let t : ℝ := p.1.2
    let k : ℕ := Nat.floor t
    have hk_le_t : (k : ℝ) ≤ t := Nat.floor_le p.2.1
    have ht_lt : t < (k : ℝ) + 1 := Nat.lt_floor_add_one t
    have hk_le_dx : k ≤ G.dist v₀ x := Nat.cast_le.mp (hk_le_t.trans p.2.2)
    let γ := hconn.geodesicWalk v₀ x
    have hγ : γ.IsGeodesic := hconn.isGeodesic_geodesicWalk v₀ x
    have hγ_len : γ.length = G.dist v₀ x := hconn.geodesicWalk_length v₀ x
    let u : V := γ.getVert k
    have hdu : G.dist v₀ u = k := by
      have h := hγ.dist_getVert (Nat.zero_le k) (by omega)
      rw [SimpleGraph.Walk.getVert_zero, Nat.sub_zero] at h
      exact h
    have hov_ux : k ≤ overlapNat u x := hle_ov (hgeod_drop_ca x hk_le_dx)
    refine ⟨u, ?_⟩
    change D.rawDist ⟨(u, D.depth u), D.depth_nonneg u, le_rfl⟩ p ≤ 13
    have hdepth_u : D.depth u = (k : ℝ) := by dsimp only [D]; exact_mod_cast hdu
    have hov_le : (k : ℝ) ≤ D.overlap u x := by dsimp only [D]; exact_mod_cast hov_ux
    unfold Metric.UltrametricOverlap.rawDist Metric.UltrametricOverlap.rawOverlap
    simp only [hdepth_u]
    rw [min_eq_left hk_le_t, min_eq_left hov_le]
    linarith

end Helpers

section MackaySistoConstruction

private noncomputable def msProjG {G : Type*} [Group G] {κ : Type*}
    {S : Set G} {H : κ → Subgroup G} (hconn : (conedOffCayleyGraph S H).Connected)
    (c c' : Σ k : κ, G ⧸ H k) (hne : c ≠ c') : G :=
  chooseFromSet (ConeProj S H c (.inr c'))
    (exists_mem_coneProj hconn c (z := .inr c') (fun h ↦ hne (Sum.inr.inj h).symm))

private lemma msProjG_mem {G : Type*} [Group G] {κ : Type*}
    {S : Set G} {H : κ → Subgroup G} (hconn : (conedOffCayleyGraph S H).Connected)
    (c c' : Σ k : κ, G ⧸ H k) (hne : c ≠ c') :
    msProjG hconn c c' hne ∈ ConeProj S H c (.inr c') :=
  chooseFromSet_mem _ _

private noncomputable def msProjPt {G : Type*} [Group G] {κ : Type*}
    {S : Set G} {H : κ → Subgroup G} (S_H : ∀ k, Set (H k))
    (hconn : (conedOffCayleyGraph S H).Connected) (c c' : Σ k : κ, G ⧸ H k) :
    MetricGraph (SimpleGraph.mulCayley (S_H c.1)) := by
  classical
  exact if h : c ≠ c' then
    MetricGraph.vertIncl (toPeripheral H c (coneProj_adj (msProjG_mem hconn c c' h)))
  else MetricGraph.vertIncl 1

private noncomputable def msProj {G : Type*} [Group G] {κ : Type*}
    {S : Set G} {H : κ → Subgroup G} (S_H : ∀ k, Set (H k))
    (hconn : (conedOffCayleyGraph S H).Connected) (c c' : Σ k : κ, G ⧸ H k) :
    Set (MetricGraph (SimpleGraph.mulCayley (S_H c.1))) :=
  {msProjPt S_H hconn c c'}

private lemma dist_msProjPt_vertIncl {G : Type*} [Group G] {κ : Type*}
    {S : Set G} {H : κ → Subgroup G} {S_H : ∀ k, Set (H k)}
    (hSH : ∀ k, Subgroup.closure (S_H k) = ⊤) (hconn : (conedOffCayleyGraph S H).Connected)
    {c c' : Σ k : κ, G ⧸ H k} (hne : c ≠ c') {x : G} (hx : (x : G ⧸ H c.1) = c.2) :
    @Dist.dist _ (MetricGraph.metricSpace (connected_mulCayley (hSH c.1))).toDist
      (MetricGraph.vertIncl (toPeripheral H c hx)) (msProjPt S_H hconn c c') =
      (signedWordDist (S_H c.1) (toPeripheral H c hx)
        (toPeripheral H c (coneProj_adj (msProjG_mem hconn c c' hne))) : ℝ) := by
  dsimp only [msProjPt]
  split_ifs
  rw [MetricGraph.dist_vertIncl (connected_mulCayley (hSH c.1)),
    mulCayley_dist_eq_signedWordDist (hSH c.1)]

private lemma bbfDist_msProj {G : Type*} [Group G] {κ : Type*}
    {S : Set G} {H : κ → Subgroup G} {S_H : ∀ k, Set (H k)}
    (hSH : ∀ k, Subgroup.closure (S_H k) = ⊤) (hconn : (conedOffCayleyGraph S H).Connected)
    {y x z : Σ k : κ, G ⧸ H k} (hxy : x ≠ y) (hzy : z ≠ y) :
    @Metric.bbfDist (Σ k : κ, G ⧸ H k)
      (fun c ↦ MetricGraph (SimpleGraph.mulCayley (S_H c.1)))
      (fun c ↦ (MetricGraph.metricSpace
        (connected_mulCayley (hSH c.1))).toPseudoMetricSpace)
      (msProj S_H hconn) y x z =
      (signedWordDist (S_H y.1)
        (toPeripheral H y (coneProj_adj (msProjG_mem hconn y x hxy.symm)))
        (toPeripheral H y (coneProj_adj (msProjG_mem hconn y z hzy.symm))) : ℝ) := by
  let _ : ∀ c : Σ k : κ, G ⧸ H k,
      MetricSpace (MetricGraph (SimpleGraph.mulCayley (S_H c.1))) :=
    fun c ↦ MetricGraph.metricSpace (connected_mulCayley (hSH c.1))
  rw [Metric.bbfDist_def, msProj, msProj, diam_singleton_union_singleton]
  dsimp only [msProjPt]
  split_ifs with h1 h2
  · rw [MetricGraph.dist_vertIncl (connected_mulCayley (hSH y.1)),
      mulCayley_dist_eq_signedWordDist (hSH y.1)]
  · exact absurd hzy.symm h2
  · exact absurd hxy.symm h1
  · exact absurd hxy.symm h1

private lemma isBBFProjection_msProj {G : Type*} [Group G] {κ : Type*} [Finite κ]
    {S : Set G} {H : κ → Subgroup G} {S_H : ∀ k, Set (H k)}
    (hSH : ∀ k, Subgroup.closure (S_H k) = ⊤) {δ : ℕ}
    (hrips : (conedOffCayleyGraph S H).IsRipsHyperbolicWith δ)
    (hfine : (conedOffCayleyGraph S H).IsFine) :
    @Metric.IsBBFProjection (Σ k : κ, G ⧸ H k)
      (fun c ↦ MetricGraph (SimpleGraph.mulCayley (S_H c.1)))
      (fun c ↦ (MetricGraph.metricSpace
        (connected_mulCayley (hSH c.1))).toPseudoMetricSpace)
      ((5 * detourBound S H S_H (8 * δ + 6) + 1 : ℕ) : ℝ)
      (msProj S_H hrips.connected) := by
  let _ : ∀ c : Σ k : κ, G ⧸ H k,
      MetricSpace (MetricGraph (SimpleGraph.mulCayley (S_H c.1))) :=
    fun c ↦ MetricGraph.metricSpace (connected_mulCayley (hSH c.1))
  have hconn := hrips.connected
  set B_nat : ℕ := 5 * detourBound S H S_H (8 * δ + 6)
  set θ_nat : ℕ := B_nat + 1
  have hθ_pos : (0 : ℝ) < (θ_nat : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨hθ_pos, fun i j _ ↦ ?_, fun x y z hxy hyz hxz ↦ ?_, fun x z hxz ↦ ?_⟩
  · exact ⟨Set.singleton_nonempty _, Bornology.isBounded_singleton, by
      rw [msProj, Metric.diam_singleton]; exact hθ_pos.le⟩
  · by_cases hle : Metric.bbfDist (msProj S_H hconn) y x z ≤ (θ_nat : ℝ)
    · exact (min_le_left _ _).trans hle
    · refine (min_le_right _ _).trans ?_
      have hgtR : (θ_nat : ℝ) < Metric.bbfDist (msProj S_H hconn) y x z := lt_of_not_ge hle
      rw [bbfDist_msProj hSH hconn hxy hyz.symm] at hgtR
      have hgt : B_nat < signedWordDist (S_H y.1)
          (toPeripheral H y (coneProj_adj (msProjG_mem hconn y x hxy.symm)))
          (toPeripheral H y (coneProj_adj (msProjG_mem hconn y z hyz))) := by
        have hgtN : θ_nat < signedWordDist (S_H y.1)
            (toPeripheral H y (coneProj_adj (msProjG_mem hconn y x hxy.symm)))
            (toPeripheral H y (coneProj_adj (msProjG_mem hconn y z hyz))) := by
          exact_mod_cast hgtR
        omega
      let γ := hconn.geodesicWalk (.inr x) (.inr z)
      have hγ : γ.IsGeodesic := hconn.isGeodesic_geodesicWalk (.inr x) (.inr z)
      have hy_mem : Sum.inr y ∈ γ.support :=
        mem_geodesic_of_bgi_lt hSH hrips hfine hγ
          (msProjG_mem hconn y x hxy.symm) (msProjG_mem hconn y z hyz) hgt
      obtain ⟨m, hm_lt, hgm⟩ := List.mem_iff_getElem.mp hy_mem
      have hm_le : m ≤ γ.length := by rw [SimpleGraph.Walk.length_support] at hm_lt; omega
      have hmy : γ.getVert m = .inr y := by rw [γ.getVert_eq_support_getElem hm_le]; exact hgm
      have hm_pos : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        subst hm0
        simp only [SimpleGraph.Walk.getVert_zero, Sum.inr.injEq] at hmy
        exact hxy hmy
      let γ_suf : (conedOffCayleyGraph S H).Walk (.inr y) (.inr z) := (γ.drop m).copy hmy rfl
      have hγ_suf : γ_suf.IsGeodesic := by
        have hsub : (γ.drop m).IsGeodesic := hγ.subwalk (γ.isSubwalk_drop m)
        rw [SimpleGraph.Walk.isGeodesic_iff] at hsub ⊢
        dsimp only [γ_suf]
        rw [SimpleGraph.Walk.length_copy, hsub, hmy]
      have hx_not : Sum.inr x ∉ γ_suf.support := by
        intro hx_in
        dsimp only [γ_suf] at hx_in
        rw [SimpleGraph.Walk.support_copy] at hx_in
        obtain ⟨j, hj_lt, hgj⟩ := List.mem_iff_getElem.mp hx_in
        have hj_le : j ≤ (γ.drop m).length := by
          rw [SimpleGraph.Walk.length_support] at hj_lt; omega
        have hdj : (γ.drop m).getVert j = .inr x := by
          rw [(γ.drop m).getVert_eq_support_getElem hj_le]; exact hgj
        rw [SimpleGraph.Walk.drop_getVert] at hdj
        have hmj_le : m + j ≤ γ.length := by
          rw [SimpleGraph.Walk.drop_length] at hj_le; omega
        have h0_lt : 0 < γ.support.length := by rw [SimpleGraph.Walk.length_support]; omega
        have hmj_lt : m + j < γ.support.length := by rw [SimpleGraph.Walk.length_support]; omega
        have heq_elem : γ.support[0]'h0_lt = γ.support[m + j]'hmj_lt := by
          rw [← γ.getVert_eq_support_getElem (Nat.zero_le _),
            ← γ.getVert_eq_support_getElem hmj_le, SimpleGraph.Walk.getVert_zero, hdj]
        have hidx_eq : 0 = m + j := (List.Nodup.getElem_inj_iff hγ.isPath.support_nodup).mp heq_elem
        omega
      rw [bbfDist_msProj hSH hconn hxy.symm hxz.symm]
      have hbd := dist_coneProj_le_of_notMem_geodesic hSH hrips hfine hγ_suf hx_not
        (msProjG_mem hconn x y hxy) (msProjG_mem hconn x z hxz)
      exact_mod_cast (hbd.trans (Nat.le_succ B_nat))
  · let γ := hconn.geodesicWalk (.inr x) (.inr z)
    have hγ : γ.IsGeodesic := hconn.isGeodesic_geodesicWalk (.inr x) (.inr z)
    have hsub : {y : Σ k : κ, G ⧸ H k |
        y ≠ x ∧ y ≠ z ∧ (θ_nat : ℝ) < Metric.bbfDist (msProj S_H hconn) y x z} ⊆
        Sum.inr ⁻¹' {w | w ∈ γ.support} := by
      rintro y ⟨hyx, hyz, hgtR⟩
      rw [bbfDist_msProj hSH hconn hyx.symm hyz.symm] at hgtR
      have hgtN : θ_nat < signedWordDist (S_H y.1)
          (toPeripheral H y (coneProj_adj (msProjG_mem hconn y x hyx)))
          (toPeripheral H y (coneProj_adj (msProjG_mem hconn y z hyz))) := by
        exact_mod_cast hgtR
      exact mem_geodesic_of_bgi_lt hSH hrips hfine hγ
        (msProjG_mem hconn y x hyx) (msProjG_mem hconn y z hyz) (by omega)
    exact ((List.finite_toSet γ.support).preimage Sum.inr_injective.injOn).subset hsub

private lemma coneProj_eq_of_bgi_lt {G : Type*} [Group G] {κ : Type*} [Finite κ]
    {S : Set G} {H : κ → Subgroup G} {S_H : ∀ k, Set (H k)}
    (hSH : ∀ k, Subgroup.closure (S_H k) = ⊤) {δ : ℕ}
    (hrips : (conedOffCayleyGraph S H).IsRipsHyperbolicWith δ)
    (hfine : (conedOffCayleyGraph S H).IsFine)
    {x y z : Σ k : κ, G ⧸ H k} (hxy : x ≠ y) {p₁ p₂ : G}
    (hp₁ : p₁ ∈ ConeProj S H y (.inr x)) (hp₂ : p₂ ∈ ConeProj S H y (.inr z))
    (hgt : 5 * detourBound S H S_H (8 * δ + 6) <
      signedWordDist (S_H y.1) (toPeripheral H y (coneProj_adj hp₁))
        (toPeripheral H y (coneProj_adj hp₂))) :
    ConeProj S H x (.inr y) = ConeProj S H x (.inr z) := by
  have hconn := hrips.connected
  let γ := hconn.geodesicWalk (.inr x) (.inr z)
  have hγ : γ.IsGeodesic := hconn.isGeodesic_geodesicWalk (.inr x) (.inr z)
  have hγ_len : γ.length = (conedOffCayleyGraph S H).dist (.inr x) (.inr z) :=
    hconn.geodesicWalk_length (.inr x) (.inr z)
  have hy_mem : Sum.inr y ∈ γ.support :=
    mem_geodesic_of_bgi_lt hSH hrips hfine hγ hp₁ hp₂ hgt
  obtain ⟨m, hm_lt, hgm⟩ := List.mem_iff_getElem.mp hy_mem
  have hm_le : m ≤ γ.length := by rw [SimpleGraph.Walk.length_support] at hm_lt; omega
  have hmy : γ.getVert m = .inr y := by rw [γ.getVert_eq_support_getElem hm_le]; exact hgm
  have hdx_y := hγ.dist_getVert (Nat.zero_le m) hm_le
  have hdy_z := hγ.dist_getVert hm_le le_rfl
  rw [SimpleGraph.Walk.getVert_zero, hmy] at hdx_y
  rw [SimpleGraph.Walk.getVert_length, hmy] at hdy_z
  have hadd : (conedOffCayleyGraph S H).dist (.inr x) (.inr y) +
      (conedOffCayleyGraph S H).dist (.inr y) (.inr z) =
      (conedOffCayleyGraph S H).dist (.inr x) (.inr z) := by omega
  ext u
  constructor
  · intro hu
    refine ⟨hu.1, ?_⟩
    have htri1 : (conedOffCayleyGraph S H).dist (.inl u) (.inr z) ≤
        (conedOffCayleyGraph S H).dist (.inl u) (.inr y) +
        (conedOffCayleyGraph S H).dist (.inr y) (.inr z) := hconn.dist_triangle
    have htri2 : (conedOffCayleyGraph S H).dist (.inr x) (.inr z) ≤
        (conedOffCayleyGraph S H).dist (.inr x) (.inl u) +
        (conedOffCayleyGraph S H).dist (.inl u) (.inr z) := hconn.dist_triangle
    have hdu1 : (conedOffCayleyGraph S H).dist (.inr x) (.inl u) = 1 :=
      SimpleGraph.dist_eq_one_iff_adj.mpr hu.1
    have hu2 := hu.2
    omega
  · intro hu
    refine ⟨hu.1, ?_⟩
    let α := hconn.geodesicWalk (.inl u) (.inr z)
    have hα : α.IsGeodesic := hconn.isGeodesic_geodesicWalk (.inl u) (.inr z)
    have hα_len : α.length = (conedOffCayleyGraph S H).dist (.inl u) (.inr z) :=
      hconn.geodesicWalk_length (.inl u) (.inr z)
    let β : (conedOffCayleyGraph S H).Walk (.inr x) (.inr z) := .cons hu.1 α
    have hβ : β.IsGeodesic := by
      rw [SimpleGraph.Walk.isGeodesic_iff]
      have hu2 := hu.2
      simp only [β, SimpleGraph.Walk.length_cons, hα_len]
      exact hu2
    have hy_β : Sum.inr y ∈ β.support :=
      mem_geodesic_of_bgi_lt hSH hrips hfine hβ hp₁ hp₂ hgt
    have hy_α : Sum.inr y ∈ α.support := by
      rcases List.mem_cons.mp hy_β with hEq | hIn
      · exact absurd (Sum.inr.inj hEq).symm hxy
      · exact hIn
    obtain ⟨k, hk_lt, hgk⟩ := List.mem_iff_getElem.mp hy_α
    have hk_le : k ≤ α.length := by rw [SimpleGraph.Walk.length_support] at hk_lt; omega
    have hky : α.getVert k = .inr y := by rw [α.getVert_eq_support_getElem hk_le]; exact hgk
    have hdu_y := hα.dist_getVert (Nat.zero_le k) hk_le
    have hdy_z' := hα.dist_getVert hk_le le_rfl
    rw [SimpleGraph.Walk.getVert_zero, hky] at hdu_y
    rw [SimpleGraph.Walk.getVert_length, hky] at hdy_z'
    have hu2 := hu.2
    omega

private lemma msProjPt_eq_of_gt {G : Type*} [Group G] {κ : Type*} [Finite κ]
    {S : Set G} {H : κ → Subgroup G} {S_H : ∀ k, Set (H k)}
    (hSH : ∀ k, Subgroup.closure (S_H k) = ⊤) {δ : ℕ}
    (hrips : (conedOffCayleyGraph S H).IsRipsHyperbolicWith δ)
    (hfine : (conedOffCayleyGraph S H).IsFine)
    {x y z : Σ k : κ, G ⧸ H k} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hgtR : ((5 * detourBound S H S_H (8 * δ + 6) + 1 : ℕ) : ℝ) <
      @Metric.bbfDist (Σ k : κ, G ⧸ H k)
        (fun c ↦ MetricGraph (SimpleGraph.mulCayley (S_H c.1)))
        (fun c ↦ (MetricGraph.metricSpace
          (connected_mulCayley (hSH c.1))).toPseudoMetricSpace)
        (msProj S_H hrips.connected) y x z) :
    msProjPt S_H hrips.connected x y = msProjPt S_H hrips.connected x z := by
  have hconn := hrips.connected
  rw [bbfDist_msProj hSH hconn hxy hyz.symm] at hgtR
  have hgtN : 5 * detourBound S H S_H (8 * δ + 6) + 1 < signedWordDist (S_H y.1)
      (toPeripheral H y (coneProj_adj (msProjG_mem hconn y x hxy.symm)))
      (toPeripheral H y (coneProj_adj (msProjG_mem hconn y z hyz))) := by
    exact_mod_cast hgtR
  have hset : ConeProj S H x (.inr y) = ConeProj S H x (.inr z) :=
    coneProj_eq_of_bgi_lt hSH hrips hfine hxy (msProjG_mem hconn y x hxy.symm)
      (msProjG_mem hconn y z hyz) (by omega)
  have hG_eq : msProjG hconn x y hxy = msProjG hconn x z hxz :=
    chooseFromSet_congr _ _ hset
  dsimp only [msProjPt]
  rw [dite_eq_left hxy, dite_eq_left hxz]
  congr 1
  simp only [toPeripheral, hG_eq]

/-- Nonempty-peripheral Mackay–Sisto blowup theorem: when `κ` is finite and nonempty and
`conedOffCayleyGraph S H` is `δ`-Rips hyperbolic and fine, `(G, H)` admits a single-factor
geodesic BBF blowup hierarchy at threshold `5 * θ ≤ K ≤ L` whose projection graph is a
quasi-tree. -/
theorem exists_mackaySistoHierarchy_nonempty.{u}
    {G : Type u} [Group G] {κ : Type u} [Finite κ] [Nonempty κ]
    {S : Set G} (hS : Subgroup.closure S = ⊤) {H : κ → Subgroup G}
    {S_H : ∀ k, Set (H k)} (hSH_fin : ∀ k, (S_H k).Finite)
    (hSH : ∀ k, Subgroup.closure (S_H k) = ⊤)
    {δ : ℕ} (hrips : (conedOffCayleyGraph S H).IsRipsHyperbolicWith δ)
    (hfine : (conedOffCayleyGraph S H).IsFine) :
    (∀ k : κ, (H k).IsUndistortedWRT (hSH k) hS) ∧
      ∃ (A : Type u) (instFinA : Fintype A) (I : A → Type u) (X : ∀ a : A, I a → Type u)
        (instX : ∀ (a : A) (i : I a), MetricSpace (X a i))
        (π : ∀ (a : A) (i : I a), I a → Set (X a i)) (θ K L : A → ℝ)
        (hBBF : ∀ a : A, @Metric.IsBBFProjection (I a) (X a)
          (fun i ↦ (instX a i).toPseudoMetricSpace) (θ a) (π a))
        (hL : ∀ a : A, 0 < L a)
        (hconn : ∀ a : A, (@Metric.projectionGraph (I a) (X a)
          (fun i ↦ (instX a i).toPseudoMetricSpace) (π a) (K a)).Connected)
        (L₀ C₀ : ℝ) (μ : ∀ a : A, I a → κ) (pieceEmb : ∀ (a : A) (i : I a), X a i → H (μ a i))
        (L_G C_G : ℝ)
        (Φ : G → (∀ a : A, Metric.QuasiTreeOfSpaces (π a) (K a) (L a)) × (G ⊕ Σ k : κ, G ⧸ H k)),
        (∀ a : A, 5 * θ a ≤ K a ∧ K a ≤ L a) ∧
        (∀ a : A, ∃ (T : Type u) (instT : MetricSpace T), @Metric.IsRealTree T instT ∧
          @Metric.IsQuasiIsometric (I a) T (hconn a).metricSpace.toPseudoMetricSpace
            instT.toPseudoMetricSpace) ∧
        (∀ a : A, @TauCeti.IsGeodesicSpace (Metric.QuasiTreeOfSpaces (π a) (K a) (L a))
          ((@Metric.IsBBFProjection.metricSpaceQuasiTreeOfSpaces (I a) (X a) (instX a) (θ a) (π a)
            (hBBF a) (K a) (hconn a) (L a) (hL a)).toPseudoMetricSpace)) ∧
        1 ≤ L₀ ∧ 0 ≤ C₀ ∧
        (∀ (a : A) (i : I a), @Metric.IsQuasiIsometricEmbedding (X a i) (H (μ a i))
          (instX a i).toPseudoMetricSpace (wordMetricSpace (hSH (μ a i))).toPseudoMetricSpace
          L₀ C₀ (pieceEmb a i)) ∧
        @Metric.IsQuasiIsometricEmbedding G
          ((∀ a : A, Metric.QuasiTreeOfSpaces (π a) (K a) (L a)) × (G ⊕ Σ k : κ, G ⧸ H k))
          (wordMetricSpace hS).toPseudoMetricSpace
          (@Prod.pseudoMetricSpaceMax _ _
            (@pseudoMetricSpacePi A _ instFinA fun a ↦
              (@Metric.IsBBFProjection.metricSpaceQuasiTreeOfSpaces (I a) (X a) (instX a) (θ a)
                (π a) (hBBF a) (K a) (hconn a) (L a) (hL a)).toPseudoMetricSpace)
            (connected_conedOffCayleyGraph hS H).metricSpace.toPseudoMetricSpace) L_G C_G Φ := by
  classical
  have hundist : ∀ k : κ, (H k).IsUndistortedWRT (hSH k) hS :=
    fun k ↦ isUndistortedWRT_of_isRipsHyperbolicWith_isFine hS hSH_fin hSH hrips hfine k
  have hconnΓ : (conedOffCayleyGraph S H).Connected := hrips.connected
  let P : Type u := Σ k : κ, G ⧸ H k
  let k₀ : κ := Classical.arbitrary κ
  have hneP : Nonempty P := ⟨⟨k₀, ((1 : G) : G ⧸ H k₀)⟩⟩
  let X : P → Type u := fun c ↦ MetricGraph (SimpleGraph.mulCayley (S_H c.1))
  let instX : ∀ c : P, MetricSpace (X c) :=
    fun c ↦ MetricGraph.metricSpace (connected_mulCayley (hSH c.1))
  let _ : ∀ c : P, MetricSpace (X c) := instX
  let B_nat : ℕ := 5 * detourBound S H S_H (8 * δ + 6)
  let θ_nat : ℕ := B_nat + 1
  let θ : ℝ := (θ_nat : ℝ)
  let K_nat : ℕ := 5 * θ_nat
  let K : ℝ := (K_nat : ℝ)
  let L_nat : ℕ := 5 * θ_nat
  let L : ℝ := (L_nat : ℝ)
  have hθ_pos : 0 < θ := Nat.cast_pos.mpr (by omega)
  have hK_eq : K = 5 * θ := by dsimp only [K, K_nat, θ]; push_cast; rfl
  have hL_eq : L = 5 * θ := by dsimp only [L, L_nat, θ]; push_cast; rfl
  have hL_pos_nat : 0 < L_nat := by omega
  have hL_pos : 0 < L := by linarith
  let p_proj : ∀ c : P, P → X c := msProjPt S_H hconnΓ
  let π : ∀ c : P, P → Set (X c) := msProj S_H hconnΓ
  have hπ_eq : ∀ ⦃i j : P⦄, i ≠ j → π i j = {p_proj i j} := fun _ _ _ ↦ rfl
  have hBBF : Metric.IsBBFProjection θ π := isBBFProjection_msProj hSH hrips hfine
  have hconn_proj : (Metric.projectionGraph π K).Connected :=
    hBBF.connected_projectionGraph (by linarith)
  have hstrong : ∀ ⦃x y z : P⦄, x ≠ y → y ≠ z → x ≠ z →
      θ < Metric.bbfDist π y x z → p_proj x y = p_proj x z :=
    fun x y z hxy hyz hxz hgt ↦ msProjPt_eq_of_gt hSH hrips hfine hxy hyz hxz hgt
  have hqt_proj : ∃ (T : Type u) (instT : MetricSpace T), @Metric.IsRealTree T instT ∧
      @Metric.IsQuasiIsometric P T hconn_proj.metricSpace.toPseudoMetricSpace
        instT.toPseudoMetricSpace :=
    exists_isRealTree_isQuasiIsometric_of_bottleneck hconn_proj
      (hBBF.exists_bottleneck_walk_projectionGraph p_proj hπ_eq hstrong (by linarith))
  have hπ_vert : ∀ ⦃i j : P⦄ ⦃p : X i⦄, p ∈ π i j →
      ∃ v : H i.1, p = MetricGraph.vertIncl v := by
    intro i j p hp
    have hp' : p = p_proj i j := hp
    rw [hp']
    dsimp only [p_proj, msProjPt]
    split_ifs <;> exact ⟨_, rfl⟩
  have hgeod_QT : @TauCeti.IsGeodesicSpace (Metric.QuasiTreeOfSpaces π K L)
      (hBBF.metricSpaceQuasiTreeOfSpaces hconn_proj hL_pos).toPseudoMetricSpace :=
    Metric.QuasiTreeOfSpaces.isGeodesicSpace_of_metricGraph
      (fun c ↦ connected_mulCayley (hSH c.1)) hBBF.nonempty_proj hπ_vert hconn_proj hL_pos_nat
  let instQT : MetricSpace (Metric.QuasiTreeOfSpaces π K L) :=
    hBBF.metricSpaceQuasiTreeOfSpaces hconn_proj hL_pos
  let coset0 : G → P := fun g ↦ ⟨k₀, (g : G ⧸ H k₀)⟩
  let vert0 : ∀ g : G, X (coset0 g) :=
    fun g ↦ MetricGraph.vertIncl (toPeripheral H (coset0 g) rfl)
  let Φ₁ : G → Metric.QuasiTreeOfSpaces π K L :=
    fun g ↦ Metric.QuasiTreeOfSpaces.pieceIncl π K L (coset0 g) (vert0 g)
  let Φ : G → (PUnit.{u + 1} → Metric.QuasiTreeOfSpaces π K L) × (G ⊕ P) :=
    fun g ↦ (fun _ ↦ Φ₁ g, .inl g)
  have hpiece_eq : ∀ {c c' : P} (_ : c = c') {x : G}
      (hx : (x : G ⧸ H c.1) = c.2) (hx' : (x : G ⧸ H c'.1) = c'.2),
      Metric.QuasiTreeOfSpaces.pieceIncl π K L c
        (MetricGraph.vertIncl (toPeripheral H c hx)) =
      Metric.QuasiTreeOfSpaces.pieceIncl π K L c'
        (MetricGraph.vertIncl (toPeripheral H c' hx')) := by
    rintro c _ rfl x hx hx'; rfl
  let M4 : ℕ := detourBound S H S_H 4
  have hadj_Φ₁ : ∀ {g h : G}, (SimpleGraph.mulCayley S).Adj g h →
      @Dist.dist _ instQT.toDist (Φ₁ g) (Φ₁ h) ≤ (2 * M4 + L_nat : ℝ) := by
    intro g h hadj
    let c₁ := coset0 g
    let c₂ := coset0 h
    have hadjΓ : (conedOffCayleyGraph S H).Adj (.inl g) (.inl h) :=
      (conedOffCayleyGraph_adj_inl_inl S H g h).mpr ((SimpleGraph.mulCayley_adj S g h).mp hadj)
    by_cases hc : c₁ = c₂
    · have hq : (h : G ⧸ H c₁.1) = c₁.2 := by rw [hc]
      have hΦh : Φ₁ h = Metric.QuasiTreeOfSpaces.pieceIncl π K L c₁
          (MetricGraph.vertIncl (toPeripheral H c₁ hq)) :=
        hpiece_eq hc.symm rfl hq
      rw [show Φ₁ g = Metric.QuasiTreeOfSpaces.pieceIncl π K L c₁ (vert0 g) from rfl, hΦh]
      have hle_in : @Dist.dist _ instQT.toDist
          (Metric.QuasiTreeOfSpaces.pieceIncl π K L c₁ (vert0 g))
          (Metric.QuasiTreeOfSpaces.pieceIncl π K L c₁
            (MetricGraph.vertIncl (toPeripheral H c₁ hq))) ≤
          @Dist.dist _ (instX c₁).toDist (vert0 g)
            (MetricGraph.vertIncl (toPeripheral H c₁ hq)) :=
        Metric.QuasiTreeOfSpaces.pieceIncl_dist_le hL_pos.le c₁ _ _
      have hvd : @Dist.dist _ (instX c₁).toDist (vert0 g)
          (MetricGraph.vertIncl (toPeripheral H c₁ hq)) =
          (signedWordDist (S_H c₁.1) (toPeripheral H c₁ rfl) (toPeripheral H c₁ hq) : ℝ) := by
        rw [MetricGraph.dist_vertIncl (connected_mulCayley (hSH c₁.1)),
          mulCayley_dist_eq_signedWordDist (hSH c₁.1)]
      let w1 : (conedOffCayleyGraph S H).Walk (.inl g) (.inl h) :=
        SimpleGraph.Walk.cons hadjΓ .nil
      have hw1_not : Sum.inr c₁ ∉ w1.support := by simp [w1]
      have hbd := signedWordDist_toPeripheral_le_detourBound hfine S_H
        (rfl : (g : G ⧸ H c₁.1) = c₁.2) hq w1 (by simp [w1] : w1.length ≤ 4) hw1_not
      have hbdR : (signedWordDist (S_H c₁.1) (toPeripheral H c₁ rfl)
          (toPeripheral H c₁ hq) : ℝ) ≤ (M4 : ℝ) := by exact_mod_cast hbd
      have hL_nn : (0 : ℝ) ≤ (L_nat : ℝ) := Nat.cast_nonneg _
      have hM4_nn : (0 : ℝ) ≤ (M4 : ℝ) := Nat.cast_nonneg _
      linarith
    · have hw12_dist : (conedOffCayleyGraph S H).dist (.inr c₁) (.inr c₂) ≤ 3 := by
        let w12 : (conedOffCayleyGraph S H).Walk (.inr c₁) (.inr c₂) :=
          .cons ((conedOffCayleyGraph_adj_inr_inl S H c₁ g).mpr rfl)
            (.cons hadjΓ (.cons ((conedOffCayleyGraph_adj_inl_inr S H h c₂).mpr rfl) .nil))
        exact (SimpleGraph.dist_le w12).trans (by simp [w12])
      have hadj_proj : (Metric.projectionGraph π K).Adj c₁ c₂ := by
        rw [Metric.projectionGraph_adj_iff_forall]
        refine ⟨hc, fun w hwc₁ hwc₂ ↦ ?_⟩
        let γ := hconnΓ.geodesicWalk (.inr c₁) (.inr c₂)
        have hγ : γ.IsGeodesic := hconnΓ.isGeodesic_geodesicWalk (.inr c₁) (.inr c₂)
        have hγ_len : γ.length ≤ 3 := by rw [hconnΓ.geodesicWalk_length]; exact hw12_dist
        have hnot : Sum.inr w ∉ γ.support :=
          notMem_support_inr_of_length_le_three hγ_len hwc₁ hwc₂
        rw [bbfDist_msProj hSH hconnΓ hwc₁.symm hwc₂.symm]
        have hbd := dist_coneProj_le_of_notMem_geodesic hSH hrips hfine hγ hnot
          (msProjG_mem hconnΓ w c₁ hwc₁) (msProjG_mem hconnΓ w c₂ hwc₂)
        have hbdR : (signedWordDist (S_H w.1)
            (toPeripheral H w (coneProj_adj (msProjG_mem hconnΓ w c₁ hwc₁)))
            (toPeripheral H w (coneProj_adj (msProjG_mem hconnΓ w c₂ hwc₂))) : ℝ) ≤ θ := by
          dsimp only [θ, θ_nat]
          exact_mod_cast (hbd.trans (Nat.le_succ B_nat))
        linarith
      have hdet_end : ∀ (a b : G) (ca cb : P) (hca : (a : G ⧸ H ca.1) = ca.2)
          (hcb : (b : G ⧸ H cb.1) = cb.2) (hne : ca ≠ cb)
          (hab : (conedOffCayleyGraph S H).Adj (.inl a) (.inl b))
          (hd3 : (conedOffCayleyGraph S H).dist (.inr ca) (.inr cb) ≤ 3),
          signedWordDist (S_H ca.1) (toPeripheral H ca hca)
            (toPeripheral H ca (coneProj_adj (msProjG_mem hconnΓ ca cb hne))) ≤ M4 := by
        intro a b ca cb hca hcb hne hab hd3
        let x := msProjG hconnΓ ca cb hne
        have hx := msProjG_mem hconnΓ ca cb hne
        let α := hconnΓ.geodesicWalk (.inl x) (.inr cb)
        have hα_len : α.length + 1 = (conedOffCayleyGraph S H).dist (.inr ca) (.inr cb) := by
          rw [hconnΓ.geodesicWalk_length]; exact hx.2
        have hcons_geod : (SimpleGraph.Walk.cons hx.1 α).IsGeodesic := by
          rw [SimpleGraph.Walk.isGeodesic_iff, SimpleGraph.Walk.length_cons]; exact hα_len
        have hα_not : Sum.inr ca ∉ α.support :=
          ((SimpleGraph.Walk.cons_isPath_iff hx.1 α).mp hcons_geod.isPath).2
        let w_ab : (conedOffCayleyGraph S H).Walk (.inl a) (.inr cb) :=
          .cons hab (.cons ((conedOffCayleyGraph_adj_inl_inr S H b cb).mpr hcb) .nil)
        have hw_ab_not : Sum.inr ca ∉ w_ab.support := by
          simp [w_ab, hne]
        let w_tot : (conedOffCayleyGraph S H).Walk (.inl a) (.inl x) := w_ab.append α.reverse
        have hw_tot_not : Sum.inr ca ∉ w_tot.support := by
          intro hm
          dsimp only [w_tot] at hm
          rw [SimpleGraph.Walk.support_append] at hm
          rcases List.mem_append.mp hm with h1 | h2
          · exact hw_ab_not h1
          · have h2' := List.tail_subset _ h2
            rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h2'
            exact hα_not h2'
        have hw_tot_len : w_tot.length ≤ 4 := by
          dsimp only [w_tot, w_ab]
          rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
          simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil]
          omega
        exact signedWordDist_toPeripheral_le_detourBound hfine S_H hca (coneProj_adj hx) w_tot
          hw_tot_len hw_tot_not
      have hd_g : @Dist.dist _ instQT.toDist (Φ₁ g)
          (Metric.QuasiTreeOfSpaces.pieceIncl π K L c₁ (p_proj c₁ c₂)) ≤ (M4 : ℝ) := by
        refine (Metric.QuasiTreeOfSpaces.pieceIncl_dist_le hL_pos.le c₁ _ _).trans ?_
        rw [dist_msProjPt_vertIncl hSH hconnΓ hc rfl]
        exact_mod_cast hdet_end g h c₁ c₂ rfl rfl hc hadjΓ hw12_dist
      have hd_mid : @Dist.dist _ instQT.toDist
          (Metric.QuasiTreeOfSpaces.pieceIncl π K L c₁ (p_proj c₁ c₂))
          (Metric.QuasiTreeOfSpaces.pieceIncl π K L c₂ (p_proj c₂ c₁)) = L :=
        Metric.QuasiTreeOfSpaces.dist_pieceIncl_eq_of_adj (π := π) (K := K) hL_pos.le
          hadj_proj rfl rfl
      have hd_h : @Dist.dist _ instQT.toDist
          (Metric.QuasiTreeOfSpaces.pieceIncl π K L c₂ (p_proj c₂ c₁)) (Φ₁ h) ≤ (M4 : ℝ) := by
        rw [@dist_comm _ instQT.toPseudoMetricSpace]
        refine (Metric.QuasiTreeOfSpaces.pieceIncl_dist_le hL_pos.le c₂ _ _).trans ?_
        rw [dist_msProjPt_vertIncl hSH hconnΓ (Ne.symm hc) rfl]
        have hw21 : (conedOffCayleyGraph S H).dist (.inr c₂) (.inr c₁) ≤ 3 := by
          rw [SimpleGraph.dist_comm]; exact hw12_dist
        exact_mod_cast hdet_end h g c₂ c₁ rfl rfl (Ne.symm hc) hadjΓ.symm hw21
      have htri4 := @dist_triangle4 _ instQT.toPseudoMetricSpace (Φ₁ g)
        (Metric.QuasiTreeOfSpaces.pieceIncl π K L c₁ (p_proj c₁ c₂))
        (Metric.QuasiTreeOfSpaces.pieceIncl π K L c₂ (p_proj c₂ c₁)) (Φ₁ h)
      have hL_cast : L = (L_nat : ℝ) := rfl
      linarith
  have hupper_Φ₁ : ∀ g h : G,
      @Dist.dist _ instQT.toDist (Φ₁ g) (Φ₁ h) ≤
        (2 * M4 + L_nat : ℝ) * (signedWordDist S g h : ℝ) := by
    have hwalk : ∀ {a b : G} (w : (SimpleGraph.mulCayley S).Walk a b),
        @Dist.dist _ instQT.toDist (Φ₁ a) (Φ₁ b) ≤ (2 * M4 + L_nat : ℝ) * (w.length : ℝ) := by
      intro a b w
      induction w with
      | nil => simp
      | @cons a m b hadj rest ih =>
        have hstep := hadj_Φ₁ hadj
        have htri := @dist_triangle _ instQT.toPseudoMetricSpace (Φ₁ a) (Φ₁ m) (Φ₁ b)
        simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
        linarith
    intro g h
    let w := (connected_mulCayley hS).geodesicWalk g h
    have hlen : w.length = signedWordDist S g h := by
      rw [(connected_mulCayley hS).geodesicWalk_length, mulCayley_dist_eq_signedWordDist hS]
    rw [← hlen]
    exact hwalk w
  let M_S_set : Set ℕ := insert 1 (Set.range fun k : κ ↦ (H k).subtypeLipschitzConst (S_H k) S)
  have hMS_bdd : BddAbove M_S_set := ((Set.finite_range _).insert 1).bddAbove
  let M_S : ℕ := sSup M_S_set
  have hMS_le : ∀ k : κ, (H k).subtypeLipschitzConst (S_H k) S ≤ M_S := fun k ↦
    le_csSup hMS_bdd (Set.mem_insert_of_mem 1 ⟨k, rfl⟩)
  let L_up : ℝ := (2 * M4 + L_nat : ℝ)
  let L_low : ℝ := 1 + (M_S : ℝ) * (10 + 15 * θ)
  let L_G : ℝ := max L_up L_low
  have hL_up_ge1 : 1 ≤ L_up := by
    dsimp only [L_up]
    have h1 : (1 : ℝ) ≤ (L_nat : ℝ) := by exact_mod_cast hL_pos_nat
    have h2 : (0 : ℝ) ≤ (M4 : ℝ) := Nat.cast_nonneg _
    linarith
  have hL_low_ge1 : 1 ≤ L_low := by
    dsimp only [L_low]
    have hnn : 0 ≤ (M_S : ℝ) * (10 + 15 * θ) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    linarith
  have hLG_ge1 : 1 ≤ L_G := le_trans hL_low_ge1 (le_max_right _ _)
  have hLG_pos : 0 < L_G := lt_of_lt_of_le zero_lt_one hLG_ge1
  have hlower_G : ∀ g h : G, (signedWordDist S g h : ℝ) ≤
      L_low * max (@Dist.dist _ instQT.toDist (Φ₁ g) (Φ₁ h))
        (((conedOffCayleyGraph S H).dist (.inl g) (.inl h) : ℕ) : ℝ) := by
    intro g h
    let c₁ := coset0 g
    let c₂ := coset0 h
    let D_C : ℝ := @Dist.dist _ instQT.toDist (Φ₁ g) (Φ₁ h)
    let D_Γ : ℝ := (((conedOffCayleyGraph S H).dist (.inl g) (.inl h) : ℕ) : ℝ)
    have hDC_nn : 0 ≤ D_C := @dist_nonneg _ instQT.toPseudoMetricSpace _ _
    have hDΓ_nn : 0 ≤ D_Γ := Nat.cast_nonneg _
    by_cases hc : c₁ = c₂
    · have hq : (h : G ⧸ H c₁.1) = c₁.2 := by rw [hc]
      have hΦh : Φ₁ h = Metric.QuasiTreeOfSpaces.pieceIncl π K L c₁
          (MetricGraph.vertIncl (toPeripheral H c₁ hq)) :=
        hpiece_eq hc.symm rfl hq
      have hproj := Metric.QuasiTreeOfSpaces.dist_projPoint_le_dist_pieceIncl hBBF p_proj hπ_eq
        (by linarith : K ≤ L) hL_pos.le hconn_proj c₁ c₁ c₁ (vert0 g)
        (MetricGraph.vertIncl (toPeripheral H c₁ hq))
      simp only [Metric.projPoint_same] at hproj
      rw [MetricGraph.dist_vertIncl (connected_mulCayley (hSH c₁.1)),
        mulCayley_dist_eq_signedWordDist (hSH c₁.1)] at hproj
      have hDC_eq : @Dist.dist _ instQT.toDist
          (Metric.QuasiTreeOfSpaces.pieceIncl π K L c₁ (vert0 g))
          (Metric.QuasiTreeOfSpaces.pieceIncl π K L c₁
            (MetricGraph.vertIncl (toPeripheral H c₁ hq))) = D_C := by
        rw [← hΦh]
      rw [hDC_eq] at hproj
      have hS_le_nat : signedWordDist S g h ≤
          M_S * signedWordDist (S_H c₁.1) (toPeripheral H c₁ rfl) (toPeripheral H c₁ hq) := by
        rw [← signedWordDist_coe_toPeripheral H S c₁ (rfl : (g : G ⧸ H c₁.1) = c₁.2) hq]
        exact ((H c₁.1).lipschitz_signedWordDist_subtype (hSH_fin c₁.1) (hSH c₁.1) hS _ _).trans
          (Nat.mul_le_mul_right _ (hMS_le c₁.1))
      have hS_le : (signedWordDist S g h : ℝ) ≤ (M_S : ℝ) * D_C := by
        have hcast : (signedWordDist S g h : ℝ) ≤
            (M_S : ℝ) * (signedWordDist (S_H c₁.1) (toPeripheral H c₁ rfl)
              (toPeripheral H c₁ hq) : ℝ) := by exact_mod_cast hS_le_nat
        exact hcast.trans (mul_le_mul_of_nonneg_left hproj (Nat.cast_nonneg _))
      have hDC_max : D_C ≤ max D_C D_Γ := le_max_left _ _
      have hMS_le_L : (M_S : ℝ) ≤ L_low := by
        dsimp only [L_low]
        have : (M_S : ℝ) ≤ (M_S : ℝ) * (10 + 15 * θ) :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)
        linarith
      calc
        (signedWordDist S g h : ℝ) ≤ (M_S : ℝ) * D_C := hS_le
        _ ≤ (M_S : ℝ) * max D_C D_Γ := mul_le_mul_of_nonneg_left hDC_max (Nat.cast_nonneg _)
        _ ≤ L_low * max D_C D_Γ :=
          mul_le_mul_of_nonneg_right hMS_le_L (le_trans hDC_nn hDC_max)
    · have hDΓ_ge1 : 1 ≤ D_Γ := by
        have hpos : 0 < (conedOffCayleyGraph S H).dist (.inl g) (.inl h) := by
          refine Nat.pos_of_ne_zero fun h0 ↦ hc ?_
          have hgh : g = h := Sum.inl.inj (hconnΓ.dist_eq_zero_iff.mp h0)
          simp [c₁, c₂, coset0, hgh]
        dsimp only [D_Γ]
        exact_mod_cast hpos
      let F : Finset P :=
        (hBBF.finite_bbfInterval (by linarith : θ ≤ K + 4 * θ) c₁ c₂).toFinset
      let Bnd : P → ℝ := fun c ↦
        if c = c₁ ∨ c = c₂ then D_C + 2 * θ
        else if c ∈ F then 2 * Metric.bbfDist π c c₁ c₂
        else 11 * θ
      let γ := hconnΓ.geodesicWalk (.inl g) (.inl h)
      have hγ : γ.IsGeodesic := hconnΓ.isGeodesic_geodesicWalk (.inl g) (.inl h)
      have hγ_len : γ.length = (conedOffCayleyGraph S H).dist (.inl g) (.inl h) :=
        hconnΓ.geodesicWalk_length (.inl g) (.inl h)
      have hMlip_le_θ : (detourBound S H S_H (4 * δ + 6) : ℝ) ≤ θ := by
        have hle1 : detourBound S H S_H (4 * δ + 6) ≤ detourBound S H S_H (8 * δ + 6) :=
          detourBound_mono hfine S_H (by omega)
        dsimp only [θ]
        exact_mod_cast (by omega : detourBound S H S_H (4 * δ + 6) ≤ θ_nat)
      have htriple : ∀ (i : ℕ) (_ : i + 2 ≤ γ.length) (u v : G) (c : P),
          γ.getVert i = .inl u → γ.getVert (i + 1) = .inr c → γ.getVert (i + 2) = .inl v →
          ∀ (hu : (u : G ⧸ H c.1) = c.2) (hv : (v : G ⧸ H c.1) = c.2),
          (signedWordDist (S_H c.1) (toPeripheral H c hu) (toPeripheral H c hv) : ℝ) ≤ Bnd c := by
        intro i hi u v c hgi hg1 hg2 hu hv
        have hu_proj : u ∈ ConeProj S H c (.inl g) := by
          refine ⟨hu, ?_⟩
          have hd1 := hγ.dist_getVert (Nat.zero_le i) (by omega)
          have hd2 := hγ.dist_getVert (Nat.zero_le (i + 1)) (by omega)
          rw [SimpleGraph.Walk.getVert_zero, hgi, SimpleGraph.dist_comm] at hd1
          rw [SimpleGraph.Walk.getVert_zero, hg1, SimpleGraph.dist_comm] at hd2
          omega
        have hv_proj : v ∈ ConeProj S H c (.inl h) := by
          refine ⟨hv, ?_⟩
          have hd1 := hγ.dist_getVert (by omega : i + 2 ≤ γ.length) le_rfl
          have hd2 := hγ.dist_getVert (by omega : i + 1 ≤ γ.length) le_rfl
          rw [SimpleGraph.Walk.getVert_length, hg2] at hd1
          rw [SimpleGraph.Walk.getVert_length, hg1] at hd2
          omega
        have hproj_g_c1 : ∀ hne : c ≠ c₁,
            (signedWordDist (S_H c.1) (toPeripheral H c hu)
              (toPeripheral H c (coneProj_adj (msProjG_mem hconnΓ c c₁ hne))) : ℝ) ≤ θ := by
          intro hne
          have hd1 : (conedOffCayleyGraph S H).dist (.inl g) (.inr c₁) ≤ 1 := by
            rw [(SimpleGraph.dist_eq_one_iff_adj (G := conedOffCayleyGraph S H)).mpr
              ((conedOffCayleyGraph_adj_inl_inr S H g c₁).mpr rfl)]
          have hstep := dist_coneProj_le_of_dist_le_one S_H hrips hfine
            Sum.inl_ne_inr (fun h ↦ hne (Sum.inr.inj h).symm) hd1 hu_proj
            (msProjG_mem hconnΓ c c₁ hne)
          exact (Nat.cast_le.mpr hstep).trans hMlip_le_θ
        have hproj_h_c2 : ∀ hne : c ≠ c₂,
            (signedWordDist (S_H c.1)
              (toPeripheral H c (coneProj_adj (msProjG_mem hconnΓ c c₂ hne)))
              (toPeripheral H c hv) : ℝ) ≤ θ := by
          intro hne
          have hd1 : (conedOffCayleyGraph S H).dist (.inr c₂) (.inl h) ≤ 1 := by
            rw [(SimpleGraph.dist_eq_one_iff_adj (G := conedOffCayleyGraph S H)).mpr
              ((conedOffCayleyGraph_adj_inr_inl S H c₂ h).mpr rfl)]
          have hstep := dist_coneProj_le_of_dist_le_one S_H hrips hfine
            (fun h ↦ hne (Sum.inr.inj h).symm) Sum.inl_ne_inr hd1
            (msProjG_mem hconnΓ c c₂ hne) hv_proj
          exact (Nat.cast_le.mpr hstep).trans hMlip_le_θ
        by_cases hc1 : c = c₁
        · subst hc1
          have hB : Bnd c₁ = D_C + 2 * θ := by simp [Bnd]
          rw [hB]
          have hd_ug : (signedWordDist (S_H c₁.1) (toPeripheral H c₁ hu)
              (toPeripheral H c₁ (rfl : (g : G ⧸ H c₁.1) = c₁.2)) : ℝ) ≤ θ := by
            have hd0 : (conedOffCayleyGraph S H).dist (.inl g) (.inl g) ≤ 1 := by simp
            have hstep := dist_coneProj_le_of_dist_le_one S_H hrips hfine
              Sum.inl_ne_inr Sum.inl_ne_inr hd0 hu_proj (mem_coneProj_self_of_adj rfl)
            exact (Nat.cast_le.mpr hstep).trans hMlip_le_θ
          have hd_mid : (signedWordDist (S_H c₁.1) (toPeripheral H c₁ rfl)
              (toPeripheral H c₁ (coneProj_adj (msProjG_mem hconnΓ c₁ c₂ hc))) : ℝ) ≤ D_C := by
            have hpr := Metric.QuasiTreeOfSpaces.dist_projPoint_le_dist_pieceIncl hBBF p_proj hπ_eq
              (by linarith : K ≤ L) hL_pos.le hconn_proj c₁ c₁ c₂ (vert0 g) (vert0 h)
            simp only [Metric.projPoint_same, Metric.projPoint_ne p_proj (Ne.symm hc)] at hpr
            rw [dist_msProjPt_vertIncl hSH hconnΓ hc rfl] at hpr
            exact hpr
          have hd_vh := hproj_h_c2 hc
          have htri1 : (signedWordDist (S_H c₁.1) (toPeripheral H c₁ hu)
              (toPeripheral H c₁ hv) : ℝ) ≤
              (signedWordDist (S_H c₁.1) (toPeripheral H c₁ hu) (toPeripheral H c₁ rfl) : ℝ) +
              (signedWordDist (S_H c₁.1) (toPeripheral H c₁ rfl) (toPeripheral H c₁ hv) : ℝ) := by
            exact_mod_cast signedWordDist_triangle (hSH c₁.1) _ _ _
          have htri2 : (signedWordDist (S_H c₁.1) (toPeripheral H c₁ rfl)
              (toPeripheral H c₁ hv) : ℝ) ≤
              (signedWordDist (S_H c₁.1) (toPeripheral H c₁ rfl)
                (toPeripheral H c₁ (coneProj_adj (msProjG_mem hconnΓ c₁ c₂ hc))) : ℝ) +
              (signedWordDist (S_H c₁.1)
                (toPeripheral H c₁ (coneProj_adj (msProjG_mem hconnΓ c₁ c₂ hc)))
                (toPeripheral H c₁ hv) : ℝ) := by
            exact_mod_cast signedWordDist_triangle (hSH c₁.1) _ _ _
          linarith
        · by_cases hc2 : c = c₂
          · subst hc2
            have hB : Bnd c₂ = D_C + 2 * θ := by simp [Bnd]
            rw [hB]
            have hd_ug := hproj_g_c1 hc1
            have hd_mid : (signedWordDist (S_H c₂.1)
                (toPeripheral H c₂ (coneProj_adj (msProjG_mem hconnΓ c₂ c₁ hc1)))
                (toPeripheral H c₂ (rfl : (h : G ⧸ H c₂.1) = c₂.2)) : ℝ) ≤ D_C := by
              have hpr := Metric.QuasiTreeOfSpaces.dist_projPoint_le_dist_pieceIncl hBBF p_proj
                hπ_eq (by linarith : K ≤ L) hL_pos.le hconn_proj c₂ c₁ c₂ (vert0 g) (vert0 h)
              simp only [Metric.projPoint_same, Metric.projPoint_ne p_proj (Ne.symm hc1)] at hpr
              rw [@dist_comm _ (instX c₂).toPseudoMetricSpace,
                dist_msProjPt_vertIncl hSH hconnΓ hc1 rfl, signedWordDist_comm] at hpr
              exact hpr
            have hd_vh : (signedWordDist (S_H c₂.1)
                (toPeripheral H c₂ (rfl : (h : G ⧸ H c₂.1) = c₂.2))
                (toPeripheral H c₂ hv) : ℝ) ≤ θ := by
              have hd0 : (conedOffCayleyGraph S H).dist (.inl h) (.inl h) ≤ 1 := by simp
              have hstep := dist_coneProj_le_of_dist_le_one S_H hrips hfine
                Sum.inl_ne_inr Sum.inl_ne_inr hd0 (mem_coneProj_self_of_adj rfl) hv_proj
              exact (Nat.cast_le.mpr hstep).trans hMlip_le_θ
            have htri1 : (signedWordDist (S_H c₂.1) (toPeripheral H c₂ hu)
                (toPeripheral H c₂ hv) : ℝ) ≤
                (signedWordDist (S_H c₂.1) (toPeripheral H c₂ hu)
                  (toPeripheral H c₂ (coneProj_adj (msProjG_mem hconnΓ c₂ c₁ hc1))) : ℝ) +
                (signedWordDist (S_H c₂.1)
                  (toPeripheral H c₂ (coneProj_adj (msProjG_mem hconnΓ c₂ c₁ hc1)))
                  (toPeripheral H c₂ hv) : ℝ) := by
              exact_mod_cast signedWordDist_triangle (hSH c₂.1) _ _ _
            have htri2 : (signedWordDist (S_H c₂.1)
                (toPeripheral H c₂ (coneProj_adj (msProjG_mem hconnΓ c₂ c₁ hc1)))
                (toPeripheral H c₂ hv) : ℝ) ≤
                (signedWordDist (S_H c₂.1)
                  (toPeripheral H c₂ (coneProj_adj (msProjG_mem hconnΓ c₂ c₁ hc1)))
                  (toPeripheral H c₂ rfl) : ℝ) +
                (signedWordDist (S_H c₂.1) (toPeripheral H c₂ rfl)
                  (toPeripheral H c₂ hv) : ℝ) := by
              exact_mod_cast signedWordDist_triangle (hSH c₂.1) _ _ _
            linarith
          · have hd_ug := hproj_g_c1 hc1
            have hd_vh := hproj_h_c2 hc2
            have hd_mid : (signedWordDist (S_H c.1)
                (toPeripheral H c (coneProj_adj (msProjG_mem hconnΓ c c₁ hc1)))
                (toPeripheral H c (coneProj_adj (msProjG_mem hconnΓ c c₂ hc2))) : ℝ) =
                Metric.bbfDist π c c₁ c₂ :=
              (bbfDist_msProj hSH hconnΓ (Ne.symm hc1) (Ne.symm hc2)).symm
            have htri1 : (signedWordDist (S_H c.1) (toPeripheral H c hu)
                (toPeripheral H c hv) : ℝ) ≤
                (signedWordDist (S_H c.1) (toPeripheral H c hu)
                  (toPeripheral H c (coneProj_adj (msProjG_mem hconnΓ c c₁ hc1))) : ℝ) +
                (signedWordDist (S_H c.1)
                  (toPeripheral H c (coneProj_adj (msProjG_mem hconnΓ c c₁ hc1)))
                  (toPeripheral H c hv) : ℝ) := by
              exact_mod_cast signedWordDist_triangle (hSH c.1) _ _ _
            have htri2 : (signedWordDist (S_H c.1)
                (toPeripheral H c (coneProj_adj (msProjG_mem hconnΓ c c₁ hc1)))
                (toPeripheral H c hv) : ℝ) ≤
                (signedWordDist (S_H c.1)
                  (toPeripheral H c (coneProj_adj (msProjG_mem hconnΓ c c₁ hc1)))
                  (toPeripheral H c (coneProj_adj (msProjG_mem hconnΓ c c₂ hc2))) : ℝ) +
                (signedWordDist (S_H c.1)
                  (toPeripheral H c (coneProj_adj (msProjG_mem hconnΓ c c₂ hc2)))
                  (toPeripheral H c hv) : ℝ) := by
              exact_mod_cast signedWordDist_triangle (hSH c.1) _ _ _
            have htot : (signedWordDist (S_H c.1) (toPeripheral H c hu)
                (toPeripheral H c hv) : ℝ) ≤ Metric.bbfDist π c c₁ c₂ + 2 * θ := by linarith
            by_cases hcF : c ∈ F
            · have hB : Bnd c = 2 * Metric.bbfDist π c c₁ c₂ := by simp [Bnd, hc1, hc2, hcF]
              rw [hB]
              have hcF' : c ∈ Metric.bbfInterval π (K + 4 * θ) c₁ c₂ := by simpa [F] using hcF
              linarith [hcF'.2.2.2]
            · have hB : Bnd c = 11 * θ := by simp [Bnd, hc1, hc2, hcF]
              rw [hB]
              have hnotF : ¬ (K + 4 * θ < Metric.bbfDist π c c₁ c₂) := fun hgt ↦
                hcF (by simpa [F] using (⟨hc, hc1, hc2, hgt⟩ :
                  c ∈ Metric.bbfInterval π (K + 4 * θ) c₁ c₂))
              linarith
      have hdecomp := walk_signedWordDist_le hS hSH_fin hSH M_S hMS_le Bnd γ le_rfl htriple
      have hnodup : (coneList γ).Nodup := by
        dsimp only [coneList]
        exact filterMap_inr_nodup hγ.isPath.support_nodup
      let S_cone : Finset P := (coneList γ).toFinset
      have hsum_eq : ((coneList γ).map Bnd).sum = ∑ c ∈ S_cone, Bnd c :=
        list_map_sum_eq_toFinset_sum Bnd hnodup
      have hcard_le : (S_cone.card : ℝ) ≤ D_Γ := by
        have h1 : S_cone.card ≤ (coneList γ).length := List.toFinset_card_le (coneList γ)
        have h2 : (coneList γ).length ≤ γ.length := coneList_length_le γ
        have h3 : S_cone.card ≤ (conedOffCayleyGraph S H).dist (.inl g) (.inl h) := by omega
        dsimp only [D_Γ]
        exact_mod_cast h3
      have hpt : ∀ c ∈ S_cone, Bnd c ≤
          (if c = c₁ ∨ c = c₂ then D_C + 2 * θ else 0) +
          (if c ∈ F then 2 * Metric.bbfDist π c c₁ c₂ else 0) + 11 * θ := by
        intro c _
        have hnn_bbf : 0 ≤ 2 * Metric.bbfDist π c c₁ c₂ :=
          mul_nonneg (by norm_num) (Metric.bbfDist_nonneg π c c₁ c₂)
        dsimp only [Bnd]
        split_ifs <;> linarith
      have hsum_split : ∑ c ∈ S_cone, Bnd c ≤
          (∑ c ∈ S_cone, if c = c₁ ∨ c = c₂ then D_C + 2 * θ else 0) +
          (∑ c ∈ S_cone, if c ∈ F then 2 * Metric.bbfDist π c c₁ c₂ else 0) +
          ∑ _ ∈ S_cone, (11 * θ) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum hpt
      have hsum1 : (∑ c ∈ S_cone, if c = c₁ ∨ c = c₂ then D_C + 2 * θ else 0) ≤
          2 * D_C + 4 * θ := by
        rw [← Finset.sum_filter]
        have hsub1 : S_cone.filter (fun c ↦ c = c₁ ∨ c = c₂) ⊆ {c₁, c₂} := by
          intro c hc_m
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hc_m ⊢
          exact hc_m.2
        have hcard1 : (S_cone.filter (fun c ↦ c = c₁ ∨ c = c₂)).card ≤ 2 :=
          (Finset.card_le_card hsub1).trans (Finset.card_le_two)
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcard1R : ((S_cone.filter (fun c ↦ c = c₁ ∨ c = c₂)).card : ℝ) ≤ 2 := by
          exact_mod_cast hcard1
        nlinarith
      have hsum2 : (∑ c ∈ S_cone, if c ∈ F then 2 * Metric.bbfDist π c c₁ c₂ else 0) ≤
          8 * D_C := by
        rw [← Finset.sum_filter]
        have hsub2 : S_cone.filter (fun c ↦ c ∈ F) ⊆ F := fun c hc_m ↦ (Finset.mem_filter.mp hc_m).2
        have hle2 : ∑ c ∈ S_cone.filter (fun c ↦ c ∈ F), 2 * Metric.bbfDist π c c₁ c₂ ≤
            2 * ∑ c ∈ F, Metric.bbfDist π c c₁ c₂ := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub2
            (fun c _ _ ↦ mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Metric.bbfDist_nonneg π c c₁ c₂))
        have hbbf_sum := Metric.QuasiTreeOfSpaces.sum_bbfDist_le_four_mul_dist hBBF p_proj hπ_eq
          (by linarith : 5 * θ ≤ K) (by linarith : K ≤ L) hconn_proj c₁ c₂ (vert0 g) (vert0 h)
        change ∑ y ∈ F, Metric.bbfDist π y c₁ c₂ ≤ 4 * D_C at hbbf_sum
        linarith
      have hsum3 : (∑ _ ∈ S_cone, (11 * θ)) ≤ 11 * θ * D_Γ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        nlinarith
      have hsum_all : ∑ c ∈ S_cone, Bnd c ≤ (10 + 15 * θ) * max D_C D_Γ := by
        have hDC_m : D_C ≤ max D_C D_Γ := le_max_left _ _
        have hDΓ_m : D_Γ ≤ max D_C D_Γ := le_max_right _ _
        have h4θ : 4 * θ ≤ 4 * θ * D_Γ := le_mul_of_one_le_right (by linarith) hDΓ_ge1
        nlinarith
      have hγ_lenR : (γ.length : ℝ) = D_Γ := by
        dsimp only [D_Γ]
        exact_mod_cast hγ_len
      rw [hsum_eq, hγ_lenR] at hdecomp
      have hDΓ_m : D_Γ ≤ max D_C D_Γ := le_max_right _ _
      have hmul := mul_le_mul_of_nonneg_left hsum_all (Nat.cast_nonneg M_S)
      dsimp only [L_low]
      nlinarith
  refine ⟨hundist, PUnit.{u + 1}, inferInstance, fun _ ↦ P, fun _ c ↦ X c,
    fun _ c ↦ instX c, fun _ ↦ π, fun _ ↦ θ, fun _ ↦ K, fun _ ↦ L, fun _ ↦ hBBF,
    fun _ ↦ hL_pos, fun _ ↦ hconn_proj, 1, 1, fun _ c ↦ c.1,
    fun _ c ↦ MetricGraph.toVert (connected_mulCayley (hSH c.1)), L_G, 0, Φ,
    fun _ ↦ ⟨by linarith, by linarith⟩, fun _ ↦ hqt_proj,
    fun _ ↦ hgeod_QT, le_rfl, zero_le_one, fun _ c ↦ ?_, ?_⟩
  · exact MetricGraph.isQuasiIsometricEmbedding_toVert_wordMetricSpace (hSH c.1)
  · let instPi := @pseudoMetricSpacePi PUnit.{u + 1} _ inferInstance fun _ ↦
      instQT.toPseudoMetricSpace
    let instCone := (connected_conedOffCayleyGraph hS H).metricSpace.toPseudoMetricSpace
    let instProd := @Prod.pseudoMetricSpaceMax _ _ instPi instCone
    rw [@Metric.isQuasiIsometricEmbedding_iff G _
      (wordMetricSpace hS).toPseudoMetricSpace instProd]
    refine ⟨hLG_ge1, le_rfl, fun g h ↦ ?_⟩
    have hpi_eq : @Dist.dist _ instPi.toDist (fun _ : PUnit.{u + 1} ↦ Φ₁ g)
        (fun _ : PUnit.{u + 1} ↦ Φ₁ h) = @Dist.dist _ instQT.toDist (Φ₁ g) (Φ₁ h) :=
      le_antisymm
        ((@dist_pi_le_iff PUnit.{u + 1} _ _ (fun _ ↦ instQT.toPseudoMetricSpace) _ _ _
          (@dist_nonneg _ instQT.toPseudoMetricSpace _ _)).mpr fun _ ↦ le_rfl)
        (@dist_le_pi_dist PUnit.{u + 1} _ _ (fun _ ↦ instQT.toPseudoMetricSpace)
          (fun _ ↦ Φ₁ g) (fun _ ↦ Φ₁ h) PUnit.unit)
    have hprod_eq : @Dist.dist _ instProd.toDist (Φ g) (Φ h) =
        max (@Dist.dist _ instQT.toDist (Φ₁ g) (Φ₁ h))
          (((conedOffCayleyGraph S H).dist (.inl g) (.inl h) : ℕ) : ℝ) := by
      change max (@Dist.dist _ instPi.toDist (fun _ : PUnit.{u + 1} ↦ Φ₁ g)
        (fun _ : PUnit.{u + 1} ↦ Φ₁ h))
        (@Dist.dist _ instCone.toDist (.inl g) (.inl h)) = _
      rw [hpi_eq, (connected_conedOffCayleyGraph hS H).metricSpace_dist_eq]
    rw [hprod_eq, wordMetricSpace_dist_eq, sub_zero, add_zero, inv_mul_le_iff₀ hLG_pos]
    constructor
    · refine (hlower_G g h).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ?_)
      exact le_trans (Nat.cast_nonneg _) (le_max_right _ _)
    · refine max_le ?_ ?_
      · exact (hupper_Φ₁ g h).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
      · have hcone_le : (conedOffCayleyGraph S H).dist (.inl g) (.inl h) ≤
            signedWordDist S g h := by
          have hw := SimpleGraph.dist_le
            (liftWalkInl S H ((connected_mulCayley hS).geodesicWalk g h))
          rwa [liftWalkInl_length, (connected_mulCayley hS).geodesicWalk_length,
            mulCayley_dist_eq_signedWordDist hS] at hw
        have hcone_leR : (((conedOffCayleyGraph S H).dist (.inl g) (.inl h) : ℕ) : ℝ) ≤
            (signedWordDist S g h : ℝ) := by exact_mod_cast hcone_le
        exact hcone_leR.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hLG_ge1)

end MackaySistoConstruction

end Group
