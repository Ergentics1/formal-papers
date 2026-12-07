module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Order.Prod.Lex.Basic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.ExtremalGraphTheory.BlockBranch
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationBridge
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationKelmans
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationPath1

/-!
# Li–Ning (2021) Long-Path Theorem: Claims 1, 3, and 4

This module formalizes the lexicographic induction hypothesis `LiNingIH` (minimizing
`(k, |V|, |E \ {xy}|, |V|^3 - ∑ w, deg(w)^2)`) together with:
- Claim 1 (`liNing_claim1`): `{x, y}` is not a cut of `G` (`G - {x, y}` is connected).
- Claim 3 (`liNing_claim3`): for every non-feasible vertex `u ∉ {x, y}` (`deg_G(u) < k`),
  `N_G(u)` is a clique.
- Claim 4 (`liNing_claim4`): both `x` and `y` have at least two neighbors in `V \ {x, y}`.
-/

public section

open Finset SimpleGraph

namespace PaperLib.SimpleGraph

universe u

variable {V : Type u}

/-- Lexicographic induction hypothesis for Li–Ning (2021) Theorem 1.1:
minimizing `(k, |V|, |E \ {xy}|, |V|^3 - ∑ w, deg(w)^2)`. -/
abbrev LiNingIH.{v} (k n e s : ℕ) : Prop :=
  ∀ {W : Type v} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (a b : W), a ≠ b → ∀ (k' : ℕ),
    H.IsVertexConnected 2 →
    Fintype.card W - 1 ≤
      2 * (Finset.univ.filter fun z : W ↦ z ≠ a ∧ z ≠ b ∧ k' ≤ H.degree z).card →
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)))
      (k', Fintype.card W, (H.edgeFinset.erase s(a, b)).card,
        Fintype.card W ^ 3 - ∑ w : W, H.degree w ^ 2)
      (k, n, e, s) →
    ∃ P : H.Walk a b, P.IsPath ∧ k' ≤ P.length

lemma sum_sq_degree_le_cube [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] :
    ∑ w : V, G.degree w ^ 2 ≤ Fintype.card V ^ 3 := by
  have h1 : ∀ w : V, G.degree w ^ 2 ≤ Fintype.card V ^ 2 := fun w ↦ by
    have hlt := G.degree_lt_card_verts w
    exact Nat.pow_le_pow_left (le_of_lt hlt) 2
  calc ∑ w : V, G.degree w ^ 2
      ≤ ∑ _w : V, Fintype.card V ^ 2 := Finset.sum_le_sum fun w _ ↦ h1 w
    _ = Fintype.card V * Fintype.card V ^ 2 := by simp
    _ = Fintype.card V ^ 3 := by ring

/-- Helper: lift a simple `(a, b)`-path of length `≥ 2` in `G ⊔ fromEdgeSet {s(a, b)}` directly
into `G` (since any path using the edge `s(a, b)` has length `1`). -/
lemma exists_isPath_of_add_end_edge {G : SimpleGraph V} {a b : V} {k : ℕ} (hk2 : 2 ≤ k)
    (P : (G ⊔ SimpleGraph.fromEdgeSet {s(a, b)}).Walk a b) (hP : P.IsPath) (hk : k ≤ P.length) :
    ∃ Q : G.Walk a b, Q.IsPath ∧ k ≤ Q.length := by
  -- No step of `P` can be `s(a, b)` because `a, b` are endpoints and `P.length ≥ 2`.
  have hno_ab : ∀ {c d : V} (w : (G ⊔ SimpleGraph.fromEdgeSet {s(a, b)}).Walk c d),
      (∀ e ∈ w.edges, e ≠ s(a, b)) → ∃ q : G.Walk c d, q.support = w.support := by
    intro c d w
    induction w with
    | nil => intro _; exact ⟨.nil, rfl⟩
    | @cons c e d hce rest ih =>
      intro hno
      have hne : s(c, e) ≠ s(a, b) := hno s(c, e) List.mem_cons_self
      have hceG : G.Adj c e := by
        rcases hce with hG | ⟨hmem, _⟩
        · exact hG
        · exact (hne (Set.mem_singleton_iff.mp hmem)).elim
      obtain ⟨q, hqs⟩ := ih fun e' he' ↦ hno e' (List.mem_cons_of_mem _ he')
      exact ⟨Walk.cons hceG q, by rw [Walk.support_cons, Walk.support_cons, hqs]⟩
  have hP_no : ∀ e ∈ P.edges, e ≠ s(a, b) := by
    intro e he hEq
    cases P with
    | nil => simp at hk; omega
    | @cons _ c _ hac rest =>
      rw [Walk.edges_cons, List.mem_cons] at he
      rcases he with h1 | h2
      · rw [hEq] at h1
        have hc : c = b := by
          rcases Sym2.eq_iff.mp h1 with ⟨_, hcb⟩ | ⟨hac_eq, _⟩
          · exact hcb.symm
          · exact (hac.ne hac_eq).elim
        subst hc
        have hnd := hP.support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hnd
        have hrest0 : rest.length = 0 := by
          by_contra hpos
          cases rest with
          | nil => exact hpos rfl
          | @cons _ d _ hcd rest2 =>
            rw [Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.2.1 rest2.end_mem_support
        rw [Walk.length_cons, hrest0] at hk; omega
      · have ha_rest : a ∈ rest.support :=
          Walk.fst_mem_support_of_mem_edges rest (hEq ▸ h2)
        have hnd := hP.support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 ha_rest
  obtain ⟨Q, hQs⟩ := hno_ab P hP_no
  have hQp : Q.IsPath := by rw [Walk.isPath_def, hQs]; exact hP.support_nodup
  have hQl : Q.length = P.length := by
    have h1 := Walk.length_support Q; have h2 := Walk.length_support P; rw [hQs] at h1; omega
  exact ⟨Q, hQp, hQl ▸ hk⟩

/-! ### 1. Claim 1: `{x, y}` is not a cut of `G` -/

/-- **Li–Ning Claim 1**: in a minimal counterexample (`2 ≤ k`), `G - {x, y}` is connected. -/
theorem liNing_claim1 [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2 : G.IsVertexConnected 2) {x y : V} (hxy : x ≠ y) {k : ℕ} (hk2 : 2 ≤ k)
    (hF : Fintype.card V - 1 ≤
      2 * (Finset.univ.filter fun z : V ↦ z ≠ x ∧ z ≠ y ∧ k ≤ G.degree z).card)
    (hno : ¬ ∃ P : G.Walk x y, P.IsPath ∧ k ≤ P.length)
    (hIH : LiNingIH.{u} k (Fintype.card V) (G.edgeFinset.erase s(x, y)).card
      (Fintype.card V ^ 3 - ∑ w : V, G.degree w ^ 2)) :
    (G.induce ({x, y}ᶜ : Set V)).Preconnected := by
  classical
  by_contra hdisc
  have hex : ∃ a b : ({x, y}ᶜ : Set V), ¬ (G.induce ({x, y}ᶜ : Set V)).Reachable a b := by
    by_contra hall; push Not at hall; exact hdisc hall
  obtain ⟨a0, b0, hab0⟩ := hex
  let S : Finset V := Finset.univ.filter fun z : V ↦
    ∃ (hz : z ∈ ({x, y}ᶜ : Set V)), (G.induce ({x, y}ᶜ : Set V)).Reachable a0 ⟨z, hz⟩
  let T : Finset V := (Finset.univ.erase x |>.erase y) \ S
  have hxS : x ∉ S := fun h ↦ by
    obtain ⟨hz, _⟩ := (Finset.mem_filter.mp h).2; exact hz (Or.inl rfl)
  have hyS : y ∉ S := fun h ↦ by
    obtain ⟨hz, _⟩ := (Finset.mem_filter.mp h).2; exact hz (Or.inr rfl)
  have hxT : x ∉ T := fun h ↦ by
    have h1 := (Finset.mem_sdiff.mp h).1; simp at h1
  have hyT : y ∉ T := fun h ↦ by
    have h1 := (Finset.mem_sdiff.mp h).1; simp at h1
  have hS_ne : S.Nonempty :=
    ⟨a0.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a0.2, Reachable.refl _⟩⟩
  have hT_ne : T.Nonempty := ⟨b0.1, Finset.mem_sdiff.mpr
    ⟨Finset.mem_erase.mpr ⟨fun h ↦ b0.2 (Or.inr h),
      Finset.mem_erase.mpr ⟨fun h ↦ b0.2 (Or.inl h), Finset.mem_univ _⟩⟩,
    fun h ↦ by obtain ⟨_, hr⟩ := (Finset.mem_filter.mp h).2; exact hab0 hr⟩⟩
  have hS_closed : ∀ a ∈ S, ∀ b : V, G.Adj a b → b ≠ x → b ≠ y → b ∈ S := by
    intro a ha b hab hbx hby
    obtain ⟨ha_c, hra⟩ := (Finset.mem_filter.mp ha).2
    have hb_c : b ∈ ({x, y}ᶜ : Set V) := by simp [hbx, hby]
    have hadj : (G.induce ({x, y}ᶜ : Set V)).Adj ⟨a, ha_c⟩ ⟨b, hb_c⟩ := hab
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_c, hra.trans hadj.reachable⟩
  have hT_closed : ∀ a ∈ T, ∀ b : V, G.Adj a b → b ≠ x → b ≠ y → b ∈ T := by
    intro a ha b hab hbx hby
    have ha_notS := (Finset.mem_sdiff.mp ha).2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hby, Finset.mem_erase.mpr
      ⟨hbx, Finset.mem_univ _⟩⟩, fun hbS ↦ ha_notS ?_⟩
    have ha1 := (Finset.mem_sdiff.mp ha).1
    rw [Finset.mem_erase, Finset.mem_erase] at ha1
    exact hS_closed b hbS a hab.symm ha1.2.1 ha1.1
  -- Partition `V \ {x, y}` into `S` and `T`: one of them satisfies `|X| + 1 ≤ 2 * |F ∩ X|`!
  let F := Finset.univ.filter fun z : V ↦ z ≠ x ∧ z ≠ y ∧ k ≤ G.degree z
  have hS_sub : S ⊆ (Finset.univ.erase x).erase y := fun z hz ↦ by
    obtain ⟨hzc, _⟩ := (Finset.mem_filter.mp hz).2
    exact Finset.mem_erase.mpr ⟨fun h ↦ hzc (Or.inr h),
      Finset.mem_erase.mpr ⟨fun h ↦ hzc (Or.inl h), Finset.mem_univ _⟩⟩
  have hST_card : S.card + T.card = Fintype.card V - 2 := by
    have h1 := Finset.card_sdiff_add_card_eq_card hS_sub
    have h2' : ((Finset.univ.erase x).erase y).card = Fintype.card V - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
    change T.card + S.card = _ at h1; omega
  have hF_split : (F ∩ S).card + (F ∩ T).card = F.card := by
    have hdisj : Disjoint (F ∩ S) (F ∩ T) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz2).2).2 (Finset.mem_inter.mp hz1).2
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext z
    simp only [Finset.mem_union, Finset.mem_inter, T, Finset.mem_sdiff, Finset.mem_erase,
      Finset.mem_univ, and_true, F, Finset.mem_filter]
    tauto
  have hcut_contra : ∀ (X : Finset V), X.Nonempty → x ∉ X → y ∉ X →
      X.card + 2 < Fintype.card V →
      (∀ a ∈ X, ∀ b : V, G.Adj a b → b ≠ x → b ≠ y → b ∈ X) →
      X.card + 1 ≤ 2 * (F ∩ X).card → False := by
    intro X hX_ne hxX hyX hX_lt hX_cl hFX
    let U : Finset V := insert x (insert y X)
    let xU : (U : Set V) := ⟨x, Finset.mem_insert_self _ _⟩
    let yU : (U : Set V) := ⟨y, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
    let G' : SimpleGraph (U : Set V) :=
      (G.induce (U : Set V)) ⊔ SimpleGraph.fromEdgeSet {s(xU, yU)}
    have hG'2 : G'.IsVertexConnected 2 :=
      isVertexConnected_two_of_two_cut_add_edge h2 hxy hX_ne hxX hyX hX_cl
    have hU_card : Fintype.card (U : Set V) = X.card + 2 := by
      have h1 : Fintype.card (U : Set V) = U.card := by simp
      rw [h1, Finset.card_insert_of_notMem (by simp [hxy, hxX]), Finset.card_insert_of_notMem hyX]
    -- Every `z ∈ F ∩ X` has `G'.degree ⟨z, _⟩ = G.degree z ≥ k`!
    have hdeg_eq : ∀ (z : V) (hzX : z ∈ X),
        G'.degree ⟨z, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hzX)⟩ = G.degree z := by
      intro z hzX
      have hzx : z ≠ x := fun h ↦ hxX (h ▸ hzX)
      have hzy : z ≠ y := fun h ↦ hyX (h ▸ hzX)
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun w _ ↦ w.1) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun w hw ↦ ?_)
      · rw [mem_neighborFinset] at hw ⊢
        rcases hw with hG | ⟨hmem, _⟩
        · exact hG
        · have hmem' :
              s((⟨z, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hzX)⟩ : (U : Set V)), w) =
                s(xU, yU) := Set.mem_singleton_iff.mp hmem
          rcases Sym2.eq_iff.mp hmem' with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact (hzx (congrArg Subtype.val h1)).elim
          · exact (hzy (congrArg Subtype.val h1)).elim
      · rw [mem_neighborFinset] at hw
        have hwU : w ∈ U := by
          by_cases hwx : w = x
          · exact hwx ▸ Finset.mem_insert_self _ _
          · by_cases hwy : w = y
            · exact hwy ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hX_cl z hzX w hw hwx hwy))
        exact ⟨⟨w, hwU⟩, (G'.mem_neighborFinset _ _).mpr (Or.inl hw), rfl⟩
    have hF'_card : (F ∩ X).card ≤
        (Finset.univ.filter fun z : (U : Set V) ↦ z ≠ xU ∧ z ≠ yU ∧ k ≤ G'.degree z).card := by
      refine Finset.card_le_card_of_injOn
        (fun z ↦ if h : z ∈ X then ⟨z, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)⟩
          else xU)
        (fun z hz ↦ ?_) (fun z1 hz1 z2 hz2 hEq ↦ ?_)
      · obtain ⟨hzF, hzX⟩ := Finset.mem_inter.mp hz
        obtain ⟨hzx, hzy, hdz⟩ := (Finset.mem_filter.mp hzF).2
        simp only [hzX, ↓reduceDIte, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ hzx (congrArg Subtype.val h), fun h ↦ hzy (congrArg Subtype.val h),
          by rw [hdeg_eq z hzX]; exact hdz⟩
      · have hz1X := (Finset.mem_inter.mp hz1).2
        have hz2X := (Finset.mem_inter.mp hz2).2
        simp only [hz1X, hz2X, ↓reduceDIte] at hEq
        exact congrArg Subtype.val hEq
    obtain ⟨P', hP'p, hP'l⟩ := hIH G' xU yU (fun h ↦ hxy (congrArg Subtype.val h)) k hG'2
      (by omega) (Prod.Lex.right _ (Prod.Lex.left _ _ (by omega)))
    obtain ⟨Q', hQ'p, hQ'l⟩ := exists_isPath_of_add_end_edge hk2 P' hP'p hP'l
    let QG : G.Walk x y := Q'.map (Embedding.induce (G := G) (U : Set V)).toHom
    have hQG_len : QG.length = Q'.length := Walk.length_map _ _
    exact hno ⟨QG, hQ'p.map Subtype.val_injective, hQG_len ▸ hQ'l⟩
  change Fintype.card V - 1 ≤ 2 * F.card at hF
  have hS_pos := hS_ne.card_pos
  have hT_pos := hT_ne.card_pos
  by_cases h1 : S.card + 1 ≤ 2 * (F ∩ S).card
  · exact hcut_contra S hS_ne hxS hyS (by omega) hS_closed h1
  · exact hcut_contra T hT_ne hxT hyT (by omega) hT_closed (by omega)

/-! ### 2. Claim 3: `N_G(u)` is a clique for every non-feasible `u` -/

/-- Helper for Claim 3 Case A (`deg_G(u) = 2`): replacing a degree-`2` vertex `u` with non-adjacent
neighbors `v1, v2` by edge `v1 v2` lifts any `(x, y)`-path of length `≥ k` back to `G`. -/
private lemma lift_path_replace_edge {G : SimpleGraph V} {x y u v1 v2 : V}
    (hux : u ≠ x) (huy : u ≠ y) (hu1 : G.Adj u v1) (hu2 : G.Adj u v2)
    (P : ((G.induce ({u}ᶜ : Set V)) ⊔
      SimpleGraph.fromEdgeSet {s(⟨v1, hu1.ne'⟩, ⟨v2, hu2.ne'⟩)}).Walk ⟨x, hux.symm⟩ ⟨y, huy.symm⟩)
    (hP : P.IsPath) :
    ∃ Q : G.Walk x y, Q.IsPath ∧ P.length ≤ Q.length := by
  classical
  let H := (G.induce ({u}ᶜ : Set V)) ⊔
    SimpleGraph.fromEdgeSet {s((⟨v1, hu1.ne'⟩ : ({u}ᶜ : Set V)), ⟨v2, hu2.ne'⟩)}
  -- Induction on `P`: at most one edge of `P` is `s(v1, v2)` (since `P` is a path!),
  -- replace that edge (if present) by `v1 — u — v2` (or `v2 — u — v1`).
  suffices ∀ {a b : ({u}ᶜ : Set V)} (w : H.Walk a b), w.IsPath →
      ∃ q : G.Walk a.1 b.1, q.IsPath ∧ w.length ≤ q.length ∧
        ∀ z ∈ q.support, z = u ∨ ∃ p : ({u}ᶜ : Set V), p ∈ w.support ∧ p.1 = z by
    obtain ⟨Q, hQp, hQl, _⟩ := this P hP
    exact ⟨Q, hQp, hQl⟩
  intro a b w hw
  induction w with
  | nil =>
    exact ⟨.nil, Walk.IsPath.nil, le_rfl,
      fun z hz ↦ Or.inr ⟨_, List.mem_cons_self,
        by rw [Walk.support_nil, List.mem_singleton] at hz; exact hz.symm⟩⟩
  | @cons a c b hac rest ih =>
    obtain ⟨q, hqp, hql, hqsub⟩ := ih hw.of_cons
    have ha_not_rest : a ∉ rest.support := by
      have hnd := hw.support_nodup; rw [Walk.support_cons, List.nodup_cons] at hnd; exact hnd.1
    have ha_not_q : a.1 ∉ q.support := fun h ↦ by
      rcases hqsub a.1 h with hEq | ⟨p, hp, hpa⟩
      · exact a.2 hEq
      · exact ha_not_rest (Subtype.ext hpa ▸ hp)
    rcases hac with hG | ⟨hmem, _⟩
    · have hG' : G.Adj a.1 c.1 := hG
      refine ⟨Walk.cons hG' q, Walk.IsPath.cons hqp ha_not_q,
        by rw [Walk.length_cons, Walk.length_cons]; omega, fun z hz ↦ ?_⟩
      rw [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact Or.inr ⟨a, List.mem_cons_self, rfl⟩
      · exact (hqsub z hz).imp id fun ⟨p, hp, hpz⟩ ↦ ⟨p, List.mem_cons_of_mem _ hp, hpz⟩
    · -- `s(a, c) = s(v1, v2)`: `rest` avoids `a`, so `s(v1, v2) ∉ rest.edges`; lift `rest`.
      have hmem' : s(a, c) = s((⟨v1, hu1.ne'⟩ : ({u}ᶜ : Set V)), ⟨v2, hu2.ne'⟩) :=
        Set.mem_singleton_iff.mp hmem
      have hrest_lift : ∀ {p1 p2 : ({u}ᶜ : Set V)} (r : H.Walk p1 p2),
          (∀ e ∈ r.edges, e ≠ s((⟨v1, hu1.ne'⟩ : ({u}ᶜ : Set V)), ⟨v2, hu2.ne'⟩)) →
          ∃ qr : G.Walk p1.1 p2.1, qr.support = r.support.map Subtype.val := by
        intro p1 p2 r
        induction r with
        | nil => intro _; exact ⟨.nil, rfl⟩
        | @cons p1 p3 p2 hp13 r2 ihr =>
          intro hno_e
          have hne := hno_e s(p1, p3) List.mem_cons_self
          have hpG : G.Adj p1.1 p3.1 := by
            rcases hp13 with hG | ⟨hm, _⟩
            · exact hG
            · exact (hne (Set.mem_singleton_iff.mp hm)).elim
          obtain ⟨qr2, hqr2s⟩ := ihr fun e he ↦ hno_e e (List.mem_cons_of_mem _ he)
          exact ⟨Walk.cons hpG qr2, by simp [Walk.support_cons, hqr2s]⟩
      have hrest_no : ∀ e ∈ rest.edges,
          e ≠ s((⟨v1, hu1.ne'⟩ : ({u}ᶜ : Set V)), ⟨v2, hu2.ne'⟩) := by
        intro e he hEq
        rw [← hmem'] at hEq
        exact ha_not_rest (Walk.fst_mem_support_of_mem_edges rest (hEq ▸ he))
      obtain ⟨qr, hqrs⟩ := hrest_lift rest hrest_no
      have hqrp : qr.IsPath := by
        rw [Walk.isPath_def, hqrs]
        exact hw.of_cons.support_nodup.map Subtype.val_injective
      have hqrl : qr.length = rest.length := by
        have h1 := Walk.length_support qr; have h2 := Walk.length_support rest
        rw [hqrs, List.length_map] at h1; omega
      have hau : G.Adj a.1 u := by
        rcases Sym2.eq_iff.mp hmem' with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (congrArg Subtype.val h1).symm ▸ hu1.symm
        · exact (congrArg Subtype.val h1).symm ▸ hu2.symm
      have huc : G.Adj u c.1 := by
        rcases Sym2.eq_iff.mp hmem' with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact (congrArg Subtype.val h2).symm ▸ hu2
        · exact (congrArg Subtype.val h2).symm ▸ hu1
      have hu_not_qr : u ∉ qr.support := by
        rw [hqrs, List.mem_map]; rintro ⟨p, _, hp⟩; exact p.2 hp
      have ha_not_qr : a.1 ∉ qr.support := by
        rw [hqrs, List.mem_map]; rintro ⟨p, hp, hpa⟩; exact ha_not_rest (Subtype.ext hpa ▸ hp)
      refine ⟨Walk.cons hau (Walk.cons huc qr),
        Walk.IsPath.cons (Walk.IsPath.cons hqrp hu_not_qr) (by simp [hau.ne, ha_not_qr]),
        by rw [Walk.length_cons, Walk.length_cons, Walk.length_cons, hqrl]; omega,
        fun z hz ↦ ?_⟩
      simp only [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | rfl | hz
      · exact Or.inr ⟨a, List.mem_cons_self, rfl⟩
      · exact Or.inl rfl
      · rw [hqrs, List.mem_map] at hz
        rcases hz with ⟨p, hp, rfl⟩
        exact Or.inr ⟨p, List.mem_cons_of_mem _ hp, rfl⟩

/-- Helper: adding a vertex with `≥ 2` neighbors to a `2`-connected induced subgraph yields a
`2`-connected graph. -/
private lemma isVertexConnected_two_of_erase_and_deg_ge_two [Finite V] {G : SimpleGraph V}
    {u : V} (h2u : (G.induce ({u}ᶜ : Set V)).IsVertexConnected 2)
    (hdeg2 : ∃ a b : V, a ≠ b ∧ G.Adj u a ∧ G.Adj u b) :
    G.IsVertexConnected 2 := by
  classical
  have := Fintype.ofFinite V
  have hcard3 : 3 ≤ Fintype.card V := by
    have h := (isVertexConnected_iff.mp h2u).1
    rw [ENat.card_eq_coe_fintype_card] at h
    have h1 : 3 ≤ Fintype.card ({u}ᶜ : Set V) := by exact_mod_cast h
    have h2 : Fintype.card ({u}ᶜ : Set V) ≤ Fintype.card V := Fintype.card_subtype_le _
    omega
  refine isVertexConnected_two_insert_of_adj_components hcard3
    (fun a b ↦ (isVertexConnected_iff.mp h2u).2 (s := ∅) (by simp) ⟨a, by simp⟩ ⟨b, by simp⟩ |>.map
      (Embedding.induce (G := G.induce ({u}ᶜ : Set V)) (∅ : Set _)ᶜ).toHom)
    hdeg2 (fun c _ hcu _ _ hnot ↦ ?_)
  exfalso; apply hnot
  intro a b
  have ha_ne : (⟨a.1, fun h ↦ a.2 (Or.inl h)⟩ : ({u}ᶜ : Set V)) ≠ ⟨c, hcu⟩ :=
    fun h ↦ a.2 (Or.inr (Set.mem_singleton_iff.mpr (congrArg Subtype.val h)))
  have hb_ne : (⟨b.1, fun h ↦ b.2 (Or.inl h)⟩ : ({u}ᶜ : Set V)) ≠ ⟨c, hcu⟩ :=
    fun h ↦ b.2 (Or.inr (Set.mem_singleton_iff.mpr (congrArg Subtype.val h)))
  obtain ⟨p⟩ := (isVertexConnected_iff.mp h2u).2 (s := {⟨c, hcu⟩})
    (by rw [Set.encard_singleton]; decide) ⟨⟨a.1, fun h ↦ a.2 (Or.inl h)⟩, ha_ne⟩
    ⟨⟨b.1, fun h ↦ b.2 (Or.inl h)⟩, hb_ne⟩
  suffices ∀ {x y : (({⟨c, hcu⟩}ᶜ : Set ({u}ᶜ : Set V)))}
      (q : ((G.induce ({u}ᶜ : Set V)).induce ({⟨c, hcu⟩}ᶜ : Set _)).Walk x y),
      (G.induce ({u, c}ᶜ : Set V)).Reachable
        ⟨x.1.1, fun h ↦ h.elim x.1.2 (fun e ↦ x.2 (Subtype.ext (Set.mem_singleton_iff.mp e)))⟩
        ⟨y.1.1, fun h ↦ h.elim y.1.2 (fun e ↦ y.2 (Subtype.ext (Set.mem_singleton_iff.mp e)))⟩ from
    this p
  intro x y q
  induction q with
  | nil => exact Reachable.refl _
  | @cons x z y hxz _ ih =>
    have hadj : (G.induce ({u, c}ᶜ : Set V)).Adj
        ⟨x.1.1, fun h ↦ h.elim x.1.2 (fun e ↦ x.2 (Subtype.ext (Set.mem_singleton_iff.mp e)))⟩
        ⟨z.1.1, fun h ↦ h.elim z.1.2 (fun e ↦ z.2 (Subtype.ext (Set.mem_singleton_iff.mp e)))⟩ :=
      hxz
    exact (Adj.reachable hadj).trans ih

/-- **Li–Ning Claim 3, Case A**: if `G - u` is `2`-connected for a non-feasible vertex `u ∉ {x, y}`,
then `N_G(u)` is a clique. -/
theorem liNing_claim3_caseA [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2 : G.IsVertexConnected 2) {x y : V} (hxy : x ≠ y) (hxy_adj : G.Adj x y)
    {k : ℕ}
    (hF : Fintype.card V - 1 ≤
      2 * (Finset.univ.filter fun z : V ↦ z ≠ x ∧ z ≠ y ∧ k ≤ G.degree z).card)
    (hno : ¬ ∃ P : G.Walk x y, P.IsPath ∧ k ≤ P.length)
    (hIH : LiNingIH.{u} k (Fintype.card V) (G.edgeFinset.erase s(x, y)).card
      (Fintype.card V ^ 3 - ∑ w : V, G.degree w ^ 2))
    {u : V} (hux : u ≠ x) (huy : u ≠ y) (hdu_lt : G.degree u < k)
    (h2u : (G.induce ({u}ᶜ : Set V)).IsVertexConnected 2) :
    ∀ a ∈ G.neighborFinset u, ∀ b ∈ G.neighborFinset u, a ≠ b → G.Adj a b := by
  classical
  let F := Finset.univ.filter fun z : V ↦ z ≠ x ∧ z ≠ y ∧ k ≤ G.degree z
  change Fintype.card V - 1 ≤ 2 * F.card at hF
  have hdu2 : 2 ≤ G.degree u := by
    by_contra hlt
    have hlt2 : (G.neighborFinset u).card < 2 := by
      rw [G.card_neighborFinset_eq_degree]; omega
    let s : Set V := (G.neighborFinset u : Set V)
    have hs_lt : s.encard < 2 := by
      rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hlt2
    have hcard3 : 3 ≤ Fintype.card V := by
      have h := (isVertexConnected_iff.mp h2).1
      rw [ENat.card_eq_coe_fintype_card] at h; exact_mod_cast h
    have hsub : (Finset.univ \ insert u (G.neighborFinset u)).Nonempty :=
      Finset.card_pos.mp (by
        have h1 := Finset.card_sdiff_add_card_eq_card
          (Finset.subset_univ (insert u (G.neighborFinset u)))
        have h2' := Finset.card_insert_le u (G.neighborFinset u)
        rw [Finset.card_univ] at h1; omega)
    obtain ⟨w, hw⟩ := hsub
    rw [Finset.mem_sdiff, Finset.mem_insert] at hw
    have hu_not_s : u ∉ s := fun h ↦ G.loopless.irrefl u ((G.mem_neighborFinset u u).mp h)
    obtain ⟨p⟩ := (isVertexConnected_iff.mp h2).2 hs_lt ⟨u, hu_not_s⟩ ⟨w, fun h ↦ hw.2 (Or.inr h)⟩
    cases p with
    | nil => exact hw.2 (Or.inl rfl)
    | @cons _ e _ hue _ => exact e.2 ((G.mem_neighborFinset u e.1).mpr hue)
  by_contra hnot_cl
  push Not at hnot_cl
  obtain ⟨v1, hv1, v2, hv2, hv12, hnv12⟩ := hnot_cl
  have hu1 : G.Adj u v1 := (G.mem_neighborFinset u v1).mp hv1
  have hu2 : G.Adj u v2 := (G.mem_neighborFinset u v2).mp hv2
  by_cases hdu_eq2 : G.degree u = 2
  · -- Subcase `deg_G(u) = 2`: `N_G(u) = {v1, v2}` with `¬ G.Adj v1 v2`.
    -- Form `G' = (G - u) ⊔ {v1 v2}` on `n - 1 < n` vertices!
    have hNu_eq : G.neighborFinset u = {v1, v2} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hv1
        · exact hv2
      · rw [G.card_neighborFinset_eq_degree, hdu_eq2, Finset.card_pair hv12]
    let v1u : ({u}ᶜ : Set V) := ⟨v1, hu1.ne'⟩
    let v2u : ({u}ᶜ : Set V) := ⟨v2, hu2.ne'⟩
    let G' : SimpleGraph ({u}ᶜ : Set V) :=
      (G.induce ({u}ᶜ : Set V)) ⊔ SimpleGraph.fromEdgeSet {s(v1u, v2u)}
    have hG'2 : G'.IsVertexConnected 2 := by
      rw [isVertexConnected_iff]
      refine ⟨(isVertexConnected_iff.mp h2u).1, fun s hs a b ↦ ?_⟩
      obtain ⟨p⟩ := (isVertexConnected_iff.mp h2u).2 hs a b
      induction p with
      | nil => exact Reachable.refl _
      | @cons x y z hxy' _ ih =>
        exact (Adj.reachable (show (G'.induce sᶜ).Adj x y from Or.inl hxy')).trans ih
    have hdeg_eq : ∀ w : ({u}ᶜ : Set V), G'.degree w = G.degree w.1 := fun w ↦ by
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      by_cases hw1 : w = v1u
      · subst hw1
        have hv2_not : v2u ∉ (G.induce ({u}ᶜ : Set V)).neighborFinset v1u := by
          simp [mem_neighborFinset, v1u, v2u, hnv12]
        have hN' : G'.neighborFinset v1u =
            insert v2u ((G.induce ({u}ᶜ : Set V)).neighborFinset v1u) := by
          ext z; simp only [mem_neighborFinset, Finset.mem_insert, G', sup_adj, fromEdgeSet_adj,
            Set.mem_singleton_iff, Sym2.eq_iff, ne_eq]
          constructor
          · rintro (hG | ⟨(⟨_, h2'⟩ | ⟨h1', _⟩), _⟩)
            · exact Or.inr hG
            · exact Or.inl h2'
            · exact (hv12 (congrArg Subtype.val h1')).elim
          · rintro (rfl | hG)
            · exact Or.inr ⟨Or.inl ⟨trivial, rfl⟩, fun h ↦ hv12 (congrArg Subtype.val h)⟩
            · exact Or.inl hG
        rw [hN', Finset.card_insert_of_notMem hv2_not]
        have hu_mem : u ∈ G.neighborFinset v1 := (G.mem_neighborFinset v1 u).mpr hu1.symm
        rw [← Finset.card_erase_add_one hu_mem]
        congr 1
        refine Finset.card_bij (fun z _ ↦ z.1) (fun z hz ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun z hz ↦ ?_)
        · rw [Finset.mem_erase, G.mem_neighborFinset]
          exact ⟨z.2, ((G.induce ({u}ᶜ : Set V)).mem_neighborFinset v1u z).mp hz⟩
        · rw [Finset.mem_erase, G.mem_neighborFinset] at hz
          exact ⟨⟨z, hz.1⟩, ((G.induce ({u}ᶜ : Set V)).mem_neighborFinset v1u _).mpr hz.2, rfl⟩
      · by_cases hw2 : w = v2u
        · subst hw2
          have hv1_not : v1u ∉ (G.induce ({u}ᶜ : Set V)).neighborFinset v2u := fun h ↦
            hnv12 ((G.induce ({u}ᶜ : Set V)).mem_neighborFinset v2u v1u |>.mp h).symm
          have hN' : G'.neighborFinset v2u =
              insert v1u ((G.induce ({u}ᶜ : Set V)).neighborFinset v2u) := by
            ext z; simp only [mem_neighborFinset, Finset.mem_insert, G', sup_adj, fromEdgeSet_adj,
              Set.mem_singleton_iff, Sym2.eq_iff, ne_eq]
            constructor
            · rintro (hG | ⟨(⟨h1', _⟩ | ⟨_, h2'⟩), _⟩)
              · exact Or.inr hG
              · exact (hv12 (congrArg Subtype.val h1').symm).elim
              · exact Or.inl h2'
            · rintro (rfl | hG)
              · exact Or.inr ⟨Or.inr ⟨trivial, rfl⟩, fun h ↦ hv12 (congrArg Subtype.val h).symm⟩
              · exact Or.inl hG
          rw [hN', Finset.card_insert_of_notMem hv1_not]
          have hu_mem : u ∈ G.neighborFinset v2 := (G.mem_neighborFinset v2 u).mpr hu2.symm
          rw [← Finset.card_erase_add_one hu_mem]
          congr 1
          refine Finset.card_bij (fun z _ ↦ z.1) (fun z hz ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun z hz ↦ ?_)
          · rw [Finset.mem_erase, G.mem_neighborFinset]
            exact ⟨z.2, ((G.induce ({u}ᶜ : Set V)).mem_neighborFinset v2u z).mp hz⟩
          · rw [Finset.mem_erase, G.mem_neighborFinset] at hz
            exact ⟨⟨z, hz.1⟩, ((G.induce ({u}ᶜ : Set V)).mem_neighborFinset v2u _).mpr hz.2, rfl⟩
        · have hnwu : ¬ G.Adj w.1 u := fun h ↦ by
            have hm : w.1 ∈ G.neighborFinset u := (G.mem_neighborFinset u w.1).mpr h.symm
            rw [hNu_eq, Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h1 | h2
            · exact hw1 (Subtype.ext h1)
            · exact hw2 (Subtype.ext h2)
          refine Finset.card_bij (fun z _ ↦ z.1) (fun z hz ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun z hz ↦ ?_)
          · rw [mem_neighborFinset] at hz ⊢
            rcases hz with hG | ⟨hm, _⟩
            · exact hG
            · have hm' : s(w, z) = s(v1u, v2u) := Set.mem_singleton_iff.mp hm
              rcases Sym2.eq_iff.mp hm' with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact (hw1 h1).elim
              · exact (hw2 h1).elim
          · rw [mem_neighborFinset] at hz
            have hzu : z ≠ u := fun h ↦ hnwu (h ▸ hz)
            exact ⟨⟨z, hzu⟩, (G'.mem_neighborFinset w ⟨z, hzu⟩).mpr (Or.inl hz), rfl⟩
    have hcard_lt : Fintype.card ({u}ᶜ : Set V) < Fintype.card V := by
      rw [Fintype.card_of_subtype (Finset.univ.erase u) (by simp),
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
      have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩; omega
    let xu : ({u}ᶜ : Set V) := ⟨x, hux.symm⟩
    let yu : ({u}ᶜ : Set V) := ⟨y, huy.symm⟩
    have hF'_card : F.card ≤
        (Finset.univ.filter fun z : ({u}ᶜ : Set V) ↦ z ≠ xu ∧ z ≠ yu ∧ k ≤ G'.degree z).card := by
      refine Finset.card_le_card_of_injOn
        (fun z ↦ if h : z ≠ u then ⟨z, h⟩ else xu) (fun z hz ↦ ?_) (fun z1 hz1 z2 hz2 hEq ↦ ?_)
      · obtain ⟨hzx, hzy, hdz⟩ := (Finset.mem_filter.mp hz).2
        have hzu : z ≠ u := fun h ↦ by subst h; omega
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [dite_eq_left_of_eq_true (eq_true hzu)]
        exact ⟨fun h ↦ hzx (congrArg Subtype.val h), fun h ↦ hzy (congrArg Subtype.val h),
          by rw [hdeg_eq]; exact hdz⟩
      · have hz1u : z1 ≠ u := fun h ↦ by
          have := (Finset.mem_filter.mp hz1).2.2.2; subst h; omega
        have hz2u : z2 ≠ u := fun h ↦ by
          have := (Finset.mem_filter.mp hz2).2.2.2; subst h; omega
        dsimp only at hEq
        rw [dite_eq_left_of_eq_true (eq_true hz1u), dite_eq_left_of_eq_true (eq_true hz2u)] at hEq
        exact congrArg Subtype.val hEq
    obtain ⟨P', hP'p, hP'l⟩ :=
      hIH G' xu yu (fun h ↦ hxy (congrArg Subtype.val h)) k hG'2 (by omega)
        (Prod.Lex.right _ (Prod.Lex.left _ _ hcard_lt))
    obtain ⟨Q, hQp, hQl⟩ := lift_path_replace_edge hux huy hu1 hu2 P' hP'p
    exact hno ⟨Q, hQp, hP'l.trans hQl⟩
  · -- Subcase `3 ≤ G.degree u`:
    have hdu3 : 3 ≤ G.degree u := by omega
    by_cases hex_low : ∃ v ∈ G.neighborFinset u, v = x ∨ v = y ∨ G.degree v < k
    · -- Delete edge `u v`! `G' := G.deleteEdges {s(u, v)}` is `2`-connected with fewer edges!
      obtain ⟨v, hvN, hv_low⟩ := hex_low
      have huv : G.Adj u v := (G.mem_neighborFinset u v).mp hvN
      let G' : SimpleGraph V := G.deleteEdges {s(u, v)}
      have hG'_u : (G'.induce ({u}ᶜ : Set V)) = G.induce ({u}ᶜ : Set V) := by
        ext ⟨a, ha⟩ ⟨b, hb⟩
        simp only [G', induce_adj, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff,
          and_iff_left_iff_imp]
        rintro _ (⟨rfl, _⟩ | ⟨_, rfl⟩)
        · exact ha rfl
        · exact hb rfl
      have hG'_deg_u : ∃ a b : V, a ≠ b ∧ G'.Adj u a ∧ G'.Adj u b := by
        have hcard : 2 ≤ ((G.neighborFinset u).erase v).card := by
          rw [Finset.card_erase_of_mem hvN, G.card_neighborFinset_eq_degree]; omega
        obtain ⟨a, ha, b, hb, hab⟩ :=
          Finset.one_lt_card.mp (by omega : 1 < ((G.neighborFinset u).erase v).card)
        rw [Finset.mem_erase, mem_neighborFinset] at ha hb
        refine ⟨a, b, hab,
          deleteEdges_adj.mpr ⟨ha.2, by simp [ha.1, huv.ne]⟩,
          deleteEdges_adj.mpr ⟨hb.2, by simp [hb.1, huv.ne]⟩⟩
      have hG'2 : G'.IsVertexConnected 2 :=
        isVertexConnected_two_of_erase_and_deg_ge_two (hG'_u ▸ h2u) hG'_deg_u
      have hF_sub : F ⊆ Finset.univ.filter fun z : V ↦ z ≠ x ∧ z ≠ y ∧ k ≤ G'.degree z := by
        intro z hz
        obtain ⟨hzx, hzy, hdz⟩ := (Finset.mem_filter.mp hz).2
        have hzu : z ≠ u := fun h ↦ by subst h; omega
        have hzv : z ≠ v := fun h ↦ by
          subst h; rcases hv_low with rfl | rfl | hlt
          · exact hzx rfl
          · exact hzy rfl
          · omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzx, hzy, ?_⟩
        have hdeg_eq : G'.degree z = G.degree z := by
          rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
          congr 1; ext w
          simp only [mem_neighborFinset, G', deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff,
            and_iff_left_iff_imp]
          rintro _ (⟨rfl, _⟩ | ⟨rfl, _⟩)
          · exact hzu rfl
          · exact hzv rfl
        rw [hdeg_eq]; exact hdz
      have hF'_le : Fintype.card V - 1 ≤
          2 * (Finset.univ.filter fun z : V ↦ z ≠ x ∧ z ≠ y ∧ k ≤ G'.degree z).card := by
        have := Finset.card_le_card hF_sub; omega
      have hedge_lt : (G'.edgeFinset.erase s(x, y)).card < (G.edgeFinset.erase s(x, y)).card := by
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
        · intro e he
          rw [Finset.mem_erase, mem_edgeFinset] at he ⊢
          exact ⟨he.1, SimpleGraph.edgeSet_mono (deleteEdges_le _) he.2⟩
        · intro hEq
          have hmem : s(u, v) ∈ G.edgeFinset.erase s(x, y) := by
            rw [Finset.mem_erase, mem_edgeFinset]
            refine ⟨?_, huv⟩
            intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hux h1
            · exact huy h1
          rw [← hEq, Finset.mem_erase, mem_edgeFinset] at hmem
          have h1 : G'.Adj u v := hmem.2
          rw [deleteEdges_adj] at h1
          exact h1.2 (Set.mem_singleton_iff.mpr rfl)
      obtain ⟨P', hP'p, hP'l⟩ := hIH G' x y hxy k hG'2 hF'_le
        (Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.left _ _ hedge_lt)))
      exact hno ⟨P'.map (Hom.ofLE (deleteEdges_le _)), hP'p.map Function.injective_id,
        by rw [Walk.length_map]; exact hP'l⟩
    · -- Every `v ∈ N_G(u)` is feasible (`v ∉ {x, y}` and `k ≤ deg v`). Apply Kelmans `G[u → v1]`.
      push Not at hex_low
      obtain ⟨hv1x, hv1y, hdv1⟩ := hex_low v1 hv1
      have hv1_ext : ∃ w : V, G.Adj v1 w ∧ w ≠ u ∧ ¬ G.Adj u w := by
        by_contra hall; push Not at hall
        have hsub : (G.neighborFinset v1).erase u ⊆ ((G.neighborFinset u).erase v1).erase v2 :=
          fun w hw ↦ by
            rw [Finset.mem_erase, mem_neighborFinset] at hw
            refine Finset.mem_erase.mpr ⟨fun h ↦ hnv12 (h ▸ hw.2),
              Finset.mem_erase.mpr ⟨hw.2.ne', (G.mem_neighborFinset u w).mpr (hall w hw.2 hw.1)⟩⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem ((G.mem_neighborFinset v1 u).mpr hu1.symm),
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hv12.symm, hv2⟩),
          Finset.card_erase_of_mem hv1,
          G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hle
        omega
      let G' := kelmansGraph G u v1
      -- `G' - u` is a spanning supergraph of `G - u`, hence `2`-connected!
      have hG'u_2 : (G'.induce ({u}ᶜ : Set V)).IsVertexConnected 2 := by
        have hle : G.induce ({u}ᶜ : Set V) ≤ G'.induce ({u}ᶜ : Set V) := by
          intro a b hab
          change G'.Adj a.1 b.1
          change G.Adj a.1 b.1 at hab
          by_cases hav1 : a.1 = v1
          · rw [hav1] at hab ⊢
            exact (kelmansGraph_adj_v_iff hu1.ne b.2 hab.ne').mpr (Or.inl hab)
          · by_cases hbv1 : b.1 = v1
            · rw [hbv1] at hab ⊢
              exact ((kelmansGraph_adj_v_iff hu1.ne a.2 hav1).mpr (Or.inl hab.symm)).symm
            · exact (kelmansGraph_adj_other_iff a.2 hav1 b.2 hbv1).mpr hab
        rw [isVertexConnected_iff]
        refine ⟨(isVertexConnected_iff.mp h2u).1, fun s hs a b ↦ ?_⟩
        obtain ⟨p⟩ := (isVertexConnected_iff.mp h2u).2 hs a b
        induction p with
        | nil => exact Reachable.refl _
        | @cons p1 p2 p3 hp _ ih =>
          exact (Adj.reachable (show ((G'.induce ({u}ᶜ : Set V)).induce sᶜ).Adj p1 p2
            from hle hp)).trans ih
      obtain ⟨hdu_eq, hdv1_eq, hd'u_eq, hd'v1_eq⟩ := kelmansGraph_degree_u_v (G := G) hu1
      change G'.degree u = _ at hd'u_eq
      change G'.degree v1 = _ at hd'v1_eq
      by_cases hcommon : (G.neighborFinset u ∩ G.neighborFinset v1).Nonempty
      · -- `2 ≤ G'.degree u`, so `G'` is `2`-connected, same `|E \ {xy}|`, strictly larger `∑ d^2`!
        obtain ⟨c, hc⟩ := hcommon
        obtain ⟨hcu, hcv1⟩ := Finset.mem_inter.mp hc
        have hG'2 : G'.IsVertexConnected 2 :=
          isVertexConnected_two_of_erase_and_deg_ge_two hG'u_2
            ⟨v1, c, ((G.mem_neighborFinset v1 c).mp hcv1).ne, kelmansGraph_adj_uv hu1,
              (kelmansGraph_adj_u_iff hu1.ne ((G.mem_neighborFinset u c).mp hcu).ne'
                ((G.mem_neighborFinset v1 c).mp hcv1).ne').mpr
                ⟨(G.mem_neighborFinset u c).mp hcu, (G.mem_neighborFinset v1 c).mp hcv1⟩⟩
        have hF_sub : F ⊆ Finset.univ.filter fun z : V ↦ z ≠ x ∧ z ≠ y ∧ k ≤ G'.degree z := by
          intro z hz
          obtain ⟨hzx, hzy, hdz⟩ := (Finset.mem_filter.mp hz).2
          have hzu : z ≠ u := fun h ↦ by subst h; omega
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzx, hzy, ?_⟩
          by_cases hzv1 : z = v1
          · subst hzv1; omega
          · rw [kelmansGraph_degree_eq_of_ne hu1 hzu hzv1]; exact hdz
        have hF'_le : Fintype.card V - 1 ≤
            2 * (Finset.univ.filter fun z : V ↦ z ≠ x ∧ z ≠ y ∧ k ≤ G'.degree z).card := by
          have := Finset.card_le_card hF_sub; omega
        have hedge_eq : (G'.edgeFinset.erase s(x, y)).card = (G.edgeFinset.erase s(x, y)).card := by
          have htot : 2 * G'.edgeFinset.card = 2 * G.edgeFinset.card := by
            rw [← sum_degrees_eq_twice_card_edges, ← sum_degrees_eq_twice_card_edges]
            have h1 : ∑ w : V, G'.degree w =
                G'.degree u + G'.degree v1 + ∑ w ∈ (Finset.univ.erase u).erase v1, G'.degree w := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
                ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hu1.ne', Finset.mem_univ v1⟩)]
              omega
            have h2' : ∑ w : V, G.degree w =
                G.degree u + G.degree v1 + ∑ w ∈ (Finset.univ.erase u).erase v1, G.degree w := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
                ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hu1.ne', Finset.mem_univ v1⟩)]
              omega
            have hsum : ∑ w ∈ (Finset.univ.erase u).erase v1, G'.degree w =
                ∑ w ∈ (Finset.univ.erase u).erase v1, G.degree w :=
              Finset.sum_congr rfl fun w hw ↦ by
                rw [Finset.mem_erase, Finset.mem_erase] at hw
                exact kelmansGraph_degree_eq_of_ne hu1 hw.2.1 hw.1
            rw [h1, h2', hsum]; omega
          have hxyG' : s(x, y) ∈ G'.edgeFinset := by
            rw [mem_edgeFinset]
            exact (kelmansGraph_adj_other_iff hux.symm hv1x.symm huy.symm hv1y.symm).mpr hxy_adj
          have hxyG : s(x, y) ∈ G.edgeFinset := (G.mem_edgeFinset).mpr hxy_adj
          rw [Finset.card_erase_of_mem hxyG', Finset.card_erase_of_mem hxyG]; omega
        have hsq_gt : ∑ w : V, G.degree w ^ 2 < ∑ w : V, G'.degree w ^ 2 :=
          kelmansGraph_sum_sq_degree_gt hu1 ⟨v2, hu2, hv12.symm, hnv12⟩ hv1_ext
        have hsq_le : ∑ w : V, G'.degree w ^ 2 ≤ Fintype.card V ^ 3 := sum_sq_degree_le_cube
        obtain ⟨P', hP'p, hP'l⟩ := hIH G' x y hxy k hG'2 hF'_le
          (Prod.Lex.right _ (Prod.Lex.right _
            (by rw [hedge_eq]; exact Prod.Lex.right _ (by omega))))
        exact hno (exists_isPath_of_kelmansGraph hux huy hu1 P' hP'p hP'l)
      · -- No common neighbor: `G' - u` is `2`-connected on `n - 1 < n` vertices!
        rw [Finset.not_nonempty_iff_eq_empty] at hcommon
        rw [hcommon, Finset.card_empty] at hdu_eq hdv1_eq hd'u_eq hd'v1_eq
        let G'' := G'.induce ({u}ᶜ : Set V)
        let xu : ({u}ᶜ : Set V) := ⟨x, hux.symm⟩
        let yu : ({u}ᶜ : Set V) := ⟨y, huy.symm⟩
        have hcard_lt : Fintype.card ({u}ᶜ : Set V) < Fintype.card V := by
          rw [Fintype.card_of_subtype (Finset.univ.erase u) (by simp),
            Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
          have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩; omega
        have hF'_card : F.card ≤
            (Finset.univ.filter fun z : ({u}ᶜ : Set V) ↦
              z ≠ xu ∧ z ≠ yu ∧ k ≤ G''.degree z).card := by
          refine Finset.card_le_card_of_injOn
            (fun z ↦ if h : z ≠ u then ⟨z, h⟩ else xu) (fun z hz ↦ ?_) (fun z1 hz1 z2 hz2 hEq ↦ ?_)
          · obtain ⟨hzx, hzy, hdz⟩ := (Finset.mem_filter.mp hz).2
            have hzu : z ≠ u := fun h ↦ by subst h; omega
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [dite_eq_left_of_eq_true (eq_true hzu)]
            refine ⟨fun h ↦ hzx (congrArg Subtype.val h), fun h ↦ hzy (congrArg Subtype.val h), ?_⟩
            have hdeg_ge : G.degree z ≤ G''.degree ⟨z, hzu⟩ := by
              have hG''_eq : G''.degree ⟨z, hzu⟩ = ((G'.neighborFinset z).erase u).card := by
                rw [← card_neighborFinset_eq_degree]
                refine Finset.card_bij (fun w _ ↦ w.1) (fun w hw ↦ ?_)
                  (fun _ _ _ _ h ↦ Subtype.ext h) (fun w hw ↦ ?_)
                · rw [Finset.mem_erase, G'.mem_neighborFinset]
                  exact ⟨w.2, (G''.mem_neighborFinset _ _).mp hw⟩
                · rw [Finset.mem_erase, G'.mem_neighborFinset] at hw
                  exact ⟨⟨w, hw.1⟩, (G''.mem_neighborFinset _ _).mpr hw.2, rfl⟩
              rw [hG''_eq]
              by_cases hzv1 : z = v1
              · subst hzv1
                rw [Finset.card_erase_of_mem
                  ((G'.mem_neighborFinset z u).mpr (kelmansGraph_adj_uv hu1).symm),
                  G'.card_neighborFinset_eq_degree]
                omega
              · have hnzu : ¬ G'.Adj z u := fun h ↦ by
                  have h1 := (kelmansGraph_adj_u_iff hu1.ne hzu hzv1).mp h.symm
                  have hmem : z ∈ G.neighborFinset u ∩ G.neighborFinset v1 :=
                    Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u z).mpr h1.1,
                      (G.mem_neighborFinset v1 z).mpr h1.2⟩
                  rw [hcommon] at hmem; exact Finset.notMem_empty z hmem
                rw [Finset.erase_eq_of_notMem (fun h ↦ hnzu ((G'.mem_neighborFinset z u).mp h)),
                  G'.card_neighborFinset_eq_degree, kelmansGraph_degree_eq_of_ne hu1 hzu hzv1]
            omega
          · have hz1u : z1 ≠ u := fun h ↦ by
              have := (Finset.mem_filter.mp hz1).2.2.2; subst h; omega
            have hz2u : z2 ≠ u := fun h ↦ by
              have := (Finset.mem_filter.mp hz2).2.2.2; subst h; omega
            dsimp only at hEq
            rw [dite_eq_left_of_eq_true (eq_true hz1u),
              dite_eq_left_of_eq_true (eq_true hz2u)] at hEq
            exact congrArg Subtype.val hEq
        have hlex : Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)))
            (k, Fintype.card ({u}ᶜ : Set V), (G''.edgeFinset.erase s(xu, yu)).card,
              Fintype.card ({u}ᶜ : Set V) ^ 3 - ∑ w : ({u}ᶜ : Set V), G''.degree w ^ 2)
            (k, Fintype.card V, (G.edgeFinset.erase s(x, y)).card,
              Fintype.card V ^ 3 - ∑ w : V, G.degree w ^ 2) :=
          Prod.Lex.right _ (Prod.Lex.left _ _ hcard_lt)
        obtain ⟨P'', hP''p, hP''l⟩ :=
          hIH G'' xu yu (fun h ↦ hxy (congrArg Subtype.val h)) k hG'u_2 (by omega) hlex
        let Pm : G'.Walk x y := P''.map (Embedding.induce (G := G') ({u}ᶜ : Set V)).toHom
        have hPm_len : Pm.length = P''.length := Walk.length_map _ _
        exact hno (exists_isPath_of_kelmansGraph hux huy hu1 Pm
          (hP''p.map Subtype.val_injective) (hPm_len ▸ hP''l))

/-- **Li–Ning Claim 4**: assuming Claim 3 (`N_G(u)` is a clique for every non-feasible `u`) and
`5 ≤ k`, `x` has at least two neighbors in `V \ {x, y}` (and symmetrically `y` does). -/
theorem liNing_claim4 [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2 : G.IsVertexConnected 2) {x y : V} (hxy : x ≠ y) (hxy_adj : G.Adj x y)
    {k : ℕ} (hk5 : 5 ≤ k)
    (hF : Fintype.card V - 1 ≤
      2 * (Finset.univ.filter fun z : V ↦ z ≠ x ∧ z ≠ y ∧ k ≤ G.degree z).card)
    (hno : ¬ ∃ P : G.Walk x y, P.IsPath ∧ k ≤ P.length)
    (hIH : LiNingIH.{u} k (Fintype.card V) (G.edgeFinset.erase s(x, y)).card
      (Fintype.card V ^ 3 - ∑ w : V, G.degree w ^ 2))
    (hcl3 : ∀ u : V, u ≠ x → u ≠ y → G.degree u < k →
      ∀ a ∈ G.neighborFinset u, ∀ b ∈ G.neighborFinset u, a ≠ b → G.Adj a b) :
    2 ≤ ((G.neighborFinset x).erase y).card := by
  classical
  let F := Finset.univ.filter fun z : V ↦ z ≠ x ∧ z ≠ y ∧ k ≤ G.degree z
  change Fintype.card V - 1 ≤ 2 * F.card at hF
  have hcard5 : 5 ≤ Fintype.card V := by
    have hF_ne : F.Nonempty := Finset.card_pos.mp (by
      have h3 : 3 ≤ Fintype.card V := by
        have h := (isVertexConnected_iff.mp h2).1
        rw [ENat.card_eq_coe_fintype_card] at h; exact_mod_cast h
      omega)
    obtain ⟨w, hw⟩ := hF_ne
    have hdw := (Finset.mem_filter.mp hw).2.2.2
    have hlt := G.degree_lt_card_verts w; omega
  have hdeg_x2 : 2 ≤ G.degree x := by
    by_contra hlt
    have hlt2 : (G.neighborFinset x).card < 2 := by rw [G.card_neighborFinset_eq_degree]; omega
    let s : Set V := (G.neighborFinset x : Set V)
    have hs_lt : s.encard < 2 := by rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hlt2
    have hsub : (Finset.univ \ insert x (G.neighborFinset x)).Nonempty :=
      Finset.card_pos.mp (by
        have h1 := Finset.card_sdiff_add_card_eq_card
          (Finset.subset_univ (insert x (G.neighborFinset x)))
        have h2' := Finset.card_insert_le x (G.neighborFinset x)
        rw [Finset.card_univ] at h1; omega)
    obtain ⟨w, hw⟩ := hsub; rw [Finset.mem_sdiff, Finset.mem_insert] at hw
    obtain ⟨p⟩ := (isVertexConnected_iff.mp h2).2 hs_lt
      ⟨x, fun h ↦ G.loopless.irrefl x ((G.mem_neighborFinset x x).mp h)⟩
      ⟨w, fun h ↦ hw.2 (Or.inr h)⟩
    cases p with
    | nil => exact hw.2 (Or.inl rfl)
    | @cons _ e _ hxe _ => exact e.2 ((G.mem_neighborFinset x e.1).mpr hxe)
  by_contra hlt
  have hy_mem : y ∈ G.neighborFinset x := (G.mem_neighborFinset x y).mpr hxy_adj
  have hcard1 : ((G.neighborFinset x).erase y).card = 1 := by
    rw [Finset.card_erase_of_mem hy_mem, G.card_neighborFinset_eq_degree] at hlt ⊢; omega
  obtain ⟨x', hx'_eq⟩ := Finset.card_eq_one.mp hcard1
  have hx'm : x' ∈ (G.neighborFinset x).erase y := hx'_eq ▸ Finset.mem_singleton_self x'
  rw [Finset.mem_erase, mem_neighborFinset] at hx'm
  obtain ⟨hx'y, hxx'⟩ := hx'm
  have hNx_eq : G.neighborFinset x = {x', y} := by
    ext z; constructor
    · intro hz
      by_cases hzy : z = y
      · subst hzy; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self z)
      · have hz' : z ∈ (G.neighborFinset x).erase y := Finset.mem_erase.mpr ⟨hzy, hz⟩
        rw [hx'_eq, Finset.mem_singleton] at hz'
        exact hz' ▸ Finset.mem_insert_self _ _
    · intro hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h1 | h1
      · exact h1 ▸ (G.mem_neighborFinset x x').mpr hxx'
      · exact h1 ▸ hy_mem
  -- Form `G' = (G - x) ⊔ {x' y}` (`2`-connected by Lemma 3.2(iv) on `{x', y}`).
  let S : Finset V := ((Finset.univ.erase x).erase x').erase y
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by
    have h1 := Finset.card_erase_of_mem (s := Finset.univ) (a := x) (Finset.mem_univ x)
    have h2' := Finset.card_erase_of_mem (s := Finset.univ.erase x) (a := x')
      (Finset.mem_erase.mpr ⟨hxx'.ne', Finset.mem_univ _⟩)
    have h3 := Finset.card_erase_of_mem (s := (Finset.univ.erase x).erase x') (a := y)
      (Finset.mem_erase.mpr ⟨hx'y.symm, Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ _⟩⟩)
    rw [Finset.card_univ] at h1; change S.card = _ at h3; omega)
  have hx'S : x' ∉ S := by simp [S]
  have hyS : y ∉ S := by simp [S]
  have hS_cl : ∀ a ∈ S, ∀ b : V, G.Adj a b → b ≠ x' → b ≠ y → b ∈ S := by
    intro a ha b hab hbx' hby
    have hbx : b ≠ x := fun h ↦ by
      subst h
      have hm : a ∈ G.neighborFinset b := (G.mem_neighborFinset b a).mpr hab.symm
      rw [hNx_eq, Finset.mem_insert, Finset.mem_singleton] at hm
      simp only [S, Finset.mem_erase] at ha
      exact hm.elim ha.2.1 ha.1
    simp only [S, Finset.mem_erase, Finset.mem_univ, and_true]; exact ⟨hby, hbx', hbx⟩
  let U : Finset V := insert x' (insert y S)
  let x'U : (U : Set V) := ⟨x', Finset.mem_insert_self _ _⟩
  let yU : (U : Set V) := ⟨y, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
  let G' : SimpleGraph (U : Set V) :=
    (G.induce (U : Set V)) ⊔ SimpleGraph.fromEdgeSet {s(x'U, yU)}
  have hG'2 : G'.IsVertexConnected 2 :=
    isVertexConnected_two_of_two_cut_add_edge h2 hx'y hS_ne hx'S hyS hS_cl
  have hU_eq : U = Finset.univ.erase x := by
    ext z; simp only [U, S, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro (rfl | rfl | ⟨_, _, hzx⟩)
      · exact hxx'.ne'
      · exact hxy.symm
      · exact hzx
    · intro hzx; by_cases h1 : z = x'
      · exact Or.inl h1
      · by_cases h2' : z = y
        · exact Or.inr (Or.inl h2')
        · exact Or.inr (Or.inr ⟨h2', h1, hzx⟩)
  have hU_card : Fintype.card (U : Set V) = Fintype.card V - 1 := by
    have h1 : Fintype.card (U : Set V) = U.card := by simp
    rw [h1, hU_eq, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
  have hdeg_S : ∀ (z : V) (hzS : z ∈ S),
      G'.degree ⟨z, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hzS)⟩ = G.degree z := by
    intro z hzS
    have hz' := hzS; simp only [S, Finset.mem_erase, Finset.mem_univ, and_true] at hz'
    obtain ⟨hzy, hzx', hzx⟩ := hz'
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ ↦ w.1) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun w hw ↦ ?_)
    · rw [mem_neighborFinset] at hw ⊢
      rcases hw with hG | ⟨hm, _⟩
      · exact hG
      · have hm' : s((⟨z, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hzS)⟩ : (U : Set V)),
            w) = s(x'U, yU) := Set.mem_singleton_iff.mp hm
        rcases Sym2.eq_iff.mp hm' with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (hzx' (congrArg Subtype.val h1)).elim
        · exact (hzy (congrArg Subtype.val h1)).elim
    · rw [mem_neighborFinset] at hw
      have hwx : w ≠ x := fun h ↦ by
        subst h
        have hm : z ∈ G.neighborFinset w := (G.mem_neighborFinset w z).mpr hw.symm
        rw [hNx_eq, Finset.mem_insert, Finset.mem_singleton] at hm
        exact hm.elim hzx' hzy
      have hwU : w ∈ U := by rw [hU_eq]; exact Finset.mem_erase.mpr ⟨hwx, Finset.mem_univ _⟩
      exact ⟨⟨w, hwU⟩, (G'.mem_neighborFinset _ _).mpr (Or.inl hw), rfl⟩
  -- Lift any `(x'U, yU)`-path of length `≥ k - 1` in `G'` to an `(x, y)`-path of length `≥ k`.
  have hlift : ∀ (P' : G'.Walk x'U yU), P'.IsPath → k - 1 ≤ P'.length → False := by
    intro P' hP'p hP'l
    obtain ⟨Q', hQ'p, hQ'l⟩ := exists_isPath_of_add_end_edge (by omega : 2 ≤ k - 1) P' hP'p hP'l
    let QG : G.Walk x' y := Q'.map (Embedding.induce (G := G) (U : Set V)).toHom
    have hx_not_QG : x ∉ QG.support := fun h ↦ by
      have hsup : QG.support = Q'.support.map (Embedding.induce (G := G) (U : Set V)).toHom :=
        Walk.support_map _ _
      rw [hsup, List.mem_map] at h
      obtain ⟨w, _, hwx⟩ := h
      have hmem : x ∈ U := hwx ▸ w.2
      rw [hU_eq, Finset.mem_erase] at hmem
      exact hmem.1 rfl
    have hQG_len : QG.length = Q'.length := Walk.length_map _ _
    exact hno ⟨Walk.cons hxx' QG, Walk.IsPath.cons (hQ'p.map Subtype.val_injective) hx_not_QG,
      by rw [Walk.length_cons, hQG_len]; omega⟩
  by_cases hex_nf : ∃ u ∈ S, G.degree u < k
  · obtain ⟨u, huS, hdu_lt⟩ := hex_nf
    have huU : u ∈ U := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huS)
    have hu' := huS; simp only [S, Finset.mem_erase, Finset.mem_univ, and_true] at hu'
    obtain ⟨huy, hux', hux⟩ := hu'
    let uU : (U : Set V) := ⟨u, huU⟩
    -- `N_{G'}(uU)` is a clique (since `u ∉ {x', y}` so `N_{G'}(uU) ⊆ N_G(u)` is a clique).
    have hu_cl : ∀ a ∈ G'.neighborFinset uU, ∀ b ∈ G'.neighborFinset uU, a ≠ b → G'.Adj a b := by
      intro a ha b hb hab
      rw [mem_neighborFinset] at ha hb
      have haG : G.Adj u a.1 := by
        rcases ha with hG | ⟨hm, _⟩
        · exact hG
        · have hm' : s(uU, a) = s(x'U, yU) := Set.mem_singleton_iff.mp hm
          rcases Sym2.eq_iff.mp hm' with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact (hux' (congrArg Subtype.val h1)).elim
          · exact (huy (congrArg Subtype.val h1)).elim
      have hbG : G.Adj u b.1 := by
        rcases hb with hG | ⟨hm, _⟩
        · exact hG
        · have hm' : s(uU, b) = s(x'U, yU) := Set.mem_singleton_iff.mp hm
          rcases Sym2.eq_iff.mp hm' with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact (hux' (congrArg Subtype.val h1)).elim
          · exact (huy (congrArg Subtype.val h1)).elim
      exact Or.inl (hcl3 u hux huy hdu_lt a.1 ((G.mem_neighborFinset u _).mpr haG)
        b.1 ((G.mem_neighborFinset u _).mpr hbG) (fun h ↦ hab (Subtype.ext h)))
    have hG''2_sub : (G'.induce ({uU}ᶜ : Set (U : Set V))).IsVertexConnected 2 :=
      isVertexConnected_two_erase_of_isClique_neighborFinset hG'2 (by omega) hu_cl
    -- Work on flat `U2 := U.erase u` (isomorphic to `G' - uU`) to avoid nested subtypes.
    let U2 : Finset V := U.erase u
    have hx'U2 : x' ∈ U2 := Finset.mem_erase.mpr ⟨hux'.symm, Finset.mem_insert_self _ _⟩
    have hyU2 : y ∈ U2 :=
      Finset.mem_erase.mpr ⟨huy.symm, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
    let x'2 : (U2 : Set V) := ⟨x', hx'U2⟩
    let y2 : (U2 : Set V) := ⟨y, hyU2⟩
    let G2 : SimpleGraph (U2 : Set V) :=
      (G.induce (U2 : Set V)) ⊔ SimpleGraph.fromEdgeSet {s(x'2, y2)}
    have hU2_card : Fintype.card (U2 : Set V) = Fintype.card V - 2 := by
      rw [Fintype.card_of_subtype U2 (fun _ ↦ by simp), Finset.card_erase_of_mem huU]
      have : U.card = Fintype.card V - 1 := by
        rw [hU_eq, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
      omega
    have hG2_iso : G2 ≃g G'.induce ({uU}ᶜ : Set (U : Set V)) :=
      { toFun := fun z ↦ ⟨⟨z.1, (Finset.mem_erase.mp z.2).2⟩,
          fun h ↦ (Finset.mem_erase.mp z.2).1 (congrArg Subtype.val (Set.mem_singleton_iff.mp h))⟩
        invFun := fun w ↦ ⟨w.1.1, Finset.mem_erase.mpr
          ⟨fun h ↦ w.2 (Set.mem_singleton_iff.mpr (Subtype.ext h)), w.1.2⟩⟩
        left_inv := fun z ↦ Subtype.ext rfl
        right_inv := fun w ↦ Subtype.ext (Subtype.ext rfl)
        map_rel_iff' := by
          intro a b
          change (G.Adj a.1 b.1 ∨ (s((⟨a.1, (Finset.mem_erase.mp a.2).2⟩ : (U : Set V)),
              ⟨b.1, (Finset.mem_erase.mp b.2).2⟩) = s(x'U, yU) ∧
              (⟨a.1, (Finset.mem_erase.mp a.2).2⟩ : (U : Set V)) ≠
                ⟨b.1, (Finset.mem_erase.mp b.2).2⟩)) ↔
            (G.Adj a.1 b.1 ∨ (s(a, b) = s(x'2, y2) ∧ a ≠ b))
          simp only [Sym2.eq_iff, ne_eq, Subtype.ext_iff, x'U, yU, x'2, y2] }
    have hG2_2 : G2.IsVertexConnected 2 := by
      rw [isVertexConnected_iff]
      refine ⟨by rw [ENat.card_eq_coe_fintype_card]; exact_mod_cast
        (by omega : 2 < Fintype.card (U2 : Set V)), fun s hs a b ↦ ?_⟩
      let s' : Set ({uU}ᶜ : Set (U : Set V)) := hG2_iso '' s
      have hs' : s'.encard < 2 := by
        rwa [hG2_iso.injective.encard_image s]
      have hpre := (isVertexConnected_iff.mp hG''2_sub).2 hs'
      have ha' : hG2_iso a ∉ s' := fun ⟨z, hzs, hza⟩ ↦ a.2 (hG2_iso.injective hza ▸ hzs)
      have hb' : hG2_iso b ∉ s' := fun ⟨z, hzs, hzb⟩ ↦ b.2 (hG2_iso.injective hzb ▸ hzs)
      obtain ⟨p⟩ := hpre ⟨hG2_iso a, ha'⟩ ⟨hG2_iso b, hb'⟩
      suffices ∀ {p1 p2 : (s'ᶜ : Set ({uU}ᶜ : Set (U : Set V)))}
          (q : ((G'.induce ({uU}ᶜ : Set (U : Set V))).induce s'ᶜ).Walk p1 p2),
          (G2.induce sᶜ).Reachable
            ⟨hG2_iso.symm p1.1, fun h ↦ p1.2 ⟨_, h, hG2_iso.apply_symm_apply _⟩⟩
            ⟨hG2_iso.symm p2.1, fun h ↦ p2.2 ⟨_, h, hG2_iso.apply_symm_apply _⟩⟩ by
        have hr := this p
        rwa [show (⟨hG2_iso.symm (hG2_iso a), _⟩ : (sᶜ : Set (U2 : Set V))) = a from
              Subtype.ext (hG2_iso.symm_apply_apply a),
            show (⟨hG2_iso.symm (hG2_iso b), _⟩ : (sᶜ : Set (U2 : Set V))) = b from
              Subtype.ext (hG2_iso.symm_apply_apply b)] at hr
      intro p1 p2 q
      induction q with
      | nil => exact Reachable.refl _
      | @cons p1 p3 p2 hp _ ih =>
        have hadj : (G2.induce sᶜ).Adj
            ⟨hG2_iso.symm p1.1, fun h ↦ p1.2 ⟨_, h, hG2_iso.apply_symm_apply _⟩⟩
            ⟨hG2_iso.symm p3.1, fun h ↦ p3.2 ⟨_, h, hG2_iso.apply_symm_apply _⟩⟩ :=
          hG2_iso.symm.map_rel_iff.mpr hp
        exact (Adj.reachable hadj).trans ih
    have hF2 : (F.erase x').card ≤
        (Finset.univ.filter fun z : (U2 : Set V) ↦
          z ≠ x'2 ∧ z ≠ y2 ∧ k - 1 ≤ G2.degree z).card := by
      refine Finset.card_le_card_of_injOn
        (fun z ↦ if h : z ∈ S ∧ z ≠ u then
          ⟨z, Finset.mem_erase.mpr ⟨h.2, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h.1)⟩⟩
          else x'2)
        (fun z hz ↦ ?_) (fun z1 hz1 z2 hz2 hEq ↦ ?_)
      · rw [Finset.mem_coe, Finset.mem_erase] at hz
        obtain ⟨hzx', hzF⟩ := hz
        obtain ⟨hzx, hzy, hdz⟩ := (Finset.mem_filter.mp hzF).2
        have hzS : z ∈ S := by simp [S, hzy, hzx', hzx]
        have hzu : z ≠ u := fun h ↦ by subst h; omega
        have hcond : z ∈ S ∧ z ≠ u := ⟨hzS, hzu⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [dite_eq_left_of_eq_true (eq_true hcond)]
        refine ⟨fun h ↦ hzx' (congrArg Subtype.val h), fun h ↦ hzy (congrArg Subtype.val h), ?_⟩
        -- Every `G`-neighbor of `z` other than `u` lies in `U2` and is a `G2`-neighbor of `z`.
        have hsub : ((G.neighborFinset z).erase u).card ≤
            (G2.neighborFinset ⟨z, Finset.mem_erase.mpr
              ⟨hzu, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hzS)⟩⟩).card := by
          refine Finset.card_le_card_of_injOn
            (fun w ↦ if hw : w ∈ U2 then ⟨w, hw⟩ else x'2)
            (fun w hw ↦ ?_) (fun w1 hw1 w2 hw2 hEq' ↦ ?_)
          · rw [Finset.mem_coe, Finset.mem_erase, G.mem_neighborFinset] at hw
            have hwx : w ≠ x := by
              rintro rfl
              have hm : z ∈ G.neighborFinset w := (G.mem_neighborFinset w z).mpr hw.2.symm
              rw [hNx_eq, Finset.mem_insert, Finset.mem_singleton] at hm
              exact hm.elim hzx' hzy
            have hwU2 : w ∈ U2 := Finset.mem_erase.mpr ⟨hw.1, by
              rw [hU_eq]; exact Finset.mem_erase.mpr ⟨hwx, Finset.mem_univ _⟩⟩
            simp only [hwU2, ↓reduceDIte, Finset.mem_coe, G2.mem_neighborFinset]
            exact Or.inl hw.2
          · rw [Finset.mem_coe, Finset.mem_erase, G.mem_neighborFinset] at hw1 hw2
            have hw1x : w1 ≠ x := by
              rintro rfl
              have hm : z ∈ G.neighborFinset w1 := (G.mem_neighborFinset w1 z).mpr hw1.2.symm
              rw [hNx_eq, Finset.mem_insert, Finset.mem_singleton] at hm
              exact hm.elim hzx' hzy
            have hw2x : w2 ≠ x := by
              rintro rfl
              have hm : z ∈ G.neighborFinset w2 := (G.mem_neighborFinset w2 z).mpr hw2.2.symm
              rw [hNx_eq, Finset.mem_insert, Finset.mem_singleton] at hm
              exact hm.elim hzx' hzy
            have hw1U2 : w1 ∈ U2 := Finset.mem_erase.mpr ⟨hw1.1, by
              rw [hU_eq]; exact Finset.mem_erase.mpr ⟨hw1x, Finset.mem_univ _⟩⟩
            have hw2U2 : w2 ∈ U2 := Finset.mem_erase.mpr ⟨hw2.1, by
              rw [hU_eq]; exact Finset.mem_erase.mpr ⟨hw2x, Finset.mem_univ _⟩⟩
            simp only [hw1U2, hw2U2, ↓reduceDIte] at hEq'
            exact congrArg Subtype.val hEq'
        have hpred := Finset.pred_card_le_card_erase (s := G.neighborFinset z) (a := u)
        rw [G.card_neighborFinset_eq_degree] at hpred
        rw [G2.card_neighborFinset_eq_degree] at hsub
        omega
      · rw [Finset.mem_coe, Finset.mem_erase] at hz1 hz2
        obtain ⟨hz1x', hz1F⟩ := hz1; obtain ⟨hz2x', hz2F⟩ := hz2
        obtain ⟨hz1x, hz1y, hdz1⟩ := (Finset.mem_filter.mp hz1F).2
        obtain ⟨hz2x, hz2y, hdz2⟩ := (Finset.mem_filter.mp hz2F).2
        have hc1 : z1 ∈ S ∧ z1 ≠ u := ⟨by simp [S, hz1y, hz1x', hz1x], fun h ↦ by subst h; omega⟩
        have hc2 : z2 ∈ S ∧ z2 ≠ u := ⟨by simp [S, hz2y, hz2x', hz2x], fun h ↦ by subst h; omega⟩
        dsimp only at hEq
        rw [dite_eq_left_of_eq_true (eq_true hc1), dite_eq_left_of_eq_true (eq_true hc2)] at hEq
        exact congrArg Subtype.val hEq
    have hF2_le : Fintype.card (U2 : Set V) - 1 ≤
        2 * (Finset.univ.filter fun z : (U2 : Set V) ↦
          z ≠ x'2 ∧ z ≠ y2 ∧ k - 1 ≤ G2.degree z).card := by
      have h1 := Finset.pred_card_le_card_erase (s := F) (a := x'); omega
    obtain ⟨P2, hP2p, hP2l⟩ :=
      hIH G2 x'2 y2 (fun h ↦ hx'y (congrArg Subtype.val h)) (k - 1) hG2_2 hF2_le
        (Prod.Lex.left _ _ (by omega))
    -- Embed `G2` into `G'` via `U2 ⊆ U`.
    have hU2_sub : ∀ z : (U2 : Set V), z.1 ∈ U := fun z ↦ (Finset.mem_erase.mp z.2).2
    let emb : G2 →g G' :=
      { toFun := fun z ↦ ⟨z.1, hU2_sub z⟩
        map_rel' := by
          intro a b hab
          rcases hab with hG | ⟨hm, hne⟩
          · exact Or.inl hG
          · right
            change s((⟨a.1, hU2_sub a⟩ : (U : Set V)), ⟨b.1, hU2_sub b⟩) = s(x'U, yU) ∧
              (⟨a.1, hU2_sub a⟩ : (U : Set V)) ≠ ⟨b.1, hU2_sub b⟩
            have hm' : s(a, b) = s(x'2, y2) := Set.mem_singleton_iff.mp hm
            simp only [Sym2.eq_iff, ne_eq, Subtype.ext_iff, x'2, y2, x'U, yU] at hm' hne ⊢
            exact ⟨hm', hne⟩ }
    have hemb_inj : Function.Injective emb := fun a b h ↦
      Subtype.ext (congrArg (fun z : (U : Set V) ↦ z.1) h)
    exact hlift (P2.map emb) (hP2p.map hemb_inj) (by rw [Walk.length_map]; exact hP2l)
  · -- Every vertex in `S` is feasible (`k ≤ deg z`): apply `hIH` to `G'` (`|U| = n - 1 < n`).
    push Not at hex_nf
    have hF'_card : S.card ≤
        (Finset.univ.filter fun z : (U : Set V) ↦ z ≠ x'U ∧ z ≠ yU ∧ k ≤ G'.degree z).card := by
      refine Finset.card_le_card_of_injOn
        (fun z ↦ if h : z ∈ S then ⟨z, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)⟩
          else x'U)
        (fun z hz ↦ ?_) (fun z1 hz1 z2 hz2 hEq ↦ ?_)
      · have hzS : z ∈ S := hz
        have hz' := hzS; simp only [S, Finset.mem_erase, Finset.mem_univ, and_true] at hz'
        simp only [hzS, ↓reduceDIte, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ hz'.2.1 (congrArg Subtype.val h), fun h ↦ hz'.1 (congrArg Subtype.val h),
          by rw [hdeg_S z hzS]; exact hex_nf z hzS⟩
      · have hz1S : z1 ∈ S := hz1; have hz2S : z2 ∈ S := hz2
        simp only [hz1S, hz2S, ↓reduceDIte] at hEq
        exact congrArg Subtype.val hEq
    have hS_card : S.card = Fintype.card V - 3 := by
      have h1 := Finset.card_insert_of_notMem (a := x') (s := insert y S) (by simp [hx'y, hx'S])
      have h2' := Finset.card_insert_of_notMem (a := y) (s := S) hyS
      have h3 : U.card = Fintype.card V - 1 := by
        rw [hU_eq, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
      change U.card = _ at h1; omega
    obtain ⟨P', hP'p, hP'l⟩ :=
      hIH G' x'U yU (fun h ↦ hx'y (congrArg Subtype.val h)) k hG'2 (by omega)
        (Prod.Lex.right _ (Prod.Lex.left _ _ (by omega)))
    exact hlift P' hP'p (by omega)

end PaperLib.SimpleGraph
