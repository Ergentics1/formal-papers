module

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.LastEar

/-!
# Ear Decomposition and $M$-Admissible Vertices in Minimally $M$-Connected Graphs

This module completes the Jackson–Jordán ear-decomposition existence theorem for $M$-admissible
vertices (Jackson–Jordán, JCTB 2005, Section 4): every $3$-connected minimally $M$-connected
graph `G` on `≥ 5` vertices with an edge `ab` and a vertex `c` admits an $M$-admissible
vertex `w ∉ {a, b, c}`.

## Main Results

- `SimpleGraph.cleave_last_ear_to_threeConn`: cleaving the last-ear planar circuit `C[V_C]` along
  $2$-separations produces a $3$-connected planar circuit `K` on `A ⊇ X` (`5 ≤ A.card`) with
  `A \ X` critical in `K`, `G[A] ≤ K`, identical edges incident to `X`, and all virtual edges
  inside `V_H`.
- `SimpleGraph.exists_isMAdm_avoid_edge_vertex_of_isMinMConn`: combines
  `RelativeAdmissible.exists_isRelAdm_in_compl` and
  `RelativeAdmissible.exists_min_critical_circuit_of_oneReduce` with rigid-subset chord
  deletion to produce `w ∉ {a, b, c}` with `G.IsMAdm w`.
-/

@[expose] public section

namespace SimpleGraph

open PaperLib.FrameworkGlobalRigidity (IsTwoSep)

variable {V : Type*} [Fintype V]

section EarCleavage

private lemma card_coe_finset {W : Type*} (S : Finset W) :
    Fintype.card ↥(S : Set W) = S.card :=
  Fintype.card_ofFinset S (fun _ ↦ Finset.mem_coe)

private lemma card_edgeFinsetOn_induce_eq {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (T : Finset W) (U : Finset ↥(T : Set W))
    [DecidableRel H.Adj] [DecidableRel (H.induce (T : Set W)).Adj] :
    ((H.induce (T : Set W)).edgeFinsetOn U).card =
      (H.edgeFinsetOn (U.map ⟨Subtype.val, Subtype.val_injective⟩)).card := by
  refine Finset.card_bij (fun e _ ↦ e.map Subtype.val) ?_ ?_ ?_
  · intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨hxy, hx, hy⟩ := edgeFinsetOn_mk_mem.mp he
      exact edgeFinsetOn_mk_mem.mpr ⟨hxy,
        Finset.mem_map.mpr ⟨x, hx, rfl⟩, Finset.mem_map.mpr ⟨y, hy, rfl⟩⟩
  · intro e₁ _ e₂ _ h
    exact Sym2.map.injective Subtype.val_injective h
  · intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨hxy, hx, hy⟩ := edgeFinsetOn_mk_mem.mp he
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
      exact ⟨s(a, b), edgeFinsetOn_mk_mem.mpr ⟨hxy, ha, hb⟩, rfl⟩

/-- **Last-Ear Cleavage**: given a planar circuit `K` on `A ⊇ X` (`2 ≤ X.card`) whose complement
`W_A := {u ∈ A | u.1 ∉ X}` is critical in `K`, with `G[A] ≤ K`, identical edges incident to `X`,
every `G`-neighbor of `X` in `A`, and every virtual edge of `K \ G` inside `V_H := Xᶜ`,
cleaving `K` along $2$-separations produces a $3$-connected planar circuit `K'` on `A' ⊇ X`
(`5 ≤ A'.card`) preserving all these invariants. -/
theorem cleave_last_ear_to_threeConn [DecidableEq V] {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3) {X : Finset V} (hX2 : 2 ≤ X.card) (hVH4 : 4 ≤ Xᶜ.card) :
    ∀ n : ℕ, ∀ (A : Finset V) (K : SimpleGraph ↥(A : Set V)),
      A.card = n → X ⊆ A → K.IsPlanarCircuit →
      K.IsCritical (Finset.univ.filter fun u : ↥(A : Set V) ↦ u.1 ∉ X) →
      G.induce (A : Set V) ≤ K →
      (∀ u v : ↥(A : Set V), (u.1 ∈ X ∨ v.1 ∈ X) → (K.Adj u v ↔ G.Adj u.1 v.1)) →
      (∀ x ∈ X, ∀ u : V, G.Adj x u → u ∈ A) →
      (∀ u v : ↥(A : Set V), K.Adj u v → G.Adj u.1 v.1 ∨ (u.1 ∉ X ∧ v.1 ∉ X)) →
      ∃ (A' : Finset V) (K' : SimpleGraph ↥(A' : Set V)),
        X ⊆ A' ∧ A' ⊆ A ∧ 5 ≤ A'.card ∧
        K'.IsPlanarCircuit ∧ K'.IsVertexConnected 3 ∧
        K'.IsCritical (Finset.univ.filter fun u : ↥(A' : Set V) ↦ u.1 ∉ X) ∧
        G.induce (A' : Set V) ≤ K' ∧
        (∀ u v : ↥(A' : Set V), (u.1 ∈ X ∨ v.1 ∈ X) → (K'.Adj u v ↔ G.Adj u.1 v.1)) ∧
        (∀ x ∈ X, ∀ u : V, G.Adj x u → u ∈ A') ∧
        (∀ u v : ↥(A' : Set V), K'.Adj u v → G.Adj u.1 v.1 ∨ (u.1 ∉ X ∧ v.1 ∉ X)) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro A K hn hXA hK hW_crit hGA_le hX_adj hX_nbr hK_virt
    classical
    let W_A : Finset ↥(A : Set V) := Finset.univ.filter fun u ↦ u.1 ∉ X
    have hK4 : 4 ≤ A.card := by have := hK.1; rwa [card_coe_finset] at this
    have hWA_compl : W_Aᶜ.card = X.card := by
      have hbij : W_Aᶜ.map ⟨Subtype.val, Subtype.val_injective⟩ = X := by
        ext u; simp only [Finset.mem_map, Finset.mem_compl, W_A, Finset.mem_filter, Finset.mem_univ,
          true_and, not_not, Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨x, hxX, hxu⟩ ↦ hxu ▸ hxX, fun huX ↦ ⟨⟨u, hXA huX⟩, huX, rfl⟩⟩
      rw [← hbij, Finset.card_map]
    have hA5 : 5 ≤ A.card := by
      have hW2 : 2 ≤ W_A.card := ((isCritical_iff_edgeFinsetOn K W_A).mp hW_crit).2.1
      have hsum : W_A.card + W_Aᶜ.card = A.card := by
        rw [Finset.card_compl, card_coe_finset]
        have := Finset.card_le_univ W_A
        rw [card_coe_finset] at this; omega
      by_cases hW3 : 3 ≤ W_A.card
      · omega
      · -- If W_A.card = 2, then W_A separates X from Xᶜ in G, contradicting 3-connectivity
        have hW_eq2 : W_A.card = 2 := by omega
        let s : Set V := (W_A.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V)
        have hs_lt : s.encard < 3 := by
          rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_map, hW_eq2]
          exact_mod_cast (by omega : 2 < 3)
        have hconn := (SimpleGraph.isVertexConnected_iff.mp h3).2 hs_lt
        obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
        have hx₀_s : x₀ ∉ s := fun h ↦ by
          obtain ⟨u, huW, hux⟩ := Finset.mem_map.mp (Finset.mem_coe.mp h)
          dsimp only [Function.Embedding.coeFn_mk] at hux
          exact (Finset.mem_filter.mp huW).2 (hux ▸ hx₀)
        obtain ⟨y₀, hy₀⟩ : ∃ y ∈ Xᶜ, y ∉ s := by
          by_contra hall; push Not at hall
          have hsub : Xᶜ ⊆ W_A.map ⟨Subtype.val, Subtype.val_injective⟩ :=
            fun u hu ↦ Finset.mem_coe.mp (hall u hu)
          have hle := Finset.card_le_card hsub
          rw [Finset.card_map, hW_eq2] at hle; omega
        have hreach := hconn ⟨x₀, hx₀_s⟩ ⟨y₀, hy₀.2⟩
        obtain ⟨p⟩ := hreach
        -- Any walk in G - s from x₀ ∈ X stays in X (all G-neighbors of X outside s lie in X)
        have hstay : ∀ (u v : ↥sᶜ) (q : (G.induce sᶜ).Walk u v),
            u.1 ∈ X → v.1 ∈ X := by
          intro u v q
          induction q with
          | nil => exact id
          | @cons u w v hadj _ ihw =>
            intro huX
            apply ihw
            have hwA : w.1 ∈ A := hX_nbr u.1 huX w.1 hadj
            by_contra hw_notX
            exact w.2 (Finset.mem_coe.mpr (Finset.mem_map.mpr
              ⟨⟨w.1, hwA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_notX⟩, rfl⟩))
        exact ((Finset.mem_compl.mp hy₀.1) (hstay _ _ p hx₀)).elim
    by_cases hK3 : K.IsVertexConnected 3
    · exact ⟨A, K, hXA, Finset.Subset.rfl, hA5, hK, hK3, hW_crit, hGA_le, hX_adj, hX_nbr, hK_virt⟩
    · -- K has a 2-separation (S₁, S₂, p, q)
      have hK2 : K.IsVertexConnected 2 := hK.isMConnected.isVertexConnected_two
      obtain ⟨S₁, S₂, p, q, hsep⟩ :=
        exists_isTwoSep_of_not_isVertexConnected_three (by rw [card_coe_finset]; exact hK4) hK2 hK3
      obtain ⟨hnotpq, hS1_4, hS2_4, _, _, hK1_circ, hK2_circ⟩ := hK.cleave_twoSep hsep
      -- Helper: neither S_i \ {p, q} can be ⊆ W_Aᶜ (else {p.1, q.1} separates it from Xᶜ in G!)
      have hnot_sub_X : ∀ {T₁ T₂ : Finset ↥(A : Set V)}, IsTwoSep K T₁ T₂ p q →
          ∃ u ∈ T₁, u ∉ ({p, q} : Finset ↥(A : Set V)) ∧ u ∈ W_A := by
        intro T₁ T₂ hsp
        by_contra hall; push Not at hall
        have hT1_3 := hsp.2.2.2.1
        obtain ⟨u₀, hu₀T, hu₀pq⟩ : ∃ u ∈ T₁, u ∉ ({p, q} : Finset ↥(A : Set V)) := by
          by_contra hno; push Not at hno
          have hle := Finset.card_le_card hno
          rw [Finset.card_pair hsp.2.2.1] at hle; omega
        have hu₀X : u₀.1 ∈ X := by
          by_contra hnot
          exact hall u₀ hu₀T hu₀pq (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
        let s : Set V := ({p.1, q.1} : Finset V)
        have hs_lt : s.encard < 3 := by
          rw [Set.encard_coe_eq_coe_finsetCard]
          have : ({p.1, q.1} : Finset V).card ≤ 2 := Finset.card_le_two
          exact_mod_cast (by omega : ({p.1, q.1} : Finset V).card < 3)
        have hconn := (SimpleGraph.isVertexConnected_iff.mp h3).2 hs_lt
        have hu₀_s : u₀.1 ∉ s := fun hm ↦ by
          simp only [s, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h
          · exact hu₀pq (Finset.mem_insert.mpr (Or.inl (Subtype.ext h)))
          · exact hu₀pq (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Subtype.ext h))))
        obtain ⟨y₀, hy₀⟩ : ∃ y ∈ Xᶜ, y ∉ s := by
          by_contra hno; push Not at hno
          have hsub : Xᶜ ⊆ ({p.1, q.1} : Finset V) := fun u hu ↦ Finset.mem_coe.mp (hno u hu)
          have hle := Finset.card_le_card hsub
          have h2 : ({p.1, q.1} : Finset V).card ≤ 2 := Finset.card_le_two
          omega
        obtain ⟨walk⟩ := hconn ⟨u₀.1, hu₀_s⟩ ⟨y₀, hy₀.2⟩
        have hstay : ∀ (a b : ↥sᶜ) (w : (G.induce sᶜ).Walk a b),
            (∃ ha : a.1 ∈ A, ⟨a.1, ha⟩ ∈ T₁ ∧ ⟨a.1, ha⟩ ∉ ({p, q} : Finset ↥(A : Set V))) →
            (∃ hb : b.1 ∈ A, ⟨b.1, hb⟩ ∈ T₁ ∧ ⟨b.1, hb⟩ ∉ ({p, q} : Finset ↥(A : Set V))) := by
          intro a b w
          induction w with
          | nil => exact id
          | @cons a c b hadj _ ihw =>
            rintro ⟨ha, haT, hapq⟩
            apply ihw
            have haX : a.1 ∈ X := by
              by_contra hnot
              exact hall ⟨a.1, ha⟩ haT hapq (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
            have hcA : c.1 ∈ A := hX_nbr a.1 haX c.1 hadj
            have hKac : K.Adj ⟨a.1, ha⟩ ⟨c.1, hcA⟩ :=
              (hX_adj ⟨a.1, ha⟩ ⟨c.1, hcA⟩ (Or.inl haX)).mpr hadj
            have hcpq : (⟨c.1, hcA⟩ : ↥(A : Set V)) ∉ ({p, q} : Finset ↥(A : Set V)) := fun hm ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hm
              apply c.2
              simp only [s, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
              exact hm
            have hcT : (⟨c.1, hcA⟩ : ↥(A : Set V)) ∈ T₁ := by
              have hcU : (⟨c.1, hcA⟩ : ↥(A : Set V)) ∈ T₁ ∪ T₂ := hsp.1.symm ▸ Finset.mem_univ _
              rcases Finset.mem_union.mp hcU with h1 | h2
              · exact h1
              · have ha_notT2 : (⟨a.1, ha⟩ : ↥(A : Set V)) ∉ T₂ := fun ha2 ↦
                  hapq (hsp.2.1 ▸ Finset.mem_inter.mpr ⟨haT, ha2⟩)
                by_contra hc_notT1
                exact hsp.2.2.2.2.2 ⟨a.1, ha⟩ haT ha_notT2 ⟨c.1, hcA⟩ h2 hc_notT1 hKac
            exact ⟨hcA, hcT, hcpq⟩
        obtain ⟨hyA, hyT, hypq⟩ := hstay _ _ walk ⟨u₀.2, hu₀T, hu₀pq⟩
        exact (Finset.mem_compl.mp hy₀.1) (by
          by_contra hnot
          exact hall ⟨y₀, hyA⟩ hyT hypq (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩))
      obtain ⟨w₁, hw₁S1, hw₁pq, hw₁W⟩ := hnot_sub_X hsep
      obtain ⟨w₂, hw₂S2, hw₂pq, hw₂W⟩ := hnot_sub_X hsep.symm
      let W₁ := W_A ∩ S₁
      let W₂ := W_A ∩ S₂
      have hW_union : W₁ ∪ W₂ = W_A := by
        rw [← Finset.inter_union_distrib_left, hsep.1, Finset.inter_univ]
      have hW_inter : W₁ ∩ W₂ = W_A ∩ {p, q} := by
        ext u; simp only [W₁, W₂, Finset.mem_inter]
        constructor
        · rintro ⟨⟨huW, hu1⟩, ⟨_, hu2⟩⟩
          exact ⟨huW, hsep.2.1 ▸ Finset.mem_inter.mpr ⟨hu1, hu2⟩⟩
        · rintro ⟨huW, hupq⟩
          obtain ⟨hu1, hu2⟩ := Finset.mem_inter.mp (hsep.2.1.symm ▸ hupq)
          exact ⟨⟨huW, hu1⟩, ⟨huW, hu2⟩⟩
      have hW_edges_sum : (K.edgeFinsetOn W_A).card =
          (K.edgeFinsetOn W₁).card + (K.edgeFinsetOn W₂).card := by
        have hunion : K.edgeFinsetOn W_A = K.edgeFinsetOn W₁ ∪ K.edgeFinsetOn W₂ := by
          ext e
          induction e using Sym2.inductionOn with
          | _ x y =>
            simp only [Finset.mem_union, edgeFinsetOn_mk_mem, W₁, W₂, Finset.mem_inter]
            constructor
            · rintro ⟨hxy, hxW, hyW⟩
              by_cases hx1 : x ∈ S₁
              · by_cases hy1 : y ∈ S₁
                · exact Or.inl ⟨hxy, ⟨hxW, hx1⟩, ⟨hyW, hy1⟩⟩
                · have hy2 : y ∈ S₂ :=
                    (Finset.mem_union.mp (hsep.1.symm ▸ Finset.mem_univ y)).resolve_left hy1
                  have hx2 : x ∈ S₂ := by
                    by_contra hxnot2
                    exact hsep.2.2.2.2.2 x hx1 hxnot2 y hy2 hy1 hxy
                  exact Or.inr ⟨hxy, ⟨hxW, hx2⟩, ⟨hyW, hy2⟩⟩
              · have hx2 : x ∈ S₂ :=
                  (Finset.mem_union.mp (hsep.1.symm ▸ Finset.mem_univ x)).resolve_left hx1
                by_cases hy2 : y ∈ S₂
                · exact Or.inr ⟨hxy, ⟨hxW, hx2⟩, ⟨hyW, hy2⟩⟩
                · have hy1 : y ∈ S₁ :=
                    (Finset.mem_union.mp (hsep.1.symm ▸ Finset.mem_univ y)).resolve_right hy2
                  exact (hsep.2.2.2.2.2 y hy1 hy2 x hx2 hx1 hxy.symm).elim
            · rintro (⟨hxy, ⟨hxW, _⟩, ⟨hyW, _⟩⟩ | ⟨hxy, ⟨hxW, _⟩, ⟨hyW, _⟩⟩) <;>
                exact ⟨hxy, hxW, hyW⟩
        have hdisj : Disjoint (K.edgeFinsetOn W₁) (K.edgeFinsetOn W₂) := by
          rw [Finset.disjoint_left]
          intro e he1 he2
          induction e using Sym2.inductionOn with
          | _ x y =>
            obtain ⟨hxy, hx1, hy1⟩ := edgeFinsetOn_mk_mem.mp he1
            obtain ⟨_, hx2, hy2⟩ := edgeFinsetOn_mk_mem.mp he2
            have hxpq : x ∈ ({p, q} : Finset ↥(A : Set V)) :=
              hsep.2.1 ▸ Finset.mem_inter.mpr
                ⟨(Finset.mem_inter.mp hx1).2, (Finset.mem_inter.mp hx2).2⟩
            have hypq : y ∈ ({p, q} : Finset ↥(A : Set V)) :=
              hsep.2.1 ▸ Finset.mem_inter.mpr
                ⟨(Finset.mem_inter.mp hy1).2, (Finset.mem_inter.mp hy2).2⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxpq hypq
            rcases hxpq with rfl | rfl <;> rcases hypq with rfl | rfl
            · exact hxy.ne rfl
            · exact hnotpq hxy
            · exact hnotpq hxy.symm
            · exact hxy.ne rfl
        rw [hunion, Finset.card_union_of_disjoint hdisj]
      have hK' := (isPlanarCircuit_iff_edgeFinsetOn K).mp hK
      have hW_crit' := (isCritical_iff_edgeFinsetOn K W_A).mp hW_crit
      have hW_card_sum : W_A.card + (W_A ∩ {p, q}).card = W₁.card + W₂.card := by
        have := Finset.card_union_add_card_inter W₁ W₂
        rw [hW_union, hW_inter] at this; exact this
      have hW1_neU : W₁ ≠ Finset.univ := fun h ↦ by
        have : w₂ ∈ S₁ := (Finset.mem_inter.mp (h ▸ Finset.mem_univ w₂)).2
        exact hw₂pq (hsep.2.1 ▸ Finset.mem_inter.mpr ⟨this, hw₂S2⟩)
      have hW2_neU : W₂ ≠ Finset.univ := fun h ↦ by
        have : w₁ ∈ S₂ := (Finset.mem_inter.mp (h ▸ Finset.mem_univ w₁)).2
        exact hw₁pq (hsep.2.1 ▸ Finset.mem_inter.mpr ⟨hw₁S1, this⟩)
      have hW1_pos : 1 ≤ W₁.card := Finset.card_pos.mpr ⟨w₁, Finset.mem_inter.mpr ⟨hw₁W, hw₁S1⟩⟩
      have hW2_pos : 1 ≤ W₂.card := Finset.card_pos.mpr ⟨w₂, Finset.mem_inter.mpr ⟨hw₂W, hw₂S2⟩⟩
      have hle_edge : ∀ U : Finset ↥(A : Set V), U ≠ Finset.univ → 1 ≤ U.card →
          (K.edgeFinsetOn U).card ≤ 2 * U.card - 3 ∨
            (U.card = 1 ∧ (K.edgeFinsetOn U).card = 0) := by
        intro U hUne hU1
        by_cases hU2 : 2 ≤ U.card
        · exact Or.inl (hK'.2.2 U hUne hU2)
        · right
          refine ⟨by omega, ?_⟩
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro e he
          induction e using Sym2.inductionOn with
          | _ x y =>
            obtain ⟨hxy, hxU, hyU⟩ := edgeFinsetOn_mk_mem.mp he
            have h2 : 2 ≤ U.card := by
              have hsub : ({x, y} : Finset ↥(A : Set V)) ⊆ U := by
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl <;> assumption
              calc 2 = ({x, y} : Finset ↥(A : Set V)).card := (Finset.card_pair hxy.ne).symm
                _ ≤ U.card := Finset.card_le_card hsub
            omega
      -- Show (W_A ∩ {p, q}).card = 2, i.e., p ∈ W_A and q ∈ W_A
      have hpq_in_W : (W_A ∩ {p, q}).card = 2 := by
        have hle2 : (W_A ∩ {p, q}).card ≤ 2 := by
          calc (W_A ∩ {p, q}).card ≤ ({p, q} : Finset ↥(A : Set V)).card :=
                Finset.card_le_card Finset.inter_subset_right
            _ = 2 := Finset.card_pair hsep.2.2.1
        have hW1_ge : 1 + (W_A ∩ {p, q}).card ≤ W₁.card := by
          have hsub : insert w₁ (W_A ∩ {p, q}) ⊆ W₁ := by
            intro u hu; rcases Finset.mem_insert.mp hu with rfl | h
            · exact Finset.mem_inter.mpr ⟨hw₁W, hw₁S1⟩
            · obtain ⟨huW, hupq⟩ := Finset.mem_inter.mp h
              exact Finset.mem_inter.mpr
                ⟨huW, (Finset.mem_inter.mp (hsep.2.1.symm ▸ hupq)).1⟩
          have hnot : w₁ ∉ W_A ∩ {p, q} := fun h ↦ hw₁pq (Finset.mem_inter.mp h).2
          have hle := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hnot] at hle; omega
        have hW2_ge : 1 + (W_A ∩ {p, q}).card ≤ W₂.card := by
          have hsub : insert w₂ (W_A ∩ {p, q}) ⊆ W₂ := by
            intro u hu; rcases Finset.mem_insert.mp hu with rfl | h
            · exact Finset.mem_inter.mpr ⟨hw₂W, hw₂S2⟩
            · obtain ⟨huW, hupq⟩ := Finset.mem_inter.mp h
              exact Finset.mem_inter.mpr
                ⟨huW, (Finset.mem_inter.mp (hsep.2.1.symm ▸ hupq)).2⟩
          have hnot : w₂ ∉ W_A ∩ {p, q} := fun h ↦ hw₂pq (Finset.mem_inter.mp h).2
          have hle := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hnot] at hle; omega
        have hW_e := hW_crit'.2.2
        have hW_2 := hW_crit'.2.1
        by_contra hne2
        have hlt2 : (W_A ∩ {p, q}).card ≤ 1 := by omega
        rcases hle_edge W₁ hW1_neU hW1_pos with h1 | ⟨hc1, he1⟩ <;>
          rcases hle_edge W₂ hW2_neU hW2_pos with h2 | ⟨hc2, he2⟩
        · omega
        · omega
        · omega
        · omega
      have hpW : p ∈ W_A := by
        have heq : W_A ∩ {p, q} = {p, q} :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right
            (by rw [Finset.card_pair hsep.2.2.1, hpq_in_W])
        exact (Finset.mem_inter.mp (heq.symm ▸ Finset.mem_insert_self p {q})).1
      have hqW : q ∈ W_A := by
        have heq : W_A ∩ {p, q} = {p, q} :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right
            (by rw [Finset.card_pair hsep.2.2.1, hpq_in_W])
        exact (Finset.mem_inter.mp
          (heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))).1
      have hp_notX : p.1 ∉ X := (Finset.mem_filter.mp hpW).2
      have hq_notX : q.1 ∉ X := (Finset.mem_filter.mp hqW).2
      have hpS1 : p ∈ S₁ := (Finset.mem_inter.mp (hsep.2.1.symm ▸ Finset.mem_insert_self p {q})).1
      have hqS1 : q ∈ S₁ := (Finset.mem_inter.mp
        (hsep.2.1.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))).1
      have hpS2 : p ∈ S₂ := (Finset.mem_inter.mp (hsep.2.1.symm ▸ Finset.mem_insert_self p {q})).2
      have hqS2 : q ∈ S₂ := (Finset.mem_inter.mp
        (hsep.2.1.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))).2
      have hW1_3 : 3 ≤ W₁.card := by
        have hsub : ({p, q, w₁} : Finset ↥(A : Set V)) ⊆ W₁ := by
          intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl
          · exact Finset.mem_inter.mpr ⟨hpW, hpS1⟩
          · exact Finset.mem_inter.mpr ⟨hqW, hqS1⟩
          · exact Finset.mem_inter.mpr ⟨hw₁W, hw₁S1⟩
        have hpw : p ≠ w₁ := fun h ↦ hw₁pq (h ▸ Finset.mem_insert_self p {q})
        have hqw : q ≠ w₁ := fun h ↦
          hw₁pq (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
        have hc3 : ({p, q, w₁} : Finset ↥(A : Set V)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hsep.2.2.1, hpw]), Finset.card_pair hqw]
        exact hc3 ▸ Finset.card_le_card hsub
      have hW2_3 : 3 ≤ W₂.card := by
        have hsub : ({p, q, w₂} : Finset ↥(A : Set V)) ⊆ W₂ := by
          intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl
          · exact Finset.mem_inter.mpr ⟨hpW, hpS2⟩
          · exact Finset.mem_inter.mpr ⟨hqW, hqS2⟩
          · exact Finset.mem_inter.mpr ⟨hw₂W, hw₂S2⟩
        have hpw : p ≠ w₂ := fun h ↦ hw₂pq (h ▸ Finset.mem_insert_self p {q})
        have hqw : q ≠ w₂ := fun h ↦
          hw₂pq (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
        have hc3 : ({p, q, w₂} : Finset ↥(A : Set V)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hsep.2.2.1, hpw]), Finset.card_pair hqw]
        exact hc3 ▸ Finset.card_le_card hsub
      have hE1_le := hK'.2.2 W₁ hW1_neU (by omega)
      have hE2_le := hK'.2.2 W₂ hW2_neU (by omega)
      -- Helper to descend to whichever side (T₁, T₂) has |E_K(W ∩ T₂)| = 2|W ∩ T₂| - 3
      have hdescend : ∀ {T₁ T₂ : Finset ↥(A : Set V)},
          IsTwoSep K T₁ T₂ p q →
          ((K.addEdge p q).induce (T₁ : Set ↥(A : Set V))).IsPlanarCircuit →
          ((K.addEdge p q).induce (T₂ : Set ↥(A : Set V))).IsPlanarCircuit →
          4 ≤ T₂.card →
          3 ≤ (W_A ∩ T₁).card → 3 ≤ (W_A ∩ T₂).card →
          (K.edgeFinsetOn (W_A ∩ T₁)).card = 2 * (W_A ∩ T₁).card - 4 →
          (K.edgeFinsetOn (W_A ∩ T₂)).card = 2 * (W_A ∩ T₂).card - 3 →
          ∃ (A' : Finset V) (K' : SimpleGraph ↥(A' : Set V)),
            X ⊆ A' ∧ A' ⊆ A ∧ 5 ≤ A'.card ∧
            K'.IsPlanarCircuit ∧ K'.IsVertexConnected 3 ∧
            K'.IsCritical (Finset.univ.filter fun u : ↥(A' : Set V) ↦ u.1 ∉ X) ∧
            G.induce (A' : Set V) ≤ K' ∧
            (∀ u v : ↥(A' : Set V), (u.1 ∈ X ∨ v.1 ∈ X) → (K'.Adj u v ↔ G.Adj u.1 v.1)) ∧
            (∀ x ∈ X, ∀ u : V, G.Adj x u → u ∈ A') ∧
            (∀ u v : ↥(A' : Set V), K'.Adj u v → G.Adj u.1 v.1 ∨ (u.1 ∉ X ∧ v.1 ∉ X)) := by
        intro T₁ T₂ hsp hKT1 hKT2 hT2_4 hWT1_3 hWT2_3 hET1 hET2
        have hpT1 : p ∈ T₁ := (Finset.mem_inter.mp (hsp.2.1.symm ▸ Finset.mem_insert_self p {q})).1
        have hqT1 : q ∈ T₁ := (Finset.mem_inter.mp
          (hsp.2.1.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))).1
        have hpT2 : p ∈ T₂ := (Finset.mem_inter.mp (hsp.2.1.symm ▸ Finset.mem_insert_self p {q})).2
        have hqT2 : q ∈ T₂ := (Finset.mem_inter.mp
          (hsp.2.1.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))).2
        -- First deduce T₂ ⊆ W_A (so X ⊆ T₁ \ {p, q}!)
        have hT2_sub_W : T₂ ⊆ W_A := by
          let U₂ : Finset ↥(T₂ : Set ↥(A : Set V)) := Finset.univ.filter fun u ↦ u.1 ∈ W_A
          have hU2_map : U₂.map ⟨Subtype.val, Subtype.val_injective⟩ = W_A ∩ T₂ := by
            ext u; simp only [Finset.mem_map, U₂, Finset.mem_filter, Finset.mem_univ, true_and,
              Function.Embedding.coeFn_mk, Finset.mem_inter]
            exact ⟨fun ⟨x, hxW, hxu⟩ ↦ ⟨hxu ▸ hxW, hxu ▸ x.2⟩,
              fun ⟨huW, hu2⟩ ↦ ⟨⟨u, hu2⟩, huW, rfl⟩⟩
          have hU2_card : U₂.card = (W_A ∩ T₂).card := by rw [← hU2_map, Finset.card_map]
          have hKT2' := (isPlanarCircuit_iff_edgeFinsetOn _).mp hKT2
          have hU2_edges := card_edgeFinsetOn_induce_eq (K.addEdge p q) T₂ U₂
          rw [hU2_map] at hU2_edges
          have hadd2 : ((K.addEdge p q).edgeFinsetOn (W_A ∩ T₂)).card =
              (K.edgeFinsetOn (W_A ∩ T₂)).card + 1 := by
            have hnot_m : s(p, q) ∉ K.edgeFinsetOn (W_A ∩ T₂) := fun hm ↦
              hnotpq (edgeFinsetOn_mk_mem.mp hm).1
            have heq : (K.addEdge p q).edgeFinsetOn (W_A ∩ T₂) =
                insert s(p, q) (K.edgeFinsetOn (W_A ∩ T₂)) := by
              ext e; induction e using Sym2.inductionOn with
              | _ a b =>
                simp only [edgeFinsetOn_mk_mem, addEdge_adj, Finset.mem_insert]
                constructor
                · rintro ⟨hK_ab | ⟨_, hs⟩, ha, hb⟩
                  · exact Or.inr ⟨hK_ab, ha, hb⟩
                  · exact Or.inl hs
                · rintro (hs | ⟨hK_ab, ha, hb⟩)
                  · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · exact ⟨Or.inr ⟨hsp.2.2.1, rfl⟩, Finset.mem_inter.mpr ⟨hpW, hpT2⟩,
                        Finset.mem_inter.mpr ⟨hqW, hqT2⟩⟩
                    · exact ⟨Or.inr ⟨hsp.2.2.1.symm, Sym2.eq_swap⟩,
                        Finset.mem_inter.mpr ⟨hqW, hqT2⟩,
                        Finset.mem_inter.mpr ⟨hpW, hpT2⟩⟩
                  · exact ⟨Or.inl hK_ab, ha, hb⟩
            rw [heq, Finset.card_insert_of_notMem hnot_m]
          have hU2_univ : U₂ = Finset.univ := by
            by_contra hne
            have hle := hKT2'.2.2 U₂ hne (by omega)
            omega
          intro u huT2
          have : (⟨u, huT2⟩ : ↥(T₂ : Set ↥(A : Set V))) ∈ U₂ := hU2_univ ▸ Finset.mem_univ _
          exact (Finset.mem_filter.mp this).2
        -- Now build A₁ := T₁.map Subtype.val and K₁ on ↥(A₁ : Set V) isomorphic to (K+pq)[T₁]
        let A₁ : Finset V := T₁.map ⟨Subtype.val, Subtype.val_injective⟩
        have hA1_sub : A₁ ⊆ A := fun u hu ↦ by
          obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hu; exact x.2
        have hA1_card : A₁.card = T₁.card := Finset.card_map _
        have hA1_lt : A₁.card < n := by
          have hsum := Finset.card_union_add_card_inter T₁ T₂
          rw [hsp.1, hsp.2.1, Finset.card_univ, card_coe_finset,
            Finset.card_pair hsp.2.2.1] at hsum
          omega
        have hX_sub_A1 : X ⊆ A₁ := by
          intro x hxX
          have hxT1 : (⟨x, hXA hxX⟩ : ↥(A : Set V)) ∈ T₁ := by
            have hu := hsp.1.symm ▸ Finset.mem_univ (⟨x, hXA hxX⟩ : ↥(A : Set V))
            rcases Finset.mem_union.mp hu with h1 | h2
            · exact h1
            · exact ((Finset.mem_filter.mp (hT2_sub_W h2)).2 hxX).elim
          exact Finset.mem_map.mpr ⟨⟨x, hXA hxX⟩, hxT1, rfl⟩
        -- Transport (K.addEdge p q).induce T₁ onto ↥(A₁ : Set V) via equivalence eA₁
        have hmem_T1 : ∀ u : ↥(A₁ : Set V), (⟨u.1, hA1_sub u.2⟩ : ↥(A : Set V)) ∈ T₁ := fun u ↦ by
          obtain ⟨x, hxT1, hxu⟩ := Finset.mem_map.mp u.2
          have : x = ⟨u.1, hA1_sub u.2⟩ := Subtype.ext hxu
          exact this ▸ hxT1
        let eA₁ : ↥(A₁ : Set V) ≃ ↥(T₁ : Set ↥(A : Set V)) :=
          { toFun := fun u ↦ ⟨⟨u.1, hA1_sub u.2⟩, hmem_T1 u⟩
            invFun := fun x ↦ ⟨x.1.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
            left_inv := fun u ↦ Subtype.ext rfl
            right_inv := fun x ↦ Subtype.ext (Subtype.ext rfl) }
        let K₁ : SimpleGraph ↥(A₁ : Set V) :=
          ((K.addEdge p q).induce (T₁ : Set ↥(A : Set V))).comap eA₁
        let iso : K₁ ≃g (K.addEdge p q).induce (T₁ : Set ↥(A : Set V)) :=
          { toEquiv := eA₁
            map_rel_iff' := Iff.rfl }
        have hK1_circ' : K₁.IsPlanarCircuit := (iso.isPlanarCircuit_iff).mpr hKT1
        -- Verify W_{A₁} is critical in K₁
        have hW1_crit : K₁.IsCritical (Finset.univ.filter fun u : ↥(A₁ : Set V) ↦ u.1 ∉ X) := by
          let W1A : Finset ↥(A₁ : Set V) := Finset.univ.filter fun u ↦ u.1 ∉ X
          let U₁ : Finset ↥(T₁ : Set ↥(A : Set V)) := Finset.univ.filter fun x ↦ x.1 ∈ W_A
          have hU1_map : U₁.map ⟨Subtype.val, Subtype.val_injective⟩ = W_A ∩ T₁ := by
            ext u; simp only [Finset.mem_map, U₁, Finset.mem_filter, Finset.mem_univ, true_and,
              Function.Embedding.coeFn_mk, Finset.mem_inter]
            exact ⟨fun ⟨x, hxW, hxu⟩ ↦ ⟨hxu ▸ hxW, hxu ▸ x.2⟩,
              fun ⟨huW, hu1⟩ ↦ ⟨⟨u, hu1⟩, huW, rfl⟩⟩
          have hU1_card : U₁.card = (W_A ∩ T₁).card := by rw [← hU1_map, Finset.card_map]
          have hW1_iso : W1A.map eA₁.toEmbedding = U₁ := by
            ext x
            simp only [Finset.mem_map, W1A, U₁, W_A, Finset.mem_filter, Finset.mem_univ, true_and,
              Equiv.toEmbedding_apply]
            constructor
            · rintro ⟨u, hu, rfl⟩; exact hu
            · intro hx; exact ⟨eA₁.symm x, hx, eA₁.apply_symm_apply x⟩
          have hW1A_card : W1A.card = (W_A ∩ T₁).card := by
            rw [← hU1_card, ← hW1_iso, Finset.card_map]
          have hadd1 : ((K.addEdge p q).edgeFinsetOn (W_A ∩ T₁)).card =
              (K.edgeFinsetOn (W_A ∩ T₁)).card + 1 := by
            have hnot_m : s(p, q) ∉ K.edgeFinsetOn (W_A ∩ T₁) := fun hm ↦
              hnotpq (edgeFinsetOn_mk_mem.mp hm).1
            have heq : (K.addEdge p q).edgeFinsetOn (W_A ∩ T₁) =
                insert s(p, q) (K.edgeFinsetOn (W_A ∩ T₁)) := by
              ext e; induction e using Sym2.inductionOn with
              | _ a b =>
                simp only [edgeFinsetOn_mk_mem, addEdge_adj, Finset.mem_insert]
                constructor
                · rintro ⟨hK_ab | ⟨_, hs⟩, ha, hb⟩
                  · exact Or.inr ⟨hK_ab, ha, hb⟩
                  · exact Or.inl hs
                · rintro (hs | ⟨hK_ab, ha, hb⟩)
                  · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · exact ⟨Or.inr ⟨hsp.2.2.1, rfl⟩, Finset.mem_inter.mpr ⟨hpW, hpT1⟩,
                        Finset.mem_inter.mpr ⟨hqW, hqT1⟩⟩
                    · exact ⟨Or.inr ⟨hsp.2.2.1.symm, Sym2.eq_swap⟩,
                        Finset.mem_inter.mpr ⟨hqW, hqT1⟩,
                        Finset.mem_inter.mpr ⟨hpW, hpT1⟩⟩
                  · exact ⟨Or.inl hK_ab, ha, hb⟩
            rw [heq, Finset.card_insert_of_notMem hnot_m]
          have hU1_edges := card_edgeFinsetOn_induce_eq (K.addEdge p q) T₁ U₁
          rw [hU1_map] at hU1_edges
          have hcard_eq : (K₁.edgeFinsetOn W1A).card =
              (((K.addEdge p q).induce (T₁ : Set ↥(A : Set V))).edgeFinsetOn U₁).card := by
            have hbi : (K₁.edgeFinsetOn W1A).map
                ⟨Sym2.map eA₁, Sym2.map.injective eA₁.injective⟩ =
                ((K.addEdge p q).induce (T₁ : Set ↥(A : Set V))).edgeFinsetOn U₁ := by
              ext e; induction e using Sym2.inductionOn with
              | _ x y =>
                simp only [Finset.mem_map, edgeFinsetOn_mk_mem, Function.Embedding.coeFn_mk]
                constructor
                · rintro ⟨e', he', heq⟩
                  induction e' using Sym2.inductionOn with
                  | _ a b =>
                    obtain ⟨hab, ha, hb⟩ := edgeFinsetOn_mk_mem.mp he'
                    change s(eA₁ a, eA₁ b) = s(x, y) at heq
                    have haU : eA₁ a ∈ U₁ := hW1_iso ▸ Finset.mem_map.mpr ⟨a, ha, rfl⟩
                    have hbU : eA₁ b ∈ U₁ := hW1_iso ▸ Finset.mem_map.mpr ⟨b, hb, rfl⟩
                    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · exact ⟨hab, haU, hbU⟩
                    · exact ⟨hab.symm, hbU, haU⟩
                · rintro ⟨hxy, hxU, hyU⟩
                  have hxW : eA₁.symm x ∈ W1A := by
                    obtain ⟨a, ha, hax⟩ := Finset.mem_map.mp (hW1_iso.symm ▸ hxU)
                    simp only [Equiv.toEmbedding_apply] at hax
                    have : eA₁.symm x = a := by rw [← hax, eA₁.symm_apply_apply]
                    exact this ▸ ha
                  have hyW : eA₁.symm y ∈ W1A := by
                    obtain ⟨b, hb, hby⟩ := Finset.mem_map.mp (hW1_iso.symm ▸ hyU)
                    simp only [Equiv.toEmbedding_apply] at hby
                    have : eA₁.symm y = b := by rw [← hby, eA₁.symm_apply_apply]
                    exact this ▸ hb
                  refine ⟨s(eA₁.symm x, eA₁.symm y), edgeFinsetOn_mk_mem.mpr ⟨?_, hxW, hyW⟩, ?_⟩
                  · change ((K.addEdge p q).induce _).Adj (eA₁ (eA₁.symm x)) (eA₁ (eA₁.symm y))
                    simpa using hxy
                  · change s(eA₁ (eA₁.symm x), eA₁ (eA₁.symm y)) = s(x, y); simp
            rw [← hbi, Finset.card_map]
          have hW1A_ne : W1A ≠ Finset.univ := fun heq ↦ by
            obtain ⟨x, hxX⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
            have : (⟨x, hX_sub_A1 hxX⟩ : ↥(A₁ : Set V)) ∈ W1A := heq ▸ Finset.mem_univ _
            exact (Finset.mem_filter.mp this).2 hxX
          rw [isCritical_iff_edgeFinsetOn]
          change W1A ≠ Finset.univ ∧ 2 ≤ W1A.card ∧ (K₁.edgeFinsetOn W1A).card = 2 * W1A.card - 3
          exact ⟨hW1A_ne, by omega, by omega⟩
        -- Verify remaining invariants on (A₁, K₁)
        have hGA1_le : G.induce (A₁ : Set V) ≤ K₁ := fun u v huv ↦
          (K.addEdge_adj p q _ _).mpr (Or.inl (hGA_le huv))
        have hX_adj1 : ∀ u v : ↥(A₁ : Set V),
            (u.1 ∈ X ∨ v.1 ∈ X) → (K₁.Adj u v ↔ G.Adj u.1 v.1) := by
          intro u v huv
          have hnot_pq_uv : s((eA₁ u).1, (eA₁ v).1) ≠ s(p, q) := fun hs ↦ by
            rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rcases huv with hu | hv
              · exact hp_notX (by rw [← congrArg Subtype.val h1]; exact hu)
              · exact hq_notX (by rw [← congrArg Subtype.val h2]; exact hv)
            · rcases huv with hu | hv
              · exact hq_notX (by rw [← congrArg Subtype.val h1]; exact hu)
              · exact hp_notX (by rw [← congrArg Subtype.val h2]; exact hv)
          change (K.addEdge p q).Adj (eA₁ u).1 (eA₁ v).1 ↔ G.Adj u.1 v.1
          rw [addEdge_adj]
          constructor
          · rintro (hKuv | ⟨_, hs⟩)
            · exact (hX_adj (eA₁ u).1 (eA₁ v).1 huv).mp hKuv
            · exact (hnot_pq_uv hs).elim
          · intro hGuv
            exact Or.inl ((hX_adj (eA₁ u).1 (eA₁ v).1 huv).mpr hGuv)
        have hX_nbr1 : ∀ x ∈ X, ∀ u : V, G.Adj x u → u ∈ A₁ := by
          intro x hxX u hxu
          have huA : u ∈ A := hX_nbr x hxX u hxu
          have hKxu : K.Adj ⟨x, hXA hxX⟩ ⟨u, huA⟩ :=
            (hX_adj ⟨x, hXA hxX⟩ ⟨u, huA⟩ (Or.inl hxX)).mpr hxu
          have hxT1 : (⟨x, hXA hxX⟩ : ↥(A : Set V)) ∈ T₁ := by
            have := hsp.1.symm ▸ Finset.mem_univ (⟨x, hXA hxX⟩ : ↥(A : Set V))
            exact (Finset.mem_union.mp this).resolve_right fun h2 ↦
              (Finset.mem_filter.mp (hT2_sub_W h2)).2 hxX
          have hxnotT2 : (⟨x, hXA hxX⟩ : ↥(A : Set V)) ∉ T₂ := fun h2 ↦
            (Finset.mem_filter.mp (hT2_sub_W h2)).2 hxX
          have huT1 : (⟨u, huA⟩ : ↥(A : Set V)) ∈ T₁ := by
            by_contra hunot1
            have huT2 : (⟨u, huA⟩ : ↥(A : Set V)) ∈ T₂ :=
              (Finset.mem_union.mp (hsp.1.symm ▸ Finset.mem_univ _)).resolve_left hunot1
            exact hsp.2.2.2.2.2 ⟨x, hXA hxX⟩ hxT1 hxnotT2 ⟨u, huA⟩ huT2 hunot1 hKxu
          exact Finset.mem_map.mpr ⟨⟨u, huA⟩, huT1, rfl⟩
        have hK1_virt : ∀ u v : ↥(A₁ : Set V),
            K₁.Adj u v → G.Adj u.1 v.1 ∨ (u.1 ∉ X ∧ v.1 ∉ X) := by
          intro u v huv
          rcases (K.addEdge_adj p q _ _).mp huv with hKuv | ⟨_, hs⟩
          · exact hK_virt (eA₁ u).1 (eA₁ v).1 hKuv
          · right
            rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have h1' : u.1 = p.1 := congrArg Subtype.val h1
              have h2' : v.1 = q.1 := congrArg Subtype.val h2
              exact ⟨h1'.symm ▸ hp_notX, h2'.symm ▸ hq_notX⟩
            · have h1' : u.1 = q.1 := congrArg Subtype.val h1
              have h2' : v.1 = p.1 := congrArg Subtype.val h2
              exact ⟨h1'.symm ▸ hq_notX, h2'.symm ▸ hp_notX⟩
        obtain ⟨A', K', hXA', hA'sub, hrest⟩ :=
          ih A₁.card hA1_lt A₁ K₁ rfl hX_sub_A1 hK1_circ' hW1_crit hGA1_le hX_adj1 hX_nbr1 hK1_virt
        exact ⟨A', K', hXA', hA'sub.trans hA1_sub, hrest⟩
      have hW_e := hW_crit'.2.2
      dsimp only [W₁, W₂] at hW_edges_sum hW_card_sum hW1_3 hW2_3 hE1_le hE2_le
      by_cases hcase : (K.edgeFinsetOn (W_A ∩ S₂)).card = 2 * (W_A ∩ S₂).card - 3
      · exact hdescend hsep hK1_circ hK2_circ hS2_4 hW1_3 hW2_3 (by omega) hcase
      · exact hdescend hsep.symm hK2_circ hK1_circ hS1_4 hW2_3 hW1_3 (by omega) (by omega)

end EarCleavage

section MainEarTheorem

private lemma isRigidityConnected_of_induce_isMConnected {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (S : Finset W)
    (hS : edgeVertices H.edgeFinset = S) (hM : (H.induce (S : Set W)).IsMConnected) :
    H.IsRigidityConnected 2 := by
  classical
  let f : Sym2 ↥(S : Set W) → Sym2 W := Sym2.map Subtype.val
  have hf_inj : Function.Injective f := Sym2.map.injective Subtype.val_injective
  have hf_img : f '' (H.induce (S : Set W)).edgeSet = H.edgeSet := by
    ext e; induction e using Sym2.inductionOn with
    | _ x y =>
      simp only [Set.mem_image, SimpleGraph.mem_edgeSet]
      constructor
      · rintro ⟨e', he', heq⟩
        induction e' using Sym2.inductionOn with
        | _ a b =>
          change s(a.1, b.1) = s(x, y) at heq
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact he'
          · exact he'.symm
      · intro hxy
        have hxS : x ∈ S :=
          hS ▸ mem_edgeVertices.mpr ⟨s(x, y), mem_edgeFinset.mpr hxy, by simp⟩
        have hyS : y ∈ S :=
          hS ▸ mem_edgeVertices.mpr ⟨s(x, y), mem_edgeFinset.mpr hxy, by simp⟩
        exact ⟨s(⟨x, hxS⟩, ⟨y, hyS⟩), hxy, rfl⟩
  have hE2 : 2 ≤ Nat.card H.edgeSet := by
    rw [← hf_img, Nat.card_image_of_injective hf_inj]; exact hM.1.1
  refine ⟨hE2, Matroid.connected_iff_forall_tutteConn_pos.mpr fun Z hZE hZne hCne ↦ ?_⟩
  rw [H.rigidityMatroid_ground 2] at hZE hCne
  let Z0 : Set (Sym2 ↥(S : Set W)) := f ⁻¹' Z
  have hZ0_sub : Z0 ⊆ (H.induce (S : Set W)).edgeSet := by
    intro e he; have h1 : f e ∈ H.edgeSet := hZE he
    rw [← hf_img] at h1; obtain ⟨e', he', heq⟩ := h1; exact hf_inj heq ▸ he'
  have hZ_eq : f '' Z0 = Z := by
    ext e; simp only [Set.mem_image, Z0, Set.mem_preimage]
    exact ⟨fun ⟨a, ha, hfa⟩ ↦ hfa ▸ ha, fun heZ ↦ by
      obtain ⟨a, _, rfl⟩ := hf_img.symm ▸ hZE heZ; exact ⟨a, heZ, rfl⟩⟩
  have hC0_eq : f '' ((H.induce (S : Set W)).edgeSet \ Z0) = H.edgeSet \ Z := by
    rw [Set.image_sdiff hf_inj, hf_img, hZ_eq]
  have hZ0ne : Z0.Nonempty := by
    obtain ⟨e, he⟩ := hZne; obtain ⟨a, _, rfl⟩ := hf_img.symm ▸ hZE he; exact ⟨a, he⟩
  have hC0ne : ((H.induce (S : Set W)).edgeSet \ Z0).Nonempty := by
    obtain ⟨e, heH, henotZ⟩ := hCne
    obtain ⟨a, haE, rfl⟩ := hf_img.symm ▸ heH; exact ⟨a, haE, henotZ⟩
  have hS4 : 4 ≤ S.card := by
    have := hM.four_le_card; rwa [card_coe_finset] at this
  have hbd := (isMConnected_iff_rk_add_ge hM.four_le_card hM.2).mp hM Z0 hZ0_sub hZ0ne hC0ne
  rw [rk_induce_eq_rk_image hZ0_sub, rk_induce_eq_rk_image Set.sdiff_subset,
    hZ_eq, hC0_eq, card_coe_finset] at hbd
  have hrk_all : (H.rigidityMatroid 2).rk H.edgeSet = 2 * S.card - 3 := by
    rw [← hf_img, ← rk_induce_eq_rk_image Set.Subset.rfl,
      ← (H.induce (S : Set W)).rigidityMatroid_ground 2, Matroid.rk_ground,
      ← rigidityRank_def, hM.rigidityRank_eq, card_coe_finset]
  have hadd := (H.rigidityMatroid 2).tutteConn_add_rank Z
  rw [← Matroid.rk_ground, H.rigidityMatroid_ground 2, hrk_all] at hadd
  omega

private lemma isMConnected_oneReduce_of_ear_circuit [DecidableEq V]
    {G H : SimpleGraph V} [DecidableRel H.Adj] (hHG : H ≤ G) (hH_rc : H.IsRigidityConnected 2)
    {A : Finset V} {K : SimpleGraph ↥(A : Set V)}
    (hXA : (edgeVertices H.edgeFinset)ᶜ ⊆ A)
    (hK_virt : ∀ u v : ↥(A : Set V),
      K.Adj u v → G.Adj u.1 v.1 ∨ (u.1 ∉ (edgeVertices H.edgeFinset)ᶜ ∧
        v.1 ∉ (edgeVertices H.edgeFinset)ᶜ))
    {v₀ x₀ y₀ : ↥(A : Set V)} (hv₀X : v₀.1 ∈ (edgeVertices H.edgeFinset)ᶜ)
    (hv₀x₀_G : G.Adj v₀.1 x₀.1)
    {Q : Finset ↥(A : Set V)} (hv₀Q : v₀ ∉ Q)
    (hQW : Q ∪ (Finset.univ.filter fun u : ↥(A : Set V) ↦
        u.1 ∉ (edgeVertices H.edgeFinset)ᶜ) = ({v₀} : Finset ↥(A : Set V))ᶜ)
    (hinter_QW : 2 ≤ (Q ∩ (Finset.univ.filter fun u : ↥(A : Set V) ↦
      u.1 ∉ (edgeVertices H.edgeFinset)ᶜ)).card)
    (hKQ_circ : ((K.addEdge x₀ y₀).induce (Q : Set ↥(A : Set V))).IsPlanarCircuit) :
    (G.oneReduce v₀.1 x₀.1 y₀.1).IsMConnected := by
  classical
  let V_H := edgeVertices H.edgeFinset
  let X := V_Hᶜ
  let W_A : Finset ↥(A : Set V) := Finset.univ.filter fun u ↦ u.1 ∉ X
  let V' := ↥{u : V | u ≠ v₀.1}
  obtain ⟨G1, hG1_def⟩ :
      ∃ G1 : SimpleGraph V', G1 = G.oneReduce v₀.1 x₀.1 y₀.1 := ⟨_, rfl⟩
  obtain ⟨H', hH'_def⟩ :
      ∃ H' : SimpleGraph V', H' = H.induce {u : V | u ≠ v₀.1} := ⟨_, rfl⟩
  let S_H : Finset V' := Finset.univ.filter fun u ↦ u.1 ∈ V_H
  have hH'_le_G1 : H' ≤ G1 := fun u w huw ↦ by
    rw [hG1_def]; rw [hH'_def] at huw
    exact (oneReduce_adj G v₀.1 x₀.1 y₀.1 u w).mpr (Or.inl (hHG huw))
  have hH'_ef_V : edgeVertices H'.edgeFinset = S_H := by
    ext u
    simp only [mem_edgeVertices, S_H, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨e, he, hu⟩
      induction e using Sym2.inductionOn with
      | _ x y =>
        have hxy : H.Adj x.1 y.1 := by have h1 := mem_edgeFinset.mp he; rwa [hH'_def] at h1
        simp only [Sym2.mem_iff] at hu
        rcases hu with hux | huy
        · exact mem_edgeVertices.mpr ⟨s(x.1, y.1), mem_edgeFinset.mpr hxy, by simp [hux]⟩
        · exact mem_edgeVertices.mpr ⟨s(x.1, y.1), mem_edgeFinset.mpr hxy, by simp [huy]⟩
    · intro huH
      obtain ⟨e, he, hu⟩ := mem_edgeVertices.mp huH
      induction e using Sym2.inductionOn with
      | _ x y =>
        have hxy : H.Adj x y := mem_edgeFinset.mp he
        have hx_ne : x ≠ v₀.1 := fun h ↦ (Finset.mem_compl.mp hv₀X)
          (h ▸ mem_edgeVertices.mpr ⟨s(x, y), he, by simp⟩)
        have hy_ne : y ≠ v₀.1 := fun h ↦ (Finset.mem_compl.mp hv₀X)
          (h ▸ mem_edgeVertices.mpr ⟨s(x, y), he, by simp⟩)
        refine ⟨s(⟨x, hx_ne⟩, ⟨y, hy_ne⟩),
          mem_edgeFinset.mpr (by rw [hH'_def]; exact hxy), ?_⟩
        simp only [Sym2.mem_iff] at hu ⊢
        rcases hu with hux | huy
        · exact Or.inl (Subtype.ext hux)
        · exact Or.inr (Subtype.ext huy)
  have hH'_rc : H'.IsRigidityConnected 2 := by
    have hH_indM : (H.induce (V_H : Set V)).IsMConnected := isMConnected_induce_edgeVertices hH_rc
    have hSH_iso : H'.induce (S_H : Set V') ≃g H.induce (V_H : Set V) :=
      { toFun := fun u ↦ ⟨u.1.1, (Finset.mem_filter.mp u.2).2⟩
        invFun := fun u ↦ ⟨⟨u.1, fun h ↦ (Finset.mem_compl.mp hv₀X) (h ▸ u.2)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ ↦ Subtype.ext rfl
        map_rel_iff' := by intro x y; simp only [induce_adj, hH'_def]; rfl }
    exact isRigidityConnected_of_induce_isMConnected H' S_H hH'_ef_V
      ((hSH_iso.isMConnected_iff).mpr hH_indM)
  let S_Q : Finset V' := Finset.univ.filter fun u ↦ ∃ hu : u.1 ∈ A, ⟨u.1, hu⟩ ∈ Q
  obtain ⟨K_lift, hKl_adj⟩ : ∃ K_lift : SimpleGraph V', ∀ u w : V', K_lift.Adj u w ↔
      ∃ hu : u.1 ∈ A, ∃ hw : w.1 ∈ A,
        ⟨u.1, hu⟩ ∈ Q ∧ ⟨w.1, hw⟩ ∈ Q ∧
          (K.addEdge x₀ y₀).Adj ⟨u.1, hu⟩ ⟨w.1, hw⟩ :=
    ⟨{ Adj := fun u w ↦ ∃ hu : u.1 ∈ A, ∃ hw : w.1 ∈ A,
         ⟨u.1, hu⟩ ∈ Q ∧ ⟨w.1, hw⟩ ∈ Q ∧
           (K.addEdge x₀ y₀).Adj ⟨u.1, hu⟩ ⟨w.1, hw⟩
       symm := ⟨by
         rintro u w ⟨hu, hw, huQ, hwQ, hadj⟩; exact ⟨hw, hu, hwQ, huQ, hadj.symm⟩⟩
       loopless := ⟨by rintro u ⟨_, _, _, _, hadj⟩; exact hadj.ne rfl⟩ },
     fun _ _ ↦ Iff.rfl⟩
  have hKQ_iso :
      K_lift.induce (S_Q : Set V') ≃g (K.addEdge x₀ y₀).induce (Q : Set ↥(A : Set V)) :=
    { toFun := fun u ↦
        let h := (Finset.mem_filter.mp u.2).2
        ⟨⟨u.1.1, h.choose⟩, h.choose_spec⟩
      invFun := fun u ↦
        have hne : u.1.1 ≠ v₀.1 := fun h ↦ hv₀Q (Subtype.ext h ▸ u.2)
        ⟨⟨u.1.1, hne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.1.2, u.2⟩⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      map_rel_iff' := fun {u w} ↦ by
        simp only [induce_adj, hKl_adj]
        constructor
        · intro h
          exact ⟨((Finset.mem_filter.mp u.2).2).choose, ((Finset.mem_filter.mp w.2).2).choose,
            ((Finset.mem_filter.mp u.2).2).choose_spec,
            ((Finset.mem_filter.mp w.2).2).choose_spec, h⟩
        · rintro ⟨_, _, _, _, h⟩; exact h }
  have hKlift_indM : (K_lift.induce (S_Q : Set V')).IsMConnected :=
    ((hKQ_iso.isPlanarCircuit_iff).mpr hKQ_circ).isMConnected
  have hKlift_ef_V : edgeVertices K_lift.edgeFinset = S_Q := by
    ext u
    simp only [mem_edgeVertices, S_Q, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨e, he, hu⟩
      induction e using Sym2.inductionOn with
      | _ x y =>
        obtain ⟨hxA, hyA, hxQ, hyQ, _⟩ := (hKl_adj x y).mp (mem_edgeFinset.mp he)
        simp only [Sym2.mem_iff] at hu
        rcases hu with hux | huy
        · exact hux ▸ ⟨hxA, hxQ⟩
        · exact huy ▸ ⟨hyA, hyQ⟩
    · rintro ⟨huA, huQ⟩
      obtain ⟨w, huw⟩ :=
        hKlift_indM.2 ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huA, huQ⟩⟩
      exact ⟨s(u, w.1), mem_edgeFinset.mpr huw, by simp⟩
  have hKlift_rc : K_lift.IsRigidityConnected 2 :=
    isRigidityConnected_of_induce_isMConnected K_lift S_Q hKlift_ef_V hKlift_indM
  have hSH_SQ_inter : 2 ≤ (S_H ∩ S_Q).card := by
    let g : ↥(A : Set V) → V' :=
      fun u ↦ if h : u.1 = v₀.1 then ⟨x₀.1, hv₀x₀_G.ne.symm⟩ else ⟨u.1, h⟩
    have hmap_sub : (Q ∩ W_A).image g ⊆ S_H ∩ S_Q := by
      intro z hz
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨huQ, huW⟩ := Finset.mem_inter.mp hu
      have hne : u.1 ≠ v₀.1 := fun h ↦ hv₀Q (Subtype.ext h ▸ huQ)
      dsimp only [g]
      rw [dite_eq_right hne]
      have huVH : u.1 ∈ V_H := by
        have hnotX := (Finset.mem_filter.mp huW).2
        rw [← compl_compl V_H]; exact Finset.mem_compl.mpr hnotX
      exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huVH⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2, huQ⟩⟩
    have hcard_im : ((Q ∩ W_A).image g).card = (Q ∩ W_A).card := by
      apply Finset.card_image_of_injOn
      intro u₁ hu₁ u₂ hu₂ heq
      have hne1 : u₁.1 ≠ v₀.1 :=
        fun h ↦ hv₀Q (Subtype.ext h ▸ (Finset.mem_inter.mp hu₁).1)
      have hne2 : u₂.1 ≠ v₀.1 :=
        fun h ↦ hv₀Q (Subtype.ext h ▸ (Finset.mem_inter.mp hu₂).1)
      dsimp only [g] at heq
      rw [dite_eq_right hne1, dite_eq_right hne2] at heq
      exact Subtype.ext (congrArg (Subtype.val : V' → V) heq)
    calc 2 ≤ (Q ∩ W_A).card := hinter_QW
      _ = ((Q ∩ W_A).image g).card := hcard_im.symm
      _ ≤ (S_H ∩ S_Q).card := Finset.card_le_card hmap_sub
  have hHK_rc : (H' ⊔ K_lift).IsRigidityConnected 2 := by
    refine isRigidityConnected_sup_of_card_inter_ge_two hH'_rc hKlift_rc ?_
    rw [hH'_ef_V, hKlift_ef_V]; exact hSH_SQ_inter
  have hHK_no : ∀ u : V', ∃ w : V', (H' ⊔ K_lift).Adj u w := by
    intro u
    by_cases huH : u.1 ∈ V_H
    · have huSH : u ∈ edgeVertices H'.edgeFinset :=
        hH'_ef_V.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, huH⟩
      obtain ⟨e, he, hue⟩ := mem_edgeVertices.mp huSH
      induction e using Sym2.inductionOn with
      | _ x y =>
        have hxy : H'.Adj x y := mem_edgeFinset.mp he
        simp only [Sym2.mem_iff] at hue
        rcases hue with rfl | rfl
        · exact ⟨y, Or.inl hxy⟩
        · exact ⟨x, Or.inl hxy.symm⟩
    · have huX : u.1 ∈ X := Finset.mem_compl.mpr huH
      have huA : u.1 ∈ A := hXA huX
      have hu_ne : (⟨u.1, huA⟩ : ↥(A : Set V)) ≠ v₀ :=
        fun h ↦ u.2 (congrArg Subtype.val h)
      have hu_QW : (⟨u.1, huA⟩ : ↥(A : Set V)) ∈ Q ∪ W_A := by
        rw [hQW, Finset.mem_compl, Finset.mem_singleton]; exact hu_ne
      have huQ : (⟨u.1, huA⟩ : ↥(A : Set V)) ∈ Q :=
        (Finset.mem_union.mp hu_QW).resolve_right fun hW ↦ (Finset.mem_filter.mp hW).2 huX
      have huSQ : u ∈ edgeVertices K_lift.edgeFinset :=
        hKlift_ef_V.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, huA, huQ⟩
      obtain ⟨e, he, hue⟩ := mem_edgeVertices.mp huSQ
      induction e using Sym2.inductionOn with
      | _ x y =>
        have hxy : K_lift.Adj x y := mem_edgeFinset.mp he
        simp only [Sym2.mem_iff] at hue
        rcases hue with rfl | rfl
        · exact ⟨y, Or.inr hxy⟩
        · exact ⟨x, Or.inr hxy.symm⟩
  have hHK_M : (H' ⊔ K_lift).IsMConnected := ⟨hHK_rc, hHK_no⟩
  obtain ⟨G1_plus, hG1p_def⟩ :
      ∃ G1_plus : SimpleGraph V', G1_plus = G1 ⊔ K_lift := ⟨_, rfl⟩
  have hG1p_M : G1_plus.IsMConnected :=
    hG1p_def ▸ hHK_M.of_le (sup_le_sup_right hH'_le_G1 K_lift)
  let E_virt : Finset (Sym2 V') := G1_plus.edgeFinset \ G1.edgeFinset
  have hG1_del : G1_plus.deleteEdges (E_virt : Set (Sym2 V')) = G1 := by
    ext u w
    simp only [deleteEdges_adj, Finset.mem_coe, E_virt, Finset.mem_sdiff, mem_edgeFinset,
      SimpleGraph.mem_edgeSet, hG1p_def, sup_adj]
    tauto
  have hEvirt_notH : ∀ e ∈ E_virt, e ∉ H'.edgeSet := fun e he heH ↦ by
    obtain ⟨_, henot1⟩ := Finset.mem_sdiff.mp he
    exact henot1 (mem_edgeFinset.mpr (edgeSet_mono hH'_le_G1 heH))
  have hEvirt_sub : ∀ e ∈ E_virt, ∀ u ∈ e, u ∈ edgeVertices H'.edgeFinset := by
    intro e he u hu
    induction e using Sym2.inductionOn with
    | _ w₁ w₂ =>
      obtain ⟨h1p, hnot1⟩ := Finset.mem_sdiff.mp he
      have h1p' : G1.Adj w₁ w₂ ∨ K_lift.Adj w₁ w₂ := by
        have h1 := mem_edgeFinset.mp h1p; rwa [hG1p_def] at h1
      have hnot1' : ¬ G1.Adj w₁ w₂ := fun h ↦ hnot1 (mem_edgeFinset.mpr h)
      have hKl : K_lift.Adj w₁ w₂ := h1p'.resolve_left hnot1'
      obtain ⟨hw1A, hw2A, _, _, hKadd⟩ := (hKl_adj w₁ w₂).mp hKl
      rcases (K.addEdge_adj x₀ y₀ _ _).mp hKadd with hKw | ⟨hne, hs⟩
      · have hnotG : ¬ G.Adj w₁.1 w₂.1 := fun hG12 ↦
          hnot1' (by
            rw [hG1_def]; exact (oneReduce_adj G v₀.1 x₀.1 y₀.1 w₁ w₂).mpr (Or.inl hG12))
        have hnotX := (hK_virt ⟨w₁.1, hw1A⟩ ⟨w₂.1, hw2A⟩ hKw).resolve_left hnotG
        rw [hH'_ef_V]
        simp only [Sym2.mem_iff] at hu
        rcases hu with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by rw [← compl_compl V_H]; exact Finset.mem_compl.mpr hnotX.1⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by rw [← compl_compl V_H]; exact Finset.mem_compl.mpr hnotX.2⟩
      · exfalso; apply hnot1'
        rw [hG1_def]
        refine (oneReduce_adj G v₀.1 x₀.1 y₀.1 w₁ w₂).mpr (Or.inr ⟨?_, ?_⟩)
        · intro h; exact hne (Subtype.ext h)
        · rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [congrArg Subtype.val h1, congrArg Subtype.val h2]
          · rw [congrArg Subtype.val h1, congrArg Subtype.val h2]; exact Sym2.eq_swap
  have hG1_M : G1.IsMConnected := hG1_del ▸
    isMConnected_deleteEdges_finset_of_rigid_subset hG1p_M
      (by rw [hG1p_def]; exact hH'_le_G1.trans le_sup_left) hH'_rc E_virt hEvirt_notH hEvirt_sub
  exact hG1_def ▸ hG1_M

/-- **Jackson–Jordán Ear-Decomposition Theorem**: every $3$-connected minimally $M$-connected
graph `G` on at least `5` vertices with an edge `ab` and a vertex `c` has an $M$-admissible
vertex `w ∉ {a, b, c}`. -/
theorem exists_isMAdm_avoid_edge_vertex_of_isMinMConn [DecidableEq V] {G : SimpleGraph V}
    (hmin : G.IsMinMConnected) (h3 : G.IsVertexConnected 3) (h5 : 5 ≤ Fintype.card V)
    {a b : V} (hab : G.Adj a b) (c : V) :
    ∃ w : V, G.IsMAdm w ∧ w ∉ ({a, b, c} : Finset V) := by
  classical
  by_cases hcirc : G.IsPlanarCircuit
  · obtain ⟨w, ⟨x, y, hadm⟩, hw⟩ := hcirc.exists_isCircuitAdm_avoid_edge_vertex h3 h5 hab c
    exact ⟨w, ⟨x, y, hadm.1, hadm.2.1, hadm.2.2.1, hadm.2.2.2.1, hadm.2.2.2.2.1,
      hadm.2.2.2.2.2.isMConnected⟩, hw⟩
  obtain ⟨H, C, hHG, hCG, hHC_eq, hH_rc, hC_rc, hH_mem, hC_prop⟩ :=
    exists_last_ear_of_isMinMConnected_not_circuit hmin hcirc hab c
  obtain ⟨haH, hbH, hcH, hX_ne⟩ := hH_mem
  obtain ⟨hX_sub_VC, hC_circ, hWC_crit⟩ := hC_prop
  let V_H := edgeVertices H.edgeFinset
  let V_C := edgeVertices C.edgeFinset
  let X := V_Hᶜ
  have hH_ind : ∀ u ∈ V_H, ∀ v ∈ V_H, G.Adj u v → H.Adj u v := fun u hu v hv huv ↦
    hmin.adj_of_isRigidityConnected_le hHG hH_rc hu hv huv
  have hC_ind : ∀ u ∈ V_C, ∀ v ∈ V_C, G.Adj u v → C.Adj u v := fun u hu v hv huv ↦
    hmin.adj_of_isRigidityConnected_le hCG hC_rc hu hv huv
  have hHrig := isRigidOn_edgeVertices_of_isRigidityConnected hH_rc
  by_cases hX2 : 2 ≤ X.card
  · -- Case 2: 2 ≤ X.card -> cleave C[V_C], extract IsRelAdmAt, lift to G.IsMAdm!
    have hVH4 : 4 ≤ Xᶜ.card := by rw [compl_compl]; exact hHrig.1
    have hWC_eq : (Finset.univ.filter fun u : ↥(V_C : Set V) ↦ u.1 ∉ X) =
        (Finset.univ.filter fun u : ↥(V_C : Set V) ↦ u.1 ∈ V_H) := by
      ext u; simp [X]
    have hGVC_le : G.induce (V_C : Set V) ≤ C.induce (V_C : Set V) := fun u v huv ↦
      hC_ind u.1 u.2 v.1 v.2 huv
    have hX_adj0 : ∀ u v : ↥(V_C : Set V), (u.1 ∈ X ∨ v.1 ∈ X) →
        ((C.induce (V_C : Set V)).Adj u v ↔ G.Adj u.1 v.1) := fun u v _ ↦
      ⟨fun h ↦ hCG h, fun h ↦ hC_ind u.1 u.2 v.1 v.2 h⟩
    have hX_nbr0 : ∀ x ∈ X, ∀ u : V, G.Adj x u → u ∈ V_C := by
      intro x hxX u hxu
      have hnotH : ¬ H.Adj x u := fun h ↦
        (Finset.mem_compl.mp hxX)
          (mem_edgeVertices.mpr ⟨s(x, u), mem_edgeFinset.mpr h, by simp⟩)
      have hCxu : C.Adj x u := (hHC_eq.symm ▸ hxu).resolve_left hnotH
      exact mem_edgeVertices.mpr ⟨s(x, u), mem_edgeFinset.mpr hCxu, by simp⟩
    have hK_virt0 : ∀ u v : ↥(V_C : Set V), (C.induce (V_C : Set V)).Adj u v →
        G.Adj u.1 v.1 ∨ (u.1 ∉ X ∧ v.1 ∉ X) := fun u v huv ↦ Or.inl (hCG huv)
    obtain ⟨A, K, hXA, _, hA5, hK_circ, hK3, hWA_crit, hGA_le, hX_adj, hX_nbr, hK_virt⟩ :=
      cleave_last_ear_to_threeConn h3 hX2 hVH4 V_C.card V_C (C.induce (V_C : Set V)) rfl
        hX_sub_VC hC_circ (hWC_eq.symm ▸ hWC_crit) hGVC_le hX_adj0 hX_nbr0 hK_virt0
    let W_A : Finset ↥(A : Set V) := Finset.univ.filter fun u ↦ u.1 ∉ X
    have hWA_compl : 2 ≤ W_Aᶜ.card := by
      have hbij : W_Aᶜ.map ⟨Subtype.val, Subtype.val_injective⟩ = X := by
        ext u; simp only [Finset.mem_map, Finset.mem_compl, W_A, Finset.mem_filter, Finset.mem_univ,
          true_and, not_not, Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨x, hxX, hxu⟩ ↦ hxu ▸ hxX,
          fun huX ↦ ⟨⟨u, hXA huX⟩, huX, rfl⟩⟩
      rw [← hbij, Finset.card_map] at hX2; exact hX2
    obtain ⟨v₀, x₀, y₀, hrel⟩ :=
      exists_isRelAdm_in_compl hK_circ hK3 (by rw [card_coe_finset]; exact hA5) hWA_crit hWA_compl
    obtain ⟨Q, hv₀Q, _, _, hQW, hinter_QW, hKQ_circ⟩ :=
      exists_min_critical_circuit_of_oneReduce hK_circ hrel
    have hv₀X : v₀.1 ∈ X := by
      have := Finset.mem_compl.mp hrel.1
      rw [Finset.mem_filter] at this; push Not at this; exact this (Finset.mem_univ _)
    have hv₀_not_abc : v₀.1 ∉ ({a, b, c} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      have hnotVH : v₀.1 ∉ V_H := Finset.mem_compl.mp hv₀X
      exact ⟨fun h ↦ hnotVH (h ▸ haH), fun h ↦ hnotVH (h ▸ hbH),
        fun h ↦ hnotVH (h ▸ hcH)⟩
    have hv₀x₀_G : G.Adj v₀.1 x₀.1 := (hX_adj v₀ x₀ (Or.inl hv₀X)).mp hrel.2.2.1
    have hv₀y₀_G : G.Adj v₀.1 y₀.1 := (hX_adj v₀ y₀ (Or.inl hv₀X)).mp hrel.2.2.2.1
    have hx₀y₀_ne : x₀.1 ≠ y₀.1 := fun h ↦ hrel.2.2.2.2.1 (Subtype.ext h)
    have hnot_x₀y₀_G : ¬ G.Adj x₀.1 y₀.1 := fun h ↦ hrel.2.2.2.2.2.1 (hGA_le h)
    have hdeg_v₀ : Nat.card (G.neighborSet v₀.1) = 3 := by
      have heq_nb : (K.neighborFinset v₀).map ⟨Subtype.val, Subtype.val_injective⟩ =
          G.neighborFinset v₀.1 := by
        ext u
        simp only [Finset.mem_map, mem_neighborFinset, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨w, hvw, rfl⟩; exact (hX_adj v₀ w (Or.inl hv₀X)).mp hvw
        · intro hvu
          have huA : u ∈ A := hX_nbr v₀.1 hv₀X u hvu
          exact ⟨⟨u, huA⟩, (hX_adj v₀ ⟨u, huA⟩ (Or.inl hv₀X)).mpr hvu, rfl⟩
      rw [G.natCard_neighborSet_eq_degree, ← card_neighborFinset_eq_degree, ← heq_nb,
        Finset.card_map, card_neighborFinset_eq_degree, ← K.natCard_neighborSet_eq_degree]
      exact hrel.2.1
    have hG1_M : (G.oneReduce v₀.1 x₀.1 y₀.1).IsMConnected :=
      isMConnected_oneReduce_of_ear_circuit hHG hH_rc hXA hK_virt hv₀X hv₀x₀_G hv₀Q hQW
        hinter_QW hKQ_circ
    exact ⟨v₀.1,
      ⟨x₀.1, y₀.1, hdeg_v₀, hv₀x₀_G, hv₀y₀_G, hx₀y₀_ne, hnot_x₀y₀_G, hG1_M⟩, hv₀_not_abc⟩
  · -- Case 1: X.card = 1, say X = {w}
    have hX1 : X.card = 1 := by
      have hpos := Finset.card_pos.mpr hX_ne
      dsimp only [X, V_H] at hX2 ⊢; omega
    obtain ⟨w, hXw⟩ := Finset.card_eq_one.mp hX1
    have hwX : w ∈ X := hXw.symm ▸ Finset.mem_singleton_self w
    have hw_not_abc : w ∉ ({a, b, c} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      have hnotVH : w ∉ V_H := Finset.mem_compl.mp hwX
      exact ⟨fun h ↦ hnotVH (h ▸ haH), fun h ↦ hnotVH (h ▸ hbH),
        fun h ↦ hnotVH (h ▸ hcH)⟩
    have hwVC : w ∈ V_C := hX_sub_VC hwX
    have hWC_eq : (Finset.univ.filter fun u : ↥(V_C : Set V) ↦ u.1 ∈ V_H) =
        ({(⟨w, hwVC⟩ : ↥(V_C : Set V))} : Finset ↥(V_C : Set V))ᶜ := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
        Finset.mem_singleton, Subtype.ext_iff]
      constructor
      · intro huH huw; exact (Finset.mem_compl.mp hwX) (huw ▸ huH)
      · intro huw
        by_contra hu_notH
        have huX : u.1 ∈ X := Finset.mem_compl.mpr hu_notH
        rw [hXw, Finset.mem_singleton] at huX; exact huw huX
    have hdegw_C : (C.induce (V_C : Set V)).degree ⟨w, hwVC⟩ = 3 :=
      (hC_circ.isCritical_compl_singleton).mp (hWC_eq ▸ hWC_crit)
    have hdegw_G : G.degree w = 3 := by
      have heq : ((C.induce (V_C : Set V)).neighborFinset ⟨w, hwVC⟩).map
          ⟨Subtype.val, Subtype.val_injective⟩ = G.neighborFinset w := by
        ext u
        simp only [Finset.mem_map, mem_neighborFinset, induce_adj, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨x, hwx, rfl⟩; exact hCG hwx
        · intro hwu
          have hnotH : ¬ H.Adj w u := fun h ↦
            (Finset.mem_compl.mp hwX)
              (mem_edgeVertices.mpr ⟨s(w, u), mem_edgeFinset.mpr h, by simp⟩)
          have hCwu : C.Adj w u := (hHC_eq.symm ▸ hwu).resolve_left hnotH
          have huVC : u ∈ V_C :=
            mem_edgeVertices.mpr ⟨s(w, u), mem_edgeFinset.mpr hCwu, by simp⟩
          exact ⟨⟨u, huVC⟩, hCwu, rfl⟩
      rw [← card_neighborFinset_eq_degree, ← heq, Finset.card_map,
        card_neighborFinset_eq_degree]
      exact hdegw_C
    -- G - w = H[V_H] is IsMConnected
    have hVH_eq : (V_H : Set V) = {u : V | u ≠ w} := by
      ext u; simp only [Finset.mem_coe, Set.mem_ofPred_eq]
      constructor
      · intro huH huw; exact (Finset.mem_compl.mp hwX) (huw ▸ huH)
      · intro huw; by_contra hnot
        have : u ∈ X := Finset.mem_compl.mpr hnot
        rw [hXw, Finset.mem_singleton] at this; exact huw this
    have hGw_M : (G.induce {u : V | u ≠ w}).IsMConnected := by
      have hH_indM := isMConnected_induce_edgeVertices hH_rc
      have hiso : H.induce (V_H : Set V) ≃g G.induce {u : V | u ≠ w} :=
        { toFun := fun u ↦ ⟨u.1, by rw [← hVH_eq]; exact u.2⟩
          invFun := fun u ↦ ⟨u.1, by rw [hVH_eq]; exact u.2⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ Subtype.ext rfl
          map_rel_iff' := fun {x y} ↦ ⟨fun h ↦ hH_ind x.1 x.2 y.1 y.2 h, fun h ↦ hHG h⟩ }
      exact (hiso.isMConnected_iff).mp hH_indM
    -- Pick two neighbors x, y of w; ¬ G.Adj x y (else G - xy is a 1-extension of G - w!)
    obtain ⟨x, y, _, hxy, _, _, hnbrw⟩ := exists_three_neighbors_of_degree_eq_three hdegw_G
    have hwx : G.Adj w x := (G.mem_neighborFinset w x).mp (hnbrw.symm ▸ by simp)
    have hwy : G.Adj w y := (G.mem_neighborFinset w y).mp (hnbrw.symm ▸ by simp)
    have hnot_xy : ¬ G.Adj x y := by
      intro hxyG
      let G' := G.deleteEdges {s(x, y)}
      have hG'_or : G'.oneReduce w x y = G.induce {u : V | u ≠ w} := by
        ext u v
        simp only [oneReduce_adj, G', deleteEdges_adj, Set.mem_singleton_iff, induce_adj]
        constructor
        · rintro (⟨h, _⟩ | ⟨_, hs⟩)
          · exact h
          · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hxyG
            · exact hxyG.symm
        · intro h
          by_cases hs : s(u.1, v.1) = s(x, y)
          · exact Or.inr ⟨h.ne, hs⟩
          · exact Or.inl ⟨h, hs⟩
      have hdegw_G' : 3 ≤ G'.degree w := by
        have hnb_eq : G'.neighborFinset w = G.neighborFinset w := by
          ext u; simp only [mem_neighborFinset, G', deleteEdges_adj, Set.mem_singleton_iff,
            and_iff_left_iff_imp]
          intro _ hs; simp only [Sym2.eq_iff] at hs
          rcases hs with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact hwx.ne rfl
          · exact hwy.ne rfl
        rw [← card_neighborFinset_eq_degree, hnb_eq, card_neighborFinset_eq_degree]; omega
      have hwx' : G'.Adj w x := deleteEdges_adj.mpr ⟨hwx, fun hs ↦ by
        simp only [Set.mem_singleton_iff, Sym2.eq_iff] at hs
        rcases hs with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hwx.ne rfl
        · exact hwy.ne rfl⟩
      have hwy' : G'.Adj w y := deleteEdges_adj.mpr ⟨hwy, fun hs ↦ by
        simp only [Set.mem_singleton_iff, Sym2.eq_iff] at hs
        rcases hs with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hwx.ne rfl
        · exact hwy.ne rfl⟩
      have hG'_M : G'.IsMConnected :=
        isMConnected_of_oneReduce hdegw_G' hwx' hwy' hxy (hG'_or.symm ▸ hGw_M)
      exact hmin.2 s(x, y) hxyG hG'_M
    have hG1_M : (G.oneReduce w x y).IsMConnected :=
      hGw_M.of_le fun u v huv ↦ (oneReduce_adj G w x y u v).mpr (Or.inl huv)
    exact ⟨w, ⟨x, y, (G.natCard_neighborSet_eq_degree w).trans hdegw_G, hwx, hwy, hxy, hnot_xy,
      hG1_M⟩, hw_not_abc⟩

end MainEarTheorem

end SimpleGraph
