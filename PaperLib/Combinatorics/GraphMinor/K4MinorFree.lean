module

public import PaperLib.Combinatorics.GraphMinor.Contraction
public import PaperLib.Combinatorics.GraphMinor.Treewidth

import PaperLib.Combinatorics.GraphMinor.PumpkinBlock
import PaperLib.Combinatorics.GraphMinor.TreeAttachment

/-!
# $K_4$-Minor-Free Graphs, Dirac's Degree-$3$ Theorem, Treewidth $\le 2$, and $3$-Colorability

Structural theory of $K_4$-minor-free simple graphs on canonical `SimpleGraph` carriers under
standard Lean axioms: $K_4$-minor-freeness (`SimpleGraph.IsK4MinorFree`), Dirac's degree-$3$
$K_4$-minor theorem, treewidth at most $2$, proper $3$-colorability, and two vertices of degree
at most $2$.

## Main declarations

* `SimpleGraph.IsK4MinorFree`, `SimpleGraph.isK4MinorFree_def`, `SimpleGraph.isK4MinorFree_iff`,
  `SimpleGraph.IsK4MinorFree.of_le`, `SimpleGraph.IsK4MinorFree.induce`,
  `SimpleGraph.IsK4MinorFree.of_isMinor`, `SimpleGraph.Iso.isK4MinorFree_iff`.
* `SimpleGraph.isMinor_completeGraph_fin4_of_four_le_card_of_three_le_degree`,
  `SimpleGraph.IsK4MinorFree.exists_degree_le_two`.
* `SimpleGraph.IsK4MinorFree.hasTreewidthLe_two`, `SimpleGraph.IsK4MinorFree.treewidth_le_two`.
* `SimpleGraph.IsK4MinorFree.colorable_three`, `SimpleGraph.IsK4MinorFree.exists_two_degree_le_two`,
  `SimpleGraph.isK4MinorFree_cycleGraph_four`, `SimpleGraph.not_isK4MinorFree_completeGraph_fin4`.
-/

public section

namespace SimpleGraph

universe u

/-! ### 1. $K_4$-Minor-Free Graphs -/

section Definition

variable {V W : Type*}

/-- A simple graph `G` is *$K_4$-minor-free* (`SimpleGraph.IsK4MinorFree G`) if it does not
contain `completeGraph (Fin 4)` as a graph minor. -/
@[expose] def IsK4MinorFree (G : SimpleGraph V) : Prop := ¬ IsMinor (completeGraph (Fin 4)) G

/-- Definitional expansion of `SimpleGraph.IsK4MinorFree`. -/
lemma isK4MinorFree_def (G : SimpleGraph V) :
    G.IsK4MinorFree = ¬ IsMinor (completeGraph (Fin 4)) G := rfl

/-- Characterization of `SimpleGraph.IsK4MinorFree` as the absence of a $K_4$ minor. -/
@[simp, grind =]
lemma isK4MinorFree_iff {G : SimpleGraph V} :
    G.IsK4MinorFree ↔ ¬ IsMinor (completeGraph (Fin 4)) G := Iff.rfl

/-- Every spanning subgraph of a $K_4$-minor-free graph is $K_4$-minor-free. -/
theorem IsK4MinorFree.of_le {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) (hG₂ : G₂.IsK4MinorFree) :
    G₁.IsK4MinorFree := fun h₁ ↦ hG₂ (h₁.trans (IsMinor.of_le h))

/-- Every induced subgraph of a $K_4$-minor-free graph is $K_4$-minor-free. -/
theorem IsK4MinorFree.induce {G : SimpleGraph V} (hG : G.IsK4MinorFree) (S : Set V) :
    (G.induce S).IsK4MinorFree := fun hS ↦ hG (hS.trans (isMinor_induce G S))

/-- Every minor of a $K_4$-minor-free graph is $K_4$-minor-free. -/
theorem IsK4MinorFree.of_isMinor {H : SimpleGraph W} {G : SimpleGraph V}
    (hG : G.IsK4MinorFree) (hHG : IsMinor H G) : H.IsK4MinorFree := fun hH ↦ hG (hH.trans hHG)

/-- Graph isomorphism invariance of `SimpleGraph.IsK4MinorFree`. -/
theorem Iso.isK4MinorFree_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsK4MinorFree ↔ H.IsK4MinorFree := not_congr e.isMinor_congr_right

end Definition

/-! ### 2. Private Graph Surgery, Contraction, and Separation Helpers -/
section Helpers
private def addPairEdge {W : Type*} (H : SimpleGraph W) (a b : W) : SimpleGraph W where
  Adj x y := H.Adj x y ∨ (x ≠ y ∧ s(x, y) = s(a, b))
  symm := ⟨fun _ _ h ↦ h.elim (fun h ↦ Or.inl h.symm)
    fun ⟨hne, he⟩ ↦ Or.inr ⟨hne.symm, Sym2.eq_swap.trans he⟩⟩
  loopless := ⟨fun x h ↦ h.elim (H.loopless.irrefl x) fun ⟨hne, _⟩ ↦ hne rfl⟩

private lemma le_addPairEdge {W : Type*} (H : SimpleGraph W) (a b : W) : H ≤ addPairEdge H a b :=
  fun _ _ h ↦ Or.inl h

private lemma addPairEdge_adj_of_ne {W : Type*} {H : SimpleGraph W} {a b : W} (hab : a ≠ b) :
    (addPairEdge H a b).Adj a b := Or.inr ⟨hab, rfl⟩

private lemma degree_eq_ncard_neighborSet {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    G.degree v = (G.neighborSet v).ncard := by
  change (G.neighborFinset v).card = (G.neighborSet v).ncard
  rw [← Set.ncard_coe_finset, coe_neighborFinset]

private lemma contractProj_ne_of_ne {V : Type*} {u v x w : V}
    (hxw : x ≠ w) (hxu : x ≠ u) (hxv : x ≠ v) :
    contractProj s(u, v) x ≠ contractProj s(u, v) w := by
  intro heq
  rcases contractProj_eq_iff.mp heq with h | hpair
  · exact hxw h
  · rcases Sym2.eq_iff.mp hpair with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hxu h1; exact hxv h1]

private noncomputable def addPairEdgeInduceComplIso {V : Type*} (G : SimpleGraph V) (v : V)
    (a b : ({v}ᶜ : Set V)) (hvb : G.Adj v b.1)
    (hv_nb : ∀ z : ({v}ᶜ : Set V), G.Adj v z.1 → z = a ∨ z = b) :
    addPairEdge (G.induce ({v}ᶜ : Set V)) a b ≃g G.contractEdge s(v, a.1) := by
  classical
  refine
    { toFun := fun x ↦ contractProj s(v, a.1) x.1
      invFun := Quotient.lift
        (fun x ↦ if hx : x = v then a else ⟨x, show x ∈ ({v}ᶜ : Set V) from hx⟩) ?_
      left_inv := fun x ↦ by
        rw [contractProj_def, Quotient.lift_mk]; simp [show x.1 ≠ v from x.2]
      right_inv := fun c ↦ by
        obtain ⟨x, rfl⟩ := Quotient.exists_rep c; rw [Quotient.lift_mk]
        by_cases hxv : x = v <;>
          simp only [hxv, ↓reduceDIte, ← contractProj_def, contractProj_eq_iff]
        exact Or.inr Sym2.eq_swap
      map_rel_iff' := ?_ }
  · rintro x y (rfl | hpair)
    · rfl
    · rcases Sym2.eq_iff.mp hpair with ⟨hxv, hya⟩ | ⟨hxa, hyv⟩
      · have hyv : y ≠ v := fun h ↦ a.2 (hya.symm.trans h)
        simp only [hxv, hyv, ↓reduceDIte]; exact Subtype.ext hya.symm
      · have hxv : x ≠ v := fun h ↦ a.2 (hxa.symm.trans h)
        simp only [hxv, hyv, ↓reduceDIte]; exact Subtype.ext hxa
  · intro x y
    have hproj : contractProj s(v, a.1) x.1 = contractProj s(v, a.1) y.1 ↔ x = y := by
      rw [contractProj_eq_iff]
      refine ⟨fun h ↦ h.elim Subtype.ext fun hpair ↦ ?_, fun h ↦ Or.inl (congrArg Subtype.val h)⟩
      rcases Sym2.eq_iff.mp hpair with ⟨hxv, _⟩ | ⟨_, hyv⟩ <;>
        first | exact False.elim (x.2 hxv) | exact False.elim (y.2 hyv)
    change (G.contractEdge s(v, a.1)).Adj (contractProj s(v, a.1) x.1)
      (contractProj s(v, a.1) y.1) ↔ (addPairEdge (G.induce ({v}ᶜ : Set V)) a b).Adj x y
    rw [contractEdge_adj_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨hcne, p, q, hpq, hp, hq⟩
      have hxne : x ≠ y := fun h ↦ hcne (hproj.mpr h)
      have hcases : ∀ {z : ({v}ᶜ : Set V)} {r : V},
          contractProj s(v, a.1) r = contractProj s(v, a.1) z.1 → r = z.1 ∨ (r = v ∧ z = a) := by
        intro z r hr; rcases contractProj_eq_iff.mp hr with rfl | hpair
        · exact Or.inl rfl
        · rcases Sym2.eq_iff.mp hpair with ⟨hrv, hza⟩ | ⟨_, hzv⟩ <;>
            first | exact Or.inr ⟨hrv, Subtype.ext hza⟩ | exact False.elim (z.2 hzv)
      rcases hcases hp with rfl | ⟨rfl, rfl⟩ <;> rcases hcases hq with rfl | ⟨rfl, rfl⟩
      · exact Or.inl hpq
      · exact (hv_nb x hpq.symm).elim (fun h ↦ False.elim (hxne h))
          fun hxb ↦ Or.inr ⟨hxne, by rw [hxb, Sym2.eq_swap]⟩
      · exact (hv_nb y hpq).elim (fun h ↦ False.elim (hxne h.symm))
          fun hyb ↦ Or.inr ⟨hxne, by rw [hyb]⟩
      · exact False.elim (hpq.ne rfl)
    · rintro (hxy | ⟨hxne, hpair⟩)
      · exact ⟨(hproj.not).mpr hxy.ne, x.1, y.1, hxy, rfl, rfl⟩
      · rcases Sym2.eq_iff.mp hpair with ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
        · exact ⟨(hproj.not).mpr hxne, v, b.1, hvb,
            contractProj_eq_iff.mpr (Or.inr (by rw [hxa])), by rw [hyb]⟩
        · exact ⟨(hproj.not).mpr hxne, b.1, v, hvb.symm,
            by rw [hxb], contractProj_eq_iff.mpr (Or.inr (by rw [hya]))⟩

private lemma isMinor_addPairEdge_induce_compl {V : Type*} (G : SimpleGraph V) (v : V)
    (a b : ({v}ᶜ : Set V)) (hva : G.Adj v a.1) (hvb : G.Adj v b.1)
    (hv_nb : ∀ z : ({v}ᶜ : Set V), G.Adj v z.1 → z = a ∨ z = b) :
    IsMinor (addPairEdge (G.induce ({v}ᶜ : Set V)) a b) G :=
  ((addPairEdgeInduceComplIso G v a b hvb hv_nb).isMinor_congr_left.mpr hva.isMinor_contractEdge)

private lemma degree_le_contractEdge_of_ne {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v z : V} [Fintype (Quotient (edgeSetoid s(u, v)))]
    [DecidableRel (G.contractEdge s(u, v)).Adj]
    (hzu : z ≠ u) (hzv : z ≠ v) (hdisj : ¬ (G.Adj u z ∧ G.Adj v z)) :
    G.degree z ≤ (G.contractEdge s(u, v)).degree (contractProj s(u, v) z) := by
  let π := contractProj s(u, v)
  have hinj : Set.InjOn π (G.neighborSet z) := fun w₁ hw₁ w₂ hw₂ hfeq ↦ by
    rcases contractProj_eq_iff.mp hfeq with rfl | hpair
    · rfl
    · rcases Sym2.eq_iff.mp hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact False.elim (hdisj (by first | exact ⟨h1 ▸ hw₁.symm, h2 ▸ hw₂.symm⟩ |
                                         exact ⟨h2 ▸ hw₂.symm, h1 ▸ hw₁.symm⟩))
  rw [degree_eq_ncard_neighborSet, degree_eq_ncard_neighborSet, ← hinj.ncard_image]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro _ ⟨w, hw, rfl⟩
  exact contractEdge_adj_iff.mpr ⟨contractProj_ne_of_ne hw.ne hzu hzv, z, w, hw, rfl, rfl⟩

private lemma degree_sub_one_le_contractEdge {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v z : V} [Fintype (Quotient (edgeSetoid s(u, v)))]
    [DecidableRel (G.contractEdge s(u, v)).Adj] (hzu : z ≠ u) (hzv : z ≠ v) :
    G.degree z - 1 ≤ (G.contractEdge s(u, v)).degree (contractProj s(u, v) z) := by
  let π := contractProj s(u, v); let S : Set V := G.neighborSet z \ {v}
  have hinj : Set.InjOn π S := fun w₁ hw₁ w₂ hw₂ hfeq ↦ by
    rcases contractProj_eq_iff.mp hfeq with rfl | hpair
    · rfl
    · rcases Sym2.eq_iff.mp hpair with ⟨_, h2⟩ | ⟨h1, _⟩ <;>
        first | exact False.elim (hw₂.2 h2) | exact False.elim (hw₁.2 h1)
  rw [degree_eq_ncard_neighborSet, degree_eq_ncard_neighborSet]
  calc (G.neighborSet z).ncard - 1
      = (G.neighborSet z).ncard - ({v} : Set V).ncard := by rw [Set.ncard_singleton]
    _ ≤ (π '' S).ncard := (Set.le_ncard_sdiff _ _).trans_eq hinj.ncard_image.symm
    _ ≤ ((G.contractEdge s(u, v)).neighborSet (π z)).ncard := Set.ncard_le_ncard
        (by rintro _ ⟨w, ⟨hwz, _⟩, rfl⟩
            exact contractEdge_adj_iff.mpr
              ⟨contractProj_ne_of_ne hwz.ne hzu hzv, z, w, hwz, rfl, rfl⟩)
        (Set.toFinite _)

private lemma degree_le_contractEdge_disjoint {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} [Fintype (Quotient (edgeSetoid s(u, v)))]
    [DecidableRel (G.contractEdge s(u, v)).Adj]
    (hdisj : Disjoint (G.neighborSet u) (G.neighborSet v)) :
    (G.degree u - 1) + (G.degree v - 1) ≤
      (G.contractEdge s(u, v)).degree (contractProj s(u, v) u) := by
  let π := contractProj s(u, v)
  let Su : Set V := G.neighborSet u \ {v}; let Sv : Set V := G.neighborSet v \ {u}
  have hinj : Set.InjOn π (Su ∪ Sv) := fun w₁ hw₁ w₂ hw₂ hfeq ↦ by
    rcases contractProj_eq_iff.mp hfeq with rfl | hpair
    · rfl
    · rcases Sym2.eq_iff.mp hpair with ⟨h1, _⟩ | ⟨h1, _⟩
      · rcases hw₁ with ⟨huw, _⟩ | ⟨_, hne⟩ <;>
          first | exact False.elim (G.loopless.irrefl u (h1 ▸ huw)) | exact False.elim (hne h1)
      · rcases hw₁ with ⟨_, hne⟩ | ⟨hvw, _⟩ <;>
          first | exact False.elim (hne h1) | exact False.elim (G.loopless.irrefl v (h1 ▸ hvw))
  have himg : π '' (Su ∪ Sv) ⊆ (G.contractEdge s(u, v)).neighborSet (π u) := by
    rintro _ ⟨w, hwu | hwv, rfl⟩
    · exact contractEdge_adj_iff.mpr
        ⟨(contractProj_ne_of_ne hwu.1.ne.symm hwu.1.ne.symm hwu.2).symm, u, w, hwu.1, rfl, rfl⟩
    · exact contractEdge_adj_iff.mpr
        ⟨(contractProj_ne_of_ne hwv.2 hwv.2 hwv.1.ne.symm).symm, v, w, hwv.1,
         contractProj_eq_iff.mpr (Or.inr Sym2.eq_swap), rfl⟩
  rw [degree_eq_ncard_neighborSet, degree_eq_ncard_neighborSet, degree_eq_ncard_neighborSet]
  calc ((G.neighborSet u).ncard - 1) + ((G.neighborSet v).ncard - 1)
      ≤ Su.ncard + Sv.ncard := Nat.add_le_add
        (by simpa [Su] using Set.le_ncard_sdiff ({v} : Set V) (G.neighborSet u))
        (by simpa [Sv] using Set.le_ncard_sdiff ({u} : Set V) (G.neighborSet v))
    _ = (π '' (Su ∪ Sv)).ncard := (hinj.ncard_image.trans
          (Set.ncard_union_eq (hdisj.mono Set.sdiff_subset Set.sdiff_subset)
            (Set.toFinite _) (Set.toFinite _))).symm
    _ ≤ ((G.contractEdge s(u, v)).neighborSet (π u)).ncard :=
        Set.ncard_le_ncard himg (Set.toFinite _)

private lemma degree_le_contractEdge_extra {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v d : V} [Fintype (Quotient (edgeSetoid s(u, v)))]
    [DecidableRel (G.contractEdge s(u, v)).Adj]
    (huv : G.Adj u v) (hvd : G.Adj v d) (hdu : d ≠ u) (hud : ¬ G.Adj u d) :
    G.degree u ≤ (G.contractEdge s(u, v)).degree (contractProj s(u, v) u) := by
  let π := contractProj s(u, v); let S : Set V := insert d (G.neighborSet u \ {v})
  have hinj : Set.InjOn π S := fun w₁ hw₁ w₂ hw₂ hfeq ↦ by
    rcases contractProj_eq_iff.mp hfeq with rfl | hpair
    · rfl
    · rcases Sym2.eq_iff.mp hpair with ⟨h1, _⟩ | ⟨h1, _⟩
      · rcases hw₁ with hw1 | ⟨huw, _⟩ <;>
          first | exact False.elim (hdu (hw1.symm.trans h1))
                | exact False.elim (G.loopless.irrefl u (h1 ▸ huw))
      · rcases hw₁ with hw1 | ⟨_, hne⟩ <;>
          first | exact False.elim (hvd.ne.symm (hw1.symm.trans h1)) | exact False.elim (hne h1)
  have himg : π '' S ⊆ (G.contractEdge s(u, v)).neighborSet (π u) := by
    rintro _ ⟨w, hwd | hwu, rfl⟩
    · rw [hwd]; exact contractEdge_adj_iff.mpr
        ⟨(contractProj_ne_of_ne hdu hdu hvd.ne.symm).symm, v, d, hvd,
         contractProj_eq_iff.mpr (Or.inr Sym2.eq_swap), rfl⟩
    · exact contractEdge_adj_iff.mpr
        ⟨(contractProj_ne_of_ne hwu.1.ne.symm hwu.1.ne.symm hwu.2).symm, u, w, hwu.1, rfl, rfl⟩
  rw [degree_eq_ncard_neighborSet, degree_eq_ncard_neighborSet]
  calc (G.neighborSet u).ncard
      = (G.neighborSet u \ {v}).ncard + 1 :=
        (Set.ncard_sdiff_singleton_add_one huv (Set.toFinite _)).symm
    _ = (π '' S).ncard := (hinj.ncard_image.trans
          (Set.ncard_insert_of_notMem (a := d) (s := G.neighborSet u \ {v})
            (fun h ↦ hud h.1) (Set.toFinite _))).symm
    _ ≤ ((G.contractEdge s(u, v)).neighborSet (π u)).ncard :=
        Set.ncard_le_ncard himg (Set.toFinite _)

private def reachCompCompl {V : Type*} (G : SimpleGraph V) (S : Set V) {a : V}
    (ha : a ∈ Sᶜ) : Set V :=
  {z : V | ∃ hz : z ∈ Sᶜ, (G.induce Sᶜ).Reachable ⟨a, ha⟩ ⟨z, hz⟩}

private lemma self_mem_reachCompCompl {V : Type*} (G : SimpleGraph V) (S : Set V) {a : V}
    (ha : a ∈ Sᶜ) : a ∈ reachCompCompl G S ha :=
  ⟨ha, .refl _⟩

private lemma connected_induce_reachCompCompl {V : Type*} (G : SimpleGraph V) (S : Set V)
    {a : V} (ha : a ∈ Sᶜ) : (G.induce (reachCompCompl G S ha)).Connected := by
  let C := reachCompCompl G S ha
  refine (connected_iff _).mpr ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_, ⟨⟨a, self_mem_reachCompCompl G S ha⟩⟩⟩
  obtain ⟨_, hrx⟩ := hx; obtain ⟨_, hry⟩ := hy; obtain ⟨p⟩ := hrx.symm.trans hry
  classical
  let F : Set (Sᶜ : Set V) := {z : (Sᶜ : Set V) | z.1 ∈ C}
  let φ : (G.induce Sᶜ).induce F →g G.induce C :=
    { toFun := fun z ↦ ⟨z.1.1, z.2⟩, map_rel' := fun h ↦ h }
  exact ⟨(p.induce F fun z hz ↦ ⟨z.2, hrx.trans ⟨p.takeUntil z hz⟩⟩).map φ⟩

private lemma adj_mem_reachCompCompl {V : Type*} {G : SimpleGraph V} {S : Set V} {a x y : V}
    (ha : a ∈ Sᶜ) (hx : x ∈ reachCompCompl G S ha) (hy : y ∈ Sᶜ) (hxy : G.Adj x y) :
    y ∈ reachCompCompl G S ha :=
  ⟨hy, hx.2.trans (Adj.reachable (show (G.induce Sᶜ).Adj ⟨x, hx.1⟩ ⟨y, hy⟩ from hxy))⟩

private lemma isCutVertex_of_boundary {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {A : Set V} {v : V} (hvA : v ∉ A) (hA : A.Nonempty)
    (hcompl : ((insert v A)ᶜ : Set V).Nonempty)
    (hbd : ∀ x ∈ A, ∀ y : V, G.Adj x y → y ∈ insert v A) :
    G.IsCutVertex v := by
  rw [hG.isCutVertex_iff_not_preconnected]
  intro hpre; obtain ⟨x, hxA⟩ := hA; obtain ⟨w, hw⟩ := hcompl
  obtain ⟨p⟩ := hpre ⟨x, fun h ↦ hvA (h ▸ hxA)⟩ ⟨w, fun h ↦ hw (Or.inl h)⟩
  have hstay : ∀ {u z : ({v}ᶜ : Set V)} (q : (G.induce ({v}ᶜ : Set V)).Walk u z),
      u.1 ∈ A → z.1 ∈ A := by
    intro u z q hu; induction q with
    | nil => exact hu
    | @cons a b _ hab _ ih =>
      exact ih ((hbd a.1 hu b.1 hab).elim (fun h ↦ False.elim (b.2 h)) id)
  exact hw (Or.inr (hstay p hxA))

private lemma isMinor_completeGraph_fin4_of_path_avoiding {V : Type*} {G : SimpleGraph V}
    {x a b c : V} (hxb : x ≠ b) (hxc : x ≠ c) (hac : a ≠ c) (hbc : b ≠ c)
    (hadj_xa : G.Adj x a) (hadj_xb : G.Adj x b) (hadj_xc : G.Adj x c)
    (hadj_ba : G.Adj b a) (hadj_bc : G.Adj b c)
    {ha : a ∈ ({x, b}ᶜ : Set V)} {hc : c ∈ ({x, b}ᶜ : Set V)}
    {p : (G.induce ({x, b}ᶜ : Set V)).Walk ⟨a, ha⟩ ⟨c, hc⟩} (hp : p.IsPath) :
    IsMinor (completeGraph (Fin 4)) G := by
  let H := G.induce ({x, b}ᶜ : Set V)
  have hp_rev := hp.reverse
  generalize hq : p.reverse = q at hp_rev
  cases q with
  | nil => exact False.elim (hac rfl)
  | @cons _ u _ hcu q' =>
    have hc_not_q' : ⟨c, hc⟩ ∉ q'.support := ((Walk.cons_isPath_iff hcu q').mp hp_rev).2
    let B : Fin 4 → Set V := fun
      | 0 => {x} | 1 => {b} | 2 => {c}
      | 3 => Subtype.val '' {z : ({x, b}ᶜ : Set V) | z ∈ q'.support}
    have ha_B3 : a ∈ B 3 := ⟨⟨a, ha⟩, q'.end_mem_support, rfl⟩
    have hu_B3 : u.1 ∈ B 3 := ⟨u, q'.start_mem_support, rfl⟩
    refine (isMinor_iff _ _).mpr ⟨B, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · intro i; fin_cases i; exacts [⟨x, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩, ⟨a, ha_B3⟩]
    · intro i; fin_cases i
      · exact (connected_iff _).mpr ⟨Preconnected.of_subsingleton, ⟨⟨x, rfl⟩⟩⟩
      · exact (connected_iff _).mpr ⟨Preconnected.of_subsingleton, ⟨⟨b, rfl⟩⟩⟩
      · exact (connected_iff _).mpr ⟨Preconnected.of_subsingleton, ⟨⟨c, rfl⟩⟩⟩
      · refine (connected_iff _).mpr ⟨?_, ⟨⟨u.1, hu_B3⟩⟩⟩
        have hreach : ∀ {w₁ w₂ : ({x, b}ᶜ : Set V)} (r : H.Walk w₁ w₂)
            (hr : ∀ z ∈ r.support, z.1 ∈ B 3) (z : ({x, b}ᶜ : Set V)) (hz : z ∈ r.support),
            (G.induce (B 3)).Reachable ⟨w₁.1, hr w₁ r.start_mem_support⟩ ⟨z.1, hr z hz⟩ := by
          intro w₁ w₂ r hr z hz; induction r with
          | nil => simp only [Walk.support_nil, List.mem_singleton] at hz; subst hz; exact .refl _
          | @cons w₁ w₂ w₃ h12 r' ih =>
            simp only [Walk.support_cons, List.mem_cons] at hz
            rcases hz with rfl | hz'
            · exact .refl _
            · exact (Adj.reachable (show (G.induce (B 3)).Adj
                ⟨w₁.1, hr w₁ (Walk.start_mem_support _)⟩
                ⟨w₂.1, hr w₂ (List.mem_cons_of_mem _ r'.start_mem_support)⟩ from h12)).trans
                (ih (fun w hw ↦ hr w (List.mem_cons_of_mem _ hw)) hz')
        rintro ⟨z₁, y₁, hy₁, rfl⟩ ⟨z₂, y₂, hy₂, rfl⟩
        exact (hreach q' (fun z hz ↦ ⟨z, hz, rfl⟩) y₁ hy₁).symm.trans
          (hreach q' (fun z hz ↦ ⟨z, hz, rfl⟩) y₂ hy₂)
    · intro i j hij
      have hB3_avoid : ∀ z ∈ B 3, z ≠ x ∧ z ≠ b ∧ z ≠ c := by
        rintro _ ⟨y, hy, rfl⟩
        exact ⟨fun hyx ↦ y.2 (Or.inl hyx), fun hyb ↦ y.2 (Or.inr hyb),
               fun hyc ↦ hc_not_q' ((Subtype.ext hyc : y = ⟨c, hc⟩) ▸ hy)⟩
      rw [Set.disjoint_left]
      fin_cases i <;> fin_cases j <;> simp only [B, Set.mem_singleton_iff] at hij ⊢
      all_goals first
        | exact False.elim (hij rfl)
        | exact fun z hz1 hz2 ↦ (hB3_avoid z hz2).1 hz1
        | exact fun z hz1 hz2 ↦ (hB3_avoid z hz2).2.1 hz1
        | exact fun z hz1 hz2 ↦ (hB3_avoid z hz2).2.2 hz1
        | exact fun z hz1 hz2 ↦ (hB3_avoid z hz1).1 hz2
        | exact fun z hz1 hz2 ↦ (hB3_avoid z hz1).2.1 hz2
        | exact fun z hz1 hz2 ↦ (hB3_avoid z hz1).2.2 hz2
        | exact fun z hz1 hz2 ↦ by subst hz1 hz2; contradiction
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij
      exacts [⟨x, rfl, b, rfl, hadj_xb⟩, ⟨x, rfl, c, rfl, hadj_xc⟩,
              ⟨x, rfl, a, ha_B3, hadj_xa⟩, ⟨b, rfl, x, rfl, hadj_xb.symm⟩,
              ⟨b, rfl, c, rfl, hadj_bc⟩, ⟨b, rfl, a, ha_B3, hadj_ba⟩,
              ⟨c, rfl, x, rfl, hadj_xc.symm⟩, ⟨c, rfl, b, rfl, hadj_bc.symm⟩,
              ⟨c, rfl, u.1, hu_B3, hcu⟩, ⟨a, ha_B3, x, rfl, hadj_xa.symm⟩,
              ⟨a, ha_B3, b, rfl, hadj_ba.symm⟩, ⟨u.1, hu_B3, c, rfl, hcu.symm⟩]

private lemma ne_of_contractProj_ne {V : Type*} {u v z : V}
    (h : contractProj s(u, v) z ≠ contractProj s(u, v) u) : z ≠ u ∧ z ≠ v :=
  ⟨fun hzu ↦ h (congrArg _ hzu),
   fun hzv ↦ h ((congrArg _ hzv).trans (contractProj_eq_iff.mpr (Or.inr rfl)).symm)⟩

private lemma ncard_pair_le_two {α : Type*} (x y : α) : ({x, y} : Set α).ncard ≤ 2 :=
  (Set.ncard_insert_le x {y}).trans (by rw [Set.ncard_singleton])

private lemma card_compl_singleton {V : Type*} [Fintype V] (v : V) [Fintype ({v}ᶜ : Set V)] :
    Fintype.card ({v}ᶜ : Set V) = Fintype.card V - 1 := by
  classical
  convert Fintype.card_of_subtype (p := (· ∈ ({v}ᶜ : Set V))) (Finset.univ.erase v)
    (fun x ↦ by simp [Finset.mem_erase]) using 1
  rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]

private lemma card_lt_of_ssubset {V : Type*} [Fintype V] {U : Set V} [Fintype U]
    (hU : U ≠ Set.univ) : Fintype.card U < Fintype.card V := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
    ← Set.ncard_univ]
  exact Set.ncard_lt_ncard
    ⟨Set.subset_univ U, fun h ↦ hU (Set.eq_univ_iff_forall.mpr fun x ↦ h (Set.mem_univ x))⟩
    Set.finite_univ

private lemma four_le_card_induce_of_three_le_degree {V : Type*} {G : SimpleGraph V}
    {U : Set V} [Fintype U] [DecidableRel (G.induce U).Adj] (u : U)
    (h3 : 3 ≤ (G.induce U).degree u) : 4 ≤ Fintype.card U := by
  classical
  have hle := Finset.card_le_card (Finset.subset_univ (insert u ((G.induce U).neighborFinset u)))
  rw [Finset.card_insert_of_notMem (by simp), Finset.card_univ] at hle
  change 3 ≤ ((G.induce U).neighborFinset u).card at h3; omega

private lemma le_degree_induce_of_neighborSet_subset {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {U : Set V} [Fintype U] [DecidableRel (G.induce U).Adj]
    (u : U) (hsub : G.neighborSet u.1 ⊆ U) :
    G.degree u.1 ≤ (G.induce U).degree u := by
  rw [degree_eq_ncard_neighborSet, degree_eq_ncard_neighborSet,
    ← Subtype.coe_injective.injOn.ncard_image]
  exact Set.ncard_le_ncard (fun y hy ↦ ⟨⟨y, hsub hy⟩, hy, rfl⟩) (Set.toFinite _)

private lemma card_edgeFinset_induce_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Set V) [Fintype S] [DecidableRel (G.induce S).Adj] :
    (G.induce S).edgeFinset.card ≤ G.edgeFinset.card := by
  rw [← Set.ncard_coe_finset, coe_edgeFinset, ← Set.ncard_coe_finset, coe_edgeFinset]
  have hinj : Set.InjOn (Sym2.map (Subtype.val : S → V)) (G.induce S).edgeSet :=
    (Sym2.map.injective Subtype.coe_injective).injOn
  rw [← hinj.ncard_image]
  exact Set.ncard_le_ncard (by rintro _ ⟨e, he, rfl⟩; induction e with | h u v => exact he)
    (Set.toFinite _)

private lemma card_edgeFinset_contractEdge_lt {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v)
    [Fintype (Quotient (edgeSetoid s(u, v)))]
    [DecidableRel (G.contractEdge s(u, v)).Adj] :
    (G.contractEdge s(u, v)).edgeFinset.card < G.edgeFinset.card := by
  have h := huv.ncard_edgeSet_contractEdge_add_one_le
  rw [← coe_edgeFinset, Set.ncard_coe_finset, ← coe_edgeFinset, Set.ncard_coe_finset] at h
  omega

private lemma isMinor_completeGraph_fin4_of_four_le_card_of_adj_two_le_degree :
    ∀ (m : ℕ) {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V + G.edgeFinset.card ≤ m →
      4 ≤ Fintype.card V →
      (∃ a₀ b₀ : V, G.Adj a₀ b₀ ∧ 2 ≤ G.degree a₀ ∧ 2 ≤ G.degree b₀ ∧
        ∀ u : V, u ≠ a₀ → u ≠ b₀ → 3 ≤ G.degree u) →
      IsMinor (completeGraph (Fin 4)) G := by
  intro m
  induction m with
  | zero => intro V _ G _ hm hcard _; omega
  | succ m ih =>
    intro V _ G _ hm hcard ⟨a₀, b₀, hadj₀, hdeg_a₀, hdeg_b₀, hdeg_other⟩
    classical
    by_cases hcard4 : Fintype.card V = 4
    · let e : Fin 4 ≃ V := (Fintype.equivFinOfCardEq hcard4).symm
      have hadj_of_not_pair : ∀ u v : V, u ≠ v → u ≠ a₀ → u ≠ b₀ → G.Adj u v := by
        intro u v huv' hua hub
        have hsub : G.neighborFinset u ⊆ Finset.univ.erase u := fun w hw ↦
          Finset.mem_erase.mpr ⟨((mem_neighborFinset G u w).mp hw).ne.symm, Finset.mem_univ w⟩
        have hcard_eq : (Finset.univ.erase u).card ≤ (G.neighborFinset u).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard4]
          exact hdeg_other u hua hub
        exact (mem_neighborFinset G u v).mp (Finset.eq_of_subset_of_card_le hsub hcard_eq ▸
          Finset.mem_erase.mpr ⟨huv'.symm, Finset.mem_univ v⟩)
      refine IsMinor.of_injective_of_adj e.injective fun i j hij ↦ ?_
      have huv : e i ≠ e j := e.injective.ne hij
      by_cases hi_a : e i = a₀
      · exact if hj_b : e j = b₀ then hi_a ▸ hj_b ▸ hadj₀
        else (hadj_of_not_pair (e j) (e i) huv.symm (fun h ↦ huv (hi_a.trans h.symm)) hj_b).symm
      · by_cases hi_b : e i = b₀
        · exact if hj_a : e j = a₀ then hi_b ▸ hj_a ▸ hadj₀.symm
          else (hadj_of_not_pair (e j) (e i) huv.symm hj_a (fun h ↦ huv (hi_b.trans h.symm))).symm
        · exact hadj_of_not_pair (e i) (e j) huv hi_a hi_b
    · have hcard5 : 5 ≤ Fintype.card V := by omega
      have hne_V : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      by_cases hpre : G.Preconnected
      · by_cases hcut : ∃ v : V, G.IsCutVertex v
        · have hex_comp : ∃ n : ℕ, ∃ (v : V) (a : ({v}ᶜ : Set V)),
              G.IsCutVertex v ∧ Disjoint ({a₀, b₀} : Set V) (reachCompCompl G {v} a.2) ∧
              (reachCompCompl G {v} a.2).ncard = n := by
            obtain ⟨v, hv⟩ := hcut
            have hnot_pre : ¬ (G.induce ({v}ᶜ : Set V)).Preconnected :=
              (⟨hpre⟩ : G.Connected).isCutVertex_iff_not_preconnected.mp hv
            have hex_xy : ∃ x y : ({v}ᶜ : Set V), ¬ (G.induce ({v}ᶜ : Set V)).Reachable x y := by
              by_contra hall; push Not at hall; exact hnot_pre hall
            obtain ⟨x, y, hxy⟩ := hex_xy
            let C₁ := reachCompCompl G {v} x.2; let C₂ := reachCompCompl G {v} y.2
            have hC_disj : Disjoint C₁ C₂ :=
              Set.disjoint_left.mpr fun z ⟨_, hxz⟩ ⟨_, hyz⟩ ↦ hxy (hxz.trans hyz.symm)
            by_cases ha₁ : a₀ ∈ C₁
            · refine ⟨C₂.ncard, v, y, hv, Set.disjoint_left.mpr ?_, rfl⟩
              rintro z (rfl | rfl) hz₂
              · exact Set.disjoint_left.mp hC_disj ha₁ hz₂
              · exact Set.disjoint_left.mp hC_disj (adj_mem_reachCompCompl x.2 ha₁ hz₂.1 hadj₀) hz₂
            · by_cases hb₁ : b₀ ∈ C₁
              · refine ⟨C₂.ncard, v, y, hv, Set.disjoint_left.mpr ?_, rfl⟩
                rintro z (rfl | rfl) hz₂
                · exact Set.disjoint_left.mp hC_disj
                    (adj_mem_reachCompCompl x.2 hb₁ hz₂.1 hadj₀.symm) hz₂
                · exact Set.disjoint_left.mp hC_disj hb₁ hz₂
              · refine ⟨C₁.ncard, v, x, hv, Set.disjoint_left.mpr ?_, rfl⟩
                rintro z (rfl | rfl) hz₁ <;> [exact ha₁ hz₁; exact hb₁ hz₁]
          let n₀ := Nat.find hex_comp
          obtain ⟨v, a, hv_cut, hdisj_ab, hC_ncard⟩ := Nat.find_spec hex_comp
          let C := reachCompCompl G {v} a.2
          let U : Set V := insert v C
          let H : SimpleGraph U := G.induce U
          have ha_mem : a.1 ∈ C := self_mem_reachCompCompl G {v} a.2
          have hv_not_C : v ∉ C := fun h ↦ h.1 rfl
          have hC_nb : ∀ x ∈ C, ∀ y : V, G.Adj x y → y ∈ U := fun x hx y hxy ↦
            if hyv : y = v then Or.inl hyv else Or.inr (adj_mem_reachCompCompl a.2 hx hyv hxy)
          have hdeg_C : ∀ (x : V) (hx : x ∈ C), 3 ≤ H.degree ⟨x, Or.inr hx⟩ := fun x hx ↦
            (hdeg_other x (fun h ↦ Set.disjoint_left.mp hdisj_ab (Or.inl h) hx)
              (fun h ↦ Set.disjoint_left.mp hdisj_ab (Or.inr h) hx)).trans
              (le_degree_induce_of_neighborSet_subset ⟨x, Or.inr hx⟩ (hC_nb x hx))
          have hU_lt : Fintype.card U < Fintype.card V := by
            refine card_lt_of_ssubset fun huniv ↦ ?_
            have heq : C = ({v}ᶜ : Set V) := Set.ext fun z ↦
              ⟨fun hz ↦ hz.1, fun hzv ↦ (Set.eq_univ_iff_forall.mp huniv z).elim
                (fun h ↦ False.elim (hzv h)) id⟩
            exact ((⟨hpre⟩ : G.Connected).isCutVertex_iff_not_preconnected.mp hv_cut)
              (heq ▸ (connected_induce_reachCompCompl G {v} a.2).preconnected)
          have hU_ge4 : 4 ≤ Fintype.card U :=
            four_le_card_induce_of_three_le_degree ⟨a.1, Or.inr ha_mem⟩ (hdeg_C a.1 ha_mem)
          have hv_deg2 : 2 ≤ H.degree ⟨v, Or.inl rfl⟩ := by
            by_contra hv_lt2
            have hv_ne0 : H.degree ⟨v, Or.inl rfl⟩ ≠ 0 := by
              intro h0
              have hno_v : ∀ x ∈ C, ¬ G.Adj v x := fun x hx hvx ↦ by
                have hmem : (⟨x, Or.inr hx⟩ : U) ∈ H.neighborFinset ⟨v, Or.inl rfl⟩ :=
                  (mem_neighborFinset _ _ _).mpr hvx
                rw [degree, Finset.card_eq_zero] at h0
                rw [h0] at hmem; exact Finset.notMem_empty _ hmem
              have hU_compl : (Uᶜ : Set V).Nonempty := by
                by_contra hmt
                rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hmt
                have : Fintype.card U = Fintype.card V := by
                  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
                    hmt, Set.ncard_univ]
                omega
              obtain ⟨z, hzU⟩ := hU_compl; obtain ⟨p⟩ := hpre a.1 z
              have hstay : ∀ {u w : V} (q : G.Walk u w), u ∈ C → w ∈ C := by
                intro u w q hu; induction q with
                | nil => exact hu
                | @cons x y _ hxy _ ih =>
                  exact ih ((hC_nb x hu y hxy).elim (fun h ↦ absurd (h ▸ hxy.symm) (hno_v x hu)) id)
              exact hzU (Or.inr (hstay p ha_mem))
            obtain ⟨w, hw_uniq⟩ := Finset.card_eq_one.mp (by omega : H.degree ⟨v, Or.inl rfl⟩ = 1)
            have hw_adj : G.Adj v w.1 :=
              (mem_neighborFinset H ⟨v, Or.inl rfl⟩ w).mp (hw_uniq ▸ Finset.mem_singleton_self w)
            have hwC : w.1 ∈ C := w.2.elim (fun h ↦ absurd (h ▸ hw_adj) (G.loopless.irrefl v)) id
            have hC_diff_ne : (C \ {w.1}).Nonempty := by
              by_contra hmt; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hmt
              have hU_sub : U ⊆ {v, w.1} := fun z hz ↦ hz.elim Or.inl fun hzC ↦ Or.inr (hmt hzC)
              have hU_le2 : Fintype.card U ≤ 2 := by
                rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
                exact (Set.ncard_le_ncard hU_sub (Set.toFinite _)).trans (ncard_pair_le_two _ _)
              omega
            have hC_diff_bd : ∀ x ∈ C \ {w.1}, ∀ y : V, G.Adj x y → y ∈ insert w.1 (C \ {w.1}) := by
              intro x ⟨hxC, hxw⟩ y hxy
              rcases hC_nb x hxC y hxy with hyv | hyC
              · have hmem : (⟨x, Or.inr hxC⟩ : U) ∈ H.neighborFinset ⟨v, Or.inl rfl⟩ :=
                  (mem_neighborFinset _ _ _).mpr (hyv ▸ hxy.symm)
                rw [hw_uniq, Finset.mem_singleton] at hmem
                exact False.elim (hxw (congrArg Subtype.val hmem))
              · exact if hyw : y = w.1 then Or.inl hyw else Or.inr ⟨hyC, hyw⟩
            have hw_cut : G.IsCutVertex w.1 :=
              isCutVertex_of_boundary ⟨hpre⟩ (by simp) hC_diff_ne
                ⟨v, by rintro (hvw | ⟨hvC, _⟩) <;>
                  [exact G.loopless.irrefl v (hvw ▸ hw_adj); exact hv_not_C hvC]⟩
                hC_diff_bd
            obtain ⟨z, hz_diff⟩ := hC_diff_ne
            let C' := reachCompCompl G {w.1} hz_diff.2
            have hC'_sub : C' ⊆ C \ {w.1} := by
              intro u ⟨_, hru⟩; obtain ⟨q⟩ := hru
              have hstay : ∀ {p₁ p₂ : ({w.1}ᶜ : Set V)}
                  (r : (G.induce ({w.1}ᶜ : Set V)).Walk p₁ p₂),
                  p₁.1 ∈ C \ {w.1} → p₂.1 ∈ C \ {w.1} := by
                intro p₁ p₂ r hp₁; induction r with
                | nil => exact hp₁
                | @cons x y _ hxy _ ih =>
                  exact ih ((hC_diff_bd x.1 hp₁ y.1 hxy).elim (fun h ↦ absurd h y.2) id)
              exact hstay q hz_diff
            have hC'_lt : C'.ncard < n₀ := by
              dsimp only [n₀]; rw [← hC_ncard]
              exact Set.ncard_lt_ncard
                ⟨hC'_sub.trans Set.sdiff_subset, fun hsub ↦ (hC'_sub (hsub hwC)).2 rfl⟩
                (Set.toFinite _)
            exact Nat.find_min hex_comp hC'_lt ⟨w.1, ⟨z, hz_diff.2⟩, hw_cut,
              hdisj_ab.mono_right (hC'_sub.trans Set.sdiff_subset), rfl⟩
          obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < H.degree ⟨v, Or.inl rfl⟩)
          have hvw : H.Adj ⟨v, Or.inl rfl⟩ w := (mem_neighborFinset _ _ _).mp hw
          have hwC : w.1 ∈ C := w.2.elim (fun h ↦ absurd (Subtype.ext h) hvw.ne.symm) id
          have hH_le : Fintype.card U + H.edgeFinset.card ≤ m := by
            have he := card_edgeFinset_induce_le G U; dsimp only [H]; omega
          have hw_deg3 : 3 ≤ H.degree w := hdeg_C w.1 hwC
          refine (ih H hH_le hU_ge4 ⟨⟨v, Or.inl rfl⟩, w, hvw, hv_deg2,
            by omega, fun u huv huw ↦ ?_⟩).trans (isMinor_induce G U)
          exact u.2.elim (fun huv' ↦ False.elim (huv (Subtype.ext huv'))) (hdeg_C u.1)
        · -- `G` is biconnected and `5 ≤ Fintype.card V`
          have hbiconn : G.IsBiconnected := ⟨⟨hpre⟩, fun v hv ↦ hcut ⟨v, hv⟩⟩
          by_cases hex_heavy : ∃ u v : V, G.Adj u v ∧ 4 ≤ G.degree u ∧ 4 ≤ G.degree v
          · obtain ⟨u, v, huv, hdu, hdv⟩ := hex_heavy
            let G' := G.deleteEdges {s(u, v)}
            have hG'_edges : G'.edgeFinset.card < G.edgeFinset.card := by
              have heq : G'.edgeFinset = G.edgeFinset.erase s(u, v) := by ext e; simp [G', and_comm]
              rw [heq]; exact Finset.card_erase_lt_of_mem (mem_edgeFinset.mpr huv)
            have hdeg_other' : ∀ z : V, z ≠ u → z ≠ v → G'.degree z = G.degree z := by
              intro z hzu hzv
              rw [degree_eq_ncard_neighborSet, degree_eq_ncard_neighborSet]; congr 1; ext w
              simp only [G', mem_neighborSet, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
              exact ⟨fun h ↦ h.1, fun h ↦
                ⟨h, by rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> [exact hzu h1; exact hzv h1]⟩⟩
            have hdeg_end : ∀ p q : V, G.Adj p q → 4 ≤ G.degree p → s(p, q) = s(u, v) →
                3 ≤ G'.degree p := by
              intro p q hpq hdp hpq_eq
              have hsub : G.neighborSet p \ {q} ⊆ G'.neighborSet p := by
                intro w ⟨hpw, hwq⟩
                simp only [G', mem_neighborSet, deleteEdges_adj, Set.mem_singleton_iff, ← hpq_eq,
                  Sym2.eq_iff]
                exact ⟨hpw, by rintro (⟨_, h2⟩ | ⟨h1, _⟩) <;> [exact hwq h2; exact hpq.ne h1]⟩
              rw [degree_eq_ncard_neighborSet]
              have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
              have hsd := Set.ncard_sdiff_singleton_add_one (show q ∈ G.neighborSet p from hpq)
                (Set.toFinite _)
              rw [← degree_eq_ncard_neighborSet] at hsd; omega
            have hdeg_u' : 3 ≤ G'.degree u := hdeg_end u v huv hdu rfl
            have hdeg_v' : 3 ≤ G'.degree v := hdeg_end v u huv.symm hdv Sym2.eq_swap
            have hex_pair' : ∃ a₁ b₁ : V, G'.Adj a₁ b₁ ∧ 2 ≤ G'.degree a₁ ∧ 2 ≤ G'.degree b₁ ∧
                ∀ z : V, z ≠ a₁ → z ≠ b₁ → 3 ≤ G'.degree z := by
              by_cases hpair_eq : s(u, v) = s(a₀, b₀)
              · have hall3 : ∀ z : V, 3 ≤ G'.degree z := fun z ↦
                  if hzu : z = u then hzu ▸ hdeg_u'
                  else if hzv : z = v then hzv ▸ hdeg_v'
                  else by
                    rw [hdeg_other' z hzu hzv]
                    refine hdeg_other z (fun h ↦ ?_) (fun h ↦ ?_)
                    · rcases Sym2.eq_iff.mp hpair_eq with ⟨h1, _⟩ | ⟨_, h2⟩ <;>
                        first | exact hzu (h.trans h1.symm) | exact hzv (h.trans h2.symm)
                    · rcases Sym2.eq_iff.mp hpair_eq with ⟨_, h2⟩ | ⟨h1, _⟩ <;>
                        first | exact hzv (h.trans h2.symm) | exact hzu (h.trans h1.symm)
                obtain ⟨w, hw⟩ := Finset.card_pos.mp (by have := hall3 u; omega : 0 < G'.degree u)
                exact ⟨u, w, (mem_neighborFinset _ _ _).mp hw, by have := hall3 u; omega,
                  by have := hall3 w; omega, fun z _ _ ↦ hall3 z⟩
              · have hdeg2_case : ∀ z : V, 2 ≤ G.degree z → 2 ≤ G'.degree z := fun z hdz ↦
                  if hzu : z = u then by rw [hzu]; omega
                  else if hzv : z = v then by rw [hzv]; omega
                  else by rw [hdeg_other' z hzu hzv]; exact hdz
                refine ⟨a₀, b₀, (deleteEdges_adj ..).mpr ⟨hadj₀, Ne.symm hpair_eq⟩,
                  hdeg2_case a₀ hdeg_a₀, hdeg2_case b₀ hdeg_b₀, fun z hza hzb ↦ ?_⟩
                exact if hzu : z = u then hzu ▸ hdeg_u'
                  else if hzv : z = v then hzv ▸ hdeg_v'
                  else by rw [hdeg_other' z hzu hzv]; exact hdeg_other z hza hzb
            have hle_m : Fintype.card V + G'.edgeFinset.card ≤ m := by omega
            exact (ih G' hle_m hcard hex_pair').trans (IsMinor.of_le (deleteEdges_le _))
          · by_cases hex_disj : ∃ u v : V, G.Adj u v ∧
                Disjoint (G.neighborSet u) (G.neighborSet v)
            · obtain ⟨u, v, huv, hdisj⟩ := hex_disj
              let G' := G.contractEdge s(u, v)
              let π := contractProj s(u, v)
              have hcard_q := huv.card_quotient_edgeSetoid_add_one
              have hcard' : 4 ≤ Fintype.card (Quotient (edgeSetoid s(u, v))) := by omega
              have hedges' : G'.edgeFinset.card < G.edgeFinset.card :=
                card_edgeFinset_contractEdge_lt G huv
              have hdeg_uv : (G.degree u - 1) + (G.degree v - 1) ≤ G'.degree (π u) :=
                degree_le_contractEdge_disjoint G hdisj
              have hdeg_z : ∀ z : V, z ≠ u → z ≠ v → G.degree z ≤ G'.degree (π z) :=
                fun z hzu hzv ↦ degree_le_contractEdge_of_ne G hzu hzv
                  fun ⟨huz, hvz⟩ ↦ Set.disjoint_left.mp hdisj huz hvz
              have h_one_end : ∀ {p q u' v' : V}, G.Adj u' v' →
                  Disjoint (G.neighborSet u') (G.neighborSet v') →
                  G.Adj p q → 2 ≤ G.degree q →
                  (∀ z : V, z ≠ p → z ≠ q → 3 ≤ G.degree z) →
                  u' = p → v' ≠ q →
                  IsMinor (completeGraph (Fin 4)) (G.contractEdge s(u', v')) := by
                intro p q u' v' huv' hdisj' hpq hq2 hother' hu'p hv'q
                let H' := G.contractEdge s(u', v'); let π' := contractProj s(u', v')
                have hcard_q' := huv'.card_quotient_edgeSetoid_add_one
                have hc' : 4 ≤ Fintype.card (Quotient (edgeSetoid s(u', v'))) := by omega
                have he' : H'.edgeFinset.card < G.edgeFinset.card :=
                  card_edgeFinset_contractEdge_lt G huv'
                have hne : π' u' ≠ π' q := fun heq ↦ by
                  rcases contractProj_eq_iff.mp heq with h | hpair
                  · exact hpq.ne (hu'p.symm.trans h)
                  · rcases Sym2.eq_iff.mp hpair with ⟨_, h2⟩ | ⟨h1, _⟩ <;>
                      first | exact hv'q h2.symm | exact huv'.ne h1
                have hdeg_u'v' : (G.degree u' - 1) + (G.degree v' - 1) ≤ H'.degree (π' u') :=
                  degree_le_contractEdge_disjoint G hdisj'
                have hdeg_z' : ∀ z : V, z ≠ u' → z ≠ v' → G.degree z ≤ H'.degree (π' z) :=
                  fun z hzu' hzv' ↦ degree_le_contractEdge_of_ne G hzu' hzv'
                    fun ⟨h1, h2⟩ ↦ Set.disjoint_left.mp hdisj' h1 h2
                refine ih H' (by omega) hc' ⟨π' u', π' q, ?_, ?_, ?_, fun c hc1 hc2 ↦ ?_⟩
                · exact contractEdge_adj_iff.mpr ⟨hne, p, q, hpq, congrArg π' hu'p.symm, rfl⟩
                · have := hother' v' (fun h ↦ huv'.ne (hu'p.trans h.symm)) hv'q; omega
                · exact hq2.trans (hdeg_z' q (fun h ↦ hpq.ne (h.trans hu'p).symm) hv'q.symm)
                · obtain ⟨z, rfl⟩ := Quotient.exists_rep c
                  obtain ⟨hzu', hzv'⟩ := ne_of_contractProj_ne hc1
                  have hzq : z ≠ q := fun h ↦ hc2 (congrArg π' h)
                  exact (hother' z (fun h ↦ hzu' (h.trans hu'p.symm)) hzq).trans
                    (hdeg_z' z hzu' hzv')
              by_cases hpair_eq : s(u, v) = s(a₀, b₀)
              · have hdeg_merged : 2 ≤ G'.degree (π u) := by
                  rcases Sym2.eq_iff.mp hpair_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
                have hall_other : ∀ c : Quotient (edgeSetoid s(u, v)),
                    c ≠ π u → 3 ≤ G'.degree c := fun c hc ↦ by
                  obtain ⟨z, rfl⟩ := Quotient.exists_rep c
                  obtain ⟨hzu, hzv⟩ := ne_of_contractProj_ne hc
                  have hza : z ≠ a₀ := fun h ↦ by
                    rcases Sym2.eq_iff.mp hpair_eq with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;>
                      first | exact hzu h | exact hzv h
                  have hzb : z ≠ b₀ := fun h ↦ by
                    rcases Sym2.eq_iff.mp hpair_eq with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;>
                      first | exact hzv h | exact hzu h
                  exact (hdeg_other z hza hzb).trans (hdeg_z z hzu hzv)
                obtain ⟨c₂, hc₂⟩ := Finset.card_pos.mp (by omega : 0 < G'.degree (π u))
                have hadj_c₂ : G'.Adj (π u) c₂ := (mem_neighborFinset _ _ _).mp hc₂
                exact (ih G' (by omega) hcard' ⟨π u, c₂, hadj_c₂, hdeg_merged,
                  by have := hall_other c₂ hadj_c₂.ne.symm; omega,
                  fun c hc1 _ ↦ hall_other c hc1⟩).trans huv.isMinor_contractEdge
              · by_cases hua : u = a₀
                · exact (h_one_end huv hdisj hadj₀ hdeg_b₀ hdeg_other hua
                    (fun hvb ↦ hpair_eq (by rw [hua, hvb]))).trans huv.isMinor_contractEdge
                · by_cases hva : v = a₀
                  · exact (h_one_end huv.symm hdisj.symm hadj₀ hdeg_b₀ hdeg_other hva
                      (fun hub ↦ hpair_eq (by rw [hva, hub, Sym2.eq_swap]))).trans
                      huv.symm.isMinor_contractEdge
                  · by_cases hub : u = b₀
                    · exact (h_one_end huv hdisj hadj₀.symm hdeg_a₀
                        (fun z hzb hza ↦ hdeg_other z hza hzb) hub hva).trans
                        huv.isMinor_contractEdge
                    · by_cases hvb : v = b₀
                      · exact (h_one_end huv.symm hdisj.symm hadj₀.symm hdeg_a₀
                          (fun z hzb hza ↦ hdeg_other z hza hzb) hvb hua).trans
                          huv.symm.isMinor_contractEdge
                      · refine (ih G' (by omega) hcard'
                          ⟨π a₀, π b₀, ?_, hdeg_a₀.trans (hdeg_z a₀ (Ne.symm hua) (Ne.symm hva)),
                           hdeg_b₀.trans (hdeg_z b₀ (Ne.symm hub) (Ne.symm hvb)),
                           fun c hc1 hc2 ↦ ?_⟩).trans huv.isMinor_contractEdge
                        · exact contractEdge_adj_iff.mpr
                            ⟨contractProj_ne_of_ne hadj₀.ne (Ne.symm hua) (Ne.symm hva),
                             a₀, b₀, hadj₀, rfl, rfl⟩
                        · obtain ⟨z, rfl⟩ := Quotient.exists_rep c
                          have hza : z ≠ a₀ := fun h ↦ hc1 (congrArg π h)
                          have hzb : z ≠ b₀ := fun h ↦ hc2 (congrArg π h)
                          by_cases hzu : z = u
                          · have := hdeg_other u hua hub; have := hdeg_other v hva hvb
                            change 3 ≤ G'.degree (π z); rw [hzu]; omega
                          · by_cases hzv : z = v
                            · have := hdeg_other u hua hub; have := hdeg_other v hva hvb
                              have h_eq : π z = π u := (congrArg π hzv).trans
                                (contractProj_eq_iff.mpr (Or.inr Sym2.eq_swap))
                              change 3 ≤ G'.degree (π z); rw [h_eq]; omega
                            · exact (hdeg_other z hza hzb).trans (hdeg_z z hzu hzv)
            · -- Every edge lies in a triangle and no two degree-`≥ 4` vertices are adjacent
              push Not at hex_heavy hex_disj
              have htri : ∀ {u v : V}, G.Adj u v → ∃ w : V, G.Adj u w ∧ G.Adj v w := fun huv ↦
                Set.not_disjoint_iff.mp (hex_disj _ _ huv)
              have hdeg2_reduce : ∀ {x y : V}, G.Adj x y → G.degree x = 2 → 2 ≤ G.degree y →
                  (∀ u : V, u ≠ x → u ≠ y → 3 ≤ G.degree u) →
                  IsMinor (completeGraph (Fin 4)) G := by
                intro x y hxy hdx hdy hother
                have hdiff1 : (G.neighborSet x \ {y}).ncard = 1 := by
                  have h := Set.ncard_sdiff_singleton_add_one (show y ∈ G.neighborSet x from hxy)
                    (Set.toFinite _)
                  rw [← degree_eq_ncard_neighborSet, hdx] at h; omega
                obtain ⟨c, hc_eq⟩ := Set.ncard_eq_one.mp hdiff1
                have hc_mem : c ∈ G.neighborSet x \ {y} := hc_eq ▸ Set.mem_singleton c
                have hxc : G.Adj x c := hc_mem.1; have hcy : c ≠ y := hc_mem.2
                have hx_nb : ∀ z : V, G.Adj x z → z = y ∨ z = c := fun z hxz ↦
                  if hzy : z = y then Or.inl hzy
                  else Or.inr (by have hz : z ∈ G.neighborSet x \ {y} := ⟨hxz, hzy⟩
                                  rw [hc_eq] at hz; exact hz)
                obtain ⟨w, hxw, hcw⟩ := htri hxc
                have hyc : G.Adj y c :=
                  (hx_nb w hxw).elim (fun h ↦ (h ▸ hcw).symm)
                    (fun h ↦ absurd (h ▸ hcw) (G.loopless.irrefl c))
                have hy_ge3 : 3 ≤ G.degree y := by
                  by_contra hy_lt3
                  have heq_y : ({x, c} : Set V) = G.neighborSet y :=
                    Set.eq_of_subset_of_ncard_le
                      (by rintro z (rfl | rfl) <;> [exact hxy.symm; exact hyc])
                      (by rw [Set.ncard_pair hxc.ne, ← degree_eq_ncard_neighborSet]; omega)
                      (Set.toFinite _)
                  have hy_nb : ∀ z : V, G.Adj y z → z = x ∨ z = c := fun z hyz ↦ by
                    have hz : z ∈ G.neighborSet y := hyz; rw [← heq_y] at hz; exact hz
                  have hcompl_ne : ((insert c ({x, y} : Set V))ᶜ : Set V).Nonempty := by
                    by_contra hmt; rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hmt
                    have hle3 : Fintype.card V ≤ 3 := by
                      rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ, ← hmt]
                      exact (Set.ncard_insert_le c {x, y}).trans
                        (Nat.add_le_add_right (ncard_pair_le_two x y) 1)
                    omega
                  exact hbiconn.not_isCutVertex c (isCutVertex_of_boundary ⟨hpre⟩
                    (by rintro (rfl | rfl) <;> [exact hxc.ne rfl; exact hcy rfl])
                    ⟨x, Or.inl rfl⟩ hcompl_ne fun z hz u hzu ↦ by
                      rcases hz with rfl | rfl
                      · rcases hx_nb u hzu with rfl | rfl <;>
                          [exact Or.inr (Or.inr rfl); exact Or.inl rfl]
                      · rcases hy_nb u hzu with rfl | rfl <;>
                          [exact Or.inr (Or.inl rfl); exact Or.inl rfl])
                let G' := G.contractEdge s(x, c); let π := contractProj s(x, c)
                have hcard_q := hxc.card_quotient_edgeSetoid_add_one
                have hcard' : 4 ≤ Fintype.card (Quotient (edgeSetoid s(x, c))) := by omega
                have hedges' : G'.edgeFinset.card < G.edgeFinset.card :=
                  card_edgeFinset_contractEdge_lt G hxc
                have hc_ge3 : 3 ≤ G.degree c := hother c hxc.ne.symm hcy
                have hex_d : ∃ d : V, G.Adj c d ∧ d ≠ x ∧ d ≠ y := by
                  have hsub_ne : (G.neighborSet c \ {x, y}).Nonempty := by
                    rw [← Set.ncard_pos (Set.toFinite _)]
                    have hle := Set.le_ncard_sdiff ({x, y} : Set V) (G.neighborSet c)
                    have h2 := ncard_pair_le_two x y
                    rw [← degree_eq_ncard_neighborSet] at hle; omega
                  obtain ⟨d, hcd, hd_not⟩ := hsub_ne
                  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hd_not
                  exact ⟨d, hcd, hd_not.1, hd_not.2⟩
                obtain ⟨d, hcd, hdx_ne, hdy_ne⟩ := hex_d
                have hxd_not : ¬ G.Adj x d := fun hxd ↦
                  (hx_nb d hxd).elim hdy_ne fun h ↦ G.loopless.irrefl d (h ▸ hcd)
                have hdeg_xc : 2 ≤ G'.degree (π x) := by
                  dsimp only [G', π]
                  have h := degree_le_contractEdge_extra G hxc hcd hdx_ne hxd_not; omega
                have hdeg_y' : 2 ≤ G'.degree (π y) := by
                  dsimp only [G', π]
                  have h := degree_sub_one_le_contractEdge G hxy.ne.symm hcy.symm; omega
                refine (ih G' (by omega) hcard'
                  ⟨π x, π y, ?_, hdeg_xc, hdeg_y', fun q hq1 hq2 ↦ ?_⟩).trans
                  hxc.isMinor_contractEdge
                · exact contractEdge_adj_iff.mpr
                    ⟨(contractProj_ne_of_ne hxy.ne.symm hxy.ne.symm hcy.symm).symm,
                     x, y, hxy, rfl, rfl⟩
                · obtain ⟨z, rfl⟩ := Quotient.exists_rep q
                  obtain ⟨hzx, hzc⟩ := ne_of_contractProj_ne hq1
                  have hzy : z ≠ y := fun h ↦ hq2 (congrArg π h)
                  have hxz_not : ¬ G.Adj x z := fun hxz ↦ (hx_nb z hxz).elim hzy hzc
                  dsimp only [G', π]
                  have h := degree_le_contractEdge_of_ne G hzx hzc fun ⟨hxz, _⟩ ↦ hxz_not hxz
                  rw [contractProj_def] at h; have := hother z hzx hzy; omega
              by_cases ha_eq2 : G.degree a₀ = 2
              · exact hdeg2_reduce hadj₀ ha_eq2 hdeg_b₀ hdeg_other
              · by_cases hb_eq2 : G.degree b₀ = 2
                · exact hdeg2_reduce hadj₀.symm hb_eq2 hdeg_a₀
                    fun u hu1 hu2 ↦ hdeg_other u hu2 hu1
                · have hall_ge3 : ∀ v : V, 3 ≤ G.degree v := fun v ↦
                    if hva : v = a₀ then by subst hva; omega
                    else if hvb : v = b₀ then by subst hvb; omega
                    else hdeg_other v hva hvb
                  have hex_deg3 : ∃ x : V, G.degree x = 3 :=
                    if ha3 : G.degree a₀ = 3 then ⟨a₀, ha3⟩
                    else by have := hex_heavy a₀ b₀ hadj₀ (by have := hall_ge3 a₀; omega)
                            exact ⟨b₀, by have := hall_ge3 b₀; omega⟩
                  obtain ⟨x, hdx⟩ := hex_deg3
                  obtain ⟨a', b', c', hab', hac', hbc', hs_val⟩ := Finset.card_eq_three.mp hdx
                  have hadj_xa' : G.Adj x a' := (mem_neighborFinset G x a').mp (by simp [hs_val])
                  have hadj_xb' : G.Adj x b' := (mem_neighborFinset G x b').mp (by simp [hs_val])
                  have hadj_xc' : G.Adj x c' := (mem_neighborFinset G x c').mp (by simp [hs_val])
                  have hx_nb : ∀ z : V, G.Adj x z → z = a' ∨ z = b' ∨ z = c' := fun z hxz ↦ by
                    simpa [hs_val] using (mem_neighborFinset G x z).mpr hxz
                  obtain ⟨w₁, hxw₁, ha'w₁⟩ := htri hadj_xa'
                  obtain ⟨w₂, hxw₂, hb'w₂⟩ := htri hadj_xb'
                  obtain ⟨w₃, hxw₃, hc'w₃⟩ := htri hadj_xc'
                  have hex_ordered : ∃ a b c : V,
                      x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
                      G.Adj x a ∧ G.Adj x b ∧ G.Adj x c ∧ G.Adj a b ∧ G.Adj b c ∧
                      (∀ z : V, G.Adj x z → z = a ∨ z = b ∨ z = c) := by
                    rcases hx_nb w₁ hxw₁ with hw₁a | hw₁b | hw₁c
                    · exact False.elim (G.loopless.irrefl w₁ (hw₁a ▸ ha'w₁))
                    · rcases hx_nb w₃ hxw₃ with hw₃a | hw₃b | hw₃c
                      · exact ⟨b', a', c', hadj_xb'.ne, hadj_xa'.ne, hadj_xc'.ne, hab'.symm,
                          hbc', hac', hadj_xb', hadj_xa', hadj_xc', (hw₁b ▸ ha'w₁).symm,
                          (hw₃a ▸ hc'w₃).symm,
                          fun z hxz ↦ by rcases hx_nb z hxz with h | h | h <;> tauto⟩
                      · exact ⟨a', b', c', hadj_xa'.ne, hadj_xb'.ne, hadj_xc'.ne, hab', hac',
                          hbc', hadj_xa', hadj_xb', hadj_xc', hw₁b ▸ ha'w₁, (hw₃b ▸ hc'w₃).symm,
                          hx_nb⟩
                      · exact False.elim (G.loopless.irrefl w₃ (hw₃c ▸ hc'w₃))
                    · rcases hx_nb w₂ hxw₂ with hw₂a | hw₂b | hw₂c
                      · exact ⟨b', a', c', hadj_xb'.ne, hadj_xa'.ne, hadj_xc'.ne, hab'.symm,
                          hbc', hac', hadj_xb', hadj_xa', hadj_xc', hw₂a ▸ hb'w₂, hw₁c ▸ ha'w₁,
                          fun z hxz ↦ by rcases hx_nb z hxz with h | h | h <;> tauto⟩
                      · exact False.elim (G.loopless.irrefl w₂ (hw₂b ▸ hb'w₂))
                      · exact ⟨a', c', b', hadj_xa'.ne, hadj_xc'.ne, hadj_xb'.ne, hac', hab',
                          hbc'.symm, hadj_xa', hadj_xc', hadj_xb', hw₁c ▸ ha'w₁,
                          (hw₂c ▸ hb'w₂).symm,
                          fun z hxz ↦ by rcases hx_nb z hxz with h | h | h <;> tauto⟩
                  obtain ⟨a, b, c, hxa, hxb, hxc, hab, hac, hbc, hadj_xa, hadj_xb, hadj_xc,
                    hadj_ab, hadj_bc, hx_nb'⟩ := hex_ordered
                  have ha_xb : a ∈ ({x, b}ᶜ : Set V) := by simp [hxa.symm, hab]
                  have hc_xb : c ∈ ({x, b}ᶜ : Set V) := by simp [hxc.symm, hbc.symm]
                  by_cases hreach_ac : (G.induce ({x, b}ᶜ : Set V)).Reachable ⟨a, ha_xb⟩ ⟨c, hc_xb⟩
                  · obtain ⟨p⟩ := hreach_ac
                    exact isMinor_completeGraph_fin4_of_path_avoiding hxb hxc hac hbc
                      hadj_xa hadj_xb hadj_xc hadj_ab.symm hadj_bc p.toPath.property
                  · let A := reachCompCompl G {x, b} ha_xb
                    have haA : a ∈ A := self_mem_reachCompCompl G {x, b} ha_xb
                    have hcA : c ∉ A := fun ⟨_, hrc⟩ ↦ hreach_ac hrc
                    have hxA : x ∉ A := fun ⟨h, _⟩ ↦ h (Or.inl rfl)
                    have hbA : b ∉ A := fun ⟨h, _⟩ ↦ h (Or.inr rfl)
                    have hA_bd : ∀ u ∈ A, ∀ y : V, G.Adj u y → y ∈ A ∪ {x, b} := fun u hu y huy ↦
                      if hyxb : y ∈ ({x, b} : Set V) then Or.inr hyxb
                      else Or.inl (adj_mem_reachCompCompl ha_xb hu hyxb huy)
                    have hA_diff_ne : (A \ {a}).Nonempty := by
                      by_contra hmt; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hmt
                      have ha_sub : G.neighborSet a ⊆ {x, b} := fun y hay ↦
                        (hA_bd a haA y hay).elim
                          (fun hyA ↦ absurd ((hmt hyA : y = a) ▸ hay) (G.loopless.irrefl a)) id
                      have ha_ge := hall_ge3 a; rw [degree_eq_ncard_neighborSet] at ha_ge
                      have := (Set.ncard_le_ncard ha_sub (Set.toFinite _)).trans
                        (ncard_pair_le_two x b)
                      omega
                    have hb_nb_A_diff : ∃ d ∈ A \ {a}, G.Adj b d := by
                      by_contra hno; push Not at hno
                      have hcut_a : G.IsCutVertex a := by
                        refine isCutVertex_of_boundary ⟨hpre⟩ (by simp) hA_diff_ne ⟨c, ?_⟩ ?_
                        · rintro (hca | ⟨hcA', _⟩) <;> [exact hac hca.symm; exact hcA hcA']
                        · intro u ⟨huA, hua⟩ y huy
                          rcases hA_bd u huA y huy with hyA | (rfl | rfl)
                          · exact if hya : y = a then Or.inl hya else Or.inr ⟨hyA, hya⟩
                          · rcases hx_nb' u huy.symm with rfl | rfl | rfl <;>
                              first | exact False.elim (hua rfl)
                                    | exact False.elim (hbA huA)
                                    | exact False.elim (hcA huA)
                          · exact False.elim (hno u ⟨huA, hua⟩ huy.symm)
                      exact hbiconn.not_isCutVertex a hcut_a
                    obtain ⟨d, hd_diff, hbd_adj⟩ := hb_nb_A_diff
                    let U : Set V := insert b A
                    let H : SimpleGraph U := G.induce U
                    have hU_bd : ∀ u ∈ A \ {a}, G.neighborSet u ⊆ U := by
                      intro u ⟨huA, hua⟩ y huy
                      rcases hA_bd u huA y huy with hyA | (rfl | rfl)
                      · exact Or.inr hyA
                      · rcases hx_nb' u huy.symm with rfl | rfl | rfl <;>
                          first | exact False.elim (hua rfl)
                                | exact False.elim (hbA huA)
                                | exact False.elim (hcA huA)
                      · exact Or.inl rfl
                    have hdeg_A_diff : ∀ (u : V) (hu : u ∈ A \ {a}),
                        3 ≤ H.degree ⟨u, Or.inr hu.1⟩ := fun u hu ↦
                      (hall_ge3 u).trans
                        (le_degree_induce_of_neighborSet_subset ⟨u, Or.inr hu.1⟩ (hU_bd u hu))
                    have hU_lt : Fintype.card U < Fintype.card V := card_lt_of_ssubset
                      fun huniv ↦ (Set.eq_univ_iff_forall.mp huniv x).elim hxb hxA
                    have hU_ge4 : 4 ≤ Fintype.card U :=
                      four_le_card_induce_of_three_le_degree ⟨d, Or.inr hd_diff.1⟩
                        (hdeg_A_diff d hd_diff)
                    have hb_deg2 : 2 ≤ H.degree ⟨b, Or.inl rfl⟩ := by
                      have had_ne : (⟨a, Or.inr haA⟩ : U) ≠ ⟨d, Or.inr hd_diff.1⟩ :=
                        fun h ↦ hd_diff.2 (congrArg Subtype.val h).symm
                      have hsub : ({⟨a, Or.inr haA⟩, ⟨d, Or.inr hd_diff.1⟩} : Set U) ⊆
                          H.neighborSet ⟨b, Or.inl rfl⟩ := by
                        rintro z (rfl | rfl) <;> [exact hadj_ab.symm; exact hbd_adj]
                      rw [degree_eq_ncard_neighborSet, ← Set.ncard_pair had_ne]
                      exact Set.ncard_le_ncard hsub (Set.toFinite _)
                    by_cases ha_deg3 : 3 ≤ H.degree ⟨a, Or.inr haA⟩
                    · have hH_le : Fintype.card U + H.edgeFinset.card ≤ m := by
                        have he := card_edgeFinset_induce_le G U; dsimp only [H]; omega
                      refine (ih H hH_le hU_ge4 ⟨⟨b, Or.inl rfl⟩, ⟨a, Or.inr haA⟩, hadj_ab.symm,
                        hb_deg2, by omega, fun u hub hua ↦ ?_⟩).trans (isMinor_induce G U)
                      exact u.2.elim (fun hub' ↦ False.elim (hub (Subtype.ext hub')))
                        fun huA ↦ hdeg_A_diff u.1 ⟨huA, fun h ↦ hua (Subtype.ext h)⟩
                    · have ha_sub : G.neighborSet a ⊆ insert x (Subtype.val ''
                          H.neighborSet ⟨a, Or.inr haA⟩) := fun y hay ↦
                        (hA_bd a haA y hay).elim
                          (fun hyA ↦ Or.inr ⟨⟨y, Or.inr hyA⟩, hay, rfl⟩)
                          fun hyxb ↦ hyxb.elim Or.inl fun hyb ↦
                            Or.inr ⟨⟨b, Or.inl rfl⟩, hyb ▸ hay, hyb.symm⟩
                      have ha_le : G.degree a ≤ H.degree ⟨a, Or.inr haA⟩ + 1 := by
                        rw [degree_eq_ncard_neighborSet, degree_eq_ncard_neighborSet,
                          ← Subtype.coe_injective.injOn.ncard_image]
                        exact (Set.ncard_le_ncard ha_sub (Set.toFinite _)).trans
                          (Set.ncard_insert_le _ _)
                      have ha_eq2 : H.degree ⟨a, Or.inr haA⟩ = 2 := by have := hall_ge3 a; omega
                      have hdiff_Ha :
                          (H.neighborSet ⟨a, Or.inr haA⟩ \ {⟨b, Or.inl rfl⟩}).ncard = 1 := by
                        have h := Set.ncard_sdiff_singleton_add_one
                          (show (⟨b, Or.inl rfl⟩ : U) ∈ H.neighborSet ⟨a, Or.inr haA⟩ from hadj_ab)
                          (Set.toFinite _)
                        rw [← degree_eq_ncard_neighborSet, ha_eq2] at h; omega
                      obtain ⟨e, he_eq⟩ := Set.ncard_eq_one.mp hdiff_Ha
                      have he_mem : e ∈ H.neighborSet ⟨a, Or.inr haA⟩ \ {⟨b, Or.inl rfl⟩} :=
                        he_eq ▸ Set.mem_singleton e
                      have hae_adj : G.Adj a e.1 := he_mem.1
                      have heb_ne : e.1 ≠ b := fun h ↦ he_mem.2 (Subtype.ext h)
                      have heA : e.1 ∈ A := e.2.elim (fun h ↦ absurd h heb_ne) id
                      have hex_ne : e.1 ≠ x := fun h ↦ hxA (h ▸ heA)
                      have hxe_not : ¬ G.Adj x e.1 := fun hxe ↦ by
                        rcases hx_nb' e.1 hxe with h1 | h2 | h3 <;>
                          first | exact hae_adj.ne.symm h1 | exact heb_ne h2 | exact hcA (h3 ▸ heA)
                      let G' := G.contractEdge s(x, a)
                      let π := contractProj s(x, a)
                      have hcard_q := hadj_xa.card_quotient_edgeSetoid_add_one
                      have hcard' : 4 ≤ Fintype.card (Quotient (edgeSetoid s(x, a))) := by omega
                      have hedges' : G'.edgeFinset.card < G.edgeFinset.card :=
                        card_edgeFinset_contractEdge_lt G hadj_xa
                      have hb_ge4 : 4 ≤ G.degree b := by
                        have hsub : ({x, a, c, d} : Set V) ⊆ G.neighborSet b := by
                          rintro z (rfl | rfl | rfl | rfl) <;>
                            [exact hadj_xb.symm; exact hadj_ab.symm; exact hadj_bc; exact hbd_adj]
                        have had_ne : a ≠ d := fun h ↦ hd_diff.2 h.symm
                        have h4 : ({x, a, c, d} : Set V).ncard = 4 := by
                          rw [Set.ncard_insert_of_notMem (by simp [hxa, hxc,
                              show x ≠ d from fun h ↦ hxA (h ▸ hd_diff.1)]) (Set.toFinite _),
                            Set.ncard_insert_of_notMem (by simp [hac, had_ne]) (Set.toFinite _),
                            Set.ncard_pair fun h : c = d ↦ hcA (h ▸ hd_diff.1)]
                        rw [degree_eq_ncard_neighborSet, ← h4]
                        exact Set.ncard_le_ncard hsub (Set.toFinite _)
                      have hdeg_xc : 2 ≤ G'.degree (π x) := by
                        dsimp only [G', π]
                        have h := degree_le_contractEdge_extra G hadj_xa hae_adj hex_ne hxe_not
                        have := hall_ge3 x; omega
                      have hdeg_c' : 2 ≤ G'.degree (π c) := by
                        dsimp only [G', π]
                        have h := degree_sub_one_le_contractEdge G hxc.symm hac.symm
                        have := hall_ge3 c; omega
                      refine (ih G' (by omega) hcard'
                        ⟨π x, π c, ?_, hdeg_xc, hdeg_c', fun q hq1 hq2 ↦ ?_⟩).trans
                        hadj_xa.isMinor_contractEdge
                      · exact contractEdge_adj_iff.mpr
                          ⟨(contractProj_ne_of_ne hxc.symm hxc.symm hac.symm).symm,
                           x, c, hadj_xc, rfl, rfl⟩
                      · obtain ⟨z, rfl⟩ := Quotient.exists_rep q
                        obtain ⟨hzx, hza⟩ := ne_of_contractProj_ne hq1
                        have hzc : z ≠ c := fun h ↦ hq2 (congrArg π h)
                        by_cases hzb : z = b
                        · subst hzb; dsimp only [G', π]
                          have h := degree_sub_one_le_contractEdge G hxb.symm hab.symm
                          rw [contractProj_def] at h; omega
                        · dsimp only [G', π]
                          have h := degree_le_contractEdge_of_ne G hzx hza fun ⟨hxz, _⟩ ↦ by
                            rcases hx_nb' z hxz with rfl | rfl | rfl <;>
                              [exact hza rfl; exact hzb rfl; exact hzc rfl]
                          rw [contractProj_def] at h; have := hall_ge3 z; omega
      · -- `¬ G.Preconnected`: restrict to a connected component
        have hex_xy : ∃ x y : V, ¬ G.Reachable x y := by
          by_contra hall; push Not at hall; exact hpre hall
        obtain ⟨x, y, hxy⟩ := hex_xy
        let C : Set V := {z : V | G.Reachable x z}
        let H : SimpleGraph C := G.induce C
        have hxC : x ∈ C := .refl x
        have hC_nb : ∀ u ∈ C, G.neighborSet u ⊆ C := fun u hu w huw ↦ hu.trans huw.reachable
        have hdeg_C : ∀ u : C, H.degree u = G.degree u.1 := fun u ↦ by
          rw [degree_eq_ncard_neighborSet, degree_eq_ncard_neighborSet]
          have heq : Subtype.val '' H.neighborSet u = G.neighborSet u.1 := Set.ext fun w ↦
            ⟨fun ⟨z, hz, hzw⟩ ↦ hzw ▸ hz, fun hw ↦ ⟨⟨w, hC_nb u.1 u.2 hw⟩, hw, rfl⟩⟩
          rw [← heq, Subtype.coe_injective.injOn.ncard_image]
        have hC_lt : Fintype.card C < Fintype.card V :=
          card_lt_of_ssubset fun huniv ↦ hxy (Set.eq_univ_iff_forall.mp huniv y)
        have hH_le : Fintype.card C + H.edgeFinset.card ≤ m := by
          have he := card_edgeFinset_induce_le G C; dsimp only [H]; omega
        by_cases ha₀C : a₀ ∈ C
        · have hb₀C : b₀ ∈ C := hC_nb a₀ ha₀C hadj₀
          have ha_sub : (G.neighborSet a₀ \ {b₀}).Nonempty := by
            rw [← Set.ncard_pos (Set.toFinite _)]
            have h := Set.le_ncard_sdiff ({b₀} : Set V) (G.neighborSet a₀)
            rw [Set.ncard_singleton, ← degree_eq_ncard_neighborSet] at h; omega
          obtain ⟨c, hca, hcb⟩ := ha_sub
          have hC_ge4 : 4 ≤ Fintype.card C :=
            four_le_card_induce_of_three_le_degree ⟨c, hC_nb a₀ ha₀C hca⟩
              (by rw [hdeg_C]; exact hdeg_other c hca.ne.symm hcb)
          refine (ih H hH_le hC_ge4 ⟨⟨a₀, ha₀C⟩, ⟨b₀, hb₀C⟩, hadj₀,
            by rw [hdeg_C]; exact hdeg_a₀, by rw [hdeg_C]; exact hdeg_b₀,
            fun u hua hub ↦ ?_⟩).trans (isMinor_induce G C)
          rw [hdeg_C]
          exact hdeg_other u.1 (fun h ↦ hua (Subtype.ext h)) (fun h ↦ hub (Subtype.ext h))
        · have hb₀C : b₀ ∉ C := fun hb ↦ ha₀C (hC_nb b₀ hb hadj₀.symm)
          have hall3 : ∀ u : C, 3 ≤ H.degree u := fun u ↦ by
            rw [hdeg_C]; exact hdeg_other u.1 (fun h ↦ ha₀C (h ▸ u.2)) (fun h ↦ hb₀C (h ▸ u.2))
          obtain ⟨w, hw⟩ := Finset.card_pos.mp
            (by have := hall3 ⟨x, hxC⟩; omega : 0 < H.degree ⟨x, hxC⟩)
          exact (ih H hH_le (four_le_card_induce_of_three_le_degree ⟨x, hxC⟩ (hall3 ⟨x, hxC⟩))
            ⟨⟨x, hxC⟩, w, (mem_neighborFinset _ _ _).mp hw, by have := hall3 ⟨x, hxC⟩; omega,
             by have := hall3 w; omega, fun u _ _ ↦ hall3 u⟩).trans (isMinor_induce G C)

end Helpers

/-! ### 3. Dirac's Degree-$3$ $K_4$-Minor Theorem -/

section Dirac

/-- **Dirac's degree-$3$ $K_4$-minor theorem**: every finite simple graph on at least $4$ vertices
whose vertices all have degree at least $3$ contains `completeGraph (Fin 4)` as a minor. -/
theorem isMinor_completeGraph_fin4_of_four_le_card_of_three_le_degree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcard : 4 ≤ Fintype.card V)
    (hdeg : ∀ v : V, 3 ≤ G.degree v) :
    IsMinor (completeGraph (Fin 4)) G := by
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (by have := hdeg v₀; omega : 0 < G.degree v₀)
  exact isMinor_completeGraph_fin4_of_four_le_card_of_adj_two_le_degree
    (Fintype.card V + G.edgeFinset.card) G le_rfl hcard
    ⟨v₀, w₀, (mem_neighborFinset G v₀ w₀).mp hw₀, by have := hdeg v₀; omega,
     by have := hdeg w₀; omega, fun u _ _ ↦ hdeg u⟩

/-- Every finite $K_4$-minor-free simple graph on at least $4$ vertices has a vertex of degree at
most $2$. -/
theorem IsK4MinorFree.exists_degree_le_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsK4MinorFree) (hcard : 4 ≤ Fintype.card V) :
    ∃ v : V, G.degree v ≤ 2 := by
  by_contra hno; push Not at hno
  exact hG (isMinor_completeGraph_fin4_of_four_le_card_of_three_le_degree hcard
    fun v ↦ by have := hno v; omega)

end Dirac

/-! ### 4. Treewidth at Most $2$ -/

section TreewidthTwo

private lemma hasTreewidthLe_two_of_attach_leaf {V : Type*} {G : SimpleGraph V} {w : V}
    {m : ℕ} {T : SimpleGraph (Fin m)} {X : Fin m → Set ({w}ᶜ : Set V)}
    (hTD : (G.induce ({w}ᶜ : Set V)).IsTreeDecompositionOfWidthLe T X 2)
    (t₀ : Fin m) {B : Set V} (hwB : w ∈ B) (hnbB : G.neighborSet w ⊆ B)
    (hB_sub : B \ {w} ⊆ Subtype.val '' X t₀) (hB_fin : B.Finite) (hB_card : B.ncard ≤ 3) :
    G.HasTreewidthLe 2 := by
  classical
  let Y : Fin m ⊕ Fin 1 → Set V := fun | .inl t => Subtype.val '' X t | .inr _ => B
  refine HasTreewidthLe.of_finite (I := Fin m ⊕ Fin 1)
    (T := attachTree T (⊥ : SimpleGraph (Fin 1)) t₀ 0) (X := Y) ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact isTree_attachTree hTD.1.isTree IsTree.of_subsingleton t₀ 0
  · ext z; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact if hzw : z = w then ⟨.inr 0, hzw ▸ hwB⟩
    else let ⟨t, ht⟩ := hTD.1.exists_mem_of_vertex ⟨z, hzw⟩; ⟨.inl t, ⟨z, hzw⟩, ht, rfl⟩
  · intro x y hxy
    by_cases hxw : x = w
    · subst hxw; exact ⟨.inr 0, hwB, hnbB hxy⟩
    · by_cases hyw : y = w
      · subst hyw; exact ⟨.inr 0, hnbB hxy.symm, hwB⟩
      · obtain ⟨t, hx, hy⟩ := hTD.1.exists_bag_of_adj
          (show (G.induce ({w}ᶜ : Set V)).Adj ⟨x, hxw⟩ ⟨y, hyw⟩ from hxy)
        exact ⟨.inl t, ⟨⟨x, hxw⟩, hx, rfl⟩, ⟨⟨y, hyw⟩, hy, rfl⟩⟩
  · intro z; rw [preconnected_induce_attachTree_iff]
    refine ⟨?_, Preconnected.of_subsingleton, fun ⟨t, ⟨⟨y, hyw⟩, _, hyz⟩⟩ ⟨_, hzB⟩ ↦
      ⟨hB_sub ⟨hzB, fun hzw ↦ hyw (hyz.trans hzw)⟩, hzB⟩⟩
    by_cases hzw : z = w
    · subst hzw; have he : (Sum.inl ⁻¹' {j : Fin m ⊕ Fin 1 | z ∈ Y j}) = ∅ := by ext t; simp [Y]
      rw [he]; rintro ⟨_, h⟩; exact False.elim h
    · have hfib : (Sum.inl ⁻¹' {j : Fin m ⊕ Fin 1 | z ∈ Y j}) = {t : Fin m | ⟨z, hzw⟩ ∈ X t} := by
        ext t; dsimp only [Y]; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_image]
        exact ⟨fun ⟨⟨y, _⟩, hy, hyz⟩ ↦ (Subtype.ext hyz : ⟨y, _⟩ = ⟨z, hzw⟩) ▸ hy,
          fun h ↦ ⟨⟨z, hzw⟩, h, rfl⟩⟩
      rw [hfib]; exact hTD.1.preconnected_fiber ⟨z, hzw⟩
  · rintro (t | _)
    · exact ⟨Set.Finite.image Subtype.val (hTD.2 t).1,
        by rw [Subtype.coe_injective.injOn.ncard_image]; exact (hTD.2 t).2⟩
    · exact ⟨hB_fin, hB_card⟩

private lemma hasTreewidthLe_two_of_isK4MinorFree_aux :
    ∀ (n : ℕ) {V : Type u} [Finite V] {G : SimpleGraph V},
      Nat.card V ≤ n → G.IsK4MinorFree → G.HasTreewidthLe 2 := by
  intro n; induction n with
  | zero => intro V _ G hn _; exact G.hasTreewidthLe_natCard_sub_one.mono (by omega)
  | succ n ih =>
    intro V _ G hn hG
    by_cases hle3 : Nat.card V ≤ 3
    · exact G.hasTreewidthLe_natCard_sub_one.mono (by omega)
    · classical
      let _ : Fintype V := Fintype.ofFinite V
      have hcard4 : 4 ≤ Fintype.card V := by rw [← Nat.card_eq_fintype_card]; omega
      obtain ⟨w, hdw⟩ := hG.exists_degree_le_two hcard4
      have hV'_card : Nat.card ({w}ᶜ : Set V) ≤ n := by
        rw [Nat.card_eq_fintype_card, card_compl_singleton]
        have := Nat.card_eq_fintype_card (α := V); omega
      have hw_cases : G.degree w = 0 ∨ G.degree w = 1 ∨ G.degree w = 2 := by omega
      rcases hw_cases with hd0 | hd1 | hd2
      · obtain ⟨m, T, X, hTD⟩ := ih hV'_card (hG.induce ({w}ᶜ : Set V))
        obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp
          (by rw [card_compl_singleton]; omega : 0 < Fintype.card ({w}ᶜ : Set V))
        obtain ⟨t₀, _⟩ := hTD.1.exists_mem_of_vertex x₀
        have hnb_empty : G.neighborSet w = ∅ := by
          rw [← Set.ncard_eq_zero (Set.toFinite _), ← degree_eq_ncard_neighborSet, hd0]
        exact hasTreewidthLe_two_of_attach_leaf hTD t₀ (Set.mem_singleton w)
          (by rw [hnb_empty]; exact Set.empty_subset _) (by simp)
          (Set.finite_singleton w) (by rw [Set.ncard_singleton]; omega)
      · obtain ⟨m, T, X, hTD⟩ := ih hV'_card (hG.induce ({w}ᶜ : Set V))
        obtain ⟨u, hu_eq⟩ := Set.ncard_eq_one.mp
          (by rw [← degree_eq_ncard_neighborSet, hd1] : (G.neighborSet w).ncard = 1)
        have hu_adj : G.Adj w u := by change u ∈ G.neighborSet w; rw [hu_eq]; exact rfl
        obtain ⟨t₀, ht₀⟩ := hTD.1.exists_mem_of_vertex ⟨u, hu_adj.ne.symm⟩
        exact hasTreewidthLe_two_of_attach_leaf hTD t₀ (Set.mem_insert w {u})
          (by rw [hu_eq]; exact Set.singleton_subset_iff.mpr (Or.inr rfl))
          (fun z ⟨hz, hzw⟩ ↦ hz.elim (fun h ↦ False.elim (hzw h))
            fun hzu ↦ ⟨⟨u, hu_adj.ne.symm⟩, ht₀, hzu.symm⟩)
          (Set.toFinite _) ((ncard_pair_le_two w u).trans (by omega))
      · obtain ⟨u, v, huv, huv_eq⟩ := Set.ncard_eq_two.mp
          (by rw [← degree_eq_ncard_neighborSet, hd2] : (G.neighborSet w).ncard = 2)
        have hu_adj : G.Adj w u := by change u ∈ G.neighborSet w; rw [huv_eq]; exact Or.inl rfl
        have hv_adj : G.Adj w v := by change v ∈ G.neighborSet w; rw [huv_eq]; exact Or.inr rfl
        let u' : ({w}ᶜ : Set V) := ⟨u, hu_adj.ne.symm⟩
        let v' : ({w}ᶜ : Set V) := ⟨v, hv_adj.ne.symm⟩
        have hw_nb : ∀ z : ({w}ᶜ : Set V), G.Adj w z.1 → z = u' ∨ z = v' := fun z hwz ↦ by
          have hz : z.1 ∈ G.neighborSet w := hwz; rw [huv_eq] at hz
          exact hz.elim (fun h ↦ Or.inl (Subtype.ext h)) (fun h ↦ Or.inr (Subtype.ext h))
        obtain ⟨m, T, X, hTD'⟩ := ih hV'_card
          (hG.of_isMinor (isMinor_addPairEdge_induce_compl G w u' v' hu_adj hv_adj hw_nb))
        obtain ⟨t₀, hu't₀, hv't₀⟩ := hTD'.1.exists_bag_of_adj
          (addPairEdge_adj_of_ne (fun h ↦ huv (congrArg Subtype.val h)))
        exact hasTreewidthLe_two_of_attach_leaf ⟨hTD'.1.anti (le_addPairEdge _ _ _), hTD'.2⟩
          t₀ (Set.mem_insert w {u, v})
          (by rw [huv_eq]; rintro z (rfl | rfl) <;>
            [exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)])
          (fun z ⟨hz, hzw⟩ ↦ by
            rcases hz with rfl | rfl | rfl
            · exact False.elim (hzw rfl)
            · exact ⟨u', hu't₀, rfl⟩
            · exact ⟨v', hv't₀, rfl⟩)
          (Set.toFinite _)
          ((Set.ncard_insert_le w {u, v}).trans (Nat.add_le_add_right (ncard_pair_le_two u v) 1))

/-- Every finite $K_4$-minor-free simple graph admits a tree decomposition of width at most $2$. -/
theorem IsK4MinorFree.hasTreewidthLe_two {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsK4MinorFree) :
    G.HasTreewidthLe 2 :=
  hasTreewidthLe_two_of_isK4MinorFree_aux (Nat.card V) le_rfl hG

/-- Every finite $K_4$-minor-free simple graph has treewidth at most $2$. -/
theorem IsK4MinorFree.treewidth_le_two {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsK4MinorFree) :
    G.treewidth ≤ 2 :=
  treewidth_le_iff_hasTreewidthLe.mpr hG.hasTreewidthLe_two

end TreewidthTwo

/-! ### 5. Corollaries and Boundary Witnesses -/

section Corollaries

/-- Every finite $K_4$-minor-free simple graph is properly $3$-colorable. -/
theorem IsK4MinorFree.colorable_three {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsK4MinorFree) :
    G.Colorable 3 :=
  (colorable_treewidth_add_one G).mono (Nat.add_le_add_right hG.treewidth_le_two 1)

private def starThreeCopies {V : Type*} (G : SimpleGraph V) (v₀ : V) :
    SimpleGraph (Unit ⊕ (Fin 3 × V)) where
  Adj
    | .inl _, .inl _ => False
    | .inl _, .inr (_, u) => u = v₀
    | .inr (_, u), .inl _ => u = v₀
    | .inr (i, u), .inr (j, w) => i = j ∧ G.Adj u w
  symm := ⟨by rintro (_ | ⟨i, u⟩) (_ | ⟨j, w⟩) h <;> simp_all [adj_comm]⟩
  loopless := ⟨by rintro (_ | ⟨i, u⟩) h <;> simp at h⟩

private lemma exists_two_degree_le_two_aux :
    ∀ (n : ℕ) {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj],
      Fintype.card V ≤ n → 2 ≤ Fintype.card V → G.IsK4MinorFree →
      ∃ u v : V, u ≠ v ∧ G.degree u ≤ 2 ∧ G.degree v ≤ 2 := by
  intro n; induction n with
  | zero => intro V _ G _ _ hcard _; omega
  | succ n ih =>
    intro V _ G _ hn hcard hG; classical
    by_cases hle3 : Fintype.card V ≤ 3
    · obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
      exact ⟨u, v, huv, by have := G.degree_lt_card_verts u; omega,
        by have := G.degree_lt_card_verts v; omega⟩
    · obtain ⟨v₀, hdv₀⟩ := hG.exists_degree_le_two (by omega : 4 ≤ Fintype.card V)
      by_cases hex2 : ∃ u : V, u ≠ v₀ ∧ G.degree u ≤ 2
      · obtain ⟨u, huv₀, hdu⟩ := hex2; exact ⟨v₀, u, huv₀.symm, hdv₀, hdu⟩
      · push Not at hex2
        have hother3 : ∀ u : V, u ≠ v₀ → 3 ≤ G.degree u := fun u hu ↦ by have := hex2 u hu; omega
        have hv₀_cases : G.degree v₀ = 0 ∨ G.degree v₀ = 1 ∨ G.degree v₀ = 2 := by omega
        rcases hv₀_cases with hd0 | hd1 | hd2
        · exfalso
          have hno_v₀ : ∀ x : V, ¬ G.Adj v₀ x := fun x hx ↦ by
            have := (Set.ncard_pos (Set.toFinite (G.neighborSet v₀))).mpr ⟨x, hx⟩
            rw [← degree_eq_ncard_neighborSet, hd0] at this; omega
          have hdeg_compl : ∀ x : ({v₀}ᶜ : Set V), 3 ≤ (G.induce ({v₀}ᶜ : Set V)).degree x :=
            fun x ↦ (hother3 x.1 x.2).trans (le_degree_induce_of_neighborSet_subset x
              fun y hy hyv ↦ hno_v₀ x.1 (hyv ▸ hy.symm))
          have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
          obtain ⟨x, hx⟩ := exists_ne v₀
          exact (hG.induce ({v₀}ᶜ : Set V))
            (isMinor_completeGraph_fin4_of_four_le_card_of_three_le_degree
              (four_le_card_induce_of_three_le_degree ⟨x, hx⟩ (hdeg_compl ⟨x, hx⟩)) hdeg_compl)
        · let G' := G.induce ({v₀}ᶜ : Set V)
          obtain ⟨a, b, hab, hda', hdb'⟩ := ih (by rw [card_compl_singleton]; omega)
            (by rw [card_compl_singleton]; omega) (hG.induce ({v₀}ᶜ : Set V))
          have hadj_v₀ : ∀ x : ({v₀}ᶜ : Set V), G'.degree x ≤ 2 → G.Adj v₀ x.1 := fun x hdx ↦ by
            by_contra hno
            have := (hother3 x.1 x.2).trans
              (le_degree_induce_of_neighborSet_subset x fun y hy hyv ↦ hno (hyv ▸ hy.symm))
            change 3 ≤ G'.degree x at this; omega
          have hpair_le : ({a.1, b.1} : Set V).ncard ≤ (G.neighborSet v₀).ncard :=
            Set.ncard_le_ncard
              (by rintro z (rfl | rfl) <;> [exact hadj_v₀ a hda'; exact hadj_v₀ b hdb'])
              (Set.toFinite _)
          rw [Set.ncard_pair (fun h ↦ hab (Subtype.ext h)),
            ← degree_eq_ncard_neighborSet, hd1] at hpair_le; omega
        · let H := starThreeCopies G v₀
          have hH_card : 4 ≤ Fintype.card (Unit ⊕ (Fin 3 × V)) := by
            simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]
            omega
          have hH_deg : ∀ x : Unit ⊕ (Fin 3 × V), 3 ≤ H.degree x := by
            rintro (_ | ⟨i, u⟩)
            · have hinj : Set.InjOn
                  (fun i : Fin 3 ↦ (.inr (i, v₀) : Unit ⊕ (Fin 3 × V))) Set.univ :=
                fun _ _ _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).1
              rw [degree_eq_ncard_neighborSet]
              calc 3 = (Set.univ : Set (Fin 3)).ncard := by
                    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
                _ ≤ (H.neighborSet (.inl ())).ncard := hinj.ncard_image ▸
                    Set.ncard_le_ncard (by rintro _ ⟨i, _, rfl⟩; rfl) (Set.toFinite _)
            · let f : V → Unit ⊕ (Fin 3 × V) := fun w ↦ .inr (i, w)
              have hinj : Set.InjOn f (G.neighborSet u) :=
                fun _ _ _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2
              rw [degree_eq_ncard_neighborSet]
              by_cases huv₀ : u = v₀
              · subst huv₀
                calc 3 = (insert (.inl ()) (f '' G.neighborSet u)).ncard := by
                      rw [Set.ncard_insert_of_notMem (by rintro ⟨_, _, h⟩; cases h)
                        (Set.toFinite _), hinj.ncard_image, ← degree_eq_ncard_neighborSet]; omega
                  _ ≤ (H.neighborSet (.inr (i, u))).ncard := Set.ncard_le_ncard
                      (by rintro _ (rfl | ⟨w, huw, rfl⟩) <;> [rfl; exact ⟨rfl, huw⟩])
                      (Set.toFinite _)
              · calc 3 ≤ (f '' G.neighborSet u).ncard := by
                      rw [hinj.ncard_image, ← degree_eq_ncard_neighborSet]; exact hother3 u huv₀
                  _ ≤ (H.neighborSet (.inr (i, u))).ncard := Set.ncard_le_ncard
                      (by rintro _ ⟨w, huw, rfl⟩; exact ⟨rfl, huw⟩) (Set.toFinite _)
          obtain ⟨B, hB⟩ := isMinor_iff _ _ |>.mp
            (isMinor_completeGraph_fin4_of_four_le_card_of_three_le_degree hH_card hH_deg)
          obtain ⟨k₀, hk₀_not⟩ : ∃ k₀ : Fin 4,
              ∀ j : Fin 4, j ≠ k₀ → (.inl () : Unit ⊕ (Fin 3 × V)) ∉ B j := by
            by_cases h0 : (.inl () : Unit ⊕ (Fin 3 × V)) ∈ B 0
            · exact ⟨0, fun j hj h ↦ Set.disjoint_left.mp (hB.disjoint hj.symm) h0 h⟩
            · by_cases h1 : (.inl () : Unit ⊕ (Fin 3 × V)) ∈ B 1
              · exact ⟨1, fun j hj h ↦ Set.disjoint_left.mp (hB.disjoint hj.symm) h1 h⟩
              · by_cases h2 : (.inl () : Unit ⊕ (Fin 3 × V)) ∈ B 2
                · exact ⟨2, fun j hj h ↦ Set.disjoint_left.mp (hB.disjoint hj.symm) h2 h⟩
                · exact ⟨3, fun j hj h ↦ by fin_cases j <;> simp_all⟩
          have hfiber_each : ∀ j : Fin 4, j ≠ k₀ →
              ∃ i : Fin 3, ∀ x ∈ B j, ∃ u : V, x = .inr (i, u) := by
            intro j hjk₀; obtain ⟨x₀, hx₀⟩ := hB.nonempty j; rcases x₀ with _ | p₀
            · exact False.elim (hk₀_not j hjk₀ hx₀)
            · refine ⟨p₀.1, fun x hx ↦ ?_⟩
              obtain ⟨q⟩ := (hB.connected j).preconnected ⟨.inr p₀, hx₀⟩ ⟨x, hx⟩
              have hstep : ∀ {a₁ a₂ : B j} (r : (H.induce (B j)).Walk a₁ a₂),
                  (∃ u, a₁.1 = .inr (p₀.1, u)) → ∃ u, a₂.1 = .inr (p₀.1, u) := fun r ha₁ ↦ by
                induction r with
                | nil => exact ha₁
                | @cons b₁ b₂ _ hb12 _ ih =>
                  apply ih; obtain ⟨u₁, hu₁⟩ := ha₁; rcases b₂ with ⟨_ | p₂, hb₂⟩
                  · exact False.elim (hk₀_not j hjk₀ hb₂)
                  · have hadj : H.Adj (.inr (p₀.1, u₁)) (.inr p₂) := by rw [← hu₁]; exact hb12
                    exact ⟨p₂.2, congrArg Sum.inr (Prod.ext hadj.1.symm rfl)⟩
              exact hstep q ⟨p₀.2, rfl⟩
          let j₁ : Fin 4 := if k₀ = 0 then 1 else 0
          have hj₁ : j₁ ≠ k₀ := by fin_cases k₀ <;> decide
          let i₀ : Fin 3 := (hfiber_each j₁ hj₁).choose
          have hfiber_all : ∀ j : Fin 4, j ≠ k₀ → ∀ x ∈ B j, ∃ u : V, x = .inr (i₀, u) := by
            intro j hjk₀ x hx
            by_cases hjj₁ : j = j₁
            · exact (hfiber_each j₁ hj₁).choose_spec x (hjj₁ ▸ hx)
            · obtain ⟨x₁, hx₁, x₂, hx₂, hadj12⟩ := hB.exists_adj
                (show (completeGraph (Fin 4)).Adj j₁ j from Ne.symm hjj₁)
              obtain ⟨u₁, hu₁⟩ := (hfiber_each j₁ hj₁).choose_spec x₁ hx₁
              obtain ⟨u₂, hu₂⟩ := (hfiber_each j hjk₀).choose_spec x₂ hx₂
              rw [hu₁, hu₂] at hadj12
              obtain ⟨u, hu⟩ := (hfiber_each j hjk₀).choose_spec x hx
              exact ⟨u, hu.trans (by rw [← hadj12.1])⟩
          let B' : Fin 4 → Set V := fun k ↦ {u : V | .inr (i₀, u) ∈ B k}
          have hB'_k₀ : (B' k₀).Nonempty := by
            by_contra hmt; rw [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem] at hmt
            have hv₀_in : ∀ j : Fin 4, j ≠ k₀ → .inr (i₀, v₀) ∈ B j := fun j hjk₀ ↦ by
              obtain ⟨x, hxk₀, y, hyj, hxy⟩ := hB.exists_adj
                (show (completeGraph (Fin 4)).Adj k₀ j from hjk₀.symm)
              obtain ⟨w, rfl⟩ := hfiber_all j hjk₀ y hyj
              cases x with
              | inl _ => exact (show w = v₀ from hxy) ▸ hyj
              | inr p => exact False.elim (hmt p.2 (by
                  change Sum.inr (i₀, p.2) ∈ B k₀; rw [← hxy.1]; exact hxk₀))
            obtain ⟨a, b, hak₀, hbk₀, hab⟩ : ∃ a b : Fin 4, a ≠ k₀ ∧ b ≠ k₀ ∧ a ≠ b := by
              fin_cases k₀
              · exact ⟨1, 2, by decide, by decide, by decide⟩
              · exact ⟨0, 2, by decide, by decide, by decide⟩
              · exact ⟨0, 1, by decide, by decide, by decide⟩
              · exact ⟨0, 1, by decide, by decide, by decide⟩
            exact Set.disjoint_left.mp (hB.disjoint hab) (hv₀_in a hak₀) (hv₀_in b hbk₀)
          have hwalk_no_inl : ∀ {k : Fin 4} {a₁ a₂ : B k} (r : (H.induce (B k)).Walk a₁ a₂),
              (∀ z ∈ r.support, z.1 ≠ .inl ()) →
              ∀ {u₁ u₂ : V}, (hu₁ : a₁.1 = .inr (i₀, u₁)) → (hu₂ : a₂.1 = .inr (i₀, u₂)) →
              (G.induce (B' k)).Reachable ⟨u₁, show .inr (i₀, u₁) ∈ B k from hu₁ ▸ a₁.2⟩
                ⟨u₂, show .inr (i₀, u₂) ∈ B k from hu₂ ▸ a₂.2⟩ := fun {k} _ _ r ↦ by
            induction r with
            | nil => intro _ u₁ u₂ h1 h2
                     obtain rfl : u₁ = u₂ := (Prod.mk.inj (Sum.inr.inj (h1.symm.trans h2))).2
                     exact .refl _
            | @cons b₁ b₂ _ hb12 r' ih =>
              intro hr u₁ u₂ h1 h3; rcases b₂ with ⟨_ | p₂, hb₂⟩
              · exact False.elim (hr _ (List.mem_cons_of_mem _ r'.start_mem_support) rfl)
              · have hadj : H.Adj (.inr (i₀, u₁)) (.inr p₂) := by rw [← h1]; exact hb12
                have hb2 : (.inr p₂ : Unit ⊕ (Fin 3 × V)) = .inr (i₀, p₂.2) :=
                  congrArg Sum.inr (Prod.ext hadj.1.symm rfl)
                exact (Adj.reachable (show (G.induce (B' k)).Adj
                  ⟨u₁, show .inr (i₀, u₁) ∈ B k from h1 ▸ b₁.2⟩
                  ⟨p₂.2, show .inr (i₀, p₂.2) ∈ B k from hb2 ▸ hb₂⟩ from hadj.2)).trans
                  (ih (fun z hz ↦ hr z (List.mem_cons_of_mem _ hz)) hb2 h3)
          have hreach_v₀ : (.inl () : Unit ⊕ (Fin 3 × V)) ∈ B k₀ →
              ∀ u (hu : u ∈ B' k₀), ∃ hv₀ : v₀ ∈ B' k₀,
                (G.induce (B' k₀)).Reachable ⟨u, hu⟩ ⟨v₀, hv₀⟩ := fun hinl u hu ↦ by
            obtain ⟨q⟩ := (hB.connected k₀).preconnected ⟨.inr (i₀, u), hu⟩ ⟨.inl (), hinl⟩
            have hstep : ∀ {c₁ c₂ : B k₀} (s : (H.induce (B k₀)).Walk c₁ c₂) {w : V},
                (hw : c₁.1 = .inr (i₀, w)) → c₂.1 = .inl () → ∃ hv₀ : v₀ ∈ B' k₀,
                  (G.induce (B' k₀)).Reachable ⟨w, show .inr (i₀, w) ∈ B k₀ from hw ▸ c₁.2⟩
                    ⟨v₀, hv₀⟩ := fun s ↦ by
              induction s with
              | nil => intro w h1 h2; rw [h1] at h2; cases h2
              | @cons d₁ d₂ _ hd12 s' ih =>
                intro w h1 h3; rcases d₂ with ⟨_ | p₂, hd₂⟩
                · have hadj : H.Adj (.inr (i₀, w)) (.inl ()) := by rw [← h1]; exact hd12
                  obtain rfl : w = v₀ := hadj
                  exact ⟨show .inr (i₀, w) ∈ B k₀ from h1 ▸ d₁.2, .refl _⟩
                · have hadj : H.Adj (.inr (i₀, w)) (.inr p₂) := by rw [← h1]; exact hd12
                  have hp2 : (.inr p₂ : Unit ⊕ (Fin 3 × V)) = .inr (i₀, p₂.2) :=
                    congrArg Sum.inr (Prod.ext hadj.1.symm rfl)
                  obtain ⟨hv₀, hr⟩ := ih hp2 h3
                  exact ⟨hv₀, (Adj.reachable (show (G.induce (B' k₀)).Adj
                    ⟨w, show .inr (i₀, w) ∈ B k₀ from h1 ▸ d₁.2⟩
                    ⟨p₂.2, show .inr (i₀, p₂.2) ∈ B k₀ from hp2 ▸ hd₂⟩ from hadj.2)).trans hr⟩
            exact hstep q rfl rfl
          have hB'_ne : ∀ k : Fin 4, (B' k).Nonempty := fun k ↦
            if hk : k = k₀ then hk ▸ hB'_k₀
            else let ⟨x, hx⟩ := hB.nonempty k; let ⟨u, hu⟩ := hfiber_all k hk x hx
                 ⟨u, show .inr (i₀, u) ∈ B k from hu ▸ hx⟩
          have h_k₀_adj : ∀ {c : Fin 4}, c ≠ k₀ → ∃ u ∈ B' k₀, ∃ w ∈ B' c, G.Adj u w := by
            intro c hck₀
            obtain ⟨x, hxk₀, y, hyc, hxy⟩ := hB.exists_adj
              (show (completeGraph (Fin 4)).Adj k₀ c from hck₀.symm)
            obtain ⟨w, rfl⟩ := hfiber_all c hck₀ y hyc
            cases x with
            | inr p => exact ⟨p.2, by change Sum.inr (i₀, p.2) ∈ B k₀; rw [← hxy.1]; exact hxk₀,
                w, hyc, hxy.2⟩
            | inl _ =>
              obtain rfl : w = v₀ := hxy
              obtain ⟨u₀, hu₀⟩ := hB'_k₀; obtain ⟨hv₀, _⟩ := hreach_v₀ hxk₀ u₀ hu₀
              exact False.elim (Set.disjoint_left.mp (hB.disjoint hck₀.symm) hv₀ hyc)
          exfalso
          refine hG ((isMinor_iff _ _).mpr ⟨B', (isMinorModel_iff _ _ _).mpr ⟨hB'_ne, ?_, ?_, ?_⟩⟩)
          · intro k; obtain ⟨u₀, hu₀⟩ := hB'_ne k
            refine (connected_iff _).mpr ⟨fun ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ ↦ ?_, ⟨⟨u₀, hu₀⟩⟩⟩
            by_cases h_inl_mem : k = k₀ ∧ (.inl () : Unit ⊕ (Fin 3 × V)) ∈ B k₀
            · rcases h_inl_mem with ⟨rfl, hinl⟩
              obtain ⟨hv₀, hr₁⟩ := hreach_v₀ hinl u₁ hu₁; obtain ⟨_, hr₂⟩ := hreach_v₀ hinl u₂ hu₂
              exact hr₁.trans hr₂.symm
            · obtain ⟨q⟩ := (hB.connected k).preconnected ⟨.inr (i₀, u₁), hu₁⟩ ⟨.inr (i₀, u₂), hu₂⟩
              exact hwalk_no_inl q (fun z _ hz ↦ by
                by_cases hk : k = k₀
                · subst hk; exact h_inl_mem ⟨rfl, hz ▸ z.2⟩
                · exact hk₀_not k hk (hz ▸ z.2)) rfl rfl
          · exact fun a b hab ↦ Set.disjoint_left.mpr fun u hua hub ↦
              Set.disjoint_left.mp (hB.disjoint hab) hua hub
          · intro a b hab
            by_cases hak₀ : a = k₀
            · subst hak₀; exact h_k₀_adj hab.symm
            · by_cases hbk₀ : b = k₀
              · subst hbk₀; obtain ⟨w, hw, u, hu, hwu⟩ := h_k₀_adj hab
                exact ⟨u, hu, w, hw, hwu.symm⟩
              · obtain ⟨x, hxa, y, hyb, hxy⟩ := hB.exists_adj hab
                obtain ⟨u, rfl⟩ := hfiber_all a hak₀ x hxa
                obtain ⟨w, rfl⟩ := hfiber_all b hbk₀ y hyb; exact ⟨u, hxa, w, hyb, hxy.2⟩

/-- Every finite $K_4$-minor-free graph on $\ge 2$ vertices has two vertices of degree $\le 2$. -/
theorem IsK4MinorFree.exists_two_degree_le_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsK4MinorFree) (hcard : 2 ≤ Fintype.card V) :
    ∃ u v : V, u ≠ v ∧ G.degree u ≤ 2 ∧ G.degree v ≤ 2 :=
  exists_two_degree_le_two_aux (Fintype.card V) le_rfl hcard hG

/-- The $4$-cycle `cycleGraph 4` is $K_4$-minor-free. -/
theorem isK4MinorFree_cycleGraph_four : (cycleGraph 4).IsK4MinorFree := by
  intro hminor; have htw := hminor.treewidth_le
  rw [treewidth_completeGraph_fin_four, treewidth_cycleGraph_four] at htw; omega

/-- The complete graph `completeGraph (Fin 4)` is not $K_4$-minor-free. -/
theorem not_isK4MinorFree_completeGraph_fin4 : ¬ (completeGraph (Fin 4)).IsK4MinorFree :=
  not_not.mpr (IsMinor.refl _)

end Corollaries

end SimpleGraph
