module

public import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.FacialGlue

/-!
# Planarity of Glued Finite Planar Maps

Proves `SimpleGraph.glueRot_isPlanarMap`: gluing two finite genus-0 planar maps along induced
facial paths of length `m ≥ 1` yields a finite genus-0 planar map.
-/

@[expose] public section

namespace SimpleGraph

section GluePlanar

variable {U₁ U₂ : Type*} {m : ℕ}

private lemma card_dart_eq_two_mul_card_edgeSet {U : Type*} (M : SimpleGraph U) :
    Nat.card M.Dart = 2 * Nat.card M.edgeSet := by
  classical
  let e : M.edgeSet × Bool ≃ M.Dart :=
    { toFun := fun ⟨⟨s, hs⟩, b⟩ ↦
        let p := s.out
        have hp : s(p.1, p.2) = s := Quot.out_eq s
        have hadj : M.Adj p.1 p.2 := by rw [← mem_edgeSet, hp]; exact hs
        if b then ⟨(p.1, p.2), hadj⟩ else ⟨(p.2, p.1), hadj.symm⟩
      invFun := fun d ↦
        let p := d.edge.out
        (⟨d.edge, d.adj⟩, decide (d.fst = p.1))
      left_inv := fun ⟨⟨s, hs⟩, b⟩ ↦ by
        let p := s.out
        have hp : s(p.1, p.2) = s := Quot.out_eq s
        have hadj : M.Adj p.1 p.2 := by rw [← mem_edgeSet, hp]; exact hs
        have hne : p.1 ≠ p.2 := hadj.ne
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          apply Prod.ext
          · apply Subtype.ext; change s(p.2, p.1) = s; rw [Sym2.eq_swap]; exact hp
          · have h1 : s(p.2, p.1).out = s.out := by
              congr 1; rw [Sym2.eq_swap]; exact hp
            change decide (p.2 = s(p.2, p.1).out.1) = false
            rw [h1]; exact decide_eq_false hne.symm
        · simp only [↓reduceIte]
          apply Prod.ext
          · apply Subtype.ext; exact hp
          · have h1 : s(p.1, p.2).out = s.out := by congr 1
            change decide (p.1 = s(p.1, p.2).out.1) = true
            rw [h1]; exact decide_eq_true rfl
      right_inv := fun d ↦ by
        let p := d.edge.out
        have hp : s(p.1, p.2) = d.edge := Quot.out_eq d.edge
        have hpair := Sym2.eq_iff.mp hp
        change (if decide (d.fst = p.1) = true then
          (⟨(p.1, p.2), _⟩ : M.Dart) else (⟨(p.2, p.1), _⟩ : M.Dart)) = d
        by_cases h1 : d.fst = p.1
        · simp only [h1, decide_true, ↓reduceIte]
          have h2 : d.snd = p.2 := by
            rcases hpair with ⟨_, h⟩ | ⟨h3, _⟩
            · exact h.symm
            · exact (d.adj.ne (h1.trans h3)).elim
          exact Dart.ext _ _ (Prod.ext h1.symm h2.symm)
        · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
          rcases hpair with ⟨h3, _⟩ | ⟨h3, h4⟩
          · exact (h1 h3.symm).elim
          · exact Dart.ext _ _ (Prod.ext h4 h3) }
  have h := Nat.card_congr e.symm
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, mul_comm] at h
  exact h

/-- Gluing two finite genus-0 planar maps along induced facial paths of length `m ≥ 1` yields a
finite genus-0 planar map. -/
theorem glueRot_isPlanarMap [Finite U₁] [Finite U₂]
    {M₁ : SimpleGraph U₁} {M₂ : SimpleGraph U₂}
    {R₁ : M₁.RotationScheme} {R₂ : M₂.RotationScheme}
    (hP₁ : R₁.IsPlanarMap) (hP₂ : R₂.IsPlanarMap)
    {p₁ : Fin (m + 1) → U₁} {p₂ : Fin (m + 1) → U₂} (hm : 1 ≤ m)
    (hp₁_inj : Function.Injective p₁) (hp₂_inj : Function.Injective p₂)
    (hp₁_adj : ∀ i j : Fin (m + 1), M₁.Adj (p₁ i) (p₁ j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
    (hp₂_adj : ∀ i j : Fin (m + 1), M₂.Adj (p₂ i) (p₂ j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
    (hface₁ : ∀ (i : Fin m) (hi : i.1 + 1 < m),
      R₁.facePerm (gluePathDart₁ hp₁_adj i) = gluePathDart₁ hp₁_adj ⟨i.1 + 1, hi⟩)
    (hface₂ : ∀ (i : Fin m) (hi : i.1 + 1 < m),
      R₂.facePerm (gluePathDart₂ hp₂_adj ⟨i.1 + 1, hi⟩) = gluePathDart₂ hp₂_adj i) :
    (glueRot R₁ R₂ hm hp₁_inj hp₂_inj hp₁_adj hp₂_adj hface₁ hface₂).IsPlanarMap := by
  classical
  let Mg := glueGraph M₁ M₂ p₁ p₂
  let Rg := glueRot R₁ R₂ hm hp₁_inj hp₂_inj hp₁_adj hp₂_adj hface₁ hface₂
  have _ : Finite {u : U₂ // u ∉ Set.range p₂} := Subtype.finite
  have _ : Finite (GlueV U₁ p₂) := inferInstance
  have _ : Finite M₁.Dart :=
    Finite.of_injective (fun d : M₁.Dart ↦ d.toProd) (fun _ _ h ↦ Dart.ext _ _ h)
  have _ : Finite M₂.Dart :=
    Finite.of_injective (fun d : M₂.Dart ↦ d.toProd) (fun _ _ h ↦ Dart.ext _ _ h)
  have _ : Finite (GlueExtDart₁ hp₁_adj) := Subtype.finite
  have _ : Finite (GlueExtDart₂ hp₂_adj) := Subtype.finite
  -- 1. Vertex count: `|V_g| + (m + 1) = |U₁| + |U₂|`.
  have hV : Nat.card (GlueV U₁ p₂) + (m + 1) = Nat.card U₁ + Nat.card U₂ := by
    have hU₂ : Nat.card U₂ = (m + 1) + Nat.card {u : U₂ // u ∉ Set.range p₂} := by
      let e₂ : Fin (m + 1) ⊕ {u : U₂ // u ∉ Set.range p₂} ≃ U₂ :=
        { toFun := Sum.elim p₂ Subtype.val
          invFun := fun u ↦ if h : ∃ i, p₂ i = u then .inl h.choose else .inr ⟨u, h⟩
          left_inv := by
            rintro (i | ⟨u, hu⟩)
            · have hex : ∃ j, p₂ j = p₂ i := ⟨i, rfl⟩
              simp only [Sum.elim_inl, hex, ↓reduceDIte]
              exact congrArg Sum.inl (hp₂_inj hex.choose_spec)
            · have hnot : ¬ ∃ j, p₂ j = u := hu
              simp [hnot]
          right_inv := fun u ↦ by
            by_cases h : ∃ i, p₂ i = u
            · simp only [h, ↓reduceDIte, Sum.elim_inl]; exact h.choose_spec
            · simp [h] }
      rw [← Nat.card_congr e₂, Nat.card_sum, Nat.card_eq_fintype_card (α := Fin (m + 1)),
        Fintype.card_fin]
    rw [Nat.card_sum, hU₂]; omega
  -- 2. Edge count: `|E_g| + m = |E₁| + |E₂|` via `|Dart| = 2 * |edgeSet|`.
  have hE : Nat.card Mg.edgeSet + m = Nat.card M₁.edgeSet + Nat.card M₂.edgeSet := by
    have hD₁ : Nat.card M₁.Dart = m + Nat.card (GlueExtDart₁ hp₁_adj) := by
      have hinj : Function.Injective (gluePathDart₁ hp₁_adj) := fun i j h ↦
        Fin.castSucc_injective m (hp₁_inj (congrArg (fun z ↦ z.fst) h))
      let e₁ : Fin m ⊕ GlueExtDart₁ hp₁_adj ≃ M₁.Dart :=
        { toFun := Sum.elim (gluePathDart₁ hp₁_adj) Subtype.val
          invFun := fun d ↦
            if h : ∃ i, gluePathDart₁ hp₁_adj i = d then .inl h.choose
            else .inr ⟨d, fun i hi ↦ h ⟨i, hi.symm⟩⟩
          left_inv := by
            rintro (i | ⟨d, hd⟩)
            · have hex : ∃ j, gluePathDart₁ hp₁_adj j = gluePathDart₁ hp₁_adj i := ⟨i, rfl⟩
              simp only [Sum.elim_inl, hex, ↓reduceDIte]
              exact congrArg Sum.inl (hinj hex.choose_spec)
            · have hnot : ¬ ∃ j, gluePathDart₁ hp₁_adj j = d := fun ⟨j, hj⟩ ↦ hd j hj.symm
              simp [hnot]
          right_inv := fun d ↦ by
            by_cases h : ∃ i, gluePathDart₁ hp₁_adj i = d
            · simp only [h, ↓reduceDIte, Sum.elim_inl]; exact h.choose_spec
            · simp [h] }
      rw [← Nat.card_congr e₁, Nat.card_sum,
        Nat.card_eq_fintype_card (α := Fin m), Fintype.card_fin]
    have hD₂ : Nat.card M₂.Dart = m + Nat.card (GlueExtDart₂ hp₂_adj) := by
      have hinj : Function.Injective (gluePathDart₂ hp₂_adj) := fun i j h ↦
        Fin.castSucc_injective m (hp₂_inj (congrArg (fun z ↦ z.snd) h))
      let e₂ : Fin m ⊕ GlueExtDart₂ hp₂_adj ≃ M₂.Dart :=
        { toFun := Sum.elim (gluePathDart₂ hp₂_adj) Subtype.val
          invFun := fun d ↦
            if h : ∃ i, gluePathDart₂ hp₂_adj i = d then .inl h.choose
            else .inr ⟨d, fun i hi ↦ h ⟨i, hi.symm⟩⟩
          left_inv := by
            rintro (i | ⟨d, hd⟩)
            · have hex : ∃ j, gluePathDart₂ hp₂_adj j = gluePathDart₂ hp₂_adj i := ⟨i, rfl⟩
              simp only [Sum.elim_inl, hex, ↓reduceDIte]
              exact congrArg Sum.inl (hinj hex.choose_spec)
            · have hnot : ¬ ∃ j, gluePathDart₂ hp₂_adj j = d := fun ⟨j, hj⟩ ↦ hd j hj.symm
              simp [hnot]
          right_inv := fun d ↦ by
            by_cases h : ∃ i, gluePathDart₂ hp₂_adj i = d
            · simp only [h, ↓reduceDIte, Sum.elim_inl]; exact h.choose_spec
            · simp [h] }
      rw [← Nat.card_congr e₂, Nat.card_sum,
        Nat.card_eq_fintype_card (α := Fin m), Fintype.card_fin]
    have hDg : Nat.card Mg.Dart =
        Nat.card (GlueExtDart₁ hp₁_adj) + Nat.card (GlueExtDart₂ hp₂_adj) := by
      rw [← Nat.card_congr (glueDartEquiv hp₁_inj hp₂_inj hp₁_adj hp₂_adj), Nat.card_sum]
    have c1 := card_dart_eq_two_mul_card_edgeSet M₁
    have c2 := card_dart_eq_two_mul_card_edgeSet M₂
    have cg := card_dart_eq_two_mul_card_edgeSet Mg
    omega
  -- 3. Isolated vertex count: `isoCount Mg = isoCount M₁ + isoCount M₂`.
  have hpath_niso₁ : ∀ i : Fin (m + 1), ∃ v : U₁, M₁.Adj (p₁ i) v := fun i ↦ by
    rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
    · exact ⟨p₁ ⟨1, by omega⟩, (hp₁_adj _ _).mpr (Or.inl (by simp [hi0]))⟩
    · exact ⟨p₁ ⟨i.1 - 1, by omega⟩, (hp₁_adj _ _).mpr (Or.inr (by simp; omega))⟩
  have hpath_niso₂ : ∀ i : Fin (m + 1), ∃ v : U₂, M₂.Adj (p₂ i) v := fun i ↦ by
    rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
    · exact ⟨p₂ ⟨1, by omega⟩, (hp₂_adj _ _).mpr (Or.inl (by simp [hi0]))⟩
    · exact ⟨p₂ ⟨i.1 - 1, by omega⟩, (hp₂_adj _ _).mpr (Or.inr (by simp; omega))⟩
  have hI : isoCount Mg = isoCount M₁ + isoCount M₂ := by
    change Nat.card {v : GlueV U₁ p₂ // ∀ w, ¬ Mg.Adj v w} =
      Nat.card {v : U₁ // ∀ w, ¬ M₁.Adj v w} + Nat.card {v : U₂ // ∀ w, ¬ M₂.Adj v w}
    rw [← Nat.card_sum]
    refine Nat.card_congr
      { toFun := fun ⟨x, hx⟩ ↦
          match x, hx with
          | .inl a, ha => .inl ⟨a, fun b h ↦ ha (.inl b) h⟩
          | .inr a, ha => .inr ⟨a.1, fun b h ↦ by
              have := ha (glueInr p₁ p₂ b)
              rw [← glueInr_of_notMem p₁ p₂ a.2] at this
              exact this ((glueGraph_adj_glueInr_iff hp₁_inj hp₂_inj hp₁_adj hp₂_adj a.1 b).mpr h)⟩
        invFun := Sum.elim
          (fun ⟨a, ha⟩ ↦ ⟨.inl a, fun y hy ↦ by
            have hnot : a ∉ Set.range p₁ := fun ⟨i, hi⟩ ↦ by
              obtain ⟨v, hv⟩ := hpath_niso₁ i; exact ha v (hi ▸ hv)
            obtain ⟨b, _, hab⟩ := glueGraph_adj_inl_of_notMem hnot hy
            exact ha b hab⟩)
          (fun ⟨a, ha⟩ ↦
            have hnot : a ∉ Set.range p₂ := fun ⟨i, hi⟩ ↦ by
              obtain ⟨v, hv⟩ := hpath_niso₂ i; exact ha v (hi ▸ hv)
            ⟨.inr ⟨a, hnot⟩, fun y hy ↦ by
              have hy' : Mg.Adj (glueInr p₁ p₂ a) y := by
                rw [glueInr_of_notMem p₁ p₂ hnot]; exact hy
              obtain ⟨b, _, hab⟩ := glueGraph_adj_inr_of_notMem hp₂_inj hnot hy'
              exact ha b hab⟩)
        left_inv := fun ⟨x, _⟩ ↦ by cases x <;> rfl
        right_inv := by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> rfl }
  -- 4. Connected component count: `compCount Mg + 1 = compCount M₁ + compCount M₂`.
  have hC : compCount Mg + 1 = compCount M₁ + compCount M₂ := by
    change Nat.card Mg.ConnectedComponent + 1 =
      Nat.card M₁.ConnectedComponent + Nat.card M₂.ConnectedComponent
    let ι₁ : M₁ →g Mg := { toFun := Sum.inl, map_rel' := id }
    let ι₂ : M₂ →g Mg :=
      { toFun := glueInr p₁ p₂
        map_rel' := fun h ↦
          (glueGraph_adj_glueInr_iff hp₁_inj hp₂_inj hp₁_adj hp₂_adj _ _).mpr h }
    have hpath_reach₁ : ∀ i : Fin (m + 1), M₁.Reachable (p₁ ⟨0, by omega⟩) (p₁ i) := fun i ↦ by
      rcases i with ⟨k, hk⟩
      induction k with
      | zero => exact .refl _
      | succ j ih =>
        exact (ih (by omega)).trans
          ((hp₁_adj ⟨j, by omega⟩ ⟨j + 1, hk⟩).mpr (Or.inl rfl)).reachable
    have hpath_reach₂ : ∀ i : Fin (m + 1), M₂.Reachable (p₂ ⟨0, by omega⟩) (p₂ i) := fun i ↦ by
      rcases i with ⟨k, hk⟩
      induction k with
      | zero => exact .refl _
      | succ j ih =>
        exact (ih (by omega)).trans
          ((hp₂_adj ⟨j, by omega⟩ ⟨j + 1, hk⟩).mpr (Or.inl rfl)).reachable
    let c₁_star := M₁.connectedComponentMk (p₁ ⟨0, by omega⟩)
    let c₂_star := M₂.connectedComponentMk (p₂ ⟨0, by omega⟩)
    have hwalk_class : ∀ {x y : GlueV U₁ p₂} (w : Mg.Walk x y),
        (∀ a : U₁, x = .inl a → M₁.connectedComponentMk a ≠ c₁_star →
          ∃ b : U₁, y = .inl b ∧ M₁.Reachable a b) ∧
        (∀ a : U₂, x = glueInr p₁ p₂ a → M₂.connectedComponentMk a ≠ c₂_star →
          ∃ b : U₂, y = glueInr p₁ p₂ b ∧ M₂.Reachable a b) := by
      intro x y w
      induction w with
      | nil => exact ⟨fun a h _ ↦ ⟨a, h, .refl a⟩, fun a h _ ↦ ⟨a, h, .refl a⟩⟩
      | @cons u v z huv _ ih =>
        refine ⟨fun a hu ha ↦ ?_, fun a hu ha ↦ ?_⟩
        · have hnot : a ∉ Set.range p₁ := fun ⟨i, hi⟩ ↦ ha (by
            rw [← hi]; exact (ConnectedComponent.sound (hpath_reach₁ i)).symm)
          obtain ⟨v₁, rfl, hav₁⟩ := glueGraph_adj_inl_of_notMem hnot (hu ▸ huv)
          have hv₁ : M₁.connectedComponentMk v₁ ≠ c₁_star := fun h ↦
            ha ((ConnectedComponent.sound hav₁.reachable).trans h)
          obtain ⟨b, hz, hr⟩ := ih.1 v₁ rfl hv₁
          exact ⟨b, hz, hav₁.reachable.trans hr⟩
        · have hnot : a ∉ Set.range p₂ := fun ⟨i, hi⟩ ↦ ha (by
            rw [← hi]; exact (ConnectedComponent.sound (hpath_reach₂ i)).symm)
          obtain ⟨v₂, rfl, hav₂⟩ := glueGraph_adj_inr_of_notMem hp₂_inj hnot (hu ▸ huv)
          have hv₂ : M₂.connectedComponentMk v₂ ≠ c₂_star := fun h ↦
            ha ((ConnectedComponent.sound hav₂.reachable).trans h)
          obtain ⟨b, hz, hr⟩ := ih.2 v₂ rfl hv₂
          exact ⟨b, hz, hav₂.reachable.trans hr⟩
    have hstar_eq : ConnectedComponent.map ι₁ c₁_star = ConnectedComponent.map ι₂ c₂_star := by
      change Mg.connectedComponentMk (.inl (p₁ ⟨0, by omega⟩)) =
        Mg.connectedComponentMk (glueInr p₁ p₂ (p₂ ⟨0, by omega⟩))
      rw [glueInr_path p₁ hp₂_inj ⟨0, by omega⟩]
    let f : M₁.ConnectedComponent ⊕ M₂.ConnectedComponent → Mg.ConnectedComponent ⊕ Unit :=
      Sum.elim (fun c₁ ↦ .inl (ConnectedComponent.map ι₁ c₁))
        (fun c₂ ↦ if c₂ = c₂_star then .inr () else .inl (ConnectedComponent.map ι₂ c₂))
    have hf_bij : Function.Bijective f := by
      refine ⟨?_, ?_⟩
      · rintro (c₁ | c₂) (d₁ | d₂) h
        · refine ConnectedComponent.ind (fun a ↦ ConnectedComponent.ind (fun b hab ↦ ?_) d₁) c₁ h
          have hab' : Mg.Reachable (.inl a) (.inl b) := ConnectedComponent.exact (Sum.inl.inj hab)
          by_cases ha : M₁.connectedComponentMk a = c₁_star
          · by_cases hb : M₁.connectedComponentMk b = c₁_star
            · exact congrArg Sum.inl (ha.trans hb.symm)
            · obtain ⟨w⟩ := hab'.symm
              obtain ⟨a', ha', hr⟩ := (hwalk_class w).1 b rfl hb
              exact (hb ((ConnectedComponent.sound hr).trans ((Sum.inl.inj ha').symm ▸ ha))).elim
          · obtain ⟨w⟩ := hab'
            obtain ⟨b', hb', hr⟩ := (hwalk_class w).1 a rfl ha
            exact congrArg Sum.inl (ConnectedComponent.sound ((Sum.inl.inj hb') ▸ hr))
        · by_cases hd₂ : d₂ = c₂_star
          · simp [f, hd₂] at h
          · simp only [f, Sum.elim_inl, Sum.elim_inr, hd₂, ↓reduceIte] at h
            refine ConnectedComponent.ind
              (fun a ↦ ConnectedComponent.ind (fun b hne hab ↦ ?_) d₂) c₁ hd₂ h
            obtain ⟨w⟩ := (ConnectedComponent.exact (Sum.inl.inj hab)).symm
            obtain ⟨a', ha', hr⟩ := (hwalk_class w).2 b rfl hne
            obtain ⟨i, _, hi2⟩ := (glueInl_eq_glueInr_iff hp₂_inj a a').mp ha'
            exact (hne ((ConnectedComponent.sound hr).trans
              (hi2 ▸ (ConnectedComponent.sound (hpath_reach₂ i)).symm))).elim
        · by_cases hc₂ : c₂ = c₂_star
          · simp [f, hc₂] at h
          · simp only [f, Sum.elim_inl, Sum.elim_inr, hc₂, ↓reduceIte] at h
            refine ConnectedComponent.ind
              (fun a hne ↦ ConnectedComponent.ind (fun b hab ↦ ?_) d₁) c₂ hc₂ h
            obtain ⟨w⟩ := ConnectedComponent.exact (Sum.inl.inj hab)
            obtain ⟨b', hb', hr⟩ := (hwalk_class w).2 a rfl hne
            obtain ⟨i, _, hi2⟩ := (glueInl_eq_glueInr_iff hp₂_inj b b').mp hb'
            exact (hne ((ConnectedComponent.sound hr).trans
              (hi2 ▸ (ConnectedComponent.sound (hpath_reach₂ i)).symm))).elim
        · by_cases hc₂ : c₂ = c₂_star <;> by_cases hd₂ : d₂ = c₂_star
          · exact congrArg Sum.inr (hc₂.trans hd₂.symm)
          · simp [f, hc₂, hd₂] at h
          · simp [f, hc₂, hd₂] at h
          · simp only [f, Sum.elim_inr, hc₂, hd₂, ↓reduceIte] at h
            refine ConnectedComponent.ind
              (fun a ha ↦ ConnectedComponent.ind (fun b _ hab ↦ ?_) d₂) c₂ hc₂ hd₂ h
            obtain ⟨w⟩ := ConnectedComponent.exact (Sum.inl.inj hab)
            obtain ⟨b', hb', hr⟩ := (hwalk_class w).2 a rfl ha
            exact congrArg Sum.inr
              (ConnectedComponent.sound ((glueInr_injective hp₁_inj hb') ▸ hr))
      · rintro (c | ⟨⟩)
        · refine ConnectedComponent.ind (fun x ↦ ?_) c
          rcases x with a | b
          · exact ⟨.inl (M₁.connectedComponentMk a), rfl⟩
          · by_cases hb : M₂.connectedComponentMk b.1 = c₂_star
            · refine ⟨.inl c₁_star, ?_⟩
              simp only [f, Sum.elim_inl, hstar_eq]
              congr 1
              rw [← hb]
              change Mg.connectedComponentMk (glueInr p₁ p₂ b.1) = Mg.connectedComponentMk (.inr b)
              rw [glueInr_of_notMem p₁ p₂ b.2]
            · refine ⟨.inr (M₂.connectedComponentMk b.1), ?_⟩
              simp only [f, Sum.elim_inr, hb, ↓reduceIte]
              congr 1
              change Mg.connectedComponentMk (glueInr p₁ p₂ b.1) = Mg.connectedComponentMk (.inr b)
              rw [glueInr_of_notMem p₁ p₂ b.2]
        · exact ⟨.inr c₂_star, by simp [f]⟩
    have hcard := Nat.card_congr (Equiv.ofBijective f hf_bij)
    rw [Nat.card_sum, Nat.card_sum,
      Nat.card_eq_fintype_card (α := Unit), Fintype.card_unit] at hcard
    exact hcard.symm
  -- 5. Face orbit count: `permOrbitCount Rg.facePerm + 1 = O₁ + O₂`.
  have hO : permOrbitCount Rg.facePerm + 1 =
      permOrbitCount R₁.facePerm + permOrbitCount R₂.facePerm := by
    let φ := glueFacePermAux R₁ R₂ hm hp₁_inj hp₂_inj hp₁_adj hp₂_adj hface₁ hface₂
    have hcongr : permOrbitCount Rg.facePerm = permOrbitCount φ := by
      rw [glueRot_facePerm_eq, permOrbitCount_congr]
    rw [hcongr]
    have h1ext := glueFacePerm_mem_ext₁ R₁ hm hp₁_inj hp₁_adj hface₁
    have h2ext := glueFacePerm_mem_ext₂ R₂ hm hp₂_inj hp₂_adj hface₂
    let d₁_in : GlueExtDart₁ hp₁_adj := ⟨R₁.facePerm⁻¹ (gluePathDart₁ hp₁_adj ⟨0, hm⟩), h1ext.1⟩
    let d₁_out : GlueExtDart₁ hp₁_adj :=
      ⟨R₁.facePerm (gluePathDart₁ hp₁_adj ⟨m - 1, by omega⟩), h1ext.2.1⟩
    let d₂_in : GlueExtDart₂ hp₂_adj :=
      ⟨R₂.facePerm⁻¹ (gluePathDart₂ hp₂_adj ⟨m - 1, by omega⟩), h2ext.1⟩
    let d₂_out : GlueExtDart₂ hp₂_adj := ⟨R₂.facePerm (gluePathDart₂ hp₂_adj ⟨0, hm⟩), h2ext.2.1⟩
    have hpath_sc₁ : ∀ i : Fin m, R₁.facePerm.SameCycle (gluePathDart₁ hp₁_adj i) d₁_in.1 := by
      intro i
      have hto0 : ∀ k : ℕ, (hk : k < m) →
          R₁.facePerm.SameCycle (gluePathDart₁ hp₁_adj ⟨0, hm⟩) (gluePathDart₁ hp₁_adj ⟨k, hk⟩) :=
        fun k hk ↦ by
          induction k with
          | zero => exact Equiv.Perm.SameCycle.rfl
          | succ j ih =>
            exact (ih (by omega)).trans ⟨1, by simpa using hface₁ ⟨j, by omega⟩ hk⟩
      have h0in : R₁.facePerm.SameCycle d₁_in.1 (gluePathDart₁ hp₁_adj ⟨0, hm⟩) :=
        ⟨1, by simp [d₁_in, Equiv.Perm.inv_def]⟩
      exact (h0in.trans (hto0 i.1 i.2)).symm
    have hpath_sc₂ : ∀ i : Fin m, R₂.facePerm.SameCycle (gluePathDart₂ hp₂_adj i) d₂_in.1 := by
      intro i
      have htom : ∀ k : ℕ, (hk : k < m) →
          R₂.facePerm.SameCycle (gluePathDart₂ hp₂_adj ⟨m - 1, by omega⟩)
            (gluePathDart₂ hp₂_adj ⟨m - 1 - k, by omega⟩) := fun k hk ↦ by
        induction k with
        | zero =>
          have : m - 1 - 0 = m - 1 := by omega
          simp only [this]; exact Equiv.Perm.SameCycle.rfl
        | succ j ih =>
          have hstep : R₂.facePerm (gluePathDart₂ hp₂_adj ⟨m - 1 - j, by omega⟩) =
              gluePathDart₂ hp₂_adj ⟨m - 1 - (j + 1), by omega⟩ := by
            have hidx : (⟨m - 1 - j, by omega⟩ : Fin m) = ⟨(m - 1 - (j + 1)) + 1, by omega⟩ :=
              Fin.ext (by simp; omega)
            rw [hidx]
            exact hface₂ ⟨m - 1 - (j + 1), by omega⟩ (by dsimp; omega)
          exact (ih (by omega)).trans ⟨1, by simpa using hstep⟩
      have hmin : R₂.facePerm.SameCycle d₂_in.1 (gluePathDart₂ hp₂_adj ⟨m - 1, by omega⟩) :=
        ⟨1, by simp [d₂_in, Equiv.Perm.inv_def]⟩
      have hi_eq : i = ⟨m - 1 - (m - 1 - i.1), by omega⟩ := Fin.ext (by simp; omega)
      rw [hi_eq]
      exact (hmin.trans (htom (m - 1 - i.1) (by omega))).symm
    -- Step 5a: every `x ∈ D₁_ext` in the `d₁_in`-cycle reaches `.inl d₁_in` under `φ`.
    have hreach_in₁ : ∀ x : GlueExtDart₁ hp₁_adj,
        R₁.facePerm.SameCycle x.1 d₁_in.1 → φ.SameCycle (.inl x) (.inl d₁_in) := by
      intro x hsc
      have hex : ∃ n : ℕ, (R₁.facePerm ^ n) x.1 = d₁_in.1 := hsc.exists_nat_pow_eq
      let n := Nat.find hex
      have hn : (R₁.facePerm ^ n) x.1 = d₁_in.1 := Nat.find_spec hex
      have hpow : ∀ k : ℕ, k ≤ n →
          ∃ hk : (∀ i : Fin m, (R₁.facePerm ^ k) x.1 ≠ gluePathDart₁ hp₁_adj i),
            (φ ^ k) (.inl x) = .inl ⟨(R₁.facePerm ^ k) x.1, hk⟩ := fun k hk ↦ by
        induction k with
        | zero => exact ⟨x.2, rfl⟩
        | succ j ih =>
          obtain ⟨hj_ext, hj_eq⟩ := ih (by omega)
          have hj_ne : (R₁.facePerm ^ j) x.1 ≠ d₁_in.1 := Nat.find_min hex (by omega)
          have hj_ext' : ∀ i : Fin m, (R₁.facePerm ^ (j + 1)) x.1 ≠ gluePathDart₁ hp₁_adj i := by
            rw [pow_succ', Equiv.Perm.mul_apply]
            exact h1ext.2.2.1 ⟨(R₁.facePerm ^ j) x.1, hj_ext⟩ hj_ne
          refine ⟨hj_ext', ?_⟩
          rw [pow_succ', Equiv.Perm.mul_apply, hj_eq]
          rw [show φ (.inl ⟨(R₁.facePerm ^ j) x.1, hj_ext⟩) =
              .inl ⟨R₁.facePerm ((R₁.facePerm ^ j) x.1),
                h1ext.2.2.1 ⟨(R₁.facePerm ^ j) x.1, hj_ext⟩ hj_ne⟩ from
            glueFacePermAux_inl_ne R₁ R₂ hm hp₁_inj hp₂_inj hp₁_adj hp₂_adj hface₁ hface₂ _ hj_ne]
          congr 1; apply Subtype.ext; dsimp only; rw [pow_succ', Equiv.Perm.mul_apply]
      obtain ⟨_, heq⟩ := hpow n le_rfl
      exact ⟨(n : ℤ), by rw [zpow_natCast, heq]; congr 1; exact Subtype.ext hn⟩
    -- Step 5b: every `y ∈ D₂_ext` in the `d₂_in`-cycle reaches `.inr d₂_in` under `φ`.
    have hreach_in₂ : ∀ y : GlueExtDart₂ hp₂_adj,
        R₂.facePerm.SameCycle y.1 d₂_in.1 → φ.SameCycle (.inr y) (.inr d₂_in) := by
      intro y hsc
      have hex : ∃ n : ℕ, (R₂.facePerm ^ n) y.1 = d₂_in.1 := hsc.exists_nat_pow_eq
      let n := Nat.find hex
      have hn : (R₂.facePerm ^ n) y.1 = d₂_in.1 := Nat.find_spec hex
      have hpow : ∀ k : ℕ, k ≤ n →
          ∃ hk : (∀ i : Fin m, (R₂.facePerm ^ k) y.1 ≠ gluePathDart₂ hp₂_adj i),
            (φ ^ k) (.inr y) = .inr ⟨(R₂.facePerm ^ k) y.1, hk⟩ := fun k hk ↦ by
        induction k with
        | zero => exact ⟨y.2, rfl⟩
        | succ j ih =>
          obtain ⟨hj_ext, hj_eq⟩ := ih (by omega)
          have hj_ne : (R₂.facePerm ^ j) y.1 ≠ d₂_in.1 := Nat.find_min hex (by omega)
          have hj_ext' : ∀ i : Fin m, (R₂.facePerm ^ (j + 1)) y.1 ≠ gluePathDart₂ hp₂_adj i := by
            rw [pow_succ', Equiv.Perm.mul_apply]
            exact h2ext.2.2.1 ⟨(R₂.facePerm ^ j) y.1, hj_ext⟩ hj_ne
          refine ⟨hj_ext', ?_⟩
          rw [pow_succ', Equiv.Perm.mul_apply, hj_eq]
          rw [show φ (.inr ⟨(R₂.facePerm ^ j) y.1, hj_ext⟩) =
              .inr ⟨R₂.facePerm ((R₂.facePerm ^ j) y.1),
                h2ext.2.2.1 ⟨(R₂.facePerm ^ j) y.1, hj_ext⟩ hj_ne⟩ from
            glueFacePermAux_inr_ne R₁ R₂ hm hp₁_inj hp₂_inj hp₁_adj hp₂_adj hface₁ hface₂ _ hj_ne]
          congr 1; apply Subtype.ext; dsimp only; rw [pow_succ', Equiv.Perm.mul_apply]
      obtain ⟨_, heq⟩ := hpow n le_rfl
      exact ⟨(n : ℤ), by rw [zpow_natCast, heq]; congr 1; exact Subtype.ext hn⟩
    -- Step 5c: `.inl d₁_in` and `.inr d₂_in` are in the same `φ`-cycle.
    have hbridge : φ.SameCycle (.inl d₁_in) (.inr d₂_in) := by
      have hstep : φ (.inl d₁_in) = .inr d₂_out :=
        glueFacePermAux_inl_eq R₁ R₂ hm hp₁_inj hp₂_inj hp₁_adj hp₂_adj hface₁ hface₂
      have hsc_e0 : R₂.facePerm.SameCycle (gluePathDart₂ hp₂_adj ⟨0, hm⟩) d₂_out.1 := ⟨1, rfl⟩
      have hsc_out : R₂.facePerm.SameCycle d₂_out.1 d₂_in.1 :=
        hsc_e0.symm.trans (hpath_sc₂ ⟨0, hm⟩)
      have hsc_jump : φ.SameCycle (.inl d₁_in) (.inr d₂_out) := ⟨1, by simpa using hstep⟩
      exact hsc_jump.trans (hreach_in₂ d₂_out hsc_out)
    -- Step 5d: outside the cut cycles, `φ^k` stays on its side and matches `Rᵢ.facePerm^k`.
    have hout₁ : ∀ x : GlueExtDart₁ hp₁_adj, ¬ R₁.facePerm.SameCycle x.1 d₁_in.1 →
        ∀ k : ℤ, ∃ hk : (∀ i : Fin m, (R₁.facePerm ^ k) x.1 ≠ gluePathDart₁ hp₁_adj i),
          (φ ^ k) (.inl x) = .inl ⟨(R₁.facePerm ^ k) x.1, hk⟩ := fun x hnot k ↦ by
      have hsc_em : R₁.facePerm.SameCycle (gluePathDart₁ hp₁_adj ⟨m - 1, by omega⟩) d₁_out.1 :=
        ⟨1, rfl⟩
      have hnot_path : ∀ r : ℤ, (∀ i : Fin m, (R₁.facePerm ^ r) x.1 ≠ gluePathDart₁ hp₁_adj i) ∧
          (R₁.facePerm ^ r) x.1 ≠ d₁_in.1 ∧ (R₁.facePerm ^ r) x.1 ≠ d₁_out.1 := fun r ↦ by
        refine ⟨fun i hi ↦ hnot (Equiv.Perm.SameCycle.trans ⟨r, hi⟩ (hpath_sc₁ i)),
          fun h ↦ hnot ⟨r, h⟩,
          fun h ↦ hnot (Equiv.Perm.SameCycle.trans ⟨r, h⟩
            (hsc_em.symm.trans (hpath_sc₁ ⟨m - 1, by omega⟩)))⟩
      refine ⟨(hnot_path k).1, ?_⟩
      induction k using Int.induction_on with
      | zero => rfl
      | succ n ih =>
        rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih]
        rw [show φ (.inl ⟨(R₁.facePerm ^ (n : ℤ)) x.1, (hnot_path n).1⟩) =
            .inl ⟨R₁.facePerm ((R₁.facePerm ^ (n : ℤ)) x.1),
              h1ext.2.2.1 ⟨(R₁.facePerm ^ (n : ℤ)) x.1, (hnot_path n).1⟩ (hnot_path n).2.1⟩ from
          glueFacePermAux_inl_ne R₁ R₂ hm hp₁_inj hp₂_inj hp₁_adj hp₂_adj hface₁ hface₂ _
            (hnot_path n).2.1]
        congr 1; apply Subtype.ext; dsimp only
        rw [zpow_add, zpow_one, Equiv.Perm.mul_apply]
      | pred n ih =>
        rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ih]
        rw [show φ⁻¹ (.inl ⟨(R₁.facePerm ^ (-(n : ℤ))) x.1, (hnot_path (-n)).1⟩) =
            .inl ⟨R₁.facePerm⁻¹ ((R₁.facePerm ^ (-(n : ℤ))) x.1),
              h1ext.2.2.2 ⟨(R₁.facePerm ^ (-(n : ℤ))) x.1, (hnot_path (-n)).1⟩
                (hnot_path (-n)).2.2⟩ from
          glueFacePermAux_inv_inl_ne R₁ R₂ hm hp₁_inj hp₂_inj hp₁_adj hp₂_adj hface₁ hface₂ _
            (hnot_path (-n)).2.2]
        congr 1; apply Subtype.ext; dsimp only
        rw [zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
    have hout₂ : ∀ y : GlueExtDart₂ hp₂_adj, ¬ R₂.facePerm.SameCycle y.1 d₂_in.1 →
        ∀ k : ℤ, ∃ hk : (∀ i : Fin m, (R₂.facePerm ^ k) y.1 ≠ gluePathDart₂ hp₂_adj i),
          (φ ^ k) (.inr y) = .inr ⟨(R₂.facePerm ^ k) y.1, hk⟩ := fun y hnot k ↦ by
      have hsc_e0 : R₂.facePerm.SameCycle (gluePathDart₂ hp₂_adj ⟨0, hm⟩) d₂_out.1 := ⟨1, rfl⟩
      have hnot_path : ∀ r : ℤ, (∀ i : Fin m, (R₂.facePerm ^ r) y.1 ≠ gluePathDart₂ hp₂_adj i) ∧
          (R₂.facePerm ^ r) y.1 ≠ d₂_in.1 ∧ (R₂.facePerm ^ r) y.1 ≠ d₂_out.1 := fun r ↦ by
        refine ⟨fun i hi ↦ hnot (Equiv.Perm.SameCycle.trans ⟨r, hi⟩ (hpath_sc₂ i)),
          fun h ↦ hnot ⟨r, h⟩,
          fun h ↦ hnot (Equiv.Perm.SameCycle.trans ⟨r, h⟩
            (hsc_e0.symm.trans (hpath_sc₂ ⟨0, hm⟩)))⟩
      refine ⟨(hnot_path k).1, ?_⟩
      induction k using Int.induction_on with
      | zero => rfl
      | succ n ih =>
        rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih]
        rw [show φ (.inr ⟨(R₂.facePerm ^ (n : ℤ)) y.1, (hnot_path n).1⟩) =
            .inr ⟨R₂.facePerm ((R₂.facePerm ^ (n : ℤ)) y.1),
              h2ext.2.2.1 ⟨(R₂.facePerm ^ (n : ℤ)) y.1, (hnot_path n).1⟩ (hnot_path n).2.1⟩ from
          glueFacePermAux_inr_ne R₁ R₂ hm hp₁_inj hp₂_inj hp₁_adj hp₂_adj hface₁ hface₂ _
            (hnot_path n).2.1]
        congr 1; apply Subtype.ext; dsimp only
        rw [zpow_add, zpow_one, Equiv.Perm.mul_apply]
      | pred n ih =>
        rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ih]
        rw [show φ⁻¹ (.inr ⟨(R₂.facePerm ^ (-(n : ℤ))) y.1, (hnot_path (-n)).1⟩) =
            .inr ⟨R₂.facePerm⁻¹ ((R₂.facePerm ^ (-(n : ℤ))) y.1),
              h2ext.2.2.2 ⟨(R₂.facePerm ^ (-(n : ℤ))) y.1, (hnot_path (-n)).1⟩
                (hnot_path (-n)).2.2⟩ from
          glueFacePermAux_inv_inr_ne R₁ R₂ hm hp₁_inj hp₂_inj hp₁_adj hp₂_adj hface₁ hface₂ _
            (hnot_path (-n)).2.2]
        congr 1; apply Subtype.ext; dsimp only
        rw [zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
    -- Step 5e: explicit bijection on cycle quotients.
    rw [permOrbitCount_def, permOrbitCount_def, permOrbitCount_def]
    let Q := Quotient (Equiv.Perm.SameCycle.setoid φ)
    let Q₁ := Quotient (Equiv.Perm.SameCycle.setoid R₁.facePerm)
    let Q₂ := Quotient (Equiv.Perm.SameCycle.setoid R₂.facePerm)
    have _ : Finite Q := Quotient.finite _
    have _ : Finite Q₁ := Quotient.finite _
    have _ : Finite Q₂ := Quotient.finite _
    let map₁_raw : M₁.Dart → GlueExtDart₁ hp₁_adj ⊕ GlueExtDart₂ hp₂_adj := fun d ↦
      if h : ∀ i : Fin m, d ≠ gluePathDart₁ hp₁_adj i then .inl ⟨d, h⟩ else .inl d₁_in
    let map₁ : Q₁ → Q := Quotient.lift (fun d : M₁.Dart ↦ ⟦map₁_raw d⟧)
      (fun a b hab ↦ Quotient.sound (by
        dsimp only [map₁_raw]
        by_cases ha : ∀ i, a ≠ gluePathDart₁ hp₁_adj i <;>
          by_cases hb : ∀ i, b ≠ gluePathDart₁ hp₁_adj i
        · simp only [eq_true ha, eq_true hb, ↓reduceDIte]
          by_cases hca : R₁.facePerm.SameCycle a d₁_in.1
          · exact (hreach_in₁ ⟨a, ha⟩ hca).trans (hreach_in₁ ⟨b, hb⟩ (hab.symm.trans hca)).symm
          · obtain ⟨k, hk⟩ := hab
            obtain ⟨_, hpow⟩ := hout₁ ⟨a, ha⟩ hca k
            exact ⟨k, by rw [hpow]; congr 1; exact Subtype.ext hk⟩
        · push Not at hb; rcases hb with ⟨i, rfl⟩
          simp only [eq_true ha,
            show ¬ ∀ j : Fin m, gluePathDart₁ hp₁_adj i ≠ gluePathDart₁ hp₁_adj j from
              fun h ↦ h i rfl, ↓reduceDIte]
          exact hreach_in₁ ⟨a, ha⟩ (hab.trans (hpath_sc₁ i))
        · push Not at ha; rcases ha with ⟨i, rfl⟩
          simp only [eq_true hb,
            show ¬ ∀ j : Fin m, gluePathDart₁ hp₁_adj i ≠ gluePathDart₁ hp₁_adj j from
              fun h ↦ h i rfl, ↓reduceDIte]
          exact (hreach_in₁ ⟨b, hb⟩ (hab.symm.trans (hpath_sc₁ i))).symm
        · simp only [ha, hb, ↓reduceDIte]; exact Equiv.Perm.SameCycle.rfl))
    let map₂ : Q₂ → Q ⊕ Unit := Quotient.lift
      (fun d : M₂.Dart ↦
        if h : R₂.facePerm.SameCycle d d₂_in.1 then .inr ()
        else .inl ⟦.inr ⟨d, fun i hi ↦ h (hi ▸ hpath_sc₂ i)⟩⟧)
      (fun a b hab ↦ by
        by_cases ha : R₂.facePerm.SameCycle a d₂_in.1
        · have hb : R₂.facePerm.SameCycle b d₂_in.1 := hab.symm.trans ha
          simp [ha, hb]
        · have hb : ¬ R₂.facePerm.SameCycle b d₂_in.1 := fun h ↦ ha (hab.trans h)
          simp only [ha, hb, ↓reduceDIte]
          obtain ⟨k, hk⟩ := hab
          obtain ⟨_, hpow⟩ := hout₂ ⟨a, fun i hi ↦ ha (hi ▸ hpath_sc₂ i)⟩ ha k
          exact congrArg Sum.inl (Quotient.sound ⟨k, by rw [hpow]; congr 1; exact Subtype.ext hk⟩))
    let F : Q₁ ⊕ Q₂ → Q ⊕ Unit := Sum.elim (fun q₁ ↦ .inl (map₁ q₁)) map₂
    have hF_bij : Function.Bijective F := by
      refine ⟨?_, ?_⟩
      · rintro (q₁ | q₂) (r₁ | r₂) h
        · refine Quotient.inductionOn₂ q₁ r₁ (fun a b hab ↦ ?_) h
          have hsc : φ.SameCycle (map₁_raw a) (map₁_raw b) :=
            Quotient.exact (Sum.inl.inj hab)
          by_cases ha : R₁.facePerm.SameCycle a d₁_in.1
          · by_cases hb : R₁.facePerm.SameCycle b d₁_in.1
            · exact congrArg Sum.inl (Quotient.sound (ha.trans hb.symm))
            · have hb_ext : ∀ i, b ≠ gluePathDart₁ hp₁_adj i := fun i hi ↦ hb (hi ▸ hpath_sc₁ i)
              have ha_to : φ.SameCycle (map₁_raw a) (.inl d₁_in) := by
                dsimp only [map₁_raw]
                by_cases ha_e : ∀ i, a ≠ gluePathDart₁ hp₁_adj i
                · simp only [eq_true ha_e, ↓reduceDIte]; exact hreach_in₁ ⟨a, ha_e⟩ ha
                · simp only [ha_e, ↓reduceDIte]; exact Equiv.Perm.SameCycle.rfl
              have hmb : map₁_raw b = .inl ⟨b, hb_ext⟩ := by
                dsimp only [map₁_raw]; simp only [eq_true hb_ext, ↓reduceDIte]
              rw [hmb] at hsc
              obtain ⟨k, hk⟩ := hsc.symm.trans ha_to
              obtain ⟨_, hpow⟩ := hout₁ ⟨b, hb_ext⟩ hb k
              rw [hpow] at hk
              exact (hb ⟨k, congrArg Subtype.val (Sum.inl.inj hk)⟩).elim
          · have ha_ext : ∀ i, a ≠ gluePathDart₁ hp₁_adj i := fun i hi ↦ ha (hi ▸ hpath_sc₁ i)
            have hma : map₁_raw a = .inl ⟨a, ha_ext⟩ := by
              dsimp only [map₁_raw]; simp only [eq_true ha_ext, ↓reduceDIte]
            rw [hma] at hsc
            obtain ⟨k, hk⟩ := hsc
            obtain ⟨_, hpow⟩ := hout₁ ⟨a, ha_ext⟩ ha k
            rw [hpow] at hk
            dsimp only [map₁_raw] at hk
            by_cases hb_e : ∀ i, b ≠ gluePathDart₁ hp₁_adj i
            · simp only [eq_true hb_e, ↓reduceDIte] at hk
              exact congrArg Sum.inl (Quotient.sound ⟨k, congrArg Subtype.val (Sum.inl.inj hk)⟩)
            · simp only [hb_e, ↓reduceDIte] at hk
              exact (ha ⟨k, congrArg Subtype.val (Sum.inl.inj hk)⟩).elim
        · refine Quotient.inductionOn₂ q₁ r₂ (fun a b hab ↦ ?_) h
          by_cases hb : R₂.facePerm.SameCycle b d₂_in.1
          · simp [F, map₂, hb] at hab
          · simp only [F, Sum.elim_inl, Sum.elim_inr, map₁, map₂, Quotient.lift_mk, hb,
              ↓reduceDIte] at hab
            have hsc : φ.SameCycle (map₁_raw a) (.inr ⟨b, fun i hi ↦ hb (hi ▸ hpath_sc₂ i)⟩) :=
              Quotient.exact (Sum.inl.inj hab)
            obtain ⟨k, hk⟩ := hsc.symm
            obtain ⟨_, hpow⟩ := hout₂ ⟨b, fun i hi ↦ hb (hi ▸ hpath_sc₂ i)⟩ hb k
            rw [hpow] at hk
            dsimp only [map₁_raw] at hk
            split_ifs at hk
        · refine Quotient.inductionOn₂ q₂ r₁ (fun a b hab ↦ ?_) h
          by_cases ha : R₂.facePerm.SameCycle a d₂_in.1
          · simp [F, map₂, ha] at hab
          · simp only [F, Sum.elim_inl, Sum.elim_inr, map₁, map₂, Quotient.lift_mk, ha,
              ↓reduceDIte] at hab
            have hsc : φ.SameCycle (.inr ⟨a, fun i hi ↦ ha (hi ▸ hpath_sc₂ i)⟩) (map₁_raw b) :=
              Quotient.exact (Sum.inl.inj hab)
            obtain ⟨k, hk⟩ := hsc
            obtain ⟨_, hpow⟩ := hout₂ ⟨a, fun i hi ↦ ha (hi ▸ hpath_sc₂ i)⟩ ha k
            rw [hpow] at hk
            dsimp only [map₁_raw] at hk
            split_ifs at hk
        · refine Quotient.inductionOn₂ q₂ r₂ (fun a b hab ↦ ?_) h
          by_cases ha : R₂.facePerm.SameCycle a d₂_in.1 <;>
            by_cases hb : R₂.facePerm.SameCycle b d₂_in.1
          · exact congrArg Sum.inr (Quotient.sound (ha.trans hb.symm))
          · simp [F, map₂, ha, hb] at hab
          · simp [F, map₂, ha, hb] at hab
          · simp only [F, Sum.elim_inr, map₂, Quotient.lift_mk, ha, hb, ↓reduceDIte] at hab
            obtain ⟨k, hk⟩ := Quotient.exact (Sum.inl.inj hab)
            obtain ⟨_, hpow⟩ := hout₂ ⟨a, fun i hi ↦ ha (hi ▸ hpath_sc₂ i)⟩ ha k
            rw [hpow] at hk
            exact congrArg Sum.inr (Quotient.sound ⟨k, congrArg Subtype.val (Sum.inr.inj hk)⟩)
      · rintro (q | ⟨⟩)
        · refine Quotient.inductionOn q fun z ↦ ?_
          rcases z with x | y
          · exact ⟨.inl ⟦x.1⟧, by simp [F, map₁, map₁_raw, x.2]⟩
          · by_cases hy : R₂.facePerm.SameCycle y.1 d₂_in.1
            · refine ⟨.inl ⟦d₁_in.1⟧, ?_⟩
              simp only [F, Sum.elim_inl, map₁, Quotient.lift_mk]
              have hmd : map₁_raw d₁_in.1 = .inl d₁_in := by
                dsimp only [map₁_raw]; simp only [eq_true d₁_in.2, ↓reduceDIte]
              rw [hmd]
              exact congrArg Sum.inl (Quotient.sound (hbridge.trans (hreach_in₂ y hy).symm))
            · exact ⟨.inr ⟦y.1⟧, by simp [F, map₂, hy]⟩
        · exact ⟨.inr ⟦d₂_in.1⟧, by simp [F, map₂, Equiv.Perm.SameCycle.rfl]⟩
    have hcard := Nat.card_congr (Equiv.ofBijective F hF_bij)
    rw [Nat.card_sum, Nat.card_sum,
      Nat.card_eq_fintype_card (α := Unit), Fintype.card_unit] at hcard
    exact hcard.symm
  -- 6. Combine Euler identities!
  rw [isPlanarMap_iff] at hP₁ hP₂ ⊢
  change (Nat.card (GlueV U₁ p₂) : ℤ) - (Nat.card Mg.edgeSet : ℤ) +
      ((permOrbitCount Rg.facePerm : ℤ) + (isoCount Mg : ℤ)) = 2 * (compCount Mg : ℤ)
  change (Nat.card U₁ : ℤ) - (Nat.card M₁.edgeSet : ℤ) +
      ((permOrbitCount R₁.facePerm : ℤ) + (isoCount M₁ : ℤ)) = 2 * (compCount M₁ : ℤ) at hP₁
  change (Nat.card U₂ : ℤ) - (Nat.card M₂.edgeSet : ℤ) +
      ((permOrbitCount R₂.facePerm : ℤ) + (isoCount M₂ : ℤ)) = 2 * (compCount M₂ : ℤ) at hP₂
  omega

end GluePlanar

end SimpleGraph
